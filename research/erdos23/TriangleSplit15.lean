import PositionCut15
open Finset SimpleGraph
namespace Erdos23AdjacentNine.TriangleSplit15
open SixTraceLabels15 PositionCut15
open PentagonTraceCodes15 (decode)
open NumberedTrace15 (entry)

def Covers (A : SimpleGraph Pos) (g : ℕ) := ∀ i j,A.Adj i j → permits g i j=true

/-- A leaf may choose its colours and its bound on singleton edges after
seeing which edges are absent. -/
def Certified (r : Label → Trace) (b : Label) (L : List ℕ) (g : ℕ) :=
  ∀ A : SimpleGraph Pos,A.CliqueFree 3 → Covers A g →
    ∃ h core single,Covers A h ∧ cost r b L core single h≤34

def toggle (g : ℕ) (i j : Pos) := g ^^^ (2^key i j)

private theorem same_pair : ∀ (i j u v : Pos),i≠j → u≠v → key i j=key u v →
    (i=u ∧ j=v) ∨ (i=v ∧ j=u) := by decide +kernel

private theorem remove {A : SimpleGraph Pos} {g : ℕ} (covered : Covers A g)
    {u v : Pos} (sep : u≠v) (absent : ¬A.Adj u v) : Covers A (toggle g u v) := by
  intro i j edge
  have old := covered i j edge
  have ne : key u v≠key i j := by
    intro h
    rcases same_pair i j u v edge.ne sep h.symm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact absent edge
    · exact absent edge.symm
  simpa only [permits,toggle,Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_false ne,Bool.xor_false] using old

theorem leaf {r b L g} (core single : ℕ) (ok : cost r b L core single g≤34) : Certified r b L g :=
  fun _ _ h => ⟨g,core,single,h,ok⟩

theorem split {r b L g} (u v w : Pos) (neq : u≠v ∧ v≠w ∧ u≠w)
    (a : Certified r b L (toggle g u v)) (d : Certified r b L (toggle g u w))
    (f : Certified r b L (toggle g v w)) : Certified r b L g := by
  intro A tri cov
  by_cases uv : A.Adj u v
  · by_cases uw : A.Adj u w
    · have miss : ¬ A.Adj v w := fun vw => tri _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨uv,uw,vw⟩)
      exact f A tri (remove cov neq.2.1 miss)
    · exact d A tri (remove cov neq.2.2 uw)
  · exact a A tri (remove cov neq.1 uv)

/-- Disjointness of traces is necessary for adjacency of two singletons. -/
def Starts (b : Label) (L : List ℕ) (g : ℕ) :=
  ∀ i j : Pos,i≠j → Disjoint (decode b (entry L i)) (decode b (entry L j)) → permits g i j=true

instance (b : Label) (L : List ℕ) (g : ℕ) : Decidable (Starts b L g) := by
  unfold Starts; infer_instance

open scoped Classical
open private S from Deficit85
open private neighbor_independent from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V) (M : Labels G)

theorem apply_to_bag (b : Label) (r : Label → Trace) (L : List ℕ)
    (rows : ∀ i,trace G M (M.rep i)=r i) (tri : G.CliqueFree 3)
    (nine : (S G).card=9) (bag : (L : Multiset ℕ)=ActualTraceBag15.bag G M b)
    (g : ℕ) (start : Starts b L g) (cert : Certified r b L g) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  obtain ⟨e,atPos⟩ := NumberedTrace15.realize_nine G M b L nine bag
  let A := G.comap (fun i : Pos => (e i).val)
  have ht : A.CliqueFree 3 := by
    intro s hs
    obtain ⟨x,y,z,xy,xz,yz,_⟩ := SimpleGraph.is3Clique_iff.mp hs
    exact tri _ (SimpleGraph.is3Clique_triple_iff.mpr (show G.Adj (e x).val (e y).val ∧
      G.Adj (e x).val (e z).val ∧ G.Adj (e y).val (e z).val from ⟨xy,xz,yz⟩))
  have bound : Covers A g := by
    intro x y xy
    apply start x y xy.ne
    rw [← atPos x,← atPos y]
    apply Finset.disjoint_left.mpr; intro j jx jy
    exact neighbor_independent G tri (M.rep j) _ _
      ((G.mem_neighborFinset _ _).mpr ((seen G M _ _).mp jx).symm)
      ((G.mem_neighborFinset _ _).mpr ((seen G M _ _).mp jy).symm) xy
  obtain ⟨h,core,single,upper,ok⟩ := cert A ht bound
  obtain ⟨c,costBound⟩ := PositionCut15.lift G M e b r rows L atPos h upper core single
  exact ⟨c,costBound.trans ok⟩

#print axioms split
#print axioms apply_to_bag
end Erdos23AdjacentNine.TriangleSplit15
