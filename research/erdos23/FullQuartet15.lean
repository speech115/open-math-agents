import PairFrame15
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FullQuartet15
open PairFrame15
open RepeatedLayout15 (repeated)
open private N S from Deficit85
open private same_adj from FourCycleExcluded15
open private mask Independent maximum_family transfer neighbor_independent from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- An independent set of eight full-degree vertices occurs as the common
neighbourhood of at least two vertices. A full vertex outside the set
meets at least three of its vertices. -/
theorem eight_full (tri : G.CliqueFree 3) (order : Fintype.card V=22) (mass : G.edgeFinset.card=85)
    (cap : ∀ x,G.degree x≤8) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    (A : Finset V) (ac : A.card=8) (ia : Independent G A) (full : ∀ x∈A,G.degree x=8) :
    (∃ y∈repeated G,N G y=A) ∧ (∀ x∉A,G.degree x=8 → 3≤(mask G A x).card) := by
  classical
  have bound (I : Finset V) (ii : Independent G I) : I.card≤8 :=
    (show G.IsIndepSet I from fun _ hm _ hn _ => ii _ hm _ hn).card_le_indepNum.trans
      (Nine85.independence_in_obstruction_85 G tri order mass cap bad).le
  let F := univ.filter fun x => ∀ a∈A,x∈N G a
  have h := maximum_family G (N G) A 8 (fun a m => (G.card_neighborFinset_eq_degree a).trans (full a m))
    (fun a _ b bm d dm => neighbor_independent G tri a b d bm dm) bound (card_pos.mp (by omega))
  change 16≤(A.biUnion (N G)).card+F.card at h
  have outside : A.biUnion (N G)⊆Aᶜ := by
    intro x xm; obtain ⟨a,am,xa⟩ := mem_biUnion.mp xm
    exact mem_compl.mpr fun xA => ia a am x xA ((G.mem_neighborFinset _ _).mp xa)
  have cc := card_le_card outside
  rw [card_compl,order,ac] at cc
  have eq (x) (xf : x∈F) : N G x=A := by
    apply Eq.symm; apply eq_of_subset_of_card_le
    · intro a am; exact (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp ((mem_filter.mp xf).2 a am)).symm
    · exact (G.card_neighborFinset_eq_degree _).trans_le (by simpa only [ac] using cap x)
  obtain ⟨y,yf⟩ := card_pos.mp (show 0<F.card by omega)
  refine ⟨⟨y,mem_compl.mpr (fun ys => ?_),eq y yf⟩,?_⟩
  · have sub : F⊆{y} := fun x xf => mem_singleton.mpr ((mem_filter.mp ys).2 x ((eq x xf).trans (eq y yf).symm))
    have n := card_le_card sub; rw [card_singleton] at n; omega
  · intro x xa dx
    have t := transfer G A {x} (disjoint_singleton_right.mpr xa) ia
      (show Independent G {x} from fun a ha b hb => by rw [mem_singleton.mp ha,mem_singleton.mp hb]; exact G.irrefl)
    rw [sum_congr (s₁:=A) rfl full,sum_const,Nat.nsmul_eq_mul,ac,sum_singleton,sum_singleton,dx,mass] at t
    have no := fun (c : V → Bool) (ok : lossOn G univ c≤34) => bad ⟨c,ok⟩
    have fail : ¬lossOn G univ (fun z => decide (z∈A∪{x}))≤34 := no _
    omega

/-- Every independent quartet of pair representatives has a common
representative neighbour; every other representative meets at least two. -/
theorem four_on {f : Lab ↪ V} {B : Finset V} (M : FrameOn G f B)
    (represented : ∀ y∈repeated G,∃ i,N G y=N G (f i)) (tri : G.CliqueFree 3)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (q : Finset Lab) (qc : q.card=4)
    (ii : ∀ i∈q,∀ j∈q,¬G.Adj (f i) (f j)) :
    (∃ k,∀ i∈q,G.Adj (f k) (f i)) ∧ (∀ i∉q,2≤(q.filter fun j => G.Adj (f i) (f j)).card) := by
  classical
  let A := onBlock G M q
  have ac : A.card=8 := by rw [show A=onBlock G M q from rfl,on_block_size,qc]
  have ia : Independent G A := by
    intro x hx y hy e
    obtain ⟨xp,xi⟩ := mem_filter.mp hx
    obtain ⟨yp,yi⟩ := mem_filter.mp hy
    exact ii _ xi _ yi ((same_adj G (M.row x xp) (M.row y yp)).mp e)
  have full (x) (m : x∈A) := M.full x (mem_filter.mp m).1
  obtain ⟨⟨y,yp,row⟩,hit⟩ := eight_full G tri order mass cap bad A ac ia full
  constructor
  · obtain ⟨j,yr⟩ := represented y yp
    refine ⟨j,fun i im => ?_⟩
    apply (same_adj G yr rfl).mp
    apply (G.mem_neighborFinset _ _).mp; rw [show G.neighborFinset y=A from row]
    exact mem_filter.mpr ⟨M.near i,by simpa only [M.section_eq] using im⟩
  · intro i im
    have xa : f i∉A := fun m => im (M.section_eq i ▸ (mem_filter.mp m).2)
    have n := hit _ xa (M.full _ (M.near i))
    rw [show A=onBlock G M q from rfl,on_mask_size] at n
    omega

theorem four {f : Lab ↪ V} (M : Frame G f) (tri : G.CliqueFree 3)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (q : Finset Lab) (qc : q.card=4)
    (ii : ∀ i∈q,∀ j∈q,¬G.Adj (f i) (f j)) :
    (∃ k,∀ i∈q,G.Adj (f k) (f i)) ∧ (∀ i∉q,2≤(q.filter fun j => G.Adj (f i) (f j)).card) :=
  four_on G (M.onPairs G) (fun y yp => ⟨M.idx y,M.row y yp⟩) tri order mass cap bad q qc ii

#print axioms eight_full
#print axioms four_on
#print axioms four
end Erdos23AdjacentNine.FullQuartet15
