import FourWingTrace14
open Finset
namespace Erdos23AdjacentNine.SubdivisionPalette14
open SingleTripleFrame14 (Lab weight)
open PairWords15 (code decode)
open FourWingPalette14 (Pos Trace entry key permits spoke Starts Covers)
def rows : Lab → ℕ := ![56, 56, 112, 67, 7, 7, 12]
def edge (i j : Lab) := (rows i).testBit j.val
def alphabet : List ℕ := [17891328, 17825792, 16842752, 16777233, 16777232, 16777217, 16777216, 1118208, 1114112, 1052672, 1048576, 69632, 65536, 4352, 4096, 273, 272, 257, 256, 17, 16, 1, 0]
def target : ℕ := 69341474
theorem sorted : alphabet.Pairwise (·≥·) := by decide +kernel
set_option maxHeartbeats 3000000 in
theorem allowed : ∀ t : Trace,(∀ i∈t,∀ j∈t,edge i j=false) → code t∈alphabet := by
  decide +kernel
set_option maxHeartbeats 4000000 in
theorem disj : ∀ n∈alphabet,∀ m∈alphabet,Disjoint (decode n) (decode m) → n &&& m=0 := by
  decide +kernel

def core (h : ℕ) := ∑ i : Lab,weight i*∑ j : Lab,if edge i j && (h.testBit i.val == h.testBit j.val) then weight j else 0
def cost (L : List ℕ) (h s g : ℕ) := core h+2*∑ i : Pos,spoke (decode (entry L i)) h (s.testBit i.val) +
  ∑ i : Pos,∑ j : Pos,if permits g i j && (s.testBit i.val == s.testBit j.val) then 1 else 0
def Certified (L : List ℕ) (g : ℕ) :=
  ∀ A : SimpleGraph Pos,A.CliqueFree 3 → Covers A g →
    ∃ h core single,Covers A h ∧ cost L core single h≤34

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

theorem leaf {L g} (core single : ℕ) (ok : cost L core single g≤34) : Certified L g :=
  fun _ _ h => ⟨g,core,single,h,ok⟩

theorem split {L g} (u v w : Pos) (neq : u≠v ∧ v≠w ∧ u≠w)
    (a : Certified L (toggle g u v)) (d : Certified L (toggle g u w))
    (f : Certified L (toggle g v w)) : Certified L g := by
  intro A tri cov
  by_cases uv : A.Adj u v
  · by_cases uw : A.Adj u w
    · have miss : ¬ A.Adj v w := fun vw => tri _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨uv,uw,vw⟩)
      exact f A tri (remove cov neq.2.1 miss)
    · exact d A tri (remove cov neq.2.2 uw)
  · exact a A tri (remove cov neq.1 uv)

def Good (L : List ℕ) := ∃ g,Starts L g ∧ Certified L g
abbrev Ticket := ℕ × ℕ × ℕ
def Group (pre : List ℕ) (n : ℕ) (A : List ℕ) (s : ℕ) :=
  ∀ L∈TraceBags15.bags n A s,Good (pre++L)
def verify (pre : List ℕ) : List (List ℕ) → List Ticket → Bool
  | [],cs => cs.isEmpty
  | _::_,[] => false
  | l::ls,(g,h,s)::cs => (decide (Starts (pre++l) g) && decide (cost (pre++l) h s g≤34)) && verify pre ls cs
private theorem verified {pre ls cs} (ok : verify pre ls cs=true) : ∀ l∈ls,Good (pre++l) := by
  induction ls generalizing cs with
  | nil => simp
  | cons x xs ih =>
    cases cs with
    | nil => simp [verify] at ok
    | cons c cs =>
      obtain ⟨g,h,s⟩ := c
      simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
      intro l m; rcases List.mem_cons.mp m with rfl|m
      · exact ⟨g,ok.1.1,leaf h s ok.1.2⟩
      · exact ih ok.2 l m
theorem closeGroup {pre n A s} (cs : List Ticket)
    (h : verify pre (TraceBags15.bags n A s) cs=true) : Group pre n A s := verified h

theorem fork {pre n a tail s} (skip : Group pre (n+1) tail s)
    (take : Group (pre++[a]) n (a::tail) (s-a)) : Group pre (n+1) (a::tail) s := by
  intro L m; rw [TraceBags15.bags_cons] at m
  split at m
  · simp at m
  · rcases List.mem_append.mp m with z|z
    · exact skip L z
    · split at z
      · obtain ⟨l,lm,rfl⟩ := List.mem_map.mp z
        simpa [List.append_assoc] using take l lm
      · simp at z

#print axioms closeGroup
end Erdos23AdjacentNine.SubdivisionPalette14
