import SubdivisionPalette14
open Finset
namespace Erdos23AdjacentNine.TripleModel14
open SingleTripleFrame14 (Lab weight)
open PairWords15 (code decode)
open FourWingPalette14 (Pos Trace entry key permits spoke Starts Covers)
open PairWords15 (digit)
open SubdivisionPalette14 (toggle)
open private remove from SubdivisionPalette14

structure Palette where
  rows : Lab → ℕ
  alphabet : List ℕ
  target : ℕ
  sorted : alphabet.Pairwise (·≥·)
  allowed : ∀ t : Trace,(∀ i∈t,∀ j∈t,(rows i).testBit j.val=false) → code t∈alphabet
  disj : ∀ n∈alphabet,∀ m∈alphabet,Disjoint (decode n) (decode m) → n &&& m=0
  packed : (∑ i : Lab,digit i*(8-∑ j : Lab,if (rows i).testBit j.val then weight j else 0))=target

variable (P : Palette)
def edge (i j : Lab) := (P.rows i).testBit j.val
def core (h : ℕ) := ∑ i : Lab,weight i*∑ j : Lab,if edge P i j && (h.testBit i.val == h.testBit j.val) then weight j else 0
def cost (L : List ℕ) (h s g : ℕ) := core P h+2*∑ i : Pos,spoke (decode (entry L i)) h (s.testBit i.val) +
  ∑ i : Pos,∑ j : Pos,if permits g i j && (s.testBit i.val == s.testBit j.val) then 1 else 0
def Certified (L : List ℕ) (g : ℕ) :=
  ∀ A : SimpleGraph Pos,A.CliqueFree 3 → Covers A g →
    ∃ h bits single,Covers A h ∧ cost P L bits single h≤34

theorem leaf {L g} (bits single : ℕ) (ok : cost P L bits single g≤34) : Certified P L g :=
  fun _ _ h => ⟨g,bits,single,h,ok⟩

theorem split {L g} (u v w : Pos) (neq : u≠v ∧ v≠w ∧ u≠w)
    (a : Certified P L (toggle g u v)) (d : Certified P L (toggle g u w))
    (f : Certified P L (toggle g v w)) : Certified P L g := by
  intro A tri cov
  by_cases uv : A.Adj u v
  · by_cases uw : A.Adj u w
    · have miss : ¬ A.Adj v w := fun vw => tri _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨uv,uw,vw⟩)
      exact f A tri (remove cov neq.2.1 miss)
    · exact d A tri (remove cov neq.2.2 uw)
  · exact a A tri (remove cov neq.1 uv)

def Good (L : List ℕ) := ∃ g,Starts L g ∧ Certified P L g
abbrev Ticket := ℕ × ℕ × ℕ
def Group (pre : List ℕ) (n : ℕ) (A : List ℕ) (s : ℕ) :=
  ∀ L∈TraceBags15.bags n A s,Good P (pre++L)
def verify (pre : List ℕ) : List (List ℕ) → List Ticket → Bool
  | [],cs => cs.isEmpty
  | _::_,[] => false
  | l::ls,(g,h,s)::cs => (decide (Starts (pre++l) g) && decide (cost P (pre++l) h s g≤34)) && verify pre ls cs
private theorem verified {pre ls cs} (ok : verify P pre ls cs=true) : ∀ l∈ls,Good P (pre++l) := by
  induction ls generalizing cs with
  | nil => simp
  | cons x xs ih =>
    cases cs with
    | nil => simp [verify] at ok
    | cons c cs =>
      obtain ⟨g,h,s⟩ := c
      simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
      intro l m; rcases List.mem_cons.mp m with rfl|m
      · exact ⟨g,ok.1.1,leaf P h s ok.1.2⟩
      · exact ih ok.2 l m
theorem closeGroup {pre n A s} (cs : List Ticket)
    (h : verify P pre (TraceBags15.bags n A s) cs=true) : Group P pre n A s := verified P h

theorem fork {pre n a tail s} (skip : Group P pre (n+1) tail s)
    (take : Group P (pre++[a]) n (a::tail) (s-a)) : Group P pre (n+1) (a::tail) s := by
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
end Erdos23AdjacentNine.TripleModel14
