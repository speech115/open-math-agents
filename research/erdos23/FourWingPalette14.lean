import SingleTripleFrame14
open Finset
namespace Erdos23AdjacentNine.FourWingPalette14
open SingleTripleFrame14 (Lab weight)
open PairWords15 (digit code decode inverse)
abbrev Pos := Fin 7
abbrev Trace := Finset Lab
def entry (L : List ℕ) (i : Pos) := L[i.val]?.getD 0
def key (i j : Pos) :=
  let a := min i.val j.val
  let b := max i.val j.val
  a*(13-a)/2+b-a-1
def permits (g : ℕ) (i j : Pos) := decide (i≠j) && g.testBit (key i j)
def spoke (t : Trace) (h : ℕ) (s : Bool) := ∑ i : Lab,if i∈t ∧ h.testBit i.val=s then weight i else 0
def Starts (L : List ℕ) (g : ℕ) := ∀ i j : Pos,i≠j → entry L i &&& entry L j=0 → permits g i j=true
instance (L g) : Decidable (Starts L g) := by unfold Starts; infer_instance
def Covers (A : SimpleGraph Pos) (g : ℕ) := ∀ i j,A.Adj i j → permits g i j=true

def rows : Lab → ℕ := ![80, 80, 96, 96, 35, 28, 15]
def edge (i j : Lab) := (rows i).testBit j.val
def alphabet : List ℕ := [17825792, 16842752, 16777216, 1048593, 1048592, 1048577, 1048576, 69888, 69632, 65792, 65536, 4369, 4368, 4353, 4352, 4113, 4112, 4097, 4096, 273, 272, 257, 256, 17, 16, 1, 0]
def target : ℕ := 2241331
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
def Good (L : List ℕ) := ∃ g h s,Starts L g ∧ cost L h s g≤34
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
      · exact ⟨g,h,s,ok.1⟩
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
end Erdos23AdjacentNine.FourWingPalette14
