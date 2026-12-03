import PairFrame14
open Finset
namespace Erdos23AdjacentNine.PairPalette14
open PairFrame14 (Lab)
abbrev Pos := Fin 6
abbrev Trace := Finset Lab
def digit (i : Lab) : ℕ := 16^i.val
def code (t : Trace) : ℕ := ∑ i : Lab,if i∈t then digit i else 0
def decode (n : ℕ) : Trace := univ.filter fun i => n.testBit (4*i.val)
theorem inverse : ∀ t : Trace,decode (code t)=t := by decide +kernel
def entry (L : List ℕ) (i : Pos) := L[i.val]?.getD 0
def key (i j : Pos) :=
  let a := min i.val j.val
  let b := max i.val j.val
  a*(11-a)/2+b-a-1
def permits (g : ℕ) (i j : Pos) := decide (i≠j) && g.testBit (key i j)
def spoke (t : Trace) (h : ℕ) (s : Bool) := ∑ i : Lab,if i∈t ∧ h.testBit i.val=s then 2 else 0
def Starts (L : List ℕ) (g : ℕ) := ∀ i j : Pos,i≠j → entry L i &&& entry L j=0 → permits g i j=true
instance (L g) : Decidable (Starts L g) := by unfold Starts; infer_instance
def Covers (A : SimpleGraph Pos) (g : ℕ) := ∀ i j,A.Adj i j → permits g i j=true

def rows : Fin 6 → Lab → ℕ := ![
  ![14, 49, 81, 161, 134, 74, 164, 88],
  ![30, 225, 225, 33, 65, 14, 22, 6],
  ![30, 225, 97, 97, 129, 14, 14, 18],
  ![30, 225, 97, 161, 65, 14, 22, 10],
  ![30, 97, 97, 161, 129, 14, 134, 88],
  ![30, 97, 97, 129, 129, 134, 134, 120]]
def edge (k : Fin 6) (i j : Lab) := (rows k i).testBit j.val
def alphabet : Fin 6 → List ℕ := ![
  [269484288, 269484033, 269484032, 268435728, 268435712, 268435472, 268435457, 268435456, 16846848, 16842753, 16842752, 16781328, 16781312, 16777232, 16777217, 16777216, 1114113, 1114112, 1048832, 1048577, 1048576, 69632, 65537, 65536, 4368, 4352, 4112, 4096, 272, 256, 16, 1, 0],
  [286261249, 286261248, 285216768, 285212673, 285212672, 269549568, 269484033, 269484032, 268505088, 268500992, 268439552, 268435457, 268435456, 17825793, 17825792, 16781312, 16777217, 16777216, 1114112, 1048577, 1048576, 69904, 69888, 69648, 69632, 65808, 65792, 65552, 65536, 4368, 4352, 4112, 4096, 272, 256, 16, 1, 0],
  [286261249, 286261248, 285212673, 285212672, 269484033, 269484032, 268439808, 268439552, 268435712, 268435457, 268435456, 17891328, 17825793, 17825792, 16842752, 16777217, 16777216, 1114112, 1048577, 1048576, 69904, 69888, 69648, 69632, 65808, 65792, 65552, 65536, 4368, 4352, 4112, 4096, 272, 256, 16, 1, 0],
  [286261249, 286261248, 285212673, 285212672, 269549568, 269484033, 269484032, 268501248, 268500992, 268435712, 268435457, 268435456, 17825793, 17825792, 16781312, 16777217, 16777216, 1114112, 1048577, 1048576, 69904, 69888, 69648, 69632, 65808, 65792, 65552, 65536, 4368, 4352, 4112, 4096, 272, 256, 16, 1, 0],
  [269484033, 269484032, 268435728, 268435712, 268435472, 268435457, 268435456, 17891328, 17825793, 17825792, 16846848, 16842752, 16781312, 16777217, 16777216, 1114112, 1048577, 1048576, 69904, 69888, 69648, 69632, 65808, 65792, 65552, 65536, 4368, 4352, 4112, 4096, 272, 256, 16, 1, 0],
  [268435728, 268435712, 268435472, 268435457, 268435456, 17895424, 17891328, 17829888, 17825793, 17825792, 16846848, 16842752, 16781312, 16777217, 16777216, 1118208, 1114112, 1052672, 1048577, 1048576, 69904, 69888, 69648, 69632, 65808, 65792, 65552, 65536, 4368, 4352, 4112, 4096, 272, 256, 16, 1, 0]]
def target : Fin 6 → ℕ := ![572662306, 1109671936, 1109664256, 1109664256, 572793376, 35930656]
theorem sorted (k : Fin 6) : (alphabet k).Pairwise (·≥·) := by fin_cases k <;> decide +kernel
set_option maxHeartbeats 3000000 in
theorem allowed (k : Fin 6) : ∀ t : Trace,(∀ i∈t,∀ j∈t,edge k i j=false) → code t∈alphabet k := by
  fin_cases k <;> decide +kernel
set_option maxHeartbeats 4000000 in
theorem disj (k : Fin 6) : ∀ n∈alphabet k,∀ m∈alphabet k,Disjoint (decode n) (decode m) → n &&& m=0 := by
  fin_cases k <;> decide +kernel

def core (k : Fin 6) (h : ℕ) := ∑ i : Lab,2*∑ j : Lab,if edge k i j && (h.testBit i.val == h.testBit j.val) then 2 else 0
def cost (k : Fin 6) (L : List ℕ) (h s g : ℕ) := core k h+2*∑ i : Pos,spoke (decode (entry L i)) h (s.testBit i.val) +
  ∑ i : Pos,∑ j : Pos,if permits g i j && (s.testBit i.val == s.testBit j.val) then 1 else 0
def Good (k : Fin 6) (L : List ℕ) := ∃ g h s,Starts L g ∧ cost k L h s g≤34
abbrev Ticket := ℕ × ℕ × ℕ
def Group (k : Fin 6) (pre : List ℕ) (n : ℕ) (A : List ℕ) (s : ℕ) :=
  ∀ L∈TraceBags15.bags n A s,Good k (pre++L)
def verify (k : Fin 6) (pre : List ℕ) : List (List ℕ) → List Ticket → Bool
  | [],cs => cs.isEmpty
  | _::_,[] => false
  | l::ls,(g,h,s)::cs => (decide (Starts (pre++l) g) && decide (cost k (pre++l) h s g≤34)) && verify k pre ls cs
private theorem verified {k pre ls cs} (ok : verify k pre ls cs=true) : ∀ l∈ls,Good k (pre++l) := by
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
theorem closeGroup {k pre n A s} (cs : List Ticket)
    (h : verify k pre (TraceBags15.bags n A s) cs=true) : Group k pre n A s := verified h

theorem fork {k pre n a tail s} (skip : Group k pre (n+1) tail s)
    (take : Group k (pre++[a]) n (a::tail) (s-a)) : Group k pre (n+1) (a::tail) s := by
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
end Erdos23AdjacentNine.PairPalette14
