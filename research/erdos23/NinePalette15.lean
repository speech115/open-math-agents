import FiveNineForms15
open Finset
namespace Erdos23AdjacentNine.NinePalette15
open PairWords15 (Lab Pos Trace code decode entry spoke permits Starts)

def edge (k : Fin 5) (i j : Lab) := (FiveNineForms15.rows k i).testBit j.val
def alphabet : Fin 5 → List ℕ := ![
  [17891328, 17825793, 17825792, 16846848, 16842752, 16781312, 16777217, 16777216, 1114112, 1048577, 1048576, 69904, 69888, 69648, 69632, 65808, 65792, 65552, 65536, 4368, 4352, 4112, 4096, 272, 256, 16, 1, 0],
  [17825793, 17825792, 16781568, 16781312, 16777472, 16777217, 16777216, 1114112, 1048577, 1048576, 69904, 69888, 69648, 69632, 65808, 65792, 65552, 65536, 4368, 4352, 4112, 4096, 272, 256, 16, 1, 0],
  [16777488, 16777472, 16777232, 16777217, 16777216, 1118208, 1114112, 1052672, 1048577, 1048576, 69904, 69888, 69648, 69632, 65808, 65792, 65552, 65536, 4368, 4352, 4112, 4096, 272, 256, 16, 1, 0],
  [17825793, 17825792, 16777488, 16777472, 16777232, 16777217, 16777216, 1118208, 1114113, 1114112, 1052672, 1048577, 1048576, 69632, 65537, 65536, 4368, 4352, 4112, 4096, 272, 256, 16, 1, 0],
  [16846848, 16842753, 16842752, 16781328, 16781312, 16777232, 16777217, 16777216, 1114113, 1114112, 1048832, 1048577, 1048576, 69632, 65537, 65536, 4368, 4352, 4112, 4096, 272, 256, 16, 1, 0]]
def target : Fin 5 → ℕ := ![69616160, 69485600, 35931200, 71451170, 69485090]
theorem sorted (k : Fin 5) : (alphabet k).Pairwise (·≥·) := by fin_cases k <;> decide +kernel
set_option maxHeartbeats 3000000 in
theorem allowed (k : Fin 5) : ∀ t : Trace,(∀ i∈t,∀ j∈t,edge k i j=false) → code t∈alphabet k := by
  fin_cases k <;> decide +kernel
set_option maxHeartbeats 4000000 in
theorem disj (k : Fin 5) : ∀ n∈alphabet k,∀ m∈alphabet k,Disjoint (decode n) (decode m) → n &&& m=0 := by
  fin_cases k <;> decide +kernel

def core (k : Fin 5) (h : ℕ) := ∑ i : Lab,2*∑ j : Lab,if edge k i j && (h.testBit i.val == h.testBit j.val) then 2 else 0
def cost (k : Fin 5) (L : List ℕ) (h s g : ℕ) := core k h+2*∑ i : Pos,spoke (decode (entry L i)) h (s.testBit i.val) +
  ∑ i : Pos,∑ j : Pos,if permits g i j && (s.testBit i.val == s.testBit j.val) then 1 else 0
def Good (k : Fin 5) (L : List ℕ) := ∃ g h s,Starts L g ∧ cost k L h s g≤34
abbrev Ticket := ℕ × ℕ × ℕ
def Group (k : Fin 5) (pre : List ℕ) (n : ℕ) (A : List ℕ) (s : ℕ) :=
  ∀ L∈TraceBags15.bags n A s,Good k (pre++L)
def verify (k : Fin 5) (pre : List ℕ) : List (List ℕ) → List Ticket → Bool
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
end Erdos23AdjacentNine.NinePalette15
