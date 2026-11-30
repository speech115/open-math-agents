import Residual22LowDegreeData
import Mathlib.Data.Fintype.EquivFin

namespace Erdos23Residual22
theorem bitAdj_swap (c i j : ℕ) : bitAdj c i j = bitAdj c j i := by
  simp only [bitAdj,max_comm i j,min_comm i j,(ne_comm : i ≠ j ↔ j ≠ i)]

theorem newAdj_swap (c s n i j : ℕ) : newAdj c s n i j = newAdj c s n j i := by
  by_cases a : i < n <;> by_cases b : j < n <;> simp [newAdj,a,b,bitAdj_swap c i j]

def halfCheck (C : CensusSpec) (n k : ℕ) : Bool :=
  let g := C.graph n k
  let row := C.row n k
  row.all (halfStep C n g) &&
    (List.range (2^n)).all fun s => !(admits C n g s) || row.any (fun r => stepMask C r == s)

theorem half_expand (C : CensusSpec) (n k s : ℕ) (ok : halfCheck C n k = true)
    (hs : s < 2^n) (can : admits C n (C.graph n k) s = true) :
    ∃ (h : Fin (C.size (n+1))) (p : Fin (n+1) ≃ Fin (n+1)),
      C.graph (n+1) h % 32 = C.graph n k % 32 + maskDegree n s ∧
      ∀ i j : Fin (n+1), newAdj (C.graph n k / 32) s n i j =
        bitAdj (C.graph (n+1) h / 32) (p i) (p j) := by
  change (_ && _) = true at ok
  simp only [Bool.and_eq_true] at ok
  have hit := List.all_eq_true.mp ok.2 s (List.mem_range.mpr hs)
  simp only [can,Bool.not_true,Bool.false_or] at hit
  obtain ⟨r,member,sm⟩ := List.any_eq_true.mp hit
  have same : stepMask C r = s := beq_iff_eq.mp sm
  have valid := List.all_eq_true.mp ok.1 r member
  simp only [halfStep,Bool.and_eq_true,decide_eq_true_eq,same] at valid
  let h : Fin (C.size (n+1)) := ⟨stepTarget C n r,valid.1.1⟩
  have each (i : Fin (n+1)) := List.all_eq_true.mp valid.2 i.val (List.mem_range.mpr i.isLt)
  have bound (i : Fin (n+1)) : stepVertex C n r i < n+1 := by
    have pair := each i
    simp only [Bool.and_eq_true,decide_eq_true_eq] at pair
    exact pair.1
  let v (i : Fin (n+1)) : Fin (n+1) := ⟨stepVertex C n r i,bound i⟩
  have below (i j : Fin (n+1)) (lt : j.val < i.val) :
      stepVertex C n r i ≠ stepVertex C n r j ∧
      newAdj (C.graph n k / 32) s n i j = bitAdj (C.graph (n+1) h / 32) (v i) (v j) := by
    have pair := each i
    simp only [Bool.and_eq_true] at pair
    exact of_decide_eq_true (List.all_eq_true.mp pair.2 j.val (List.mem_range.mpr lt))
  have sides (i j : Fin (n+1)) :
      (stepVertex C n r i = stepVertex C n r j → i.val = j.val) ∧
      newAdj (C.graph n k / 32) s n i j = bitAdj (C.graph (n+1) h / 32) (v i) (v j) := by
    rcases lt_trichotomy i.val j.val with lt | eq | gt
    · obtain ⟨distinct,rel⟩ := below j i lt
      refine ⟨fun same => (distinct same.symm).elim,?_⟩
      exact (newAdj_swap _ _ _ _ _).trans (rel.trans (bitAdj_swap _ _ _))
    · obtain rfl := Fin.ext eq
      refine ⟨fun _ => rfl,?_⟩
      by_cases a : i.val < n <;> simp [newAdj,bitAdj,a]
    · obtain ⟨distinct,rel⟩ := below i j gt
      exact ⟨fun same => (distinct same).elim,rel⟩
  have inj : Function.Injective v := fun i j eq => Fin.ext ((sides i j).1 (congrArg Fin.val eq))
  let p := Equiv.ofBijective v ⟨inj,Finite.surjective_of_injective inj⟩
  exact ⟨h,p,valid.1.2,fun i j => (sides i j).2⟩


theorem terminalCheck_sound (C : CensusSpec) (last : C.lastParent = 10) (k : ℕ)
    (h : terminalCheck C k = true) : halfCheck C 10 k = true := by
  change (_ && _) = true at h ⊢
  rw [Bool.and_eq_true] at h ⊢
  refine ⟨h.1,List.all_eq_true.mpr ?_⟩
  intro s mem
  cases eq : admits C 10 (C.graph 10 k) s with
  | false => simp
  | true =>
    have bound := eq
    simp only [admits,Bool.and_eq_true,decide_eq_true_eq] at bound
    have mass := bound.1.2.1 last.symm
    have degree : maskDegree 10 s = C.finalEdges - C.graph 10 k % 32 := by omega
    have inside := maskSeen_mem s (List.mem_range.mp mem)
    rw [degree] at inside
    have allowed := List.all_eq_true.mp h.2 s inside
    simpa only [eq,Bool.not_true,Bool.false_or] using allowed
/-- Every admissible extension to 22 edges from one of the listed parents
with at least 20 edges is isomorphic to a listed child on eleven vertices. -/
theorem low_degree_extension (k : Fin 424) (s : Nat) (hs : s < 1024)
    (small : maskDegree 10 s ≤ 2)
    (edgeCount : packedGraphValue parentGraphBits k % 32 + maskDegree 10 s = 22)
    (independent : maskIndependent 10 (packedGraphValue parentGraphBits k / 32) s = true) :
    ∃ (h : Fin 698) (p : Fin 11 ≃ Fin 11),
      packedGraphValue childGraphBits h % 32 = 22 ∧
      ∀ i j : Fin 11, newAdj (packedGraphValue parentGraphBits k / 32) s 10 i j =
        bitAdj (packedGraphValue childGraphBits h / 32) (p i) (p j) := by
  have mass : 20 ≤ packedGraphValue parentGraphBits k % 32 := by omega
  have legal : admits termSpec 10 (packedGraphValue parentGraphBits k) s = true := by
    simp only [admits,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨⟨?_,fun _ => edgeCount,?_⟩,independent⟩
    · change 22 ≤ _
      omega
    · change 11 * maskDegree 10 s ≤ 2 * (packedGraphValue parentGraphBits k % 32 + maskDegree 10 s)
      omega
  obtain ⟨h,p,weight,rel⟩ := half_expand termSpec 10 k s
    (terminalCheck_sound termSpec rfl k (lowDegreeCovered k mass)) hs legal
  have yes := legal
  simp only [admits, Bool.and_eq_true, decide_eq_true_eq] at yes
  exact ⟨h,p,weight.trans (yes.1.2.1 rfl),rel⟩

#print axioms low_degree_extension
end Erdos23Residual22
