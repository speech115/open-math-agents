import PentagonDeficit

/-! Finite deficit certificate on the four vertices with one cycle neighbour. -/
open Finset
namespace Erdos23AdjacentNine.SingleEdgeModel

def pos (b : Bool) : Fin 4 → Fin 5 := if b then ![1,2,3,4] else ![1,2,4,4]
def singles (b : Bool) : Fin 5 → ℕ := if b then ![0,1,1,1,1] else ![0,1,1,0,2]
def widths (b : Bool) : Fin 5 → ℕ := if b then ![4,4,3,3,4] else ![3,4,4,3,4]
def fstEnd : Fin 6 → Fin 4 := ![0,0,0,1,1,2]
def sndEnd : Fin 6 → Fin 4 := ![1,2,3,2,3,3]
def inside (i t : Fin 5) : Prop := t≠i+2 ∧ t≠i+3
instance (i t : Fin 5) : Decidable (inside i t) := inferInstanceAs (Decidable (_ ∧ _))
def interior (b : Bool) (M : Finset (Fin 6)) (i : Fin 5) :=
  M.filter fun e => inside i (pos b (fstEnd e)) ∧ inside i (pos b (sndEnd e))
def singleDeg (M : Finset (Fin 6)) (v : Fin 4) := (M.filter fun e => fstEnd e=v ∨ sndEnd e=v).card
def valid (b : Bool) (M : Finset (Fin 6)) := ∀ v : Fin 4,
  singles b (pos b v)+(interior b M (pos b v)).card≤2
instance (b : Bool) (M : Finset (Fin 6)) : Decidable (valid b M) := inferInstanceAs (Decidable (∀ _,_))
def flank (b : Bool) (i : Fin 5) (l : Fin 5 → ℕ) : ℕ :=
  let j := i+2
  let k := i-2
  max (widths b j-1+l k) (max (widths b k-1+l j) (2+l j+l k))
def bound (b : Bool) (M : Finset (Fin 6)) (l : Fin 5 → ℕ) (v : Fin 4) : ℕ :=
  let i := pos b v
  3-singles b i-(interior b M i).card+singleDeg M v+flank b i l
def required (b : Bool) (M : Finset (Fin 6)) (l : Fin 5 → ℕ) :=
  let d (v : Fin 4) := 8-bound b M l v
  d 0+d 1+max (if b then 0 else 1) (d 2+d 3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem tables : ∀ (a b c d e : Fin 5),a.val+b.val+c.val+d.val+e.val≤4 →
    ∀ (p : Bool) (M : Finset (Fin 6)),valid p M →
    4<a.val+b.val+c.val+d.val+e.val+required p M ![a.val,b.val,c.val,d.val,e.val] := by decide

/-- Every admissible four-vertex edge set requires more than the four
available units of degree deficit. -/
theorem certificate (p : Bool) (M : Finset (Fin 6)) (l : Fin 5 → ℕ)
    (hm : valid p M) (hl : (∑ i,l i)≤4) : 4<(∑ i,l i)+required p M l := by
  have cap (i) : l i≤4 := (single_le_sum (s:=univ) (f:=l) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hl
  let a (i) : Fin 5 := ⟨l i,by have := cap i; omega⟩
  have sum : (∑ i,l i)=(a 0).val+(a 1).val+(a 2).val+(a 3).val+(a 4).val := by simp [Fin.sum_univ_succ,a,Nat.add_assoc]
  have eq : ![(a 0).val,(a 1).val,(a 2).val,(a 3).val,(a 4).val]=l := by funext i; fin_cases i <;> rfl
  exact (sum.symm ▸ eq ▸ tables _ _ _ _ _ (sum ▸ hl) p M hm)

#print axioms certificate
end Erdos23AdjacentNine.SingleEdgeModel
