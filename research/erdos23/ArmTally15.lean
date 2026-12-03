import ArmCounts15
import ArmTraceLabels15
open Finset
open scoped Classical
namespace Erdos23AdjacentNine.ArmTally15
open ArmTraceLabels15 ArmCounts15
open private six_sum from FiveTotals16

def entry (c : Counts) (r : I) := ![c.empty,c.i,c.j,c.k,c.ik,c.jk] r
def size (r : I) : ℕ := ![0,1,1,1,2,2] r
def can (r s : I) : Bool :=
  ![![true,true,true,true,true,true],![true,false,true,true,false,true],
    ![true,true,false,true,true,false],![true,true,true,false,false,false],
    ![true,false,true,false,false,false],![true,true,false,false,false,false]] r s

theorem size_eq : ∀ r,(template r).card=size r := by decide +kernel
theorem can_iff : ∀ r s,Disjoint (template r) (template s) ↔ can r s=true := by decide +kernel

def counts {V : Type*} (A : Finset V) (l : V → I) : Counts :=
  let h := fun r => (A.filter fun x => l x=r).card
  ⟨h 0,h 1,h 2,h 3,h 4,h 5⟩

variable {V : Type*} (A : Finset V) (l : V → I)

theorem occurrence (r : I) : entry (counts A l) r=(A.filter (fun x => l x=r)).card := by
  fin_cases r <;> rfl

private theorem weighted (h : I → ℕ) :
    (∑ x∈A,h (l x))=∑ r,entry (counts A l) r*h r := by
  rw [←sum_fiberwise A l (fun x => h (l x))]
  apply sum_congr rfl
  intro r _
  rw [sum_congr (s₁:=A.filter (fun x => l x=r)) rfl (fun x hx => congrArg h (mem_filter.mp hx).2),
    sum_const,Nat.nsmul_eq_mul,occurrence]

private theorem count_if (b : I → Bool) :
    (A.filter (fun x => b (l x)=true)).card=∑ r,entry (counts A l) r*(if b r=true then 1 else 0) := by
  have h := weighted A l (fun r => if b r=true then 1 else 0)
  simpa only [sum_boole,Nat.cast_id] using h

theorem total_eq : total (counts A l)=A.card := by
  have h := weighted A l (fun _ => 1)
  rw [six_sum] at h
  simpa [total,entry] using h.symm

theorem weight_eq : (∑ x∈A,size (l x))=weight (counts A l) := by
  rw [weighted,six_sum]
  simp [entry,size,weight]
  omega

theorem support_eq : (A.image l).card=support (counts A l) := by
  classical
  have mem (r : I) : r∈A.image l ↔ 0<entry (counts A l) r := by
    rw [occurrence,card_pos,Finset.Nonempty]
    simp only [mem_image,mem_filter]
  have h : (∑ r : I,if r∈A.image l then 1 else 0)=(A.image l).card := by simp only [sum_boole,Nat.cast_id,filter_mem_eq_inter,univ_inter]
  rw [six_sum] at h
  simp only [mem] at h
  exact h.symm

theorem compatible_eq (r : I) : (A.filter (fun x => can r (l x)=true)).card=entry (compatible (counts A l)) r := by
  rw [count_if,six_sum]
  let c := counts A l
  fin_cases r
  · change c.empty*1+c.i*1+c.j*1+c.k*1+c.ik*1+c.jk*1=c.empty+c.i+c.j+c.k+c.ik+c.jk
    simp only [Nat.mul_one]
  · change c.empty*1+c.i*0+c.j*1+c.k*1+c.ik*0+c.jk*1=c.empty+c.j+c.k+c.jk
    simp only [Nat.mul_one,Nat.mul_zero,Nat.add_zero]
  · change c.empty*1+c.i*1+c.j*0+c.k*1+c.ik*1+c.jk*0=c.empty+c.i+c.k+c.ik
    simp only [Nat.mul_one,Nat.mul_zero,Nat.add_zero]
  · change c.empty*1+c.i*1+c.j*1+c.k*0+c.ik*0+c.jk*0=c.empty+c.i+c.j
    simp only [Nat.mul_one,Nat.mul_zero,Nat.add_zero]
  · change c.empty*1+c.i*0+c.j*1+c.k*0+c.ik*0+c.jk*0=c.empty+c.j
    simp only [Nat.mul_one,Nat.mul_zero,Nat.add_zero]
  · change c.empty*1+c.i*1+c.j*0+c.k*0+c.ik*0+c.jk*0=c.empty+c.i
    simp only [Nat.mul_one,Nat.mul_zero,Nat.add_zero]

theorem across_eq (b : Counts) : (∑ x∈A,entry (compatible b) (l x))=across (counts A l) b := by
  rw [weighted,six_sum]
  rfl

theorem fits_of_bounds (a b : Counts)
    (cap : ∀ r : I,0<entry a r → size r+entry (compatible b) r≤5) : fits a b=true := by
  have one (r : I) : entry a r=0 ∨ size r+entry (compatible b) r≤5 := by
    by_cases h : entry a r=0
    · exact Or.inl h
    · exact Or.inr (cap r (Nat.pos_of_ne_zero h))
  have h0 := one 0
  have h1 := one 1
  have h2 := one 2
  have h3 := one 3
  have h4 := one 4
  have h5 := one 5
  change a.empty=0 ∨ 0+(compatible b).empty≤5 at h0
  change a.i=0 ∨ 1+(compatible b).i≤5 at h1
  change a.j=0 ∨ 1+(compatible b).j≤5 at h2
  change a.k=0 ∨ 1+(compatible b).k≤5 at h3
  change a.ik=0 ∨ 2+(compatible b).ik≤5 at h4
  change a.jk=0 ∨ 2+(compatible b).jk≤5 at h5
  simp only [fits,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
  omega

#print axioms compatible_eq
end Erdos23AdjacentNine.ArmTally15
