import BalancedRows85

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.BalancedFive85
open BalancedHoles85 (Layout extra)
open private mask Independent from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem small_parameters (u v h : ℕ) (hu : 2≤u) (hv : 2≤v) (u5 : u<5) (v5 : v<5)
    (e : h+u*v=1+u+v) : u+v≤5 ∧ h≤1 ∧ (h=1 → u=2 ∧ v=2) := by
  interval_cases u <;> interval_cases v <;> omega

/-- When z meets both shores at least twice, the only possible mixed
independent five-set is the union of its two neighbour sets. Such a set
requires that the missing rectangle account for every missing pair. -/
theorem five {B X Y : Finset V} {z : V} (L : Layout G B X Y z)
    (ux : 2≤(mask G X z).card) (vy : 2≤(mask G Y z).card)
    (S : Finset V) (sb : S⊆B) (ind : Independent G S) (size : S.card=5) :
    S=X ∨ S=Y ∨ ((extra G X Y z).card=0 ∧ S=mask G X z∪mask G Y z) := by
  classical
  let U := mask G X z
  let W := mask G Y z
  let D := extra G X Y z
  let P := S∩X
  let Q := S∩Y
  have ⟨total,small,one⟩ := small_parameters U.card W.card D.card ux vy L.uxlt L.vylt L.count
  have loc := congrArg (fun R : Finset V => S∩R) L.cover
  simp only [inter_union_distrib_left,inter_eq_left.mpr sb] at loc
  change (P∪Q)∪(S∩{z})=S at loc
  have dis : Disjoint P Q := L.dis.mono inter_subset_right inter_subset_right
  have dz : Disjoint (P∪Q) (S∩{z}) := by
    refine disjoint_left.mpr fun x h j => L.out ?_
    have eq := mem_singleton.mp (mem_inter.mp j).2
    rw [←eq]
    rcases mem_union.mp h with m|m
    · exact mem_union_left _ (mem_inter.mp m).2
    · exact mem_union_right _ (mem_inter.mp m).2
  have cnt := card_union_of_disjoint dz
  rw [loc,card_union_of_disjoint dis,size] at cnt
  have prod : (P\U) ×ˢ Q⊆D := by
    rintro ⟨x,y⟩ h
    obtain ⟨xx,yy⟩ := mem_product.mp h
    obtain ⟨px,nu⟩ := mem_sdiff.mp xx
    exact (BalancedRows85.missing G (z:=z) (mem_inter.mp px).2 (mem_inter.mp yy).2
      (ind x (mem_inter.mp px).1 y (mem_inter.mp yy).1)).resolve_left (fun j => nu j.1)
  have prod' : P ×ˢ (Q\W)⊆D := by
    rintro ⟨x,y⟩ h
    obtain ⟨xx,yy⟩ := mem_product.mp h
    obtain ⟨qy,nw⟩ := mem_sdiff.mp yy
    exact (BalancedRows85.missing G (z:=z) (mem_inter.mp xx).2 (mem_inter.mp qy).2
      (ind x (mem_inter.mp xx).1 y (mem_inter.mp qy).1)).resolve_left (fun j => nw j.2)
  have b1 := card_le_card prod; have b2 := card_le_card prod'
  rw [card_product] at b1 b2
  have sp : P.card≤(P\U).card+U.card := by
    have := card_le_card (show P⊆(P\U)∪U by intro x xm; by_cases h : x∈U; exact mem_union_right _ h; exact mem_union_left _ (mem_sdiff.mpr ⟨xm,h⟩))
    exact this.trans (card_union_le _ _)
  have sq : Q.card≤(Q\W).card+W.card := by
    have := card_le_card (show Q⊆(Q\W)∪W by intro x xm; by_cases h : x∈W; exact mem_union_right _ h; exact mem_union_left _ (mem_sdiff.mpr ⟨xm,h⟩))
    exact this.trans (card_union_le _ _)
  by_cases zs : z∈S
  · have zz : S∩{z}={z} := inter_eq_right.mpr (singleton_subset_iff.mpr zs)
    rw [zz,card_singleton] at cnt
    have off (R : Finset V) : (S∩R)\mask G R z=S∩R := by
      apply sdiff_eq_left.mpr; apply Finset.disjoint_left.mpr
      intro x xs xm
      exact ind z zs x (mem_inter.mp xs).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp xm).1)
    have a : P.card+U.card≤5 := by
      have dd := disjoint_left.mpr (fun x (xs : x∈P) (xm : x∈U) => ind z zs x (mem_inter.mp xs).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp xm).1))
      have inc : P∪U⊆X := union_subset inter_subset_right inter_subset_right
      simpa only [card_union_of_disjoint dd,L.left_size] using card_le_card inc
    have b : Q.card+W.card≤5 := by
      have dd := disjoint_left.mpr (fun x (xs : x∈Q) (xm : x∈W) => ind z zs x (mem_inter.mp xs).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp xm).1))
      have inc : Q∪W⊆Y := union_subset inter_subset_right inter_subset_right
      simpa only [card_union_of_disjoint dd,L.right_size] using card_le_card inc
    have eq : P\U=P := off X
    rw [eq] at b1
    change 2≤U.card at ux; change 2≤W.card at vy
    have ppos : 1≤P.card := by omega
    have qpos : 1≤Q.card := by omega
    have pa := Nat.mul_le_mul_left P.card qpos
    have qa := Nat.mul_le_mul_right Q.card ppos
    simp only [mul_one,one_mul] at pa qa
    omega
  · have zz : S∩{z}=∅ := by ext x; simp only [mem_inter,mem_singleton,notMem_empty,iff_false]; rintro ⟨xs,rfl⟩; exact zs xs
    rw [zz,union_empty] at loc
    rw [zz,card_empty] at cnt
    by_cases pe : P=∅
    · rw [pe,empty_union] at loc
      exact Or.inr (Or.inl (eq_of_subset_of_card_le (loc ▸ (inter_subset_right : Q⊆Y)) (by rw [size,L.right_size])))
    by_cases qe : Q=∅
    · rw [qe,union_empty] at loc
      exact Or.inl (eq_of_subset_of_card_le (loc ▸ (inter_subset_right : P⊆X)) (by rw [size,L.left_size]))
    have pp : 1≤P.card := card_pos.mpr (nonempty_iff_ne_empty.mpr pe)
    have qp : 1≤Q.card := card_pos.mpr (nonempty_iff_ne_empty.mpr qe)
    by_cases empty : D.card=0
    · have a : (P\U).card=0 := by simpa [empty,Nat.mul_eq_zero,show Q.card≠0 by omega] using b1
      have b : (Q\W).card=0 := by simpa [empty,Nat.mul_eq_zero,show P.card≠0 by omega] using b2
      have sub : S⊆U∪W := loc ▸ union_subset_union (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp a))
        (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp b))
      exact Or.inr (Or.inr ⟨empty,eq_of_subset_of_card_le sub ((card_union_le U W).trans (by omega))⟩)
    · obtain ⟨us,ws⟩ := one (by omega)
      have p1 := Nat.mul_le_mul_left (P\U).card qp
      have q1 := Nat.mul_le_mul_right (Q\W).card pp
      simp only [mul_one,one_mul] at p1 q1
      by_cases p3 : 3≤P.card
      · have d : 1≤(P\U).card := by omega
        have j := Nat.mul_le_mul_right Q.card d
        simp only [one_mul] at j; omega
      · have d : 1≤(Q\W).card := by omega
        have j := Nat.mul_le_mul_left P.card d
        simp only [mul_one] at j; omega

#print axioms five
end Erdos23AdjacentNine.BalancedFive85
