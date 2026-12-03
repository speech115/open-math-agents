import SixCycleSides16

/-! Number pairs of low vertices and representatives without picking an
order on the underlying graph. -/
open Finset
open scoped Classical
namespace Erdos23AdjacentNine.SixCycleNames16
open SixCycleQuot16 (indexed)
variable {V : Type*}

theorem pair_with (A : Finset V) (ac : A.card=2) (a : V) (am : a∈A) :
    ∃ b,a≠b ∧ A={a,b} := by
  obtain ⟨x,y,xy,h⟩ := card_eq_two.mp ac
  rw [h,mem_insert,mem_singleton] at am
  rcases am with rfl|rfl
  · exact ⟨y,xy,h⟩
  · exact ⟨x,xy.symm,h.trans (pair_comm ..)⟩

private theorem image4 (a b c d : V) : univ.image ![a,b,c,d]={a,b,c,d} := by
  rw [show (univ : Finset (Fin 4))={0,1,2,3} by decide]; simp

private theorem image6 (a b c d e f : V) : univ.image ![a,b,c,d,e,f]={a,b,c,d,e,f} := by
  rw [show (univ : Finset (Fin 6))={0,1,2,3,4,5} by decide]; simp

theorem name_rows (X Y I U : Finset V) (xc : X.card=2) (yc : Y.card=2)
    (u v : V) (iso : I={u,v}) (cover : X∪Y∪I=U) (uc : U.card=6) :
    ∃ row : Fin 6 ↪ V,univ.map row=U ∧ row 0∈X ∧ row 1∈X ∧ row 2∈Y ∧ row 3∈Y ∧ row 4=u ∧ row 5=v := by
  obtain ⟨a,b,_,hx⟩ := card_eq_two.mp xc
  obtain ⟨c,d,_,hy⟩ := card_eq_two.mp yc
  have im : univ.image ![a,b,c,d,u,v]=U := by
    rw [image6,←cover,hx,hy,iso]; ext; simp; tauto
  obtain ⟨row,values,rc⟩ := indexed _ U uc im
  refine ⟨row,rc,?_,?_,?_,?_,?_,?_⟩ <;> rw [values] <;> simp [hx,hy]

theorem name_lows (A B S L : Finset V) (ac : A.card=2) (bc : B.card=2) (lc : L.card=4)
    (cover : A∪B=L) (sl : S⊆L) (am : (S∩A).card=1) (bm : (S∩B).card=1) :
    ∃ low : Fin 4 ↪ V,univ.map low=L ∧ A=({0,2} : Finset (Fin 4)).map low ∧
      B=({1,3} : Finset (Fin 4)).map low ∧ S=({0,3} : Finset (Fin 4)).map low := by
  obtain ⟨a,sa⟩ := card_eq_one.mp am
  obtain ⟨d,sd⟩ := card_eq_one.mp bm
  obtain ⟨c,_,ha⟩ := pair_with A ac a (mem_inter.mp (sa.symm ▸ mem_singleton_self a : a∈S∩A)).2
  obtain ⟨b,_,hb⟩ := pair_with B bc d (mem_inter.mp (sd.symm ▸ mem_singleton_self d : d∈S∩B)).2
  have hs : S={a,d} := by
    calc S = S∩(A∪B) := (inter_eq_left.mpr (cover.symm ▸ sl)).symm
         _ = {a,d} := by rw [inter_union_distrib_left,sa,sd]; simp
  have im : univ.image ![a,b,c,d]=L := by rw [image4,←cover,ha,hb]; ext; simp; tauto
  obtain ⟨low,h,all⟩ := indexed _ L lc im
  exact ⟨low,all,by simp [ha,h],by simp [hb,h,pair_comm],by simp [hs,h]⟩

private theorem spread (X Y : Finset V) (xc : X.card=2) (yc : Y.card=2) (ne : X≠Y) : 3≤(X∪Y).card := by
  by_contra! small
  have hx : X=X∪Y := eq_of_subset_of_card_le subset_union_left (by omega)
  have hy : Y=X∪Y := eq_of_subset_of_card_le subset_union_right (by omega)
  exact ne (hx.trans hy.symm)

private theorem shared (X Y : Finset V) (xc : X.card=2) (yc : Y.card=2) (uc : (X∪Y).card=3) :
    ∃ a b c,X={a,b} ∧ Y={a,c} := by
  have total := card_union_add_card_inter X Y
  obtain ⟨a,eq⟩ := card_eq_one.mp (show (X∩Y).card=1 by omega)
  obtain ⟨xm,ym⟩ := mem_inter.mp (eq.symm ▸ mem_singleton_self a : a∈X∩Y)
  obtain ⟨b,_,bx⟩ := pair_with X xc a xm
  obtain ⟨c,_,cy⟩ := pair_with Y yc a ym
  exact ⟨a,b,c,bx,cy⟩

theorem name_reps (D X Y Z W : Finset V) (dc : D.card=6)
    (sub : (X∪Y)∪(Z∪W)⊆D) (sep : Disjoint (X∪Y) (Z∪W))
    (xc : X.card=2) (yc : Y.card=2) (zc : Z.card=2) (wc : W.card=2) (xy : X≠Y) (zw : Z≠W) :
    ∃ g : Fin 6 ↪ V,univ.map g=D ∧ X=({0,1} : Finset (Fin 6)).map g ∧ Y=({0,2} : Finset (Fin 6)).map g ∧
      Z=({3,4} : Finset (Fin 6)).map g ∧ W=({3,5} : Finset (Fin 6)).map g := by
  have l := spread X Y xc yc xy
  have r := spread Z W zc wc zw
  have tot := card_union_of_disjoint sep
  have bnd := card_le_card sub
  have cover := eq_of_subset_of_card_le sub (by omega)
  obtain ⟨a,b,c,hx,hy⟩ := shared X Y xc yc (by omega)
  obtain ⟨d,e,f,hz,hw⟩ := shared Z W zc wc (by omega)
  have im : univ.image ![a,b,c,d,e,f]=D := by
    rw [image6,←cover,hx,hy,hz,hw]; ext; simp; tauto
  obtain ⟨g,h,all⟩ := indexed _ D dc im
  exact ⟨g,all,by simp [hx,h],by simp [hy,h],by simp [hz,h],by simp [hw,h]⟩

#print axioms name_lows
#print axioms name_reps
end Erdos23AdjacentNine.SixCycleNames16
