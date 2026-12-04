import TwoFivesLabels22

open Finset
open scoped Classical
namespace Erdos23AdjacentNine.TwoFivesBlocks22
open TwoFivesLabels22 (enumerate tag sizes)
variable {V : Type*} [Fintype V]

/-- The outside block omits both centres, which have fixed labels 9 and 10. -/
noncomputable def blocks (B X Y A T : Finset V) (p q w : V) : Fin 9 → Finset V :=
  ![X∩Y,X\Y,Y\X,(B\(X∪Y))\{p,q},{p},{q},A.erase w,{w},T]

theorem label (order : Fintype.card V=22) {A B T X Y : Finset V} {p q w : V}
    (ab : Disjoint A B) (at' : Disjoint A T) (tb : Disjoint T B)
    (xb : X⊆B) (yb : Y⊆B) (ps : p∈B\(X∪Y)) (qs : q∈B\(X∪Y)) (ne : p≠q) (wa : w∈A)
    (ac : A.card=8) (bc : B.card=11) (tc : T.card=3) (xc : X.card=5) (yc : Y.card=5)
    (lo : 3≤(X∩Y).card) :
    ∃ e : Fin 22 ≃ V,∀ k,e k∈blocks B X Y A T p q w (tag (X∩Y).card k) := by
  classical
  let c := (X∩Y).card
  let group (x : V) : Fin 9 := if x∈B then
    (if x∈X then (if x∈Y then 0 else 1) else if x∈Y then 2 else if x=p then 4 else if x=q then 5 else 3)
    else if x∈A then (if x=w then 7 else 6) else 8
  let P := blocks B X Y A T p q w
  have hi : c≤5 := (card_le_card (inter_subset_left : X∩Y⊆X)).trans xc.le
  have pc := mem_sdiff.mp ps
  have qc := mem_sdiff.mp qs
  have neither {v : V} (outside : v∉X∪Y) : v∉X ∧ v∉Y := not_or.mp (fun h => outside (mem_union.mpr h))
  have own : ∀ i,∀ x∈P i,group x=i := by
    intro i x h
    fin_cases i
    · change x∈X∩Y at h
      obtain ⟨hx,hy⟩ := mem_inter.mp h
      simp [group,xb hx,hx,hy]
    · change x∈X\Y at h
      obtain ⟨hx,hy⟩ := mem_sdiff.mp h
      simp [group,xb hx,hx,hy]
    · change x∈Y\X at h
      obtain ⟨hy,hx⟩ := mem_sdiff.mp h
      simp [group,yb hy,hx,hy]
    · change x∈(B\(X∪Y))\{p,q} at h
      obtain ⟨b,no⟩ := mem_sdiff.mp h
      obtain ⟨hb,hu⟩ := mem_sdiff.mp b
      obtain ⟨hx,hy⟩ := neither hu
      simp only [mem_insert,mem_singleton,not_or] at no
      simp [group,hb,hx,hy,no.1,no.2]
    · change x∈({p} : Finset V) at h
      obtain rfl := mem_singleton.mp h
      simp [group,pc.1,(neither pc.2).1,(neither pc.2).2]
    · change x∈({q} : Finset V) at h
      obtain rfl := mem_singleton.mp h
      simp [group,qc.1,(neither qc.2).1,(neither qc.2).2,Ne.symm ne]
    · change x∈A.erase w at h
      obtain ⟨nw,ha⟩ := mem_erase.mp h
      simp [group,ha,nw,disjoint_left.mp ab ha]
    · change x∈({w} : Finset V) at h
      obtain rfl := mem_singleton.mp h
      simp [group,wa,disjoint_left.mp ab wa]
    · change x∈T at h
      simp [group,disjoint_left.mp tb h,disjoint_left.mp at'.symm h]
  have ub : X∪Y⊆B := union_subset xb yb
  have pair : ({p,q} : Finset V)⊆B\(X∪Y) := insert_subset ps (singleton_subset_iff.mpr qs)
  have counts : ∀ i,(P i).card=sizes c i := by
    intro i
    fin_cases i
    · rfl
    · change (X\Y).card=5-c
      have := card_sdiff_add_card_inter X Y; omega
    · change (Y\X).card=5-c
      have h := card_sdiff_add_card_inter Y X
      rw [inter_comm Y X] at h
      omega
    · change ((B\(X∪Y))\{p,q}).card=c-1
      rw [card_sdiff_of_subset pair,card_pair ne,card_sdiff_of_subset ub,bc]
      have := card_union_add_card_inter X Y; omega
    · exact card_singleton p
    · exact card_singleton q
    · change (A.erase w).card=7
      rw [card_erase_of_mem wa,ac]
    · exact card_singleton w
    · exact tc
  exact enumerate order lo hi P group own counts

#print axioms label
end Erdos23AdjacentNine.TwoFivesBlocks22
