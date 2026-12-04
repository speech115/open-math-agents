import TwoFivesNormalize22

open Finset
open scoped Classical
namespace Erdos23AdjacentNine.TwoFivesDecode22
open TwoFivesBlocks22 (blocks)
open TwoFivesLabels22 (tag)
variable {V : Type*}

def rightSide (c n : ℕ) : Prop := n<c ∨ (5≤n ∧ n<10-c)
instance (c n : ℕ) : Decidable (rightSide c n) := inferInstanceAs (Decidable (_ ∨ _))

private theorem arithmetic (c : ℕ) (lo : 3≤c) (hi : c≤5) :
    (univ.filter fun k : Fin 22 => rightSide c k.val).card=5 ∧
    tag c 9=4 ∧ tag c 10=5 ∧ tag c 18=7 ∧
    ∀ k : Fin 22,
      (k.val<11 → tag c k=0 ∨ tag c k=1 ∨ tag c k=2 ∨ tag c k=3 ∨ tag c k=4 ∨ tag c k=5) ∧
      (k.val<5 → tag c k=0 ∨ tag c k=1) ∧
      (rightSide c k.val → tag c k=0 ∨ tag c k=2) ∧
      (11≤k.val ∧ k.val<18 → tag c k=6) ∧
      (19≤k.val → tag c k=8) := by
  rcases (show c=3 ∨ c=4 ∨ c=5 by omega) with rfl|rfl|rfl <;> decide

private theorem matchSet {e : Fin 22 ≃ V} {I : Finset (Fin 22)} {Z : Finset V}
    (maps : ∀ k∈I,e k∈Z) (cnt : Z.card=I.card) (k : Fin 22) : e k∈Z ↔ k∈I := by
  have sub : I.map e.toEmbedding⊆Z := by
    intro y h
    obtain ⟨k,hk,rfl⟩ := mem_map.mp h
    exact maps k hk
  have eq := eq_of_subset_of_card_le sub
    (show Z.card≤(I.map e.toEmbedding).card by rw [card_map,cnt])
  rw [←eq]
  exact mem_map' e.toEmbedding

/-- Read the labels in the same order as the exterior enumeration. -/
theorem read {A B T X Y : Finset V} {p q w : V} {c : ℕ} (lo : 3≤c) (hi : c≤5)
    (xb : X⊆B) (yb : Y⊆B) (pb : p∈B) (qb : q∈B) (wa : w∈A)
    (bc : B.card=11) (xc : X.card=5) (yc : Y.card=5) (ac : A.card=8) (tc : T.card=3)
    (e : Fin 22 ≃ V) (lab : ∀ k,e k∈blocks B X Y A T p q w (tag c k)) :
    e 9=p ∧ e 10=q ∧ e 18=w ∧ ∀ k : Fin 22,
    (e k∈B ↔ k.val<11) ∧ (e k∈X ↔ k.val<5) ∧ (e k∈Y ↔ rightSide c k.val) ∧
    (e k∈A.erase w ↔ 11≤k.val ∧ k.val<18) ∧ (e k∈T ↔ 19≤k.val) := by
  classical
  obtain ⟨yr,t9,t10,t18,arith⟩ := arithmetic c lo hi
  have ep := lab 9; rw [t9] at ep
  have eq := lab 10; rw [t10] at eq
  have ew := lab 18; rw [t18] at ew
  refine ⟨mem_singleton.mp ep,mem_singleton.mp eq,mem_singleton.mp ew,?_⟩
  intro k
  have transfer (test : Fin 22 → Prop) [DecidablePred test] (Z : Finset V)
      (maps : ∀ i,test i → e i∈Z) (cnt : Z.card=(univ.filter test).card) : e k∈Z ↔ test k := by
    simpa using matchSet (fun i h => maps i (mem_filter.mp h).2) cnt k
  refine ⟨transfer (fun (i : Fin 22) => i.val<11) B ?_ (bc.trans (by decide)),transfer (fun (i : Fin 22) => i.val<5) X ?_ (xc.trans (by decide)),
    transfer (fun (i : Fin 22) => rightSide c i.val) Y ?_ (yc.trans yr.symm),transfer (fun (i : Fin 22) => 11 ≤ i.val ∧ i.val<18) (A.erase w) ?_ ?_,transfer (fun (i : Fin 22) => 19 ≤ i.val) T ?_ (tc.trans (by decide))⟩
  · intro i h
    have row := lab i
    rcases (arith i).1 h with f|f|f|f|f|f <;> rw [f] at row
    · exact xb (mem_inter.mp row).1
    · exact xb (mem_sdiff.mp row).1
    · exact yb (mem_sdiff.mp row).1
    · exact (mem_sdiff.mp (mem_sdiff.mp row).1).1
    · exact (mem_singleton.mp row).symm ▸ pb
    · exact (mem_singleton.mp row).symm ▸ qb
  · intro i h
    have row := lab i
    rcases (arith i).2.1 h with f|f <;> rw [f] at row
    · exact (mem_inter.mp row).1
    · exact (mem_sdiff.mp row).1
  · intro i h
    have row := lab i
    rcases (arith i).2.2.1 h with f|f <;> rw [f] at row
    · exact (mem_inter.mp row).2
    · exact (mem_sdiff.mp row).1
  · intro i h
    have row := lab i; rw [(arith i).2.2.2.1 h] at row; exact row
  · rw [card_erase_of_mem wa,ac]; decide
  · intro i h
    have row := lab i; rw [(arith i).2.2.2.2 h] at row; exact row

#print axioms read
end Erdos23AdjacentNine.TwoFivesDecode22
