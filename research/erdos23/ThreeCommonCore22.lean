import TwoFivesModel22

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.ThreeCommonCore22
open TwoFivesEdgeCode22 (Pair ordered fixed free)

abbrev V := Fin 11
def inner : Finset Pair := {(3,5),(3,6),(4,5),(4,6)}
def star (S : Finset V) (j : V) : Finset Pair := S.image fun i => (i,j)
def leftWing : Finset V := {0,1,2,3,4}
def rightWing : Finset V := {0,1,2,5,6}
def options : Finset (Finset V) := leftWing.powersetCard 4 ∪ rightWing.powersetCard 4

private theorem star_card (S : Finset V) (j : V) : (star S j).card=S.card :=
  card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)

theorem mem_star (S : Finset V) (j : V) (z : Pair) : z∈star S j ↔ z.1∈S ∧ z.2=j := by
  rcases z with ⟨a,b⟩
  constructor
  · rintro h
    obtain ⟨v,vm,eq⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨vm,rfl⟩
  · rintro ⟨h,rfl⟩
    exact mem_image_of_mem _ h

set_option maxRecDepth 4096 in
private theorem slots : ∀ z∈free 3,z∈inner ∨ z.2=7 ∨ z.2=8 := by decide

/-- The four inner slots and two outside neighbourhoods of size at most four
must account for twelve distinct optional edges. All three capacities are attained. -/
theorem tight (K : SimpleGraph V) [DecidableRel K.Adj] {R : Finset Pair}
    (sub : R⊆free 3) (size : R.card=12) (code : ordered K=fixed 3∪R)
    (degrees : ∀ i : V,i.val<9 → K.degree i≤4) :
    let S := K.neighborFinset 7
    let T := K.neighborFinset 8
    R=(inner∪star S 7)∪star T 8 ∧ S.card=4 ∧ T.card=4 := by
  classical
  let S := K.neighborFinset 7
  let T := K.neighborFinset 8
  let U := (inner∪star S 7)∪star T 8
  have cover : R⊆U := by
    rintro ⟨i,j⟩ h
    have hm : (i,j)∈ordered K := code.symm ▸ mem_union_right _ h
    have edge : K.Adj i j := (mem_filter.mp hm).2.2
    rcases slots (i,j) (sub h) with old|a|b
    · exact mem_union_left _ (mem_union_left _ old)
    · change j=7 at a; subst j
      exact mem_union_left _ (mem_union_right _ (mem_image_of_mem (fun x : V => (x,7)) ((K.mem_neighborFinset _ _).mpr edge.symm)))
    · change j=8 at b; subst j
      exact mem_union_right _ (mem_image_of_mem (fun x : V => (x,8)) ((K.mem_neighborFinset _ _).mpr edge.symm))
  have left := card_union_le inner (star S 7)
  have right := card_union_le (inner∪star S 7) (star T 8)
  have a : inner.card=4 := by decide
  have hs : S.card≤4 := (K.card_neighborFinset_eq_degree _).le.trans (degrees 7 (by decide))
  have ht : T.card≤4 := (K.card_neighborFinset_eq_degree _).le.trans (degrees 8 (by decide))
  rw [star_card,a] at left
  rw [star_card] at right
  change U.card≤(inner∪star S 7).card+T.card at right
  have n := card_le_card cover
  change R=U ∧ S.card=4 ∧ T.card=4
  exact ⟨eq_of_subset_of_card_le cover (by omega),by omega,by omega⟩

/-- Each outside neighbourhood is a four-subset of one of the two five-vertex wings. -/
theorem wings (K : SimpleGraph V) [DecidableRel K.Adj] {R : Finset Pair}
    (sub : R⊆free 3) (size : R.card=12) (code : ordered K=fixed 3∪R)
    (degrees : ∀ i : V,i.val<9 → K.degree i≤4)
    (tri : ∀ i j k,K.Adj i j → K.Adj i k → ¬K.Adj j k) :
    let S := K.neighborFinset 7
    let T := K.neighborFinset 8
    S∈options ∧ T∈options ∧ ∀ i : V,3 ≤ i.val → i.val<7 → i∈S → i∉T := by
  classical
  let S := K.neighborFinset 7
  let T := K.neighborFinset 8
  obtain ⟨eq,sc,tc⟩ := tight K sub size code degrees
  have core : inner⊆R := fun _ h => eq.symm ▸ mem_union_left _ (mem_union_left _ h)
  have seen (i j : V) (h : (i,j)∈R) : K.Adj i j :=
    (mem_filter.mp (code.symm ▸ mem_union_right _ h : (i,j)∈ordered K)).2.2
  have lowS {i : V} (im : i∈S) : i.val<7 := by
    have h : (i,7)∈R := eq.symm ▸ mem_union_left _ (mem_union_right _ ((mem_star S 7 _).mpr ⟨im,rfl⟩))
    exact (mem_filter.mp (sub h)).2.1
  have lowT {i : V} (im : i∈T) : i.val<7 := by
    have h : (i,8)∈R := eq.symm ▸ mem_union_right _ ((mem_star T 8 _).mpr ⟨im,rfl⟩)
    have l : i.val<8 := (mem_filter.mp (sub h)).2.1
    by_contra! big
    have ie : i=7 := Fin.ext (by omega)
    subst i
    have e := (K.mem_neighborFinset 8 7).mp im
    exact (show ¬(8:V).val<7 by decide) (lowS ((K.mem_neighborFinset _ _).mpr e.symm))
  have innerAll : ∀ i j : V,3 ≤ i.val → i.val<5 → 5 ≤ j.val → j.val<7 → (i,j)∈inner := by decide
  have chooseWing (j : V) (N : Finset V) (row : N=K.neighborFinset j) (n : N.card=4)
      (range : ∀ i∈N,i.val<7) : N∈options := by
    have leftOnly : ∀ i : V,i.val<5 → i∈leftWing := by decide
    have rightOnly : ∀ i : V,(i.val<3 ∨ 5 ≤ i.val) → i.val<7 → i∈rightWing := by decide
    by_cases ex : ∃ i∈N,3 ≤ i.val ∧ i.val<5
    · obtain ⟨i,im,lo,hi⟩ := ex
      refine mem_union_left _ (mem_powersetCard.mpr ⟨?_,n⟩)
      intro k km
      apply leftOnly
      by_contra! large
      exact tri j i k ((K.mem_neighborFinset _ _).mp (row ▸ im)) ((K.mem_neighborFinset _ _).mp (row ▸ km))
        (seen i k (core (innerAll i k lo hi large (range k km))))
    · refine mem_union_right _ (mem_powersetCard.mpr ⟨?_,n⟩)
      intro i im
      exact rightOnly i (by by_contra! h; exact ex ⟨i,im,by omega⟩) (range i im)
  refine ⟨chooseWing 7 S rfl sc (fun _ h => lowS h),chooseWing 8 T rfl tc (fun _ h => lowT h),?_⟩
  intro i lo hi im it
  let D : Finset V := if i.val<5 then {5,6,7,8,9} else {3,4,7,8,10}
  have d5 : D.card=5 := by dsimp [D]; split <;> decide
  have subD : D⊆K.neighborFinset i := by
    have pEdge : ∀ u : V,u.val<5 → (u,9)∈fixed 3 := by decide
    have qEdge : ∀ u : V,5 ≤ u.val → u.val<7 → (u,10)∈fixed 3 := by decide
    have fixedAdj {u v : V} (h : (u,v)∈fixed 3) : K.Adj u v :=
      (mem_filter.mp (code.symm ▸ mem_union_left _ h : (u,v)∈ordered K)).2.2
    have s7 : K.Adj i 7 := ((K.mem_neighborFinset _ _).mp im).symm
    have t8 : K.Adj i 8 := ((K.mem_neighborFinset _ _).mp it).symm
    intro x xm
    apply (K.mem_neighborFinset _ _).mpr
    dsimp [D] at xm
    split at xm <;> rename_i side
    · simp only [mem_insert,mem_singleton] at xm
      rcases xm with rfl|rfl|rfl|rfl|rfl
      · exact seen _ _ (core (innerAll i 5 lo side (by decide) (by decide)))
      · exact seen _ _ (core (innerAll i 6 lo side (by decide) (by decide)))
      · exact s7
      · exact t8
      · exact fixedAdj (pEdge i side)
    · have lower : 5 ≤ i.val := by omega
      simp only [mem_insert,mem_singleton] at xm
      rcases xm with rfl|rfl|rfl|rfl|rfl
      · exact (seen _ _ (core (innerAll 3 i (by decide) (by decide) lower hi))).symm
      · exact (seen _ _ (core (innerAll 4 i (by decide) (by decide) lower hi))).symm
      · exact s7
      · exact t8
      · exact fixedAdj (qEdge i lower hi)
  have bound := (card_le_card subD).trans ((K.card_neighborFinset_eq_degree i).le.trans (degrees i (by omega)))
  omega

#print axioms tight
#print axioms wings
end Erdos23AdjacentNine.ThreeCommonCore22
