import FourCycleExcluded15

/-! Representatives and multiplicities for the four repeated rows. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.RepeatedLayout15
open FourShapeTable15 (Label)
open private N S symN from Deficit85
open private same_adj from FourCycleExcluded15
open private Independent neighbor_independent from AdjacentNine
open private ind_union from FiveAvoid85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

noncomputable abbrev repeated := (S G)ᶜ
noncomputable abbrev fibre (r : Label → V) (i : Label) := (repeated G).filter fun x => N G x=N G (r i)

structure Layout (k : Fin 4) where
  r : Label → V
  mem : ∀ i,r i∈repeated G
  injective : Function.Injective (fun i => N G (r i))
  cover : ∀ x∈repeated G,∃ i,N G x=N G (r i)
  adj : ∀ i j,G.Adj (r i) (r j) ↔ FourShapeTable15.edge (FourShapeTable15.shape k) i j=true
  degree : ∀ i,G.degree (r i)=8
  singles : (repeated G)ᶜ.card=11
  mult : ∀ i,(fibre G r i).card=2 ∨ (fibre G r i).card=3
  pair : ∃ d,(fibre G r d).card=2 ∧ ∀ i,i≠d → (fibre G r i).card=3

theorem actual_layout_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (fun x => G.neighborFinset x)).card=15) (p : V) (dp : G.degree p=5)
    (bad : ¬∃ col : V → Bool,lossOn G univ col≤34)
    (four : ((repeated G).image (fun x => G.neighborFinset x)).card=4) :
    ∃ k : Fin 3,Nonempty (Layout G (Fin.castLE (by decide) k)) := by
  classical
  obtain ⟨r,k,rp,inj,cov,adj⟩ := FourCycleExcluded15.three_actual_shapes_85 G sat order mass cap types p dp bad four
  let P := repeated G
  let J := P.image (N G)
  let size := fun j : Finset V => (P.filter fun x => N G x=j).card
  let T := J.filter fun j => size j=3
  change J.card=4 at four
  have ht := types.ge.trans' (by decide : 14≤15)
  obtain ⟨cls,parts⟩ := SmallerProfiles85.remaining_profiles_85 G sat order mass cap ht p dp bad
  change (∀ j∈J,size j=2 ∨ size j=3) at cls
  change ((_ = 15 ∧ _ ∧ _ ∧ P.card=J.card+7 ∧ J.card+T.card=7) ∨ (_ = 14 ∧ _)) at parts
  obtain ⟨pc,tc⟩ : P.card=11 ∧ T.card=3 := by
    rcases parts with h|h
    · exact ⟨by omega,by omega⟩
    · have contra := h.1; omega
  have diff : (J\T).card=1 := by rw [card_sdiff_of_subset (filter_subset _ _ : T⊆J),four,tc]
  obtain ⟨y,key⟩ := card_eq_one.mp diff
  have ym := mem_sdiff.mp (key.symm ▸ mem_singleton_self y : y∈J\T)
  obtain ⟨v,vp,vy⟩ := mem_image.mp ym.1
  obtain ⟨d,dr⟩ := cov v vp
  have dy : N G (r d)=y := dr.trans vy
  have two : size y=2 := (cls y ym.1).resolve_right (fun h => ym.2 (mem_filter.mpr ⟨ym.1,h⟩))
  have rc (i) : N G (r i)∈J := mem_image_of_mem _ (rp i)
  have lows := (ContactBudget85.low_contact_budget_85 G sat order mass cap ht p dp bad).2.1
  have full (i) : G.degree (r i)=8 := by
    have lim := cap (r i)
    by_contra ne
    exact mem_compl.mp (rp i) (lows (mem_filter.mpr ⟨mem_univ _,by omega⟩))
  refine ⟨k,⟨r,rp,inj,(fun x xm => (cov x xm).imp fun _ eq => eq.symm),adj,full,?_,fun i => cls _ (rc i),d,?_,?_⟩⟩
  · change Pᶜ.card=11; rw [card_compl,pc,order]
  · change size (N G (r d))=2; rwa [dy]
  · intro i ne
    change size (N G (r i))=3
    by_contra off
    have m : N G (r i)∈J\T := mem_sdiff.mpr ⟨rc i,fun h => off (mem_filter.mp h).2⟩
    exact ne (inj ((mem_singleton.mp (key ▸ (m : N G (r i)∈J\T))).trans dy.symm))

/-- A full neighbourhood is a maximum independent set. Replacing its
intersection with another row by an entire nonadjacent twin class
cannot increase its size. -/
theorem twin_overlap (tri : G.CliqueFree 3) (alpha : G.indepNum≤8) (a b : V)
    (db : G.degree b=8) (non : ¬G.Adj a b) (F : Finset V)
    (row : ∀ x∈F,N G x=N G a) : F.card≤(N G a∩N G b).card := by
  classical
  let B := N G b\N G a
  have fi : Independent G F := by
    intro x xm y ym xy
    have h := (same_adj G (row x xm) (row y ym)).mp xy
    exact h.ne rfl
  have bi : Independent G B := fun x xm y ym => neighbor_independent G tri b x y (mem_sdiff.mp xm).1 (mem_sdiff.mp ym).1
  have dis : Disjoint B F := Finset.disjoint_left.mpr fun x xb xf =>
    non (((G.mem_neighborFinset _ _).mp (row x xf ▸ symN G (mem_sdiff.mp xb).1 : b∈N G a)))
  have both := ind_union G B F bi fi (fun x xm y ym h =>
    (mem_sdiff.mp xm).2 (row y ym ▸ (G.mem_neighborFinset _ _).mpr h.symm : x∈N G a))
  have bound := (show G.IsIndepSet (B∪F : Finset V) from fun _ xm _ ym _ => both _ xm _ ym).card_le_indepNum.trans alpha
  rw [card_union_of_disjoint dis] at bound
  have sum := card_sdiff_add_card_inter (N G b) (N G a)
  rw [inter_comm (N G b),G.card_neighborFinset_eq_degree,db] at sum
  change B.card+_=8 at sum
  omega

theorem Layout.three_common {k} (M : Layout G k) (tri : G.CliqueFree 3) (alpha : G.indepNum≤8)
    {i j} (ij : i≠j) (non : ¬G.Adj (M.r i) (M.r j)) :
    3≤(N G (M.r i)∩N G (M.r j)).card := by
  obtain ⟨d,_,rest⟩ := M.pair
  have one (a b : Label) (ab : ¬G.Adj (M.r a) (M.r b)) (ne : a≠d) :=
    (rest a ne).ge.trans (twin_overlap G tri alpha (M.r a) (M.r b) (M.degree b) ab _ (fun _ h => (mem_filter.mp h).2))
  by_cases h : i=d
  · rw [inter_comm]; exact one j i (fun e => non e.symm) (fun e => ij (h.trans e.symm))
  · exact one i j non h

#print axioms actual_layout_85
#print axioms twin_overlap
#print axioms Layout.three_common
end Erdos23AdjacentNine.RepeatedLayout15
