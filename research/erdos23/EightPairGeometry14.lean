import FourWingCut14

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.EightPairGeometry14
open RepeatedLayout15 (repeated)
open TwinRegion85 (twins)
open OneTriple14
open FiveTotals16 (edgesOn)
open private N S symN from Deficit85
open private mask Independent independent_zero FiveHighParts.induced_volume mask_disjoint neighbor_independent from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V) {p : V} (K : Case G p)
include K

/-- Removing the two neighbours of the triple leaves a four-cycle.
The two neighbours each see a whole side of that cycle. -/
theorem square {a} (ar : a∈repeated G) (ta : (twins G a).card=3) (R : Finset V)
    (cover : R.image (N G)=(repeated G\twins G a).image (N G)) (inj : Set.InjOn (N G) (↑R))
    (two : (mask G R a).card=2) (eight : edgesOn G R=8) :
    let A := mask G R a
    let C := R\A
    ∃ b c,A={b,c} ∧ b≠c ∧
      let E := mask G C b
      let F := C\E
      E.card=2 ∧ F.card=2 ∧ Independent G E ∧ Independent G F ∧
      (∀ x∈E,∀ y∈F,G.Adj x y) ∧ (mask G C c=E ∨ mask G C c=F) := by
  classical
  intro A C
  let T := twins G a
  let B := repeated G\T
  let lift (q : Finset V) := B.filter fun v => N G v∈q.image (N G)
  have liftSize (q) (qr : q⊆R) : (lift q).card=2*q.card := TriplePairRange14.lift_size G K ar ta cover inj q qr
  have ts : twins G a⊆repeated G := fun _ m => (mem_filter.mp (FiveTripleClasses15.repeated_fibre G ar ▸ m)).1
  have bc : B.card=12 := by rw [show B=repeated G\T from rfl,card_sdiff_of_subset ts,(counts G K).1,ta]
  have allB : lift R=B := filter_true_of_mem (fun _ m => cover ▸ mem_image_of_mem _ m)
  have size := liftSize R Subset.rfl
  rw [allB,bc] at size
  have near : A⊆R := inter_subset_right
  have ac : A.card=2 := two
  have cc : C.card=4 := by rw [show C=R\A from rfl,card_sdiff_of_subset near,ac]; omega
  have far (x) : (mask G C x).card≤2 := by
    have eq : C=R\N G a := by ext y; simp [C,A,mask]
    rw [eq]; exact TriplePairRange14.far_degree G K ar ta cover inj x
  obtain ⟨b,c,ne,ab⟩ := card_eq_two.mp ac
  have ia := independent_zero G A (fun x xm y ym =>
    neighbor_independent G K.sat.prop a x y (mem_inter.mp xm).1 (mem_inter.mp ym).1)
  have av : (∑ x∈A,(mask G A x).card)=2*edgesOn G A := FiveHighParts.induced_volume G A
  have zero : edgesOn G A=0 := by omega
  have sum := PairTransversal15.edge_union G C A (show Disjoint C A from sdiff_disjoint)
  rw [show C∪A=R from sdiff_union_of_subset near,eight,zero,ab,sum_pair ne] at sum
  have vol : (∑ x∈C,(mask G C x).card)=2*edgesOn G C := FiveHighParts.induced_volume G C
  have lim := sum_le_sum (s:=C) (fun x _ => far x)
  rw [sum_const,Nat.nsmul_eq_mul,cc] at lim
  have fb := far b
  have fc := far c
  have eb : (mask G C b).card=2 := by omega
  have ec : (mask G C c).card=2 := by omega
  have regular (x) (xm : x∈C) : (mask G C x).card=2 := by
    have erase := sum_erase_add C (fun v => (mask G C v).card) xm
    have bound := sum_le_sum (s:=C.erase x) (fun v _ => far v)
    rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem xm,cc] at bound
    have := far x
    omega
  let E := mask G C b
  let F := C\E
  have es : E⊆C := inter_subset_right
  have ee : E.card=2 := eb
  have ff : F.card=2 := by rw [show F=C\E from rfl,card_sdiff_of_subset es,cc,ee]
  have ind (x : V) : Independent G (mask G C x) := fun y ym z zm =>
    neighbor_independent G K.sat.prop x y z (mem_inter.mp ym).1 (mem_inter.mp zm).1
  have cross (x) (xm : x∈E) (y) (ym : y∈F) : G.Adj x y := by
    have sub : mask G C x⊆F := by
      intro v vm
      exact mem_sdiff.mpr ⟨(mem_inter.mp vm).2,fun h => ind b x xm v h ((G.mem_neighborFinset _ _).mp (mem_inter.mp vm).1)⟩
    have eq := eq_of_subset_of_card_le sub ((ff.trans (regular x (es xm)).symm).le)
    exact (G.mem_neighborFinset _ _).mp (mem_inter.mp (eq.symm ▸ ym : y∈mask G C x)).1
  obtain ⟨u,ue⟩ := card_pos.mp (show 0<E.card by omega)
  have fi : Independent G F := fun x xm y ym => neighbor_independent G K.sat.prop u x y
    ((G.mem_neighborFinset _ _).mpr (cross u ue x xm)) ((G.mem_neighborFinset _ _).mpr (cross u ue y ym))
  refine ⟨b,c,ab,ne,ee,ff,ind b,fi,cross,?_⟩
  by_cases sub : mask G C c⊆E
  · exact Or.inl (eq_of_subset_of_card_le sub (ee.trans ec.symm).le)
  obtain ⟨x,xm,off⟩ := not_subset.mp sub
  have xf : x∈F := mem_sdiff.mpr ⟨(mem_inter.mp xm).2,off⟩
  apply Or.inr
  apply eq_of_subset_of_card_le _ (ff.trans ec.symm).le
  intro y ym
  exact mem_sdiff.mpr ⟨(mem_inter.mp ym).2,fun ye => ind c y ym x xm (cross y ye x xf)⟩

#print axioms square
end Erdos23AdjacentNine.EightPairGeometry14
