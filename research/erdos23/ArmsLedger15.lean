import ArmsResidual15
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.ArmsLedger15
open TwinRegion85 ArmsGeometry15
open FiveTotals16 (edgesOn)
open RepeatedLayout15 (repeated)
open private N S symN from Deficit85
open private mask neighbor_independent independent_zero volume_union volume_peel FiveHighParts.induced_volume from AdjacentNine
open private full_repeat from FiveTripleClasses15
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- After removing six degree-eight endpoints, the 37 remaining edges lie
within the residual set, between it and the three parts of the neighbourhood
union, or across the two arms. -/
theorem ledger (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (mass : G.edgeFinset.card=85) (a b : V) (H : Region G a b)
    (ec : (ends G a b).card=6) (full : ∀ v∈ends G a b,G.degree v=8) :
    let D := rest G a b
    let L := arm G a b
    let R := arm G b a
    edgesOn G D + (∑ x∈shared G a b,(mask G D x).card) +
      (∑ x∈L,(mask G D x).card) + (∑ x∈R,(mask G D x).card) +
      (∑ x∈R,(mask G L x).card)=37 := by
  classical
  intro D L R
  let E := ends G a b
  let U := around G a b
  let X := shared G a b
  have all : D∪U∪E=univ := by
    apply eq_univ_iff_forall.mpr; intro x
    by_cases e : x∈E
    · exact mem_union_right _ e
    by_cases u : x∈U
    · exact mem_union_left _ (mem_union_right _ u)
    · exact mem_union_left _ (mem_union_left _ (mem_compl.mpr fun h => (mem_union.mp h).elim e u))
  have du : Disjoint D U := Finset.disjoint_left.mpr fun _ d u => mem_compl.mp d (mem_union_right _ u)
  have de : Disjoint (D∪U) E := Finset.disjoint_left.mpr fun _ m e =>
    (mem_union.mp m).elim (fun d => mem_compl.mp d (mem_union_left _ e)) (Finset.disjoint_left.mp H.separated e)
  have peel := volume_peel G (D∪U) E de
  rw [all] at peel
  simp only [mask,inter_univ,G.card_neighborFinset_eq_degree,G.sum_degrees_eq_twice_card_edges,mass] at peel
  have zero := independent_zero G E (fun x hx y hy adj => Finset.disjoint_left.mp H.separated hy (H.clean x hx ((G.mem_neighborFinset _ _).mpr adj)))
  change (∑ x∈E,(N G x∩E).card)=0 at zero
  have tot : (∑ x∈E,G.degree x)=48 := by rw [sum_congr rfl full,sum_const,Nat.nsmul_eq_mul,ec]
  rw [zero,tot] at peel
  have mid := volume_union G D U du
  have dvol : (∑ x∈D,(mask G D x).card)=2*edgesOn G D := FiveHighParts.induced_volume G D
  rw [dvol] at mid
  have aR : Disjoint (N G a) R := Finset.disjoint_left.mpr fun _ va vr => (mem_sdiff.mp vr).2 va
  have cover : N G a∪R=U := by
    ext x
    simp only [R,arm,U,around,mem_union,mem_sdiff]
    tauto
  have xL : Disjoint X L := Finset.disjoint_left.mpr fun _ vx vl => (mem_sdiff.mp vl).2 (mem_inter.mp vx).2
  have left : X∪L=N G a := by
    ext x
    simp only [X,shared,L,arm,mem_union,mem_inter,mem_sdiff]
    tauto
  have uvol := volume_union G (N G a) R aR
  rw [cover,independent_zero G (N G a) (fun x hx y hy => neighbor_independent G sat.prop a x y hx hy),
    independent_zero G R (fun x hx y hy => neighbor_independent G sat.prop b x y (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1)] at uvol
  have only (r) (hr : r∈R) : mask G (N G a) r=mask G L r := by
    ext x; constructor
    · intro m
      obtain ⟨nr,xa⟩ := mem_inter.mp m
      apply mem_inter.mpr ⟨nr,mem_sdiff.mpr ⟨xa,?_⟩⟩
      intro xb
      exact neighbor_independent G sat.prop b r x (mem_sdiff.mp hr).1 xb ((G.mem_neighborFinset _ _).mp nr)
    · intro m; exact mem_inter.mpr ⟨(mem_inter.mp m).1,(mem_sdiff.mp (mem_inter.mp m).2).1⟩
  rw [sum_congr rfl (fun r hr => congrArg card (only r hr))] at uvol
  have split : (∑ x∈U,(mask G D x).card)=(∑ x∈X,(mask G D x).card)+(∑ x∈L,(mask G D x).card)+(∑ x∈R,(mask G D x).card) := by
    rw [←cover,sum_union aR,←left,sum_union xL]
  rw [split,uvol] at mid
  change 2*85+0=(∑ x∈D∪U,(mask G (D∪U) x).card)+2*48 at peel
  change edgesOn G D+(∑ x∈X,_)+_+_+_=37
  omega

/-- For the nonadjacent triple classes in the five-class case, the two
five-vertex arms carry at least eight residual trace types between them.
Exactly thirty edges join the arms to each other or to the residual set. -/
theorem arms_frontier_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (N G)).card=15) (p : V) (dp : G.degree p=5)
    (five : ((repeated G).image (N G)).card=5) (bad : ¬∃ col : V → Bool,lossOn G univ col≤34) :
    ∃ a b,N G a≠N G b ∧ (twins G a).card=3 ∧ (twins G b).card=3 ∧
      (G.Adj a b ∨ (¬G.Adj a b ∧
        let D := rest G a b
        let L := arm G a b
        let R := arm G b a
        D.card=3 ∧ L.card=5 ∧ R.card=5 ∧ (∃ i∈D,∃ j∈D,G.Adj i j) ∧
        8≤(L.image (mask G D)).card+(R.image (mask G D)).card ∧
        (∑ x∈L,(mask G D x).card)+(∑ x∈R,(mask G D x).card)+(∑ x∈R,(mask G L x).card)=30)) := by
  classical
  obtain ⟨pc,a,ap,b,bp,diff,ta,tb,others⟩ := FiveTripleClasses15.two_triples_85 G sat order mass cap types p dp five bad
  refine ⟨a,b,diff,ta,tb,?_⟩
  by_cases adj : G.Adj a b
  · exact Or.inl adj
  refine Or.inr ⟨adj,?_⟩
  let D := rest G a b
  let L := arm G a b
  let R := arm G b a
  let X := shared G a b
  let E := ends G a b
  have ht : 14≤(univ.image (N G)).card := by omega
  have full := full_repeat G sat order mass cap ht p dp bad
  obtain ⟨xc,xt,t,z,tc,_,zt,xpart⟩ := FiveTripleDistance15.three_common_85 G sat order mass cap ht p dp bad pc a b ap bp diff adj ta tb others
  have H := region G sat a b diff adj
  have ec : E.card=6 := by rw [show E.card=_ from H.classes,ta,tb]
  have da := (G.card_neighborFinset_eq_degree a).trans (full a ap)
  have db := (G.card_neighborFinset_eq_degree b).trans (full b bp)
  have uc := card_union_add_card_inter (N G a) (N G b)
  change (around G a b).card+(shared G a b).card=_ at uc
  rw [da,db,xc] at uc
  have dc : D.card=3 := by
    change (ends G a b∪around G a b)ᶜ.card=3
    rw [card_compl,card_union_of_disjoint H.separated,order,ec]; omega
  have lc := card_sdiff_add_card_inter (N G a) (N G b)
  have rc := card_sdiff_add_card_inter (N G b) (N G a)
  rw [inter_comm] at rc
  change L.card+(shared G a b).card=_ at lc
  change R.card+(shared G a b).card=_ at rc
  rw [xc,da] at lc
  rw [xc,db] at rc
  have tp : t∈repeated G := by
    apply mem_compl.mpr; intro st
    have sub : twins G t⊆{t} := fun v m => mem_singleton.mpr ((mem_filter.mp st).2 v (mem_filter.mp m).2)
    have := (card_le_card sub).trans_eq (card_singleton t); omega
  obtain ⟨edge,seven⟩ := ArmsResidual15.seven_edges G sat a b H t z ec dc (full t tp) tc zt xpart
  have fullE (v) (ve : v∈ends G a b) : G.degree v=8 := by
    rcases mem_union.mp ve with m|m
    · exact (G.card_neighborFinset_eq_degree v).symm.trans ((congrArg card (mem_filter.mp m).2).trans da)
    · exact (G.card_neighborFinset_eq_degree v).symm.trans ((congrArg card (mem_filter.mp m).2).trans db)
  have tally := ledger G sat mass a b H ec fullE
  have bound := type_bound G sat a b
  change (univ.image (N G)).card≤2+((shared G a b).image (N G)).card+D.card+(L.image (mask G D)).card+(R.image (mask G D)).card at bound
  rw [types,xt,dc] at bound
  have lfive : L.card=5 := by omega
  have rfive : R.card=5 := by omega
  have eight : 8≤(L.image (mask G D)).card+(R.image (mask G D)).card := by omega
  exact ⟨dc,lfive,rfive,edge,eight,by dsimp only at tally seven ⊢; omega⟩

#print axioms ledger
#print axioms arms_frontier_85
end Erdos23AdjacentNine.ArmsLedger15
