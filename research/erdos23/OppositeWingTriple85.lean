import WingStar85
import TwoTripleCut14
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.OppositeWingTriple85
open TripleWing15
open OuterRows15 (wings)
open TwinRegion85 (twins)
open private N symN from Deficit85
open private mask mask_disjoint neighbor_independent from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem same_row {a b x y : V} (tri : G.CliqueFree 3)
    (xl : x∈wing G a b) (yl : y∈wing G a b)
    (wingEq : mask G (wings G a b) x=mask G (wings G a b) y)
    (outerEq : mask G (outer G a b) x=mask G (outer G a b) y) : N G x=N G y := by
  classical
  have xa := (mem_sdiff.mp xl).1
  have ya := (mem_sdiff.mp yl).1
  ext v
  have on {S : Finset V} (vm : v∈S) (eq : mask G S x=mask G S y) : v∈N G x ↔ v∈N G y := by
    have h := Finset.ext_iff.mp eq v
    simpa only [mask,mem_inter,vm,and_true] using h
  by_cases vw : v∈wings G a b
  · exact on vw wingEq
  by_cases vd : v∈outer G a b
  · exact on vd outerEq
  have side : v∈N G a ∨ v∈N G b := by simpa only [outer,mem_compl,not_not,mem_union] using vd
  rcases side with va|vb
  · have off (j) (ja : j∈N G a) : v∉N G j := fun m => neighbor_independent G tri a j v ja va ((G.mem_neighborFinset _ _).mp m)
    exact iff_of_false (off _ xa) (off _ ya)
  · have twin : v∈twins G a := by
      by_contra nt
      exact vw (mem_union_right _ (mem_sdiff.mpr ⟨vb,nt⟩))
    have eq : N G v=N G a := (mem_filter.mp twin).2
    exact iff_of_true (symN G (eq.symm ▸ xa)) (symN G (eq.symm ▸ ya))

/-- A wing vertex with three full leaves as below forces a full triple
nonadjacent to the opposite root. -/
theorem cut {a b z : V} (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (adj : G.Adj a b) (db : G.degree b=8) (tb : (twins G b).card=3)
    (D W S : Finset V) (out : D=outer G a b) (ws : W=wings G a b) (zr : z∈wing G b a)
    (sub : S⊆D) (sc : S.card=4) (two : ∀ w∈W,(mask G S w).card=2)
    (three : (mask G W z).card=3) (leaves : ∀ y∈mask G W z,
      G.degree y=8 ∧ mask G W y={z} ∧ mask G (D\S) y=D\S) :
    ∃ f : V → Bool,lossOn G univ f≤34 := by
  classical
  let H := mask G W z
  have zw : z∈W := ws ▸ mem_union_right _ zr
  have left {y : V} (ym : y∈H) : y∈wing G a b := by
    have yw := (mem_inter.mp ym).2
    rw [ws] at yw
    exact (mem_union.mp yw).resolve_right (fun yr => neighbor_independent G sat.prop b z y
      (mem_sdiff.mp zr).1 (mem_sdiff.mp yr).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1))
  have part {y : V} (ym : y∈H) : mask G S y=S\mask G S z := by
    have cut := mask_disjoint G sat.prop S ((G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1)
    apply eq_of_subset_of_card_le
    · intro v vm
      exact mem_sdiff.mpr ⟨(mem_inter.mp vm).2,fun vz => Finset.disjoint_left.mp cut vz vm⟩
    · rw [card_sdiff_of_subset (show mask G S z⊆S from inter_subset_right),sc,two z zw,two y (mem_inter.mp ym).2]
  have outerRow {y : V} (ym : y∈H) : mask G D y=(S\mask G S z)∪(D\S) := by
    have eq : mask G S y∪mask G (D\S) y=mask G D y := by
      change (N G y∩S)∪(N G y∩(D\S))=N G y∩D
      rw [←inter_union_distrib_left,union_sdiff_of_subset sub]
    rw [part ym,(leaves y ym).2.2] at eq
    exact eq.symm
  obtain ⟨x,xm⟩ := card_pos.mp (show 0<H.card from three ▸ by decide)
  have xl := left xm
  have exactClass : twins G x=H := by
    ext y
    constructor
    · intro yt
      have eq : N G y=N G x := (mem_filter.mp yt).2
      have incident {v : V} (vx : v∈N G x) : y∈N G v := symN G (eq.symm ▸ vx)
      have ya := incident (symN G (mem_sdiff.mp xl).1)
      have yb : y∉twins G b := fun h => (mem_sdiff.mp xl).2 (mem_filter.mpr
        ⟨mem_univ _,eq.symm.trans (mem_filter.mp h).2⟩)
      exact mem_inter.mpr ⟨incident (symN G (mem_inter.mp xm).1),ws ▸ mem_union_left _ (mem_sdiff.mpr ⟨ya,yb⟩)⟩
    · intro ym
      exact mem_filter.mpr ⟨mem_univ _,same_row G sat.prop (left ym) xl
        (ws ▸ ((leaves y ym).2.1.trans (leaves x xm).2.1.symm))
        (out ▸ ((outerRow ym).trans (outerRow xm).symm))⟩
  have diff : N G b≠N G x := fun eq => (mem_sdiff.mp xl).2 (mem_filter.mpr ⟨mem_univ _,eq.symm⟩)
  have non := neighbor_independent G sat.prop a b x ((G.mem_neighborFinset _ _).mpr adj) (mem_sdiff.mp xl).1
  exact TwoTripleCut14.nonadjacent_cut_85 G sat order mass cap diff non db (leaves x xm).1 tb (exactClass ▸ three)

#print axioms cut
end Erdos23AdjacentNine.OppositeWingTriple85
