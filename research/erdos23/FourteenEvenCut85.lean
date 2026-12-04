import FourteenOneTripleCut85
import SixOuterCut85
import WingsTogether15

open SimpleGraph Finset
open scoped Classical
namespace Erdos23AdjacentNine.FourteenEvenCut85
open ThreeSixTraces85 TripleWing15
open TwinRegion85 (twins)
open TripleProfileFrontier85 (tripleTypes)
open FiveTotals16 (edgesOn)
open OuterRows15 (wings)
open private N S from Deficit85
open private mask mask_disjoint neighbor_independent Independent from AdjacentNine
open private cross_count from SixBipartition16
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- In the even-degree case, adjacent full-degree triples force a cut.
The degree-six vertices cover every edge of the six-vertex residual graph. -/
theorem adjacent_triples (K : Case G) {a b : V} (adj : G.Adj a b)
    (da : G.degree a=8) (db : G.degree b=8) (ta : (twins G a).card=3)
    (tb : (twins G b).card=3) : False := by
  classical
  let A := N G a
  let B := N G b
  let D := outer G a b
  let J := D.filter fun x => G.degree x=6
  let W := wings G a b
  have ab : Disjoint A B := by simpa [A,B,mask] using mask_disjoint G K.sat.prop univ adj
  have dc : D.card=6 := by
    change (A∪B)ᶜ.card=6
    rw [card_compl,K.order,card_union_of_disjoint ab]
    simp only [A,B,G.card_neighborFinset_eq_degree,da,db]
  have alpha := (Nine85.independence_in_obstruction_85 G K.sat.prop K.order K.mass (cap K) K.bad).le
  have left := side G K.sat.prop alpha adj da ta tb
  have right := side G K.sat.prop alpha adj.symm db tb ta
  have even (x : V) : 2 ∣ G.degree x := by rcases K.degrees x with d|d <;> rw [d] <;> decide
  have point (x : V) : G.degree x+2*(if G.degree x=6 then 1 else 0)=8 := by
    rcases K.degrees x with d|d <;> simp [d]
  have degrees := sum_congr (s₁:=D) rfl (fun x _ => point x)
  rw [sum_add_distrib,←mul_sum,sum_boole,Nat.cast_id,sum_const,Nat.nsmul_eq_mul,dc] at degrees
  change (∑ v∈D,G.degree v)+2*J.card=6*8 at degrees
  have together := WingsTogether15.wing_loss G K.sat.prop K.mass left right (ab.mono sdiff_subset sdiff_subset)
  change lossOn G univ (fun x => decide (x∈W))+2*(∑ v∈D,G.degree v)=110+4*edgesOn G D at together
  have misses := (not_exists.mp K.bad) (fun x => decide (x∈W))
  have residue := ThreeSixCut85.loss_mod_four G K.mass even (fun x => decide (x∈W))
  have need : 6≤J.card+edgesOn G D := by omega
  have finish (P : Finset V) (sub : P⊆D)
      (enough : 6≤J.card+∑ x∈P,(mask G (D\P) x).card) : False := by
    obtain ⟨c,score⟩ := WingCut15.flip G A B D P ab rfl sub
      (fun x hx y hy => neighbor_independent G K.sat.prop a x y hx hy)
      (fun x hx y hy => neighbor_independent G K.sat.prop b x y hx hy)
    exact K.bad ⟨c,ThreeSixCut85.round_cut G K.mass even (by omega)⟩
  by_cases two : 2≤J.card
  · obtain ⟨P,sub,score⟩ := SixOuterCut85.cut_four G D dc K.sat.prop
    exact finish P sub (by omega)
  · have high_row {x : V} (m : x∈D\J) : 3≤(mask G (wing G a b) x).card := by
      have ne : G.degree x≠6 := fun d => (mem_sdiff.mp m).2 (mem_filter.mpr ⟨(mem_sdiff.mp m).1,d⟩)
      have eight := (K.degrees x).resolve_left ne
      have hit := left.overlap x (mem_sdiff.mp m).1
      omega
    have hi : Independent G (D\J) := by
      intro x xm y ym xy
      let L := wing G a b
      have bound := card_le_card (union_subset (inter_subset_right : mask G L x⊆L)
        (inter_subset_right : mask G L y⊆L))
      change (mask G L x∪mask G L y).card≤L.card at bound
      rw [card_union_of_disjoint (mask_disjoint G K.sat.prop L xy)] at bound
      have := left.size
      have := high_row xm
      have := high_row ym
      change (mask G (wing G a b) x).card+(mask G (wing G a b) y).card≤(wing G a b).card at bound
      omega
    have lo : Independent G J := fun x xm y ym xy =>
      xy.ne (card_le_one.mp (by omega : J.card≤1) _ xm _ ym)
    have jd : J⊆D := filter_subset _ _
    have cross := cross_count G (D\J) J D disjoint_sdiff_self_right.symm
      ((union_comm _ _).trans (union_sdiff_of_subset jd)) hi lo
    exact finish J jd (by omega)

/-- Every saturated 22-vertex graph in the 85-edge, even-degree stratum
with degrees six or eight and at least fourteen distinct neighbourhoods
has a two-colouring with at most seventeen monochromatic edges. -/
theorem even_degree_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85)
    (degrees : ∀ x,G.degree x=6 ∨ G.degree x=8) (many : 14≤(univ.image (N G)).card) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let K : Case G := ⟨sat,order,mass,degrees,bad⟩
  obtain ⟨_,low,profiles⟩ := FourteenOneTripleCut85.remaining K many
  have enough : 2≤(tripleTypes G).card := by rcases profiles with h|h <;> omega
  obtain ⟨T,sub,n⟩ := exists_subset_card_eq enough
  obtain ⟨U,Y,ne,eq⟩ := card_eq_two.mp n
  have um := sub (eq ▸ mem_insert_self U {Y})
  have ym := sub (eq ▸ mem_insert_of_mem (mem_singleton_self Y))
  obtain ⟨ur,uc⟩ := mem_filter.mp um
  obtain ⟨yr,yc⟩ := mem_filter.mp ym
  obtain ⟨a,ap,rfl⟩ := mem_image.mp ur
  obtain ⟨b,bp,rfl⟩ := mem_image.mp yr
  have ta := (congrArg card (FiveTripleClasses15.repeated_fibre G ap)).trans uc
  have tb := (congrArg card (FiveTripleClasses15.repeated_fibre G bp)).trans yc
  have da := high K fun xl => mem_compl.mp ap (low xl)
  have db := high K fun xl => mem_compl.mp bp (low xl)
  by_cases adj : G.Adj a b
  · exact adjacent_triples K adj da db ta tb
  · exact bad (TwoTripleCut14.nonadjacent_cut_85 G sat order mass (cap K) ne adj da db ta tb)

/-- Only the two degree profiles containing odd-degree vertices can still
obstruct the bound at 85 edges and maximum degree eight in this stratum. -/
theorem remaining_degrees (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (many : 14≤(univ.image (N G)).card) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    (∀ x,6≤G.degree x) ∧
      let n := (univ.filter fun x => G.degree x=6).card
      let m := (univ.filter fun x => G.degree x=7).card
      (n=1 ∧ m=4) ∨ (n=2 ∧ m=2) := by
  classical
  obtain ⟨floor,h|h|h⟩ := FourteenCut85.remaining_degrees_85 G sat order mass cap many bad
  · exact ⟨floor,Or.inl h⟩
  · exact ⟨floor,Or.inr h⟩
  · exfalso
    apply bad (even_degree_cut sat order mass _ many)
    intro v
    have ne : G.degree v≠7 := fun d => notMem_empty v (card_eq_zero.mp h.2 ▸ mem_filter.mpr ⟨mem_univ _,d⟩)
    have := floor v
    have := cap v
    omega

/-- All even-degree graphs in the maximum-degree-eight, 85-edge case
of H3 satisfy the bound, including graphs with vertices of degree below six. -/
theorem all_even_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (many : 14≤(univ.image (N G)).card) (even : ∀ v,2 ∣ G.degree v) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  obtain ⟨_,counts⟩ := remaining_degrees sat order mass cap many bad
  have empty : (univ.filter fun v => G.degree v=7)=∅ := eq_empty_iff_forall_notMem.mpr (by
    intro v vm
    obtain ⟨k,h⟩ := even v
    have := (mem_filter.mp vm).2
    omega)
  rcases counts with h|h <;> rw [empty,card_empty] at h <;> omega

#print axioms adjacent_triples
#print axioms even_degree_cut
#print axioms remaining_degrees
#print axioms all_even_cut
end Erdos23AdjacentNine.FourteenEvenCut85
