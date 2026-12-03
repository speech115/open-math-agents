import TripleRows14

/-! The exclusive neighbourhood of each triple can be coloured together
with the opposite triple. Orient the cut on the remaining vertices by
averaging the two possible flips. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.TwoTripleCut14
open TwinRegion85
open FiveTotals16 (edgesOn)
open RepeatedLayout15 (repeated)
open private N symN from Deficit85
open private mask neighbor_independent Independent from AdjacentNine
open private same_adj from FourCycleExcluded15
open private even_loss from Singleton85
open private full_repeat from FiveTripleClasses15
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem side_ind (tri : G.CliqueFree 3) (u v : V) :
    Independent G (twins G u∪(N G v\N G u)) := by
  intro x xm y ym xy
  rcases mem_union.mp xm with xh|xw <;> rcases mem_union.mp ym with yh|yw
  · exact ((same_adj G (mem_filter.mp xh).2 (mem_filter.mp yh).2).mp xy).ne rfl
  · exact (mem_sdiff.mp yw).2 ((mem_filter.mp xh).2 ▸ (G.mem_neighborFinset _ _).mpr xy)
  · exact (mem_sdiff.mp xw).2 ((mem_filter.mp yh).2 ▸ (G.mem_neighborFinset _ _).mpr xy.symm)
  · exact neighbor_independent G tri v x y (mem_sdiff.mp xw).1 (mem_sdiff.mp yw).1 xy

/-- Two different nonadjacent full-degree triple classes suffice for
the seventeen-edge bound, with no assumptions on other multiplicities. -/
theorem nonadjacent_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    {a b : V} (diff : N G a≠N G b) (non : ¬G.Adj a b) (da : G.degree a=8) (db : G.degree b=8)
    (ta : (twins G a).card=3) (tb : (twins G b).card=3) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let E := ends G a b
  let X := shared G a b
  let U := around G a b
  let D := rest G a b
  let A := twins G a∪(N G b\N G a)
  let B := twins G b∪(N G a\N G b)
  have H := region G sat a b diff non
  have ec : E.card=6 := by rw [show E.card=_ from H.classes,ta,tb]
  have ed : Disjoint E D := Finset.disjoint_left.mpr fun _ em dm => mem_compl.mp dm (mem_union_left _ em)
  have dx : Disjoint D X := Finset.disjoint_left.mpr fun _ dm xm =>
    mem_compl.mp dm (mem_union_right _ (mem_union_left _ (mem_inter.mp xm).1))
  have ab : Disjoint A B := Finset.disjoint_left.mpr (by
    intro x am bm
    rcases mem_union.mp am with ea|xa <;> rcases mem_union.mp bm with eb|xb
    · exact diff ((mem_filter.mp ea).2.symm.trans (mem_filter.mp eb).2)
    · exact Finset.disjoint_left.mp H.separated (mem_union_left _ ea) (mem_union_left _ (mem_sdiff.mp xb).1)
    · exact Finset.disjoint_left.mp H.separated (mem_union_right _ eb) (mem_union_right _ (mem_sdiff.mp xa).1)
    · exact (mem_sdiff.mp xa).2 (mem_sdiff.mp xb).1)
  have comp : D∪X=(A∪B)ᶜ := by
    ext x
    have sep : x∈E → x∈U → False := fun e u => Finset.disjoint_left.mp H.separated e u
    change x∈ends G a b → x∈around G a b → False at sep
    simp only [ends,around,mem_union] at sep
    simp only [D,rest,ends,around,A,B,X,shared,mem_union,mem_compl,mem_inter,mem_sdiff]
    tauto
  obtain ⟨sizes,_,four⟩ := TripleCommon85.shared_types_85 G sat order mass cap bad a b diff non da db ta tb
  change X.card=3 ∨ X.card=4 at sizes
  have unionCard := card_union_add_card_inter (N G a) (N G b)
  change U.card+X.card=_ at unionCard
  rw [G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree,da,db] at unionCard
  have dc : D.card=X.card := by
    change (E∪U)ᶜ.card=_
    rw [card_compl,card_union_of_disjoint H.separated,order,ec]
    change 22-(6+U.card)=X.card; omega
  have row (x) (xm : x∈X) : G.degree x=6+(mask G D x).card := by
    rw [←G.card_neighborFinset_eq_degree,show G.neighborFinset x=_ from H.row x xm]
    change (E∪mask G D x).card=_
    rw [card_union_of_disjoint (show Disjoint E (mask G D x) from ed.mono_right inter_subset_right),ec]
  have ind : Independent G X := fun x hx y hy => neighbor_independent G sat.prop a x y (mem_inter.mp hx).1 (mem_inter.mp hy).1
  obtain ⟨T,td,mono,score⟩ := TripleRows14.split G sat.prop D X X.card dc rfl sizes (fun h => (four h).2.1)
    (fun x h => by have := cap x; have := row x h; omega) H.maximal
  obtain ⟨P,ps,cross⟩ := ResidualSplit14.extend_cut G D X T dx td ind mono
  obtain ⟨c,cut⟩ := WingCut15.flip G A B (D∪X) P ab comp ps (side_ind G sat.prop a b) (side_ind G sat.prop b a)
  rw [sum_union dx,sum_congr (s₁:=X) rfl row,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,cross] at cut
  have sumE : (∑ x∈E,G.degree x)=48 := by
    have deg (v) (vm : v∈E) : G.degree v=8 := by
      rw [←G.card_neighborFinset_eq_degree]
      rcases mem_union.mp vm with m|m
      · rw [show G.neighborFinset v=_ from (mem_filter.mp m).2,G.card_neighborFinset_eq_degree,da]
      · rw [show G.neighborFinset v=_ from (mem_filter.mp m).2,G.card_neighborFinset_eq_degree,db]
    rw [sum_congr rfl deg,sum_const,Nat.nsmul_eq_mul,ec]
  have firstCut := cut_volume G a b H
  change lossOn G univ (fun x => decide (x∈E∪D))+2*(∑ x∈E∪D,G.degree x)=2*G.edgeFinset.card+4*edgesOn G D at firstCut
  rw [sum_union ed,sumE,mass] at firstCut
  have misses := (not_exists.mp bad) (fun x => decide (x∈E∪D))
  obtain ⟨k,hk⟩ := even_loss G c
  exact bad ⟨c,by omega⟩

/-- A putative obstruction in the degree-five stratum has precisely one
triple class and six double classes. -/
theorem only_one_triple {p : V} (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (many : 14≤(univ.image (N G)).card) (dp : G.degree p=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    (univ.image (N G)).card=14 ∧ ((repeated G).image (N G)).card=7 ∧
    (TripleProfileFrontier85.tripleTypes G).card=1 := by
  classical
  obtain ⟨types,h|h⟩ := EightPairsCut14.one_or_two_triples G sat order mass cap many dp bad
  · obtain ⟨u,v,ne,eq⟩ := card_eq_two.mp h.2
    have um : u∈TripleProfileFrontier85.tripleTypes G := eq ▸ mem_insert_self u {v}
    have vm : v∈TripleProfileFrontier85.tripleTypes G := eq ▸ mem_insert_of_mem (mem_singleton_self v)
    obtain ⟨us,uc⟩ := mem_filter.mp um
    obtain ⟨vs,vc⟩ := mem_filter.mp vm
    obtain ⟨a,ap,rfl⟩ := mem_image.mp us
    obtain ⟨b,bp,rfl⟩ := mem_image.mp vs
    have ta := (congrArg card (FiveTripleClasses15.repeated_fibre G ap)).trans uc
    have tb := (congrArg card (FiveTripleClasses15.repeated_fibre G bp)).trans vc
    have full := full_repeat G sat order mass cap many p dp bad
    exfalso
    by_cases ab : G.Adj a b
    · exact bad (AdjacentTripleCut15.adjacent_cut_85 G sat order mass cap many p dp ta tb ab)
    · exact bad (nonadjacent_cut_85 G sat order mass cap ne ab (full a ap) (full b bp) ta tb)
  · exact ⟨types,h⟩

#print axioms nonadjacent_cut_85
#print axioms only_one_triple
end Erdos23AdjacentNine.TwoTripleCut14
