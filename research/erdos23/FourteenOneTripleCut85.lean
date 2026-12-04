import FourteenEvenProfiles85
import NineTraceCut15
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FourteenOneTripleCut85
open ThreeSixTraces85
open RepeatedLayout15 (repeated)
open TripleProfileFrontier85 (tripleTypes)
open FiveTotals16 (edgesOn)
open private N S fiberSum from Deficit85
open private FourteenEvenProfiles85.split_triple from FourteenEvenProfiles85
open private FifteenCut85.complete_table from FifteenCut85
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Give one member of the triple to the residual block. The fourteen
remaining vertices form seven full-degree pairs. Their nine-edge quotient
has one of the five certified forms, and the eight residual vertices can
be coloured individually. -/
theorem exclude (K : Case G) (fourteen : (univ.image (N G)).card=14)
    (seven : ((repeated G).image (N G)).card=7) : False := by
  classical
  obtain ⟨rows,total,_⟩ := FourteenTripleRows85.counts K fourteen
  have singles : (S G).card=7 := by omega
  have one : (tripleTypes G).card=1 := by omega
  obtain ⟨Y,unique⟩ := card_eq_one.mp one
  have ym : Y∈tripleTypes G := by rw [unique]; simp
  obtain ⟨types,three⟩ := mem_filter.mp ym
  obtain ⟨a,ap,rfl⟩ := mem_image.mp types
  let C := insert a (S G)
  let D := (repeated G).erase a
  have cc : C.card=8 := by
    rw [show C=insert a (S G) from rfl,card_insert_of_notMem (mem_compl.mp ap),singles]
  have dc : D=Cᶜ := by ext x; simp [D,C,RepeatedLayout15.repeated,and_comm]
  obtain ⟨_,_,pairs⟩ := FourteenEvenProfiles85.split_triple K ap unique three
  change ∀ Y∈D.image (N G),(D.filter fun v => N G v=Y).card=2 at pairs
  have dsize : D.card=14 := by rw [dc,card_compl,K.order,cc]
  have sum := fiberSum G D
  rw [sum_congr rfl pairs,sum_const,Nat.nsmul_eq_mul,dsize] at sum
  have nrows : (D.image (N G)).card=7 := by omega
  have allRows : D.image (N G)=(repeated G).image (N G) :=
    eq_of_subset_of_card_le (image_subset_image (erase_subset _ _)) (by rw [seven,nrows])
  obtain ⟨R,sub,cover,inj⟩ := SixQuotientCycle15.transversal G D
  have rc : R.card=7 := by rw [←card_image_of_injOn inj,cover,nrows]
  have nine := (FourteenEvenProfiles85.seven_budget K fourteen seven ap three R cover inj).2
  obtain ⟨k,f,image,adj⟩ := NineOrbit15.classify G R rc nine K.sat.prop
  have low := FourteenEvenProfiles85.seven_single K fourteen seven
  have full (x) (xd : x∈D) : G.degree x=8 :=
    high K fun xl => mem_compl.mp (mem_of_mem_erase xd) (low xl)
  obtain ⟨M⟩ := PairFrame15.frame_on G C R (dc ▸ sub) (dc ▸ cover) inj (dc ▸ pairs) (dc ▸ full) f image
  have represented (y) (yp : y∈repeated G) : ∃ i,N G y=N G (f i) := by
    have row : N G y∈R.image (N G) := (cover.trans allRows).symm ▸ mem_image_of_mem _ yp
    obtain ⟨x,xr,eq⟩ := mem_image.mp row
    obtain ⟨i,_,rfl⟩ := mem_map.mp (image.symm ▸ xr)
    exact ⟨i,eq.symm⟩
  obtain ⟨c,shape⟩ := FiveNineForms15.reduce_forms G M represented K.sat.prop K.order K.mass (cap K) K.bad adj
  exact K.bad (NineTraceCut15.model_cut_on G f M c shape K.sat.prop cc (FifteenCut85.complete_table c))

/-- In this even-degree stratum a potential counterexample must contain
either two pairs and three triple classes, or four pairs and two triples. -/
theorem remaining (K : Case G) (many : 14≤(univ.image (N G)).card) :
    let k := ((repeated G).image (N G)).card
    let t := (tripleTypes G).card
    (univ.image (N G)).card=14 ∧ lows G⊆S G ∧ ((k=5 ∧ t=3) ∨ (k=6 ∧ t=2)) := by
  obtain ⟨eq,low,h|h|h⟩ := FourteenEvenProfiles85.remaining K many
  · exact ⟨eq,low,Or.inl h⟩
  · exact ⟨eq,low,Or.inr h⟩
  · exact (exclude K eq h.1).elim

/-- A graph with at most one triple class admits the required cut. -/
theorem one_triple_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85)
    (degrees : ∀ x,G.degree x=6 ∨ G.degree x=8) (many : 14≤(univ.image (N G)).card)
    (few : (tripleTypes G).card≤1) : ∃ c : V → Bool,lossOn G univ c≤34 := by
  by_contra bad
  let K : Case G := ⟨sat,order,mass,degrees,bad⟩
  obtain ⟨_,_,h|h⟩ := remaining K many <;> omega

#print axioms exclude
#print axioms remaining
#print axioms one_triple_cut
end Erdos23AdjacentNine.FourteenOneTripleCut85
