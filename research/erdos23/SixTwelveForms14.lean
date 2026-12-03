import PairPalette14
import TwelveOrbit14
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SixTwelveForms14
open PairFrame14
open TwelveOrbitCheck14 (adjacent word)
open RepeatedLayout15 (repeated)
open FiveTotals16 (edgesOn)
open private N S from Deficit85

def edge (k : Fin 22) (i j : Lab) := adjacent (word 8 k) i j
def QuartetTest (k : Fin 22) (q : Finset Lab) :=
  (∃ k',∀ i∈q,edge k k' i=true) ∧ (∀ i∉q,2≤(q.filter fun j => edge k i j=true).card)
def Obstructed (k : Fin 22) (q : Finset Lab) :=
  q.card=4 ∧ (∀ i∈q,∀ j∈q,edge k i j=false) ∧ ¬QuartetTest k q
instance (k q) : Decidable (Obstructed k q) := by unfold Obstructed QuartetTest; infer_instance

private theorem witnesses : ∀ k : Fin 22,6≤k.val → ∃ q : Finset Lab,Obstructed k q := by
  intro k; fin_cases k <;> decide +kernel

open PairPalette14 (rows)

theorem named : ∀ k : Fin 6,∀ i j : Lab,edge ⟨k.val,by omega⟩ i j=((rows k i).testBit j.val) := by decide +kernel

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- In the eight-pair stratum a counterexample has one of six explicit
eight-vertex quotients, for every choice of representatives. -/
theorem six_forms {p : V} (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (N G)).card=14) (dp : G.degree p=5) (eight : ((repeated G).image (N G)).card=8) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    (R : Finset V) (cover : R.image (N G)=(repeated G).image (N G)) (inj : Set.InjOn (N G) (↑R)) :
    ∃ (k : Fin 6) (f : Lab ↪ V),univ.map f=R ∧ ∀ i j,G.Adj (f i) (f j) ↔ (rows k i).testBit j.val=true := by
  have rc : R.card=8 := (card_image_of_injOn inj).symm.trans ((congrArg card cover).trans eight)
  have twelve := (EightPairBudget14.pair_budget G sat order mass cap types dp bad eight R cover inj).1
  obtain ⟨k,f,im,adj⟩ := TwelveOrbit14.classify G R rc twelve sat.prop
  obtain ⟨M⟩ := exists_frame G sat order mass cap types dp eight bad R cover inj f im
  change ∀ i j,G.Adj (f i) (f j) ↔ edge k i j=true at adj
  have small : k.val<6 := by
    by_contra! large
    obtain ⟨q,size,ind,wrong⟩ := witnesses k large
    have ii (i) (hi : i∈q) (j) (hj : j∈q) : ¬G.Adj (f i) (f j) :=
      fun a => Bool.noConfusion ((ind i hi j hj).symm.trans ((adj i j).mp a))
    obtain ⟨⟨v,hv⟩,all⟩ := PairFrame14.four G M sat.prop order mass cap bad q size ii
    apply wrong; refine ⟨⟨v,fun i hi => (adj v i).mp (hv i hi)⟩,?_⟩
    intro i hi; simpa only [←adj] using all i hi
  let c : Fin 6 := ⟨k.val,small⟩
  exact ⟨c,f,im,fun i j => (adj i j).trans ((named c i j) ▸ Iff.rfl)⟩

#print axioms named
#print axioms six_forms
end Erdos23AdjacentNine.SixTwelveForms14
