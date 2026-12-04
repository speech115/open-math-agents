import FullQuartet15
import NineOrbit15
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FiveNineForms15
open PairFrame15
open NineOrbitCheck15 (adjacent word)
open RepeatedLayout15 (repeated)
open FiveTotals16 (edgesOn)
open private N S from Deficit85

def edge (k : Fin 11) (i j : Lab) := adjacent (word 7 k) i j
def QuartetTest (k : Fin 11) (q : Finset Lab) :=
  (∃ k',∀ i∈q,edge k k' i=true) ∧ (∀ i∉q,2≤(q.filter fun j => edge k i j=true).card)
def Obstructed (k : Fin 11) (q : Finset Lab) :=
  q.card=4 ∧ (∀ i∈q,∀ j∈q,edge k i j=false) ∧ ¬QuartetTest k q
instance (k q) : Decidable (Obstructed k q) := by unfold Obstructed QuartetTest; infer_instance

private theorem witnesses : ∀ k : Fin 11,5≤k.val → ∃ q : Finset Lab,Obstructed k q := by decide +kernel

/-- Rows in order of vertices 0 through 6; bit j in row i records edge ij. -/
def rows : Fin 5 → Lab → ℕ := ![
  ![30,97,97,33,1,14,6],
  ![30,97,33,33,65,14,18],
  ![30,33,33,65,65,70,56],
  ![14,49,49,65,70,6,24],
  ![14,49,81,33,6,74,36]]

theorem named : ∀ k : Fin 5,∀ i j : Lab,edge ⟨k.val,by omega⟩ i j=((rows k i).testBit j.val) := by decide +kernel

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The eleven possible nine-edge quotients reduce to five whenever all
repeated neighbourhoods are represented by seven full-degree pairs. -/
theorem reduce_forms {B : Finset V} {k : Fin 11} {f : Lab ↪ V} (M : FrameOn G f B)
    (represented : ∀ y∈repeated G,∃ i,N G y=N G (f i))
    (tri : G.CliqueFree 3) (order : Fintype.card V=22) (mass : G.edgeFinset.card=85)
    (cap : ∀ x,G.degree x≤8) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    (adj : ∀ i j,G.Adj (f i) (f j) ↔ edge k i j=true) :
    ∃ c : Fin 5,∀ i j,G.Adj (f i) (f j) ↔ (rows c i).testBit j.val=true := by
  have small : k.val<5 := by
    by_contra! large
    obtain ⟨q,size,ind,wrong⟩ := witnesses k large
    have ii (i) (hi : i∈q) (j) (hj : j∈q) : ¬G.Adj (f i) (f j) :=
      fun a => Bool.noConfusion ((ind i hi j hj).symm.trans ((adj i j).mp a))
    obtain ⟨⟨v,hv⟩,all⟩ := FullQuartet15.four_on G M represented tri order mass cap bad q size ii
    apply wrong; refine ⟨⟨v,fun i hi => (adj v i).mp (hv i hi)⟩,?_⟩
    intro i hi; simpa only [←adj] using all i hi
  let c : Fin 5 := ⟨k.val,small⟩
  exact ⟨c,fun i j => (adj i j).trans ((named c i j) ▸ Iff.rfl)⟩

/-- In the fifteen-type stratum a counterexample has one of five explicit
seven-vertex quotients, for every choice of representatives. -/
theorem five_forms {p : V} (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (N G)).card=15) (dp : G.degree p=5) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    (R : Finset V) (cover : R.image (N G)=(repeated G).image (N G)) (inj : Set.InjOn (N G) (↑R)) :
    ∃ (k : Fin 5) (f : Lab ↪ V),univ.map f=R ∧ ∀ i j,G.Adj (f i) (f j) ↔ (rows k i).testBit j.val=true := by
  obtain ⟨rc,nine,_⟩ := NinePairsOnly15.exactly_nine G sat order mass cap types dp bad R cover inj
  obtain ⟨k,f,im,adj⟩ := NineOrbit15.classify G R rc nine sat.prop
  obtain ⟨M⟩ := exists_frame G sat order mass cap types dp bad R cover inj f im
  change ∀ i j,G.Adj (f i) (f j) ↔ edge k i j=true at adj
  obtain ⟨c,h⟩ := reduce_forms G (M.onPairs G) (fun y yp => ⟨M.idx y,M.row y yp⟩) sat.prop order mass cap bad adj
  exact ⟨c,f,im,h⟩

#print axioms reduce_forms
#print axioms named
#print axioms five_forms
end Erdos23AdjacentNine.FiveNineForms15
