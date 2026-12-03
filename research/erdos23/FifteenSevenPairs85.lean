import FifteenEvenRows85
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FifteenSevenPairs85
open ThreeSixTraces85
open RepeatedLayout15 (repeated)
open TripleProfileFrontier85 (tripleTypes)
open FiveTotals16 (edgesOn)
open private N S from Deficit85
open private hits from ThreeSixCut85
open private mask mask_add internal_sum FiveHighParts.induced_volume from AdjacentNine
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Seven doubled neighbourhoods would leave an even-degree eight-vertex
graph with an odd number of edges. Its nine-edge upper bound conflicts
with the low contacts of the five high singletons. -/
theorem exclude (K : Case G) (fifteen : (univ.image (N G)).card=15)
    (seven : ((repeated G).image (N G)).card=7) : False := by
  classical
  let B := S G
  let P := repeated G
  let L := lows G
  let U := roots G
  obtain ⟨sub,_,_,tt,uu⟩ := FifteenEvenRows85.fifteen_layout K fifteen
  have zero : (tripleTypes G).card=0 := by omega
  have uc : U.card=5 := by change (roots G).card=5; omega
  obtain ⟨sizes,ts,_⟩ := FifteenEvenRows85.multiplicities K
  have bc : B.card=8 := by change (S G).card=8; omega
  have pairs (Y) (ym : Y∈P.image (N G)) : (P.filter fun v => N G v=Y).card=2 := by
    apply (sizes Y ym).resolve_right; intro three
    exact notMem_empty Y (card_eq_zero.mp zero ▸ (mem_filter.mpr ⟨ym,three⟩ : Y∈tripleTypes G))
  obtain ⟨R,_,cover,inj⟩ := SixQuotientCycle15.transversal G P
  obtain ⟨quad,twice⟩ := PairTransversal15.doubling G P R cover inj pairs
  have vol (X : Finset V) : (∑ x∈X,(mask G X x).card)=2*edgesOn G X := FiveHighParts.induced_volume G X
  have mass := vol univ
  simp only [mask,inter_univ,G.card_neighborFinset_eq_degree,G.sum_degrees_eq_twice_card_edges,K.mass] at mass
  have join : P∪B=univ := (union_comm _ _).trans (union_compl B)
  have dis : Disjoint P B := disjoint_compl_left
  have balance := PairTransversal15.edge_union G P B dis
  rw [join,quad,sum_congr (s₁:=B) rfl (fun x _ => twice x),←mul_sum] at balance
  have even (x : V) : 2 ∣ (mask G B x).card := by
    have eq := mask_add G x P B dis
    rw [join,twice] at eq
    change (G.neighborFinset x∩univ).card=_ at eq
    rw [inter_univ,G.card_neighborFinset_eq_degree] at eq
    rcases K.degrees x with d|d <;> omega
  have F : SixPairKeys85.Frame G := ⟨sub,fun x _ => even x⟩
  have s := SixPairTen85.eight_even_odd G K.sat.prop B bc (fun x _ => even x) (by omega)
  have parts : U∪L=B := sdiff_union_of_subset sub
  have sep : Disjoint U L := disjoint_left.mpr (fun _ h l => (mem_sdiff.mp h).2 l)
  let d := fun x => (mask G L x).card
  have contact (x) (xm : x∈U) : 0<d x := card_pos.mpr (hits K xm)
  have need := sum_le_sum (s:=U) fun x xm => show 2≤d x+(if d x=1 then 1 else 0) by
    have h := contact x xm; split <;> omega
  rw [sum_const,Nat.nsmul_eq_mul,sum_add_distrib,sum_boole,Nat.cast_id,uc] at need
  change 5*2≤(∑ x∈U,(mask G L x).card)+(singleHits G).card at need
  have low := sum_congr (s₁:=L) rfl (fun x (_ : x∈L) => mask_add G x U L sep)
  rw [sum_add_distrib,parts,vol,internal_sum G L U] at low
  have highsum := sum_le_sum (s:=U) fun x xm => show 2≤(mask G B x).card by
    have touch := (contact x xm).trans_le (card_le_card (show mask G L x⊆mask G B x from fun _ m =>
      mem_inter.mpr ⟨(mem_inter.mp m).1,sub (mem_inter.mp m).2⟩))
    have p := even x; omega
  rw [sum_const,Nat.nsmul_eq_mul,uc] at highsum
  have combined : (∑ x∈U,(mask G B x).card)+(∑ x∈L,(mask G B x).card)=2*edgesOn G B := by
    rw [←sum_union sep,parts,vol]
  have floor : 2+2*edgesOn G L≤(singleHits G).card := by omega
  obtain ⟨x,xm⟩ := card_pos.mp (show 0<(singleHits G).card by omega)
  have edge : 2≤edgesOn G L := SixPairKeys85.two_low_edges K F xm
  have limit : (singleHits G).card≤U.card := card_le_card (filter_subset _ _)
  omega

#print axioms exclude
end Erdos23AdjacentNine.FifteenSevenPairs85
