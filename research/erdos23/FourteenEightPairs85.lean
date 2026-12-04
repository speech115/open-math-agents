import FourteenTripleRows85
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FourteenEightPairs85
open ThreeSixTraces85
open RepeatedLayout15 (repeated)
open FiveTotals16 (edgesOn)
open private N S from Deficit85
open private mask mask_add internal_sum volume_peel neighbor_independent FiveHighParts.induced_volume from AdjacentNine
open private hits from ThreeSixCut85
open private two_contacts from SixPairCut85
variable {V : Type*} [Fintype V] {G : SimpleGraph V} (K : Case G)
include K

/-- Removing entire pairs of twins preserves the parity of every degree on
the remaining set and preserves the parity of the total edge count. -/
theorem pair_remainder (B P : Finset V) (dis : Disjoint B P) (joinBD : B∪P=univ)
    (pairs : ∀ Y∈P.image (N G),(P.filter fun x => N G x=Y).card=2) :
    (∀ v,2 ∣ (mask G B v).card) ∧ edgesOn G B%2=1 := by
  classical
  obtain ⟨R,_,cov,inj⟩ := SixQuotientCycle15.transversal G P
  obtain ⟨quad,twice⟩ := PairTransversal15.doubling G P R cov inj pairs
  have join : B∪P=univ := joinBD
  have even (v) : 2 ∣ (mask G B v).card := by
    have h := mask_add G v B P dis
    rw [join,twice] at h
    change (G.neighborFinset v∩univ).card=_ at h
    rw [inter_univ,G.card_neighborFinset_eq_degree] at h
    rcases K.degrees v with e|e <;> omega
  have vol (T : Finset V) : (∑ x∈T,(mask G T x).card)=2*edgesOn G T := FiveHighParts.induced_volume G T
  have peel := volume_peel G B P dis
  rw [join,vol P,vol B] at peel
  simp only [mask,inter_univ,G.card_neighborFinset_eq_degree,G.sum_degrees_eq_twice_card_edges,K.mass] at peel
  have ep : 2 ∣ ∑ v∈P,G.degree v := by
    apply dvd_sum
    intro v _
    rcases K.degrees v with e|e <;> rw [e] <;> decide
  change 2*85+2*edgesOn G P=2*edgesOn G B+2*(∑ v∈P,G.degree v) at peel
  exact ⟨even,by omega⟩

private theorem six_singletons (six : (S G).card=6)
    (even : ∀ x,2 ∣ (mask G (S G) x).card) (odd : edgesOn G (S G)%2=1) : False := by
  classical
  let B := S G
  let U := roots G
  let L := lows G
  let d := fun v => (mask G B v).card
  have subL : L⊆B := by
    intro a al
    by_contra off
    obtain ⟨sub,n⟩ := FifteenEvenRows85.repeated_low_neighbours K al off
    have ub : U⊆mask G B a := fun x xm => mem_inter.mpr ⟨sub xm,(mem_sdiff.mp xm).1⟩
    have lo := card_le_card ub
    have hi := card_le_card (inter_subset_right : mask G B a⊆B)
    change (mask G B a).card≤(S G).card at hi
    change (roots G).card≤(mask G B a).card at lo
    have e : 2 ∣ (mask G B a).card := even a
    have all : mask G B a=B := eq_of_subset_of_card_le inter_subset_right (by change (S G).card≤_; omega)
    have indep {v w} (vb : v∈B) (wb : w∈B) (vw : G.Adj v w) : False := neighbor_independent G K.sat.prop a v w
      (mem_inter.mp (show v∈mask G B a by rw [all]; exact vb)).1
      (mem_inter.mp (show w∈mask G B a by rw [all]; exact wb)).1 vw
    have zero (v) (vb : v∈B) : mask G B v=∅ := eq_empty_iff_forall_notMem.mpr fun w m =>
      indep vb (mem_inter.mp m).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)
    have vol := FiveHighParts.induced_volume G B
    change (∑ x∈B,(mask G B x).card)=2*edgesOn G B at vol
    rw [sum_congr rfl (fun v vm => congrArg card (zero v vm)),card_empty,sum_const_zero] at vol
    change edgesOn G B%2=1 at odd
    omega
  have parts : U∪L=B := sdiff_union_of_subset subL
  have dis : Disjoint U L := disjoint_sdiff_self_left
  have uc : U.card=3 := by
    change (B\L).card=3
    rw [card_sdiff_of_subset subL,show B.card=6 from six,show L.card=3 from low_count K]
  have max2 (v) (vb : v∈B) : d v≤2 := by
    have parity : 2 ∣ d v := even v
    by_contra! large
    obtain ⟨no,_⟩ := SixPairTen85.near_full G K.sat.prop B (fun x _ => even x) odd v vb
      (by change B.card≤d v+4; change B.card=6 at six; omega)
    change d v+3≤B.card at no
    change B.card=6 at six
    omega
  have vol : (∑ x∈B,d x)=2*edgesOn G B := FiveHighParts.induced_volume G B
  have hi := sum_le_sum max2
  rw [sum_const,Nat.nsmul_eq_mul,show B.card=6 from six,vol] at hi
  change edgesOn G B%2=1 at odd
  have lim : edgesOn G B≤5 := by omega
  have pos (x) (xu : x∈U) : 1≤(mask G L x).card := card_pos.mpr (hits K xu)
  have atU := sum_le_sum (s:=U) fun x xu => show 2≤d x by
    have lo := pos x xu
    have le := card_le_card (show mask G L x⊆mask G B x from fun y m => mem_inter.mpr ⟨(mem_inter.mp m).1,subL (mem_inter.mp m).2⟩)
    have ev : 2 ∣ d x := even x
    change (mask G L x).card≤d x at le
    omega
  rw [sum_const,Nat.nsmul_eq_mul,uc] at atU
  have split := sum_union dis (f:=d)
  rw [parts,vol] at split
  have total := sum_congr (s₁:=L) rfl fun x (_ : x∈L) => mask_add G x U L dis
  rw [parts,sum_add_distrib,internal_sum G L U] at total
  have il : (∑ x∈L,(mask G L x).card)=2*edgesOn G L := FiveHighParts.induced_volume G L
  change (∑ x∈L,d x)=_ at total
  rw [il] at total
  by_cases empty : singleHits G=∅
  · have lower := sum_le_sum (s:=U) fun x xu => two_contacts K empty xu
    change (∑ _∈U,2)≤(∑ x∈U,(mask G L x).card) at lower
    rw [sum_const,Nat.nsmul_eq_mul,uc] at lower
    omega
  · obtain ⟨x,xm⟩ := nonempty_iff_ne_empty.mpr empty
    obtain ⟨i,il,j,jl,ij⟩ := adjacent_lows_of_single_hit K xm
    let H := G.induce (L : Set V)
    have adj : H.Adj ⟨i,il⟩ ⟨j,jl⟩ := ij
    have e : 0<edgesOn G L := card_pos.mpr ⟨s(⟨i,il⟩,⟨j,jl⟩),H.mem_edgeFinset.mpr adj⟩
    have lower := sum_le_sum pos
    rw [sum_const,Nat.nsmul_eq_mul,mul_one,uc] at lower
    omega

/-- Eight double rows leave six singleton vertices of even internal degree.
Their induced graph would need an odd number of edges, contradicting the
neighbour requirements of the high singletons. -/
theorem exclude (fourteen : (univ.image (N G)).card=14) (eight : ((repeated G).image (N G)).card=8) : False := by
  classical
  let P := repeated G
  let B := S G
  obtain ⟨ns,ks,_⟩ := FourteenTripleRows85.counts K fourteen
  have six : B.card=6 := by change (S G).card=6; omega
  have none : TripleProfileFrontier85.tripleTypes G=∅ := card_eq_zero.mp (by omega)
  have sizes := (FifteenEvenRows85.multiplicities K).1
  have pairs (Y) (ym : Y∈P.image (N G)) : (P.filter fun x => N G x=Y).card=2 := by
    apply (sizes Y ym).resolve_right
    intro three
    exact notMem_empty Y (none ▸ (mem_filter.mpr ⟨ym,three⟩ : Y∈TripleProfileFrontier85.tripleTypes G))
  obtain ⟨even,odd⟩ := pair_remainder K B P disjoint_compl_right (union_compl _) pairs
  exact six_singletons K six even odd

#print axioms pair_remainder
#print axioms exclude
end Erdos23AdjacentNine.FourteenEightPairs85
