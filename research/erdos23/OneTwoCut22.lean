import FourColumnCut22

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.OneTwoCut22
open FiveTotals16 (edgesOn)
open TripleExteriorFrame85 (exterior)
open TwinRegion85 (twins)
open TwentyThreeShores85 (Shores)
open private mask Independent neighbor_independent from AdjacentNine
open private N from Deficit85
open private holes attachment_holes from DenseNeighborhoodCut
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The mixed full row has a 4+1 split or uses all six missing crossing
pairs as a 2-by-3 rectangle. The rectangle misses at least one full Y
column, which must have a missing crossing pair of its own. The two
4+1 orientations give cuts by moving four vertices of a shore. -/
theorem cut (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (many : 14≤(univ.image (N G)).card) (a : V) (deg : G.degree a=8)
    (three : (twins G a).card=3) (m : edgesOn G (exterior G a)=22)
    {X Y : Finset V} {z s t} (L : Shores G (exterior G a) X Y z)
    (sy : s∈Y) (tx : t∈X) (atX : mask G (exterior G a) s=X) (atY : mask G (exterior G a) t=Y)
    (u : (mask G X z).card=1) (v : (mask G Y z).card=2) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let A := N G a
  let B := exterior G a
  have F := TripleExteriorFrame85.frame G sat.prop order mass a deg three
  have ia : Independent G A := fun x hx y hy => neighbor_independent G sat.prop a x y hx hy
  have dom : SingleContact23.Dominates G A B := fun _ h _ k o => ExteriorTypes85.dominates G sat h k o
  have floor := (FourteenCut85.remaining_degrees_85 G sat order mass cap many bad).1
  obtain ⟨ds,full,low⟩ := OneTwoAnchor22.full_shore G sat.prop F L ia cap floor dom m bad sy atX u v
  have forced : (mask G X z) ×ˢ (mask G Y z) ⊆ holes G X Y := attachment_holes G sat.prop X Y z
  have diff := card_sdiff_of_subset forced
  change (BalancedHoles85.extra G X Y z).card=_ at diff
  rw [card_product,u,v] at diff
  have area := ContactLedger22.area G sat.prop L m
  rw [u,v] at area
  have six : (holes G X Y).card=6 := by omega
  obtain ⟨S,sub,ind,sc,hp,hq⟩ := SmallContact22.mixed G sat.prop F L ia cap m bad (by omega)
  let P := S∩X
  let Q := S∩Y
  have cov : P∪Q=S := (inter_union_distrib_left ..).symm.trans (inter_eq_left.mpr sub)
  have sizes := card_union_of_disjoint (show Disjoint P Q from L.sep.mono inter_subset_right inter_subset_right)
  rw [cov,sc] at sizes
  have cross : P ×ˢ Q⊆holes G X Y := by
    rintro ⟨x,y⟩ h
    obtain ⟨p,q⟩ := mem_product.mp h
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_inter.mp p).2,(mem_inter.mp q).2⟩,ind x (mem_inter.mp p).1 y (mem_inter.mp q).1⟩
  have thin {I : Finset V} {w} (ic : I.card=5) (n : (S∩I).card=4) (ws : w∈S) :
      (mask G I w).card≤1 := by
    have small : mask G I w⊆I\(S∩I) := fun j h => mem_sdiff.mpr ⟨(mem_inter.mp h).2,
      fun k => ind w ws j (mem_inter.mp k).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1)⟩
    have bound := card_le_card small
    rw [card_sdiff_of_subset inter_subset_right,ic,n] at bound; exact bound
  by_cases p4 : P.card=4
  · obtain ⟨y,ym⟩ := hq
    obtain ⟨c,h⟩ := SmallContact22.thin_column G F L cap m u.le (mem_inter.mp ym).2 (thin L.xs p4 (mem_inter.mp ym).1)
    exact bad ⟨c,by omega⟩
  by_cases q4 : Q.card=4
  · obtain ⟨x,xm⟩ := hp
    have n := thin L.ys q4 (mem_inter.mp xm).1
    have eq : (Y.filter fun j => G.Adj j x)=mask G Y x := by
      ext j; simp only [mem_filter,mask,mem_inter,SimpleGraph.mem_neighborFinset,G.adj_comm x j,and_comm]
    exact bad (FourColumnCut22.cut G sat.prop F L cap dom m tx atY u v low six (mem_inter.mp xm).2 (eq.symm ▸ n))
  have pc : 0<P.card := card_pos.mpr hp
  have qc : 0<Q.card := card_pos.mpr hq
  have bounds : 2≤P.card ∧ P.card≤3 := by omega
  have pq : P.card*Q.card=6 := by
    rcases (show P.card=2 ∨ P.card=3 by omega) with p|p <;> rw [p] <;> omega
  have all := eq_of_subset_of_card_le cross (show (holes G X Y).card≤(P ×ˢ Q).card by rw [card_product,pq,six])
  have every : Y.erase s⊆Q := by
    intro y ym
    have yy := (mem_erase.mp ym).2
    have witness : ∃ x∈X,¬G.Adj x y := by
      by_cases yz : y∈mask G Y z
      · obtain ⟨x,hx⟩ := card_pos.mp (show 0<(mask G X z).card by omega)
        exact ⟨x,(mem_inter.mp hx).2,neighbor_independent G sat.prop z x y (mem_inter.mp hx).1 (mem_inter.mp yz).1⟩
      · exact OneTwoAnchor22.missing G sat a L sy atX ds yy (full y ym) yz
    obtain ⟨x,xx,ne⟩ := witness
    have h : (x,y)∈holes G X Y := mem_filter.mpr ⟨mem_product.mpr ⟨xx,yy⟩,ne⟩
    exact (mem_product.mp (all.symm ▸ h : (x,y)∈P ×ˢ Q)).2
  have n := card_le_card every
  rw [card_erase_of_mem sy,L.ys] at n
  omega

#print axioms cut
end Erdos23AdjacentNine.OneTwoCut22
