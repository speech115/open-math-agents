import MixedFull23

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SingleContact23
open FiveTotals16 (edgesOn)
open TripleExteriorFrame85 (Frame)
open ExteriorRowMove85 (fiber)
open TwentyThreeShores85 (Shores budget swap)
open private mask Independent neighbor_independent from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Every exterior row from A is a maximal independent set when the
triangle-free graph is maximal. The hypothesis below isolates that property. -/
def Dominates (A B : Finset V) : Prop :=
  ∀ w∈A,∀ x∈B,¬G.Adj w x → ∃ y∈mask G B w,G.Adj x y

/-- A single neighbour of z on Y forces a seventeen-edge cut whenever
Y is the entire exterior neighbourhood of a vertex on X. -/
theorem cut (tri : G.CliqueFree 3) {A B X Y : Finset V} {z t}
    (F : Frame G A B) (L : Shores G B X Y z) (ia : Independent G A)
    (cap : ∀ x,G.degree x≤8) (mass : edgesOn G B=23) (dom : Dominates G A B)
    (tx : t∈X) (anchor : mask G B t=Y) (v : (mask G Y z).card=1) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  obtain ⟨few,vol⟩ := budget G F L ia cap mass bad
  rw [v] at few vol
  have ularge : 3≤(mask G X z).card := by
    by_contra! h
    exact bad (MixedFull23.cut G tri F L ia cap mass (by omega))
  have xb : X⊆B := L.cover ▸ subset_trans subset_union_left subset_union_left
  have anchorSum := sum_erase_add X (fun x => G.degree x) tx
  have high := sum_le_sum (s:=X.erase t) (fun x _ => cap x)
  rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem tx,L.xs] at high
  let H := mask G A t
  have deg := F.degreeB t (xb tx)
  rw [anchor,L.ys] at deg
  have hc : 2≤H.card := by change 2≤(mask G A t).card; omega
  have low (w) (hw : w∈H) : G.degree w≤6 := by
    have wa := (mem_inter.mp hw).2
    have tw := (mem_inter.mp hw).1
    let S := mask G B w
    have away {x} (xm : x∈S) : x∉Y := by
      intro y
      have xt := (mem_inter.mp (anchor.symm ▸ y : x∈mask G B t)).1
      exact neighbor_independent G tri t w x tw xt ((G.mem_neighborFinset _ _).mp (mem_inter.mp xm).1)
    have sub : S⊆X∪{z} := by
      intro x h
      have j : x∈B := (mem_inter.mp h).2
      rcases mem_union.mp (L.cover.symm ▸ j) with k|k
      · exact mem_union_left _ ((mem_union.mp k).resolve_right (away h))
      · exact mem_union_right _ k
    have zs : z∈S := by
      by_contra no
      have sx : S⊆X := fun x h => (mem_union.mp (sub h)).resolve_right (fun k => no (mem_singleton.mp k ▸ h))
      have xs : X⊆S := by
        intro x hx
        by_contra off
        have ne : ¬G.Adj w x := fun e => off (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,xb hx⟩)
        obtain ⟨y,hy,xy⟩ := dom w wa x (xb hx) ne
        exact L.ix x hx y (sx hy) xy
      have member : w∈fiber G A B X := mem_filter.mpr ⟨wa,Subset.antisymm sx xs⟩
      have pos := card_pos.mpr ⟨w,member⟩
      omega
    have incl : S⊆(X\mask G X z)∪{z} := by
      intro x h
      rcases mem_union.mp (sub h) with k|k
      · apply mem_union_left
        exact mem_sdiff.mpr ⟨k,fun m => neighbor_independent G tri w z x (mem_inter.mp zs).1
          (mem_inter.mp h).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)⟩
      · exact mem_union_right _ k
    have b := (card_le_card incl).trans (card_union_le _ _)
    rw [card_sdiff_of_subset (show mask G X z⊆X from inter_subset_right),L.xs,card_singleton] at b
    have d := F.degreeA w wa
    change G.degree w=3+S.card at d
    omega
  have ha : H⊆A := inter_subset_right
  have l := sum_le_sum low
  have h := sum_le_sum (s:=A\H) (fun x _ => cap x)
  rw [sum_const,Nat.nsmul_eq_mul] at l
  rw [sum_const,Nat.nsmul_eq_mul,card_sdiff_of_subset ha,F.sizeA] at h
  have portions := sum_sdiff (f:=fun x => G.degree x) ha
  have sa := F.sumA
  rw [mass] at sa
  have bound := card_le_card ha
  rw [F.sizeA] at bound
  omega

#print axioms cut
end Erdos23AdjacentNine.SingleContact23
