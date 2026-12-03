import SixCycleQuot16

/-! Recover the two parts of the four-cycle and split the four low
vertices by their common neighbours on each part. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SixCycleSides16
open SixteenExchange (lows uniques fullRows)
open LowPairs16 (lowPair)
open FiveTotals16 (edgesOn)
open private mask neighbor_independent independent_zero Independent internal_sum mask_add volume_union FiveHighParts.induced_volume from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

structure Frame where
  X : Finset V
  Y : Finset V
  I : Finset V
  A : Finset V
  B : Finset V
  xc : X.card=2
  yc : Y.card=2
  ic : I.card=2
  ac : A.card=2
  bc : B.card=2
  sep : Disjoint X Y
  isoSep : Disjoint (X∪Y) I
  full : X∪Y∪I=fullRows G
  apart : Disjoint A B
  lows_eq : A∪B=lows G
  left : ∀ x∈X,lowPair G x=A
  right : ∀ y∈Y,lowPair G y=B
  cross : ∀ x∈X,∀ y∈Y,G.Adj x y
  isolated : ∀ v∈I,(G.neighborFinset v∩fullRows G).card=0

def Frame.flip (F : Frame G) : Frame G where
  X := F.Y; Y := F.X; I := F.I; A := F.B; B := F.A
  xc := F.yc; yc := F.xc; ic := F.ic; ac := F.bc; bc := F.ac
  sep := F.sep.symm; isoSep := (union_comm F.X F.Y) ▸ F.isoSep
  full := (union_comm F.X F.Y) ▸ F.full
  apart := F.apart.symm; lows_eq := (union_comm F.A F.B) ▸ F.lows_eq
  left := F.right; right := F.left
  cross := fun x xm y ym => (F.cross y ym x xm).symm
  isolated := F.isolated

theorem cycle_frame_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (fun v => G.neighborFinset v)).card=16) (p : V) (dp : G.degree p=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (four : edgesOn G (fullRows G)=4) : Nonempty (Frame G) := by
  classical
  let U := fullRows G
  let T := U.filter fun x => 0<(G.neighborFinset x∩U).card
  have tu : T⊆U := filter_subset _ _
  obtain ⟨tc,ic,act,iso⟩ := SixCycleSupport16.four_active_rows_85 G sat order mass cap types p dp bad four
  change T.card=4 at tc
  obtain ⟨x,xt⟩ := card_pos.mp (show 0<T.card by omega)
  let Y := G.neighborFinset x∩U
  let X := T\Y
  have yc : Y.card=2 := (act x xt).1
  have active {v w} (vm : v∈U) (wm : w∈U) (vw : G.Adj v w) : w∈T :=
    mem_filter.mpr ⟨wm,card_pos.mpr ⟨v,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr vw.symm,vm⟩⟩⟩
  have yt : Y⊆T := fun v vm => active (tu xt) (mem_inter.mp vm).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp vm).1)
  have xc : X.card=2 := by rw [show X=T\Y from rfl,card_sdiff_of_subset yt,tc,yc]
  have xu : X⊆U := sdiff_subset.trans tu
  have yu : Y⊆U := yt.trans tu
  have cross (v) (vm : v∈X) (w) (wm : w∈Y) : G.Adj v w := by
    have xw := (G.mem_neighborFinset _ _).mp (mem_inter.mp wm).1
    have sm : G.neighborFinset w∩U⊆X := by
      intro z zm
      have wz := (G.mem_neighborFinset _ _).mp (mem_inter.mp zm).1
      exact mem_sdiff.mpr ⟨active (yu wm) (mem_inter.mp zm).2 wz,fun zy =>
        neighbor_independent G sat.prop x w z (mem_inter.mp wm).1 (mem_inter.mp zy).1 wz⟩
    have eq := eq_of_subset_of_card_le sm (show X.card≤(G.neighborFinset w∩U).card by rw [xc,(act _ (yt wm)).1])
    exact ((G.mem_neighborFinset _ _).mp (mem_inter.mp (eq.symm ▸ vm)).1).symm
  obtain ⟨v,vm⟩ := card_pos.mp (show 0<X.card by omega)
  obtain ⟨w,wm⟩ := card_pos.mp (show 0<Y.card by omega)
  obtain ⟨lc,_,_,_⟩ := ContactBudget85.low_contact_budget_85 G sat order mass cap
    (show 14≤(univ.image (fun v => G.neighborFinset v)).card by omega) p dp bad
  obtain ⟨_,two,_⟩ := SixOriginalCut16.remaining_double_contacts_85 G sat order mass cap types p dp bad
  have opp (r s) (ru : r∈U) (su : s∈U) (rs : G.Adj r s) :=
    ((FiveSectors16.adjacent_iff G sat lc two r s ru su).mp rs).1
  let A := lowPair G v
  let B := lowPair G w
  have bEq : B=lows G\A := opp _ _ (xu vm) (yu wm) (cross _ vm _ wm)
  have aEq : A=lows G\B := opp _ _ (yu wm) (xu vm) (cross _ vm _ wm).symm
  have xyT : X∪Y=T := (union_comm ..).trans (union_sdiff_of_subset yt)
  exact ⟨⟨X,Y,U\T,A,B,xc,yc,ic,two _ (xu vm),two _ (yu wm),disjoint_sdiff.symm,
    xyT ▸ disjoint_sdiff,by rw [xyT,union_sdiff_of_subset tu],
    bEq ▸ disjoint_sdiff,by rw [bEq,union_sdiff_of_subset (show A⊆lows G from inter_subset_right)],
    fun r rm => (opp _ _ (yu wm) (xu rm) (cross _ rm _ wm).symm).trans aEq.symm,
    fun r rm => (opp _ _ (xu vm) (yu rm) (cross _ vm _ rm)).trans bEq.symm,
    cross,fun r rm => (iso r rm).1⟩⟩

#print axioms cycle_frame_85
end Erdos23AdjacentNine.SixCycleSides16
