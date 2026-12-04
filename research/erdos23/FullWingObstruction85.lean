import FullStarCentre85
import OppositeWingTriple85
import OddExteriorVolume85

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FullWingObstruction85
open TripleWing15
open OuterRows15 (wings)
open TwinRegion85 (twins)
open FiveTotals16 (edgesOn)
open private N totalDeficit from Deficit85
open private mask mask_add mask_disjoint Independent neighbor_independent FiveHighParts.induced_volume shift_into from AdjacentNine
open private crosses cross_count from SixBipartition16
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- In any obstruction with two adjacent full triples, all degree
deficits lie among the six exterior vertices, one of which has degree five. -/
theorem obstruction {a b : V} (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (adj : G.Adj a b) (da : G.degree a=8) (db : G.degree b=8)
    (ta : (twins G a).card=3) (tb : (twins G b).card=3)
    (bad : ¬∃ coloring : V → Bool,lossOn G univ coloring≤34) :
    (∑ x∈outer G a b,G.degree x)=42 ∧ (∀ x∉outer G a b,G.degree x=8) ∧ (∃ c∈outer G a b,G.degree c=5) := by
  classical
  have tri := sat.prop
  let A := N G a
  let B := N G b
  let D := outer G a b
  let L := wing G a b
  let R := wing G b a
  let W := wings G a b
  let e := edgesOn G D
  let s := ∑ x∈D,G.degree x
  let h := fun x => (mask G W x).card
  let r := fun x => (mask G D x).card
  have ab : Disjoint A B := by simpa [A,B,mask] using mask_disjoint G tri univ adj
  have dc : D.card=6 := by
    change (A∪B)ᶜ.card=6
    rw [card_compl,order,card_union_of_disjoint ab]
    simp only [A,B,G.card_neighborFinset_eq_degree,da,db]
  have indN (j : V) : Independent G (N G j) := fun x xm y ym => neighbor_independent G tri j x y xm ym
  have alpha := (Nine85.independence_in_obstruction_85 G tri order mass cap bad).le
  have left := side G tri alpha adj da ta tb
  have right := side G tri alpha adj.symm db tb ta
  have sep : Disjoint L R := ab.mono sdiff_subset sdiff_subset
  have wd : Disjoint W D := OuterRows15.wings_disjoint G
  have wc : W.card=10 := by change (L∪R).card=10; rw [card_union_of_disjoint sep,left.size,right.size]
  have swap : outer G b a=D := by simp only [D,outer,union_comm (N G b) (N G a)]
  have whole := sum_add_sum_compl D (fun x => G.degree x)
  rw [G.sum_degrees_eq_twice_card_edges,mass] at whole
  have extCap := sum_le_sum (s:=Dᶜ) (fun x _ => cap x)
  rw [sum_const,Nat.nsmul_eq_mul,card_compl,order,dc] at extCap
  obtain ⟨_,budget,_⟩ := AdjacentOddWings85.obstruction G tri order mass cap adj da db ta tb bad
  change s=2*e+36 ∨ s=2*e+37 at budget
  change s+_=2*85 at whole
  have odd : s%2≠1 := fun h => bad (OddExteriorVolume85.odd_sum_cut G sat order mass cap adj da db ta tb h)
  have exactBudget : s=2*e+36 := by omega
  have three : 3≤e := by omega
  have il : Independent G L := fun x xm y ym => indN a x (mem_sdiff.mp xm).1 y (mem_sdiff.mp ym).1
  have ir : Independent G R := fun x xm y ym => indN b x (mem_sdiff.mp xm).1 y (mem_sdiff.mp ym).1
  have crossEdges := cross_count G R L W sep.symm (union_comm R L) ir il
  have raw := TripleWing15.budget G tri mass adj db ta tb left right
  change cross G L R+s=46+e at raw
  change cross G L R=edgesOn G W at crossEdges
  have wingsBudget : edgesOn G W+e=10 := by omega
  have part (x) (xm : x∈D) : G.degree x=h x+r x := by
    have g := left.outerDegree x xm
    rw [←mask_add G x L R sep] at g
    exact g
  have total := sum_congr (s₁:=D) rfl part
  rw [sum_add_distrib,show (∑ x∈D,r x)=2*e from FiveHighParts.induced_volume G D] at total
  change s=(∑ x∈D,h x)+2*e at total
  have sumh : (∑ x∈D,h x)=36 := by omega
  have wingRow (w) (wm : w∈W) : G.degree w=3+(mask G W w).card+(mask G D w).card := by
    rcases mem_union.mp wm with wl|wr
    · have away := crosses G L R il w wl
      change mask G W w=mask G R w at away
      have eq := left.wingDegree w wl
      change G.degree w=3+(mask G R w).card+(mask G D w).card at eq
      rwa [←away] at eq
    · have away := crosses G R L ir w wr
      rw [union_comm R L] at away
      change mask G W w=mask G L w at away
      have eq := right.wingDegree w wr
      rw [swap] at eq
      change G.degree w=3+(mask G L w).card+(mask G D w).card at eq
      rwa [←away] at eq
  let d := fun w => 8-G.degree w
  have global := totalDeficit G order mass cap
  have own := sum_congr (s₁:=D) rfl (fun x _ => Nat.sub_add_cancel (cap x))
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,dc] at own
  change (∑ x∈D,d x)+s=6*8 at own
  have centreDegree {c : V} (cm : c∈D) (ind : Independent G (D.erase c)) : r c=e := by
    let P := D.erase c
    have iq : Independent G {c} := by
      intro x xm y ym; rw [mem_singleton.mp xm,mem_singleton.mp ym]; exact G.loopless.irrefl _
    have central := cross_count G P {c} D (by simp [P]) (by ext x; by_cases eq : x=c <;> simp [P,eq,cm]) ind iq
    rw [sum_singleton] at central
    have maskC : mask G P c=mask G D c := by
      ext x; by_cases eq : x=c
      · subst x; simp [mask,P]
      · simp [mask,P,eq]
    rw [maskC] at central
    exact central
  have stable {c : V} (cm : c∈D) : G.degree c≤2*h c+1 := by
    have iq : Independent G {c} := by
      intro x xm y ym; rw [mem_singleton.mp xm,mem_singleton.mp ym]; exact G.loopless.irrefl _
    have optimal := WingsTogether15.wing_loss G tri mass left right sep
    change lossOn G univ (fun x => decide (x∈W))+2*s=110+4*e at optimal
    have cw := fun hm => Finset.disjoint_left.mp wd hm cm
    have move := shift_into G W {c} (disjoint_singleton_right.mpr cw) iq
    rw [sum_singleton,sum_singleton] at move
    change lossOn G univ _+2*G.degree c=lossOn G univ (fun x => decide (x∈W))+4*h c at move
    have fail := not_exists.mp bad (fun x => decide (x∈W∪{c}))
    omega
  have answer : s=42 := by
    by_contra different
    have four : 4≤e := by omega
    have no : ¬∃ c∈D,Independent G (D.erase c) := by
      rintro ⟨c,cm,ind⟩
      have central := centreDegree cm ind
      have lbound := left.overlap c cm
      have rbound := right.overlap c (swap ▸ cm)
      have split := left.outerDegree c cm
      change G.degree c=_+_+r c at split
      have balance := stable cm
      have pc := part c cm
      omega
    obtain ⟨S,sub,sc,two⟩ := MatchedExterior85.four_set G D tri (by change 0<e; omega) no
    obtain ⟨exactly,eight,upper⟩ := MatchedExterior85.tight_rows G D W S dc wc cap sub sc two part sumh
    change e≤4 at upper
    have we : edgesOn G W=6 := by omega
    let Y := D\S
    have yc : Y.card=2 := by rw [show Y=D\S from rfl,card_sdiff_of_subset sub,dc,sc]
    obtain ⟨x,xm⟩ := card_pos.mp (show 0<Y.card by omega)
    have used := sum_le_sum_of_subset_of_nonneg (f:=d) (subset_univ (W∪D)) (fun _ _ _ => Nat.zero_le _)
    rw [sum_union wd] at used
    change (∑ w∈W,d w)+(∑ x∈D,d x)≤∑ x,d x at used
    change (∑ x,d x)=6 at global
    have delta : (∑ w∈W,d w)≤2 := by omega
    have row (w) (wm : w∈W) : G.degree w=5+(mask G W w).card+(mask G Y w).card := by
      have splitD := mask_add G w S Y disjoint_sdiff_self_right
      rw [union_sdiff_of_subset sub,exactly w wm] at splitD
      have h := wingRow w wm
      rw [splitD] at h; omega
    obtain ⟨z,zw,count,leaves⟩ := WingStar85.three_leaves G W Y tri cap wc yc we row delta (eight x xm)
    rcases mem_union.mp zw with zl|zr
    · exact bad (OppositeWingTriple85.cut G sat order mass cap adj.symm da ta D W S swap.symm
        (union_comm L R) zl sub sc exactly count leaves)
    · exact bad (OppositeWingTriple85.cut G sat order mass cap adj db tb D W S rfl rfl zr sub sc exactly count leaves)
  have outsideFull (x) (off : x∉D) : G.degree x=8 := by
    have all := sum_add_sum_compl D d
    change (∑ x,d x)=6 at global
    have one := single_le_sum (s:=Dᶜ) (f:=d) (fun _ _ => Nat.zero_le _) (mem_compl.mpr off)
    have bound := cap x
    change 8-G.degree x≤_ at one
    omega
  refine ⟨answer,outsideFull,?_⟩
  have er : e=3 := by omega
  have we : edgesOn G W=7 := by omega
  have fullW (w) (wm : w∈W) := outsideFull w (Finset.disjoint_left.mp wd wm)
  have contact (w) (wm : w∈W) (full : G.degree w=8) : 0<(mask G W w).card := by
    by_contra! zero
    have eq := wingRow w wm
    have five : (mask G D w).card=5 := by omega
    rcases mem_union.mp wm with wl|wr
    · exact bad (ExteriorWingMove85.move_cut G A B D tri ab rfl dc (indN a) (indN b) exactBudget (mem_sdiff.mp wl).1 full five)
    · exact bad (ExteriorWingMove85.move_cut G B A D tri ab.symm swap.symm dc (indN b) (indN a) exactBudget (mem_sdiff.mp wr).1 full five)
  have small := ExteriorWingMove85.seven_wing_neighbours G D W tri order mass cap dc wd
    (fun w wm => by rw [fullW w wm]) exactBudget wingsBudget contact
  obtain ⟨c,cm,ind⟩ := ExteriorMatching85.star G D W dc wc tri (fun x _ => small x) sumh (by change 0<e; omega)
  have central := centreDegree cm ind
  have rc : r c=3 := central.trans er
  have pc := part c cm
  obtain ⟨upper,forced⟩ := FullStarCentre85.centre G D W dc tri we (fun w wm => (fullW w wm).symm.trans (wingRow w wm))
    (fun x _ => small x) sumh cm rc
  have balance := stable cm
  change h c≤3 at upper
  by_cases five : G.degree c=5
  · exact ⟨c,cm,five⟩
  have hc3 : h c=3 := by omega
  obtain ⟨j,jm,jh⟩ := forced hc3
  obtain ⟨dj,tj⟩ := ExteriorLeafTwins85.triple G sat D W rfl wd wc cm ind rc hc3 jm jh part
  have jd : j∈D := (mem_inter.mp jm).2
  have offA : j∉N G a := fun g => mem_compl.mp jd (mem_union_left _ g)
  have offB : j∉N G b := fun g => mem_compl.mp jd (mem_union_right _ g)
  have diff : N G a≠N G j := by
    intro eq
    have bj : b∈N G j := by rw [←eq]; exact (G.mem_neighborFinset _ _).mpr adj
    exact offB ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp bj).symm)
  exact False.elim (bad (TwoTripleCut14.nonadjacent_cut_85 G sat order mass cap diff
    (fun g => offA ((G.mem_neighborFinset _ _).mpr g)) da dj ta tj))

/-- Two full triples suffice whenever the only two odd vertices both
have degree seven, regardless of their locations. -/
theorem two_sevens_cut {a b u v : V} (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (diff : N G a≠N G b) (da : G.degree a=8) (db : G.degree b=8)
    (ta : (twins G a).card=3) (tb : (twins G b).card=3)
    (ne : u≠v) (du : G.degree u=7) (dv : G.degree v=7)
    (odds : ∀ x,G.degree x%2=1 ↔ x=u ∨ x=v) :
    ∃ f : V → Bool,lossOn G univ f≤34 := by
  classical
  by_contra bad
  obtain ⟨adj,sides⟩ := OddExteriorVolume85.opposite_neighbourhoods G sat order mass cap diff da db ta tb ne du dv odds bad
  obtain ⟨_,full,_⟩ := obstruction G sat order mass cap adj da db ta tb bad
  have off : u∉outer G a b := fun ud => (mem_compl.mp ud) (sides.elim
    (fun h => mem_union_left _ ((G.mem_neighborFinset _ _).mpr h.1))
    (fun h => mem_union_right _ ((G.mem_neighborFinset _ _).mpr h.2)))
  have := full u off
  omega

#print axioms obstruction
#print axioms two_sevens_cut
end Erdos23AdjacentNine.FullWingObstruction85
