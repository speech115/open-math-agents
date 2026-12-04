import ExteriorLeafTwins85
import ExteriorOddPair85

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.OddExteriorVolume85
open TripleWing15
open OuterRows15 (wings)
open TwinRegion85 (twins)
open FiveTotals16 (edgesOn)
open private N from Deficit85
open private mask mask_add mask_disjoint Independent neighbor_independent FiveHighParts.induced_volume from AdjacentNine
open private cross_count from SixBipartition16
open private zero_edges from SixteenEvenCut85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- For adjacent full triple classes, an odd exterior degree sum forces
a cut with at most seventeen monochromatic edges. -/
theorem odd_sum_cut {a b : V} (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (adj : G.Adj a b) (da : G.degree a=8) (db : G.degree b=8)
    (ta : (twins G a).card=3) (tb : (twins G b).card=3)
    (odd : (∑ x∈outer G a b,G.degree x)%2=1) :
    ∃ coloring : V → Bool,lossOn G univ coloring≤34 := by
  classical
  by_contra bad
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
  change s%2=1 at odd
  have exactBudget : s=2*e+37 := by omega
  have three : 3≤e := by omega
  have il : Independent G L := fun x xm y ym => indN a x (mem_sdiff.mp xm).1 y (mem_sdiff.mp ym).1
  have ir : Independent G R := fun x xm y ym => indN b x (mem_sdiff.mp xm).1 y (mem_sdiff.mp ym).1
  have crossEdges := cross_count G R L W sep.symm (union_comm R L) ir il
  have raw := TripleWing15.budget G tri mass adj db ta tb left right
  change cross G L R+s=46+e at raw
  change cross G L R=edgesOn G W at crossEdges
  have wingsBudget : edgesOn G W+e=9 := by omega
  have contact (w) (wm : w∈W) (full : G.degree w=8) : 0<(mask G W w).card := by
    by_contra! zero
    have vanish {T : Finset V} (sub : T⊆W) : (mask G T w).card=0 := by
      have := card_le_card (show mask G T w⊆mask G W w from inter_subset_inter_left sub)
      omega
    rcases mem_union.mp wm with wl|wr
    · have g := left.wingDegree w wl
      rw [vanish (T:=R) subset_union_right] at g
      exact bad (ExteriorWingMove85.move_cut_of_le G A B D tri ab rfl dc (indN a) (indN b) exactBudget.le
        (mem_sdiff.mp wl).1 full (by change (mask G (outer G a b) w).card=5; omega))
    · have g := right.wingDegree w wr
      rw [swap,vanish (T:=L) subset_union_left] at g
      exact bad (ExteriorWingMove85.move_cut_of_le G B A D tri ab.symm swap.symm dc (indN b) (indN a) exactBudget.le
        (mem_sdiff.mp wr).1 full (by omega))
  have part (x) (xm : x∈D) : G.degree x=h x+r x := by
    have g := left.outerDegree x xm
    rw [←mask_add G x L R sep] at g
    exact g
  have total := sum_congr (s₁:=D) rfl part
  rw [sum_add_distrib,show (∑ x∈D,r x)=2*e from FiveHighParts.induced_volume G D] at total
  change s=(∑ x∈D,h x)+2*e at total
  have sumh : (∑ x∈D,h x)=37 := by omega
  have weak (x) (_ : x∈D) : h x≤8 := (card_le_card (show mask G W x⊆N G x from inter_subset_left)).trans ((G.card_neighborFinset_eq_degree _).le.trans (cap x))
  obtain ⟨c,cm,ind⟩ := ExteriorMatching85.star_of_sum G D W dc wc tri weak (by change 20+2*8<(∑ x∈D,h x); omega) (by change 0<e; omega)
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
  change r c=e at central
  have lbound := left.overlap c cm
  have rbound := right.overlap c (swap ▸ cm)
  have split := left.outerDegree c cm
  change G.degree c=_+_+r c at split
  have optimal := WingsTogether15.wing_loss G tri mass left right sep
  change lossOn G univ (fun x => decide (x∈W))+2*s=110+4*e at optimal
  have stable := ExteriorStarBounds85.stable G W (by omega) bad (fun cw => Finset.disjoint_left.mp wd cw cm)
  change G.degree c≤2*h c at stable
  have pc := part c cm
  have er : e=3 := by omega
  have rc : r c=3 := by omega
  have lower : 3≤h c := by omega
  have small := ExteriorStarBounds85.seven G D W tri order mass cap dc wd (by change s=43; omega)
    (by omega) contact
  obtain ⟨hc,j,jm,jh⟩ := ExteriorStarBounds85.leaf G D W dc wc tri (fun x _ => small x) sumh cm rc lower
  obtain ⟨dj,tj⟩ := ExteriorLeafTwins85.triple G sat D W rfl wd wc cm ind rc hc jm jh part
  have jd : j∈D := (mem_inter.mp jm).2
  have offA : j∉N G a := fun g => mem_compl.mp jd (mem_union_left _ g)
  have offB : j∉N G b := fun g => mem_compl.mp jd (mem_union_right _ g)
  have diff : N G a≠N G j := by
    intro eq
    have bj : b∈N G j := by rw [←eq]; exact (G.mem_neighborFinset _ _).mpr adj
    exact offB ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp bj).symm)
  exact bad (TwoTripleCut14.nonadjacent_cut_85 G sat order mass cap diff
    (fun g => offA ((G.mem_neighborFinset _ _).mpr g)) da dj ta tj)

/-- One odd vertex in the six-vertex exterior suffices, with no
restrictions on the locations or number of odd vertices elsewhere. -/
theorem single_odd_cut {a b u : V} (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (adj : G.Adj a b) (da : G.degree a=8) (db : G.degree b=8)
    (ta : (twins G a).card=3) (tb : (twins G b).card=3)
    (ud : u∈outer G a b) (du : G.degree u%2=1)
    (others : ∀ x∈outer G a b,x≠u → G.degree x%2=0) :
    ∃ coloring : V → Bool,lossOn G univ coloring≤34 := by
  apply odd_sum_cut G sat order mass cap adj da db ta tb
  let D := outer G a b
  have sum := add_sum_erase D (fun x => G.degree x) ud
  have ev : 2 ∣ ∑ x∈D.erase u,G.degree x := dvd_sum fun x xm =>
    Nat.dvd_of_mod_eq_zero (others x (mem_erase.mp xm).2 (mem_erase.mp xm).1)
  change (∑ x∈D,G.degree x)%2=1
  omega

/-- If the two odd vertices both have degree seven, any obstruction
with two distinct full triples must put one odd vertex in each root
neighbourhood. The two roots must themselves be adjacent. -/
theorem opposite_neighbourhoods {a b u v : V} (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (diff : N G a≠N G b) (da : G.degree a=8) (db : G.degree b=8)
    (ta : (twins G a).card=3) (tb : (twins G b).card=3)
    (ne : u≠v) (du : G.degree u=7) (dv : G.degree v=7)
    (odds : ∀ x,G.degree x%2=1 ↔ x=u ∨ x=v)
    (bad : ¬∃ f : V → Bool,lossOn G univ f≤34) :
    G.Adj a b ∧ ((G.Adj a u ∧ G.Adj b v) ∨ (G.Adj a v ∧ G.Adj b u)) := by
  classical
  have ab : G.Adj a b := by
    by_contra non
    exact bad (TwoTripleCut14.nonadjacent_cut_85 G sat order mass cap diff non da db ta tb)
  let D := outer G a b
  have both : ¬(u∈D ∧ v∈D) := fun h => bad (ExteriorOddPair85.exterior_pair_cut G sat.prop order mass cap ab da db ta tb ne du dv odds h.1 h.2)
  have only {x y : V} (xm : x∈D) (ym : y∉D) (rule : ∀ z,G.degree z%2=1 ↔ z=x ∨ z=y) : False := by
    apply bad (single_odd_cut G sat order mass cap ab da db ta tb xm ((rule x).2 (Or.inl rfl)) ?_)
    intro z zm zx
    have zy : z≠y := fun h => ym (h ▸ zm)
    have := (rule z).not.mpr (not_or.mpr ⟨zx,zy⟩)
    omega
  have us : u∉D := fun ud => only ud (fun vd => both ⟨ud,vd⟩) odds
  have vs : v∉D := fun vd => only vd us (fun z => (odds z).trans or_comm)
  have sides {x : V} (h : x∉D) : G.Adj a x ∨ G.Adj b x := by
    simpa only [D,outer,N,mem_compl,not_not,mem_union,G.mem_neighborFinset] using h
  have sameA : ¬(G.Adj a u ∧ G.Adj a v) := fun h => bad
    (OddTripleCut85.same_neighbourhood_cut G sat.prop order mass cap ab da db ta tb ne odds h.1 h.2)
  have sameB : ¬(G.Adj b u ∧ G.Adj b v) := fun h => bad
    (OddTripleCut85.same_neighbourhood_cut G sat.prop order mass cap ab.symm db da tb ta ne odds h.1 h.2)
  have su := sides us
  have sv := sides vs
  exact ⟨ab,by tauto⟩

#print axioms odd_sum_cut
#print axioms single_odd_cut
#print axioms opposite_neighbourhoods
end Erdos23AdjacentNine.OddExteriorVolume85
