import ExteriorMatching85

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.ExteriorOddPair85
open TripleWing15
open OuterRows15 (wings)
open TwinRegion85 (twins)
open FiveTotals16 (edgesOn)
open private N from Deficit85
open private mask mask_add mask_disjoint Independent neighbor_independent FiveHighParts.induced_volume from AdjacentNine
open private cross_count from SixBipartition16
open private zero_edges from SixteenEvenCut85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- If both odd vertices have degree seven and lie outside the two root
neighbourhoods of adjacent full triples, some cut loses at most 17 edges. -/
theorem exterior_pair_cut {a b u v : V} (tri : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (adj : G.Adj a b) (da : G.degree a=8) (db : G.degree b=8)
    (ta : (twins G a).card=3) (tb : (twins G b).card=3)
    (ne : u≠v) (du : G.degree u=7) (dv : G.degree v=7)
    (odds : ∀ x,G.degree x%2=1 ↔ x=u ∨ x=v)
    (ud : u∈outer G a b) (vd : v∈outer G a b) :
    ∃ coloring : V → Bool,lossOn G univ coloring≤34 := by
  classical
  by_contra bad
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
  have ev (x) (off : x∉D) : G.degree x%2=0 := by
    have n : ¬(x=u ∨ x=v) := by rintro (rfl|rfl) <;> contradiction
    have := (odds x).not.mpr n
    omega
  have whole := sum_add_sum_compl D (fun x => G.degree x)
  rw [G.sum_degrees_eq_twice_card_edges,mass] at whole
  have evenOut : 2 ∣ ∑ x∈Dᶜ,G.degree x := Finset.dvd_sum fun x xm => Nat.dvd_of_mod_eq_zero (ev x (mem_compl.mp xm))
  have extCap := sum_le_sum (s:=Dᶜ) (fun x _ => cap x)
  rw [sum_const,Nat.nsmul_eq_mul,card_compl,order,dc] at extCap
  obtain ⟨_,budget,_⟩ := AdjacentOddWings85.obstruction G tri order mass cap adj da db ta tb bad
  change s=2*e+36 ∨ s=2*e+37 at budget
  change s+_=2*85 at whole
  have exactBudget : s=2*e+36 := by omega
  have three : 3≤e := by omega
  have il : Independent G L := fun x xm y ym => indN a x (mem_sdiff.mp xm).1 y (mem_sdiff.mp ym).1
  have ir : Independent G R := fun x xm y ym => indN b x (mem_sdiff.mp xm).1 y (mem_sdiff.mp ym).1
  have crossEdges := cross_count G R L W sep.symm (union_comm R L) ir il
  have raw := TripleWing15.budget G tri mass adj db ta tb left right
  change cross G L R+s=46+e at raw
  change cross G L R=edgesOn G W at crossEdges
  have wingsBudget : edgesOn G W+e=10 := by omega
  have contact (w) (wm : w∈W) (full : G.degree w=8) : 0<(mask G W w).card := by
    by_contra! zero
    have vanish {T : Finset V} (sub : T⊆W) : (mask G T w).card=0 := by
      have := card_le_card (show mask G T w⊆mask G W w from inter_subset_inter_left sub)
      omega
    rcases mem_union.mp wm with wl|wr
    · have g := left.wingDegree w wl
      rw [vanish (T:=R) subset_union_right] at g
      exact bad (ExteriorWingMove85.move_cut G A B D tri ab rfl dc (indN a) (indN b) exactBudget
        (mem_sdiff.mp wl).1 full (by change (mask G (outer G a b) w).card=5; omega))
    · have g := right.wingDegree w wr
      rw [swap,vanish (T:=L) subset_union_left] at g
      exact bad (ExteriorWingMove85.move_cut G B A D tri ab.symm swap.symm dc (indN b) (indN a) exactBudget
        (mem_sdiff.mp wr).1 full (by omega))
  have maxRow := ExteriorWingMove85.seven_wing_neighbours G D W tri order mass cap dc wd
    (fun w wm => ev w (Finset.disjoint_left.mp wd wm)) exactBudget wingsBudget contact
  have part (x) (xm : x∈D) : G.degree x=h x+r x := by
    have g := left.outerDegree x xm
    rw [←mask_add G x L R sep] at g
    exact g
  have total := sum_congr (s₁:=D) rfl part
  rw [sum_add_distrib,show (∑ x∈D,r x)=2*e from FiveHighParts.induced_volume G D] at total
  change s=(∑ x∈D,h x)+2*e at total
  have sumh : (∑ x∈D,h x)=36 := by omega
  obtain ⟨c,cm,ind⟩ := ExteriorMatching85.star G D W dc wc tri (fun x _ => maxRow x) sumh (by change 0<e; omega)
  let P := D.erase c
  have ps : P⊆D := erase_subset _ _
  have singleton : D\P={c} := by ext x; by_cases hx : x=c <;> simp [P,hx,cm]
  have iq : Independent G (D\P) := by rw [singleton]; intro x xm y ym; simp only [mem_singleton] at xm ym; subst x; subst y; exact G.loopless.irrefl _
  have forced := OddTripleCut85.separating_orientation G tri order mass cap adj da db ta tb ne odds bad P ps ind iq
  have offA {x : V} (xm : x∈D) : x∉N G a := fun g => mem_compl.mp xm (mem_union_left _ g)
  have center : c=u ∨ c=v := by
    by_contra! neither
    have uc : u≠c := neither.1.symm
    have vc : v≠c := neither.2.symm
    simp [P,offA ud,offA vd,uc,vc,show u∈D from ud,show v∈D from vd] at forced
  obtain ⟨t,degC,exception⟩ : ∃ t : V,G.degree c=7 ∧ ∀ x,x≠c → x≠t → G.degree x%2=0 := by
    rcases center with rfl|rfl
    · refine ⟨v,du,?_⟩
      intro x xc xv
      have := (odds x).not.mpr (not_or.mpr ⟨xc,xv⟩)
      omega
    · refine ⟨u,dv,?_⟩
      intro x xc xu
      have := (odds x).not.mpr (not_or.mpr ⟨xu,xc⟩)
      omega
  have central := cross_count G P {c} D (by simp [P]) (by ext x; by_cases eq : x=c <;> simp [P,eq,cm]) ind (singleton ▸ iq)
  rw [sum_singleton] at central
  have maskC : mask G P c=mask G D c := by
    ext x; by_cases eq : x=c
    · subst x; simp [mask,P]
    · simp [mask,P,eq]
  rw [maskC] at central
  change r c=e at central
  have l := left.overlap c cm
  have q := right.overlap c (swap ▸ cm)
  have p := left.outerDegree c cm
  change G.degree c=_+_+r c at p
  have pc := part c cm
  have count : r c=3 := by omega
  have hc : h c=4 := by omega
  have adjBound {x y} (xy : G.Adj x y) : h x+h y≤10 := by
    rw [←wc,←card_union_of_disjoint (mask_disjoint G tri W xy)]
    exact card_le_card (union_subset inter_subset_right inter_subset_right)
  have low (x) (xp : x∈P) : h x≤6+(if x=t then 1 else 0) := by
    have xc := (mem_erase.mp xp).1
    by_cases eq : x=t
    · subst x; simpa using maxRow t
    · simp only [if_neg eq,Nat.add_zero]
      by_cases cx : G.Adj c x
      · have := adjBound cx; omega
      · have no : mask G D x=∅ := eq_empty_iff_forall_notMem.mpr (by
          intro y ym
          obtain ⟨xy,yd⟩ := mem_inter.mp ym
          have edge := (G.mem_neighborFinset _ _).mp xy
          by_cases yc : y=c
          · exact cx (yc ▸ edge.symm)
          · exact ind _ xp _ (mem_erase.mpr ⟨yc,yd⟩) edge)
        have px := part x (ps xp)
        have rr : r x=0 := by simp [r,no]
        have := exception x xc eq
        have mx := maxRow x
        change h x≤7 at mx
        omega
  have sumLow := sum_le_sum low
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,show P.card=5 by simp [P,cm,dc]] at sumLow
  have one : (∑ x∈P,if x=t then 1 else 0)≤1 := by by_cases tm : t∈P <;> simp [tm]
  have allRows := add_sum_erase D h cm
  change h c+(∑ x∈P,h x)=_ at allRows
  omega

#print axioms exterior_pair_cut
end Erdos23AdjacentNine.ExteriorOddPair85
