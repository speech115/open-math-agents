import SixOuterCut85
import WingsTogether15
import TwoTripleCut14

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.AdjacentOddWings85
open TripleWing15
open TwinRegion85 (twins)
open FiveTotals16 (edgesOn)
open OuterRows15 (wings)
open private N from Deficit85
open private mask mask_add mask_disjoint Independent neighbor_independent FiveHighParts.induced_volume from AdjacentNine
open private even_loss from Singleton85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem cycle_budget (D W : Finset V) (dc : D.card=6) (wc : W.card=10)
    (tri : G.CliqueFree 3) (cap : ∀ v,G.degree v≤8)
    (part : ∀ x∈D,G.degree x=(mask G W x).card+(mask G D x).card)
    (g : Fin 5 ↪ V) (sub : univ.map g⊆D) (cycle : ∀ i,G.Adj (g i) (g (i+1))) :
    (∑ x∈D,G.degree x)≤33+2*edgesOn G D := by
  classical
  let C := univ.map g
  have edge (i : Fin 5) : (mask G W (g i)).card+(mask G W (g (i+1))).card≤10 := by
    rw [←card_union_of_disjoint (mask_disjoint G tri W (cycle i)),←wc]
    exact card_le_card (union_subset inter_subset_right inter_subset_right)
  have bound := sum_le_sum (s:=univ) fun i _ => edge i
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at bound
  have shift := Equiv.sum_comp (Equiv.addRight (1 : Fin 5)) (fun i => (mask G W (g i)).card)
  change (∑ i : Fin 5,(mask G W (g (i+1))).card)=_ at shift
  have dw : (∑ x∈C,(mask G W x).card)≤25 := by
    change (∑ x∈univ.map g,(mask G W x).card)≤25
    rw [sum_map]; omega
  have onCycle := sum_congr (s₁:=C) rfl (fun x xm => part x (sub xm))
  rw [sum_add_distrib] at onCycle
  have inner := sum_le_sum_of_subset_of_nonneg (f:=fun v => (mask G D v).card) sub (fun _ _ _ => Nat.zero_le _)
  have vol := FiveHighParts.induced_volume G D
  change (∑ x∈D,(mask G D x).card)=2*edgesOn G D at vol
  have outside := sum_le_sum (s:=D\C) (fun v _ => cap v)
  rw [sum_const,Nat.nsmul_eq_mul,card_sdiff_of_subset sub,dc,show C.card=5 by simp [C]] at outside
  have total := sum_sdiff (f:=fun v => G.degree v) sub
  change (∑ v∈D\C,G.degree v)+(∑ v∈C,G.degree v)=_ at total
  change (∑ v∈C,(mask G D v).card)≤_ at inner
  omega

/-- For two adjacent full triples, any obstruction to the seventeen-edge
cut has a bipartite six-vertex exterior and already admits an eighteen-edge
cut. Its exterior degree sum assumes one of just two values. -/
theorem obstruction {a b : V} (tri : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (adj : G.Adj a b) (da : G.degree a=8) (db : G.degree b=8)
    (ta : (twins G a).card=3) (tb : (twins G b).card=3)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let D := outer G a b
    let e := edgesOn G D
    let s := ∑ x∈D,G.degree x
    (∃ P⊆D,Independent G P ∧ Independent G (D\P)) ∧
      (s=2*e+36 ∨ s=2*e+37) ∧ ∃ c : V → Bool,lossOn G univ c=36 := by
  classical
  intro D e s
  let A := N G a
  let B := N G b
  let W := wings G a b
  have ab : Disjoint A B := by simpa [A,B,mask] using mask_disjoint G tri univ adj
  have dc : D.card=6 := by
    change (A∪B)ᶜ.card=6
    rw [card_compl,order,card_union_of_disjoint ab]
    simp only [A,B,G.card_neighborFinset_eq_degree,da,db]
  have alpha := (Nine85.independence_in_obstruction_85 G tri order mass cap bad).le
  have left := side G tri alpha adj da ta tb
  have right := side G tri alpha adj.symm db tb ta
  have sep : Disjoint (wing G a b) (wing G b a) := ab.mono sdiff_subset sdiff_subset
  have wc : W.card=10 := by
    change (wing G a b∪wing G b a).card=10
    rw [card_union_of_disjoint sep,left.size,right.size]
  have part (v) (vd : v∈D) : G.degree v=(mask G W v).card+(mask G D v).card := by
    have h := left.outerDegree v vd
    rw [←mask_add G v _ _ sep] at h
    exact h
  have together := WingsTogether15.wing_loss G tri mass left right sep
  change lossOn G univ (fun x => decide (x∈W))+2*s=110+4*e at together
  have lower (c : V → Bool) : 36≤lossOn G univ c := by
    have := not_exists.mp bad c
    obtain ⟨k,h⟩ := even_loss G c
    omega
  obtain ⟨P,ps,shape⟩ := SixOuterCut85.cut_or_pentagon G D dc tri
  obtain ⟨c,score⟩ := WingCut15.flip G A B D P ab rfl ps
    (fun x hx y hy => neighbor_independent G tri a x y hx hy)
    (fun x hx y hy => neighbor_independent G tri b x y hx hy)
  change lossOn G univ c+2*(∑ x∈P,(mask G (D\P) x).card)≤s at score
  have minc := lower c
  have minw := lower (fun x => decide (x∈W))
  rcases shape with ⟨allEdges,ip,iq⟩|⟨almost,g,sub,cycle⟩
  · change e=_ at allEdges
    rw [←allEdges] at score
    refine ⟨⟨P,ps,ip,iq⟩,by omega,?_⟩
    by_cases eq : s=2*e+36
    · exact ⟨c,by omega⟩
    · exact ⟨fun x => decide (x∈W),by omega⟩
  · have lim := cycle_budget G D W dc wc tri cap part g sub cycle
    change s≤33+2*e at lim
    change e≤_ at almost
    omega

/-- A five-cycle outside both root neighbourhoods gives the seventeen-edge
cut directly. No restriction on the other degrees beyond the cap is needed. -/
theorem pentagon_cut {a b : V} (tri : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (adj : G.Adj a b) (da : G.degree a=8) (db : G.degree b=8)
    (ta : (twins G a).card=3) (tb : (twins G b).card=3)
    (g : Fin 5 ↪ V) (sub : univ.map g⊆outer G a b) (cycle : ∀ i,G.Adj (g i) (g (i+1))) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  obtain ⟨⟨P,_,ip,iq⟩,_,_⟩ := obstruction G tri order mass cap adj da db ta tb bad
  have odd : ∀ f : Fin 5 → Bool,∃ i,f i=f (i+1) := by decide
  obtain ⟨i,eq⟩ := odd (fun j => decide (g j∈P))
  have same : g i∈P ↔ g (i+1)∈P := by simpa only [decide_eq_decide] using eq
  have cm (j : Fin 5) : g j∈outer G a b := sub (mem_map_of_mem _ (mem_univ j))
  by_cases onSide : g i∈P
  · exact ip _ onSide _ (same.mp onSide) (cycle i)
  · exact iq _ (mem_sdiff.mpr ⟨cm _,onSide⟩) _ (mem_sdiff.mpr ⟨cm _,fun h => onSide (same.mpr h)⟩) (cycle i)

/-- The eighteen-edge bound holds for any two *distinct* full triple
classes, irrespective of the degrees of the remaining vertices. -/
theorem two_triple_cut {a b : V} (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (diff : N G a≠N G b) (da : G.degree a=8) (db : G.degree b=8)
    (ta : (twins G a).card=3) (tb : (twins G b).card=3) :
    ∃ c : V → Bool,lossOn G univ c≤36 := by
  by_cases good : ∃ c : V → Bool,lossOn G univ c≤34
  · obtain ⟨c,h⟩ := good
    exact ⟨c,by omega⟩
  by_cases adj : G.Adj a b
  · obtain ⟨_,_,c,h⟩ := obstruction G sat.prop order mass cap adj da db ta tb good
    exact ⟨c,h.le⟩
  · exact False.elim (good (TwoTripleCut14.nonadjacent_cut_85 G sat order mass cap diff adj da db ta tb))

#print axioms obstruction
#print axioms pentagon_cut
#print axioms two_triple_cut
end Erdos23AdjacentNine.AdjacentOddWings85
