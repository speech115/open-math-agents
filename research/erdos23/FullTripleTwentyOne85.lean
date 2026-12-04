import TwinCentresCut22

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FullTripleTwentyOne85
open FiveTotals16 (edgesOn)
open TripleExteriorFrame85 (exterior)
open TwinRegion85 (twins)
open private N from Deficit85
open private mask Independent neighbor_independent from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

theorem remaining (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (many : 14≤(univ.image (N G)).card) (a : V) (deg : G.degree a=8)
    (three : (twins G a).card=3) (bad : ¬∃ f : V → Bool,lossOn G univ f≤34) :
    edgesOn G (exterior G a)=21 := by
  exact (FullTripleTwentyThree85.remaining G sat order mass cap many a deg three bad).resolve_right
    (fun m => bad (TwinCentresCut22.cut G sat order mass cap many a deg three m))

/-- In the remaining exterior all eight rows are full. At least four of them
are distinct, and any two exterior degree-five vertices must be adjacent. -/
theorem profile (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (many : 14≤(univ.image (N G)).card) (a : V) (deg : G.degree a=8)
    (three : (twins G a).card=3) (bad : ¬∃ f : V → Bool,lossOn G univ f≤34) :
    let A := N G a
    let B := exterior G a
    let high := B.filter fun x => (mask G B x).card=5
    (∀ u∈A,G.degree u=8 ∧ (mask G B u).card=5) ∧ 4≤(A.image (mask G B)).card ∧
      (∀ x∈B,(mask G B x).card≤5) ∧ high.card≤2 ∧ ∀ x∈high,∀ y∈high,x≠y → G.Adj x y := by
  classical
  let A := N G a
  let B := exterior G a
  let high := B.filter fun x => (mask G B x).card=5
  have F := TripleExteriorFrame85.frame G sat.prop order mass a deg three
  have m := remaining G sat order mass cap many a deg three bad
  have t := F.sumA
  rw [m] at t
  have all := (sum_eq_sum_iff_of_le (s:=A) (fun x _ => cap x)).mp (show (∑ x∈A,G.degree x)=∑ _∈A,8 by
    rw [sum_const,Nat.nsmul_eq_mul,F.sizeA]; change (∑ x∈A,G.degree x)+21=85 at t; omega)
  have rows (u) (h : u∈A) : G.degree u=8 ∧ (mask G B u).card=5 := by
    have d := F.degreeA u h
    rw [all u h] at d
    exact ⟨all u h,by change 8=3+(mask G B u).card at d; omega⟩
  let C := A.image (mask G B)
  have bound (P) (pc : P∈C) : (A.filter fun u => mask G B u=P).card≤2 := by
    obtain ⟨u,um,rfl⟩ := mem_image.mp pc
    exact FullRowDiversity22.copies G sat order mass cap many a deg three bad _ (rows u um).2
  have ns := sum_le_sum bound
  have eq : (∑ P∈C,(A.filter fun u => mask G B u=P).card)=A.card :=
    (card_eq_sum_card_fiberwise (f:=mask G B) (fun x hx => mem_image_of_mem _ hx)).symm
  rw [eq,F.sizeA,sum_const,Nat.nsmul_eq_mul] at ns
  have budget (P : Finset V) (sub : P⊆B) (ind : Independent G P) :
      2*(∑ x∈P,(mask G B x).card) ≤ (∑ x∈P,G.degree x)+3 := by
    have cost := TripleExteriorFrame85.shore_exact G F P sub ind
    have vol := FiveSets23.independent_volume G B P sub ind
    have no : 34<lossOn G univ (fun x => decide (x∈A∪P)) := Nat.lt_of_not_ge (fun h => bad ⟨_,h⟩)
    change lossOn G univ (fun x => decide (x∈A∪P))+2*edgesOn G B=2*(∑ x∈P,G.degree x)+4*edgesOn G (B\P) at cost
    change edgesOn G B=21 at m
    omega
  have ceiling (x) (h : x∈B) : (mask G B x).card≤5 := by
    have t := budget {x} (singleton_subset_iff.mpr h) (fun i hi j hj => by
      obtain rfl := mem_singleton.mp hi; obtain rfl := mem_singleton.mp hj; exact G.loopless.irrefl _)
    rw [sum_singleton,sum_singleton] at t
    have := cap x; omega
  have clique (x) (xh : x∈high) (y) (yh : y∈high) (ne : x≠y) : G.Adj x y := by
    by_contra non
    have sub : ({x,y} : Finset V)⊆B := insert_subset (mem_filter.mp xh).1 (singleton_subset_iff.mpr (mem_filter.mp yh).1)
    have ind : Independent G ({x,y} : Finset V) := by
      intro i hi j hj
      simp only [mem_insert,mem_singleton] at hi hj
      rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
      · exact G.loopless.irrefl _
      · exact non
      · exact fun h => non h.symm
      · exact G.loopless.irrefl _
    have t := budget {x,y} sub ind
    rw [sum_pair ne,sum_pair ne,(mem_filter.mp xh).2,(mem_filter.mp yh).2] at t
    have := cap x; have := cap y; omega
  have two : high.card≤2 := by
    by_contra! large
    obtain ⟨x,y,z,xm,ym,zm,xy,xz,yz⟩ := two_lt_card_iff.mp large
    exact neighbor_independent G sat.prop x y z ((G.mem_neighborFinset _ _).mpr (clique x xm y ym xy))
      ((G.mem_neighborFinset _ _).mpr (clique x xm z zm xz)) (clique y ym z zm yz)
  exact ⟨rows,by change 4≤C.card; omega,ceiling,two,clique⟩

#print axioms remaining
#print axioms profile
end Erdos23AdjacentNine.FullTripleTwentyOne85
