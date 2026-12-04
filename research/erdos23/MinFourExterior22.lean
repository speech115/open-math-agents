import FullTripleTwentyThree85

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.MinFourExterior22
open FiveTotals16 (edgesOn)
open TripleExteriorFrame85 (Frame exterior)
open TwinRegion85 (twins)
open ExteriorRowMove85 (fiber)
open private mask Independent neighbor_independent from AdjacentNine
open private N from Deficit85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- At 22 exterior edges and minimum exterior degree four, at least four
of the seven full rows agree. Switching those copies yields a fourteen-edge cut. -/
theorem cut (tri : G.CliqueFree 3) {A B : Finset V} (F : Frame G A B)
    (cap : ∀ x,G.degree x≤8) (ia : Independent G A) (mass : edgesOn G B=22)
    (floor : ∀ x∈B,4≤(mask G B x).card) : ∃ c : V → Bool,lossOn G univ c≤28 := by
  classical
  by_contra bad
  let H := A.filter fun x => G.degree x=8
  have hc : 7≤H.card := by
    have upper := sum_le_sum (s:=A) (fun x _ => show G.degree x≤7+(if G.degree x=8 then 1 else 0) by
      have := cap x; split <;> omega)
    rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,F.sizeA,sum_boole] at upper
    change (∑ x∈A,G.degree x)≤8*7+H.card at upper
    have total := F.sumA; rw [mass] at total; omega
  have ind (w) : Independent G (mask G B w) := fun i hi j hj =>
    neighbor_independent G tri w i j (mem_inter.mp hi).1 (mem_inter.mp hj).1
  have five {w} (wh : w∈H) : (mask G B w).card=5 := by
    have d := F.degreeA w (mem_filter.mp wh).1; have hi := (mem_filter.mp wh).2; omega
  have copies {w} (wh : w∈H) : (fiber G A B (mask G B w)).card≤3 := by
    let P := mask G B w
    have pb : P⊆B := inter_subset_right
    have pc : P.card=5 := five wh
    have eq := FiveSets23.independent_volume G B P pb (ind w)
    have lower := sum_le_sum (s:=P) (fun x hx => floor x (pb hx))
    have upper := sum_le_sum (s:=P) (fun x _ => cap x)
    rw [sum_const,Nat.nsmul_eq_mul,pc] at lower upper
    obtain ⟨c,h⟩ := ExteriorRowMove85.move G F cap ia P pb (ind w) pc
    have no : 28<lossOn G univ c := Nat.lt_of_not_ge (fun j => bad ⟨c,j⟩)
    change (fiber G A B P).card≤3
    omega
  have sep {w v} (wh : w∈H) (vh : v∈H) (ne : mask G B w≠mask G B v) :
      Disjoint (mask G B w) (mask G B v) :=
    FiveSets23.disjoint_five_of_le G tri F.sizeB (by omega) floor inter_subset_right inter_subset_right
      (ind w) (ind v) (five wh) (five vh) ne
  obtain ⟨w,wh⟩ := card_pos.mp (show 0<H.card by omega)
  let P := mask G B w
  have cw : (fiber G A B P).card≤3 := copies wh
  have escape : ¬H⊆fiber G A B P := fun h => by have := card_le_card h; omega
  obtain ⟨v,vh,off⟩ := Finset.not_subset.mp escape
  let Q := mask G B v
  have cv : (fiber G A B Q).card≤3 := copies vh
  have pq : Disjoint P Q := (sep vh wh (fun eq => off (mem_filter.mpr ⟨(mem_filter.mp vh).1,eq⟩))).symm
  have cover : H⊆fiber G A B P∪fiber G A B Q := by
    intro t th
    by_cases tp : mask G B t=P
    · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp th).1,tp⟩)
    by_cases tq : mask G B t=Q
    · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp th).1,tq⟩)
    have dis := disjoint_union_right.mpr ⟨sep th wh tp,sep th vh tq⟩
    have inc : mask G B t∪(P∪Q)⊆B := union_subset inter_subset_right (union_subset inter_subset_right inter_subset_right)
    have n := card_le_card inc
    rw [card_union_of_disjoint dis,card_union_of_disjoint pq,five th,F.sizeB] at n
    have p : P.card=5 := five wh; have q : Q.card=5 := five vh
    omega
  have n := (card_le_card cover).trans (card_union_le _ _)
  omega

/-- Any obstruction with a full triple has 21 exterior edges, or 22 with
a vertex of exterior degree at most three. -/
theorem remaining (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (many : 14≤(univ.image (N G)).card) (a : V) (deg : G.degree a=8) (three : (twins G a).card=3)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let B := exterior G a
    edgesOn G B=21 ∨ (edgesOn G B=22 ∧ ∃ w∈B,(mask G B w).card≤3) := by
  rcases FullTripleTwentyThree85.remaining G sat order mass cap many a deg three bad with e|e
  · exact Or.inl e
  · refine Or.inr ⟨e,?_⟩
    by_contra! high
    have F := TripleExteriorFrame85.frame G sat.prop order mass a deg three
    obtain ⟨c,h⟩ := cut G sat.prop F cap (fun i hi j hj => neighbor_independent G sat.prop a i j hi hj)
      e (fun x hx => high x hx)
    exact bad ⟨c,by omega⟩

#print axioms cut
#print axioms remaining
end Erdos23AdjacentNine.MinFourExterior22
