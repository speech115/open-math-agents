import ExteriorRowMove85

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.MinFourExterior23
open TripleExteriorFrame85 (Frame exterior)
open TwinRegion85 (twins)
open ExteriorRowMove85 (fiber)
open FiveTotals16 (edgesOn)
open private mask mask_add Independent neighbor_independent from AdjacentNine
open private DenseExterior85.zero DenseExterior85.add_one from DenseExterior85
open private N from Deficit85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

theorem six_full {A B : Finset V} (F : Frame G A B) (cap : ∀ x,G.degree x≤8) (mass : edgesOn G B=23) :
    6≤(A.filter fun w => G.degree w=8).card := by
  classical
  have total := F.sumA
  have bound := sum_le_sum (s:=A) (fun x _ =>
    show G.degree x≤7+(if G.degree x=8 then 1 else 0) by have := cap x; split <;> omega)
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,F.sizeA,sum_boole] at bound
  change (∑ x∈A,G.degree x)≤8*7+(A.filter fun w => G.degree w=8).card at bound
  omega

/-- At 23 exterior edges and minimum exterior degree four, at most fifteen
edges need be removed from the whole graph. The proof allows arbitrary
global degree profiles under the degree-eight cap. -/
theorem cut (tri : G.CliqueFree 3) {A B : Finset V} (F : Frame G A B)
    (cap : ∀ x,G.degree x≤8) (ia : Independent G A) (mass : edgesOn G B=23)
    (floor : ∀ x∈B,4≤(mask G B x).card) : ∃ c : V → Bool,lossOn G univ c≤30 := by
  classical
  let H := A.filter fun x => G.degree x=8
  have hc : 6≤H.card := six_full G F cap mass
  have ind (w : V) : Independent G (mask G B w) := fun i hi j hj =>
    neighbor_independent G tri w i j (mem_inter.mp hi).1 (mem_inter.mp hj).1
  have five (w) (wh : w∈H) : (mask G B w).card=5 := by
    have d := F.degreeA w (mem_filter.mp wh).1; have e := (mem_filter.mp wh).2; omega
  obtain ⟨w,wh⟩ := card_pos.mp (show 0<H.card by omega)
  let P := mask G B w
  have pc : P.card=5 := five w wh
  have pb : P⊆B := inter_subset_right
  have dis {x y} (xh : x∈H) (yh : y∈H) (ne : mask G B x≠mask G B y) :
      Disjoint (mask G B x) (mask G B y) := FiveSets23.disjoint_five G tri F.sizeB mass floor
        inter_subset_right inter_subset_right (ind x) (ind y) (five x xh) (five y yh) ne
  by_cases one : ∀ y∈H,mask G B y=P
  · have incl : H⊆fiber G A B P := fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1,one y hy⟩
    have h := card_le_card incl
    have eq := FiveSets23.independent_volume G B P pb (ind w)
    have lo := sum_le_sum (s:=P) (fun x hx => floor x (pb hx))
    rw [sum_const,Nat.nsmul_eq_mul,pc] at lo
    exact ExteriorRowMove85.fifteen G F cap ia P pb (ind w) pc mass (by omega)
  push Not at one
  obtain ⟨v,vh,diff⟩ := one
  let Q := mask G B v
  have qc : Q.card=5 := five v vh
  have qb : Q⊆B := inter_subset_right
  have pq : Disjoint P Q := dis wh vh (Ne.symm diff)
  have sub : P∪Q⊆B := union_subset pb qb
  have n := card_union_of_disjoint pq
  have sz := F.sizeB
  have last : (B\(P∪Q)).card=1 := by rw [card_sdiff_of_subset sub]; omega
  obtain ⟨z,hz⟩ := card_eq_one.mp last
  have out := mem_sdiff.mp (show z∈B\(P∪Q) by rw [hz]; simp)
  have cov := union_sdiff_of_subset sub
  rw [hz] at cov
  have cover : H⊆fiber G A B P∪fiber G A B Q := by
    intro r rh
    by_cases p : mask G B r=P
    · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp rh).1,p⟩)
    by_cases q : mask G B r=Q
    · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp rh).1,q⟩)
    have rp := dis rh wh p; have rq := dis rh vh q
    have small : mask G B r⊆B\(P∪Q) := fun x hx => mem_sdiff.mpr ⟨(mem_inter.mp hx).2,
      fun h => (mem_union.mp h).elim (disjoint_left.mp rp hx) (disjoint_left.mp rq hx)⟩
    have k := card_le_card small; rw [five r rh,last] at k; omega
  have both := (card_le_card cover).trans (card_union_le _ _)
  have off (I J : Finset V) (d : Disjoint I J) (c : (I∪J)∪{z}=B) (oz : z∉I∪J) (ij : Independent G J) :
      edgesOn G (B\I)=(mask G J z).card := by
    have zi : z∉I := fun h => oz (mem_union_left _ h)
    have zj : z∉J := fun h => oz (mem_union_right _ h)
    have eq : B\I=J∪{z} := by
      rw [←c,union_assoc]; exact union_sdiff_cancel_left (disjoint_union_right.mpr ⟨d,by simpa using zi⟩)
    rw [eq,DenseExterior85.add_one G J z zj,DenseExterior85.zero G J ij,zero_add]
  have eP := off P Q pq cov out.2 (ind v)
  have eQ := off Q P pq.symm (by rw [union_comm Q P,cov]) (by rw [union_comm Q P]; exact out.2) (ind w)
  have degree := mask_add G z P Q pq
  have inc : mask G (P∪Q) z⊆B := subset_trans inter_subset_right sub
  have max := FiveSets23.small G mass floor _ inc (fun x hx y hy =>
    neighbor_independent G tri z x y (mem_inter.mp hx).1 (mem_inter.mp hy).1)
  by_cases enough : edgesOn G (B\P)<(fiber G A B P).card
  · exact ExteriorRowMove85.fifteen G F cap ia P pb (ind w) pc mass enough
  · exact ExteriorRowMove85.fifteen G F cap ia Q qb (ind v) qc mass (by omega)

/-- Any remaining obstruction in the 23-edge exterior now has a balanced
edge AND a vertex of exterior degree at most three. -/
theorem remaining (tri : G.CliqueFree 3) {A B : Finset V} (F : Frame G A B)
    (cap : ∀ x,G.degree x≤8) (ia : Independent G A) (mass : edgesOn G B=23)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    (∃ w∈B,(mask G B w).card≤3) ∧
    ∃ s∈B,∃ t∈B,G.Adj s t ∧ (mask G B s).card=5 ∧ (mask G B t).card=5 ∧
      (B\(mask G B s∪mask G B t)).card=1 := by
  have no : ¬∀ x∈B,4≤(mask G B x).card := by
    intro hi
    obtain ⟨c,h⟩ := cut G tri F cap ia mass hi
    exact bad ⟨c,by omega⟩
  refine ⟨?_,(TwentyThreeExterior85.balanced_or_min_four G tri cap F mass bad).resolve_left no⟩
  push Not at no
  obtain ⟨w,wb,h⟩ := no
  exact ⟨w,wb,by omega⟩

#print axioms six_full
#print axioms cut
#print axioms remaining
end Erdos23AdjacentNine.MinFourExterior23
