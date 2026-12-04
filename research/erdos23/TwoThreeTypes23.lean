import OneExtraRow23

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.TwoThreeTypes23
open FiveTotals16 (edgesOn)
open TripleExteriorFrame85 (Frame exterior)
open TwinRegion85 (twins)
open TwentyThreeShores85 (Shores)
open BalancedHoles85 (extra)
open private mask Independent neighbor_independent from AdjacentNine
open private N from Deficit85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Saturation lifts equal exterior neighbourhoods to equal global ones;
the twins contribute one type, and each row on A is determined by its
exterior part. -/
theorem global_types (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G) (a : V) :
    let B := exterior G a
    (univ.image (N G)).card≤1+(B.image (mask G B)).card+((N G a).image (mask G B)).card := by
  classical
  let A := N G a
  let B := exterior G a
  let T := twins G a
  have all : (A∪T)∪B=univ := union_compl _
  have iT : T.image (N G)⊆{N G a} := by
    intro R h; obtain ⟨x,xt,rfl⟩ := mem_image.mp h; exact mem_singleton.mpr (mem_filter.mp xt).2
  have nt := card_le_card iT; rw [card_singleton] at nt
  have iA : A.image (N G) ⊆ (A.image (mask G B)).image (fun S => T∪S) := by
    intro R h; obtain ⟨x,xa,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨_,mem_image_of_mem _ xa,(ExteriorTypes85.common_row G sat.prop xa).symm⟩
  have na := (card_le_card iA).trans card_image_le
  have nb : (B.image (N G)).card≤(B.image (mask G B)).card := by
    apply card_le_card_of_injOn (fun R => R∩B)
    · intro R h; obtain ⟨x,xb,rfl⟩ := mem_image.mp h; exact mem_image_of_mem _ xb
    · intro R h S j eq
      obtain ⟨x,xb,rfl⟩ := mem_image.mp h; obtain ⟨y,yb,rfl⟩ := mem_image.mp j
      exact ExteriorTypes85.lift_twins G sat xb yb eq
  change (univ.image (N G)).card≤1+(B.image (mask G B)).card+(A.image (mask G B)).card
  rw [←all,image_union,image_union]
  have h := card_union_le ((A.image (N G))∪T.image (N G)) (B.image (N G))
  have j := card_union_le (A.image (N G)) (T.image (N G))
  omega

/-- The two units of degree deficit on A pay for at most one additional
type whenever all four-vertex rows outside the full-row list coincide. -/
theorem count_rows {A B : Finset V} (F : Frame G A B) (mass : edgesOn G B=23)
    (cap : ∀ x,G.degree x≤8) (C : Finset (Finset V)) (Z : Finset V)
    (covers : ∀ w∈A,4≤(mask G B w).card →
      mask G B w∈C ∨ (mask G B w=Z ∧ (mask G B w).card=4)) :
    (A.image (mask G B)).card≤C.card+1 := by
  classical
  by_cases h : ∀ w∈A,4≤(mask G B w).card
  · have sub : A.image (mask G B)⊆insert Z C := by
      intro R r; obtain ⟨w,wa,rfl⟩ := mem_image.mp r
      exact (covers w wa (h w wa)).elim mem_insert_of_mem (fun k => mem_insert.mpr (Or.inl k.1))
    exact (card_le_card sub).trans (card_insert_le ..)
  · push Not at h
    obtain ⟨t,ta,low⟩ := h
    have dt := F.degreeA t ta
    have parts := sum_erase_add A (fun x => G.degree x) ta
    have sa := F.sumA; rw [mass] at sa
    have upper := sum_le_sum (s:=A.erase t) (fun x _ => cap x)
    have n := card_erase_of_mem ta
    rw [F.sizeA] at n
    have eq : (∑ x∈A.erase t,G.degree x)=∑ _∈A.erase t,8 := by
      rw [sum_const,Nat.nsmul_eq_mul,n] at upper ⊢; omega
    have full := (sum_eq_sum_iff_of_le (s:=A.erase t) (fun x (_ : x∈A.erase t) => cap x)).mp eq
    have sub : A.image (mask G B)⊆insert (mask G B t) C := by
      intro R r; obtain ⟨w,wa,rfl⟩ := mem_image.mp r
      by_cases e : w=t
      · exact mem_insert.mpr (Or.inl (congrArg _ e))
      have hi := full w (mem_erase.mpr ⟨e,wa⟩)
      have dw := F.degreeA w wa
      have five : (mask G B w).card=5 := by omega
      exact mem_insert_of_mem ((covers w wa (by omega)).resolve_right (fun k => by omega))
    exact (card_le_card sub).trans (card_insert_le ..)

/-- With two contacts on X, three on Y and one extra missing crossing
pair, a maximal triangle-free graph on this branch has at most thirteen
different open neighbourhoods. -/
theorem at_most_thirteen (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (a : V) (F : Frame G (N G a) (exterior G a)) (cap : ∀ x,G.degree x≤8)
    (mass : edgesOn G (exterior G a)=23) {X Y : Finset V} {z}
    (L : Shores G (exterior G a) X Y z) (u : (mask G X z).card=2)
    (v : (mask G Y z).card=3) (one : (extra G X Y z).card=1) :
    (univ.image (N G)).card≤13 := by
  classical
  let A := N G a
  let B := exterior G a
  obtain ⟨⟨p,q⟩,only⟩ := card_eq_one.mp one
  let E := OneExtraRow23.exceptional G X Y p q
  let C : Finset (Finset V) := {X,Y,mask G X z∪mask G Y z,E}
  have ac := count_rows G F mass cap C (insert z (X\mask G X z)) (by
    intro w wa size
    let S := mask G B w
    have ind : Independent G S := fun i hi j hj => neighbor_independent G sat.prop w i j (mem_inter.mp hi).1 (mem_inter.mp hj).1
    have maximal (I : Finset V) (ib : I⊆B) (ii : Independent G I) (sub : S⊆I) : S=I := by
      apply Subset.antisymm sub
      intro x hx
      by_contra off
      obtain ⟨y,hy,xy⟩ := ExteriorTypes85.dominates G sat wa (ib hx)
        (fun e => off (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,ib hx⟩))
      exact ii x hx y (sub hy) xy
    have types := OneExtraRow23.classify G sat.prop L u v only S inter_subset_right ind maximal size
    change S∈C ∨ (S=insert z (X\mask G X z) ∧ S.card=4)
    rcases types with h|h|h|h|h
    · left; simp [h,C]
    · left; simp [h,C]
    · left; simp [h,C]
    · left; simp [h,C,E]
    · exact Or.inr h)
  have bc := BalancedRows85.exterior_rows_of_partition G sat.prop L.ix L.iy L.sep L.cover L.out
  rw [one] at bc
  have total := global_types G sat a
  have cc : C.card≤4 := by
    apply (card_insert_le ..).trans
    apply Nat.add_le_add_right
    apply (card_insert_le ..).trans
    apply Nat.add_le_add_right
    simpa only [card_singleton] using card_insert_le (mask G X z∪mask G Y z) ({E} : Finset (Finset V))
  omega

#print axioms global_types
#print axioms count_rows
#print axioms at_most_thirteen
end Erdos23AdjacentNine.TwoThreeTypes23
