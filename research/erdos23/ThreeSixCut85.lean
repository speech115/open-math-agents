import ThreeSixTraces85

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.ThreeSixCut85
open ThreeSixTraces85
open FiveTotals16 (edgesOn)
open private N S clean_repeats fiberSum from Deficit85
open private mask mask_add internal_sum general_cut neighbor_independent FiveHighParts.induced_volume from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- In an even-degree graph with 85 edges, every cut leaves an odd number
of monochromatic edges. The ordered loss counts every such edge twice. -/
theorem loss_mod_four (mass : G.edgeFinset.card=85) (even : ∀ x,2 ∣ G.degree x) (c : V → Bool) :
    lossOn G univ c%4=2 := by
  classical
  let A := univ.filter fun x => c x=true
  have mark : (fun x => decide (x∈A))=c := by funext x; simp [A]
  have cut := general_cut G A
  rw [mark,mass] at cut
  have degrees := sum_congr (s₁:=A) rfl (fun x _ => show
      (mask G A x).card+(N G x \ A).card=G.degree x by
    change (G.neighborFinset x∩A).card+(G.neighborFinset x \ A).card=_
    rw [add_comm,card_sdiff_add_card_inter,G.card_neighborFinset_eq_degree])
  rw [sum_add_distrib] at degrees
  have inside := FiveHighParts.induced_volume G A
  change (∑ x∈A,(mask G A x).card)=2*edgesOn G A at inside
  have div : 2 ∣ ∑ x∈A,G.degree x := Finset.dvd_sum (fun x _ => even x)
  obtain ⟨k,eq⟩ := div
  rw [inside,eq] at degrees
  change lossOn G univ c+2*(∑ x∈A,(N G x \ A).card)=2*85 at cut
  have id : lossOn G univ c+4*k=170+4*edgesOn G A := by omega
  have mod := congrArg (fun n : ℕ => n%4) id
  simpa [Nat.add_mod] using mod

theorem round_cut (mass : G.edgeFinset.card=85) (even : ∀ x,2 ∣ G.degree x) {c : V → Bool}
    (bound : lossOn G univ c≤36) : lossOn G univ c≤34 := by
  have h := loss_mod_four G mass even c
  omega

variable {G} (K : Case G)
include K in
private theorem hits {x} (rx : x∈roots G) : (mask G (lows G) x).Nonempty := by
  by_contra h
  apply clean_repeats G K.sat.prop K.order (cap K)
    (Nine85.independence_in_obstruction_85 G K.sat.prop K.order K.mass (cap K) K.bad).le x
    (high K (mem_sdiff.mp rx).2) _ (mem_sdiff.mp rx).1
  exact fun y ym => high K (fun yl => h ⟨y,mem_inter.mpr ⟨ym,yl⟩⟩)

include K in
theorem incidence_budget : (roots G).card+edgesOn G (lows G)≤9 := by
  classical
  let U := roots G
  let L := lows G
  let C := copies G
  let d := fun v => (mask G L v).card
  let E := U∪C
  have sep : Disjoint U C := disjoint_left.mpr (fun _ u c => mem_compl.mp (mem_filter.mp c).1
    (mem_union_left _ (mem_sdiff.mp u).1))
  have out : Disjoint E L := disjoint_left.mpr (fun _ e l => (mem_union.mp e).elim
    (fun u => (mem_sdiff.mp u).2 l) (fun c => mem_compl.mp (mem_filter.mp c).1 (mem_union_right _ l)))
  have point (x) (xm : x∈U) : 2≤d x+(if d x=1 then 1 else 0) := by
    have pos : 0<d x := card_pos.mpr (hits K xm)
    split <;> omega
  have need := sum_le_sum point
  rw [sum_const,Nat.nsmul_eq_mul,sum_add_distrib,sum_boole,Nat.cast_id] at need
  change U.card*2≤(∑ x∈U,d x)+(singleHits G).card at need
  have used : (singleHits G).card≤C.card := single_hits_le_copies K
  have extra := sum_le_sum (s:=C) (fun v (m : v∈C) => show 1≤d v from card_pos.mpr (mem_filter.mp m).2)
  rw [sum_const,Nat.nsmul_eq_mul,mul_one] at extra
  have limit := sum_le_sum (s:=L) (fun v (m : v∈L) => show (mask G E v).card+(mask G L v).card≤6 by
    rw [←mask_add G v E L out]
    exact (card_le_card (inter_subset_left : mask G (E∪L) v⊆N G v)).trans_eq
      ((G.card_neighborFinset_eq_degree _).trans (mem_filter.mp m).2))
  rw [sum_add_distrib,internal_sum G L E,sum_const,Nat.nsmul_eq_mul,show L.card=3 from low_count K] at limit
  have inside := FiveHighParts.induced_volume G L
  change (∑ x∈L,(mask G L x).card)=2*edgesOn G L at inside
  change (∑ x∈U∪C,d x)+_≤_ at limit
  rw [sum_union sep,inside] at limit
  change U.card+edgesOn G L≤9
  omega

include K in
theorem roots_le_eight : (roots G).card≤8 := by
  classical
  have budget := incidence_budget K
  by_cases nonempty : (singleHits G).Nonempty
  · obtain ⟨x,xm⟩ := nonempty
    obtain ⟨a,al,z,zl,az⟩ := adjacent_lows_of_single_hit K xm
    let H := G.induce (lows G : Set V)
    have edge : H.Adj ⟨a,al⟩ ⟨z,zl⟩ := az
    have pos : 0<edgesOn G (lows G) := card_pos.mpr ⟨s(⟨a,al⟩,⟨z,zl⟩),H.mem_edgeFinset.mpr edge⟩
    omega
  have two (x) (xm : x∈roots G) : 2≤(mask G (lows G) x).card := by
    have pos := card_pos.mpr (hits K xm)
    have no : (mask G (lows G) x).card≠1 := fun h => nonempty ⟨x,mem_filter.mpr ⟨xm,h⟩⟩
    omega
  have ind : G.IsIndepSet (roots G : Set V) := by
    intro a am b bm _ ab
    have bound := card_le_card (union_subset (inter_subset_right : mask G (lows G) a⊆lows G)
      (inter_subset_right : mask G (lows G) b⊆lows G))
    have dis : Disjoint (mask G (lows G) a) (mask G (lows G) b) := disjoint_left.mpr fun z h k =>
      neighbor_independent G K.sat.prop z a b ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1).symm)
        ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp k).1).symm) ab
    change (mask G (lows G) a∪mask G (lows G) b).card≤(lows G).card at bound
    rw [card_union_of_disjoint dis,low_count K] at bound
    have := two a am; have := two b bm; omega
  exact ind.card_le_indepNum.trans (Nine85.independence_in_obstruction_85 G K.sat.prop K.order K.mass (cap K) K.bad).le

include K in
theorem at_most_sixteen_types : (univ.image (N G)).card≤16 := by
  classical
  let U := S G
  let R := Uᶜ
  let J := R.image (N G)
  let f := fun Y => (R.filter fun x => N G x=Y).card
  have single : U.card≤11 := by
    have h := card_sdiff_add_card_inter U (lows G)
    have mx := card_le_card (inter_subset_right : U∩lows G⊆lows G)
    rw [low_count K] at mx
    have up := roots_le_eight K
    change (U \ lows G).card≤8 at up
    omega
  have all : R.card+U.card=22 := by
    rw [show R=Uᶜ from rfl,card_compl,K.order]
    have n := card_le_univ U; rw [K.order] at n; omega
  have tot := fiberSum G R
  change (∑ Y∈J,f Y)=R.card at tot
  have two (Y) (ym : Y∈J) : 2≤f Y := by
    obtain ⟨v,vm,rfl⟩ := mem_image.mp ym
    obtain ⟨w,e,ne⟩ : ∃ w,N G w=N G v ∧ w≠v := by
      by_contra! h
      exact mem_compl.mp vm (mem_filter.mpr ⟨mem_univ _,h⟩)
    have wm : w∈R := mem_compl.mpr fun m => ne ((mem_filter.mp m).2 v e.symm).symm
    have inc : ({v,w} : Finset V)⊆R.filter (fun x => N G x=N G v) := insert_subset (mem_filter.mpr ⟨vm,rfl⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨wm,e⟩))
    have h := card_le_card inc; rwa [card_pair ne.symm] at h
  have parts : univ.image (N G)=U.image (N G)∪J := by rw [←image_union,show U∪R=univ from union_compl _]
  have n := card_union_le (U.image (N G)) J; rw [←parts] at n
  have a := card_image_le (f:=N G) (s:=U)
  have bot := sum_le_sum two; rw [sum_const,Nat.nsmul_eq_mul,tot] at bot
  omega

theorem seventeen_types_cut_85 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (degrees : ∀ x,G.degree x=6 ∨ G.degree x=8)
    (many : 17≤(univ.image (N G)).card) : ∃ c : V → Bool,lossOn G univ c≤34 := by
  by_contra bad
  have h := at_most_sixteen_types (G:=G) ⟨sat,order,mass,degrees,bad⟩
  omega

#print axioms loss_mod_four
#print axioms round_cut
#print axioms incidence_budget
#print axioms roots_le_eight
#print axioms at_most_sixteen_types
#print axioms seventeen_types_cut_85
end Erdos23AdjacentNine.ThreeSixCut85
