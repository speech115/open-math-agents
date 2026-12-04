import FiveAdjacent15
open SimpleGraph Finset
open scoped Classical
namespace Erdos23AdjacentNine.WingCut15
open private mask mask_add internal_sum Independent independent_zero volume_union loss_by_sides from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Flip a two-colouring of the residual set while keeping two independent
outside parts opposite. The cheaper orientation pays for at most half the
boundary edges and keeps all the crossing edges of the residual cut. -/
theorem flip_with_side (A B D P : Finset V) (ab : Disjoint A B) (comp : D=(A∪B)ᶜ)
    (sub : P⊆D) (ia : Independent G A) (ib : Independent G B) :
    ∃ c : V → Bool,(c=(fun x => decide (x∈A∪P)) ∨ c=(fun x => decide (x∈A∪(D\P)))) ∧
      lossOn G univ c+2*(∑ x∈P,(mask G (D\P) x).card)≤∑ x∈D,G.degree x := by
  classical
  let Q := D\P
  let h := fun X Y : Finset V => ∑ x∈X,(mask G Y x).card
  have pq : Disjoint P Q := disjoint_sdiff_self_right
  have cov : P∪Q=D := union_sdiff_of_subset sub
  have sep : Disjoint (A∪B) (P∪Q) := cov ▸ comp ▸ disjoint_compl_right
  have ap := sep.mono (show A⊆A∪B from subset_union_left) (show P⊆P∪Q from subset_union_left)
  have aq := sep.mono (show A⊆A∪B from subset_union_left) (show Q⊆P∪Q from subset_union_right)
  have bp := sep.mono (show B⊆A∪B from subset_union_right) (show P⊆P∪Q from subset_union_left)
  have bq := sep.mono (show B⊆A∪B from subset_union_right) (show Q⊆P∪Q from subset_union_right)
  have allv : A∪B∪(P∪Q)=univ := by rw [cov,comp,union_compl]
  have one (S T U W : Finset V) (st : Disjoint S T) (uw : Disjoint U W)
      (sep' : Disjoint (S∪T) (U∪W)) (all' : S∪T∪(U∪W)=univ) (si : Independent G S) (ui : Independent G U) :
      lossOn G univ (fun x => decide (x∈S∪T))=h T T+h W W+2*(h T S+h W U) := by
    have other : (S∪T)ᶜ=U∪W := by
      ext i
      exact ⟨fun m => (mem_union.mp (all'.symm ▸ mem_univ i : i∈S∪T∪(U∪W))).resolve_left (mem_compl.mp m),
        fun m => mem_compl.mpr fun n => Finset.disjoint_left.mp sep' n m⟩
    rw [loss_by_sides,other,volume_union G S T st,volume_union G U W uw,independent_zero G S si,independent_zero G U ui]
    dsimp only [h]; omega
  have o := one A P B Q ap bq (disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨ab,aq⟩,disjoint_union_right.mpr ⟨bp.symm,pq⟩⟩) (by rw [←allv]; ac_rfl) ia ib
  have t := one A Q B P aq bp (disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨ab,ap⟩,disjoint_union_right.mpr ⟨bq.symm,pq.symm⟩⟩) (by rw [←allv]; ac_rfl) ia ib
  have total (x) : G.degree x=(mask G (A∪B) x).card+(mask G D x).card := by
    have z := mask_add G x (A∪B) D (comp ▸ disjoint_compl_right)
    simpa only [show A∪B∪D=univ from comp ▸ union_compl _,mask,inter_univ,G.card_neighborFinset_eq_degree] using z
  have boundary : h D (A∪B)=h P A+h P B+(h Q A+h Q B) := by
    dsimp only [h]; rw [←cov,sum_union pq]; simp only [mask_add G _ A B ab,sum_add_distrib]
  have inside := volume_union G P Q pq
  rw [cov,internal_sum G Q P] at inside
  change h D D=h P P+h Q Q+2*h P Q at inside
  have deg := sum_congr (s₁:=D) rfl (fun x _ => total x)
  rw [sum_add_distrib] at deg
  change _=h D (A∪B)+h D D at deg
  rw [boundary,inside] at deg
  change ∃ c,(c=(fun x => decide (x∈A∪P)) ∨ c=(fun x => decide (x∈A∪Q))) ∧
    lossOn G univ c+2*h P Q≤_
  by_cases best : h P A+h Q B≤h Q A+h P B
  · exact ⟨_,Or.inl rfl,by rw [o]; omega⟩
  · exact ⟨_,Or.inr rfl,by rw [t]; omega⟩

/-- The cheaper of the two orientations gives the residual cut bound. -/
theorem flip (A B D P : Finset V) (ab : Disjoint A B) (comp : D=(A∪B)ᶜ)
    (sub : P⊆D) (ia : Independent G A) (ib : Independent G B) :
    ∃ c : V → Bool,lossOn G univ c+2*(∑ x∈P,(mask G (D\P) x).card)≤∑ x∈D,G.degree x := by
  obtain ⟨c,_,h⟩ := flip_with_side G A B D P ab comp sub ia ib
  exact ⟨c,h⟩

/-- Two nonadjacent residual vertices with internal degree three already
cut six edges. If their full degrees are seven, the six residual degrees
sum to at most 46. -/
theorem pair_cut (A B D : Finset V) (ab : Disjoint A B) (comp : D=(A∪B)ᶜ)
    (dc : D.card=6) (ia : Independent G A) (ib : Independent G B) (cap : ∀ x,G.degree x≤8)
    {s t : V} (sm : s∈D) (tm : t∈D) (ne : s≠t) (non : ¬G.Adj s t)
    (ds : G.degree s=7) (dt : G.degree t=7) (rs : (mask G D s).card=3) (rt : (mask G D t).card=3) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  let P : Finset V := {s,t}
  have sub : P⊆D := insert_subset sm (singleton_subset_iff.mpr tm)
  obtain ⟨c,h⟩ := flip G A B D P ab comp sub ia ib
  have drop (x) (xp : x∈P) : mask G (D\P) x=mask G D x := by
    ext v
    refine ⟨fun m => mem_inter.mpr ⟨(mem_inter.mp m).1,(mem_sdiff.mp (mem_inter.mp m).2).1⟩,
      fun m => mem_inter.mpr ⟨(mem_inter.mp m).1,mem_sdiff.mpr ⟨(mem_inter.mp m).2,?_⟩⟩⟩
    intro vp
    have adj := (G.mem_neighborFinset _ _).mp (mem_inter.mp m).1
    simp only [P,mem_insert,mem_singleton] at xp vp
    rcases xp with rfl|rfl <;> rcases vp with rfl|rfl <;> first | exact adj.ne rfl | exact non adj | exact non adj.symm
  rw [sum_congr rfl (fun x hx => congrArg card (drop x hx)),show P={s,t} from rfl,sum_pair ne,rs,rt] at h
  have sum := sum_sdiff (f:=fun x => G.degree x) sub
  have pc : P.card=2 := card_pair ne
  have lc : (D\P).card=4 := by rw [card_sdiff_of_subset sub,dc,pc]
  have lim := sum_le_sum (s:=D\P) (fun x _ => cap x)
  rw [sum_const,Nat.nsmul_eq_mul,lc] at lim
  rw [show P={s,t} from rfl,sum_pair ne,ds,dt] at sum
  change (∑ x∈D\P,G.degree x)+ (7+7)=_ at sum
  exact ⟨c,by omega⟩

#print axioms flip_with_side
#print axioms flip
#print axioms pair_cut
end Erdos23AdjacentNine.WingCut15
