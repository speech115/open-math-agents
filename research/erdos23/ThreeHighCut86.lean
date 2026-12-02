import ThreeTwinsTwenty

/-! The seventeen-edge deletion bound at 86 edges for at most three vertices of degree nine. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.ThreeHighCut86
open private mask mask_add Independent internal_sum neighbor_independent transfer
  three_twin_parts overlap_five_sets FiveHighParts.induced_volume from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

omit [Fintype V] in
/-- Three distinct five-subsets with pairwise intersections of size at most one
cannot fit in a ten-set. Thus five indexed rows contain three copies of one row. -/
private theorem repeated_row {B F : Finset V} (R : V → Finset V) (ten : B.card=10)
    (many : 5≤F.card) (inside : ∀ s∈F,R s⊆B) (five : ∀ s∈F,(R s).card=5)
    (overlap : ∀ s∈F,∀ t∈F,R s=R t ∨ (R s∩R t).card≤1) :
    ∃ s∈F,∃ K⊆F,K.card=3 ∧ ∀ t∈K,R t=R s := by
  classical
  let C (s : V) := F.filter fun t => R t=R s
  suffices large : ∃ s∈F,3≤(C s).card by
    obtain ⟨s,sf,h⟩ := large
    obtain ⟨K,sub,sz⟩ := exists_subset_card_eq h
    exact ⟨s,sf,K,sub.trans (filter_subset _ _),sz,fun t ht => (mem_filter.mp (sub ht)).2⟩
  by_contra! small
  obtain ⟨s,sf⟩ := card_pos.mp (show 0<F.card by omega)
  have other : ¬F⊆C s := by intro sub; have := card_le_card sub; have := small s sf; omega
  obtain ⟨t,tf,nt⟩ := not_subset.mp other
  have st : R s≠R t := fun h => nt (mem_filter.mpr ⟨tf,h.symm⟩)
  have apart := (overlap s sf t tf).resolve_left st
  have cover : F⊆C s∪C t := by
    intro u uf
    by_contra no
    have ns : R u≠R s := fun h => no (mem_union_left _ (mem_filter.mpr ⟨uf,h⟩))
    have nt' : R u≠R t := fun h => no (mem_union_right _ (mem_filter.mpr ⟨uf,h⟩))
    have a := (overlap u uf s sf).resolve_left ns
    have b := (overlap u uf t tf).resolve_left nt'
    have c := card_union_le (R u∩R s) (R u∩R t)
    rw [←inter_union_distrib_left] at c
    have z := card_union_add_card_inter (R s) (R t)
    have y := card_union_add_card_inter (R u) (R s∪R t)
    have bound := card_le_card (union_subset (inside u uf) (union_subset (inside s sf) (inside t tf)))
    have := five u uf; have := five s sf; have := five t tf; omega
  have := card_le_card cover; have := card_union_le (C s) (C t)
  have := small s sf; have := small t tf; omega

/-- Three copies of the same independent five-row yield a cut when the
total excess of attachment degrees over internal residual degrees is five. -/
private theorem switch_three_rows (mass : G.edgeFinset.card=86)
    (S B K R : Finset V) (isS : Independent G S) (ir : Independent G R)
    (rb : R⊆B) (off : Disjoint S B) (ks : K⊆S) (three : K.card=3) (five : R.card=5)
    (same : ∀ t∈K,mask G B t=R) (weight : (∑ s∈S,G.degree s)=68)
    (degreeK : ∀ t∈K,G.degree t=8)
    (part : ∀ x∈B,(mask G B x).card+(mask G S x).card=G.degree x)
    (attachments : (∑ x∈B,(mask G S x).card)=41) (volume : (∑ x∈B,(mask G B x).card)=36) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let n (x : V) := (mask G S x).card
  let m (x : V) := (mask G B x).card
  let cost (x : V) := n x-m x
  have balance (x) (bx : x∈B) : cost x+m x=n x := by
    apply Nat.sub_add_cancel
    have ind : Independent G {x} := fun u hu v hv => by
      simpa only [mem_singleton.mp hu,mem_singleton.mp hv] using G.loopless.irrefl x
    have gain := transfer G S {x} (off.mono_right (singleton_subset_iff.mpr bx)) isS ind
    simp only [weight,sum_singleton,mass] at gain
    have fail : 34<lossOn G univ (fun z => decide (z∈S∪{x})) := by by_contra! h; exact bad ⟨_,h⟩
    have dx := part x bx
    change m x+n x=G.degree x at dx
    change _+2*(68+G.degree x)=2*86+4*n x at gain; omega
  have total := sum_congr (s₁:=B) rfl balance
  rw [sum_add_distrib] at total
  change (∑ x∈B,cost x)+(∑ x∈B,m x)=∑ x∈B,n x at total
  change (∑ x∈B,m x)=36 at volume; change (∑ x∈B,n x)=41 at attachments
  have pay := sum_le_sum_of_subset (f:=cost) rb
  have onR := sum_congr (s₁:=R) rfl (fun x hx => balance x (rb hx))
  rw [sum_add_distrib] at onR
  let T := S \ K
  have dis : Disjoint K T := disjoint_left.mpr fun _ hk ht => (mem_sdiff.mp ht).2 hk
  have cov : K∪T=S := union_sdiff_of_subset ks
  have wt := sum_union (f:=fun x => G.degree x) dis
  rw [cov,weight,sum_congr (s₁:=K) rfl degreeK,sum_const,Nat.nsmul_eq_mul,three] at wt
  have sees (x) (rx : x∈R) : mask G K x=K := by
    apply Subset.antisymm inter_subset_right
    intro s sk
    have xr : x∈mask G B s := same s sk ▸ rx
    exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp xr).1).symm,sk⟩
  have cols (x) (rx : x∈R) : n x=3+(mask G T x).card := by
    have h := mask_add G x K T dis
    rwa [cov,sees x rx,three] at h
  have left := sum_congr (s₁:=R) rfl cols
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,five] at left
  have deg := sum_congr (s₁:=R) rfl (fun x rx => part x (rb rx))
  change (∑ x∈R,(m x+n x))=∑ x∈R,G.degree x at deg
  rw [sum_add_distrib] at deg
  have tsub : T⊆S := sdiff_subset
  have swap := transfer G T R ((off.mono_left tsub).mono_right rb)
    (fun u hu v hv => isS u (tsub hu) v (tsub hv)) ir
  rw [mass] at swap
  change (∑ x∈R,n x)=5*3+∑ x∈R,(mask G T x).card at left
  change (∑ x∈R,cost x)+(∑ x∈R,m x)=∑ x∈R,n x at onR
  exact bad ⟨fun x => decide (x∈T∪R),by omega⟩

/-- Every maximal triangle-free graph of order 22 and size 86 with maximum
degree at most nine and exactly three vertices of degree nine has a cut
losing at most seventeen undirected edges. -/
theorem exactly_three (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (three : (univ.filter fun x => G.degree x=9).card=3) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let A := univ.filter fun x => G.degree x=9
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<A.card by change A.card=3 at three; omega)
  have da : G.degree a=9 := (mem_filter.mp ha).2
  let S := G.neighborFinset a
  let B := Sᶜ \ A
  let n (x : V) := (mask G S x).card
  let m (x : V) := (mask G B x).card
  let R := mask G B
  let F := S.filter fun s => (R s).card=5
  let d := ∑ x∈Sᶜ,(8-G.degree x)
  have e := ThreeTwinsTwenty.eighteen_edges G sat order mass cap three bad a da
  change (G.induce (B : Set V)).edgeFinset.card=18 at e
  obtain ⟨ten,_,_,ed,attach,_⟩ := ThreeTwins86.residual_obstruction G sat order mass cap three bad a da
  change B.card=10 at ten
  change (G.induce (B : Set V)).edgeFinset.card+d=21 at ed
  change (∑ s∈S,(R s).card)=38+d at attach
  have deficit : d=3 := by omega
  obtain ⟨twins,_,_,_,_,range,spent,_⟩ := ThreeTwins86.twin_profile G sat order mass cap three bad a da
  change ∀ s∈Sᶜ,n s=3 → d≤8-G.degree s+1 at spent
  obtain ⟨_,_,part,row,rows⟩ := three_twin_parts G sat.prop order cap three a da twins
  change ∀ x∈B,m x+n x=G.degree x at part
  change ∀ s∈S,(R s).card+3=G.degree s at row
  change ∀ s∈S,(R s).card≤5 at rows
  have nine : S.card=9 := (G.card_neighborFinset_eq_degree a).trans da
  have subquartic (x) (bx : x∈B) : m x≤4 := by
    obtain ⟨ox,na⟩ := mem_sdiff.mp bx
    have high : G.degree x≠9 := fun eq => na (mem_filter.mpr ⟨mem_univ _,eq⟩)
    have lo := (range x ox na).1
    change 3≤n x at lo
    have h := part x bx; have := cap x
    by_cases eq : n x=3
    · have := spent x ox eq; omega
    · omega
  have volume := FiveHighParts.induced_volume G B
  change (∑ x∈B,m x)=2*(G.induce (B : Set V)).edgeFinset.card at volume
  rw [e] at volume
  have ind (s : V) : Independent G (R s) := fun x hx y hy =>
    neighbor_independent G sat.prop s x y (mem_inter.mp hx).1 (mem_inter.mp hy).1
  have fives (s) (sf : s∈F) : (R s).card=5 := (mem_filter.mp sf).2
  have many : 5≤F.card := by
    have h := sum_le_sum (s:=S) (fun s ss => show (R s).card≤4+(if (R s).card=5 then 1 else 0) by
      have := rows s ss; split <;> omega)
    simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,sum_boole,Nat.cast_id,nine] at h
    change (∑ s∈S,(R s).card)≤9*4+F.card at h; omega
  have overlap (s) (sf : s∈F) (t) (tf : t∈F) : R s=R t ∨ (R s∩R t).card≤1 :=
    (overlap_five_sets G B (R s) (R t) ten subquartic volume inter_subset_right inter_subset_right
      (fives s sf) (fives t tf) (ind s) (ind t)).1
  obtain ⟨s,sf,K,kf,ksz,repeats⟩ := repeated_row R ten many (fun _ _ => inter_subset_right) fives overlap
  have ks : K⊆S := kf.trans (filter_subset _ _)
  have wt := sum_congr (s₁:=S) rfl row
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,nine,attach,deficit] at wt
  have hits := internal_sum G B S
  change (∑ x∈B,n x)=∑ s∈S,(R s).card at hits
  exact bad (switch_three_rows G mass S B K (R s) (fun x hx y hy => neighbor_independent G sat.prop a x y hx hy)
    (ind s) inter_subset_right (disjoint_left.mpr fun x sx bx => mem_compl.mp (mem_sdiff.mp bx).1 sx)
    ks ksz (fives s sf) repeats (by omega) (fun t ht => by have := row t (ks ht); have := fives t (kf ht); omega)
    part (by change (∑ x∈B,n x)=41; omega) volume)

#print axioms exactly_three

/-- Combining this cut with the zero-, one- and two-high cases. -/
theorem at_most_three (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (few : (univ.filter fun x => G.degree x=9).card≤3) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_cases two : (univ.filter fun x => G.degree x=9).card≤2
  · exact TwoNinesCut86.at_most_two G sat order mass cap two
  · exact exactly_three G sat order mass cap (by omega)

#print axioms at_most_three

/-- A counterexample in this stratum would have four through seven
pairwise nonadjacent vertices of degree nine. -/
theorem remaining_counts (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let A := univ.filter fun x => G.degree x=9
    4≤A.card ∧ A.card≤7 ∧ (∀ x∈A,∀ y∈A,¬G.Adj x y) := by
  classical
  intro A
  have min : ¬A.card≤3 := fun h => bad (at_most_three G sat order mass cap h)
  obtain ⟨_,upper,ind,_⟩ := SingleEdgeCut.degree_nine_frontier G sat order mass cap bad
  exact ⟨by omega,upper,ind⟩

#print axioms remaining_counts
end Erdos23AdjacentNine.ThreeHighCut86
