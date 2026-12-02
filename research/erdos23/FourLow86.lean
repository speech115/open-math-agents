import ThreeHighCut86

/-! Two common neighbours with a degree-nine root in the four-high, 86-edge case. -/
open Finset SimpleGraph
open scoped Classical

namespace Erdos23AdjacentNine.FourLow86
open private Independent mask mask_add mask_disjoint transfer tight_single
  neighbor_independent equal_of_neighbor_subset from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem root_budget (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (four : (univ.filter fun x => G.degree x=9).card=4)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (a : V) (da : G.degree a=9)  :
    let S := G.neighborFinset a
    let n (x : V) := (G.neighborFinset x ∩ S).card
    let d := ∑ x∈Sᶜ, (8-G.degree x)
    (∑ x∈S,G.degree x)=64+d ∧
    ∀ T⊆Sᶜ, Independent G T → (∑ x∈T,G.degree x)+d≤4+2*(∑ x∈T,n x) := by
  classical
  intro S n rem
  let A := univ.filter fun x => G.degree x=9
  let δ (x : V) := 8-G.degree x
  let w := ∑ x∈S,G.degree x
  have ha : a∈A := mem_filter.mpr ⟨mem_univ _,da⟩
  change A.card=4 at four
  obtain ⟨_,_,ia,total,_,_⟩ := SingleEdgeCut.degree_nine_frontier G sat order mass cap bad
  change Independent G A at ia
  change (∑ x,δ x)=A.card+4 at total
  have nine : S.card=9 := (G.card_neighborFinset_eq_degree a).trans da
  have ind : Independent G S := fun x hx y hy => neighbor_independent G sat.prop a x y hx hy
  have capS (x) (hx : x∈S) : G.degree x≤8 := by
    have ne : G.degree x≠9 := fun h => ia a ha x (mem_filter.mpr ⟨mem_univ _,h⟩) ((G.mem_neighborFinset _ _).mp hx)
    have := cap x; omega
  have balance : rem+68=A.card+w := by
    have part := sum_add_sum_compl S δ
    have h := sum_congr (s₁:=S) rfl fun x hx => Nat.sub_add_cancel (capS x hx)
    change (∑ x∈S,(δ x+G.degree x))=∑ _∈S,8 at h
    rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,nine] at h
    change _+rem=_ at part
    change _+w=_ at h
    omega
  refine ⟨by change w=64+rem; omega,?_⟩
  intro T out it
  have e := transfer G S T (disjoint_left.mpr fun x hx tx => (mem_compl.mp (out tx)) hx) ind it
  have fail : 34<lossOn G univ (fun x => decide (x∈S∪T)) := by by_contra! h; exact bad ⟨_,h⟩
  change _+2*(w+_)=2*G.edgeFinset.card+4*(∑ x∈T,n x) at e
  omega

/-- Any two degree-nine vertices with different neighbourhoods have three,
four or five common neighbours. Three common neighbours force an outside
degree deficit of at most one relative to the first root. -/
theorem distinct_high_overlap (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (four : (univ.filter fun x => G.degree x=9).card=4)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (a : V) (da : G.degree a=9) (b : V) (db : G.degree b=9)
    (different : G.neighborFinset b≠G.neighborFinset a) :
    let S := G.neighborFinset a
    let k := (G.neighborFinset b ∩ S).card
    (k=3 ∨ k=4 ∨ k=5) ∧ (k=3 → (∑ x∈Sᶜ,(8-G.degree x))≤1) := by
  classical
  intro S k
  let n (x : V) := (G.neighborFinset x ∩ S).card
  let T := G.neighborFinset b \ S
  let d := ∑ x∈Sᶜ,(8-G.degree x)
  obtain ⟨_,gain⟩ := root_budget G sat order mass cap four bad a da
  have ia := (obstruction_profile G sat.prop order cap bad).1
  have ob : b∈Sᶜ := mem_compl.mpr fun hb => ia a (by simp [da]) b (by simp [db])
    ((G.mem_neighborFinset _ _).mp hb)
  have singleton := gain {b} (singleton_subset_iff.mpr ob) (fun i hi j hj => by
    rw [mem_singleton.mp hi,mem_singleton.mp hj]; exact G.loopless.irrefl _)
  simp only [sum_singleton,db] at singleton
  change 9+d≤4+2*k at singleton
  have sz := card_sdiff_add_card_inter (G.neighborFinset b) S
  change T.card+k=_ at sz
  rw [G.card_neighborFinset_eq_degree,db] at sz
  have pos : 0<T.card := by
    obtain ⟨z,hz,no⟩ := not_subset.mp (fun sub => different (equal_of_neighbor_subset G sat sub))
    exact card_pos.mpr ⟨z,mem_sdiff.mpr ⟨hz,no⟩⟩
  have out : T⊆Sᶜ := fun _ h => mem_compl.mpr (mem_sdiff.mp h).2
  have ind : Independent G T := fun x hx y hy =>
    neighbor_independent G sat.prop b x y (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1
  have switch := gain T out ind
  change (∑ x∈T,G.degree x)+d≤4+2*(∑ x∈T,n x) at switch
  have deficit := sum_le_sum_of_subset (f:=fun x => 8-G.degree x) out
  change _≤d at deficit
  have floor := sum_le_sum (s:=T) fun x _ => show 8≤G.degree x+(8-G.degree x) by omega
  simp only [sum_const,Nat.nsmul_eq_mul,sum_add_distrib] at floor
  have row (x) (hx : x∈T) : n x≤T.card := by
    have sub : mask G S b ∪ mask G S x ⊆ S := union_subset inter_subset_right inter_subset_right
    have bound := card_le_card sub
    rw [card_union_of_disjoint (mask_disjoint G sat.prop S ((G.mem_neighborFinset _ _).mp
      (mem_sdiff.mp hx).1))] at bound
    have nine : S.card=9 := (G.card_neighborFinset_eq_degree a).trans da
    change k+n x≤S.card at bound
    omega
  have total := sum_le_sum (s:=T) row
  simp only [sum_const,Nat.nsmul_eq_mul] at total
  have many : 4≤T.card := by
    by_contra! few
    rcases (show T.card=1 ∨ T.card=2 ∨ T.card=3 by omega) with e|e|e <;>
      rw [e] at total floor <;> omega
  exact ⟨by omega,fun _ => by omega⟩

#print axioms distinct_high_overlap

/-- If the seventeen-edge cut fails and u has two neighbours in the root neighbourhood,
moving u gives an eighteen-edge cut. Every other outside vertex has degree at least
eight and at least three attachments. The three-attachment vertices are independent
neighbours of u, and there are at most two (at most one for positive outside deficit). -/
theorem two_attachment_profile (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (four : (univ.filter fun x => G.degree x=9).card=4)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (a : V) (da : G.degree a=9) (u : V) (outside : u∉G.neighborFinset a)
    (two : (G.neighborFinset u ∩ G.neighborFinset a).card=2) :
    let S := G.neighborFinset a
    let n (x : V) := (G.neighborFinset x ∩ S).card
    let L := Sᶜ.filter fun x => n x=3
    let d := ∑ x∈Sᶜ, (8-G.degree x)
    G.degree u+d=8 ∧ lossOn G univ (fun x => decide (x∈S∪{u}))=36 ∧
      (∀ y∈Sᶜ,y≠u → 8≤G.degree y ∧ 3≤n y ∧
        (n y=3 → G.Adj y u ∧ G.degree y=8) ∧ (n y=4 → G.degree y=9 → G.Adj y u)) ∧
      L.card≤2 ∧ (0<d → L.card≤1) := by
  classical
  intro S n L rem
  let δ (x : V) := 8-G.degree x
  let w := ∑ x∈S,G.degree x
  obtain ⟨weight,gain⟩ := root_budget G sat order mass cap four bad a da
  change w=64+rem at weight
  have ind : Independent G S := fun x hx y hy => neighbor_independent G sat.prop a x y hx hy
  have ou : u∈Sᶜ := mem_compl.mpr outside
  change n u=2 at two
  have du := single_le_sum (f:=δ) (fun _ _ => Nat.zero_le _) ou
  change δ u≤rem at du
  have iu : Independent G {u} := fun i hi j hj => by
    rw [mem_singleton.mp hi,mem_singleton.mp hj]; exact G.loopless.irrefl _
  have first := transfer G S {u} (disjoint_singleton_right.mpr outside) ind iu
  simp only [sum_singleton] at first
  change _+2*(w+G.degree u)=2*G.edgeFinset.card+4*n u at first
  have fail : 34<lossOn G univ (fun x => decide (x∈S∪{u})) := by by_contra! h; exact bad ⟨_,h⟩
  have exactDeg : G.degree u+rem=8 := by dsimp [δ] at du; omega
  have exactCut : lossOn G univ (fun x => decide (x∈S∪{u}))=36 := by omega
  have regular (y) (oy : y∈Sᶜ) (ne : y≠u) : 8≤G.degree y := by
    have h := sum_le_sum_of_subset (f:=δ)
      (show ({y,u}:Finset V)⊆Sᶜ from insert_subset oy (singleton_subset_iff.mpr ou))
    rw [sum_pair ne] at h
    change δ y+δ u≤rem at h
    dsimp [δ] at h; omega
  have point (y) (oy : y∈Sᶜ) (ne : y≠u) : 8≤G.degree y ∧ 3≤n y ∧
      (n y=3 → G.Adj y u ∧ G.degree y=8) ∧ (n y=4 → G.degree y=9 → G.Adj y u) := by
    have off : y∉S∪{u} := by simp [mem_compl.mp oy,ne]
    have h := tight_single G bad exactCut.le off
    rw [mask_add G y S {u} (disjoint_singleton_right.mpr outside)] at h
    change G.degree y≤2*(n y+(mask G {u} y).card) at h
    have d := regular y oy ne
    by_cases e : G.Adj y u
    · have one : mask G {u} y={u} := by ext i; simp [mask]; aesop
      rw [one,card_singleton] at h
      exact ⟨d,by omega,fun low => ⟨e,by omega⟩,fun _ _ => e⟩
    · have zero : mask G {u} y=∅ := by ext i; simp [mask]; aesop
      rw [zero,card_empty] at h
      exact ⟨d,by omega,fun low => by omega,fun four high => by omega⟩
  have outL : L⊆Sᶜ := filter_subset _ _
  have low (x) (hx : x∈L) : n x=3 := (mem_filter.mp hx).2
  have propL (x) (hx : x∈L) : G.Adj x u ∧ G.degree x=8 := by
    have v := low x hx
    have ne : x≠u := by rintro rfl; omega
    exact (point x (outL hx) ne).2.2.1 v
  have indL : Independent G L := fun x hx y hy =>
    neighbor_independent G sat.prop u x y ((G.mem_neighborFinset _ _).mpr (propL x hx).1.symm)
      ((G.mem_neighborFinset _ _).mpr (propL y hy).1.symm)
  have h := gain L outL indL
  change (∑ x∈L,G.degree x)+rem≤4+2*(∑ x∈L,n x) at h
  rw [sum_congr (s₁:=L) rfl low,sum_congr (s₁:=L) rfl (fun x hx => (propL x hx).2)] at h
  simp only [sum_const,Nat.nsmul_eq_mul] at h
  exact ⟨exactDeg,exactCut,point,by omega,fun _ => by omega⟩

#print axioms two_attachment_profile

/-- Two distinct two-attachment vertices at one degree-nine root suffice for
the target seventeen-edge cut, regardless of adjacency between them. -/
theorem two_low_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (four : (univ.filter fun x => G.degree x=9).card=4)
    (a : V) (da : G.degree a=9) (u : V) (outside : u∉G.neighborFinset a)
    (two : (G.neighborFinset u ∩ G.neighborFinset a).card=2)
    (v : V) (ov : v∉G.neighborFinset a) (ne : v≠u)
    (tv : (G.neighborFinset v ∩ G.neighborFinset a).card=2) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  have h := two_attachment_profile G sat order mass cap four bad a da u outside two
  have lo := (h.2.2.1 v (mem_compl.mpr ov) ne).2.1
  change 3≤(G.neighborFinset v ∩ G.neighborFinset a).card at lo
  omega

#print axioms two_low_cut

/-- In the presence of a two-attachment vertex, a high vertex with a different
neighbourhood meets the root neighbourhood in four or five vertices. If it
meets it in four it must be adjacent to the two-attachment vertex. -/
theorem high_overlap (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (four : (univ.filter fun x => G.degree x=9).card=4)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (a : V) (da : G.degree a=9) (u : V) (outside : u∉G.neighborFinset a)
    (two : (G.neighborFinset u ∩ G.neighborFinset a).card=2)
    (b : V) (db : G.degree b=9) (different : G.neighborFinset b≠G.neighborFinset a) :
    let n := (G.neighborFinset b ∩ G.neighborFinset a).card
    (n=4 ∨ n=5) ∧ (n=4 → G.Adj b u) := by
  classical
  let S := G.neighborFinset a
  let n (x : V) := (G.neighborFinset x ∩ S).card
  have h := two_attachment_profile G sat order mass cap four bad a da u outside two
  have ub := h.1
  have bu : b≠u := by rintro rfl; omega
  have ia := (obstruction_profile G sat.prop order cap bad).1
  have ob : b∈Sᶜ := mem_compl.mpr fun hb => ia a (by simp [da]) b (by simp [db])
    ((G.mem_neighborFinset _ _).mp hb)
  have p := h.2.2.1 b ob bu
  have not3 : n b≠3 := fun v => by have := (p.2.2.1 v).2; omega
  have choices := (distinct_high_overlap G sat order mass cap four bad a da b db different).1
  change n b=3 ∨ n b=4 ∨ n b=5 at choices
  exact ⟨by change n b=4 ∨ n b=5; omega,fun v => p.2.2.2 v db⟩

#print axioms high_overlap

end Erdos23AdjacentNine.FourLow86
