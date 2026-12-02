import SeparatedEdges

/-! Exchange of two full-degree leaves at the centre of a residual path. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.PathExchange
open private mask_disjoint mask neighbor_independent from AdjacentNine
open private SixCycleCut.nonedge_common from SixCycleCut
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

-- Two incident edges exhaust a residual of edge count at most two.
omit [Fintype V] in
private theorem exhaust (R : Finset V) (small : (G.induce (R:Set V)).edgeFinset.card≤2)
    {h i j : V} (hr : h∈R) (ir : i∈R) (jr : j∈R) (ij : i≠j)
    (hi : G.Adj h i) (hj : G.Adj h j) :
    ∀ x∈R,∀ y∈R,G.Adj x y →
    (x=h ∧ (y=i ∨ y=j)) ∨ (y=h ∧ (x=i ∨ x=j)) := by
  classical
  let H := G.induce (R:Set V)
  let f (x : V) (m : x∈R) : (R:Set V) := ⟨x,m⟩
  let e := s(f h hr,f i ir)
  let d := s(f h hr,f j jr)
  have sep : e≠d := by simpa [e,d,Sym2.eq_iff,f,hi.ne,hj.ne] using ij
  have em : e∈H.edgeFinset := H.mem_edgeFinset.mpr hi
  have dm : d∈H.edgeFinset := H.mem_edgeFinset.mpr hj
  have eq : {e,d}=H.edgeFinset := eq_of_subset_of_card_le
    (insert_subset em (singleton_subset_iff.mpr dm)) (by rw [card_pair sep]; exact small)
  intro x xr y yr xy
  have m : s(f x xr,f y yr)∈H.edgeFinset := H.mem_edgeFinset.mpr xy
  rw [←eq] at m
  simp only [e,d,mem_insert,mem_singleton,Sym2.eq_iff,f,Subtype.mk.injEq] at m
  tauto

private theorem six_of_full (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    {h i : V} (hi : G.Adj h i) (dh : G.degree h=8) (di : G.degree i=8) :
    (G.neighborFinset h∪G.neighborFinset i)ᶜ.card=6 := by
  have sep := mask_disjoint G ht univ hi
  simp only [mask,inter_univ] at sep
  rw [card_compl,order,card_union_of_disjoint sep,G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree,dh,di]

-- On changing roots to the centre and a full leaf, the original roots and
-- an external vertex missing the new roots already span two incident edges.
private theorem misses_isolates (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ t,G.degree t≤8)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    {u v h i s w : V} (uv : G.Adj u v) (hi : G.Adj h i) (dh : G.degree h=8) (di : G.degree i=8) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    h∈R → i∈R → s∉R → w∈R → ¬G.Adj h s → ¬G.Adj i s →
    ¬G.Adj h w → ¬G.Adj i w → s≠u → s≠v → ¬G.Adj s w := by
  classical
  intro R hr ir sr wr hs is' hw iw su sv
  let R' := (G.neighborFinset h∪G.neighborFinset i)ᶜ
  have far (x : V) (xr : x∈R) : ¬G.Adj u x ∧ ¬G.Adj v x := by simpa [R] using xr
  have um : u∈R' := by simpa [R',G.adj_comm h u,G.adj_comm i u] using And.intro (far h hr).1 (far i ir).1
  have vm : v∈R' := by simpa [R',G.adj_comm h v,G.adj_comm i v] using And.intro (far h hr).2 (far i ir).2
  have sm : s∈R' := by simpa [R'] using And.intro hs is'
  have wm : w∈R' := by simpa [R'] using And.intro hw iw
  have wu : w≠u := fun eq => (far w wr).2 (eq ▸ uv.symm)
  have wv : w≠v := fun eq => (far w wr).1 (eq ▸ uv)
  have limit := ClawCut.at_most_two_residual_edges G sat order mass cap hi (six_of_full G sat.prop order hi dh di) bad
  have loc : s∈G.neighborFinset u∪G.neighborFinset v := by by_contra no; exact sr (mem_compl.mpr no)
  intro sw
  rcases mem_union.mp loc with us|vs
  · have h := exhaust G R' limit um vm sm sv.symm uv ((G.mem_neighborFinset _ _).mp us) s sm w wm sw
    tauto
  · have h := exhaust G R' limit vm um sm su.symm uv.symm ((G.mem_neighborFinset _ _).mp vs) s sm w wm sw
    tauto

-- An external vertex with no residual neighbour is a twin of a root:
-- its neighbours lie on one independent root side and maximality fills it.
private theorem external_twin (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    {u v x : V} (uv : G.Adj u v) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let R := (A∪B)ᶜ
    x∉R → (∀ w∈R,¬G.Adj x w) → G.neighborFinset x=A ∨ G.neighborFinset x=B := by
  classical
  intro A B R xr miss
  have ex : x∈A∪B := by by_contra h; exact xr (mem_compl.mpr h)
  have sep := mask_disjoint G sat.prop univ uv
  simp only [mask,inter_univ] at sep
  have side (a b : V) (ax : x∈G.neighborFinset a) (d : Disjoint (G.neighborFinset a) (G.neighborFinset b))
      (eq : G.neighborFinset a∪G.neighborFinset b=A∪B) : G.neighborFinset x=G.neighborFinset b := by
    have sub : G.neighborFinset x⊆G.neighborFinset b := by
      intro w wm
      have xw := (G.mem_neighborFinset _ _).mp wm
      have outside : w∈A∪B := by by_contra h; exact miss w (mem_compl.mpr h) xw
      exact (mem_union.mp (eq.symm ▸ outside)).resolve_left
        (fun m => neighbor_independent G sat.prop a x w ax m xw)
    apply Subset.antisymm sub
    intro w wm
    by_contra no
    have xw : x≠w := fun h => Finset.disjoint_left.mp d (h ▸ ax) wm
    obtain ⟨k,xk,wk⟩ := SixCycleCut.nonedge_common G sat xw (fun e => no ((G.mem_neighborFinset _ _).mpr e))
    exact neighbor_independent G sat.prop b w k wm (sub ((G.mem_neighborFinset _ _).mpr xk)) wk
  exact (mem_union.mp ex).elim (fun ax => Or.inr (side u v ax sep rfl))
    (fun bx => Or.inl (side v u bx sep.symm (union_comm ..)))

/-- If all three vertices of a two-edge residual path have degree eight,
its two leaves are twins in a counterexample, or their two private
neighbours are adjacent and account for the graph's entire degree deficit. -/
theorem full_leaves_exchange (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ t,G.degree t≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=2 →
    ∀ h∈R,∀ i∈R,∀ j∈R,i≠j → G.Adj h i → G.Adj h j →
    G.degree h=8 → G.degree i=8 → G.degree j=8 →
    (¬∃ c : V → Bool,lossOn G univ c≤34) →
    (G.neighborFinset i=G.neighborFinset j ∧ ∃ w∉R,w≠u ∧ w≠v ∧
      (G.neighborFinset w=G.neighborFinset u ∨ G.neighborFinset w=G.neighborFinset v)) ∨
    ∃ s∉R,∃ t∉R,G.Adj s t ∧ G.neighborFinset i\G.neighborFinset j={s} ∧
      G.neighborFinset j\G.neighborFinset i={t} ∧ G.degree s+G.degree t=12 ∧
      ∀ x,x≠s → x≠t → G.degree x=8 := by
  classical
  intro R six two h hr i ir j jr ij hi hj dh di dj bad
  let N := G.neighborFinset
  let F : Finset V := {h,i,j}
  let I := R\F
  let U : Finset V := {u,v}
  let S := (N h∪(U∪I))ᶜ
  have fr : F⊆R := insert_subset hr (insert_subset ir (singleton_subset_iff.mpr jr))
  have fc : F.card=3 := by simp [F,hi.ne,hj.ne,ij]
  have ic : I.card=3 := by rw [show I=R\F from rfl,card_sdiff_of_subset fr,six,fc]
  have uc : U.card=2 := card_pair uv.ne
  have far (x : V) (xr : x∈R) : ¬G.Adj u x ∧ ¬G.Adj v x := by simpa [R] using xr
  have path := exhaust G R two.le hr ir jr ij hi hj
  have iso (x : V) (xm : x∈I) (y : V) (ym : y∈R) : ¬G.Adj y x := by
    have nf : x≠h ∧ x≠i ∧ x≠j := by simpa [F] using (mem_sdiff.mp xm).2
    intro e
    have c := path y ym x (mem_sdiff.mp xm).1 e
    tauto
  have ur : u∉R := fun m => (far u m).2 uv.symm
  have vr : v∉R := fun m => (far v m).1 uv
  have sepUI : Disjoint U I := disjoint_left.mpr (by
    intro x xm m
    have xr := (mem_sdiff.mp m).1
    rcases mem_insert.mp xm with eq|eq
    · exact ur (eq ▸ xr)
    · exact vr (mem_singleton.mp eq ▸ xr))
  have side (x : V) (xr : x∈R) : Disjoint (N x) (U∪I) := disjoint_union_right.mpr ⟨by
    apply Finset.disjoint_left.mpr
    intro z zm m
    have e := (G.mem_neighborFinset _ _).mp zm
    rcases mem_insert.mp m with eq|eq
    · exact (far x xr).1 (eq ▸ e.symm)
    · exact (far x xr).2 (mem_singleton.mp eq ▸ e.symm),
    disjoint_left.mpr fun z zm m => iso z m x xr ((G.mem_neighborFinset _ _).mp zm)⟩
  have hc : (N h).card=8 := (G.card_neighborFinset_eq_degree h).trans dh
  have sc : S.card=9 := by rw [show S=(N h∪(U∪I))ᶜ from rfl,card_compl,order,
    card_union_of_disjoint (side h hr),card_union_of_disjoint sepUI,ic,uc,hc]
  have sub (x : V) (xr : x∈R) (hx : G.Adj h x) : N x⊆S := by
    have e := mask_disjoint G sat.prop univ hx
    simp only [mask,inter_univ] at e
    intro z zm
    apply mem_compl.mpr
    exact fun zbad => (mem_union.mp zbad).elim (fun m => disjoint_left.mp e m zm) (disjoint_left.mp (side x xr) zm)
  have nis := sub i ir hi
  have njs := sub j jr hj
  have ci : (N i).card=8 := (G.card_neighborFinset_eq_degree i).trans di
  have cj : (N j).card=8 := (G.card_neighborFinset_eq_degree j).trans dj
  obtain ⟨s,es⟩ := card_eq_one.mp (show (S\N j).card=1 by rw [card_sdiff_of_subset njs,sc,cj])
  obtain ⟨t,et⟩ := card_eq_one.mp (show (S\N i).card=1 by rw [card_sdiff_of_subset nis,sc,ci])
  have sm := mem_sdiff.mp (show s∈S\N j from es ▸ mem_singleton_self _)
  have tm := mem_sdiff.mp (show t∈S\N i from et ▸ mem_singleton_self _)
  have ni (x : V) : x∈N i ↔ x∈S ∧ x≠t := by
    constructor
    · exact fun m => ⟨nis m,fun e => tm.2 (e ▸ m)⟩
    · intro ⟨m,ne⟩; by_contra no
      exact ne (mem_singleton.mp (et ▸ mem_sdiff.mpr ⟨m,no⟩))
  have nj (x : V) : x∈N j ↔ x∈S ∧ x≠s := by
    constructor
    · exact fun m => ⟨njs m,fun e => sm.2 (e ▸ m)⟩
    · intro ⟨m,ne⟩; by_contra no
      exact ne (mem_singleton.mp (es ▸ mem_sdiff.mpr ⟨m,no⟩))
  have away (x : V) (xm : x∈S) : ¬G.Adj h x ∧ x≠u ∧ x≠v := by
    have no := mem_compl.mp xm
    exact ⟨fun e => no (mem_union_left _ ((G.mem_neighborFinset _ _).mpr e)),
      fun eq => no (mem_union_right _ (mem_union_left _ (eq ▸ mem_insert_self _ _))),
      fun eq => no (mem_union_right _ (mem_union_left _ (eq ▸ mem_insert_of_mem (mem_singleton_self _))))⟩
  by_cases same : N i=N j
  · have sh : s≠h := fun eq => sm.2 (eq ▸ (G.mem_neighborFinset _ _).mpr hj.symm)
    have noF (x : V) (m : x∈F) : x=h ∨ x=i ∨ x=j := by simpa [F] using m
    have a := away s sm.1
    have sr : s∉R := by
      intro xr
      by_cases m : s∈F
      · rcases noF s m with e|e|e
        · exact sh e
        · exact a.1 (e ▸ hi)
        · exact a.1 (e ▸ hj)
      · exact (mem_compl.mp sm.1) (mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨xr,m⟩)))
    have js : ¬G.Adj j s := fun e => sm.2 ((G.mem_neighborFinset _ _).mpr e)
    have is' : ¬G.Adj i s := fun e => sm.2 (same ▸ ((G.mem_neighborFinset _ _).mpr e : s∈N i))
    have no (w : V) (wm : w∈R) : ¬G.Adj s w := by
      by_cases m : w∈F
      · rcases noF w m with eq|eq|eq <;> subst w
        exacts [fun e => a.1 e.symm,fun e => is' e.symm,fun e => js e.symm]
      have im : w∈I := mem_sdiff.mpr ⟨wm,m⟩
      exact misses_isolates G sat order mass cap bad uv hj dh dj hr jr sr wm a.1 js
        (iso w im h hr) (iso w im j jr) a.2.1 a.2.2
    exact .inl ⟨same,s,sr,a.2.1,a.2.2,external_twin G sat uv sr no⟩
  right
  have st : s≠t := by
    intro eq
    apply same
    ext x
    rw [ni,nj,eq]
  have ims := (ni s).mpr ⟨sm.1,st⟩
  have jmt := (nj t).mpr ⟨tm.1,st.symm⟩
  have ish := (G.mem_neighborFinset _ _).mpr hi.symm
  have jsh := (G.mem_neighborFinset _ _).mpr hj.symm
  have sh : s≠h := fun e => sm.2 (e ▸ jsh)
  have th : t≠h := fun e => tm.2 (e ▸ ish)
  have external (x k : V) (kr : k∈R) (kh : k≠h) (xh : x≠h) (kx : G.Adj k x) : x∉R := by
    intro xr
    have f := path k kr x xr kx
    tauto
  have sr := external s i ir hi.ne.symm sh ((G.mem_neighborFinset _ _).mp ims)
  have tr := external t j jr hj.ne.symm th ((G.mem_neighborFinset _ _).mp jmt)
  have ds : N i\N j={s} := by
    ext x
    simp only [mem_sdiff,ni,nj,mem_singleton]
    constructor <;> intro m
    · by_contra ne; exact m.2 ⟨m.1.1,ne⟩
    · subst x; exact ⟨⟨sm.1,st⟩,fun c => c.2 rfl⟩
  have dt : N j\N i={t} := by
    ext x
    simp only [mem_sdiff,ni,nj,mem_singleton]
    constructor <;> intro m
    · by_contra ne; exact m.2 ⟨m.1.1,ne⟩
    · subst x; exact ⟨⟨tm.1,st.symm⟩,fun c => c.2 rfl⟩
  have adj : G.Adj s t := by
    have sj : s≠j := fun e => sr (e ▸ jr)
    obtain ⟨w,sw,jw⟩ := SixCycleCut.nonedge_common G sat sj (fun e => sm.2 ((G.mem_neighborFinset _ _).mpr e.symm))
    have wn : w∈N j\N i := mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr jw,
      fun m => neighbor_independent G sat.prop i s w ims m sw⟩
    exact mem_singleton.mp (dt ▸ wn) ▸ sw
  let C := N i∩N j
  have cc : C.card=7 := by
    have eq := card_sdiff_add_card_inter (N i) (N j)
    rw [ds,card_singleton,ci] at eq
    change 1+C.card=8 at eq; omega
  have ci_dis : Disjoint C I := (side i ir).mono inter_subset_left subset_union_right
  have cfar (x : V) (xm : x∈C) : ¬G.Adj s x ∧ ¬G.Adj t x :=
    ⟨neighbor_independent G sat.prop i s x ims (mem_inter.mp xm).1,
     neighbor_independent G sat.prop j t x jmt (mem_inter.mp xm).2⟩
  have ifar (x : V) (xm : x∈I) : ¬G.Adj s x ∧ ¬G.Adj t x := by
    have xr := (mem_sdiff.mp xm).1
    have a := away s sm.1
    have b := away t tm.1
    exact ⟨misses_isolates G sat order mass cap bad uv hj dh dj hr jr sr xr a.1
      (fun e => sm.2 ((G.mem_neighborFinset _ _).mpr e)) (iso x xm h hr) (iso x xm j jr) a.2.1 a.2.2,
      misses_isolates G sat order mass cap bad uv hi dh di hr ir tr xr b.1
      (fun e => tm.2 ((G.mem_neighborFinset _ _).mpr e)) (iso x xm h hr) (iso x xm i ir) b.2.1 b.2.2⟩
  have out : C∪I⊆(N s∪N t)ᶜ := by
    intro x xm
    have far' := (mem_union.mp xm).elim (cfar x) (ifar x)
    exact mem_compl.mpr (fun m => (mem_union.mp m).elim (fun n => far'.1 ((G.mem_neighborFinset _ _).mp n))
      (fun n => far'.2 ((G.mem_neighborFinset _ _).mp n)))
  have dis := mask_disjoint G sat.prop univ adj
  simp only [mask,inter_univ] at dis
  have count := card_le_card out
  rw [card_union_of_disjoint ci_dis,cc,ic,card_compl,order,card_union_of_disjoint dis] at count
  change 7+3≤22-((G.neighborFinset s).card+(G.neighborFinset t).card) at count
  simp only [G.card_neighborFinset_eq_degree] at count
  let d (x : V) := 8-G.degree x
  have total := sum_congr (s₁:=(univ : Finset V)) rfl fun x _ => Nat.sub_add_cancel (cap x)
  rw [sum_add_distrib,G.sum_degrees_eq_twice_card_edges,mass,sum_const,card_univ,order,Nat.nsmul_eq_mul] at total
  have four : (∑ x,d x)=4 := by change (∑ x,d x)+2*86=22*8 at total; omega
  have sum := sum_sdiff (subset_univ ({s,t}:Finset V)) (f:=d)
  rw [sum_pair st,four] at sum
  have cs := cap s
  have ct := cap t
  have pay : d s+d t=4 := by dsimp only [d] at sum ⊢; omega
  refine ⟨s,sr,t,tr,adj,ds,dt,by dsimp only [d] at pay; omega,?_⟩
  intro x xs xt
  have m : x∈univ\({s,t}:Finset V) := by simp [xs,xt]
  have le := single_le_sum (f:=d) (fun _ _ => Nat.zero_le _) m
  have capx := cap x
  dsimp only [d] at le sum pay; omega

#print axioms full_leaves_exchange

/-- A residual deficit rules out the exceptional edge. If the two full
leaves have different neighbourhoods this gives the desired cut. -/
theorem full_path_cut_of_residual_deficit (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ t,G.degree t≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=2 →
    ∀ h∈R,∀ i∈R,∀ j∈R,i≠j → G.Adj h i → G.Adj h j →
    G.degree h=8 → G.degree i=8 → G.degree j=8 →
    G.neighborFinset i≠G.neighborFinset j → (∃ w∈R,G.degree w≤7) →
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro R six two h hr i ir j jr ij hi hj dh di dj diff ⟨w,wr,low⟩
  by_contra bad
  rcases full_leaves_exchange G sat order mass cap uv six two h hr i ir j jr ij hi hj dh di dj bad with twins|alt
  · exact diff twins.1
  · obtain ⟨s,sr,t,tr,_,_,_,_,full⟩ := alt
    have := full w (ne_of_mem_of_not_mem wr sr) (ne_of_mem_of_not_mem wr tr)
    omega

/-- If neither root has a twin, an edge with degree sum twelve is
necessary for any obstruction with a full-degree residual path. -/
theorem full_path_cut_at_unique_roots (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ t,G.degree t≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=2 →
    ∀ h∈R,∀ i∈R,∀ j∈R,i≠j → G.Adj h i → G.Adj h j →
    G.degree h=8 → G.degree i=8 → G.degree j=8 →
    (∀ w,G.neighborFinset w=G.neighborFinset u → w=u) →
    (∀ w,G.neighborFinset w=G.neighborFinset v → w=v) →
    (∀ s t,G.Adj s t → 13≤G.degree s+G.degree t) →
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro R six two h hr i ir j jr ij hi hj dh di dj uonly vonly cost
  by_contra bad
  rcases full_leaves_exchange G sat order mass cap uv six two h hr i ir j jr ij hi hj dh di dj bad with twins|alt
  · obtain ⟨_,w,_,wu,wv,eq|eq⟩ := twins
    · exact wu (uonly w eq)
    · exact wv (vonly w eq)
  · obtain ⟨s,_,t,_,st,_,_,sum,_⟩ := alt
    have := cost s t st
    omega

#print axioms full_path_cut_of_residual_deficit
#print axioms full_path_cut_at_unique_roots
end Erdos23AdjacentNine.PathExchange
