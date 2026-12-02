import SevenWidth

open Finset SimpleGraph
namespace Erdos23AdjacentNine.SparseCycle
open private mask mask_add internal_sum Independent independent_zero volume_union neighbor_independent residual_edge_frame FiveHighParts.induced_volume from AdjacentNine
open private FullCycle.incidence FullCycle.nonroot_budget from FullCycle
open private ElevenFiveSet.color_center from ElevenFiveSet
open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private abbrev Proper (F : Finset V) :=
  ∃ c : V → Bool,∀ a∈F,∀ b∈F,G.Adj a b → c a≠c b

-- When the three vertices outside I induce just p--q, x can share
-- q's colour unless x and p have a common neighbour in I.
private theorem color_gap (ht : G.CliqueFree 3) (F I : Finset V) (ind : Independent G I)
    {x p q : V} (ws : F\I={x,p,q}) (pq : G.Adj p q) (xq : ¬G.Adj x q)
    (gap : ∀ a∈I,G.Adj x a → ¬G.Adj p a) : Proper G F := by
  classical
  let side (a : V) := G.Adj x a ∨ G.Adj q a
  have pm : side p := Or.inr pq.symm
  have xn : ¬side x := fun h => h.elim (G.loopless.irrefl _) (fun e => xq e.symm)
  have qn : ¬side q := fun h => h.elim xq (G.loopless.irrefl _)
  have parts (a) (af : a∈F) : a∈I ∨ a=x ∨ a=p ∨ a=q := by
    by_cases ai : a∈I
    · exact Or.inl ai
    · have m : a∈({x,p,q}:Finset V) := ws ▸ mem_sdiff.mpr ⟨af,ai⟩
      simpa only [mem_insert,mem_singleton] using Or.inr (a:=a∈I) m
  have pin (a) (ai : a∈I) (s : side a) : ¬G.Adj p a := by
    rcases s with xa|qa
    · exact gap a ai xa
    · exact neighbor_independent G ht q p a ((G.mem_neighborFinset _ _).mpr pq.symm) ((G.mem_neighborFinset _ _).mpr qa)
  refine ⟨fun a => decide (side a),fun a af b bf ab eq => ?_⟩
  have iff' : side a ↔ side b := by simpa using eq
  rcases parts a af with ai|rfl|rfl|rfl <;> rcases parts b bf with bi|rfl|rfl|rfl
  all_goals first
    | exact ind _ ai _ bi ab
    | exact pin _ ai (iff'.mpr pm) ab.symm
    | exact pin _ bi (iff'.mp pm) ab
    | exact xn (iff'.mpr (Or.inl ab))
    | exact qn (iff'.mpr (Or.inr ab))
    | exact xn (iff'.mp (Or.inl ab.symm))
    | exact qn (iff'.mp (Or.inr ab.symm))
    | exact (G.loopless.irrefl _) ab


private theorem five_set (ht : G.CliqueFree 3) (F I : Finset V) (sub : I⊆F)
    (fc : F.card=8) (five : I.card=5) (ind : Independent G I) :
    Proper G F ∨ ∃ f : Fin 5 → V, Function.Injective f ∧ (∀ i,f i∈F) ∧
      ∀ i j,FullCycle.step i j=true → G.Adj (f i) (f j) := by
  classical
  let W := F\I
  have wc : W.card=3 := by rw [card_sdiff_of_subset sub,fc,five]
  by_cases noedge : Independent G W
  · left
    refine ⟨fun a => decide (a∈I),fun a af b bf ab eq => ?_⟩
    by_cases ai : a∈I
    · have bi : b∈I := by simpa [ai] using eq.symm
      exact ind a ai b bi ab
    · have bi : b∉I := by simpa [ai] using eq.symm
      exact noedge a (mem_sdiff.mpr ⟨af,ai⟩) b (mem_sdiff.mpr ⟨bf,bi⟩) ab
  change ¬∀ p∈W,∀ q∈W,¬G.Adj p q at noedge
  push Not at noedge
  obtain ⟨p,pw,q,qw,pq⟩ := noedge
  have pair : ({p,q}:Finset V)⊆W := insert_subset pw (singleton_subset_iff.mpr qw)
  have one : (W\{p,q}).card=1 := by rw [card_sdiff_of_subset pair,wc,card_pair pq.ne]
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<(W\{p,q}).card by omega)
  obtain ⟨xw,xn⟩ := mem_sdiff.mp hx
  have xp : x≠p := fun h => xn (by simp [h])
  have xq : x≠q := fun h => xn (by simp [h])
  have ws : W={x,p,q} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset xw pair)
    simp [wc,card_insert_of_notMem (show x∉({p,q}:Finset V) by simp [xp,xq]),card_pair pq.ne]
  by_cases px : G.Adj p x
  · left
    exact ElevenFiveSet.color_center G ht F I ind (b:=p) (x:=x) (y:=q)
      (by change W=_; rw [ws,insert_comm x p]) px pq
  by_cases qx : G.Adj q x
  · left
    exact ElevenFiveSet.color_center G ht F I ind (b:=q) (x:=x) (y:=p)
      (by change W=_; rw [ws]; ext; simp only [mem_insert,mem_singleton]; tauto) qx pq.symm
  by_cases ap : ∃ a∈I,G.Adj x a ∧ G.Adj p a
  · by_cases bq : ∃ b∈I,G.Adj x b ∧ G.Adj q b
    · right
      obtain ⟨a,ai,xa,pa⟩ := ap
      obtain ⟨b,bi,xb,qb⟩ := bq
      have ab : a≠b := by
        rintro rfl
        exact neighbor_independent G ht a p q ((G.mem_neighborFinset _ _).mpr pa.symm)
          ((G.mem_neighborFinset _ _).mpr qb.symm) pq
      have sep (w) (wi : w∈W) (i) (ii : i∈I) : w≠i := fun h => (mem_sdiff.mp wi).2 (h ▸ ii)
      have names : List.Pairwise (·≠·) [x,a,p,q,b] := by
        simp [List.pairwise_cons,xp,xq,pq.ne,sep _ xw _ ai,sep _ xw _ bi,
          (sep _ pw _ ai).symm,(sep _ qw _ ai).symm,sep _ pw _ bi,sep _ qw _ bi,ab]
      let f : Fin 5 → V := ![x,a,p,q,b]
      refine ⟨f,?_,?_,?_⟩
      · intro i j h
        simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,
          forall_eq_or_imp,forall_false,implies_true,and_true,List.Pairwise.nil] at names
        fin_cases i <;> fin_cases j <;> simp_all [f,ne_comm]
      · intro i
        fin_cases i <;> first | exact (mem_sdiff.mp xw).1 | exact sub ai | exact (mem_sdiff.mp pw).1 | exact (mem_sdiff.mp qw).1 | exact sub bi
      · intro i j
        fin_cases i <;> fin_cases j <;> simp +decide [f,xa,xa.symm,pa,pa.symm,pq,pq.symm,qb,qb.symm,xb,xb.symm]
    · left
      apply color_gap G ht F I ind (p:=q) (q:=p) (x:=x) (by change W=_; rw [ws]; ext; simp only [mem_insert,mem_singleton]; tauto) pq.symm (fun h => px h.symm)
      exact fun i im xi qi => bq ⟨i,im,xi,qi⟩
  · left
    exact color_gap G ht F I ind ws pq (fun h => qx h.symm) (fun i im xi pi => ap ⟨i,im,xi,pi⟩)

/-- For any residual pentagon Y, at least nine residual edges remain after
discounting edges disjoint from Y. At equality all twelve central vertices
see two pentagon vertices and all the nonroot degree deficit lies on Y. -/
theorem adjacent_sevens_pentagon_budget_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
    let e := (G.induce (F:Set V)).edgeFinset.card
    ∀ f : Fin 5 → V,Function.Injective f → (∀ i,f i∈F) →
      (∀ i j,FullCycle.step i j=true → G.Adj (f i) (f j)) →
      let Y := univ.image f
      let t := (G.induce ((F\Y : Finset V):Set V)).edgeFinset.card
      9+t≤e ∧ (e=9+t → (∑ y∈Y,(8-G.degree y))=2 ∧
        ∀ z∈C,(G.neighborFinset z∩Y).card=2) := by
  classical
  intro F C e f inj inside cycle Y t
  let R := F\Y
  let d (x : V) := 8-G.degree x
  have sub : Y⊆F := by
    intro y ym
    obtain ⟨i,_,rfl⟩ := mem_image.mp ym
    exact inside i
  have five : Y.card=5 := by simp [Y,card_image_of_injective _ inj]
  have split : Y∪R=F := union_sdiff_of_subset sub
  have dis : Disjoint Y R := disjoint_sdiff
  obtain ⟨_,cc,_,vol,_⟩ := residual_edge_frame G sat.prop order cap uv du dv
  change C.card=12 at cc
  have away (i) : ¬G.Adj u (f i) ∧ ¬G.Adj v (f i) := by simpa [F] using inside i
  have shape := (FullCycle.incidence G sat.prop f away cycle).1
  have lim (z) : (mask G Y z).card≤2 := by
    let T := univ.filter fun i => G.Adj (f i) z
    have eq : mask G Y z=T.image f := by
      ext y
      constructor
      · intro h
        obtain ⟨zy,ym⟩ := mem_inter.mp h
        obtain ⟨i,_,rfl⟩ := mem_image.mp ym
        exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,((G.mem_neighborFinset _ _).mp zy).symm⟩,rfl⟩
      · intro h
        obtain ⟨i,im,rfl⟩ := mem_image.mp h
        exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (mem_filter.mp im).2.symm,mem_image_of_mem f (mem_univ _)⟩
    rw [eq,card_image_of_injective _ inj]
    exact (shape z).1
  have atMost (S : Finset V) : (∑ x∈S,(mask G Y x).card)≤S.card*2 := by
    simpa only [sum_const,Nat.nsmul_eq_mul] using (sum_le_sum (s:=S) fun x _ => lim x)
  have ccBound := atMost C
  have yyBound := atMost Y
  rw [cc] at ccBound
  rw [five] at yyBound
  have sep : Disjoint ({u,v}:Finset V) Y := by
    apply Finset.disjoint_left.mpr
    intro y ym iy
    obtain ⟨i,_,rfl⟩ := mem_image.mp iy
    simp only [mem_insert,mem_singleton] at ym
    rcases ym with h|h
    · exact (away i).2 (h ▸ uv.symm)
    · exact (away i).1 (h ▸ uv)
  have budget := FullCycle.nonroot_budget G order mass cap uv du dv Y sep
  change (∑ x∈Y,d x)≤2 at budget
  have total := sum_congr (s₁:=Y) rfl (fun x xm => vol x (sub xm))
  change (∑ x∈Y,((mask G C x).card+((mask G F x).card+d x)))=∑ _x∈Y,8 at total
  rw [sum_add_distrib,sum_add_distrib,internal_sum G Y C,sum_const,five,Nat.nsmul_eq_mul] at total
  have joined := volume_union G Y R dis
  have vf : (∑ x∈F,(mask G F x).card)=2*e := FiveHighParts.induced_volume G F
  have vr : (∑ x∈R,(mask G R x).card)=2*t := FiveHighParts.induced_volume G R
  rw [split,vf,vr] at joined
  change 2*e=(∑ x∈Y,(mask G Y x).card)+2*t+2*(∑ x∈R,(mask G Y x).card) at joined
  have internal : (∑ x∈Y,(mask G F x).card)=(∑ x∈Y,(mask G Y x).card)+(∑ x∈R,(mask G Y x).card) := by
    conv_lhs => enter [2,x]; rw [←split,mask_add G x Y R dis]
    rw [sum_add_distrib,internal_sum G Y R]
  rw [internal] at total
  refine ⟨by omega,?_⟩
  intro eq
  refine ⟨by change (∑ x∈Y,d x)=2; omega,?_⟩
  apply (sum_eq_sum_iff_of_le (s:=C) (fun x _ => lim x)).mp
  rw [sum_const,cc,Nat.nsmul_eq_mul]
  omega
#print axioms adjacent_sevens_pentagon_budget_86

/-- A residual with at most nine edges is bipartite or contains a pentagon.
In the latter case all nine edges meet the pentagon. -/
theorem adjacent_sevens_sparse_pentagon_alternative_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let e := (G.induce (F:Set V)).edgeFinset.card
    e≤9 →
      (∃ c : V → Bool,∀ a∈F,∀ b∈F,G.Adj a b → c a≠c b) ∨
      (e=9 ∧ ∃ f : Fin 5 → V,Function.Injective f ∧ (∀ i,f i∈F) ∧
        (∀ i j,FullCycle.step i j=true → G.Adj (f i) (f j)) ∧
        (G.induce ((F\(univ.image f) : Finset V):Set V)).edgeFinset.card=0) := by
  classical
  intro F e size
  by_cases alpha : ∀ I⊆F,Independent G I → I.card≤4
  · obtain ⟨x,_,y,_,_,_,_,_,_,_,cov⟩ :=
      NineCover.adjacent_sevens_sparse_complementary_fours_86 G sat order mass cap uv du dv size alpha
    change (G.neighborFinset x∩F)∪(G.neighborFinset y∩F)=F at cov
    left
    refine ⟨fun a => decide (G.Adj x a),fun a af b bf ab h => ?_⟩
    have grab (a) (af : a∈F) (no : ¬G.Adj x a) : G.Adj y a := by
      have m := mem_union.mp (cov.symm ▸ af)
      exact (m.elim (fun j => False.elim (no ((G.mem_neighborFinset _ _).mp (mem_inter.mp j).1)))
        (fun j => (G.mem_neighborFinset _ _).mp (mem_inter.mp j).1))
    have colors : G.Adj x a ↔ G.Adj x b := by simpa using h
    by_cases xa : G.Adj x a
    · exact neighbor_independent G sat.prop x a b ((G.mem_neighborFinset _ _).mpr xa) ((G.mem_neighborFinset _ _).mpr (colors.mp xa)) ab
    · exact neighbor_independent G sat.prop y a b ((G.mem_neighborFinset _ _).mpr (grab a af xa))
        ((G.mem_neighborFinset _ _).mpr (grab b bf (fun xb => xa (colors.mpr xb)))) ab
  · push Not at alpha
    obtain ⟨J,js,ij,big⟩ := alpha
    obtain ⟨I,ij',five⟩ := exists_subset_card_eq (show 5≤J.card by omega)
    have fc : F.card=8 := (residual_edge_frame G sat.prop order cap uv du dv).1
    rcases five_set G sat.prop F I (ij'.trans js) fc five (fun a am b bm => ij _ (ij' am) _ (ij' bm)) with proper|⟨f,inj,inside,cycle⟩
    · exact Or.inl proper
    · have h := (adjacent_sevens_pentagon_budget_86 G sat order mass cap uv du dv f inj inside cycle).1
      change 9+(G.induce ((F\(univ.image f) : Finset V):Set V)).edgeFinset.card≤e at h
      exact Or.inr ⟨by omega,f,inj,inside,cycle,by omega⟩
#print axioms adjacent_sevens_sparse_pentagon_alternative_86

/-- Up to eight residual edges the whole residual has a proper two-colouring. -/
theorem adjacent_sevens_eight_bipartite_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card≤8 →
      ∃ c : V → Bool,∀ a∈F,∀ b∈F,G.Adj a b → c a≠c b := by
  classical
  intro F size
  rcases adjacent_sevens_sparse_pentagon_alternative_86 G sat order mass cap uv du dv (by omega : (G.induce (F:Set V)).edgeFinset.card≤9) with h|⟨eq,_⟩
  · exact h
  · change (G.induce (F:Set V)).edgeFinset.card=9 at eq
    omega
#print axioms adjacent_sevens_eight_bipartite_86
end Erdos23AdjacentNine.SparseCycle
