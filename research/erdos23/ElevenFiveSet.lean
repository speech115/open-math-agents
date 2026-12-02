import FiveSetPentagons

/-! Five independent vertices force an eleven-edge residual to be bipartite. -/
open Finset SimpleGraph
namespace Erdos23AdjacentNine
namespace ElevenFiveSet
open private mask neighbor_independent residual_edge_frame Independent FiveHighParts.induced_volume from AdjacentNine
open private AttachmentCut.cover_count from AttachmentCut

private def leaf (i : Fin 5) : Fin 8 := ⟨i.val+3,by omega⟩
private def raw (f : Fin 5 → Bool) (i j : Fin 8) : Bool :=
  let cross (i j : Fin 8) := if h : 3≤j.val then
    let t : Fin 5 := ⟨j.val-3,by omega⟩
    decide (i=0) || (decide (i=1) && f t) || (decide (i=2) && !f t)
    else false
  decide ((i=1 ∧ j=2) ∨ (i=2 ∧ j=1)) || cross i j || cross j i
private theorem tags : ∀ i : Fin 8,i=0 ∨ i=1 ∨ i=2 ∨ ∃ j,i=leaf j := by decide
private theorem formulas : ∀ f : Fin 5 → Bool,
    (∀ i j,raw f i j=raw f j i) ∧
    (∀ i j : Fin 3,raw f ⟨i.val,by omega⟩ ⟨j.val,by omega⟩=true ↔
      (i=1 ∧ j=2) ∨ (i=2 ∧ j=1)) ∧
    (∀ t,raw f 0 (leaf t)=true ∧ raw f 1 (leaf t)=f t ∧ raw f 2 (leaf t)=(!f t)) ∧
    (∀ i j,raw f (leaf i) (leaf j)=false) := by decide +kernel
private def key (f : Fin 5 → Bool) : ℕ := (if f 0 then 1 else 0)+(if f 1 then 2 else 0)+(if f 2 then 4 else 0)+(if f 3 then 8 else 0)+(if f 4 then 16 else 0)
-- Both constant assignments have a colouring. Otherwise sort the
-- five leaves by endpoint and put the smaller class first.
private def witness : ℕ → (Fin 8 → Bool) ⊕ (Fin 2 × (Fin 8 → Fin 8))
  | 0 => .inl ![false,true,false,true,true,true,true,true]
  | 1 => .inr (0,![0,1,2,3,4,5,6,7])
  | 2 => .inr (0,![0,1,2,4,3,5,6,7])
  | 3 => .inr (1,![0,1,2,3,4,5,6,7])
  | 4 => .inr (0,![0,1,2,5,3,4,6,7])
  | 5 => .inr (1,![0,1,2,3,5,4,6,7])
  | 6 => .inr (1,![0,1,2,4,5,3,6,7])
  | 7 => .inr (1,![0,2,1,6,7,3,4,5])
  | 8 => .inr (0,![0,1,2,6,3,4,5,7])
  | 9 => .inr (1,![0,1,2,3,6,4,5,7])
  | 10 => .inr (1,![0,1,2,4,6,3,5,7])
  | 11 => .inr (1,![0,2,1,5,7,3,4,6])
  | 12 => .inr (1,![0,1,2,5,6,3,4,7])
  | 13 => .inr (1,![0,2,1,4,7,3,5,6])
  | 14 => .inr (1,![0,2,1,3,7,4,5,6])
  | 15 => .inr (0,![0,2,1,7,3,4,5,6])
  | 16 => .inr (0,![0,1,2,7,3,4,5,6])
  | 17 => .inr (1,![0,1,2,3,7,4,5,6])
  | 18 => .inr (1,![0,1,2,4,7,3,5,6])
  | 19 => .inr (1,![0,2,1,5,6,3,4,7])
  | 20 => .inr (1,![0,1,2,5,7,3,4,6])
  | 21 => .inr (1,![0,2,1,4,6,3,5,7])
  | 22 => .inr (1,![0,2,1,3,6,4,5,7])
  | 23 => .inr (0,![0,2,1,6,3,4,5,7])
  | 24 => .inr (1,![0,1,2,6,7,3,4,5])
  | 25 => .inr (1,![0,2,1,4,5,3,6,7])
  | 26 => .inr (1,![0,2,1,3,5,4,6,7])
  | 27 => .inr (0,![0,2,1,5,3,4,6,7])
  | 28 => .inr (1,![0,2,1,3,4,5,6,7])
  | 29 => .inr (0,![0,2,1,4,3,5,6,7])
  | 30 => .inr (0,![0,2,1,3,4,5,6,7])
  | 31 => .inl ![false,false,true,true,true,true,true,true]
  | _ => .inr (0,id)
private theorem atlas : ∀ f : Fin 5 → Bool,
    (match witness (key f) with
    | .inl c => decide (∀ i j,raw f i j=true → c i≠c j)
    | .inr (m,t) => decide (Function.Injective t ∧ ∀ i j,model m i j=raw f (t i) (t j)))=true := by
  decide +kernel

open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)
private abbrev TwoColors (F : Finset V) :=
  ∃ c : V → Bool,∀ a∈F,∀ b∈F,G.Adj a b → c a≠c b

omit [Fintype V] in
private theorem color_single_edge (F I : Finset V) (sub : I⊆F) (five : I.card=5)
    (fc : F.card=8) (ind : Independent G I) {x p q : V}
    (ws : F\I={x,p,q}) (pq : G.Adj p q)
    (nxp : ¬G.Adj x p) (nxq : ¬G.Adj x q)
    (row : ∀ i∈I,G.Adj x i ∧ (G.Adj q i ↔ ¬G.Adj p i))
    (exclude : ∀ m,¬∃ e : Fin 8 ≃ ↥F,∀ i j,G.Adj (e i).1 (e j).1 ↔ model m i j=true) :
    TwoColors G F := by
  classical
  let l := (Fintype.equivFinOfCardEq ((Fintype.card_coe I).trans five)).symm
  let v : Fin 8 → V := ![x,p,q,(l 0).1,(l 1).1,(l 2).1,(l 3).1,(l 4).1]
  have vl (i : Fin 5) : v (leaf i)=(l i).1 := by fin_cases i <;> rfl
  have names : ({x,p,q} : Finset V)⊆F := ws ▸ sdiff_subset
  have vf (i) : v i∈F := by
    rcases tags i with rfl|rfl|rfl|⟨j,rfl⟩
    · exact names (by simp [v])
    · exact names (by simp [v])
    · exact names (by simp [v])
    · exact vl j ▸ sub (l j).2
  let emb (i) : ↥F := ⟨v i,vf i⟩
  have sur : Function.Surjective emb := by
    intro z
    by_cases zi : z.1∈I
    · obtain ⟨i,h⟩ := l.surjective ⟨z.1,zi⟩
      exact ⟨leaf i,Subtype.ext ((vl i).trans (congrArg Subtype.val h))⟩
    have hit : z.1∈({x,p,q}:Finset V) := ws ▸ mem_sdiff.mpr ⟨z.2,zi⟩
    simp only [mem_insert,mem_singleton] at hit
    rcases hit with h|h|h
    · exact ⟨0,Subtype.ext h.symm⟩
    · exact ⟨1,Subtype.ext h.symm⟩
    · exact ⟨2,Subtype.ext h.symm⟩
  let e := Equiv.ofBijective emb ((Fintype.bijective_iff_surjective_and_card emb).mpr
    ⟨sur,by rw [Fintype.card_fin,Fintype.card_coe,fc]⟩)
  let f (i : Fin 5) := decide (G.Adj p (l i).1)
  obtain ⟨symm,core,cross,empty⟩ := formulas f
  have onCore (i j : Fin 3) : G.Adj (v ⟨i.val,by omega⟩) (v ⟨j.val,by omega⟩) ↔
      raw f ⟨i.val,by omega⟩ ⟨j.val,by omega⟩=true := by
    rw [core]
    fin_cases i <;> fin_cases j <;> simp [v,nxp,nxq,pq,G.adj_comm p x,G.adj_comm q x,G.adj_comm q p]
  have cl (j : Fin 3) (i : Fin 5) : G.Adj (v ⟨j.val,by omega⟩) (v (leaf i)) ↔
      raw f ⟨j.val,by omega⟩ (leaf i)=true := by
    rw [vl]
    have h := row _ (l i).2
    fin_cases j
    · change G.Adj x (l i).1 ↔ raw f 0 (leaf i)=true
      simp [(cross i).1,h.1]
    · change G.Adj p _ ↔ raw f 1 (leaf i)=true
      rw [(cross i).2.1]; exact decide_eq_true_iff.symm
    · change G.Adj q _ ↔ raw f 2 (leaf i)=true
      simpa [(cross i).2.2,f] using h.2
  have adj (i j) : G.Adj (v i) (v j) ↔ raw f i j=true := by
    rcases tags i with rfl|rfl|rfl|⟨a,rfl⟩ <;> rcases tags j with rfl|rfl|rfl|⟨b,rfl⟩
    · exact onCore 0 0
    · exact onCore 0 1
    · exact onCore 0 2
    · exact cl 0 b
    · exact onCore 1 0
    · exact onCore 1 1
    · exact onCore 1 2
    · exact cl 1 b
    · exact onCore 2 0
    · exact onCore 2 1
    · exact onCore 2 2
    · exact cl 2 b
    · rw [G.adj_comm,symm]; exact cl 0 a
    · rw [G.adj_comm,symm]; exact cl 1 a
    · rw [G.adj_comm,symm]; exact cl 2 a
    · rw [empty,vl,vl]; simp [ind _ (l a).2 _ (l b).2]
  have cert := atlas f
  cases eq : witness (key f) with
  | inl c =>
    rw [eq] at cert
    let paint (z : V) := if h : z∈F then c (e.symm ⟨z,h⟩) else false
    refine ⟨paint,fun a af b bf ab => ?_⟩
    let i := e.symm ⟨a,af⟩
    let j := e.symm ⟨b,bf⟩
    have ai : v i=a := congrArg Subtype.val (e.apply_symm_apply ⟨a,af⟩)
    have bj : v j=b := congrArg Subtype.val (e.apply_symm_apply ⟨b,bf⟩)
    simpa only [paint,dif_pos af,dif_pos bf] using
      (of_decide_eq_true cert) i j ((adj i j).mp (by rwa [ai,bj]))
  | inr w =>
    obtain ⟨m,t⟩ := w
    rw [eq] at cert
    obtain ⟨inj,iso⟩ := of_decide_eq_true cert
    let perm := Equiv.ofBijective t ⟨inj,Finite.surjective_of_injective inj⟩
    exact False.elim (exclude m ⟨perm.trans e,fun i j => by
      change G.Adj (v (t i)) (v (t j)) ↔ model m i j=true
      rw [iso]; exact adj ..⟩)

-- If one of the three complementary vertices sees both others, its
-- neighbours give one colour class. All other leaves can join the centre.
private theorem color_center (ht : G.CliqueFree 3) (F I : Finset V)
    (ind : Independent G I) {b x y : V} (ws : F\I={b,x,y})
    (bx : G.Adj b x) (by' : G.Adj b y) : TwoColors G F := by
  classical
  refine ⟨fun z => decide (G.Adj b z),?_⟩
  have split (z) (zf : z∈F) (no : ¬G.Adj b z) : z=b ∨ z∈I := by
    by_cases zi : z∈I
    · exact Or.inr zi
    have m : z∈({b,x,y}:Finset V) := ws ▸ mem_sdiff.mpr ⟨zf,zi⟩
    simp only [mem_insert,mem_singleton] at m
    rcases m with h|rfl|rfl
    · exact Or.inl h
    · exact False.elim (no bx)
    · exact False.elim (no by')
  intro i fi j fj ij h
  by_cases bi : G.Adj b i
  · have bj : G.Adj b j := by simpa [bi] using h.symm
    exact neighbor_independent G ht b i j ((G.mem_neighborFinset _ _).mpr bi)
      ((G.mem_neighborFinset _ _).mpr bj) ij
  · have bj : ¬G.Adj b j := by simpa [bi] using h.symm
    rcases split i fi bi with rfl|ii
    · exact bj ij
    rcases split j fj bj with rfl|jj
    · exact bi ij.symm
    · exact ind _ ii _ jj ij

/-- If any five of the eight residual vertices are independent, the
entire residual has a proper two-colouring. -/
theorem adjacent_sevens_eleven_independent_five_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=11 →
    ∀ I⊆F,I.card=5 → (∀ a∈I,∀ b∈I,¬G.Adj a b) →
      ∃ c : V → Bool,∀ a∈F,∀ b∈F,G.Adj a b → c a≠c b := by
  classical
  intro F size I sub five ind
  let W := F\I
  have fc : F.card=8 := (residual_edge_frame G sat.prop order cap uv du dv).1
  have wc : W.card=3 := by rw [card_sdiff_of_subset sub,fc,five]
  by_cases noedge : Independent G W
  · refine ⟨fun a => decide (a∈I),fun a af b bf ab eq => ?_⟩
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
  · exact color_center G sat.prop F I ind (b:=p) (x:=x) (y:=q)
      (by change W=_; rw [ws,insert_comm x p]) px pq
  by_cases qx : G.Adj q x
  · exact color_center G sat.prop F I ind (b:=q) (x:=x) (y:=p)
      (by change W=_; rw [ws]; ext; simp only [mem_insert,mem_singleton]; tauto) qx pq.symm
  have digits (i) : (mask G W i).card =
      (if G.Adj i x then 1 else 0)+(if G.Adj i p then 1 else 0)+(if G.Adj i q then 1 else 0) := by
    rw [show mask G W i=W.filter (G.Adj i) by ext; simp [mask,and_comm],card_filter,ws,
      sum_insert (show x∉({p,q}:Finset V) by simp [xp,xq]),sum_pair pq.ne]
    omega
  have noBoth (i) : ¬(G.Adj i p ∧ G.Adj i q) := fun h => neighbor_independent G sat.prop i p q
    ((G.mem_neighborFinset _ _).mpr h.1) ((G.mem_neighborFinset _ _).mpr h.2) pq
  have bound (i) : (mask G W i).card≤2 := by
    rw [digits]; have h := noBoth i
    split <;> split <;> split <;> simp_all
  have edges : (G.induce (W:Set V)).edgeFinset.card=1 := by
    have vol := FiveHighParts.induced_volume G W
    change (∑ i∈W,(mask G W i).card)=2*_ at vol
    rw [show (∑ i∈W,(mask G W i).card)=
        (mask G W x).card+(mask G W p).card+(mask G W q).card by
          conv_lhs => arg 1; rw [ws]
          rw [sum_insert (show x∉({p,q}:Finset V) by simp [xp,xq]),sum_pair pq.ne]; omega] at vol
    simp only [digits,G.loopless.irrefl,px,qx,pq,pq.symm,
      show ¬G.Adj x p from fun h => px h.symm,show ¬G.Adj x q from fun h => qx h.symm,
      if_false,if_true] at vol
    omega
  have count := (AttachmentCut.cover_count G F I sub ind).1
  change (G.induce (F:Set V)).edgeFinset.card=(G.induce (W:Set V)).edgeFinset.card+∑ i∈I,(mask G W i).card at count
  rw [size,edges] at count
  have all : ∀ i∈I,(mask G W i).card=2 := (sum_eq_sum_iff_of_le (fun i (_ : i∈I) => bound i)).mp
    (by rw [sum_const,five,Nat.nsmul_eq_mul]; omega)
  apply color_single_edge G F I sub five fc ind ws pq (fun h => px h.symm) (fun h => qx h.symm) _
    (adjacent_sevens_no_five_set_pentagons_86 G sat order mass cap uv du dv size)
  intro i im
  have cnt := all i im
  rw [digits] at cnt
  have h := noBoth i
  rw [G.adj_comm x i,G.adj_comm q i,G.adj_comm p i]
  split at cnt <;> split at cnt <;> split at cnt <;> simp_all

#print axioms adjacent_sevens_eleven_independent_five_86

/-- In a nonbipartite eleven-edge residual the independence number and
the maximum internal degree are both exactly four. -/
theorem adjacent_sevens_eleven_nonbipartite_four_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=11 →
    (¬∃ c : V → Bool,∀ a∈F,∀ b∈F,G.Adj a b → c a≠c b) →
    (∃ x∈F,(G.neighborFinset x∩F).card=4) ∧
    (∀ x,(G.neighborFinset x∩F).card≤4) ∧
    (∀ I⊆F,(∀ a∈I,∀ b∈I,¬G.Adj a b) → I.card≤4) := by
  classical
  intro F size bad
  have bound (I : Finset V) (sub : I⊆F) (free : Independent G I) : I.card≤4 := by
    by_contra! hi
    obtain ⟨J,ji,jc⟩ := exists_subset_card_eq (show 5≤I.card by omega)
    exact bad (adjacent_sevens_eleven_independent_five_86 G sat order mass cap uv du dv size J
      (ji.trans sub) jc (fun a ha b hb => free a (ji ha) b (ji hb)))
  have capF (x : V) : (G.neighborFinset x∩F).card≤4 :=
    bound _ inter_subset_right (fun a am b bm => neighbor_independent G sat.prop x a b
      (mem_inter.mp am).1 (mem_inter.mp bm).1)
  obtain ⟨x,xf,deg⟩ := ElevenCubic.adjacent_sevens_eleven_degree_four_86 G sat order mass cap uv du dv size
  exact ⟨⟨x,xf,le_antisymm (capF x) deg⟩,capF,bound⟩

#print axioms adjacent_sevens_eleven_nonbipartite_four_86
end ElevenFiveSet
end Erdos23AdjacentNine
