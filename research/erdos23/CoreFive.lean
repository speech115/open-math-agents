import SquareWide

/-! The two possible five-vertex cores of a four-edge residual with one isolate. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.CoreFive
open private mask mask_disjoint neighbor_independent Independent FiveHighParts.induced_volume from AdjacentNine
open private ResidualTree.vol ResidualTree.edgesAcross ResidualTree.across_count
  ResidualTree.cut_volume ResidualTree.parts from ResidualTree
open private SquareThree.alpha SquareThree.add_isolates from SquareThree
open private internal_sum independent_zero from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Vertex zero is isolated. The other five form either a path or a claw with
one subdivided edge. Vertices two and three are adjacent in both models. -/
def neighbors (fork : Bool) : Fin 6 → Finset (Fin 6) :=
  if fork then ![∅,{3,4,5},{3},{1,2},{1},{1}]
  else ![∅,{3,4},{3,5},{1,2},{1},{2}]

omit [Fintype V] in
private theorem arrange (R P Q : Finset V) (six : R.card=6) (z : V) (zr : z∈R)
    (iso : ∀ x∈R,¬G.Adj z x) (ip : Independent G P) (iq : Independent G Q)
    (p q c a b : V) (fork : Bool) (pp : P={p,q}) (qq : Q={c,a,b}) (join : P∪Q=R.erase z)
    (pc : G.Adj p c) (qc : G.Adj q c) (pa : G.Adj p a) (qa : ¬G.Adj q a)
    (last : if fork then G.Adj p b ∧ ¬G.Adj q b else ¬G.Adj p b ∧ G.Adj q b) :
    ∃ f : Fin 6 → V, Function.Injective f ∧ R=univ.image f ∧
      ∀ i j,G.Adj (f i) (f j) ↔ j∈neighbors fork i := by
  classical
  let f : Fin 6 → V := ![z,p,q,c,a,b]
  have labels : univ.image f={z,p,q,c,a,b} := by
    ext x
    simp only [mem_image,mem_univ,true_and,Fin.exists_fin_succ,Finset.mem_insert,Finset.mem_singleton]
    change (z=x ∨ p=x ∨ q=x ∨ c=x ∨ a=x ∨ b=x ∨ _) ↔ _
    simp [eq_comm]
  have cover : R=univ.image f := by
    rw [labels,←insert_erase zr,←join,pp,qq]
    ext; simp only [mem_insert,mem_union,mem_singleton]; tauto
  have inj : Function.Injective f := by
    have sz : (univ.image f).card=(univ : Finset (Fin 6)).card := by rw [←cover,six,card_univ,Fintype.card_fin]
    exact fun _ _ eq => (card_image_iff.mp sz) (mem_univ _) (mem_univ _) eq
  have zno (i : Fin 6) : ¬G.Adj z (f i) := iso _ (cover ▸ mem_image_of_mem f (mem_univ i))
  have pq := ip p (by simp [pp]) q (by simp [pp])
  have ca := iq c (by simp [qq]) a (by simp [qq])
  have cb := iq c (by simp [qq]) b (by simp [qq])
  have ab := iq a (by simp [qq]) b (by simp [qq])
  have rev {x y : V} (h : ¬G.Adj x y) : ¬G.Adj y x := fun e => h e.symm
  refine ⟨f,inj,cover,?_⟩
  intro i j
  cases fork <;> obtain ⟨pb,qb⟩ := last <;> fin_cases i <;> fin_cases j
  all_goals first
    | apply (iff_true_right (by decide)).mpr
    | apply (iff_false_right (by decide)).mpr
  all_goals first
    | assumption
    | apply Adj.symm; assumption
    | exact G.loopless.irrefl _
    | exact zno _
    | exact rev (zno _)
    | apply rev; assumption

private theorem label (R P Q : Finset V) (six : R.card=6) (z : V) (zr : z∈R)
    (iso : ∀ x∈R,¬G.Adj z x) (unique : ∀ x∈R,mask G R x=∅ → x=z)
    (join : P∪Q=R.erase z) (ip : Independent G P) (iq : Independent G Q)
    (pc : P.card=2) (qc : Q.card=3) (four : (ResidualTree.edgesAcross G P Q).card=4) :
    ∃ fork : Bool,∃ f : Fin 6 → V, Function.Injective f ∧ R=univ.image f ∧
      ∀ i j,G.Adj (f i) (f j) ↔ j∈neighbors fork i := by
  classical
  obtain ⟨p,q,pq,pp⟩ := card_eq_two.mp pc
  let U := mask G Q p
  let T := mask G Q q
  have entire : U∪T=Q := by
    apply Subset.antisymm (union_subset inter_subset_right inter_subset_right)
    intro x xm
    by_contra no
    have h := notMem_union.mp no
    have xs := mem_erase.mp (join ▸ mem_union_right P xm : x∈R.erase z)
    apply xs.1 (unique x xs.2 (eq_empty_iff_forall_notMem.mpr ?_))
    intro y ym
    have xy := (G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1
    by_cases yz : y=z
    · exact iso x xs.2 (yz ▸ xy.symm)
    have ys : y∈P∪Q := join ▸ mem_erase.mpr ⟨yz,(mem_inter.mp ym).2⟩
    rcases mem_union.mp ys with yp|yq
    · rw [pp] at yp
      rcases mem_insert.mp yp with e|e
      · exact h.1 (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (e ▸ xy.symm),xm⟩)
      · exact h.2 (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (mem_singleton.mp e ▸ xy.symm),xm⟩)
    · exact iq x xm y yq xy
  have count := ResidualTree.across_count G P Q
  rw [four,pp,sum_pair pq] at count
  change 4=U.card+T.card at count
  have h := card_union_add_card_inter U T
  rw [entire,qc] at h
  obtain ⟨c,cc⟩ := card_eq_one.mp (show (U∩T).card=1 by omega)
  have cm := mem_inter.mp (show c∈U∩T from cc ▸ mem_singleton_self _)
  have cq := (mem_inter.mp cm.1).2
  obtain ⟨a,b,_,rem⟩ := card_eq_two.mp (show (Q.erase c).card=2 by rw [card_erase_of_mem cq,qc])
  have aq := mem_erase.mp (show a∈Q.erase c from rem ▸ mem_insert_self _ _)
  have bq := mem_erase.mp (show b∈Q.erase c from rem ▸ mem_insert_of_mem (mem_singleton_self _))
  have qq : Q={c,a,b} := by rw [←rem,insert_erase cq]
  have side (x) (xm : x∈Q) (xc : x≠c) :
      (G.Adj p x ∧ ¬G.Adj q x) ∨ (G.Adj q x ∧ ¬G.Adj p x) := by
    have ne : x∉U∩T := fun m => xc (mem_singleton.mp (cc ▸ m))
    rcases mem_union.mp (entire ▸ xm : x∈U∪T) with m|m
    · exact Or.inl ⟨(G.mem_neighborFinset _ _).mp (mem_inter.mp m).1,fun e => ne
        (mem_inter.mpr ⟨m,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,xm⟩⟩)⟩
    · exact Or.inr ⟨(G.mem_neighborFinset _ _).mp (mem_inter.mp m).1,fun e => ne
        (mem_inter.mpr ⟨mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,xm⟩,m⟩)⟩
  have cp := (G.mem_neighborFinset _ _).mp (mem_inter.mp cm.1).1
  have cr := (G.mem_neighborFinset _ _).mp (mem_inter.mp cm.2).1
  have swapped : P={q,p} := pp.trans (pair_comm ..)
  rcases side a aq.2 aq.1 with ha|ha <;> rcases side b bq.2 bq.1 with hb|hb
  · exact ⟨true,arrange G R P Q six z zr iso ip iq p q c a b true pp qq join cp cr ha.1 ha.2 hb⟩
  · exact ⟨false,arrange G R P Q six z zr iso ip iq p q c a b false pp qq join cp cr ha.1 ha.2 ⟨hb.2,hb.1⟩⟩
  · exact ⟨false,arrange G R P Q six z zr iso ip iq q p c a b false swapped qq join cr cp ha.1 ha.2 ⟨hb.2,hb.1⟩⟩
  · exact ⟨true,arrange G R P Q six z zr iso ip iq q p c a b true swapped qq join cr cp ha.1 ha.2 hb⟩

/-- Every surviving four-edge residual has a labelled path or subdivided claw and an isolate. -/
theorem path_or_fork (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=4 → (¬∃ c : V → Bool,lossOn G univ c≤34) →
    ∃ fork : Bool,∃ f : Fin 6 → V, Function.Injective f ∧ R=univ.image f ∧
      ∀ i j,G.Adj (f i) (f j) ↔ j∈neighbors fork i := by
  classical
  intro R six four bad
  obtain ⟨_,⟨z,⟨zr,iz⟩,unique⟩,_⟩ := (SquareWide.four_edges_unique_isolate G sat order mass cap uv six bad).resolve_left
    (by change ¬(G.induce (R:Set V)).edgeFinset.card≤3; omega)
  have iso (x) (xr : x∈R) : ¬G.Adj z x := fun e => notMem_empty x
    (iz ▸ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,xr⟩ : x∈G.neighborFinset z∩R))
  let S := R.erase z
  have sep : Disjoint S ({z} : Finset V) := Finset.disjoint_left.mpr fun w m h => (mem_erase.mp m).1 (mem_singleton.mp h)
  have combined : S∪{z}=R := by simpa only [union_singleton,S] using insert_erase zr
  have sum := ResidualTree.cut_volume G S {z} sep (fun x xm y ym e =>
    iso x (mem_erase.mp xm).2 ((mem_singleton.mp ym) ▸ e.symm))
  have vz : ResidualTree.vol G {z}=0 := independent_zero G {z} (by
    intro x xm y ym; rw [mem_singleton.mp xm,mem_singleton.mp ym]; exact G.loopless.irrefl _)
  have total := FiveHighParts.induced_volume G R
  rw [four] at total
  rw [combined,vz,add_zero] at sum
  change ResidualTree.vol G R=8 at total
  obtain ⟨g,proper⟩ := (FiveFringe.sparse_bipartite_necessary G sat order mass.ge cap uv six bad).2
  obtain ⟨P,Q,j,d,ip,iq,eq⟩ := ResidualTree.parts G S g
    (fun x xm y ym => proper x (mem_erase.mp xm).2 y (mem_erase.mp ym).2)
  have dim := card_union_of_disjoint d
  rw [j,show S.card=5 by dsimp only [S]; rw [card_erase_of_mem zr,six]] at dim
  have ef : (ResidualTree.edgesAcross G P Q).card=4 := by omega
  have small := SquareThree.alpha G sat order mass cap uv bad six four
  have bound (I : Finset V) (si : I⊆S) (ind : Independent G I) : I.card≤3 := by
    have h := SquareThree.add_isolates G R I {z} small (si.trans (erase_subset ..)) (singleton_subset_iff.mpr zr) ind
      ((Finset.disjoint_left.mpr fun x xm xi => (mem_erase.mp (si xm)).1 (mem_singleton.mp xi)).symm)
      (fun x xm r rr => mem_singleton.mp xm ▸ iso r rr)
    rw [card_singleton] at h; omega
  have hp := bound P (j ▸ subset_union_left) ip
  have hq := bound Q (j ▸ subset_union_right) iq
  have uniq := fun x (xr : x∈R) (i : mask G R x=∅) => unique x ⟨xr,i⟩
  rcases (show (P.card=2 ∧ Q.card=3) ∨ (Q.card=2 ∧ P.card=3) by omega) with h|h
  · exact label G R P Q six z zr iso uniq j ip iq h.1 h.2 ef
  · have rev : (ResidualTree.edgesAcross G Q P).card=(ResidualTree.edgesAcross G P Q).card := by
      rw [ResidualTree.across_count,ResidualTree.across_count,internal_sum G Q P]
    exact label G R Q P six z zr iso uniq ((union_comm ..).trans j) iq ip h.1 h.2 (rev.trans ef)

#print axioms path_or_fork

open private FourBlocks.rows FourBlocks.frame FourBlocks.vertex from FourBlocks
open private DenseThirteen.holes from Thirteen
open private SixIsolateCut.rect from SixIsolateCut
open Broom (Counts)

private theorem area_test : ∀ D ∈ [3,4],∀ p∈FourBlocks.rows D 1,∀ q∈FourBlocks.rows D 2,
    p.a*p.b+q.a*q.b+D≤22 → 1≤p.d+q.d := by decide

private theorem isolate_test : ∀ p∈FourBlocks.rows 4 0,0<p.d → p.d<4 →
    p.d=2 ∧ p.a=3 ∧ p.b=3 := by decide

/-- At residual deficit three or four, the two endpoints of every residual
edge of degrees one and two cannot both have full ambient degree. -/
theorem leaf_edge_deficit (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let R := (A∪B)ᶜ
    let D := ∑ i∈R,(8-G.degree i)
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=4 → (¬∃ c : V → Bool,lossOn G univ c≤34) →
    3≤D → ∀ p∈R,∀ q∈R,G.Adj p q → (G.neighborFinset p∩R).card=1 → (G.neighborFinset q∩R).card=2 →
      1≤(8-G.degree p)+(8-G.degree q) := by
  classical
  intro A B R D six four bad hi p pr q qr pq leaf two
  obtain ⟨holes,rows⟩ := FourBlocks.frame G sat order mass.ge cap uv six four bad
  have sm := sum_le_sum_of_subset (f:=fun i => 8-G.degree i) (subset_univ R)
  have total := sum_congr (s₁:=(univ : Finset V)) rfl fun i _ => Nat.sub_add_cancel (cap i)
  rw [sum_add_distrib,G.sum_degrees_eq_twice_card_edges,mass,sum_const,card_univ,order,Nat.nsmul_eq_mul] at total
  change D≤_ at sm
  let box (x : V) := mask G A x ×ˢ mask G B x
  have h := card_le_card (union_subset (SixIsolateCut.rect G sat.prop A B p) (SixIsolateCut.rect G sat.prop A B q))
  change (box p∪box q).card≤(DenseThirteen.holes G A B).card at h
  have dis : Disjoint (box p) (box q) := Finset.disjoint_left.mpr fun _ hx hy =>
    Finset.disjoint_left.mp (mask_disjoint G sat.prop A pq) (mem_product.mp hx).1 (mem_product.mp hy).1
  rw [card_union_of_disjoint dis] at h
  simp only [box,card_product] at h
  let r := FourBlocks.vertex G A B
  change (r p).a*(r p).b+(r q).a*(r q).b≤_ at h
  change (DenseThirteen.holes G A B).card+D≤22 at holes
  have rp := rows p pr
  have rq := rows q qr
  change r p∈FourBlocks.rows D (G.neighborFinset p∩R).card at rp
  change r q∈FourBlocks.rows D (G.neighborFinset q∩R).card at rq
  rw [leaf] at rp
  rw [two] at rq
  exact area_test D (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)
    (r p) rp (r q) rq (by omega)

#print axioms leaf_edge_deficit

/-- At deficit four the unique isolate must have ambient degree six,
with three neighbours on each root side. -/
theorem isolate_degree_six (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let R := (A∪B)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=4 → (∑ i∈R,(8-G.degree i))=4 →
    (¬∃ c : V → Bool,lossOn G univ c≤34) → ∀ z∈R,G.neighborFinset z∩R=∅ →
    G.degree z=6 ∧ (G.neighborFinset z∩A).card=3 ∧ (G.neighborFinset z∩B).card=3 := by
  classical
  intro A B R six four deficit bad z zr iz
  let d (i : V) := 8-G.degree i
  have total := sum_congr (s₁:=(univ : Finset V)) rfl fun i _ => Nat.sub_add_cancel (cap i)
  rw [sum_add_distrib,G.sum_degrees_eq_twice_card_edges,mass,sum_const,card_univ,order,Nat.nsmul_eq_mul] at total
  have dz : 0<d z := by
    by_contra! zero
    have degree : G.degree z=8 := by dsimp only [d] at zero; have := cap z; omega
    obtain ⟨x,xn,low⟩ := SquareIsolates.deficient_neighbour_of_isolate G sat order mass cap uv six four bad z zr iz degree
    have xr : x∉R := fun xm => notMem_empty x (iz ▸ (mem_inter.mpr ⟨xn,xm⟩ : x∈G.neighborFinset z∩R))
    have le := sum_le_sum_of_subset (f:=d) (subset_univ (insert x R))
    rw [sum_insert xr] at le
    dsimp only [d] at le; omega
  obtain ⟨fork,f,inj,cover,shape⟩ := path_or_fork G sat order mass cap uv six four bad
  change R=univ.image f at cover
  have inside (i : Fin 6) : f i∈R := cover ▸ mem_image_of_mem f (mem_univ i)
  have count (i : Fin 6) : (G.neighborFinset (f i)∩R).card=(neighbors fork i).card := by
    have eq : G.neighborFinset (f i)∩R=(neighbors fork i).image f := by
      ext y
      constructor
      · intro m
        obtain ⟨j,_,rfl⟩ := mem_image.mp (cover ▸ (mem_inter.mp m).2)
        exact mem_image_of_mem f ((shape i j).mp ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1))
      · intro m
        obtain ⟨j,jm,rfl⟩ := mem_image.mp m
        exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((shape i j).mpr jm),inside j⟩
    rw [eq,card_image_of_injective _ inj]
  have edge : ∃ p∈R,∃ q∈R,G.Adj p q ∧ (G.neighborFinset p∩R).card=1 ∧ (G.neighborFinset q∩R).card=2 := by
    cases fork
    · exact ⟨f 4,inside _,f 1,inside _,(shape 4 1).mpr (by decide),(count 4).trans (by decide),(count 1).trans (by decide)⟩
    · exact ⟨f 2,inside _,f 3,inside _,(shape 2 3).mpr (by decide),(count 2).trans (by decide),(count 3).trans (by decide)⟩
  obtain ⟨p,pr,q,qr,pq,kp,kq⟩ := edge
  have pay := leaf_edge_deficit G sat order mass cap uv six four bad (by change 3≤∑ i∈R,(8-G.degree i); omega) p pr q qr pq kp kq
  have pz : z≠p := fun eq => by subst p; rw [iz,card_empty] at kp; contradiction
  have qz : z≠q := fun eq => by subst q; rw [iz,card_empty] at kq; contradiction
  have lim := sum_le_sum_of_subset (f:=d) (insert_subset zr (insert_subset pr (singleton_subset_iff.mpr qr)))
  rw [sum_insert (show z∉({p,q}:Finset V) by simp [pz,qz]),sum_pair pq.ne] at lim
  dsimp only [d] at lim
  have row := (FourBlocks.frame G sat order mass.ge cap uv six four bad).2 z zr
  change FourBlocks.vertex G A B z∈FourBlocks.rows (∑ i∈R,(8-G.degree i)) (G.neighborFinset z∩R).card at row
  rw [iz,card_empty,deficit] at row
  obtain ⟨d2,a,b⟩ := isolate_test _ row dz (by change 8-G.degree z<4; omega)
  change 8-G.degree z=2 at d2
  exact ⟨by omega,a,b⟩

#print axioms isolate_degree_six
open private HubStar.touches from HubStar
open private SixCycleCut.nonedge_common from SixCycleCut
open private Broom.tint_lower from Broom
open private mono from AdjacentNine

omit [Fintype V] in
private theorem rectangle (U T P Q P' Q' : Finset V) (un : U.Nonempty) (tn : T.Nonempty)
    (left : Disjoint P P') (right : Disjoint Q Q') (sub : U ×ˢ T⊆(P ×ˢ Q)∪(P' ×ˢ Q')) :
    (U⊆P ∧ T⊆Q) ∨ (U⊆P' ∧ T⊆Q') := by
  obtain ⟨u,um⟩ := un
  obtain ⟨v,vm⟩ := tn
  have each (x) (xm : x∈U) (y) (ym : y∈T) : (x∈P ∧ y∈Q) ∨ (x∈P' ∧ y∈Q') :=
    (mem_union.mp (sub (mem_product.mpr ⟨xm,ym⟩ : (x,y)∈U ×ˢ T))).imp mem_product.mp mem_product.mp
  rcases each u um v vm with h|h
  · exact Or.inl ⟨fun x xm => ((each x xm v vm).resolve_right (fun n => Finset.disjoint_left.mp right h.2 n.2)).1,
      fun y ym => ((each u um y ym).resolve_right (fun n => Finset.disjoint_left.mp left h.1 n.1)).2⟩
  · exact Or.inr ⟨fun x xm => ((each x xm v vm).resolve_left (fun n => Finset.disjoint_left.mp right n.2 h.2)).1,
      fun y ym => ((each u um y ym).resolve_left (fun n => Finset.disjoint_left.mp left n.1 h.1)).2⟩

private theorem extra_hole (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    {u v : V} (uv : G.Adj u v) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let R := (A∪B)ᶜ
    let box (x : V) := mask G A x ×ˢ mask G B x
    ∀ z∈R,mask G R z=∅ → ∀ p∈R,∀ q∈R,G.Adj p q →
      (box p).card+(box q).card<(DenseThirteen.holes G A B).card := by
  classical
  intro A B R box z zr iso p pr q qr pq
  let H := DenseThirteen.holes G A B
  have left := mask_disjoint G sat.prop A pq
  have right := mask_disjoint G sat.prop B pq
  have dis : Disjoint (box p) (box q) := Finset.disjoint_left.mpr fun _ hx hy =>
    Finset.disjoint_left.mp left (mem_product.mp hx).1 (mem_product.mp hy).1
  rw [←card_union_of_disjoint dis]
  apply card_lt_card
  refine ssubset_of_subset_of_ne (union_subset (SixIsolateCut.rect G sat.prop A B p) (SixIsolateCut.rect G sat.prop A B q)) ?_
  intro eq
  have un := card_pos.mp (HubStar.touches G sat uv zr)
  have rev : z∈(B∪A)ᶜ := by rwa [union_comm]
  have tn := card_pos.mp (HubStar.touches G sat uv.symm rev)
  have inc : box z⊆box p∪box q := eq.symm ▸ SixIsolateCut.rect G sat.prop A B z
  have apart (x) (xr : x∈R) : ¬G.Adj z x := fun e => notMem_empty x
    (iso ▸ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,xr⟩ : x∈mask G R z))
  have no (i j : V) (ir : i∈R) (jr : j∈R) (ij : G.Adj i j)
      (a : mask G A z⊆mask G A i) (b : mask G B z⊆mask G B i) : False := by
    have zj : z≠j := fun e => apart i ir (e ▸ ij.symm)
    obtain ⟨x,zx,jx⟩ := SixCycleCut.nonedge_common G sat zj (apart j jr)
    have xz := (G.mem_neighborFinset _ _).mpr zx
    have xw : x∈A∪B := by
      by_contra n
      exact apart x (mem_compl.mpr n) zx
    have ix : G.Adj i x := by
      rcases mem_union.mp xw with xa|xb
      · exact (G.mem_neighborFinset _ _).mp (mem_inter.mp (a (mem_inter.mpr ⟨xz,xa⟩))).1
      · exact (G.mem_neighborFinset _ _).mp (mem_inter.mp (b (mem_inter.mpr ⟨xz,xb⟩))).1
    exact neighbor_independent G sat.prop x i j ((G.mem_neighborFinset _ _).mpr ix.symm) ((G.mem_neighborFinset _ _).mpr jx.symm) ij
  rcases rectangle (mask G A z) (mask G B z) _ _ _ _ un tn left right inc with h|h
  · exact no p q pr qr pq h.1 h.2
  · exact no q p qr pr pq.symm h.1 h.2

private def degrees (fork : Bool) : Fin 6 → ℕ :=
  if fork then ![0,3,1,2,1,1] else ![0,2,2,2,1,1]

private def tests (fork : Bool) : List (ℕ × ℕ) :=
  if fork then [(6,0),(56,0),(10,2),(52,2)] else [(6,0),(24,2),(20,2),(34,2)]

open private FiveTrees.total FiveTrees.total_sum FiveTrees.paint from FiveTrees

private theorem internal_cost : ∀ fork : Bool,∀ p∈tests fork,
    (∑ i,∑ j,if j∈neighbors fork i ∧ FiveTrees.paint p.1 i=FiveTrees.paint p.1 j then 1 else 0)=p.2 := by decide

private def compatible (p q : Counts) : Bool :=
  decide (p.a+q.a≤7 ∧ p.b+q.b≤7 ∧ p.a*p.b+q.a*q.b≤17)

private def expensive (fork : Bool) (r : Fin 6 → Counts) : Bool :=
  (tests fork).all fun p => decide (34<p.2+2*FiveTrees.total
    (fun i => if FiveTrees.paint p.1 i then (r i).a else (r i).b))

-- The isolate has row (3,3,2), leaving two deficit units on the tree.
-- Test an edge as soon as both of its rows have been chosen.
private def scan (fork : Bool) : Bool :=
  (FourBlocks.rows 4 (degrees fork 1)).any fun p =>
  (FourBlocks.rows 4 (degrees fork 3)).any fun c =>
  p.d+c.d≤2 && compatible p c && (
  (FourBlocks.rows 4 (degrees fork 2)).any fun q =>
  p.d+c.d+q.d≤2 && compatible q c && (
  (FourBlocks.rows 4 (degrees fork 4)).any fun a =>
  p.d+c.d+q.d+a.d≤2 && compatible p a && (
  (FourBlocks.rows 4 (degrees fork 5)).any fun b =>
  p.d+c.d+q.d+a.d+b.d=2 && compatible (if fork then p else q) b &&
    expensive fork ![⟨3,3,2⟩,p,q,c,a,b])))

private theorem scan_empty : ∀ fork : Bool,scan fork=false := by
  intro fork; cases fork <;> decide +kernel

private theorem eliminates (fork : Bool) (r : Fin 6 → Counts) (z : r 0=⟨3,3,2⟩)
    (row : ∀ i,r i∈FourBlocks.rows 4 (degrees fork i))
    (pay : (r 1).d+(r 3).d+(r 2).d+(r 4).d+(r 5).d=2)
    (fit : ∀ i j,j∈neighbors fork i → compatible (r i) (r j)=true)
    (high : expensive fork r=true) : False := by
  have e1 := fit 1 3 (by cases fork <;> decide)
  have e2 := fit 2 3 (by cases fork <;> decide)
  have e3 := fit 1 4 (by cases fork <;> decide)
  have e4 : compatible (if fork then r 1 else r 2) (r 5)=true := by
    cases fork
    · exact fit 2 5 (by decide)
    · exact fit 1 5 (by decide)
  have re : ![⟨3,3,2⟩,r 1,r 2,r 3,r 4,r 5]=r := by
    funext i; fin_cases i <;> first | exact z.symm | rfl
  have hit : scan fork=true := by
    unfold scan
    apply List.any_eq_true.mpr ⟨r 1,row 1,?_⟩
    apply List.any_eq_true.mpr ⟨r 3,row 3,?_⟩
    apply Bool.and_eq_true_iff.mpr ⟨by simp [e1]; omega,?_⟩
    apply List.any_eq_true.mpr ⟨r 2,row 2,?_⟩
    apply Bool.and_eq_true_iff.mpr ⟨by simp [e2]; omega,?_⟩
    apply List.any_eq_true.mpr ⟨r 4,row 4,?_⟩
    apply Bool.and_eq_true_iff.mpr ⟨by simp [e3]; omega,?_⟩
    apply List.any_eq_true.mpr ⟨r 5,row 5,?_⟩
    simp only [pay,decide_true,e4,Bool.and_self,re,high]
  rw [scan_empty] at hit
  contradiction

/-- Spending all four ambient degree deficits on a six-vertex residual
spanning four edges guarantees a cut losing at most seventeen edges. -/
theorem four_deficit_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let R := (A∪B)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=4 → (∑ i∈R,(8-G.degree i))=4 →
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro A B R six four deficit
  by_contra bad
  obtain ⟨fork,f,inj,cover,shape⟩ := path_or_fork G sat order mass cap uv six four bad
  change R=univ.image f at cover
  let r (i : Fin 6) := FourBlocks.vertex G A B (f i)
  have pull (F : V → ℕ) : (∑ x∈R,F x)=∑ i,F (f i) := by rw [cover,sum_image fun _ _ _ _ eq => inj eq]
  have inside (i : Fin 6) : f i∈R := cover ▸ mem_image_of_mem f (mem_univ i)
  have count (i : Fin 6) : (G.neighborFinset (f i)∩R).card=(neighbors fork i).card := by
    have eq : G.neighborFinset (f i)∩R=(neighbors fork i).image f := by
      ext y
      constructor
      · intro m
        obtain ⟨j,_,rfl⟩ := mem_image.mp (cover ▸ (mem_inter.mp m).2)
        exact mem_image_of_mem f ((shape i j).mp ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1))
      · intro m
        obtain ⟨j,jm,rfl⟩ := mem_image.mp m
        exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((shape i j).mpr jm),inside j⟩
    rw [eq,card_image_of_injective _ inj]

  have iso : G.neighborFinset (f 0)∩R=∅ := card_eq_zero.mp ((count 0).trans (by cases fork <;> decide))
  obtain ⟨dz,la,lb⟩ := isolate_degree_six G sat order mass cap uv six four deficit bad (f 0) (inside _) iso
  have z : r 0=⟨3,3,2⟩ := by
    change Counts.mk (G.neighborFinset (f 0)∩A).card (G.neighborFinset (f 0)∩B).card (8-G.degree (f 0))=_
    rw [la,lb,dz]
  obtain ⟨holes,rows⟩ := FourBlocks.frame G sat order mass.ge cap uv six four bad
  have row (i) : r i∈FourBlocks.rows 4 (degrees fork i) := by
    have h := rows (f i) (inside _)
    change r i∈FourBlocks.rows (∑ x∈R,(8-G.degree x)) (G.neighborFinset (f i)∩R).card at h
    rwa [deficit,count,(by decide : ∀ b : Bool,∀ j,(neighbors b j).card=degrees b j) fork i] at h
  have pay : (r 1).d+(r 3).d+(r 2).d+(r 4).d+(r 5).d=2 := by
    have h := pull (fun x => 8-G.degree x)
    rw [deficit] at h
    change 4=∑ i,(r i).d at h
    rw [←FiveTrees.total_sum] at h
    dsimp only [FiveTrees.total] at h; rw [z] at h; change 4=2+_ at h; omega
  have fit (i j : Fin 6) (m : j∈neighbors fork i) : compatible (r i) (r j)=true := by
    have e := (shape i j).mpr m
    have side (K : Finset V) (w : V) (wm : w∈K) (kc : K.card≤8) (no : ∀ l : Fin 6,¬G.Adj (f l) w) :
        (mask G K (f i)).card+(mask G K (f j)).card≤7 := by
      have inc (l) : mask G K (f l)⊆K.erase w := fun t h =>
        mem_erase.mpr ⟨fun eq => no l (eq ▸ (G.mem_neighborFinset _ _).mp (mem_inter.mp h).1),(mem_inter.mp h).2⟩
      have h := card_le_card (union_subset (inc i) (inc j))
      rw [card_union_of_disjoint (mask_disjoint G sat.prop K e),card_erase_of_mem wm] at h; omega

    have noA (l : Fin 6) (h : G.Adj (f l) v) := (mem_compl.mp (inside l)) (mem_union_right A ((G.mem_neighborFinset _ _).mpr h.symm))
    have noB (l : Fin 6) (h : G.Adj (f l) u) := (mem_compl.mp (inside l)) (mem_union_left B ((G.mem_neighborFinset _ _).mpr h.symm))
    have a := side A v ((G.mem_neighborFinset _ _).mpr uv) (by simpa [A] using cap u) noA
    have b := side B u ((G.mem_neighborFinset _ _).mpr uv.symm) (by simpa [B] using cap v) noB
    have strict := extra_hole G sat uv (f 0) (inside _) iso (f i) (inside _) (f j) (inside _) e
    simp only [card_product] at strict
    change (r i).a*(r i).b+(r j).a*(r j).b<(DenseThirteen.holes G A B).card at strict
    change (DenseThirteen.holes G A B).card+(∑ x∈R,(8-G.degree x))≤22 at holes
    rw [deficit] at holes
    exact decide_eq_true ⟨a,b,by omega⟩
  apply eliminates fork r z row pay fit
  apply List.all_eq_true.mpr
  intro p hp
  apply decide_eq_true
  let g (x : V) := decide (x∈(univ.filter fun i => FiveTrees.paint p.1 i=true).image f)
  have gf (i : Fin 6) : g (f i)=FiveTrees.paint p.1 i := by simp [g,inj.eq_iff]
  have loss : lossOn G R g=p.2 := by
    unfold lossOn mono
    rw [pull]
    simp_rw [pull,gf,shape]
    exact internal_cost fork p hp
  have lo := Broom.tint_lower G sat.prop uv bad g
  change 34<lossOn G R g+2*(∑ x∈R,if g x then _ else _) at lo
  rw [loss,pull] at lo
  simpa only [gf,FiveTrees.total_sum,r,FourBlocks.vertex,A,B] using lo

#print axioms four_deficit_cut
/-- In any remaining four-edge case the sum of the six ambient degree deficits
is at most three. -/
theorem four_edges_deficit_at_most_three (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=4 → (¬∃ c : V → Bool,lossOn G univ c≤34) →
    (∑ x∈R,(8-G.degree x))≤3 := by
  intro R six four bad
  have total := sum_congr (s₁:=(univ : Finset V)) rfl fun i _ => Nat.sub_add_cancel (cap i)
  rw [sum_add_distrib,G.sum_degrees_eq_twice_card_edges,mass,sum_const,card_univ,order,Nat.nsmul_eq_mul] at total
  have le := sum_le_sum_of_subset (f:=fun i => 8-G.degree i) (subset_univ R)
  have bound : (∑ i∈R,(8-G.degree i))≤4 := le.trans (by omega)
  exact Nat.le_of_lt_succ (lt_of_le_of_ne bound (fun h => bad (four_deficit_cut G sat order mass cap uv six four h)))

#print axioms four_edges_deficit_at_most_three
end Erdos23AdjacentNine.CoreFive
