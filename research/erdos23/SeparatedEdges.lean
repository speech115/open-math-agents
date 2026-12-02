import MatchingSides

/-! Two disjoint residual edges in a maximal triangle-free graph.
Maximality supplies witnesses across all four pairs of endpoints. -/
open Finset SimpleGraph
namespace Erdos23AdjacentNine.SeparatedEdges

private abbrev Row := ℕ × ℕ
private def area (x : Row) := x.1*x.2
private def deficit (x : Row) := 7-(x.1+x.2)
private def price (p q : Row) := min (p.1+q.2) (p.2+q.1)
private def saved (p q x : Row) :=
  min (area x-min x.1 x.2) (min (x.1*max p.2 q.2) (x.2*max p.1 q.1))

-- The union of two disjoint rectangles leaves at least one row or one
-- column's worth of cells uncovered in any rectangle meeting both pairs
-- of endpoint neighbourhoods (possibly on different sides).
private theorem dot_bound (a b i j k l : ℕ) (left : i+j≤a) (right : k+l≤b)
    (hitP : 0 < i+k) (hitQ : 0 < j+l) :
    i*k+j*l+min a b≤a*b := by
  by_cases hk : k=0
  · subst k
    have h' := Nat.mul_le_mul_right b (show j+1≤a by omega)
    have h'' := Nat.mul_le_mul_left j (show l≤b by omega)
    rw [Nat.add_mul,one_mul] at h'
    omega
  by_cases hl : l=0
  · subst l
    have h := Nat.mul_le_mul_right b (show i+1≤a by omega)
    have h' := Nat.mul_le_mul_left i (show k≤b by omega)
    rw [Nat.add_mul,one_mul] at h
    omega
  have gap : i*k+j*l≤a*(b-1) := calc
    _ ≤ i*(b-1)+j*(b-1) := Nat.add_le_add (Nat.mul_le_mul_left i (by omega)) (Nat.mul_le_mul_left j (by omega))
    _ = (i+j)*(b-1) := (Nat.add_mul ..).symm
    _ ≤ a*(b-1) := Nat.mul_le_mul_right _ left
  have e : (b-1)+1=b := by omega
  have eq := congrArg (fun n => a*n) e
  simp only [Nat.mul_add,mul_one] at eq
  omega

private def rows : List Row := do
  let a ← List.range 7
  let b ← List.range 7
  guard (0<a ∧ 0<b ∧ a+b≤7)
  pure (a,b)

private def fits (p q : Row) : Prop :=
  p.1+q.1≤7 ∧ p.2+q.2≤7 ∧ deficit p+deficit q≤4 ∧ area p+area q+deficit p+deficit q≤24
private instance (p q : Row) : Decidable (fits p q) := by unfold fits; infer_instance

private def pairs := rows.flatMap fun p => (rows.filter (fits p)).map fun q => (p,q)

private theorem pair_mem {p q : Row}
    (hp : 0<p.1 ∧ 0<p.2 ∧ p.1+p.2≤7) (hq : 0<q.1 ∧ 0<q.2 ∧ q.1+q.2≤7)
    (fit : fits p q) : (p,q)∈pairs := by
  have mem (x : Row) (h : 0<x.1 ∧ 0<x.2 ∧ x.1+x.2≤7) : x∈rows := by
    obtain ⟨a,b⟩ := x
    change 0<a ∧ 0<b ∧ a+b≤7 at h
    unfold rows
    apply List.mem_flatMap.mpr ⟨a,List.mem_range.mpr (by omega),?_⟩
    apply List.mem_flatMap.mpr ⟨b,List.mem_range.mpr (by omega),?_⟩
    simp [h]
  exact List.mem_flatMap.mpr ⟨p,mem p hp,List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨mem q hq,by simpa using fit⟩,rfl⟩⟩

private def compatible (p q x y : Row) : Bool :=
  let D := deficit p+deficit q+deficit x+deficit y
  let sum := area p+area q+area x+area y+D
  decide (price p q+price x y≤8) ||
    !(decide (D≤4 ∧ sum≤24+saved p q x+saved p q y ∧ sum≤24+saved x y p+saved x y q))

private def audit (i : ℕ) := (pairs.filter (fun z => z.1.1=i)).all fun z =>
  pairs.all fun w => compatible z.1 z.2 w.1 w.2

private theorem checked : ∀ i : Fin 7,audit i.val=true := by
  intro i
  fin_cases i <;> decide +kernel

open scoped Classical
open private mask mask_add mask_disjoint FiveHighParts.induced_volume from AdjacentNine
open private SixIsolateCut.rect SixIsolateCut.holes_sum from SixIsolateCut
open private DenseThirteen.holes from Thirteen
open private SixCycleCut.nonedge_common from SixCycleCut
open private HubStar.root_sizes HubStar.touches from HubStar
open private Broom.pieces from Broom
open private PathDeficit.extend from PathDeficit
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private noncomputable def row (A B : Finset V) (i : V) : Row :=
  ((mask G A i).card,(mask G B i).card)

-- Bound the overlap of the union for one edge with the union for the
-- other. Applying the same inequality in reverse gives a second bound.
private theorem geometry (ht : G.CliqueFree 3) (A B : Finset V) {p q x y : V}
    (pq : G.Adj p q) (xy : G.Adj x y) :
    let L := mask G A
    let T := mask G B
    let r := row G A B
    (∀ w,w=x ∨ w=y → ∀ z,z=p ∨ z=q → 0<(L w∩L z).card+(T w∩T z).card) →
    area (r p)+area (r q)+area (r x)+area (r y)≤(DenseThirteen.holes G A B).card+
      saved (r p) (r q) (r x)+saved (r p) (r q) (r y) := by
  classical
  intro L T r touch
  let box (z : V) := L z ×ˢ T z
  let E := box p∪box q
  have cost (w) : (box w).card=area (r w) := card_product ..
  have dpq : Disjoint (box p) (box q) := disjoint_product.mpr (.inl (mask_disjoint G ht A pq))
  have dxy : Disjoint (box x) (box y) := disjoint_product.mpr (.inl (mask_disjoint G ht A xy))
  have base : E.card=area (r p)+area (r q) := by rw [show E=box p∪box q from rfl,card_union_of_disjoint dpq,cost,cost]
  have overlap (w : V) (wm : w=x ∨ w=y) : (box w∩E).card≤saved (r p) (r q) (r w) := by
    let i := (L w∩L p).card
    let j := (L w∩L q).card
    let k := (T w∩T p).card
    let l := (T w∩T q).card
    have left : i+j≤(L w).card := by
      simpa only [i,j,inter_comm (L w)] using Broom.pieces (J:=L w) (mask_disjoint G ht A pq)
    have right : k+l≤(T w).card := by
      simpa only [k,l,inter_comm (T w)] using Broom.pieces (J:=T w) (mask_disjoint G ht B pq)
    have hit := dot_bound _ _ i j k l left right (touch w wm p (Or.inl rfl)) (touch w wm q (Or.inr rfl))
    have bound (a b c d n m : ℕ) (ab : a+b≤n) (cm : c≤m) (dm : d≤m) : a*c+b*d≤n*m := calc
      _ ≤ a*m+b*m := Nat.add_le_add (Nat.mul_le_mul_left a cm) (Nat.mul_le_mul_left b dm)
      _ = (a+b)*m := (Nat.add_mul ..).symm
      _ ≤ n*m := Nat.mul_le_mul_right m ab
    have rowMax := bound i j k l _ (max (T p).card (T q).card) left
      ((card_le_card inter_subset_right).trans (Nat.le_max_left ..))
      ((card_le_card inter_subset_right).trans (Nat.le_max_right ..))
    have colMax := bound k l i j _ (max (L p).card (L q).card) right
      ((card_le_card inter_subset_right).trans (Nat.le_max_left ..))
      ((card_le_card inter_subset_right).trans (Nat.le_max_right ..))
    rw [Nat.mul_comm k i,Nat.mul_comm l j] at colMax
    have eq : (box w∩E).card=i*k+j*l := by
      rw [show E=box p∪box q from rfl,inter_union_distrib_left,card_union_of_disjoint (dpq.mono inter_subset_right inter_subset_right)]
      simp only [box,product_inter_product,card_product,i,j,k,l]
    rw [eq]
    change i*k+j*l≤min ((L w).card*(T w).card-min (L w).card (T w).card)
      (min ((L w).card*max (T p).card (T q).card) ((T w).card*max (L p).card (L q).card))
    exact le_min (by omega) (le_min rowMax colMax)
  have sub (w : V) : box w⊆DenseThirteen.holes G A B := SixIsolateCut.rect G ht A B w
  have high := card_le_card (union_subset (union_subset (sub x) (sub y)) (union_subset (sub p) (sub q)))
  have count := card_union_add_card_inter (box x∪box y) E
  rw [union_inter_distrib_right,card_union_of_disjoint (dxy.mono inter_subset_left inter_subset_left),
    card_union_of_disjoint dxy,cost,cost,base] at count
  change ((box x∪box y)∪E).card≤_ at high
  have h := overlap x (.inl rfl)
  have j := overlap y (.inr rfl)
  omega

/-- If the six common nonneighbours of adjacent roots span two disjoint
edges, at most sixteen undirected edges remain monochromatic. -/
theorem two_edge_matching_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ t,G.degree t≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=2 →
    (∀ t∈R,(G.neighborFinset t∩R).card≤1) →
    ∃ c : V → Bool,lossOn G univ c≤32 := by
  classical
  intro R six two sparse
  have ht := sat.prop
  let N (t : V) := G.neighborFinset t∩R
  let F := R.filter fun t => (N t).card=1
  have fr : F⊆R := filter_subset ..
  have four : F.card=4 := by
    have vol := FiveHighParts.induced_volume G R
    change (∑ t∈R,(N t).card)=2*(G.induce (R:Set V)).edgeFinset.card at vol
    rw [two] at vol
    have row (t : V) (tm : t∈R) : (N t).card=(if (N t).card=1 then 1 else 0) := by
      have bound := sparse t tm; change (N t).card≤1 at bound
      split <;> omega
    rw [sum_congr rfl row,sum_boole] at vol
    exact vol
  have mate (a : V) (am : a∈F) : ∃ b∈F,G.Adj a b := by
    obtain ⟨b,bm⟩ := card_pos.mp (show 0<(N a).card by rw [(mem_filter.mp am).2]; decide)
    obtain ⟨e,br⟩ := mem_inter.mp bm
    have ab := (G.mem_neighborFinset _ _).mp e
    have pos := card_pos.mpr (show (N b).Nonempty from ⟨a,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ab.symm,fr am⟩⟩)
    have lim := sparse b br
    change (N b).card≤1 at lim
    exact ⟨b,mem_filter.mpr ⟨br,by omega⟩,ab⟩
  have unique (a b t : V) (ar : a∈R) (br : b∈R) (tr : t∈R) (ab : G.Adj a b) (at' : G.Adj a t) : t=b := by
    have sub : {b}⊆N a := singleton_subset_iff.mpr (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ab,br⟩)
    have eq : {b}=N a := eq_of_subset_of_card_le sub (by rw [card_singleton]; exact sparse a ar)
    exact mem_singleton.mp (eq.symm ▸ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr at',tr⟩ : t∈G.neighborFinset a∩R))
  have active (x y : V) (xr : x∈R) (yr : y∈R) (xy : G.Adj x y) : x∈F := by
    have pos := card_pos.mpr (show (N x).Nonempty from ⟨y,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy,yr⟩⟩)
    have one : (N x).card≤1 := sparse x xr
    exact mem_filter.mpr ⟨xr,by omega⟩
  obtain ⟨a,af⟩ := card_pos.mp (show 0<F.card by omega)
  obtain ⟨b,bf,ab⟩ := mate a af
  have ar := fr af
  have br := fr bf
  let T := F\{a,b}
  have tc : T.card=2 := by
    rw [show T=F\{a,b} from rfl,card_sdiff_of_subset (insert_subset af (singleton_subset_iff.mpr bf)),card_pair ab.ne,four]
  obtain ⟨k,l,kl,teq⟩ := card_eq_two.mp tc
  have kt : k∈T := teq ▸ mem_insert_self _ _
  have lt : l∈T := teq ▸ mem_insert_of_mem (mem_singleton_self _)
  have kf := (mem_sdiff.mp kt).1
  have lf := (mem_sdiff.mp lt).1
  have off (x : V) (xm : x∈T) : x≠a ∧ x≠b := by simpa [T] using (mem_sdiff.mp xm).2
  have edge : G.Adj k l := by
    obtain ⟨t,tf,adj⟩ := mate k kf
    have ta : t≠a := by intro eq; subst t; exact (off _ kt).2 (unique a b k (fr af) (fr bf) (fr kf) ab adj.symm)
    have tb : t≠b := by intro eq; subst t; exact (off _ kt).1 (unique b a k (fr bf) (fr af) (fr kf) ab.symm adj.symm)
    have tm : t∈T := mem_sdiff.mpr ⟨tf,by simp [ta,tb]⟩
    rw [teq] at tm
    rcases mem_insert.mp tm with eq|eq
    · exact (adj.ne eq.symm).elim
    · exact (mem_singleton.mp eq) ▸ adj
  let Z := R\F
  have zc : Z.card=2 := by rw [show Z=R\F from rfl,card_sdiff_of_subset fr,six,four]
  have classify (x : V) (xm : x∈F) : x=a ∨ x=b ∨ x=k ∨ x=l := by
    by_cases aa : x=a
    · exact .inl aa
    by_cases bb : x=b
    · exact .inr (.inl bb)
    have m : x∈T := mem_sdiff.mpr ⟨xm,by simp [aa,bb]⟩
    rw [teq] at m
    exact .inr (.inr (by simpa using m))
  let A := G.neighborFinset u
  let B := G.neighborFinset v
  let L := mask G A
  let P := mask G B
  let D := ∑ x∈R,(8-G.degree x)
  have sep : Disjoint A B := by simpa [mask,A,B] using mask_disjoint G ht univ uv
  have row (x : V) : (L x).card+(P x).card+(N x).card=G.degree x := by
    rw [←mask_add G x A B sep]
    change (mask G (A∪B) x).card+(mask G R x).card=_
    rw [←mask_add G x (A∪B) R disjoint_compl_right,show A∪B∪R=univ from union_compl _]
    simp [mask]
  obtain ⟨du,dv⟩ := HubStar.root_sizes G ht order cap uv six
  have ca : A.card=8 := (G.card_neighborFinset_eq_degree u).trans du
  have cb : B.card=8 := (G.card_neighborFinset_eq_degree v).trans dv
  have budget := SixFringe.root_pair_accounting G ht cap uv
  change (∑ x∈A,(B\G.neighborFinset x).card)+D+G.edgeFinset.card+(G.induce (R:Set V)).edgeFinset.card=
    A.card*B.card+8*R.card at budget
  rw [←SixIsolateCut.holes_sum,ca,cb,six,two,mass] at budget
  have av : v∈A := (G.mem_neighborFinset _ _).mpr uv
  have bu : u∈B := (G.mem_neighborFinset _ _).mpr uv.symm
  have support (x : V) (xr : x∈R) : L x⊆A.erase v ∧ P x⊆B.erase u := by
    obtain ⟨ux,vx⟩ : ¬G.Adj u x ∧ ¬G.Adj v x := by simpa [R] using xr
    exact ⟨fun y m => mem_erase.mpr ⟨fun eq => vx ((eq ▸ (G.mem_neighborFinset _ _).mp (mem_inter.mp m).1 : G.Adj x v).symm),(mem_inter.mp m).2⟩,
      fun y m => mem_erase.mpr ⟨fun eq => ux ((eq ▸ (G.mem_neighborFinset _ _).mp (mem_inter.mp m).1 : G.Adj x u).symm),(mem_inter.mp m).2⟩⟩
  let r := SeparatedEdges.row G A B
  have data (w : V) (wf : w∈F) : 0<(r w).1 ∧ 0<(r w).2 ∧ (r w).1+(r w).2≤7 ∧ deficit (r w)=8-G.degree w := by
    have wr := fr wf
    have rev : w∈(B∪A)ᶜ := by rwa [union_comm]
    have posA := HubStar.touches G sat uv wr
    have posB := HubStar.touches G sat uv.symm rev
    have one : (N w).card=1 := (mem_filter.mp wf).2
    have eq := row w
    have bound := cap w
    change 0<(L w).card ∧ 0<(P w).card ∧ (L w).card+(P w).card≤7 ∧
      7-((L w).card+(P w).card)=8-G.degree w
    exact ⟨posA,posB,by omega,by omega⟩
  have da := data a af
  have db := data b bf
  have dk := data k kf
  have dl := data l lf
  let δ := deficit (r a)+deficit (r b)+deficit (r k)+deficit (r l)
  have paid : δ≤D := by
    have sub : {a,b}⊆F := insert_subset af (singleton_subset_iff.mpr bf)
    have d := sum_sdiff sub (f:=fun x => 8-G.degree x)
    change (∑ x∈T,(8-G.degree x))+(∑ x∈({a,b}:Finset V),(8-G.degree x))=_ at d
    rw [teq,sum_pair kl,sum_pair ab.ne] at d
    have hi := sum_le_sum_of_subset (f:=fun x => 8-G.degree x) fr
    change _≤D at hi
    dsimp only [δ]
    rw [da.2.2.2,db.2.2.2,dk.2.2.2,dl.2.2.2]
    omega
  have total := sum_congr (s₁:=(univ : Finset V)) rfl fun i _ => Nat.sub_add_cancel (cap i)
  rw [sum_add_distrib,G.sum_degrees_eq_twice_card_edges,mass,sum_const,card_univ,order,Nat.nsmul_eq_mul] at total
  have small : D≤4 := (sum_le_sum_of_subset (f:=fun x => 8-G.degree x) (subset_univ R)).trans (by omega)
  have hole : (DenseThirteen.holes G A B).card+D≤24 := by omega
  have fit (x y : V) (xm : x∈F) (ym : y∈F) (xy : G.Adj x y) (pay : deficit (r x)+deficit (r y)≤D) :
      (r x,r y)∈pairs := by
    have dx := data x xm
    have dy := data y ym
    have sx := support x (fr xm)
    have sy := support y (fr ym)
    have la := card_le_card (union_subset sx.1 sy.1)
    have lb := card_le_card (union_subset sx.2 sy.2)
    rw [card_union_of_disjoint (mask_disjoint G ht A xy),card_erase_of_mem av,ca] at la
    rw [card_union_of_disjoint (mask_disjoint G ht B xy),card_erase_of_mem bu,cb] at lb
    let box (t : V) := L t ×ˢ P t
    have dis : Disjoint (box x) (box y) := disjoint_product.mpr (.inl (mask_disjoint G ht A xy))
    have h := card_le_card (union_subset (SixIsolateCut.rect G ht A B x) (SixIsolateCut.rect G ht A B y))
    change (box x∪box y).card≤_ at h
    rw [card_union_of_disjoint dis,show (box x).card=area (r x) from card_product ..,
      show (box y).card=area (r y) from card_product ..] at h
    exact pair_mem ⟨dx.1,dx.2.1,dx.2.2.1⟩ ⟨dy.1,dy.2.1,dy.2.2.1⟩ ⟨la,lb,by omega,by omega⟩
  dsimp only [δ] at paid
  have hab := fit a b af bf ab (by omega)
  have hkl := fit k l kf lf edge (by omega)
  have cross (w : V) (wm : w∈T) (z : V) (zm : z=a ∨ z=b) :
      0<(L w∩L z).card+(P w∩P z).card := by
    have wr := fr (mem_sdiff.mp wm).1
    have oa := (off w wm).1
    have ob := (off w wm).2
    have na : ¬G.Adj a w := fun e => ob (unique a b w ar br wr ab e)
    have nb : ¬G.Adj b w := fun e => oa (unique b a w br ar wr ab.symm e)
    have ne : w≠z := by rcases zm with rfl|rfl <;> assumption
    have no : ¬G.Adj z w := by rcases zm with rfl|rfl <;> assumption
    obtain ⟨t,wt,zt⟩ := SixCycleCut.nonedge_common G sat ne (fun e => no e.symm)
    have out : t∉R := by
      intro tr
      rcases zm with eq|eq <;> subst z
      · exact nb ((unique a b t ar br tr ab zt) ▸ wt.symm)
      · exact na ((unique b a t br ar tr ab.symm zt) ▸ wt.symm)
    have loc : t∈A∪B := by by_contra h; exact out (mem_compl.mpr h)
    have positive (S : Finset V) (m : t∈S) : 0<(mask G S w∩mask G S z).card :=
      card_pos.mpr ⟨t,mem_inter.mpr ⟨mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr wt,m⟩,
        mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr zt,m⟩⟩⟩
    rcases mem_union.mp loc with m|m
    · exact Nat.add_pos_left (positive A m) _
    · exact Nat.add_pos_right _ (positive B m)
  have touch (w : V) (ww : w=k ∨ w=l) (z : V) (zz : z=a ∨ z=b) := cross w (by rcases ww with rfl|rfl <;> assumption) z zz
  have forward := geometry G ht A B ab edge touch
  have backward := geometry G ht A B edge ab (fun z zz w ww => by
    change 0<(L z∩L w).card+(P z∩P w).card
    rw [inter_comm (L z),inter_comm (P z)]; exact touch w ww z zz)
  change area (r a)+area (r b)+area (r k)+area (r l)≤_+saved (r a) (r b) (r k)+saved (r a) (r b) (r l) at forward
  change area (r k)+area (r l)+area (r a)+area (r b)≤_+saved (r k) (r l) (r a)+saved (r k) (r l) (r b) at backward
  have c := checked ⟨(r a).1,by omega⟩
  have m : (r a,r b)∈pairs.filter (fun z => z.1.1=(r a).1) := List.mem_filter.mpr ⟨hab,by simp⟩
  have compatibleRows := List.all_eq_true.mp (List.all_eq_true.mp c _ m) _ hkl
  change compatible (r a) (r b) (r k) (r l)=true at compatibleRows
  simp only [compatible,Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not] at compatibleRows
  have price0 : price (r a) (r b)+price (r k) (r l)≤8 := by omega
  change min ((L a).card+(P b).card) ((P a).card+(L b).card)+
      min ((L k).card+(P l).card) ((P k).card+(L l).card)≤8 at price0
  let cost (x : V) (side : Bool) := if side then (L x).card else (P x).card
  let orient (x y : V) := decide ((L x).card+(P y).card≤(P x).card+(L y).card)
  have cheap (x y : V) : cost x (orient x y)+cost y (!orient x y)=
      min ((L x).card+(P y).card) ((P x).card+(L y).card) := by
    by_cases le : (L x).card+(P y).card≤(P x).card+(L y).card
    · simp [cost,orient,le]
    · simp [cost,orient,le,min_eq_right (Nat.le_of_not_ge le)]
  let g (x : V) := if x=a then orient a b else if x=b then !orient a b else
    if x=k then orient k l else if x=l then !orient k l else decide ((L x).card≤(P x).card)
  have ga : g a=orient a b := by simp [g]
  have gb : g b=(!orient a b) := by simp [g,ab.ne.symm]
  have gk : g k=orient k l := by simp [g,(off _ kt).1,(off _ kt).2]
  have gl : g l=(!orient k l) := by simp [g,(off _ lt).1,(off _ lt).2,kl.symm]
  have proper (x : V) (xm : x∈R) (y : V) (ym : y∈R) (e : G.Adj x y) : g x≠g y := by
    rcases classify x (active x y xm ym e) with eq|eq|eq|eq <;> subst x
    · rw [unique a b y ar br ym ab e,ga,gb]; simp
    · rw [unique b a y br ar ym ab.symm e,ga,gb]; simp
    · rw [unique k l y (fr kf) (fr lf) ym edge e,gk,gl]; simp
    · rw [unique l k y (fr lf) (fr kf) ym edge.symm e,gk,gl]; simp
  have zero : lossOn G R g=0 := sum_eq_zero fun x xm =>
    sum_eq_zero fun y ym => if_neg (fun h => proper x xm y ym h.1 h.2)
  let C (x : V) := cost x (g x)
  have fsum : (∑ x∈F,C x)≤8 := by
    have sub : {a,b}⊆F := insert_subset af (singleton_subset_iff.mpr bf)
    have split := sum_sdiff sub (f:=C)
    change (∑ x∈T,C x)+(∑ x∈({a,b}:Finset V),C x)=_ at split
    rw [teq] at split
    simp only [sum_insert (by simpa using kl : k∉({l}:Finset V)),sum_singleton,
      sum_insert (by simpa using ab.ne : a∉({b}:Finset V)),C,ga,gb,gk,gl,cheap] at split
    change (∑ x∈F,cost x (g x))≤8
    omega
  have iso (x : V) (xm : x∈Z) : C x≤4 := by
    have nf := (mem_sdiff.mp xm).2
    have no (y : V) (yf : y∈F) : x≠y := fun eq => nf (eq ▸ yf)
    have gx : g x=decide ((L x).card≤(P x).card) := by simp [g,no a af,no b bf,no k kf,no l lf]
    have rr := row x
    have cc := cap x
    change cost x (g x)≤4
    rw [gx]
    by_cases le : (L x).card≤(P x).card <;> simp [cost,le] <;> omega
  have zsum := sum_le_sum (s:=Z) (g:=fun _ => 4) iso
  rw [sum_const,zc,Nat.nsmul_eq_mul] at zsum
  have whole := sum_sdiff fr (f:=C)
  change (∑ x∈Z,C x)+(∑ x∈F,C x)=∑ x∈R,C x at whole
  obtain ⟨c,h⟩ := PathDeficit.extend G ht uv g
  change lossOn G univ c=lossOn G R g+2*(∑ x∈R,C x) at h
  rw [zero] at h
  exact ⟨c,by omega⟩

#print axioms two_edge_matching_cut

/-- With two or more residual edges in a counterexample, there are exactly
two and they share a vertex. -/
theorem two_edges_force_path (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ t,G.degree t≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 → 2≤(G.induce (R:Set V)).edgeFinset.card →
    (¬∃ c : V → Bool,lossOn G univ c≤34) →
    (G.induce (R:Set V)).edgeFinset.card=2 ∧
    ∃ z∈R,∃ x∈R,∃ y∈R,x≠y ∧ G.Adj z x ∧ G.Adj z y := by
  classical
  intro R six lo bad
  have two := Nat.le_antisymm (ClawCut.at_most_two_residual_edges G sat order mass cap uv six bad) lo
  refine ⟨two,?_⟩
  have high : ∃ z∈R,1<(G.neighborFinset z∩R).card := by
    by_contra! sparse
    obtain ⟨c,h⟩ := two_edge_matching_cut G sat order mass cap uv six two sparse
    exact bad ⟨c,h.trans (by decide)⟩
  obtain ⟨z,zr,h⟩ := high
  obtain ⟨x,xm,y,ym,ne⟩ := Finset.one_lt_card.mp h
  exact ⟨z,zr,x,(mem_inter.mp xm).2,y,(mem_inter.mp ym).2,ne,
    (G.mem_neighborFinset _ _).mp (mem_inter.mp xm).1,(G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1⟩

#print axioms two_edges_force_path
end Erdos23AdjacentNine.SeparatedEdges
