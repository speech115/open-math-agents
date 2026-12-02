import SixSeven

/-! The nonbipartite six-edge residual. Missing edges between the root
neighbourhoods constrain the products of the pentagon attachment counts. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SixFringe
open private mask mask_disjoint mask_add internal_sum Independent neighbor_independent
  volume_union independent_zero FiveHighParts.induced_volume from AdjacentNine
open private FullCycle.incidence FullCycle.delete_type from FullCycle
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Each root neighbourhood is independent. Counting edges between those two
sets and the residual gives the exact number of missing cross pairs. -/
theorem root_pair_accounting (ht : G.CliqueFree 3) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let R := (A∪B)ᶜ
    (∑ x∈A,(B \ G.neighborFinset x).card)+(∑ i∈R,(8-G.degree i))+G.edgeFinset.card+
      (G.induce (R:Set V)).edgeFinset.card=A.card*B.card+8*R.card := by
  classical
  intro A B R
  let W := A∪B
  have sep : Disjoint A B := by simpa [mask,A,B] using mask_disjoint G ht univ uv
  have sw : Disjoint W R := disjoint_compl_right
  have wr : W∪R=univ := union_compl ..
  have ia (z : V) : Independent G (G.neighborFinset z) := fun x hx y hy => neighbor_independent G ht z x y hx hy
  have volR : (∑ x∈R,(mask G R x).card)=2*(G.induce (R:Set V)).edgeFinset.card :=
    FiveHighParts.induced_volume G R
  have allv := volume_union G W R sw
  rw [wr] at allv
  have volW := volume_union G A B sep
  rw [independent_zero G A (ia u),independent_zero G B (ia v),←internal_sum G A B] at volW
  change (∑ x∈W,(mask G W x).card)=_ at volW
  simp only [mask,inter_univ,G.card_neighborFinset_eq_degree,G.sum_degrees_eq_twice_card_edges] at allv
  change 2*G.edgeFinset.card=(∑ x∈W,(mask G W x).card)+(∑ x∈R,(mask G R x).card)+2*(∑ x∈R,(mask G W x).card) at allv
  rw [volW,volR] at allv
  have row (x : V) : (mask G W x).card+(mask G R x).card+(8-G.degree x)=8 := by
    rw [←mask_add G x W R sw,wr]; simp only [mask,inter_univ,G.card_neighborFinset_eq_degree]; have := cap x; omega
  have budget := sum_congr (s₁:=R) rfl fun x _ => row x
  rw [sum_add_distrib,sum_add_distrib,volR,sum_const,Nat.nsmul_eq_mul] at budget
  have rectangle := sum_congr (s₁:=A) rfl fun x _ => card_sdiff_add_card_inter B (G.neighborFinset x)
  simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,inter_comm B] at rectangle
  change (∑ x∈A,(B \ G.neighborFinset x).card)+(∑ x∈A,(mask G B x).card)=A.card*B.card at rectangle
  rw [Nat.mul_comm 8 R.card]
  omega

#print axioms root_pair_accounting

private theorem pentagon_products (ht : G.CliqueFree 3) {u v : V} (f : Fin 5 → V)
    (away : ∀ i,¬G.Adj u (f i) ∧ ¬G.Adj v (f i))
    (cycle : ∀ i j,FullCycle.step i j=true → G.Adj (f i) (f j)) (A B : Finset V) :
    (∑ i,(mask G A (f i)).card*(mask G B (f i)).card)≤2*∑ x∈A,(B \ G.neighborFinset x).card := by
  classical
  let h (i : Fin 5) (x : V) : ℕ := if G.Adj (f i) x then 1 else 0
  have row (T : Finset V) (i) : (mask G T (f i)).card=∑ x∈T,h i x := by
    rw [show mask G T (f i)=T.filter (G.Adj (f i)) by ext; simp [mask,and_comm]]
    simp [h]
  have pair (x y : V) : (∑ i,h i x*h i y) ≤ (if G.Adj x y then 0 else 2) := by
    by_cases xy : G.Adj x y
    · simp only [xy,if_true,nonpos_iff_eq_zero]
      apply sum_eq_zero
      intro i _
      by_cases ix : G.Adj (f i) x
      · have iy : ¬G.Adj (f i) y := fun e => neighbor_independent G ht (f i) x y
          ((G.mem_neighborFinset _ _).mpr ix) ((G.mem_neighborFinset _ _).mpr e) xy
        simp [h,iy]
      · simp [h,ix]
    · rw [if_neg xy]
      calc
        _ ≤ ∑ i,h i x := sum_le_sum fun i _ => by by_cases e : G.Adj (f i) y <;> simp [h,e]
        _ ≤ 2 := by simpa [h] using ((FullCycle.incidence G ht f away cycle).1 x).1
  have gap (x : V) : (∑ y∈B,if G.Adj x y then 0 else 2)=2*(B \ G.neighborFinset x).card := by
    rw [show B \ G.neighborFinset x=B.filter (fun y => ¬G.Adj x y) by ext; simp]
    rw [show (B.filter (fun y => ¬G.Adj x y)).card=∑ y∈B,if ¬G.Adj x y then (1:ℕ) else 0 from (Finset.sum_boole (R:=ℕ) _ _).symm, mul_sum]
    exact sum_congr rfl fun y _ => by by_cases e : G.Adj x y <;> simp [e]
  simp_rw [row,Finset.sum_mul,Finset.mul_sum]
  calc
    _ = ∑ x∈A,∑ y∈B,∑ i,h i x*h i y := by
      rw [sum_comm]; exact sum_congr rfl fun x _ => sum_comm
    _ ≤ ∑ x∈A,∑ y∈B,if G.Adj x y then 0 else 2 :=
      sum_le_sum fun x _ => sum_le_sum fun y _ => pair x y
    _ = _ := by simp only [gap]

private abbrev Proper (S : Finset V) :=
  ∃ c : V → Bool,∀ a∈S,∀ b∈S,G.Adj a b → c a≠c b

-- Either three neighbours of z are independent, or z and two of its
-- nonneighbours are. This is the six-vertex Ramsey argument.
private theorem triple (ht : G.CliqueFree 3) (R : Finset V) (six : R.card=6) :
    ∃ I⊆R,I.card=3 ∧ Independent G I := by
  classical
  obtain ⟨z,zr⟩ := card_pos.mp (show 0<R.card by omega)
  let N := mask G R z
  have sub : N⊆R := inter_subset_right
  by_cases hi : 3≤N.card
  · obtain ⟨I,is,ic⟩ := exists_subset_card_eq hi
    exact ⟨I,is.trans sub,ic,fun x xm y ym => neighbor_independent G ht z x y
      (mem_inter.mp (is xm)).1 (mem_inter.mp (is ym)).1⟩
  let T := (R\N).erase z
  have zs : z∈R\N := mem_sdiff.mpr ⟨zr,fun h => G.loopless.irrefl z ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1)⟩
  have tc : 2<T.card := by
    rw [show T=(R\N).erase z from rfl,card_erase_of_mem zs,card_sdiff_of_subset sub,six]; omega
  obtain ⟨a,am,b,bm,c,cm,ab,ac,bc⟩ := two_lt_card.mp tc
  have pair : ∃ x∈T,∃ y∈T,x≠y ∧ ¬G.Adj x y := by
    by_cases e : G.Adj a b
    · by_cases k : G.Adj a c
      · exact ⟨b,bm,c,cm,bc,neighbor_independent G ht a b c ((G.mem_neighborFinset _ _).mpr e) ((G.mem_neighborFinset _ _).mpr k)⟩
      · exact ⟨a,am,c,cm,ac,k⟩
    · exact ⟨a,am,b,bm,ab,e⟩
  obtain ⟨x,xm,y,ym,xy,no⟩ := pair
  have facts (i) (im : i∈T) : i≠z ∧ i∈R ∧ ¬G.Adj z i := by
    obtain ⟨iz,ir,ni⟩ := mem_erase.mp im |>.imp_right mem_sdiff.mp
    exact ⟨iz,ir,fun h => ni (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h,ir⟩)⟩
  obtain ⟨xz,xr,zx⟩ := facts x xm
  obtain ⟨yz,yr,zy⟩ := facts y ym
  refine ⟨{z,x,y},insert_subset zr (insert_subset xr (singleton_subset_iff.mpr yr)),?_,?_⟩
  · rw [card_insert_of_notMem (by simp [xz.symm,yz.symm]),card_pair xy]
  · intro a am b bm
    simp only [mem_insert,mem_singleton] at am bm
    rcases am with rfl|rfl|rfl <;> rcases bm with rfl|rfl|rfl <;>
      first | exact G.loopless.irrefl _ | assumption | exact fun h => no h.symm |
        exact fun h => zx h.symm | exact fun h => zy h.symm

open private SparseCycle.color_gap from SparseCycle
open private ElevenFiveSet.color_center from ElevenFiveSet
private theorem pentagon_of_triple (ht : G.CliqueFree 3) (F I : Finset V) (sub : I⊆F)
    (fc : F.card=6) (five : I.card=3) (ind : Independent G I) :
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
      apply SparseCycle.color_gap G ht F I ind (p:=q) (q:=p) (x:=x) (by change W=_; rw [ws]; ext; simp only [mem_insert,mem_singleton]; tauto) pq.symm (fun h => px h.symm)
      exact fun i im xi qi => bq ⟨i,im,xi,qi⟩
  · left
    exact SparseCycle.color_gap G ht F I ind ws pq (fun h => qx h.symm) (fun i im xi pi => ap ⟨i,im,xi,pi⟩)

-- A triangle-free graph has no chord on its pentagon. At six edges
-- there is exactly one incidence between this cycle and the last vertex.
private theorem fringe_shape (ht : G.CliqueFree 3) (R : Finset V) (six : R.card=6)
    (e : (G.induce (R:Set V)).edgeFinset.card=6) (f : Fin 5 → V)
    (inj : Function.Injective f) (inside : ∀ i,f i∈R)
    (cycle : ∀ i j,FullCycle.step i j=true → G.Adj (f i) (f j)) :
    ∃ r : Fin 5 → ℕ,(∑ i,r i)=1 ∧ (∀ i,(mask G R (f i)).card=2+r i) ∧
      ∀ i,Proper G (R.erase (f i)) := by
  classical
  let Y := univ.image f
  have sub : Y⊆R := by intro x xm; obtain ⟨i,_,rfl⟩ := mem_image.mp xm; exact inside i
  have five : Y.card=5 := by simp [Y,card_image_of_injective _ inj]
  have single : (R\Y).card=1 := by rw [card_sdiff_of_subset sub,six,five]
  obtain ⟨w,ww⟩ := card_eq_one.mp single
  have wy : w∉Y := (mem_sdiff.mp (show w∈R\Y by rw [ww]; simp)).2
  have split : Y∪{w}=R := by rw [←ww,union_sdiff_of_subset sub]
  have dis : Disjoint Y {w} := by simpa using wy
  have diff (i) : f i≠w := fun h => wy (h ▸ mem_image_of_mem f (mem_univ i))
  have chord : ∀ i j : Fin 5,FullCycle.step i j=false → i=j ∨ ∃ k,FullCycle.step k i=true ∧ FullCycle.step k j=true := by decide
  have exactCycle (i j) : G.Adj (f i) (f j) ↔ FullCycle.step i j=true := by
    refine ⟨fun h => ?_,cycle i j⟩
    cases hs : FullCycle.step i j
    · rcases chord i j hs with rfl|⟨k,ki,kj⟩
      · exact (G.loopless.irrefl _ h).elim
      · exact (neighbor_independent G ht (f k) (f i) (f j) ((G.mem_neighborFinset _ _).mpr (cycle k i ki))
          ((G.mem_neighborFinset _ _).mpr (cycle k j kj)) h).elim
    · rfl
  have two (i) : (mask G Y (f i)).card=2 := by
    let T := univ.filter (fun j => FullCycle.step i j=true)
    have eq : mask G Y (f i)=T.image f := by
      ext y
      by_cases ym : y∈Y
      · obtain ⟨j,_,rfl⟩ := mem_image.mp ym
        simp [mask,Y,T,exactCycle,inj.mem_finset_image]
      · have none : y∉T.image f := fun h => ym (image_subset_image (subset_univ T) h)
        simp [mask,ym,none]
    rw [eq,card_image_of_injective _ inj]
    exact (show ∀ i : Fin 5,(univ.filter fun j => FullCycle.step i j=true).card=2 by decide) i
  have sumY (h : V → ℕ) : (∑ y∈Y,h y)=∑ i,h (f i) := sum_image (fun _ _ _ _ eq => inj eq)
  let r (i : Fin 5) : ℕ := if G.Adj (f i) w then 1 else 0
  have oneRow (x : V) : (mask G {w} x).card=(if G.Adj x w then 1 else 0) := by
    by_cases adj : G.Adj x w <;> simp [mask,inter_comm _ ({w}:Finset V),adj]
  have rows (i) : (mask G R (f i)).card=2+r i := by rw [←split,mask_add G _ Y _ dis,two,oneRow]
  have allv := volume_union G Y {w} dis
  rw [split,sumY,←internal_sum G Y {w},sumY] at allv
  simp only [two,oneRow,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,sum_singleton,
    G.loopless.irrefl,if_false] at allv
  have vol := FiveHighParts.induced_volume G R
  change (∑ i∈R,(mask G R i).card)=2*(G.induce (R:Set V)).edgeFinset.card at vol
  rw [vol,e] at allv
  change 2*6=5*2+0+2*∑ i,r i at allv
  have rc : (∑ i,r i)=1 := by omega
  refine ⟨r,rc,rows,fun i => ?_⟩
  have tc : (univ.filter (fun j => G.Adj (f j) w)).card=1 := by simpa [r] using rc
  obtain ⟨t,ts⟩ := card_eq_one.mp tc
  have atLeaf (j) (e : G.Adj (f j) w) : j=t :=
    mem_singleton.mp (ts ▸ mem_filter.mpr ⟨mem_univ j,e⟩)
  obtain ⟨b,ok⟩ := FullCycle.delete_type i
  let c (x : V) := if x=w then !(b t) else b (Function.invFun f x)
  have cf (j) : c (f j)=b j := by simp [c,diff,Function.leftInverse_invFun inj j]
  have cw : c w= !(b t) := by simp [c]
  have classify (x) (xm : x∈R.erase (f i)) : x=w ∨ ∃ j,j≠i ∧ x=f j := by
    have h := (mem_erase.mp xm).2
    rw [←split,mem_union,mem_singleton] at h
    rcases h with ym|h
    · obtain ⟨j,_,rfl⟩ := mem_image.mp ym
      exact Or.inr ⟨j,fun eq => (mem_erase.mp xm).1 (congrArg f eq),rfl⟩
    · exact Or.inl h
  refine ⟨c,fun x xm y ym xy => ?_⟩
  rcases classify x xm with rfl|⟨j,ji,rfl⟩ <;> rcases classify y ym with rfl|⟨k,ki,rfl⟩
  · exact (G.loopless.irrefl _ xy).elim
  · rw [cf,cw,atLeaf k xy.symm]; cases b t <;> decide
  · rw [cf,cw,atLeaf j xy]; cases b t <;> decide
  · rw [cf,cf]; exact ok j k ji ki ((exactCycle j k).mp xy)

-- For a cycle vertex with at most three attachments on either side,
-- the missing amount from the product 3*3 costs at most three per
-- lost attachment. Strictness is essential at total deficit two.
private theorem product_price (a b d r : ℕ) (ha : a≤3) (hb : b≤3) (row : a+b+d+r=6) :
    9≤a*b+3*(d+r) ∧ (a≤2 → b≤2 → 9<a*b+3*(d+r)) := by
  interval_cases a <;> interval_cases b <;> omega

/-- A nonbipartite six-edge residual outside two adjacent roots
admits the seventeen-edge cut when the graph has at least 86 edges. -/
theorem six_edge_nonbipartite_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : 86≤G.edgeFinset.card) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let R := (A∪B)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=6 →
    (¬∃ c : V → Bool,∀ i∈R,∀ j∈R,G.Adj i j → c i≠c j) →
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro A B R six e nonbip
  obtain ⟨I,sub,three,ind⟩ := triple G sat.prop R six
  obtain ⟨f,inj,inside,cycle⟩ := (pentagon_of_triple G sat.prop R I sub six three ind).resolve_left nonbip
  obtain ⟨r,one,rows,erase⟩ := fringe_shape G sat.prop R six e f inj inside cycle
  let a (i) := (mask G A (f i)).card
  let b (i) := (mask G B (f i)).card
  let d (x : V) := 8-G.degree x
  let D := ∑ x∈R,d x
  let H := ∑ x∈A,(B \ G.neighborFinset x).card
  have away (i) : ¬G.Adj u (f i) ∧ ¬G.Adj v (f i) := by simpa [R,A,B] using inside i
  have weak : ∃ i,0<d (f i) := by
    by_contra! h
    have full (i) : G.degree (f i)=8 := by have := h i; have := cap (f i); dsimp [d] at *; omega
    have := SixSeven.full_pentagon_at_most_83 G sat order cap uv f away full cycle
    omega
  obtain ⟨j,dj⟩ := weak
  have subset : univ.image f⊆R := by intro x xm; obtain ⟨i,_,rfl⟩ := mem_image.mp xm; exact inside i
  have budget := sum_le_sum_of_subset (f:=d) subset
  rw [sum_image (fun _ _ _ _ eq => inj eq)] at budget
  change (∑ i,d (f i))≤D at budget
  have pos := single_le_sum (s:=univ) (f:=fun i => d (f i)) (fun _ _ => Nat.zero_le _) (mem_univ j)
  have holes : H+D+G.edgeFinset.card≤106 := by
    have identity := root_pair_accounting G sat.prop cap uv
    change H+D+G.edgeFinset.card+(G.induce (R:Set V)).edgeFinset.card=A.card*B.card+8*R.card at identity
    rw [six,e] at identity
    have area : A.card*B.card≤8*8 := Nat.mul_le_mul (by simpa [A] using cap u) (by simpa [B] using cap v)
    omega
  have products : (∑ i,a i*b i)≤2*H := pentagon_products G sat.prop f away cycle A B
  have sep : Disjoint A B := by simpa [mask,A,B] using mask_disjoint G sat.prop univ uv
  have split : Disjoint (A∪B) R := disjoint_compl_right
  have deg (i) : a i+b i+d (f i)+r i=6 := by
    have h := mask_add G (f i) (A∪B) R split
    rw [show (A∪B)∪R=univ from union_compl ..,mask_add G _ A B sep,rows i] at h
    change (G.neighborFinset (f i)∩univ).card=a i+b i+(2+r i) at h
    rw [inter_univ,G.card_neighborFinset_eq_degree] at h
    have := cap (f i)
    dsimp only [d]
    omega
  by_contra bad
  have pivot (i) : D+d (f i)+2*max (a i) (b i)≤8 := by
    have no := fun h => bad (SixSeven.six_vertex_attachment_cut G sat.prop cap uv six (f i) (inside i) (erase i) h)
    change ¬21≤2*(G.induce (R:Set V)).edgeFinset.card+D+d (f i)+2*max (a i) (b i) at no
    rw [e] at no
    omega
  have short : ∃ k,r k=0 := by
    by_contra! h
    have low := sum_le_sum (s:=univ) fun i _ => show 1≤r i by have := h i; omega
    simp only [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at low
    omega
  obtain ⟨k,rk⟩ := short
  have bound : D≤2 := by
    have := deg k
    have := pivot k
    have := Nat.le_max_left (a k) (b k)
    have := Nat.le_max_right (a k) (b k)
    omega
  have price (i) := product_price (a i) (b i) (d (f i)) (r i)
    (by have := pivot i; have := Nat.le_max_left (a i) (b i); omega)
    (by have := pivot i; have := Nat.le_max_right (a i) (b i); omega) (deg i)
  let cost (i) := a i*b i+3*(d (f i)+r i)
  have total : (∑ i,cost i)=(∑ i,a i*b i)+3*((∑ i,d (f i))+1) := by
    simp only [cost,sum_add_distrib,←mul_sum,sum_add_distrib,one]
  by_cases tight : D=2
  · have strict : 9<cost j := (price j).2
      (by have := pivot j; have := Nat.le_max_left (a j) (b j); omega)
      (by have := pivot j; have := Nat.le_max_right (a j) (b j); omega)
    have low := sum_lt_sum (s:=univ) (f:=fun _ : Fin 5 => (9:ℕ)) (g:=cost)
      (fun i _ => (price i).1) ⟨j,mem_univ j,strict⟩
    simp only [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at low
    omega
  · have low := sum_le_sum (s:=univ) (f:=fun _ : Fin 5 => (9:ℕ)) (g:=cost) fun i _ => (price i).1
    simp only [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at low
    omega

#print axioms six_edge_nonbipartite_cut

end Erdos23AdjacentNine.SixFringe
