import FiveBlocks85

/-! Removing the unique odd row class in the one-root branch. -/
open Finset SimpleGraph
namespace Erdos23AdjacentNine.OneTriple85
namespace Core
/-! Label the low vertices 0 through 5. The four modes are: both roots see all
    low vertices; only the first misses 0; both miss 0; the first misses 0 and
    the second misses 1. A root missing a vertex sees exactly one full triple.
    The first such root is attached to triple A. -/

def meetsX (mode : Fin 4) (i : Fin 6) : Bool := mode==0 || i != 0
def meetsY (mode : Fin 4) (i : Fin 6) : Bool :=
  (mode<2) || (if mode==2 then i != 0 else i != 1)

def lowEdge (s : Fin 32) (i j : Fin 6) : Bool :=
  (i==0 && j != 0 && s.val.testBit (j.val-1)) || (j==0 && i != 0 && s.val.testBit (i.val-1))

def lowDegree (s : Fin 32) (i : Fin 6) : ℕ := ∑ j,(lowEdge s i j).toNat

/-- A low vertex has odd degree in the core after removing four pairs.
    Once its other neighbours are specified this determines adjacency to B. -/
def meetsB (mode : Fin 4) (s : Fin 32) (a : Fin 64) (i : Fin 6) : Bool :=
  (lowDegree s i + (meetsX mode i).toNat + (meetsY mode i).toNat + (a.val.testBit i.val).toNat)%2==0

def countL (p : Fin 6 → Bool) : ℕ := ∑ i,(p i).toNat

/-- Numeric realizability conditions from the triangle constraints and the
    even degrees of the two triple representatives in the core. In mode two
    the two roots must meet different triples, since their low rows coincide. -/
def admissible (mode : Fin 4) (s : Fin 32) (a : Fin 64) (other link : Bool) : Prop :=
  let ax := mode != 0
  let ay := decide (2≤mode) && !other
  let by' := decide (2≤mode) && other
  let A := fun i : Fin 6 => a.val.testBit i.val
  let B := meetsB mode s a
  let da := ax.toNat+ay.toNat+countL A+3*link.toNat
  let db := by'.toNat+countL B+3*link.toNat
  (mode<2 → s=0) ∧ (mode=3 → s≤1) ∧ (mode≠0 → a≤1) ∧ (mode=2 → other=true) ∧
    (∀ i,(meetsY mode i && ((ay && A i) || (by' && B i)))=false) ∧
    (∀ i,(link && A i && B i)=false) ∧
    (∀ i j,(lowEdge s i j && ((A i && A j) || (B i && B j)))=false) ∧
    (∀ i,lowDegree s i+(meetsX mode i).toNat+(meetsY mode i).toNat+3*((A i).toNat+(B i).toNat)≤7) ∧
    da%2=0 ∧ db%2=0 ∧ da≤8 ∧ db≤8

def edgeCount (mode : Fin 4) (s : Fin 32) (a : Fin 64) (link : Bool) : ℕ :=
  let n := (mode != 0).toNat + (decide (2≤mode)).toNat
  let t := countL (lowEdge s 0)
  let l := countL (fun i => a.val.testBit i.val) + countL (meetsB mode s a)
  (12-n)+t+3*n+3*l+9*link.toNat

private instance (m : Fin 4) (z : Fin 32) (v : Fin 64) (o b : Bool) : Decidable (admissible m z v o b) := by
  dsimp only [admissible]; infer_instance

end Core

open Core

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
/-- The only five possible counts for the normalized core all violate the
    required congruence. -/
theorem two_root_count_table (mode : Fin 4) (s : Fin 32) (a : Fin 64) (other link : Bool)
    (ok : admissible mode s a other link) :
    edgeCount mode s a link ∈ ({28,30,35,38,39} : Finset ℕ) := by
  revert ok
  fin_cases mode <;> revert s a other link <;> decide +kernel

#print axioms two_root_count_table

open scoped Classical
open private mask mask_add volume_union independent_zero Independent neighbor_independent
  FiveHighParts.induced_volume from AdjacentNine
open private even_neighbours_of_pairs from FiveBlocks85
open private residual_twins from TwinRest85
open private six_sevens from LargeRows85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Doubling each open-neighbourhood class representative multiplies the
    induced edge count by four. The representatives come from the given set. -/
theorem pair_representatives (P : Finset V)
    (pairs : ∀ Y∈P.image (fun v => G.neighborFinset v),(P.filter fun v => G.neighborFinset v=Y).card=2) :
    ∃ D⊆P,(G.induce (P : Set V)).edgeFinset.card=4*(G.induce (D : Set V)).edgeFinset.card ∧
      ∀ x,(G.neighborFinset x∩P).card=2*(G.neighborFinset x∩D).card := by
  classical
  rcases P.eq_empty_or_nonempty with rfl|⟨v₀,h₀⟩
  · have h := FiveHighParts.induced_volume G (∅ : Finset V)
    rw [sum_empty] at h
    exact ⟨∅,Subset.rfl,by omega,by simp⟩
  let N := fun v => G.neighborFinset v
  let J := P.image N
  let rep (Y : Finset V) : V := if m : Y∈J then (mem_image.mp m).choose else v₀
  have repr (Y) (m : Y∈J) : rep Y∈P ∧ N (rep Y)=Y := by
    simpa only [rep,dif_pos m] using (mem_image.mp m).choose_spec
  let D := J.image rep
  have inj : Set.InjOn rep (↑J) := fun y hy z hz eq =>
    (repr y hy).2.symm.trans ((congrArg N eq).trans (repr z hz).2)
  have double (f : Finset V → ℕ) : (∑ v∈P,f (N v))=2*∑ d∈D,f (N d) := by
    have h := sum_fiberwise_of_maps_to (s:=P) (t:=J) (g:=N) (fun x m => mem_image_of_mem _ m) (fun x => f (N x))
    rw [←h,show D=J.image rep from rfl,sum_image inj,mul_sum]
    apply sum_congr rfl; intro Y m
    rw [sum_congr rfl (fun v vm => congrArg f (show N v=Y from (mem_filter.mp vm).2)),sum_const,
      Nat.nsmul_eq_mul,show (P.filter fun v => N v=Y).card=2 from pairs Y m,(repr _ m).2]
  have count (x : V) (T : Finset V) : (mask G T x).card=∑ v∈T,if x∈N v then 1 else 0 := by
    have eq : mask G T x=T.filter fun v => x∈N v := by ext v; simp [mask,N,and_comm,G.adj_comm x v]
    rw [eq,card_eq_sum_ones,sum_filter]
  have twice (x : V) : (mask G P x).card=2*(mask G D x).card := by
    rw [count,count]; exact double (fun Y => if x∈Y then 1 else 0)
  have pvol := FiveHighParts.induced_volume G P
  have dvol := FiveHighParts.induced_volume G D
  change (∑ x∈P,(mask G P x).card)=2*_ at pvol
  change (∑ x∈D,(mask G D x).card)=2*_ at dvol
  have h := double (fun Y => (Y∩P).card)
  change (∑ x∈P,(mask G P x).card)=2*∑ x∈D,(mask G P x).card at h
  rw [sum_congr (s₁:=D) rfl (fun x _ => twice x),←mul_sum] at h
  exact ⟨D,fun w m => by obtain ⟨y,ym,rfl⟩ := mem_image.mp m; exact (repr _ ym).1,by omega,twice⟩

#print axioms pair_representatives

private theorem one_class_degree (T : Finset V) (q : V)
    (same : ∀ v∈T,G.neighborFinset v=G.neighborFinset q) (x : V) :
    (mask G T x).card=if G.Adj x q then T.card else 0 := by
  classical
  have adj (v) (m : v∈T) : G.Adj x v ↔ G.Adj x q := by
    rw [G.adj_comm x v,G.adj_comm x q,←G.mem_neighborFinset,←G.mem_neighborFinset,same v m]
  by_cases h : G.Adj x q
  · rw [if_pos h,show mask G T x=T from inter_eq_right.mpr (fun v m => (G.mem_neighborFinset _ _).mpr ((adj _ m).mpr h))]
  · rw [if_neg h,show mask G T x=∅ from eq_empty_iff_forall_notMem.mpr (fun v m =>
      h ((adj _ (mem_inter.mp m).2).mp ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1))),card_empty]


private theorem degree_parts (x q : V) (L P T : Finset V) (xl : x∉L)
    (dis : Disjoint P T) (cover : P∪T=(L∪{x})ᶜ) (tc : T.card=3)
    (same : ∀ z∈T,G.neighborFinset z=G.neighborFinset q) (v : V) :
    (mask G L v).card+(if G.Adj v x then 1 else 0)+(mask G P v).card+
      (if G.Adj v q then 3 else 0)=G.degree v := by
  classical
  have sx := one_class_degree G {x} x (fun y m => by rw [mem_singleton.mp m]) v
  have st := one_class_degree G T q same v
  rw [card_singleton] at sx; rw [tc] at st
  rw [←sx,←st,←mask_add G v L {x} (Finset.disjoint_singleton_right.mpr xl),Nat.add_assoc,
    ←mask_add G v P T dis,cover,←mask_add G v (L∪{x}) _ disjoint_compl_right,union_compl]
  simp [mask]

/-- With one root, six low vertices, one triple and otherwise pairs, the low
    set is independent. The triple sees exactly the low vertices missed by
    the root, and the root sees the triple exactly at five attachments. -/
theorem one_triple_low_rows (tri : G.CliqueFree 3) (x q : V) (L P T : Finset V)
    (lc : L.card=6) (dx : G.degree x=8) (low : ∀ l∈L,G.degree l=7)
    (dis : Disjoint P T) (cover : P∪T=(L∪{x})ᶜ) (tc : T.card=3)
    (same : ∀ z∈T,G.neighborFinset z=G.neighborFinset q)
    (pairs : ∀ Y∈P.image (fun v => G.neighborFinset v),(P.filter fun v => G.neighborFinset v=Y).card=2)
    (hits : 5≤(G.neighborFinset x∩L).card) :
    (∀ l∈L,∀ w∈L,¬G.Adj l w) ∧
      G.neighborFinset q∩L=L\G.neighborFinset x ∧
      (G.Adj x q ↔ (G.neighborFinset x∩L).card=5) := by
  classical
  let N := fun v => G.neighborFinset v
  let p := (N x∩L).card
  change 5≤p at hits
  have xl : x∉L := fun m => by have := low x m; omega
  have upper : p≤6 := (card_le_card (inter_subset_right (s₁:=N x) (s₂:=L))).trans_eq lc
  have deg := degree_parts G x q L P T xl dis cover tc same
  have parity := even_neighbours_of_pairs G P pairs
  obtain ⟨kx,hkx⟩ := parity x
  have hx := deg x
  rw [if_neg (G.loopless.irrefl x),dx] at hx
  change p+_+_+_=8 at hx
  have atFive : G.Adj x q ↔ p=5 := by
    by_cases xq : G.Adj x q <;> simp [xq] at hx ⊢ <;> omega
  let M := L\N x
  have miss : M.card+p=6 := by
    have h := card_sdiff_add_card_inter L (N x); rwa [inter_comm L (N x),lc] at h
  have bound : M.card≤1 := by omega
  have noLow (l) (lm : l∈L) (lx : G.Adj x l) : (mask G L l).card=0 := by
    have sub : mask G L l⊆M := fun z zm => mem_sdiff.mpr ⟨(mem_inter.mp zm).2,fun zx =>
      neighbor_independent G tri x l z ((G.mem_neighborFinset _ _).mpr lx) zx ((G.mem_neighborFinset _ _).mp (mem_inter.mp zm).1)⟩
    have h := card_le_card sub
    by_cases five : p=5
    · have lq : ¬G.Adj l q := neighbor_independent G tri x l q ((G.mem_neighborFinset _ _).mpr lx)
        ((G.mem_neighborFinset _ _).mpr (atFive.mpr five))
      obtain ⟨k,hk⟩ := parity l
      have d := deg l; rw [if_pos lx.symm,if_neg lq,low l lm] at d; omega
    · omega
  have ind : Independent G L := by
    intro a am b bm ab
    have contra (v) (m : v∈L) (w) (n : w∈L) (vw : G.Adj v w) : v∈M := by
      apply mem_sdiff.mpr; refine ⟨m,?_⟩; intro vx
      have z := card_eq_zero.mp (noLow v m ((G.mem_neighborFinset _ _).mp vx))
      exact notMem_empty w (z ▸ mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr vw,n⟩ : w∈(∅ : Finset V))
    exact ab.ne (card_le_one.mp bound _ (contra a am b bm ab) _ (contra b bm a am ab.symm))
  refine ⟨ind,?_,atFive⟩
  have equiv (v) (vm : v∈L) : G.Adj q v ↔ ¬G.Adj x v := by
    have zero : mask G L v=∅ := eq_empty_iff_forall_notMem.mpr (fun w m =>
      ind v vm w (mem_inter.mp m).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1))
    obtain ⟨k,hk⟩ := parity v
    have h := deg v; rw [zero,card_empty,low v vm] at h
    rw [G.adj_comm q v,G.adj_comm x v]
    by_cases vx : G.Adj v x <;> by_cases vq : G.Adj v q <;> simp [vx,vq] at h ⊢ <;> omega
  ext l
  simp only [mem_inter,mem_sdiff,G.mem_neighborFinset]
  exact ⟨fun ⟨a,b⟩ => ⟨b,(equiv _ b).mp a⟩,fun ⟨b,a⟩ => ⟨(equiv _ b).mpr a,b⟩⟩

#print axioms one_triple_low_rows

/-- The one-root decomposition is arithmetically incompatible with 85 edges:
    the pair part contributes a multiple of four edges. -/
theorem one_triple_impossible_85 (tri : G.CliqueFree 3) (mass : G.edgeFinset.card=85)
    (x q : V) (L P T : Finset V) (lc : L.card=6) (dx : G.degree x=8) (dq : G.degree q=8)
    (low : ∀ l∈L,G.degree l=7)
    (dis : Disjoint P T) (cover : P∪T=(L∪{x})ᶜ) (tc : T.card=3)
    (same : ∀ z∈T,G.neighborFinset z=G.neighborFinset q)
    (pairs : ∀ Y∈P.image (fun v => G.neighborFinset v),(P.filter fun v => G.neighborFinset v=Y).card=2)
    (hits : 5≤(G.neighborFinset x∩L).card) : False := by
  classical
  let R := (L∪{x})ᶜ
  let p := (mask G L x).card
  change 5≤p at hits
  have xl : x∉L := fun m => by have := low x m; omega
  have upper : p≤6 := (card_le_card (show mask G L x⊆L from inter_subset_right)).trans_eq lc
  obtain ⟨ind,miss,atFive⟩ := one_triple_low_rows G tri x q L P T lc dx low dis cover tc same pairs hits
  have lowZero := independent_zero G L ind
  have ac := (TwinRest85.residual_account_85 G mass {x} L lc (fun u m => (mem_singleton.mp m) ▸ dx) low
    (fun a am b bm => by rw [mem_singleton.mp am,mem_singleton.mp bm]; exact G.loopless.irrefl x)).1
  change (∑ v∈R,(mask G R v).card)+16*({x} : Finset V).card=86+(∑ l∈L,(mask G L l).card)+2*(∑ u∈{x},(mask G L u).card) at ac
  rw [card_singleton,sum_singleton,lowZero] at ac
  change (∑ v∈R,(mask G R v).card)+16*1=86+0+2*p at ac
  have indT : Independent G T := fun v vm w wm vw =>
    G.loopless.irrefl w ((G.mem_neighborFinset w w).mp ((same v vm).trans (same w wm).symm ▸ (G.mem_neighborFinset v w).mpr vw))
  have triZero := independent_zero G T indT
  obtain ⟨D,_,edges,_⟩ := pair_representatives G P pairs
  have pv := FiveHighParts.induced_volume G P
  change (∑ w∈P,(mask G P w).card)=2*(G.induce (P : Set V)).edgeFinset.card at pv
  have qrow (w) (wm : w∈T) : (mask G P w).card=(mask G P q).card := congrArg
    (fun Y : Finset V => (Y∩P).card) (same w wm)
  have tot := volume_union G P T dis
  change (∑ v∈P∪T,(mask G (P∪T) v).card)=_ at tot
  rw [show P∪T=R from cover,triZero,sum_congr (s₁:=T) rfl qrow,sum_const,Nat.nsmul_eq_mul,tc,pv,edges] at tot
  have ml : (mask G L q).card+p=6 := by
    change (G.neighborFinset q∩L).card+p=6
    rw [miss]; have h := card_sdiff_add_card_inter L (G.neighborFinset x)
    rwa [inter_comm L (G.neighborFinset x),lc] at h
  have deg := degree_parts G x q L P T xl dis cover tc same q
  rw [if_neg (G.loopless.irrefl q),dq,G.adj_comm q x] at deg
  change G.Adj x q ↔ p=5 at atFive
  by_cases five : p=5
  · rw [if_pos (atFive.mpr five)] at deg; omega
  · rw [if_neg (fun h => five (atFive.mp h))] at deg; omega

#print axioms one_triple_impossible_85

/-- In the minimum-seven fourteen-row branch, a counterexample has exactly
    two unique full vertices. The other fourteen full vertices form four
    pairs and two triples; all six low rows are distinct. -/
theorem two_roots_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (floor : ∀ v,7≤G.degree v) (types : 14≤(univ.image (fun v => G.neighborFinset v)).card)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let N := fun v => G.neighborFinset v
    let L := univ.filter fun v => G.degree v=7
    let U := univ.filter fun a => G.degree a=8 ∧ ∀ v,N v=N a → v=a
    let R := (L∪U)ᶜ
    U.card=2 ∧ (L.image N).card=6 ∧ (R.image N).card=6 ∧
      ((R.image N).filter fun Y => (R.filter fun v => N v=Y).card=3).card=2 := by
  classical
  intro N L U R
  let J := R.image N
  let F (Y : Finset V) := R.filter fun v => N v=Y
  let K := J.filter fun Y => (F Y).card=3
  obtain ⟨lo,hi⟩ := FiveBlocks85.at_most_two_roots_85 G sat order mass cap floor types bad
  change 1≤U.card at lo; change U.card≤2 at hi
  obtain ⟨_,lows,jc,kc⟩ := FiveBlocks85.remaining_row_counts_85 G sat order mass cap floor types bad
  change (L.image N).card=6 at lows; change J.card+U.card=8 at jc; change K.card=U.card at kc
  have lc : L.card=6 := six_sevens G order mass cap floor
  have low (l) (m : l∈L) : G.degree l=7 := (mem_filter.mp m).2
  have two : U.card=2 := by
    by_contra n
    have one : U.card=1 := by omega
    obtain ⟨x,ux⟩ := card_eq_one.mp one
    have xm : x∈U := ux.symm ▸ mem_singleton_self x
    have dx : G.degree x=8 := (mem_filter.mp xm).2.1
    obtain ⟨Y,only⟩ := card_eq_one.mp (kc.trans one)
    have ym : Y∈K := only.symm ▸ mem_singleton_self Y
    obtain ⟨q,qr,nq⟩ := mem_image.mp (show Y∈J from (mem_filter.mp ym).1)
    let T := F Y
    let P := R\T
    have tr : T⊆R := filter_subset _ _
    have tc : T.card=3 := (mem_filter.mp ym).2
    have dq : G.degree q=8 := by
      have ne : G.degree q≠7 := fun h => mem_compl.mp qr (mem_union_left U (mem_filter.mpr ⟨mem_univ _,h⟩))
      have := cap q; have := floor q; omega
    have same (v) (m : v∈T) : N v=N q := (mem_filter.mp m).2.trans nq.symm
    have twins : ∀ v∈R,∃ z∈R,z≠v ∧ N z=N v := residual_twins G cap floor
    have pairs (Z) (zm : Z∈P.image N) : (P.filter fun v => N v=Z).card=2 := by
      obtain ⟨v,vm,rfl⟩ := mem_image.mp zm
      obtain ⟨vr,vt⟩ := mem_sdiff.mp vm
      have ne : N v≠Y := fun e => vt (mem_filter.mpr ⟨vr,e⟩)
      have nj : N v∈J := mem_image_of_mem N vr
      have nt : (F (N v)).card≠3 := fun h => ne (mem_singleton.mp (only ▸ (show N v∈K from mem_filter.mpr ⟨nj,h⟩)))
      have up := RowBound85.twin_cap_85 G sat.prop order mass cap bad v (F (N v)) (fun _ m => (mem_filter.mp m).2)
      obtain ⟨z,zr,zv,eq⟩ := twins v vr
      have sub : ({z,v} : Finset V)⊆F (N v) := insert_subset (mem_filter.mpr ⟨zr,eq⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨vr,rfl⟩))
      have lb := card_le_card sub; rw [card_pair zv] at lb
      have whole : (P.filter fun t => N t=N v)=F (N v) := by
        ext t; simp only [P,F,T,mem_filter,mem_sdiff]
        constructor
        · rintro ⟨⟨m,_⟩,e⟩; exact ⟨m,e⟩
        · rintro ⟨m,e⟩; exact ⟨⟨m,fun h => ne (e.symm.trans h.2)⟩,e⟩
      rw [whole]; omega
    have hits : 5≤(N x∩L).card := by
      obtain ⟨_,_,_,opts⟩ := (LargeRows85.singleton_frontier_85 G sat order mass cap floor types bad).2.2.2.2 x xm
      rcases opts with h|h
      · exact (show (N x∩L).card=5 from h.1).ge
      · exact (show (N x∩L).card=6 from h.1).ge.trans' (by decide)
    have split : P∪T=(L∪{x})ᶜ := by rw [←ux]; exact sdiff_union_of_subset tr
    exact one_triple_impossible_85 G sat.prop mass x q L P T lc dx dq low sdiff_disjoint split tc same pairs hits
  exact ⟨two,lows,show J.card=6 by omega,kc.trans two⟩

#print axioms two_roots_85

/-- Deleting four pairs of full twins leaves an induced graph with 21 modulo
    four edges. Every vertex keeps its degree parity after these deletions. -/
theorem four_pair_complement_85 (mass : G.edgeFinset.card=85) (P : Finset V) (pc : P.card=8)
    (full : ∀ v∈P,G.degree v=8)
    (pairs : ∀ Y∈P.image (fun v => G.neighborFinset v),(P.filter fun v => G.neighborFinset v=Y).card=2) :
    ∃ D⊆P,(G.induce (Pᶜ : Finset V)).edgeFinset.card=21+4*(G.induce (D : Set V)).edgeFinset.card ∧
      ∀ v,G.degree v=(G.neighborFinset v∩Pᶜ).card+2*(G.neighborFinset v∩D).card := by
  classical
  obtain ⟨D,sub,m,twice⟩ := pair_representatives G P pairs
  have h (v) : G.degree v=(mask G Pᶜ v).card+(mask G P v).card := by
    rw [←mask_add G v Pᶜ P disjoint_compl_left,show Pᶜ∪P=univ by rw [union_comm,union_compl]]; simp [mask]
  refine ⟨D,sub,?_,fun v => (h v).trans (congrArg ((mask G Pᶜ v).card+·) (twice v))⟩
  have t := volume_union G Pᶜ P disjoint_compl_left
  rw [show Pᶜ∪P=univ by rw [union_comm,union_compl]] at t
  have all (v : V) : (mask G univ v).card=G.degree v := by simp [mask]
  rw [sum_congr rfl (fun v _ => all v),G.sum_degrees_eq_twice_card_edges,mass] at t
  have ps := FiveHighParts.induced_volume G P
  have cs := FiveHighParts.induced_volume G Pᶜ
  change (∑ v∈P,(mask G P v).card)=2*(G.induce (P : Set V)).edgeFinset.card at ps
  change (∑ v∈Pᶜ,(mask G Pᶜ v).card)=2*(G.induce (Pᶜ : Finset V)).edgeFinset.card at cs
  have degrees := sum_congr (s₁:=P) rfl (fun v _ => h v)
  rw [sum_congr (s₁:=P) rfl full,sum_const,Nat.nsmul_eq_mul,pc,sum_add_distrib] at degrees
  omega

#print axioms four_pair_complement_85

/-- The four pairs singled out by the remaining H3 configuration satisfy the
    complement congruence on the original graph, with parity at every vertex. -/
theorem two_root_core_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (floor : ∀ v,7≤G.degree v) (types : 14≤(univ.image (fun v => G.neighborFinset v)).card)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let N := fun v => G.neighborFinset v
    let L := univ.filter fun v => G.degree v=7
    let U := univ.filter fun a => G.degree a=8 ∧ ∀ v,N v=N a → v=a
    let R := (L∪U)ᶜ
    let K := (R.image N).filter fun Y => (R.filter fun v => N v=Y).card=3
    let T := R.filter fun v => N v∈K
    let P := R\T
    U.card=2 ∧ K.card=2 ∧ T.card=6 ∧ P.card=8 ∧
      ∃ D⊆P,(G.induce (Pᶜ : Finset V)).edgeFinset.card=21+4*(G.induce (D : Set V)).edgeFinset.card ∧
        ∀ v,G.degree v=(N v∩Pᶜ).card+2*(N v∩D).card := by
  classical
  intro N L U R K T P
  let J := R.image N
  let F (Y : Finset V) := R.filter fun v => N v=Y
  obtain ⟨uc,_,jc,kc⟩ := two_roots_85 G sat order mass cap floor types bad
  change U.card=2 at uc; change J.card=6 at jc; change K.card=2 at kc
  have lc : L.card=6 := six_sevens G order mass cap floor
  have lu : Disjoint L U := Finset.disjoint_left.mpr fun v lm um => by
    have l : G.degree v=7 := (mem_filter.mp lm).2
    have u : G.degree v=8 := (mem_filter.mp um).2.1
    omega
  have rc : R.card=14 := by change (L∪U)ᶜ.card=14; rw [card_compl,order,card_union_of_disjoint lu,lc,uc]
  have tc : T.card=6 := by
    have count := sum_fiberwise_of_maps_to (s:=T) (t:=K) (g:=N) (fun v m => (mem_filter.mp m).2) (fun _ => (1:ℕ))
    simp only [sum_const,Nat.nsmul_eq_mul,mul_one] at count
    have three (Y) (ym : Y∈K) : (T.filter fun v => N v=Y).card=3 := by
      have eq : (T.filter fun v => N v=Y)=F Y := by
        ext v; simp only [T,F,mem_filter]; constructor
        · rintro ⟨⟨m,_⟩,e⟩; exact ⟨m,e⟩
        · rintro ⟨m,e⟩; exact ⟨⟨m,e ▸ ym⟩,e⟩
      rw [eq]; exact (mem_filter.mp ym).2
    rw [sum_congr rfl three,sum_const,Nat.nsmul_eq_mul,kc] at count; omega
  have pc : P.card=8 := by change (R\T).card=8; rw [card_sdiff_of_subset (filter_subset _ _),rc,tc]
  have full (v) (m : v∈P) : G.degree v=8 := by
    have vr := (mem_sdiff.mp m).1
    have ne : G.degree v≠7 := fun h => mem_compl.mp vr (mem_union_left U (mem_filter.mpr ⟨mem_univ _,h⟩))
    have := floor v; have := cap v; omega
  have twins : ∀ v∈R,∃ z∈R,z≠v ∧ N z=N v := residual_twins G cap floor
  have pairs (Y) (ym : Y∈P.image N) : (P.filter fun t => N t=Y).card=2 := by
    obtain ⟨v,vm,rfl⟩ := mem_image.mp ym
    obtain ⟨vr,vt⟩ := mem_sdiff.mp vm
    have nk : N v∉K := fun e => vt (mem_filter.mpr ⟨vr,e⟩)
    have eq : (P.filter fun t => N t=N v)=F (N v) := by
      ext t; simp only [P,T,F,mem_sdiff,mem_filter]; constructor
      · rintro ⟨⟨m,_⟩,e⟩; exact ⟨m,e⟩
      · rintro ⟨m,e⟩; exact ⟨⟨m,fun h => nk (e ▸ h.2)⟩,e⟩
    have not3 : (F (N v)).card≠3 := fun n => nk (mem_filter.mpr ⟨mem_image_of_mem N vr,n⟩)
    have up := RowBound85.twin_cap_85 G sat.prop order mass cap bad v (F (N v)) (fun _ m => (mem_filter.mp m).2)
    obtain ⟨w,wm,ne,same⟩ := twins v vr
    have sub : ({w,v} : Finset V)⊆F (N v) := insert_subset (mem_filter.mpr ⟨wm,same⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨vr,rfl⟩))
    have lo := card_le_card sub; rw [card_pair ne] at lo; rw [eq]; omega
  exact ⟨uc,kc,tc,pc,four_pair_complement_85 G mass P pc full pairs⟩

#print axioms two_root_core_85

end Erdos23AdjacentNine.OneTriple85
