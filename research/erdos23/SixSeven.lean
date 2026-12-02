import SevenTransversal

/-! Six common nonneighbours with seven edges. A possible obstruction
would contain a pentagon all of whose vertices have ambient degree eight.
The two root neighbourhoods together rule out that pentagon at 84 edges. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SixSeven
open private mask mask_add internal_sum Independent neighbor_independent general_cut mono
  FiveHighParts.induced_volume from AdjacentNine
open private FullCycle.flip FullCycle.diag FullCycle.cross from FullCycle
open private TenFlip.flip_block from TenFlip
open private NineCover.proper NineCover.six_outside from NineReroot
open private SparseCycle.color_gap from SparseCycle
open FullCycle
variable {V : Type*} [Fintype V] (G : SimpleGraph V)
-- Under the pentagon reconstruction the projected graph on one root
-- side is connected: it has no isolated vertex and any two edges
-- have adjacent endpoints on a five-cycle.
private theorem side_deficit (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (cap : ∀ x,G.degree x≤8) {u v : V}
    (uv : G.Adj u v) (f : Fin 5 → V)
    (away : ∀ i, ¬G.Adj u (f i) ∧ ¬G.Adj v (f i)) (full : ∀ i,G.degree (f i)=8)
    (cycle : ∀ i j,step i j=true → G.Adj (f i) (f j)) :
    5≤∑ i∈insert u ((G.neighborFinset u).erase v),(8-G.degree i) := by
  classical
  let K := ({u,v}:Finset V)ᶜ
  let S := (G.neighborFinset u).erase v
  have sc : S.card+1=G.degree u := by
    dsimp [S]; rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr uv),G.card_neighborFinset_eq_degree]
    have pos := card_pos.mpr ⟨v,(G.mem_neighborFinset _ _).mpr uv⟩
    rw [G.card_neighborFinset_eq_degree] at pos
    omega
  have us : u∉S := fun h => G.loopless.irrefl u ((G.mem_neighborFinset _ _).mp (mem_erase.mp h).2)
  have sk : S⊆K := by
    intro x xs
    simp only [K,mem_compl,mem_insert,mem_singleton,not_or]
    exact ⟨fun e => us (e ▸ xs),(mem_erase.mp xs).1⟩
  obtain ⟨tag,rep,rel⟩ := full_pentagon_reconstruction G sat order uv f away full cycle
  let A (x : V) := G.neighborFinset (f (tag x))
  let L : SimpleGraph V := ⟨fun x y => step (tag x) (tag y)=true,
    ⟨fun x y h => (FullCycle.flip (tag x) (tag y)) ▸ h⟩,⟨fun x => by simp [FullCycle.diag]⟩⟩
  let _ : DecidableRel L.Adj := fun a b => Classical.propDecidable (L.Adj a b)
  let J (x : V) := L.neighborFinset x∩S
  have same (x : V) : A x∩S=J x := by
    ext y
    by_cases ys : y∈S
    · simpa [A,J,ys,L] using rep (tag x) y (sk ys)
    · simp [J,ys]
  have row (x) (xs : x∈S) : G.degree x+(J x).card=9 := by
    have ux : G.Adj u x := (G.mem_neighborFinset _ _).mp (mem_erase.mp xs).2
    have vx : ¬G.Adj v x := neighbor_independent G sat.prop u v x
      ((G.mem_neighborFinset _ _).mpr uv) ((G.mem_neighborFinset _ _).mpr ux)
    have ua : u∉A x := fun h => (away (tag x)).1 ((G.mem_neighborFinset _ _).mp h).symm
    have va : v∉A x := fun h => (away (tag x)).2 ((G.mem_neighborFinset _ _).mp h).symm
    have neigh : G.neighborFinset x=insert u (A x\S) := by
      ext y
      by_cases yu : y=u
      · subst y; simp [ux.symm]
      by_cases yv : y=v
      · subst y; simp [uv.ne.symm,va,show ¬G.Adj x v from fun h => vx h.symm]
      have yk : y∈K := by simp [K,yu,yv]
      have sy : y∈S ↔ G.Adj u y := by simp [S,yv]
      have ay : y∈A x ↔ step (tag x) (tag y)=true := (G.mem_neighborFinset _ _).trans (rep (tag x) y yk)
      simpa [yu,ay,sy,ux,vx] using rel x (sk xs) y yk
    have cnt := congrArg card neigh
    rw [G.card_neighborFinset_eq_degree,card_insert_of_notMem (fun h => ua (mem_sdiff.mp h).1)] at cnt
    have partition := card_sdiff_add_card_inter (A x) S
    rw [same,show (A x).card=8 by simpa [A] using full (tag x)] at partition
    omega
  let H := L.induce (S:Set V)
  have noIso (a : S) : ∃ b : S,H.Adj a b := by
    have h := row a a.prop
    have := cap a
    obtain ⟨b,bm⟩ := card_pos.mp (show 0<(J a).card by omega)
    exact ⟨⟨b,(mem_inter.mp bm).2⟩,(L.mem_neighborFinset _ _).mp (mem_inter.mp bm).1⟩
  by_cases non : S.Nonempty
  · have conn : H.Connected := by
      obtain ⟨x,hx⟩ := non
      let _ : Nonempty (↥(S : Set V)) := ⟨⟨x,hx⟩⟩
      constructor
      intro a c
      obtain ⟨b,ab⟩ := noIso a
      obtain ⟨d,cd⟩ := noIso c
      rcases FullCycle.cross _ _ _ _ ab cd with ac|ad|bc|bd
      · exact (show H.Adj a c from ac).reachable
      · exact (show H.Adj a d from ad).reachable.trans cd.symm.reachable
      · exact ab.reachable.trans (show H.Adj b c from bc).reachable
      · exact (ab.reachable.trans (show H.Adj b d from bd).reachable).trans cd.symm.reachable
    have edges := conn.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,H.card_edgeSet] at edges
    change Fintype.card S ≤ H.edgeFinset.card+1 at edges
    rw [Fintype.card_coe] at edges
    have volume : (∑ x∈S,(J x).card)=2*H.edgeFinset.card := by
      simpa only [J,H,FiveHighParts.attachments] using FiveHighParts.induced_volume L S
    have tally := sum_congr (s₁:=S) rfl fun x hx => row x hx
    rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,volume] at tally
    have all := sum_congr (s₁:=S) rfl fun x _ => Nat.sub_add_cancel (cap x)
    rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at all
    change 5≤∑ i∈insert u S,(8-G.degree i)
    rw [sum_insert us]
    have := cap u
    omega
  · have emp := not_nonempty_iff_eq_empty.mp non
    rw [emp,card_empty] at sc
    change 5≤∑ i∈insert u S,(8-G.degree i)
    simp [emp,←sc]

/-- A full-degree pentagon outside the neighbourhoods of adjacent roots
costs at least five degree deficits on each root side. -/
theorem full_pentagon_at_most_83 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (cap : ∀ x,G.degree x≤8) {u v : V}
    (uv : G.Adj u v) (f : Fin 5 → V)
    (away : ∀ i, ¬G.Adj u (f i) ∧ ¬G.Adj v (f i)) (full : ∀ i,G.degree (f i)=8)
    (cycle : ∀ i j,FullCycle.step i j=true → G.Adj (f i) (f j)) :
    G.edgeFinset.card≤83 := by
  classical
  let A := insert u ((G.neighborFinset u).erase v)
  let B := insert v ((G.neighborFinset v).erase u)
  let d (i : V) := 8-G.degree i
  have a : 5≤∑ i∈A,d i := side_deficit G sat order cap uv f away full cycle
  have b : 5≤∑ i∈B,d i := side_deficit G sat order cap uv.symm f (fun i => ⟨(away i).2,(away i).1⟩) full cycle
  have dis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x xa xb
    rcases mem_insert.mp xa with rfl|xm <;> rcases mem_insert.mp xb with eq|xn
    · exact uv.ne eq
    · exact (mem_erase.mp xn).1 rfl
    · exact (mem_erase.mp xm).1 eq
    · exact neighbor_independent G sat.prop x u v
        ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_erase.mp xm).2).symm)
        ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_erase.mp xn).2).symm) uv
  have budget := sum_le_sum_of_subset (f:=d) (subset_univ (A∪B))
  rw [sum_union dis] at budget
  have total := sum_congr (s₁:=(univ : Finset V)) rfl fun x _ => show d x+G.degree x=8 from Nat.sub_add_cancel (cap x)
  rw [sum_add_distrib,G.sum_degrees_eq_twice_card_edges,sum_const,card_univ,order,Nat.nsmul_eq_mul] at total
  omega

#print axioms full_pentagon_at_most_83

open private loss_on_union from AdjacentNine

-- In a six-vertex triangle-free graph with at least seven edges,
-- a vertex sees at least three others. Colour its neighbours together.
-- The other colour contains at most one edge, disjoint from the vertex.
private theorem seven_shape (ht : G.CliqueFree 3) (R : Finset V) (six : R.card=6)
    (seven : 7≤(G.induce (R:Set V)).edgeFinset.card)
    (bad : ¬∃ c : V → Bool,∀ a∈R,∀ b∈R,G.Adj a b → c a≠c b) :
    (∃ c : V → Bool,lossOn G R c=2) ∧
    ∃ f : Fin 5 → V,(∀ i,f i∈R) ∧ ∀ i j,FullCycle.step i j=true → G.Adj (f i) (f j) := by
  classical
  have high : ∃ z∈R,3≤(mask G R z).card := by
    by_contra! h
    have ub := sum_le_sum (s:=R) (fun z zm => Nat.le_of_lt_succ (h z zm))
    have vol : (∑ i∈R,(mask G R i).card)=2*(G.induce (R:Set V)).edgeFinset.card := FiveHighParts.induced_volume G R
    rw [sum_const,six,Nat.nsmul_eq_mul,vol] at ub
    omega
  obtain ⟨z,zm,hi⟩ := high
  let I := mask G R z
  let W := R\I
  have sub : I⊆R := inter_subset_right
  have ind : Independent G I := fun a am b bm => neighbor_independent G ht z a b (mem_inter.mp am).1 (mem_inter.mp bm).1
  have cover : I∪W=R := (union_comm ..).trans (sdiff_union_of_subset sub)
  have zw : z∈W := mem_sdiff.mpr ⟨zm,fun m => G.loopless.irrefl z ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)⟩
  have zn (x) (xm : x∈W) : ¬G.Adj z x := fun e => (mem_sdiff.mp xm).2
    (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,(mem_sdiff.mp xm).1⟩)
  have notInd : ¬Independent G W := fun iw => bad ⟨_,cover ▸ NineCover.proper G I W ind iw⟩
  change ¬∀ a∈W,∀ b∈W,¬G.Adj a b at notInd
  push Not at notInd
  obtain ⟨p,pw,q,qw,pq⟩ := notInd
  have zp : z≠p := fun h => zn q qw (h ▸ pq)
  have zq : z≠q := fun h => zn p pw (h ▸ pq.symm)
  have zpq : z∉({p,q}:Finset V) := by simp [zp,zq]
  have wc : W.card≤3 := by
    change 3≤I.card at hi
    dsimp only [W]; rw [card_sdiff_of_subset sub,six]; omega
  have ws : W={z,p,q} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset zw (insert_subset pw (singleton_subset_iff.mpr qw)))
    rw [card_insert_of_notMem zpq,card_pair pq.ne]; exact wc
  let c (x : V) := decide (x∈I)
  have t (x) (xm : x∈I) : c x=true := by simp [c,xm]
  have fl (x) (xm : x∈W) : c x=false := by simp [c,(mem_sdiff.mp xm).2]
  have cI : lossOn G I c=0 := sum_eq_zero fun a am => sum_eq_zero fun b bm => by simp [mono,ind a am b bm]
  have cW : lossOn G W c=2 := by
    change (∑ x∈W,∑ y∈W,mono G c x y)=2
    have n := zn p pw
    have m := zn q qw
    rw [ws]
    simp only [sum_insert zpq,sum_insert (show p∉({q}:Finset V) by simpa using pq.ne),sum_singleton]
    simp [mono,pq,pq.symm,n,m,show ¬G.Adj p z from fun e => n e.symm,
      show ¬G.Adj q z from fun e => m e.symm,fl z zw,fl p pw,fl q qw]
  have bound : lossOn G R c=2 := by
    rw [←cover,loss_on_union G I W disjoint_sdiff,cI,cW]
    have empty : (∑ x∈W,∑ y∈I,mono G c x y)=0 :=
      sum_eq_zero fun x xm => sum_eq_zero fun y ym => by simp [mono,fl x xm,t y ym]
    omega
  have both {s t : V} (st : G.Adj s t) (tw : t∈W) (parts : W={z,s,t}) :
      ∃ i∈I,G.Adj z i ∧ G.Adj s i := by
    by_contra! gap
    exact bad (SparseCycle.color_gap G ht R I ind parts st (zn t tw) gap)
  obtain ⟨a,am,za,pa⟩ := both pq qw ws
  have flipW : W={z,q,p} := by rw [ws,pair_comm p q]
  obtain ⟨b,bm,zb,qb⟩ := both pq.symm pw flipW
  let f : Fin 5 → V := ![z,a,p,q,b]
  refine ⟨⟨c,bound⟩,f,?_,?_⟩
  · intro i
    fin_cases i <;> first | exact zm | exact sub am | exact sub bm | exact (mem_sdiff.mp pw).1 | exact (mem_sdiff.mp qw).1
  · intro i j
    fin_cases i <;> fin_cases j <;> simp +decide [f,za,za.symm,pa,pa.symm,pq,pq.symm,qb,qb.symm,zb,zb.symm]

private theorem forced_pentagon (ht : G.CliqueFree 3) (cap : ∀ x,G.degree x≤8) (u v : V)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 → 7≤(G.induce (R:Set V)).edgeFinset.card →
    ∃ f : Fin 5 → V,(∀ i,f i∈R) ∧ (∀ i,G.degree (f i)=8) ∧
      ∀ i j,FullCycle.step i j=true → G.Adj (f i) (f j) := by
  classical
  intro R six seven
  let W := G.neighborFinset u∪G.neighborFinset v
  have notProper : ¬∃ c : V → Bool,∀ a∈R,∀ b∈R,G.Adj a b → c a≠c b := by
    intro proper
    have pre := NineCover.six_outside G ht cap u v bad six proper
    change 2*(G.induce (R:Set V)).edgeFinset.card+(∑ x∈R,(8-G.degree x))≤12 at pre
    omega
  obtain ⟨⟨c,one⟩,f,inside,cycle⟩ := seven_shape G ht R six seven notProper
  let rootColor (x : V) := decide (x∈G.neighborFinset u)
  have ind (z : V) : Independent G (G.neighborFinset z) := fun a am b bm => neighbor_independent G ht z a b am bm
  have proper : ∀ a∈W,∀ b∈W,G.Adj a b → rootColor a≠rootColor b :=
    NineCover.proper G _ _ (ind u) (ind v)
  obtain ⟨g,loss⟩ := TenFlip.flip_block G R W disjoint_compl_left c rootColor proper
  have whole : R∪W=univ := (union_comm ..).trans (union_compl W)
  rw [whole,one,internal_sum G W R] at loss
  have low : 34<lossOn G univ g := Nat.lt_of_not_ge (fun h => bad ⟨g,h⟩)
  let B := univ.filter (fun i => g i=true)
  have eq : (fun i => decide (i∈B))=g := by funext i; simp [B]
  have parity := general_cut G B
  rw [eq] at parity
  have deg (i) : (mask G R i).card+(mask G W i).card=G.degree i := by
    rw [←mask_add G i R W disjoint_compl_left,whole]; simp [mask]
  have total := sum_congr (s₁:=R) rfl (fun i _ => show (mask G R i).card+(mask G W i).card+(8-G.degree i)=8 by
    rw [deg]; exact Nat.add_sub_of_le (cap i))
  have vol : (∑ i∈R,(mask G R i).card)=2*(G.induce (R:Set V)).edgeFinset.card := FiveHighParts.induced_volume G R
  rw [sum_add_distrib,sum_add_distrib,vol,sum_const,six,Nat.nsmul_eq_mul] at total
  have zero : (∑ i∈R,(8-G.degree i))=0 := by omega
  exact ⟨f,inside,fun i => by have := (sum_eq_zero_iff.mp zero) (f i) (inside i); have := cap (f i); omega,cycle⟩

/-- At 84 or more edges the seven-edge case for six residual vertices
also meets the seventeen-edge deletion target. -/
theorem six_seven_neighbourhood_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : 84≤G.edgeFinset.card) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 → 7≤(G.induce (R:Set V)).edgeFinset.card → ∃ c : V → Bool,lossOn G univ c≤34 := by
  intro R six seven
  by_contra bad
  obtain ⟨f,inside,full,cycle⟩ := forced_pentagon G sat.prop cap u v bad six seven
  have away (i) : ¬G.Adj u (f i) ∧ ¬G.Adj v (f i) := by simpa [R] using inside i
  have bound := full_pentagon_at_most_83 G sat order cap uv f away full cycle
  omega

#print axioms six_seven_neighbourhood_cut

open private mask_disjoint hits insert_loss from AdjacentNine

-- Put one residual vertex in its cheaper root colour and flip the
-- remaining proper block. A strict improvement of a single ordered
-- edge suffices because the total loss is even.
theorem six_vertex_attachment_cut (ht : G.CliqueFree 3) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let R := (A∪B)ᶜ
    R.card=6 → ∀ z∈R, (∃ c : V → Bool,∀ i∈R.erase z,∀ j∈R.erase z,G.Adj i j → c i≠c j) →
    let e := (G.induce (R:Set V)).edgeFinset.card
    let d := fun i => 8-G.degree i
    21≤2*e+(∑ i∈R,d i)+d z+2*max (G.neighborFinset z∩A).card (G.neighborFinset z∩B).card →
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro A B R six z zr hp e d threshold
  obtain ⟨f,proper⟩ := hp
  let W := A∪B
  let T := R.erase z
  let a := (mask G A z).card
  let b := (mask G B z).card
  change 21≤2*e+(∑ i∈R,d i)+d z+2*max a b at threshold
  let c (i : V) := decide (i∈A)
  have sep : Disjoint A B := by simpa [A,B,mask] using mask_disjoint G ht univ uv
  have nfree (x) : Independent G (G.neighborFinset x) := fun i im j jm => neighbor_independent G ht x i j im jm
  have clean := NineCover.proper G A B (nfree u) (nfree v)
  have zero : lossOn G W c=0 := sum_eq_zero fun i im => sum_eq_zero fun j jm => by
    by_cases ij : G.Adj i j
    · exact if_neg (fun p => clean i im j jm ij p.2)
    · exact if_neg (fun p => ij p.1)
  have count (t : Bool) : hits G W c z t=if t then a else b := by
    unfold hits
    rw [sum_boole]
    have yes (i) (im : i∈A) : c i=true := by simp [c,im]
    have no (i) (im : i∈B) : c i=false := by simp [c,show i∉A from fun ai => Finset.disjoint_left.mp sep ai im]
    have sets : W.filter (fun i => G.Adj z i ∧ t=c i)=if t then mask G A z else mask G B z := by
      ext i
      by_cases ai : i∈A
      · have bi : i∉B := Finset.disjoint_left.mp sep ai
        cases t <;> simp [W,mask,yes i ai,ai,bi]
      · by_cases bi : i∈B
        · cases t <;> simp [W,mask,no i bi,ai,bi]
        · cases t <;> simp [W,mask,ai,bi]
    cases t <;> exact congrArg card sets
  let t := decide (a≤b)
  have cheap : hits G W c z t=min a b := by
    rw [count]
    by_cases h : a≤b <;> simp [t,h,Nat.min_def]
  have out : z∉W := mem_compl.mp zr
  have cost := insert_loss G W c z out t
  rw [zero,cheap,zero_add] at cost
  have st : Disjoint (insert z W) T := disjoint_insert_left.mpr
    ⟨notMem_erase _ _,disjoint_compl_right.mono_right (erase_subset ..)⟩
  have allR : insert z T=R := insert_erase zr
  have whole : (insert z W)∪T=univ := by
    calc
      (insert z W)∪T = W∪insert z T := by ext i; simp only [mem_union,mem_insert,or_left_comm,or_assoc]
      _ = univ := by rw [allR]; exact union_compl _
  obtain ⟨g,loss⟩ := TenFlip.flip_block G (insert z W) T st (Function.update c z t) f proper
  rw [whole,cost] at loss
  have cover : W∪R=univ := union_compl _
  have deg (i) : (mask G W i).card+(mask G R i).card=G.degree i := by
    rw [←mask_add G i W R disjoint_compl_right,cover]; simp [mask]
  have star : (mask G W z).card=a+b := mask_add G z A B sep
  have rz := deg z
  have fullz : d z+G.degree z=8 := Nat.sub_add_cancel (cap z)
  have total := sum_congr (s₁:=R) rfl fun i _ => show (mask G W i).card+(mask G R i).card+d i=8 by
    rw [deg]; exact Nat.add_sub_of_le (cap i)
  have volume : (∑ i∈R,(mask G R i).card)=2*e := FiveHighParts.induced_volume G R
  rw [sum_add_distrib,sum_add_distrib,volume,sum_const,six,Nat.nsmul_eq_mul] at total
  have er := sum_erase_add (s:=R) (fun i => (mask G W i).card) zr
  have zsame : mask G T z=mask G R z := by
    ext i
    by_cases iz : i=z
    · subst i; simp [T,mask]
    · simp [T,mask,iz]
  have cross := internal_sum G T (insert z W)
  rw [sum_insert out,zsame,internal_sum G W T] at cross
  change (∑ i∈T,(mask G W i).card)+(mask G W z).card=(∑ i∈R,(mask G W i).card) at er
  have parity := general_cut G (univ.filter (fun i => g i=true))
  rw [show (fun i => decide (i∈univ.filter (fun j => g j=true)))=g by funext i; simp] at parity
  refine ⟨g,?_⟩
  by_cases h : a≤b
  · rw [Nat.min_eq_left h] at loss; rw [Nat.max_eq_right h] at threshold; omega
  · have h' := Nat.le_of_not_ge h
    rw [Nat.min_eq_right h'] at loss; rw [Nat.max_eq_left h'] at threshold; omega

#print axioms six_vertex_attachment_cut

/-- In the exactly-six-edge case, a proper residual colouring forces
all six degrees to be eight in an obstruction. Each vertex has at
most four neighbours in either root neighbourhood. -/
theorem bipartite_six_edge_obstruction (ht : G.CliqueFree 3) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let R := (A∪B)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=6 →
    (∃ c : V → Bool,∀ i∈R,∀ j∈R,G.Adj i j → c i≠c j) →
    (¬∃ c : V → Bool,lossOn G univ c≤34) →
    ∀ z∈R,G.degree z=8 ∧ (G.neighborFinset z∩A).card≤4 ∧ (G.neighborFinset z∩B).card≤4 := by
  classical
  intro A B R six e proper bad z zr
  have sum := NineCover.six_outside G ht cap u v bad six proper
  change 2*(G.induce (R:Set V)).edgeFinset.card+(∑ i∈R,(8-G.degree i))≤12 at sum
  rw [e] at sum
  have zd := single_le_sum (f:=fun i => 8-G.degree i) (fun _ _ => Nat.zero_le _) zr
  have cz := cap z
  refine ⟨by omega,?_⟩
  obtain ⟨f,ok⟩ := proper
  have rest : ∃ c : V → Bool,∀ i∈R.erase z,∀ j∈R.erase z,G.Adj i j → c i≠c j :=
    ⟨f,fun i im j jm => ok i (mem_erase.mp im).2 j (mem_erase.mp jm).2⟩
  have bound := fun h => bad (six_vertex_attachment_cut G ht cap uv six z zr rest h)
  change ¬21≤2*(G.induce (R:Set V)).edgeFinset.card+(∑ i∈R,(8-G.degree i))+(8-G.degree z)+
    2*max (G.neighborFinset z∩A).card (G.neighborFinset z∩B).card at bound
  rw [e] at bound
  omega

#print axioms bipartite_six_edge_obstruction

end Erdos23AdjacentNine.SixSeven
