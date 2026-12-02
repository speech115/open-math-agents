import TwinPathCut

/-! An edge and its unique possible induced-matching partner localise a pentagon
in the degree-eight core, even after removing a vertex. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.CorePentagons
variable {V : Type*} [Fintype V] (G : SimpleGraph V)
open private neighbor_independent from AdjacentNine

/-- A simple cyclic list, in the displayed order. -/
def Five (u v x y z : V) : Prop := [u,v,x,y,z].Nodup ∧
  G.Adj u v ∧ G.Adj v x ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z u

private theorem cycle_of_walk (ht : G.CliqueFree 3) {u v x y z : V} (uv : G.Adj u v)
    (vx : G.Adj v x) (xy : G.Adj x y) (yz : G.Adj y z) (zu : G.Adj z u) : Five G u v x y z := by
  have no {a b c d : V} (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) : a≠d := by
    rintro rfl
    exact neighbor_independent G ht a b c ((G.mem_neighborFinset _ _).mpr ab) ((G.mem_neighborFinset _ _).mpr cd.symm) bc
  refine ⟨?_,uv,vx,xy,yz,zu⟩
  simp [uv.ne,vx.ne,xy.ne,yz.ne,zu.ne.symm,no uv vx xy,(no xy yz zu).symm,
    no vx xy yz,(no yz zu uv).symm,(no zu uv vx).symm]

private def Proper (T : Finset V) := ∃ c : V → Bool,∀ x∈T,∀ y∈T,G.Adj x y → c x≠c y

/-- The second alternative locates the opposite edge of a pentagon in the
common nonneighbours of the roots. -/
def LocalFive (T : Finset V) (u v : V) : Prop :=
  (∃ x∈T,∃ y∈T,∃ z∈T,Five G u v x y z) ∨
  ∃ a∈T,∃ b∈T,¬G.Adj u a ∧ ¬G.Adj v a ∧ ¬G.Adj u b ∧ ¬G.Adj v b ∧
    ∃ p∈T,∃ q∈T,Five G u p a b q ∨ Five G v p a b q

-- Colour the two independent root neighbourhoods oppositely. A common
-- nonneighbour can be forced by only one side unless there is a pentagon.
-- The single possible residual edge is the only constraint between them.
private theorem paint (ht : G.CliqueFree 3) (T : Finset V) {u v : V} (uv : G.Adj u v)
    :
    let R := T.filter fun z => ¬G.Adj u z ∧ ¬G.Adj v z
    (∀ a∈R,∀ b∈R,∀ x∈R,∀ y∈R,G.Adj a b → G.Adj x y → (a=x ∧ b=y) ∨ (a=y ∧ b=x)) →
    Proper G T ∨ LocalFive G T u v := by
  classical
  intro R single
  by_cases done : LocalFive G T u v
  · exact Or.inr done
  left
  let touch (k z : V) := ∃ w∈T,G.Adj k w ∧ G.Adj z w
  have mixed (z : V) (zt : z∈T) : touch u z → ¬touch v z := by
    rintro ⟨p,pt,up,zp⟩ ⟨q,qt,vq,zq⟩
    exact done (.inl ⟨q,qt,z,zt,p,pt,cycle_of_walk G ht uv vq zq.symm zp up.symm⟩)
  have forced (a : V) (ar : a∈R) (b : V) (br : b∈R) (ab : G.Adj a b) :
      (touch u a → ¬touch u b) ∧ (touch v a → ¬touch v b) := by
    obtain ⟨at',au,av⟩ := mem_filter.mp ar
    obtain ⟨bt,bu,bv⟩ := mem_filter.mp br
    constructor
    · rintro ⟨p,pt,up,ap⟩ ⟨q,qt,uq,bq⟩
      exact done (.inr ⟨a,at',b,bt,au,av,bu,bv,p,pt,q,qt,Or.inl (cycle_of_walk G ht up ap.symm ab bq uq.symm)⟩)
    · rintro ⟨p,pt,vp,ap⟩ ⟨q,qt,vq,bq⟩
      exact done (.inr ⟨a,at',b,bt,au,av,bu,bv,p,pt,q,qt,Or.inr (cycle_of_walk G ht vp ap.symm ab bq vq.symm)⟩)
  have extend (g : V → Bool) (rules : ∀ z∈R,(touch u z → g z=false) ∧ (touch v z → g z=true))
      (ok : ∀ a∈R,∀ b∈R,G.Adj a b → g a≠g b) : Proper G T := by
    let c (z : V) := if G.Adj u z then true else if G.Adj v z then false else g z
    have ind {k a b : V} (ka : G.Adj k a) (kb : G.Adj k b) : ¬G.Adj a b :=
      neighbor_independent G ht k a b ((G.mem_neighborFinset _ _).mpr ka) ((G.mem_neighborFinset _ _).mpr kb)
    have left (w : V) (wt : w∈T) (uw : G.Adj u w) (z : V) (zt : z∈T) (wz : G.Adj w z) : c w≠c z := by
      by_cases uz : G.Adj u z
      · exact (ind uw uz wz).elim
      by_cases vz : G.Adj v z
      · simp [c,uw,uz,vz]
      have zr : z∈R := mem_filter.mpr ⟨zt,uz,vz⟩
      simp [c,uw,uz,vz,(rules z zr).1 ⟨w,wt,uw,wz.symm⟩]
    have right (w : V) (wt : w∈T) (vw : G.Adj v w) (z : V) (zt : z∈T) (wz : G.Adj w z) : c w≠c z := by
      have uw : ¬G.Adj u w := fun e => ind uv e vw
      by_cases uz : G.Adj u z
      · exact (left z zt uz w wt wz.symm).symm
      have vz : ¬G.Adj v z := fun e => ind vw e wz
      simp [c,uw,vw,uz,vz,(rules z (mem_filter.mpr ⟨zt,uz,vz⟩)).2 ⟨w,wt,vw,wz.symm⟩]
    refine ⟨c,?_⟩
    intro x xt y yt xy
    by_cases ux : G.Adj u x
    · exact left x xt ux y yt xy
    by_cases vx : G.Adj v x
    · exact right x xt vx y yt xy
    by_cases uy : G.Adj u y
    · exact (left y yt uy x xt xy.symm).symm
    by_cases vy : G.Adj v y
    · exact (right y yt vy x xt xy.symm).symm
    simpa only [c,if_neg ux,if_neg vx,if_neg uy,if_neg vy] using
      ok x (mem_filter.mpr ⟨xt,ux,vx⟩) y (mem_filter.mpr ⟨yt,uy,vy⟩) xy
  by_cases edge : ∃ a∈R,∃ b∈R,G.Adj a b
  · obtain ⟨a,ar,b,br,ab⟩ := edge
    let P := touch v a ∨ touch u b
    let g (z : V) := if z=a then decide P else if z=b then !decide P else decide (touch v z)
    have ga : g a=decide P := by simp [g]
    have gb : g b=(!decide P) := by simp [g,ab.ne.symm]
    obtain ⟨au,av⟩ := forced a ar b br ab
    apply extend g
    · intro z zr
      by_cases za : z=a
      · subst z; rw [ga]; constructor
        · intro h; exact decide_eq_false (by dsimp [P]; exact fun m => m.elim (mixed a (mem_filter.mp ar).1 h) (au h))
        · intro h; exact decide_eq_true (Or.inl h : P)
      by_cases zb : z=b
      · subst z; rw [gb]; constructor
        · intro h; simp [P,h]
        · intro h
          have n : ¬P := fun m => m.elim (fun ha => av ha h) (fun hb => mixed b (mem_filter.mp br).1 hb h)
          simp [n]
      simp only [g,if_neg za,if_neg zb]
      exact ⟨fun hu => decide_eq_false (mixed z (mem_filter.mp zr).1 hu),fun hv => decide_eq_true hv⟩
    · intro x xr y yr xy
      rcases single a ar b br x xr y yr ab xy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [ga,gb]
  · apply extend (fun z => decide (touch v z))
    · intro z zr; exact ⟨fun hu => decide_eq_false (mixed z (mem_filter.mp zr).1 hu),fun hv => decide_eq_true hv⟩
    · intro a ar b br ab; exact (edge ⟨a,ar,b,br,ab⟩).elim

open private mono from AdjacentNine

private theorem few_low (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ w,G.degree w≤8) :
    (univ.filter fun w => G.degree w<8).card≤4 := by
  classical
  let d (w : V) := 8-G.degree w
  let L := univ.filter fun w => G.degree w<8
  have total := sum_congr (s₁:=(univ : Finset V)) rfl fun w _ => Nat.sub_add_cancel (cap w)
  rw [sum_add_distrib,G.sum_degrees_eq_twice_card_edges,mass,sum_const,card_univ,order,Nat.nsmul_eq_mul] at total
  have all : ∑ w,d w=4 := by change (∑ w,d w)+2*86=22*8 at total; omega
  have low : ∀ w∈L,1≤d w := by
    intro w wm; have e : G.degree w<8 := (mem_filter.mp wm).2; dsimp [d]; omega
  have le := sum_le_sum (f:=fun _ => 1) low
  rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at le
  exact le.trans ((sum_le_univ_sum_of_nonneg (f:=d) fun _ => Nat.zero_le _).trans_eq all)

private theorem no_coloring (cap : ∀ w,G.degree w≤8) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    (D : Finset V) :
    let L := univ.filter fun w => G.degree w<8
    let T := (L∪D)ᶜ
    3*L.card+4*D.card≤17 → ¬Proper G T := by
  classical
  intro L T budget ⟨c,proper⟩
  have zero : lossOn G T c=0 := sum_eq_zero fun x xm => sum_eq_zero fun y ym =>
    if_neg (fun h => proper x xm y ym h.1 h.2)
  let cost (x : V) := 2*(G.degree x/2)
  have low (x : V) (xm : x∈L) : cost x≤6 := by
    have := (mem_filter.mp xm).2
    dsimp only [cost]; omega
  have fee (x : V) (_ : x∈D\L) : cost x≤8 := by have := cap x; dsimp only [cost]; omega
  have lc := sum_le_sum low
  have dc := sum_le_sum fee
  rw [sum_const,Nat.nsmul_eq_mul] at lc dc
  have card := card_le_card (sdiff_subset : D\L⊆D)
  have feeTot : (∑ x∈L∪D,cost x)≤34 := by
    rw [←(show L∪(D\L)=L∪D from union_sdiff_self_eq_union),sum_union disjoint_sdiff]
    omega
  obtain ⟨f,cut⟩ := extend_cut G T (L∪D) c disjoint_compl_left
  rw [show T∪(L∪D)=univ from (union_comm ..).trans (union_compl _),zero,zero_add] at cut
  exact bad ⟨f,cut.trans feeTot⟩

/-- Removing all vertices of degree below eight and any additional set D
within the displayed budget still leaves a pentagon at a root of every
surviving edge. With no edge between the common nonneighbours the
pentagon must contain the root edge itself. -/
theorem pentagon_at_surviving_edge (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ w,G.degree w≤8)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (D : Finset V) :
    let L := univ.filter fun w => G.degree w<8
    let T := (L∪D)ᶜ
    3*L.card+4*D.card≤17 → ∀ u∈T,∀ v∈T,G.Adj u v → LocalFive G T u v := by
  classical
  intro L T budget u ut v vt uv
  have high (w : V) (wt : w∈T) : G.degree w=8 := by
    have out : w∉L := fun m => mem_compl.mp wt (mem_union_left D m)
    have h : ¬G.degree w<8 := fun e => out (mem_filter.mpr ⟨mem_univ _,e⟩)
    exact le_antisymm (cap w) (Nat.le_of_not_gt h)
  have p := TwinPathCut.unique_full_partner G sat order mass cap uv (high u ut) (high v vt) bad
  let R := T.filter fun z => ¬G.Adj u z ∧ ¬G.Adj v z
  have inside {z : V} (zr : z∈R) : z∈(G.neighborFinset u∪G.neighborFinset v)ᶜ := by
    simpa using (mem_filter.mp zr).2
  apply (paint G sat.prop T uv ?_).resolve_left (no_coloring G cap bad D budget)
  intro a ar b br x xr y yr ab xy
  exact p a (inside ar) b (inside br) x (inside xr) y (inside yr) ab xy
    (high a (mem_filter.mp ar).1) (high b (mem_filter.mp br).1)
    (high x (mem_filter.mp xr).1) (high y (mem_filter.mp yr).1)

#print axioms pentagon_at_surviving_edge

/-- No set D with the displayed budget hits every full-degree pentagon. -/
theorem pentagon_avoiding_set (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ w,G.degree w≤8)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (D : Finset V) :
    let L := univ.filter fun w => G.degree w<8
    let T := (L∪D)ᶜ
    3*L.card+4*D.card≤17 → ∃ a∈T,∃ b∈T,∃ c∈T,∃ d∈T,∃ e∈T,Five G a b c d e := by
  classical
  intro L T budget
  have edge : ∃ u∈T,∃ v∈T,G.Adj u v := by
    by_contra none
    exact no_coloring G cap bad D budget ⟨fun _ => false,fun x xm y ym xy => (none ⟨x,xm,y,ym,xy⟩).elim⟩
  obtain ⟨u,ut,v,vt,uv⟩ := edge
  rcases pentagon_at_surviving_edge G sat order mass cap bad D budget u ut v vt uv with
    ⟨x,xt,y,yt,z,zt,cycle⟩|⟨a,at',b,bt,_,_,_,_,p,pt,q,qt,cycle|cycle⟩
  · exact ⟨u,ut,v,vt,x,xt,y,yt,z,zt,cycle⟩
  · exact ⟨u,ut,p,pt,a,at',b,bt,q,qt,cycle⟩
  · exact ⟨v,vt,p,pt,a,at',b,bt,q,qt,cycle⟩

#print axioms pentagon_avoiding_set

/-- Even after deleting an arbitrary single vertex there is a pentagon
whose five vertices all have ambient degree eight. -/
theorem pentagon_avoiding_vertex (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ w,G.degree w≤8)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (w : V) :
    let T := (univ.filter fun z => G.degree z=8).erase w
    ∃ a∈T,∃ b∈T,∃ c∈T,∃ d∈T,∃ e∈T,Five G a b c d e := by
  classical
  let L := univ.filter fun z => G.degree z<8
  have small := few_low G order mass cap
  have budget : 3*L.card+4*({w}:Finset V).card≤17 := by rw [card_singleton]; change L.card≤4 at small; omega
  have out := pentagon_avoiding_set G sat order mass cap bad {w} budget
  have eq : (L∪{w})ᶜ=(univ.filter fun z => G.degree z=8).erase w := by
    ext z
    have hi : 8≤G.degree z ↔ G.degree z=8 := by have := cap z; omega
    by_cases zw : z=w <;> simp [L,zw,hi]
  rw [←eq]; exact out

#print axioms pentagon_avoiding_vertex


-- The end vertices of at least one cycle edge are both missed by w:
-- otherwise the adjacency indicators alternate around an odd cycle.
private theorem misses_edge (ht : G.CliqueFree 3) (f : Fin 5 → V)
    (edges : ∀ k,G.Adj (f k) (f (k+1))) (w : V) :
    ∃ k,¬G.Adj (f k) w ∧ ¬G.Adj (f (k+1)) w := by
  by_contra! none
  have step (k : Fin 5) : G.Adj (f k) w ↔ ¬G.Adj (f (k+1)) w := by
    constructor
    · exact fun a b => neighbor_independent G ht w (f k) (f (k+1))
        ((G.mem_neighborFinset _ _).mpr a.symm) ((G.mem_neighborFinset _ _).mpr b.symm) (edges k)
    · intro n; by_contra m; exact n (none k m)
  have h0 := step 0
  have h1 := step 1
  have h2 := step 2
  have h3 := step 3
  have h4 := step 4
  change G.Adj (f 0) w ↔ ¬G.Adj (f 1) w at h0
  change G.Adj (f 1) w ↔ ¬G.Adj (f 2) w at h1
  change G.Adj (f 2) w ↔ ¬G.Adj (f 3) w at h2
  change G.Adj (f 3) w ↔ ¬G.Adj (f 4) w at h3
  change G.Adj (f 4) w ↔ ¬G.Adj (f 0) w at h4
  tauto

/-- A full-degree pentagon dominates all but at most one full-degree vertex.
The sum of the full degrees within the core over the missed vertices is at
most five, one possible matching partner for each edge of the pentagon. -/
theorem pentagon_dominates_core (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ w,G.degree w≤8)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (f : Fin 5 → V) (inj : Function.Injective f)
    (edges : ∀ k,G.Adj (f k) (f (k+1))) (full : ∀ k,G.degree (f k)=8) :
    let F := univ.filter fun z => G.degree z=8
    let Z := F.filter fun z => ∀ k,¬G.Adj (f k) z
    (∑ z∈Z,(G.neighborFinset z∩F).card)≤5 ∧ Z.card≤1 := by
  classical
  intro F Z
  let row (z : V) := (G.neighborFinset z∩F).image (Prod.mk z)
  let P := Z.biUnion row
  have cell {z : V} {p : V×V} : p∈row z ↔ p.1=z ∧ p.2∈F ∧ G.Adj z p.2 := by
    rcases p with ⟨a,b⟩
    simp [row,and_comm,eq_comm]
  have describes {p : V×V} : p∈P ↔ p.1∈Z ∧ p.2∈F ∧ G.Adj p.1 p.2 := by
    simp only [P,mem_biUnion,cell]
    aesop
  have degree {z : V} (zm : z∈F) : G.degree z=8 := (mem_filter.mp zm).2
  have missing {z : V} (zm : z∈Z) (k : Fin 5) := (mem_filter.mp zm).2 k
  have independent {x y : V} (xm : x∈Z) (ym : y∈Z) (xy : G.Adj x y) : False := by
    have far (k : Fin 5) : f k∈(G.neighborFinset x∪G.neighborFinset y)ᶜ := by
      simpa [G.adj_comm x (f k),G.adj_comm y (f k)] using And.intro (missing xm k) (missing ym k)
    have e0 : G.Adj (f 0) (f 1) := edges 0
    have e1 : G.Adj (f 1) (f 2) := edges 1
    have e := TwinPathCut.unique_full_partner G sat order mass cap xy
      (degree (mem_filter.mp xm).1) (degree (mem_filter.mp ym).1) bad _ (far 0) _ (far 1) _ (far 1) _ (far 2)
      e0 e1 (full 0) (full 1) (full 1) (full 2)
    rcases e with ⟨h,_⟩|⟨h,_⟩ <;> have := inj h <;> contradiction
  let box (k : Fin 5) := P.filter fun p => ¬G.Adj (f k) p.2 ∧ ¬G.Adj (f (k+1)) p.2
  have cover : P⊆univ.biUnion box := by
    intro p pm
    obtain ⟨k,ok⟩ := misses_edge G sat.prop f edges p.2
    exact mem_biUnion.mpr ⟨k,mem_univ _,mem_filter.mpr ⟨pm,ok⟩⟩
  have one (k : Fin 5) : (box k).card≤1 := by
    apply card_le_one.mpr
    intro p pm q qm
    obtain ⟨pm,pn⟩ := mem_filter.mp pm
    obtain ⟨qm,qn⟩ := mem_filter.mp qm
    obtain ⟨pz,pf,pe⟩ := describes.mp pm
    obtain ⟨qz,qf,qe⟩ := describes.mp qm
    have far {z : V} (e : ¬G.Adj (f k) z ∧ ¬G.Adj (f (k+1)) z) :
        z∈(G.neighborFinset (f k)∪G.neighborFinset (f (k+1)))ᶜ := by simpa using e
    have pair := TwinPathCut.unique_full_partner G sat order mass cap (edges k) (full k) (full (k+1)) bad
      _ (far ⟨missing pz k,missing pz (k+1)⟩) _ (far pn)
      _ (far ⟨missing qz k,missing qz (k+1)⟩) _ (far qn) pe qe
      (degree (mem_filter.mp pz).1) (degree pf) (degree (mem_filter.mp qz).1) (degree qf)
    rcases pair with same|swap
    · exact Prod.ext same.1 same.2
    · exact (independent pz (swap.2.symm ▸ qz) pe).elim
  have five : P.card≤5 := calc
    _ ≤ (univ.biUnion box).card := card_le_card cover
    _ ≤ ∑ k, (box k).card := card_biUnion_le
    _ ≤ ∑ _ : Fin 5, 1 := sum_le_sum fun k _ => one k
    _ = 5 := by decide
  have dis : (Z:Set V).PairwiseDisjoint row := by
    intro a _ b _ ne
    exact disjoint_left.mpr fun p ap bp => ne ((cell.mp ap).1.symm.trans (cell.mp bp).1)
  have size : P.card=∑ z∈Z,(G.neighborFinset z∩F).card := by
    rw [show P=Z.biUnion row from rfl,card_biUnion dis]
    exact sum_congr rfl fun z _ => card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
  rw [size] at five
  refine ⟨five,?_⟩
  have low := few_low G order mass cap
  have lower (z : V) (zm : z∈Z) : 4≤(G.neighborFinset z∩F).card := by
    have sub : G.neighborFinset z\F⊆univ.filter fun w => G.degree w<8 := by
      intro w wm
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      have n : G.degree w≠8 := fun eq => (mem_sdiff.mp wm).2 (mem_filter.mpr ⟨mem_univ _,eq⟩)
      have := cap w; omega
    have rem := (card_le_card sub).trans low
    have total := card_sdiff_add_card_inter (G.neighborFinset z) F
    rw [G.card_neighborFinset_eq_degree,degree (mem_filter.mp zm).1] at total
    omega
  have lb := sum_le_sum lower
  rw [sum_const,Nat.nsmul_eq_mul] at lb
  omega

#print axioms pentagon_dominates_core
end Erdos23AdjacentNine.CorePentagons
