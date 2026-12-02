import CloseRows86

/-! Upper bound on twin multiplicities among six degree-nine vertices at 86 edges. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.TripleClass86
open private CloseRows86.star_center CloseRows86.not_seven from CloseRows86
open private Independent mask neighbor_independent independent_zero FiveHighParts.induced_volume from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private noncomputable abbrev H := univ.filter fun i => G.degree i=9
private noncomputable abbrev N (a : V) := G.neighborFinset a
private noncomputable abbrev m (a b : V) := (N G a∩N G b).card
private noncomputable abbrev W (a b : V) := N G a∪N G b
private noncomputable abbrev K (a b : V) := (H G)ᶜ\W G a b
private noncomputable abbrev R (a b i : V) := N G i∩K G a b
private noncomputable abbrev Close (a b : V) := m G a b=6 ∨ m G a b=8

private theorem msymm (a b : V) : m G a b=m G b a := congrArg card (inter_comm _ _)
private theorem ns (i : V) (d : G.degree i=9) : (N G i).card=9 :=
  (G.card_neighborFinset_eq_degree _).trans d

private structure Shape (a b c d : V) : Prop where
  high : G.degree a=9 ∧ G.degree b=9 ∧ G.degree c=9 ∧ G.degree d=9
  diff : N G a≠N G b ∧ N G a≠N G c ∧ N G a≠N G d ∧ N G b≠N G c ∧ N G b≠N G d ∧ N G c≠N G d
  reps : ∀ i,G.degree i=9 → N G i=N G a ∨ N G i=N G b ∨ N G i=N G c ∨ N G i=N G d
  tally : ∀ f : Finset V → ℕ,(∑ i∈H G,f (N G i))=3*f (N G a)+f (N G b)+f (N G c)+f (N G d)

private theorem Shape.swap {a b c d : V} (s : Shape G a b c d) : Shape G a c b d := by
  obtain ⟨⟨ha,hb,hc,hd⟩,⟨ab,ac,ad,bc,bd,cd⟩,rep,tally⟩ := s
  refine ⟨⟨ha,hc,hb,hd⟩,⟨ac,ab,ad,bc.symm,cd,bd⟩,?_,?_⟩
  · intro i hi; specialize rep i hi; tauto
  · intro f; rw [tally]; omega
private theorem Shape.rotate {a b c d : V} (s : Shape G a b c d) : Shape G a c d b := by
  obtain ⟨⟨ha,hb,hc,hd⟩,⟨ab,ac,ad,bc,bd,cd⟩,rep,tally⟩ := s
  refine ⟨⟨ha,hc,hd,hb⟩,⟨ac,ad,ab,cd,bc.symm,bd.symm⟩,?_,?_⟩
  · intro i hi; specialize rep i hi; tauto
  · intro f; rw [tally]; omega

private structure Obstruction : Prop where
  ht : G.CliqueFree 3
  order : Fintype.card V=22
  mass : G.edgeFinset.card=86
  cap : ∀ x,G.degree x≤9
  six : (H G).card=6
  bad : ¬∃ color : V → Bool,lossOn G univ color≤34

private theorem mkShape (o : Obstruction G) (a : V) (da : G.degree a=9)
    (many : 3≤((H G).filter fun i => N G i=N G a).card) :
    ∃ b c d,Shape G a b c d := by
  classical
  obtain ⟨T,sub,three⟩ := exists_subset_card_eq many
  have th : T⊆H G := fun _ h => (mem_filter.mp (sub h)).1
  have tn (i) (hi : i∈T) : N G i=N G a := (mem_filter.mp (sub hi)).2
  let B := H G\T
  have b3 : B.card=3 := by dsimp [B]; rw [card_sdiff_of_subset th,o.six,three]
  obtain ⟨b,c,d,bc,bd,cd,singles⟩ := card_eq_three.mp b3
  have all : B∪T=H G := sdiff_union_of_subset th
  have bh : B⊆H G := sdiff_subset
  have deg (i) (hi : i∈B) : G.degree i=9 := (mem_filter.mp (bh hi)).2
  have db := deg b (singles ▸ by simp)
  have dc := deg c (singles ▸ by simp)
  have dd := deg d (singles ▸ by simp)
  have rep (i) (di : G.degree i=9) : N G i=N G a ∨ N G i=N G b ∨ N G i=N G c ∨ N G i=N G d := by
    by_cases h : i∈T
    · exact .inl (tn i h)
    · have mem : i∈B := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,di⟩,h⟩
      rw [singles] at mem
      simp only [mem_insert,mem_singleton] at mem
      rcases mem with rfl|rfl|rfl <;> simp
  let U : Finset (Finset V) := {N G a,N G b,N G c,N G d}
  have image : (H G).image (N G)⊆U := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    simpa only [U,mem_insert,mem_singleton] using rep i (mem_filter.mp hi).2
  have lo : 4≤U.card := by
    by_contra! small
    exact o.bad (CloseRows86.six_three_types_cut G o.ht o.order o.mass o.cap o.six ((card_le_card image).trans (by omega)))
  have sep : N G a≠N G b ∧ N G a≠N G c ∧ N G a≠N G d ∧ N G b≠N G c ∧ N G b≠N G d ∧ N G c≠N G d := by
    dsimp [U] at lo
    repeat' apply And.intro
    all_goals intro eq; simp only [eq,Finset.insert_idem,Finset.insert_comm] at lo; grind [Finset.card_insert_le,Finset.card_singleton]
  refine ⟨b,c,d,⟨da,db,dc,dd⟩,sep,rep,?_⟩
  intro f
  calc
    _ = ∑ i∈B∪T,f (N G i) := by rw [all]
    _ = _ := by
      rw [sum_union (show Disjoint B T from sdiff_disjoint),singles,sum_congr (s₁:=T) rfl (fun i hi => congrArg f (tn i hi)),sum_const,three,Nat.nsmul_eq_mul]
      simp [bc,bd,cd]; omega

private theorem row (o : Obstruction G) {a b : V} (da : G.degree a=9) (db : G.degree b=9) (cl : Close G a b)
    (i : V) (di : G.degree i=9) :
    (N G i∩W G a b).card+(R G a b i).card=9 ∧
    (N G i∩W G a b=N G i∩N G a ∨ N G i∩W G a b=N G i∩N G b) ∧
    ((R G a b i).card=0 ↔ N G i=N G a ∨ N G i=N G b) ∧
    ((R G a b i).card=0 ∨ (R G a b i).card=1 ∨ (R G a b i).card=3 ∨ (R G a b i).card=4) ∧
    (m G a b=8 → (R G a b i).card=0 ∨ (R G a b i).card=3 ∨ (R G a b i).card=4) :=
  CloseRows86.residual_high_rows G o.ht o.order o.mass o.cap o.six o.bad a b da db cl i (mem_filter.mpr ⟨mem_univ _,di⟩)

private theorem sizes (o : Obstruction G) {a b : V} (da : G.degree a=9) (db : G.degree b=9) (cl : Close G a b) :
    let D := K G a b
    let h := ∑ i∈H G,(R G a b i).card
    let g := (G.induce (D : Set V)).edgeFinset.card
    (m G a b=6 → D.card=4 ∧ h+g=9 ∧ 5≤h) ∧ (m G a b=8 → D.card=6 ∧ h+g=17 ∧ 10≤h) := by
  intro D h g
  have raw := SixBlocks86.residual_counts G o.ht o.order o.mass o.cap o.six o.bad a b da db cl
  have size : D.card+2=m G a b := raw.1
  have count : h+g+7=4*D.card := raw.2.1
  have floor : 4*D.card≤14+h := raw.2.2.1
  constructor
  · intro m6; have four : D.card=4 := by omega
    have tr : (G.induce (D : Set V)).CliqueFree (2+1) := (G.cliqueFree_induce_iff _ _).mpr o.ht.cliqueFreeOn
    have lim := tr.card_edgeFinset_le
    rw [show Fintype.card (D : Set V)=4 from (Fintype.card_coe D).trans four] at lim
    change g≤4 at lim; omega
  · omega

private theorem independentR (o : Obstruction G) (a b i : V) : Independent G (R G a b i) :=
  fun _ hx _ hy => neighbor_independent G o.ht i _ _ (mem_inter.mp hx).1 (mem_inter.mp hy).1

private theorem all_residual (o : Obstruction G) {a b i : V} (k4 : (K G a b).card=4) (r4 : (R G a b i).card=4) :
    (G.induce (K G a b : Set V)).edgeFinset.card=0 := by
  have eq : R G a b i=K G a b := eq_of_subset_of_card_le inter_subset_right (by omega)
  have ind := independentR G o a b i
  rw [eq] at ind
  have vol := FiveHighParts.induced_volume G (K G a b)
  have zero := independent_zero G _ ind
  change (∑ k∈K G a b,(mask G (K G a b) k).card)=2*_ at vol
  omega

variable {a b c d : V}

private theorem root_sum (s : Shape G a b c d) (o : Obstruction G) (cl : Close G a b) :
    (∑ i∈H G,(R G a b i).card)=(R G a b c).card+(R G a b d).card := by
  have t := s.tally (fun n => (n∩K G a b).card)
  have za := ((row G o s.high.1 s.high.2.1 cl a s.high.1).2.2.1).mpr (.inl rfl)
  have zb := ((row G o s.high.1 s.high.2.1 cl b s.high.2.1).2.2.1).mpr (.inr rfl)
  change _=3*(R G a b a).card+(R G a b b).card+(R G a b c).card+(R G a b d).card at t
  simpa only [za,zb,mul_zero,zero_add] using t

private theorem outside_sum (s : Shape G a b c d) (o : Obstruction G) (cl : Close G b c) :
    (∑ i∈H G,(R G b c i).card)=3*(R G b c a).card+(R G b c d).card := by
  have t := s.tally (fun n => (n∩K G b c).card)
  have zb := ((row G o s.high.2.1 s.high.2.2.1 cl b s.high.2.1).2.2.1).mpr (.inl rfl)
  have zc := ((row G o s.high.2.1 s.high.2.2.1 cl c s.high.2.2.1).2.2.1).mpr (.inr rfl)
  change _=3*(R G b c a).card+(R G b c b).card+(R G b c c).card+(R G b c d).card at t
  simpa only [zb,zc,add_zero] using t

private theorem triples_same {D U T : Finset V} (hd : D.card=4) (hu : U.card=3) (ht : T.card=3)
    (ud : U⊆D) (td : T⊆D) (ui : Independent G U) (ti : Independent G T)
    (edges : (G.induce (D : Set V)).edgeFinset.card=3) : U=T := by
  have j1 : (D\U).card=1 := by rw [card_sdiff_of_subset ud,hd,hu]
  obtain ⟨x,hx⟩ := card_eq_one.mp j1
  have diff : x∈D\U := hx ▸ mem_singleton_self _
  have parts := sdiff_union_of_subset ud
  rw [hx,singleton_union] at parts
  have star := CloseRows86.star_center G D U x (mem_sdiff.mp diff).2 parts.symm hu ui edges
  have outside : x∉T := by
    intro hit
    have sub : T⊆{x} := by
      intro y hy
      have opts := td hy
      rw [←parts,mem_insert] at opts
      exact mem_singleton.mpr (opts.resolve_right fun yu => ti x hit y hy (star y yu))
    have b := card_le_card sub; rw [ht,card_singleton] at b; omega
  apply Eq.symm; apply eq_of_subset_of_card_le _ (by omega)
  intro y hy; have h := td hy; rw [←parts,mem_insert] at h
  exact h.resolve_left fun e => outside (e ▸ hy)

/-- A common residual neighbour excludes its whole row in W from both high
rows. Combine the resulting overlap in W with the common residual points. -/
private theorem common_bound (o : Obstruction G) (a b i j : V) (da : G.degree a=9) (db : G.degree b=9)
    (cl : Close G a b) (hit : (R G a b i∩R G a b j).Nonempty) :
    (N G i∩W G a b).card+(N G j∩W G a b).card+(R G a b i∩R G a b j).card+4 ≤
      m G i j+(W G a b).card := by
  let S := W G a b
  let D := K G a b
  let P := N G i∩S
  let Q := N G j∩S
  let J := R G a b i∩R G a b j
  obtain ⟨k,hk⟩ := hit
  obtain ⟨ki,kj⟩ := mem_inter.mp hk
  have kd := (mem_inter.mp ki).2
  have low : 4≤(N G k∩S).card := ((SixBlocks86.residual_counts G o.ht o.order o.mass o.cap o.six o.bad a b da db cl).2.2.2.1 k kd).2
  have off (v : V) (kv : k∈N G v) : Disjoint (N G v∩S) (N G k∩S) := by
    apply Finset.disjoint_left.mpr; intro x h t
    exact neighbor_independent G o.ht v k x kv (mem_inter.mp h).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp t).1)
  have sdis : Disjoint (P∪Q) (N G k∩S) := disjoint_union_left.mpr ⟨off i (mem_inter.mp ki).1,off j (mem_inter.mp kj).1⟩
  have up := card_le_card (show (P∪Q)∪(N G k∩S)⊆S from union_subset (union_subset inter_subset_right inter_subset_right) inter_subset_right)
  rw [card_union_of_disjoint sdis] at up
  have formula := card_union_add_card_inter P Q
  have sep : Disjoint (P∩Q) J := disjoint_left.mpr fun _ h t =>
    (mem_sdiff.mp (mem_inter.mp (mem_inter.mp t).1).2).2 (mem_inter.mp (mem_inter.mp h).1).2
  have inc : (P∩Q)∪J⊆N G i∩N G j := by
    intro x hx
    rcases mem_union.mp hx with h|h <;> exact mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp h).1).1,(mem_inter.mp (mem_inter.mp h).2).1⟩
  have bound := card_le_card inc; rw [card_union_of_disjoint sep] at bound
  change (P.card+Q.card+J.card+4)≤(N G i∩N G j).card+S.card; omega

private theorem wsize (a b : V) (da : G.degree a=9) (db : G.degree b=9) :
    (W G a b).card+m G a b=18 := by
  have t := card_union_add_card_inter (N G a) (N G b)
  rw [ns G _ da,ns G _ db] at t; exact t
private theorem distinct_bound {i j : V} (dj : G.degree j=9) (di : G.degree i=9) (neq : N G i≠N G j) : m G i j≤8 := by
  by_contra! h
  have lim : 9≤m G i j := by omega
  have eq : N G i∩N G j=N G i := eq_of_subset_of_card_le inter_subset_left ((ns G i di) ▸ lim)
  have eq' : N G i∩N G j=N G j := eq_of_subset_of_card_le inter_subset_right ((ns G j dj) ▸ lim)
  exact neq (eq.symm.trans eq')

private theorem packed_pair (o : Obstruction G) {a b c d : V}
    (da : G.degree a=9) (db : G.degree b=9) (dc : G.degree c=9) (dd : G.degree d=9)
    (different : N G c≠N G d) (cl : Close G a b)
    (sum : (∑ i∈H G,(R G a b i).card)=(R G a b c).card+(R G a b d).card) :
    m G a b=6 ∧ (R G a b c).card=3 ∧ R G a b c=R G a b d ∧
    (N G c∩W G a b).card=6 ∧ (N G d∩W G a b).card=6 ∧ m G c d=8 := by
  let D := K G a b
  let h := ∑ i∈H G,(R G a b i).card
  let g := (G.induce (D : Set V)).edgeFinset.card
  change h=_ at sum
  have cc := row G o da db cl c dc
  have cd := row G o da db cl d dd
  have zc := cc.2.2.2.1; have zd := cd.2.2.2.1
  have counts := sizes G o da db cl
  rcases cl with m6|m8
  swap
  · have lo : 10≤h := (counts.2 m8).2.2; omega
  obtain ⟨k4,eq,lo⟩ := counts.1 m6
  change D.card=4 at k4; change h+g=9 at eq; change 5≤h at lo
  have no4 (i) (r : (R G a b i).card=4) : False := by
    have zero : g=0 := all_residual G o k4 r
    omega
  have nc : (R G a b c).card≠4 := no4 c
  have nd : (R G a b d).card≠4 := no4 d
  have lc : (R G a b c).card≤3 := by rcases zc with t|t|t|t <;> omega
  have ld : (R G a b d).card≤3 := by rcases zd with t|t|t|t <;> omega
  have rc : (R G a b c).card=3 := by rcases zc with t|t|t|t <;> omega
  have rd : (R G a b d).card=3 := by rcases zd with t|t|t|t <;> omega
  have g3 : g=3 := by omega
  have same := triples_same G k4 rc rd inter_subset_right inter_subset_right (independentR G o a b c) (independentR G o a b d) g3
  have meet : (R G a b c∩R G a b d).card=3 := by rw [same,inter_self,rd]
  have hit := card_pos.mp (show 0<(R G a b c∩R G a b d).card by omega)
  have joint := common_bound G o a b c d da db (.inl m6) hit
  have sz := wsize G a b da db
  have wc := cc.1; have wd := cd.1
  have wc6 : (N G c∩W G a b).card=6 := by omega
  have wd6 : (N G d∩W G a b).card=6 := by omega
  have upper := distinct_bound G dd dc different
  have not7 : m G c d≠7 := CloseRows86.not_seven G o.ht o.order o.mass o.cap o.six o.bad d c dd dc
  have eight : m G c d=8 := by omega
  exact ⟨m6,rc,same,wc6,wd6,eight⟩

private theorem root_pair (o : Obstruction G) (s : Shape G a b c d) (cl : Close G a b) : False := by
  obtain ⟨da,db,dc,dd⟩ := s.high
  obtain ⟨m6,_rc,same,wc6,wd6,eight⟩ := packed_pair G o da db dc dd s.diff.2.2.2.2.2 cl (root_sum G s o cl)
  have cc := row G o da db cl c dc
  have cd := row G o da db cl d dd
  have acOrBc : m G a c=6 ∨ m G b c=6 := by
    rw [msymm G a c,msymm G b c]; rcases cc.2.1 with e|e
    · exact .inl ((congrArg card e).symm.trans wc6)
    · exact .inr ((congrArg card e).symm.trans wc6)
  have adOrBd : m G a d=6 ∨ m G b d=6 := by
    rw [msymm G a d,msymm G b d]; rcases cd.2.1 with e|e
    · exact .inl ((congrArg card e).symm.trans wd6)
    · exact .inr ((congrArg card e).symm.trans wd6)
  have closeA (i j : V) (di : G.degree i=9) (dj : G.degree j=9) (P : Shape G a i b j)
      (ai : m G a i=6) (ij : m G j i=8) : False := by
    have hmin := ((sizes G o da di (.inl ai)).1 ai).2.2
    have hs := root_sum G P o (.inl ai)
    have small (k root : V) (dk : G.degree k=9) (sub : N G root⊆W G a i) :
        (R G a i k).card+m G k root≤9 := by
      have inc : R G a i k ⊆ N G k\N G root := fun _ h => mem_sdiff.mpr ⟨(mem_inter.mp h).1,fun e => (mem_sdiff.mp (mem_inter.mp h).2).2 (sub e)⟩
      have lim := card_le_card inc
      have id := card_sdiff_add_card_inter (N G k) (N G root)
      rw [ns G k dk] at id
      change _+m G k root=9 at id; omega
    have lb := small b a db subset_union_left
    have lj := small j i dj subset_union_right
    rw [msymm G b a,m6] at lb
    omega
  rcases acOrBc with ac|bc
  · exact closeA c d dc dd (Shape.swap G s) ac ((msymm G d c).trans eight)
  rcases adOrBd with ad|bd
  · exact closeA d c dd dc (Shape.rotate G (Shape.rotate G s)) ad eight
  -- If both six-point rows are inside the singleton root, their union has
  -- seven points there, which is forbidden for a third root at overlap eight.
  have wb := row G o dc dd (.inr eight) b db
  have nb : (R G c d b).card≠0 := fun z => (wb.2.2.1.mp z).elim s.diff.2.2.2.1 s.diff.2.2.2.2.1
  have rlim := wb.2.2.2.2 eight
  have wlim := wb.1
  have inc1 : N G c∩W G a b=N G c∩N G b := by
    symm
    apply eq_of_subset_of_card_le (fun _ hz => mem_inter.mpr ⟨(mem_inter.mp hz).1,mem_union_right _ (mem_inter.mp hz).2⟩)
    change _≤m G c b; rw [wc6,msymm G c b,bc]
  have inc2 : N G d∩W G a b=N G d∩N G b := by
    symm
    apply eq_of_subset_of_card_le (fun _ hz => mem_inter.mpr ⟨(mem_inter.mp hz).1,mem_union_right _ (mem_inter.mp hz).2⟩)
    change _≤m G d b; rw [wd6,msymm G d b,bd]
  have overlap : ((N G c∩W G a b)∩(N G d∩W G a b)).card≤5 := by
    by_contra! many
    have subs (i j : Finset V) (h : i.card=6) (h' : j.card=6) (z : 5<(i∩j).card) : i=j := by
      have e := eq_of_subset_of_card_le (show i∩j⊆i from inter_subset_left) (by omega)
      have e' := eq_of_subset_of_card_le (show i∩j⊆j from inter_subset_right) (by omega)
      exact e.symm.trans e'
    have wEq := subs _ _ wc6 wd6 many
    have parts (i) (hi : G.degree i=9) : (N G i∩W G a b)∪R G a b i=N G i := by
      apply eq_of_subset_of_card_le (union_subset inter_subset_left inter_subset_left)
      have dis : Disjoint (N G i∩W G a b) (R G a b i) := disjoint_left.mpr fun _ p q => (mem_sdiff.mp (mem_inter.mp q).2).2 (mem_inter.mp p).2
      rw [card_union_of_disjoint dis,ns G i hi,(row G o da db (.inl m6) i hi).1]
    exact s.diff.2.2.2.2.2 (by rw [←parts c dc,wEq,same,parts d dd])
  have capW := card_le_card (show (N G c∩W G a b)∪(N G d∩W G a b)⊆N G b∩W G c d from by
    intro x hx; rcases mem_union.mp hx with p|q
    · exact mem_inter.mpr ⟨(mem_inter.mp (inc1 ▸ p)).2,mem_union_left _ (mem_inter.mp p).1⟩
    · exact mem_inter.mpr ⟨(mem_inter.mp (inc2 ▸ q)).2,mem_union_right _ (mem_inter.mp q).1⟩)
  have count := card_union_add_card_inter (N G c∩W G a b) (N G d∩W G a b)
  omega

private theorem third_meet (o : Obstruction G) {i j k : V} (di : G.degree i=9) (dj : G.degree j=9)
    (dk : G.degree k=9) (cl : Close G i j) :
    m G k i+(R G i j k).card=9 ∨ m G k j+(R G i j k).card=9 := by
  have t := row G o di dj cl k dk
  have size := t.1
  rcases t.2.1 with e|e
  · exact .inl (by rwa [e] at size)
  · exact .inr (by rwa [e] at size)

private theorem triple_row_four (o : Obstruction G) (s : Shape G a b c d) (cl : Close G b c) :
    (R G b c a).card=4 := by
  obtain ⟨da,db,dc,_⟩ := s.high
  have t := row G o db dc cl a da
  have ab : ¬ Close G a b := root_pair G o s
  have ac : ¬ Close G a c := root_pair G o (Shape.swap G s)
  have zero : (R G b c a).card≠0 := fun z => (t.2.2.1.mp z).elim s.diff.1 s.diff.2.1
  have opts := third_meet G o db dc da cl
  rcases t.2.2.2.1 with r|r|r|r
  · exact (zero r).elim
  · rcases opts with k|k
    · exact (ab (.inr (by omega))).elim
    · exact (ac (.inr (by omega))).elim
  · rcases opts with k|k
    · exact (ab (.inl (by omega))).elim
    · exact (ac (.inl (by omega))).elim
  · exact r

private theorem outside_six (o : Obstruction G) (s : Shape G a b c d) (m6 : m G b c=6) : False := by
  have r := triple_row_four G o s (.inl m6)
  have sum := outside_sum G s o (.inl m6)
  have bound := ((sizes G o s.high.2.1 s.high.2.2.1 (.inl m6)).1 m6).2.1
  omega

private theorem outside_pair (o : Obstruction G) (s : Shape G a b c d) (cl : Close G b c) : False := by
  obtain ⟨da,db,dc,dd⟩ := s.high
  have ra := triple_row_four G o s cl
  rcases cl with h|eight
  · exact outside_six G o s h
  have t := row G o db dc (.inr eight) d dd
  have zero : (R G b c d).card≠0 := fun z => (t.2.2.1.mp z).elim s.diff.2.2.2.2.1.symm s.diff.2.2.2.2.2.symm
  have rd : (R G b c d).card=4 := by
    rcases t.2.2.2.2 eight with v|v|v
    · exact (zero v).elim
    · have opts := third_meet G o db dc dd (.inr eight)
      rcases opts with meet|meet
      · have bd : m G b d=6 := (msymm G b d).trans (by omega)
        exact (outside_six G o (Shape.rotate G (Shape.swap G s)) bd).elim
      · have cd : m G c d=6 := (msymm G c d).trans (by omega)
        exact (outside_six G o (Shape.rotate G s) cd).elim
    · exact v
  have k6 := ((sizes G o db dc (.inr eight)).2 eight).1
  have incl : R G b c a∪R G b c d⊆K G b c := union_subset inter_subset_right inter_subset_right
  have bound := card_le_card incl
  have unionCount := card_union_add_card_inter (R G b c a) (R G b c d)
  have common : 2≤(R G b c a∩R G b c d).card := by omega
  have hit := card_pos.mp (show 0<(R G b c a∩R G b c d).card by omega)
  have joint := common_bound G o b c a d db dc (.inr eight) hit
  have sw := wsize G b c db dc
  have wa := (row G o db dc (.inr eight) a da).1
  have wd := t.1
  have upper := distinct_bound G dd da s.diff.2.2.1
  have not7 : m G a d≠7 := CloseRows86.not_seven G o.ht o.order o.mass o.cap o.six o.bad d a dd da
  have ad : Close G a d := by unfold Close; omega
  exact root_pair G o (Shape.rotate G (Shape.rotate G s)) ad

set_option maxHeartbeats 800000 in
private theorem no_shape (o : Obstruction G) (s : Shape G a b c d) : False := by
  obtain ⟨i,j,di,dj,cl⟩ := SixBlocks86.close_pair G o.ht o.order o.mass o.cap o.six o.bad
  have ab := root_pair G o s
  have ac := root_pair G o (Shape.swap G s)
  have ad := root_pair G o (Shape.rotate G (Shape.rotate G s))
  have bc := outside_pair G o s
  have cd := outside_pair G o (Shape.rotate G s)
  have bd := outside_pair G o (Shape.rotate G (Shape.swap G s))
  have sym (x y : V) : Close G x y ↔ Close G y x := by unfold Close; rw [msymm G x y]
  have ba := mt (sym b a).mp ab
  have ca := mt (sym c a).mp ac
  have da := mt (sym d a).mp ad
  have cb := mt (sym c b).mp bc
  have dc := mt (sym d c).mp cd
  have db := mt (sym d b).mp bd
  have refl (x) (dx : G.degree x=9) : ¬ Close G x x := by unfold Close m; rw [inter_self,ns G x dx]; decide
  have aa := refl a s.high.1; have bb := refl b s.high.2.1
  have cc := refl c s.high.2.2.1; have dd := refl d s.high.2.2.2
  change Close G i j at cl
  unfold Close m at *
  rcases s.reps i di with p|p|p|p <;> rcases s.reps j dj with q|q|q|q <;> rw [p,q] at cl <;> contradiction

/-- Three equal degree-nine neighbourhoods guarantee a cut with at most
seventeen monochromatic edges in the six-high stratum. -/
theorem triple_neighbourhood_cut (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (six : (univ.filter (fun x => G.degree x=9)).card=6)
    (a : V) (da : G.degree a=9)
    (many : 3≤((univ.filter fun i => G.degree i=9).filter (fun i => G.neighborFinset i=G.neighborFinset a)).card) :
    ∃ color : V → Bool,lossOn G univ color≤34 := by
  classical
  by_contra bad
  let o : Obstruction G := ⟨ht,order,mass,cap,six,bad⟩
  obtain ⟨b,c,d,s⟩ := mkShape G o a da many
  exact no_shape G o s

/-- In a maximal obstruction each of the six degree-nine vertices shares its
neighbourhood with at most one other vertex. -/
theorem twin_classes_at_most_two (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (bad : ¬∃ color : V → Bool,lossOn G univ color≤34) :
    let A := univ.filter fun x => G.degree x=9
    A.card=6 ∧ 4≤(A.image (fun i => G.neighborFinset i)).card ∧
      ∀ a∈A,(A.filter (fun i => G.neighborFinset i=G.neighborFinset a)).card≤2 := by
  obtain ⟨six,_,four⟩ := CloseRows86.four_types_necessary G sat order mass cap bad
  refine ⟨six,four,?_⟩
  intro a ha
  by_contra! many
  exact bad (triple_neighbourhood_cut G sat.prop order mass cap six a (mem_filter.mp ha).2 (by omega))

/-- If at most two high vertices have neither root neighbourhood, then the
roots meet in six points. The other two meet in eight and have identical
three-point traces outside the union of the two root neighbourhoods. -/
private theorem two_remaining_rows (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (six : (univ.filter (fun x => G.degree x=9)).card=6)
    (bad : ¬∃ color : V → Bool,lossOn G univ color≤34)
    (a b : V) (da : G.degree a=9) (db : G.degree b=9)
    (close : (G.neighborFinset a∩G.neighborFinset b).card=6 ∨ (G.neighborFinset a∩G.neighborFinset b).card=8) :
    let A := univ.filter fun i => G.degree i=9
    let B := A.filter fun i => G.neighborFinset i≠G.neighborFinset a ∧ G.neighborFinset i≠G.neighborFinset b
    let D := Aᶜ\(G.neighborFinset a∪G.neighborFinset b)
    B.card≤2 → (G.neighborFinset a∩G.neighborFinset b).card=6 ∧
      ∃ c d, c≠d ∧ B={c,d} ∧ (G.neighborFinset c∩G.neighborFinset d).card=8 ∧
        (G.neighborFinset c∩D).card=3 ∧ G.neighborFinset c∩D=G.neighborFinset d∩D := by
  classical
  intro A B D few
  let o : Obstruction G := ⟨ht,order,mass,cap,six,bad⟩
  let f (i : V) := (R G a b i).card
  have sub : B⊆A := filter_subset _ _
  have restrict : (∑ i∈B,f i)=(∑ i∈A,f i) := by
    apply sum_subset sub
    intro i hi ni
    apply ((row G o da db close i (mem_filter.mp hi).2).2.2.1).mpr
    by_contra! neither
    exact ni (mem_filter.mpr ⟨hi,neither⟩)
  have floor : 5≤∑ i∈B,f i := by
    rw [restrict]
    rcases close with m|m
    · exact ((sizes G o da db (.inl m)).1 m).2.2
    · exact (by decide : 5≤10).trans (((sizes G o da db (.inr m)).2 m).2.2)
  have maxrow (i) (hi : i∈B) : f i≤4 := by
    have q := (row G o da db close i (mem_filter.mp (sub hi)).2).2.2.2.1
    change (R G a b i).card≤4; omega
  have bound := sum_le_sum maxrow
  rw [sum_const,Nat.nsmul_eq_mul] at bound
  obtain ⟨c,d,ne,set⟩ := card_eq_two.mp (show B.card=2 by omega)
  have atC : c∈B := set ▸ by simp
  have atD : d∈B := set ▸ by simp
  have dc := (mem_filter.mp (sub atC)).2
  have dd := (mem_filter.mp (sub atD)).2
  have different : N G c≠N G d := by
    intro e
    let U : Finset (Finset V) := {N G a,N G b,N G d}
    have inc : A.image (N G)⊆U := by
      intro t h; obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      simp only [U,mem_insert,mem_singleton]
      by_cases v : N G i=N G a
      · exact .inl v
      by_cases w : N G i=N G b
      · exact .inr (.inl w)
      have p : i∈B := mem_filter.mpr ⟨hi,v,w⟩
      rw [set] at p; simp only [mem_insert,mem_singleton] at p
      rcases p with rfl|rfl
      · exact .inr (.inr e)
      · exact .inr (.inr rfl)
    have lim := card_le_card inc
    have l : U.card≤3 := by dsimp [U]; grind [card_insert_le,card_singleton]
    exact bad (CloseRows86.six_three_types_cut G ht order mass cap six (lim.trans l))
  have sum : (∑ i∈H G,(R G a b i).card)=f c+f d := by
    change (∑ i∈A,f i)=_; rw [←restrict,set]; simp [ne]
  obtain ⟨m6,rc,eq,_,_,m8⟩ := packed_pair G o da db dc dd different close sum
  exact ⟨m6,c,d,ne,set,m8,rc,eq⟩

set_option maxHeartbeats 900000 in
/-- At least three high vertices have neither root neighbourhood for every
six- or eight-point pair in an obstruction. -/
theorem three_outside_each_close_pair (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (six : (univ.filter (fun x => G.degree x=9)).card=6)
    (bad : ¬∃ color : V → Bool,lossOn G univ color≤34)
    (a b : V) (da : G.degree a=9) (db : G.degree b=9)
    (close : (G.neighborFinset a∩G.neighborFinset b).card=6 ∨ (G.neighborFinset a∩G.neighborFinset b).card=8) :
    3≤((univ.filter fun i => G.degree i=9).filter (fun i =>
      G.neighborFinset i≠G.neighborFinset a ∧ G.neighborFinset i≠G.neighborFinset b)).card := by
  classical
  let o : Obstruction G := ⟨ht,order,mass,cap,six,bad⟩
  let A := H G
  let B := A.filter fun i => N G i≠N G a ∧ N G i≠N G b
  let S := W G a b
  let D := K G a b
  change 3≤B.card; by_contra! few
  obtain ⟨m6,c,d,ne,set,m8,uc,same⟩ := two_remaining_rows G ht order mass cap six bad a b da db close (show B.card≤2 by omega)
  change B={c,d} at set
  have hc : c∈B := set ▸ by simp
  have hd : d∈B := set ▸ by simp
  have high (x) (hx : x∈B) : G.degree x=9 := (mem_filter.mp (mem_filter.mp hx).1).2
  have dc := high c hc; have dd := high d hd
  have k4 : D.card=4 := ((sizes G o da db close).1 m6).1
  change (R G a b c).card=3 at uc
  change R G a b c=R G a b d at same
  have ud : (R G a b d).card=3 := same ▸ uc
  have rr := row G o da db close c dc; have rr' := row G o da db close d dd
  let X := N G c∩S
  let Y := N G d∩S
  have cx := rr.1; have cy := rr'.1
  have x6 : X.card=6 := by change (N G c∩W G a b).card=6; omega
  have y6 : Y.card=6 := by change (N G d∩W G a b).card=6; omega
  have seven : 7≤(X∪Y).card := by
    have lim (i j : Finset V) (p : i.card=6) (q : j.card=6) (small : (i∪j).card≤6) : i=j := by
      have l := eq_of_subset_of_card_le (show i⊆i∪j from subset_union_left) (by omega)
      have r := eq_of_subset_of_card_le (show j⊆i∪j from subset_union_right) (by omega)
      exact l.trans r.symm
    by_contra! n
    have equal := lim X Y x6 y6 (by omega)
    have sep : Disjoint X (R G a b c) := Finset.disjoint_left.mpr fun _ x r => (mem_sdiff.mp (mem_inter.mp r).2).2 (mem_inter.mp x).2
    have incl : X∪R G a b c⊆N G c∩N G d := by
      intro i hi; rcases mem_union.mp hi with h|h
      · exact mem_inter.mpr ⟨(mem_inter.mp h).1,(mem_inter.mp (show i∈Y from equal ▸ h)).1⟩
      · exact mem_inter.mpr ⟨(mem_inter.mp h).1,(mem_inter.mp (show i∈R G a b d from same ▸ h)).1⟩
    have up := card_le_card incl; rw [card_union_of_disjoint sep,x6,uc,m8] at up; omega
  have ia := (obstruction_profile G ht order cap bad).1
  have low (v : V) (dv : G.degree v=9) : N G v⊆Aᶜ := fun x hx => mem_compl.mpr fun ax =>
    ia v (mem_filter.mpr ⟨mem_univ _,dv⟩) x ax ((G.mem_neighborFinset _ _).mp hx)
  have sLow : S⊆Aᶜ := union_subset (low a da) (low b db)
  have finish (v t : V) (dv : G.degree v=9) (dt : G.degree t=9)
      (decomp : S=N G v∪N G t) (vt : m G t v=6) (yt : Y=N G d∩N G t)
      (bt : N G t≠N G c ∧ N G t≠N G d)
      (reps : ∀ i∈A,N G i=N G v ∨ N G i=N G t ∨ i=c ∨ i=d) : False := by
    have td : m G t d=6 := (msymm G t d).trans ((congrArg card yt).symm.trans y6)
    have rt := row G o dc dd (.inr m8) t dt
    have nz : (R G c d t).card≠0 := fun z => (rt.2.2.1.mp z).elim bt.1 bt.2
    have opt := rt.2.2.2.2 m8
    have cnt := rt.1
    have upper : (N G t∩W G c d).card≤6 := by omega
    have yin : Y⊆N G t := yt ▸ inter_subset_right
    have nope : ¬X⊆N G t := by
      intro sub
      have incl : X∪Y⊆N G t∩W G c d := by
        intro i hi; rcases mem_union.mp hi with x|y
        · exact mem_inter.mpr ⟨sub x,mem_union_left _ (mem_inter.mp x).1⟩
        · exact mem_inter.mpr ⟨yin y,mem_union_right _ (mem_inter.mp y).1⟩
      have h := card_le_card incl; omega
    obtain ⟨p,px,pt⟩ := not_subset.mp nope
    have ps := (mem_inter.mp px).2
    have pc := (mem_inter.mp px).1
    have pv : p∈N G v := (mem_union.mp (show p∈N G v∪N G t from decomp ▸ ps)).resolve_right pt
    have pd : p∉N G d := fun h => pt (yin (mem_inter.mpr ⟨h,ps⟩))
    have kp : p∈K G t d := mem_sdiff.mpr ⟨sLow ps,fun h => (mem_union.mp h).elim pt pd⟩
    have deg8 := ((SixBlocks86.residual_counts G ht order mass cap six bad t d dt dd (.inl td)).2.2.2.1 p kp).1
    have boundS : (N G p∩S).card≤3 := by
      have incl : N G p∩S⊆N G t\N G v := by
        intro i hi
        have iv : i∉N G v := fun h => neighbor_independent G ht v p i pv h ((G.mem_neighborFinset _ _).mp (mem_inter.mp hi).1)
        have iss := (mem_inter.mp hi).2; rw [decomp] at iss
        exact mem_sdiff.mpr ⟨(mem_union.mp iss).resolve_left iv,iv⟩
      have l := card_le_card incl
      have id := card_sdiff_add_card_inter (N G t) (N G v)
      change _+m G t v=(N G t).card at id; rw [vt,ns G _ dt] at id; omega
    have boundD : (N G p∩D).card≤1 := by
      have incl : N G p∩D⊆D\R G a b c := fun i hi => mem_sdiff.mpr ⟨(mem_inter.mp hi).2,
        fun hit => neighbor_independent G ht c p i pc (mem_inter.mp hit).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp hi).1)⟩
      have l := card_le_card incl
      rw [card_sdiff_of_subset (show R G a b c⊆D from inter_subset_right),k4,uc] at l; omega
    let C := A.filter fun i => N G i=N G v
    have two : C.card≤2 := by
      by_contra! many
      exact bad (triple_neighbourhood_cut G ht order mass cap six v dv (show 3≤C.card by omega))
    have boundA : (N G p∩A).card≤3 := by
      have incl : N G p∩A⊆insert c C := by
        intro i hi
        have hai := (mem_inter.mp hi).2
        have pi : p∈N G i := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp hi).1).symm
        rcases reps i hai with ev|et|ic|id
        · exact mem_insert_of_mem (mem_filter.mpr ⟨hai,ev⟩)
        · exact (pt (et ▸ pi)).elim
        · exact mem_insert.mpr (.inl ic)
        · exact (pd (id ▸ pi)).elim
      have l := (card_le_card incl).trans (card_insert_le c C); omega
    have full : N G p⊆(N G p∩S)∪(N G p∩D)∪(N G p∩A) := by
      intro i hi
      by_cases ai : i∈A
      · exact mem_union_right _ (mem_inter.mpr ⟨hi,ai⟩)
      by_cases si : i∈S
      · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hi,si⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hi,mem_sdiff.mpr ⟨mem_compl.mpr ai,si⟩⟩))
    have lim := (card_le_card full).trans (card_union_le _ _)
    have lim' := card_union_le (N G p∩S) (N G p∩D)
    change (G.neighborFinset p).card≤_ at lim; rw [G.card_neighborFinset_eq_degree,deg8] at lim; omega
  have rep (i) (hi : i∈A) : N G i=N G a ∨ N G i=N G b ∨ i=c ∨ i=d := by
    by_cases e : N G i=N G a
    · exact .inl e
    by_cases f : N G i=N G b
    · exact .inr (.inl f)
    have p : i∈B := mem_filter.mpr ⟨hi,e,f⟩
    rw [set] at p
    simp only [mem_insert,mem_singleton] at p; exact .inr (.inr p)
  have ca := (mem_filter.mp hc).2
  have de := (mem_filter.mp hd).2
  rcases rr'.2.1 with ya|yb
  · apply finish b a db da (union_comm _ _) m6 ya ⟨ca.1.symm,de.1.symm⟩
    intro i hi
    rcases rep i hi with h|h|h
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr h)
  · exact finish a b da db rfl ((msymm G b a).trans m6) yb ⟨ca.2.symm,de.2.symm⟩ rep

/-- Distinct repeated high neighbourhoods in an obstruction meet in exactly
three, four, or five vertices. -/
theorem repeated_pair_overlap (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (six : (univ.filter (fun x => G.degree x=9)).card=6)
    (bad : ¬∃ color : V → Bool,lossOn G univ color≤34)
    (a b : V) (da : G.degree a=9) (db : G.degree b=9) (diff : G.neighborFinset a≠G.neighborFinset b) :
    let A := univ.filter fun i => G.degree i=9
    2≤(A.filter (fun i => G.neighborFinset i=G.neighborFinset a)).card →
    2≤(A.filter (fun i => G.neighborFinset i=G.neighborFinset b)).card →
    let n := (G.neighborFinset a∩G.neighborFinset b).card
    n=3 ∨ n=4 ∨ n=5 := by
  classical
  intro A twoA twoB n
  let P := A.filter fun i => N G i=N G a
  let Q := A.filter fun i => N G i=N G b
  let B := A.filter fun i => N G i≠N G a ∧ N G i≠N G b
  change 2≤P.card at twoA; change 2≤Q.card at twoB
  have sep : Disjoint P Q := Finset.disjoint_left.mpr fun _ p q => diff ((mem_filter.mp p).2.symm.trans (mem_filter.mp q).2)
  have sub : P∪Q⊆A := union_subset (filter_subset _ _) (filter_subset _ _)
  have out : A\(P∪Q)=B := by ext i; simp [P,Q,B]; tauto
  have small : B.card≤2 := by
    rw [←out,card_sdiff_of_subset sub,card_union_of_disjoint sep,show A.card=6 from six]; omega
  have notClose : ¬Close G a b := by
    intro yes
    have many : 3≤B.card := three_outside_each_close_pair G ht order mass cap six bad a b da db yes
    omega
  have upper : n≤8 := distinct_bound G db da diff
  have no7 : n≠7 := CloseRows86.not_seven G ht order mass cap six bad b a db da
  have lower : 3≤n := by
    by_contra! low
    let f (i : V) := m G i a
    let Z := A.filter fun i => f i≤4
    have switch := SevenPairs86.high_overlap_budget_86 G ht order mass cap bad a da
    change _+(∑ i∈Z,(9-2*f i))≤A.card at switch
    have val (i) (hi : i∈Q) : f i=n := by
      change (N G i∩N G a).card=n; rw [(mem_filter.mp hi).2]; exact msymm G b a
    have inc : Q⊆Z := fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,(val i hi).le.trans (by omega)⟩
    have lim := sum_le_sum_of_subset (f:=fun i => 9-2*f i) inc
    have rows := sum_le_sum (s:=Q) (fun i hi => show 5≤9-2*f i by rw [val i hi]; omega)
    rw [sum_const,Nat.nsmul_eq_mul] at rows
    rw [show A.card=6 from six] at switch
    omega
  change ¬(n=6 ∨ n=8) at notClose; omega

#print axioms triple_neighbourhood_cut
#print axioms twin_classes_at_most_two
#print axioms three_outside_each_close_pair
#print axioms repeated_pair_overlap
end Erdos23AdjacentNine.TripleClass86
