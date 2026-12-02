import OppositeLeaves

/-! A residual square with two leaves at one corner. The external neighbours
of the two opposite square vertices force missing pairs in the root
neighbourhoods. Most incidences of the other four residual vertices require
additional missing pairs. Charging them on either side rules out the last
six-edge residual. -/
open Finset SimpleGraph
namespace Erdos23AdjacentNine.CommonLeaves
open private mask mask_add mask_disjoint internal_sum Independent neighbor_independent
  FiveHighParts.induced_volume from AdjacentNine
open private DenseThirteen.holes from Thirteen
open private SixIsolateCut.holes_sum from SixIsolateCut
open private SixCycleCut.n SixCycleCut.score SixCycleCut.cut_bound SixCycleCut.symmetry
  SixCycleCut.nonedge_common from SixCycleCut
open private OppositeLeaves.square_regular from OppositeLeaves
open private SixTailCut.attachment_budget from SixTailCut
local notation "n" => SixCycleCut.n
local notation "score" => SixCycleCut.score
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem incompatible : ∀ a b c d : Fin 5,
    let A := 4-a.val
    let B := 6-b.val
    let h := a.val*A+b.val*B-c.val*d.val
    let J := b.val-c.val
    let K := B-d.val
    2≤b.val → c.val≤min a.val b.val → d.val≤min A B →
    2≤c.val+d.val →
    h+(a.val+b.val+8)≤20+J*(2-(3-K)) →
    h+(A+B+8)≤20+K*(2-(3-J)) → False := by
  intro a b
  fin_cases a <;> fin_cases b <;> decide

open scoped Classical

-- Count forced missing pairs row by row. A row meeting the first hub m
-- sees none of P. A row meeting the second hub j can only see the two
-- leaves of P, and each leaf sees at least three vertices on the far side.
private theorem charge (ht : G.CliqueFree 3) (cap : ∀ x,G.degree x≤8)
    (X Y P : Finset V) (yp : Disjoint Y P) (yc : Y.card=8) (m j p q : V)
    (allM : ∀ z∈P,G.Adj m z)
    (allJ : ∀ z∈P,¬G.Adj j z → z=p ∨ z=q)
    (mp : G.Adj m p) (mq : G.Adj m q) (lp : 3≤n G Y p) (lq : 3≤n G Y q) :
    let M := mask G X m
    let J := mask G X j
    let U := mask G Y m
    let D := mask G Y j
    let H := M.card*U.card+J.card*D.card-(M∩J).card*(U∩D).card
    H+score G X P≤(DenseThirteen.holes G X Y).card+(J\M).card*(2-(3-(D\U).card)) := by
  classical
  intro M J U D H
  let base := fun x : V => (if x∈M then U else ∅)∪(if x∈J then D else ∅)
  let hole := fun x : V => Y\G.neighborFinset x
  let pen := 2-(3-(D\U).card)
  have missing (t x : V) (hit : G.Adj t x) : mask G Y t⊆hole x := by
    intro y ym
    exact mem_sdiff.mpr ⟨(mem_inter.mp ym).2,fun e => neighbor_independent G ht t x y
      ((G.mem_neighborFinset _ _).mpr hit) (mem_inter.mp ym).1 ((G.mem_neighborFinset _ _).mp e)⟩
  have adj {x t : V} (h : x∈mask G X t) := (G.mem_neighborFinset _ _).mp (mem_inter.mp h).1
  have row (x : V) : (base x).card+n G P x≤(hole x).card+(if x∈J\M then pen else 0) := by
    by_cases xm : x∈M
    · have zero : mask G P x=∅ := eq_empty_iff_forall_notMem.mpr fun z zm =>
        neighbor_independent G ht m x z ((G.mem_neighborFinset _ _).mpr (adj xm))
          ((G.mem_neighborFinset _ _).mpr (allM z (mem_inter.mp zm).2)) ((G.mem_neighborFinset _ _).mp (mem_inter.mp zm).1)
      change (base x).card+(mask G P x).card≤_
      rw [zero,card_empty,add_zero]
      have sub : base x⊆hole x := by
        by_cases xj : x∈J
        · simpa [base,xm,xj] using union_subset (missing m x (adj xm)) (missing j x (adj xj))
        · simpa [base,xm,xj] using missing m x (adj xm)
      exact (card_le_card sub).trans (Nat.le_add_right ..)
    by_cases xj : x∈J
    · have lone : mask G P x⊆{p,q} := by
        intro z zm
        have no : ¬G.Adj j z := neighbor_independent G ht x j z
          ((G.mem_neighborFinset _ _).mpr (adj xj).symm) (mem_inter.mp zm).1
        simpa only [mem_insert,mem_singleton] using allJ z (mem_inter.mp zm).2 no
      have two : n G P x≤2 := (card_le_card lone).trans (card_le_two)
      have baseEq : base x=D := by simp [base,xm,xj]
      have sub := missing j x (adj xj)
      have price (l : V) (xl : G.Adj x l) (ml : G.Adj m l) (big : 3≤n G Y l) :
          3-(D\U).card≤(hole x\D).card := by
        let F := mask G Y l
        have small : F∩D⊆D\U := fun z zm => mem_sdiff.mpr ⟨(mem_inter.mp zm).2,fun zu =>
          Finset.disjoint_left.mp (mask_disjoint G ht Y ml) zu (mem_inter.mp zm).1⟩
        have room : F\D⊆hole x\D := fun w wm => mem_sdiff.mpr ⟨missing l x xl.symm (mem_sdiff.mp wm).1,(mem_sdiff.mp wm).2⟩
        have part := card_sdiff_add_card_inter F D
        have below := card_le_card small
        have above := card_le_card room
        change 3≤F.card at big
        omega
      have paid : n G P x≤(hole x\D).card+pen := by
        by_cases pos : 0<n G P x
        · obtain ⟨z,zm⟩ := card_pos.mp pos
          have zx := (G.mem_neighborFinset _ _).mp (mem_inter.mp zm).1
          have cases := lone zm
          simp only [mem_insert,mem_singleton] at cases
          have cost : 3-(D\U).card≤(hole x\D).card :=
            cases.elim (fun h => price p (h ▸ zx) mp lp) (fun h => price q (h ▸ zx) mq lq)
          dsimp only [pen]
          omega
        · omega
      have dc := card_sdiff_of_subset sub
      have dc' := card_le_card sub
      change (hole x\D).card=(hole x).card-D.card at dc
      change D.card≤(hole x).card at dc'
      rw [baseEq,if_pos (mem_sdiff.mpr ⟨xj,xm⟩)]
      omega
    · have deg := mask_add G x Y P yp
      have hi := card_le_card (inter_subset_left : mask G (Y∪P) x⊆G.neighborFinset x)
      rw [G.card_neighborFinset_eq_degree] at hi
      change (mask G (Y∪P) x).card≤G.degree x at hi
      have eq := card_sdiff_add_card_inter Y (G.neighborFinset x)
      rw [yc,inter_comm Y] at eq
      change (hole x).card+(mask G Y x).card=8 at eq
      have := cap x
      simp only [base,xm,xj,if_false,union_empty,card_empty,zero_add,mem_sdiff,false_and,add_zero]
      change (mask G P x).card≤_
      omega
  have counts (S : Finset V) (ss : S⊆X) (k : ℕ) : (∑ x∈X,if x∈S then k else 0)=S.card*k := by
    rw [←sum_filter]
    have eq : X.filter (fun x => x∈S)=S := by ext; simp [and_iff_right_of_imp (fun h => ss h)]
    rw [eq,sum_const,Nat.nsmul_eq_mul]
  have baseSum : (∑ x∈X,(base x).card)=H := by
    have each (x : V) : (base x).card+(if x∈M∩J then (U∩D).card else 0)=
        (if x∈M then U.card else 0)+(if x∈J then D.card else 0) := by
      by_cases xm : x∈M <;> by_cases xj : x∈J <;>
        simp [base,xm,xj,card_union_add_card_inter]
    have eq := sum_congr (s₁:=X) rfl fun x _ => each x
    rw [sum_add_distrib,sum_add_distrib,counts M inter_subset_right,counts J inter_subset_right,
      counts (M∩J) (inter_subset_left.trans inter_subset_right)] at eq
    dsimp only [H]
    omega
  have total := sum_le_sum (s:=X) fun x _ => row x
  rw [sum_add_distrib,sum_add_distrib,counts (J\M) (sdiff_subset.trans inter_subset_right),baseSum] at total
  rw [SixIsolateCut.holes_sum]
  exact total

-- Recover the two opposite square vertices, their shared corner and the
-- four-vertex independent side directly from the graph of the residual.
private theorem shape (ht : G.CliqueFree 3) (R S : Finset V) (six : R.card=6)
    (ss : S⊆R) (sc : S.card=4) (edges : (G.induce (S:Set V)).edgeFinset.card=4)
    (p q m : V) (pq : p≠q) (rest : R\S={p,q}) (ms : m∈S)
    (pm : mask G R p={m}) (qm : mask G R q={m}) :
    let P := mask G R m
    ∃ j∈S,∃ z∈S,j≠m ∧ ¬G.Adj m j ∧ G.Adj m z ∧ G.Adj j z ∧
      n G R m=4 ∧ n G R j=2 ∧ n G R z=2 ∧ P∪{m,j}=R ∧
      (∀ x∈P,¬G.Adj j x → x=p ∨ x=q) := by
  classical
  intro P
  have reg := OppositeLeaves.square_regular G ht S sc edges
  let K := mask G S m
  have kc : K.card=2 := reg m ms
  have km : m∉K := fun h => G.loopless.irrefl _ ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1)
  have ins : insert m K⊆S := insert_subset ms inter_subset_right
  have one : (S\insert m K).card=1 := by rw [card_sdiff_of_subset ins,sc,card_insert_of_notMem km,kc]
  obtain ⟨j,hj⟩ := card_eq_one.mp one
  have jm : j∈S\insert m K := hj ▸ mem_singleton_self j
  have js := (mem_sdiff.mp jm).1
  have jn : j≠m := fun h => (mem_sdiff.mp jm).2 (mem_insert.mpr (Or.inl h))
  have nj : ¬G.Adj m j := fun h => (mem_sdiff.mp jm).2 (mem_insert_of_mem
    (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h,js⟩ : j∈K))
  have cover : insert m K∪{j}=S := by rw [←hj,union_sdiff_of_subset ins]
  have jK : mask G S j=K := by
    apply eq_of_subset_of_card_le
    · intro x xm
      have xs := (mem_inter.mp xm).2
      have jx := (G.mem_neighborFinset _ _).mp (mem_inter.mp xm).1
      rw [←cover,mem_union,mem_insert,mem_singleton] at xs
      rcases xs with (e|k)|e
      · exact (nj (e ▸ jx.symm)).elim
      · exact k
      · exact (G.loopless.irrefl j (e ▸ jx)).elim
    · change K.card≤n G S j
      rw [kc,reg j js]
  obtain ⟨z,zk⟩ := card_pos.mp (show 0<K.card by omega)
  have zs : z∈S := (mem_inter.mp zk).2
  have mz := (G.mem_neighborFinset _ _).mp (mem_inter.mp zk).1
  have jz := (G.mem_neighborFinset _ _).mp (mem_inter.mp (jK ▸ zk : z∈mask G S j)).1
  have join : S∪{p,q}=R := by rw [←rest,union_sdiff_of_subset ss]
  have sep : Disjoint S ({p,q} : Finset V) := rest ▸ disjoint_sdiff
  have leaf (x : V) (xr : x∈R) (l : V) (hl : mask G R l={m}) : G.Adj x l ↔ x=m := by
    constructor
    · intro xl
      exact mem_singleton.mp (hl ▸ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xl.symm,xr⟩ : x∈mask G R l))
    · intro eq
      subst x
      have hit : m∈mask G R l := hl ▸ mem_singleton_self m
      exact ((G.mem_neighborFinset _ _).mp (mem_inter.mp hit).1).symm
  have leaves : mask G {p,q} m={p,q} := inter_eq_right.mpr fun x xm => by
    rcases (mem_insert.mp xm) with h|h
    · exact h ▸ (G.mem_neighborFinset _ _).mpr ((leaf m (ss ms) p pm).mpr rfl)
    · exact (mem_singleton.mp h) ▸ (G.mem_neighborFinset _ _).mpr ((leaf m (ss ms) q qm).mpr rfl)
  have four := mask_add G m S {p,q} sep
  rw [join,leaves,card_pair pq,show (mask G S m).card=2 from kc] at four
  have trim (x) (xs : x∈S) (xn : x≠m) : n G R x=2 := by
    have zero : mask G {p,q} x=∅ := eq_empty_iff_forall_notMem.mpr fun t tm => by
      have xt := (G.mem_neighborFinset _ _).mp (mem_inter.mp tm).1
      rcases mem_insert.mp (mem_inter.mp tm).2 with h|h
      · exact xn ((leaf x (ss xs) p pm).mp (h ▸ xt))
      · exact xn ((leaf x (ss xs) q qm).mp ((mem_singleton.mp h) ▸ xt))
    have h := mask_add G x S {p,q} sep
    rw [join,zero,card_empty,add_zero] at h
    exact h.trans (reg x xs)
  have part : P∪{m,j}=R := by
    have dis : Disjoint P ({m,j} : Finset V) := Finset.disjoint_left.mpr fun x xp xh => by
      have mx := (G.mem_neighborFinset _ _).mp (mem_inter.mp xp).1
      rcases mem_insert.mp xh with h|h
      · exact G.loopless.irrefl m (h ▸ mx)
      · exact nj ((mem_singleton.mp h) ▸ mx)
    apply eq_of_subset_of_card_le (union_subset inter_subset_right (insert_subset (ss ms) (singleton_subset_iff.mpr (ss js))))
    change R.card≤(P∪{m,j}).card
    rw [card_union_of_disjoint dis,card_pair jn.symm,show P.card=4 from four,six]
  refine ⟨j,js,z,zs,jn,nj,mz,jz,four,trim j js jn,trim z zs mz.ne.symm,part,?_⟩
  intro x xp no
  have xr := (mem_inter.mp xp).2
  rw [←join,mem_union] at xr
  refine xr.elim (fun xs => ?_) (by simpa only [mem_insert,mem_singleton] using id)
  have xk : x∈K := mem_inter.mpr ⟨(mem_inter.mp xp).1,xs⟩
  exact (no ((G.mem_neighborFinset _ _).mp (mem_inter.mp (jK ▸ xk : x∈mask G S j)).1)).elim

private theorem shared (ht : G.CliqueFree 3) (X : Finset V) (r : V) (rx : r∈X) (size : X.card=8)
    (m j z : V) (mz : G.Adj m z) (jz : G.Adj j z) (rm : ¬G.Adj m r)
    (rj : ¬G.Adj j r) (rz : ¬G.Adj z r) :
    n G X m+n G X j+n G X z≤7+(mask G X m∩mask G X j).card := by
  classical
  have avoid (t : V) (tr : ¬G.Adj t r) : mask G X t⊆X.erase r := fun w wm =>
    mem_erase.mpr ⟨fun eq => tr (eq ▸ (G.mem_neighborFinset _ _).mp (mem_inter.mp wm).1),(mem_inter.mp wm).2⟩
  have lim := card_le_card (union_subset (union_subset (avoid m rm) (avoid j rj)) (avoid z rz))
  rw [card_erase_of_mem rx,size,card_union_of_disjoint (disjoint_union_left.mpr
    ⟨mask_disjoint G ht X mz,mask_disjoint G ht X jz⟩)] at lim
  have cnt := card_union_add_card_inter (mask G X m) (mask G X j)
  change (mask G X m).card+(mask G X j).card+(mask G X z).card≤_
  omega

/-- The global cut exists whenever the six common nonneighbours of
adjacent roots span exactly six edges, including the common-parent case. -/
theorem six_edges_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : 86≤G.edgeFinset.card) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=6 →
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro R six e
  by_contra bad
  obtain ⟨S,sub,sc,es,p,q,pq,rest,m,ms,pm,qm⟩ :=
    OppositeLeaves.common_parent_necessary G sat order mass cap uv six e bad
  let P := mask G R m
  obtain ⟨j,js,z,zs,jm,no,mz,jz,degM,degJ,degZ,part,clean⟩ :=
    shape G sat.prop R S six sub sc es p q m pq rest ms pm qm
  let H : Finset V := {m,j}
  let A := G.neighborFinset u
  let B := G.neighborFinset v
  let a := n G A m
  let b := n G A j
  let a' := n G B m
  let b' := n G B j
  let c := (mask G A m∩mask G A j).card
  let d := (mask G B m∩mask G B j).card
  have ab : Disjoint A B := by simpa [A,B,mask] using mask_disjoint G sat.prop univ uv
  have sizes := six
  change (A∪B)ᶜ.card=6 at sizes
  rw [card_compl,order,card_union_of_disjoint ab] at sizes
  have acap : A.card≤8 := by simpa [A] using cap u
  have bcap : B.card≤8 := by simpa [B] using cap v
  have ac : A.card=8 := by omega
  have bc : B.card=8 := by omega
  obtain ⟨budget,ctl⟩ := SixTailCut.attachment_budget G sat order mass cap uv six e bad
  have rev : (B∪A)ᶜ=R := by rw [union_comm]
  have budget' := (SixTailCut.attachment_budget G sat order mass cap uv.symm
    (by change (B∪A)ᶜ.card=6; rwa [rev]) (by
      change (G.induce (↑((B∪A)ᶜ : Finset V) : Set V)).edgeFinset.card=6
      rwa [rev]) bad).1
  change (DenseThirteen.holes G A B).card≤20 at budget
  change (DenseThirteen.holes G B A).card≤20 at budget'
  have ext (x) (xr : x∈R) : n G A x+n G B x+n G R x=8 := (ctl x xr).2.2.2
  have mdeg := ext m (sub ms)
  have jdeg := ext j (sub js)
  have zdeg := ext z (sub zs)
  rw [degM] at mdeg
  rw [degJ] at jdeg
  rw [degZ] at zdeg
  change a+a'+4=8 at mdeg
  change b+b'+2=8 at jdeg
  have ma : a≤4 := (ctl m (sub ms)).2.1
  have ja : b≤4 := (ctl j (sub js)).2.1
  have jb : b'≤4 := (ctl j (sub js)).2.2.1
  have common (X : Finset V) : (mask G X m∩mask G X j).card≤min (n G X m) (n G X j) :=
    le_min (card_le_card inter_subset_left) (card_le_card inter_subset_right)
  have ca : c≤min a b := common A
  have db : d≤min a' b' := common B
  have away (s) (sr : s∈R) : ¬G.Adj u s ∧ ¬G.Adj v s := by simpa [R] using sr
  have shareA := shared G sat.prop A v ((G.mem_neighborFinset _ _).mpr uv) ac m j z mz jz
    (fun h => (away m (sub ms)).2 h.symm) (fun h => (away j (sub js)).2 h.symm) (fun h => (away z (sub zs)).2 h.symm)
  have shareB := shared G sat.prop B u ((G.mem_neighborFinset _ _).mpr uv.symm) bc m j z mz jz
    (fun h => (away m (sub ms)).1 h.symm) (fun h => (away j (sub js)).1 h.symm) (fun h => (away z (sub zs)).1 h.symm)
  change a+b+n G A z≤7+c at shareA
  change a'+b'+n G B z≤7+d at shareB
  have overlap : 2≤c+d := by omega
  have pr : p∈R := (mem_sdiff.mp (rest ▸ (by simp) : p∈R\S)).1
  have qr : q∈R := (mem_sdiff.mp (rest ▸ (by simp) : q∈R\S)).1
  have leaf (l) (lr : l∈R) (root : G.neighborFinset l∩R={m}) :
      G.Adj m l ∧ 3≤n G A l ∧ 3≤n G B l := by
    have ldeg := ext l lr
    have inside : n G R l=1 := (congrArg card root).trans (card_singleton _)
    rw [inside] at ldeg
    have la : n G A l≤4 := (ctl l lr).2.1
    have lb : n G B l≤4 := (ctl l lr).2.2.1
    have hit : m∈G.neighborFinset l∩R := root ▸ mem_singleton_self m
    exact ⟨((G.mem_neighborFinset _ _).mp (mem_inter.mp hit).1).symm,by omega,by omega⟩
  obtain ⟨mp,pa,pb⟩ := leaf p pr pm
  obtain ⟨mq,qa,qb⟩ := leaf q qr qm
  have allM (t) (tm : t∈P) := (G.mem_neighborFinset _ _).mp (mem_inter.mp tm).1
  have free (k : V) : Independent G (G.neighborFinset k) := fun x xm y ym => neighbor_independent G sat.prop k x y xm ym
  have ip : Independent G P := fun x xm y ym => neighbor_independent G sat.prop m x y (mem_inter.mp xm).1 (mem_inter.mp ym).1
  have ih : Independent G H := by
    intro x xm y ym
    simp only [H,mem_insert,mem_singleton] at xm ym
    rcases xm with rfl|rfl <;> rcases ym with rfl|rfl
    · exact G.loopless.irrefl _
    · exact no
    · exact fun h => no h.symm
    · exact G.loopless.irrefl _
  have sep : Disjoint P H := Finset.disjoint_left.mpr fun x xm xh => by
    rcases mem_insert.mp xh with eq|eq
    · exact G.loopless.irrefl m (eq ▸ allM x xm)
    · exact no ((mem_singleton.mp eq) ▸ allM x xm)
  have lower (X Y : Finset V) (xy : Disjoint X Y) (split : (X∪Y)ᶜ=R)
      (ix : Independent G X) (iy : Independent G Y) : 18≤score G X P+(n G Y m+n G Y j) := by
    have rpart : P∪H=R := part
    have far : Disjoint (X∪Y) (P∪H) := by rw [rpart,←split]; exact disjoint_compl_right
    have all : (X∪Y)∪(P∪H)=univ := by rw [rpart,←split,union_compl]
    have h := SixCycleCut.cut_bound G X Y P H xy sep far all ix iy ip ih bad
    rw [SixCycleCut.symmetry G Y H] at h
    simpa only [SixCycleCut.score,H,sum_insert (show m∉({j}:Finset V) by simpa using jm.symm),sum_singleton] using h
  have lowA : 18≤score G A P+(a'+b') := lower A B ab rfl (free u) (free v)
  have lowB : 18≤score G B P+(a+b) := lower B A ab.symm rev (free v) (free u)
  have yp (X : Finset V) (dis : Disjoint X R) : Disjoint X P := dis.mono_right inter_subset_right
  have bdis : Disjoint B R := disjoint_compl_right.mono_left (show B⊆A∪B from Finset.subset_union_right)
  have adis : Disjoint A R := disjoint_compl_right.mono_left (show A⊆A∪B from Finset.subset_union_left)
  have chA := charge G sat.prop cap A B P (yp B bdis) bc m j p q allM clean mp mq pb qb
  have chB := charge G sat.prop cap B A P (yp A adis) ac m j p q allM clean mp mq pa qa
  have exclusive (X : Finset V) : (mask G X j\mask G X m).card=n G X j-(mask G X m∩mask G X j).card := by
    have h := card_sdiff_add_card_inter (mask G X j) (mask G X m)
    rw [inter_comm] at h
    change _=(mask G X j).card-_
    omega
  let h := a*a'+b*b'-c*d
  change h+score G A P≤(DenseThirteen.holes G A B).card+_ at chA
  change (a'*a+b'*b-d*c)+score G B P≤(DenseThirteen.holes G B A).card+_ at chB
  simp only [exclusive] at chA chB
  rw [Nat.mul_comm a' a,Nat.mul_comm b' b,Nat.mul_comm d c] at chB
  change h+score G B P≤(DenseThirteen.holes G B A).card+(b'-d)*(2-(3-(b-c))) at chB
  change h+score G A P≤(DenseThirteen.holes G A B).card+(b-c)*(2-(3-(b'-d))) at chA
  have left : h+(a+b+8)≤20+(b-c)*(2-(3-(b'-d))) := by omega
  have right : h+(a'+b'+8)≤20+(b'-d)*(2-(3-(b-c))) := by omega
  have ae : a'=4-a := by omega
  have be : b'=6-b := by omega
  dsimp only [h] at left right
  rw [ae,be] at db left right
  exact incompatible ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨d,by omega⟩
    (by dsimp; omega) ca db overlap left right

#print axioms six_edges_cut

/-- At least six edges anywhere in a six-vertex residual suffice. -/
theorem six_or_more_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : 86≤G.edgeFinset.card) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 → 6≤(G.induce (R:Set V)).edgeFinset.card →
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  intro R six many
  rcases Nat.eq_or_lt_of_le many with eq|more
  · exact six_edges_cut G sat order mass cap uv six eq.symm
  · exact SixSeven.six_seven_neighbourhood_cut G sat order (by omega) cap uv six more

#print axioms six_or_more_cut
/-- In a counterexample, every edge joining two vertices of degree eight
has at most five edges among the common nonneighbours of its endpoints. -/
theorem full_edge_sparse (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : 86≤G.edgeFinset.card) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    G.degree u=8 → G.degree v=8 → (¬∃ c : V → Bool,lossOn G univ c≤34) →
    R.card=6 ∧ (G.induce (R:Set V)).edgeFinset.card≤5 := by
  classical
  intro R du dv bad
  have ab : Disjoint (G.neighborFinset u) (G.neighborFinset v) := by
    simpa [mask] using mask_disjoint G sat.prop univ uv
  have six : R.card=6 := by
    dsimp only [R]
    rw [card_compl,order,card_union_of_disjoint ab,G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree,du,dv]
  refine ⟨six,?_⟩
  by_contra! many
  exact bad (six_or_more_cut G sat order mass cap uv six many)

#print axioms full_edge_sparse
end Erdos23AdjacentNine.CommonLeaves
