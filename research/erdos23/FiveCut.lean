import FiveCenters
import FourResidual

/-! A cut losing at most seventeen edges whenever the eight common
nonneighbors of adjacent degree-seven roots span exactly five edges. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine
open private mask mask_disjoint residual_edge_frame neighbor_independent Independent from AdjacentNine
open private cover_rows private_leaf from Bridge
open private central_row from FiveCenters
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem no_side_counts (d e i h otherD otherE otherI otherH m : ℕ)
    (p : d+e+i+h=6) (q : otherD+otherE+otherI+otherH=6)
    (ds : d+otherD=m) (es : e+otherE=m) (isum : i+otherI+m=5) (pos : 0 < m)
    (left : (0 < e → 2 ≤ otherD) ∧ (0 < d → 2 ≤ otherE) ∧ (2 ≤ d → 3 ≤ otherE) ∧ (0 < h → 1 ≤ otherI) ∧ (0 < i → 3 ≤ otherH))
    (right : (0 < otherE → 2 ≤ d) ∧ (0 < otherD → 2 ≤ e) ∧ (2 ≤ otherD → 3 ≤ e) ∧ (0 < otherH → 1 ≤ i) ∧ (0 < otherI → 3 ≤ h)) : False := by
  obtain ⟨ed,de,d2,hi,ih⟩ := left
  obtain ⟨ed',de',d2',hi',ih'⟩ := right
  omega

/-- The five-edge residual case for maximal triangle-free graphs on 22
vertices with 86 edges, degree cap eight and adjacent degree-seven roots. -/
theorem adjacent_sevens_five_cut_86 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F : Set V)).edgeFinset.card=5 → ∃ b : V → Bool,lossOn G univ b≤34 := by
  classical
  intro F size
  by_contra bad
  let N (x : V) := G.neighborFinset x
  let C := (N u∪N v)\{u,v}
  let W (x : V) := mask G C x
  let J (x : V) := mask G F x
  obtain ⟨s,sf,t,tf,ne,st,ds,dt,hs,ht,fullF,cov,c,cm,c7,sc,fullC⟩ :=
    adjacent_sevens_five_nonadjacent_cover_86 G sat order mass cap uv du dv bad size
  obtain ⟨fc,cc,parts,row,_⟩ := residual_edge_frame G sat.prop order cap uv du dv
  change F.card=8 at fc; change C.card=12 at cc
  change ∀ i∈F,W i∪J i=N i at parts
  change ∀ i∈F,(W i).card+((J i).card+(8-G.degree i))=8 at row
  change (J s).card=3 at ds; change (J t).card=2 at dt
  let A := W s
  let B := W t
  let D := A\B
  let E := B\A
  let I := A∩B
  let H := C\(A∪B)
  have ac : A.card=5 := by have k := row s sf; change (W s).card=5; omega
  have bc : B.card=5 := by have k := row t tf; change (W t).card=5; omega
  have aC : A⊆C := inter_subset_right
  have bC : B⊆C := inter_subset_right
  have ca : c∈A := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr sc,cm⟩
  have subRow := (cover_rows G F sf tf ne cov ds (Or.inr dt)).1
  have privateRow (a b x : V) (af : a∈F) (ax : G.Adj a x) (bx : ¬G.Adj b x)
      (bound : J x⊆{a,b}) : J x={a} := by
    apply Subset.antisymm _ (singleton_subset_iff.mpr (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ax.symm,af⟩))
    intro y ym
    rcases mem_insert.mp (bound ym) with ya|yb
    · exact mem_singleton.mpr ya
    · have eq := mem_singleton.mp yb; subst y
      exact False.elim (bx ((G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1).symm)
  have complement (a x : V) (xf : x∈F) (ax : G.Adj a x) (high : G.degree x=8)
      (five : (W a).card=5) (localRow : J x={a}) : W a∪W x=C := by
    have k := row x xf; rw [localRow,card_singleton,high] at k
    apply eq_of_subset_of_card_le (union_subset (show W a⊆C from inter_subset_right) (show W x⊆C from inter_subset_right))
    rw [card_union_of_disjoint (show Disjoint (W a) (W x) from mask_disjoint G sat.prop C ax),cc,five]; omega
  obtain ⟨z,zf,sz,zt,tz⟩ := private_leaf G sat.prop F ds (Or.inr dt)
  have jz := privateRow s t z sf sz tz (subRow z zf sz.ne.symm zt)
  have cz : A∪W z=C := complement s z zf sz (fullF z zf zt) ac jz
  -- Maximality supplies a common neighbor of the private leaf z and t.
  -- It must be central and cannot see s.
  have nonempty : E.Nonempty := by
    obtain ⟨L,iz,it,zcl,tcl⟩ := exists_of_maximal_cliqueFree_not_adj (n:=2) sat zt (fun e => tz e.symm)
    have one : L.card=1 := by have k := zcl.2; rw [card_insert_of_notMem iz] at k; omega
    obtain ⟨j,eq⟩ := card_eq_one.mp one
    subst L
    have zj : G.Adj z j := zcl.1 (by simp) (by simp) (by simpa using iz)
    have tj : G.Adj t j := tcl.1 (by simp) (by simp) (by simpa using it)
    have jc : j∈C := by
      have m : j∈N z := (G.mem_neighborFinset _ _).mpr zj
      rcases mem_union.mp ((parts z zf).symm ▸ m) with a|a
      · exact (mem_inter.mp a).2
      · exact False.elim (st ((mem_singleton.mp (jz ▸ a)) ▸ tj.symm))
    exact ⟨j,mem_sdiff.mpr ⟨mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr tj,jc⟩,fun ja =>
      disjoint_left.mp (mask_disjoint G sat.prop C sz) ja (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr zj,jc⟩)⟩⟩
  have rowC (x) (xc : x∈C) : 1+(W x).card+(J x).card=G.degree x := central_row G sat.prop uv x xc
  have missing (x b : V) (xc : x∈C) (xb : x∉W b) : b∉J x := by
    intro m
    exact xb (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1).symm,xc⟩)
  have privateBound (a b x : V) (bf : b∈F) (ax : G.Adj a x) (ab : ¬G.Adj a b)
      (xc : x∈C) (xb : x∉W b) : (J x).card+(J a).card+1≤8 := by
    have out : b∉J a := fun m => ab ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)
    have cut : J x⊆F\insert b (J a) := fun y ym => mem_sdiff.mpr ⟨(mem_inter.mp ym).2,fun m =>
      (mem_insert.mp m).elim (fun eq => missing x b xc xb (eq ▸ ym)) (fun a' => disjoint_left.mp (mask_disjoint G sat.prop F ax.symm) ym a')⟩
    have small := card_le_card cut
    have sub : insert b (J a)⊆F := insert_subset bf (show J a⊆F from inter_subset_right)
    have lim := card_le_card sub
    rw [card_sdiff_of_subset sub,fc,card_insert_of_notMem out] at small
    rw [card_insert_of_notMem out,fc] at lim
    omega
  have compSub (a l x : V) (xc : x∈C) (xa : x∉W a) (eq : W a∪W l=C) : W x⊆W a := by
    have lm := (mem_union.mp (eq.symm ▸ xc)).resolve_left xa
    have lx := (G.mem_neighborFinset _ _).mp (mem_inter.mp lm).1
    intro y ym
    exact (mem_union.mp (eq.symm ▸ (mem_inter.mp ym).2)).resolve_right
      (fun yl => disjoint_left.mp (mask_disjoint G sat.prop C lx.symm) ym yl)
  have eRow (x) (xe : x∈E) : W x⊆D ∧ 2≤(W x).card := by
    obtain ⟨xb,xa⟩ := mem_sdiff.mp xe
    have xc := bC xb
    have tx := (G.mem_neighborFinset _ _).mp (mem_inter.mp xb).1
    have high := fullC x xc (fun e => xa (e.symm ▸ ca))
    have small := privateBound t s x sf tx (fun e => st e.symm) xc xa
    have z' := rowC x xc
    exact ⟨fun y ym => mem_sdiff.mpr ⟨compSub s z x xc xa cz ym,fun yb =>
      disjoint_left.mp (mask_disjoint G sat.prop C tx.symm) ym yb⟩,by omega⟩
  obtain ⟨e,em⟩ := nonempty
  have ecard : 2≤D.card := (eRow e em).2.trans (card_le_card (eRow e em).1)
  have split : D∪B=A∪B := sdiff_union_self_eq_union
  have sep : Disjoint D B := sdiff_disjoint
  -- Any shared residual neighbor would need six central neighbors outside
  -- A and B, but their union contains B and at least two more vertices.
  have noShared : Disjoint (J s) (J t) := by
    apply Finset.disjoint_left.mpr
    intro q qs qt
    have sq := (G.mem_neighborFinset _ _).mp (mem_inter.mp qs).1
    have tq := (G.mem_neighborFinset _ _).mp (mem_inter.mp qt).1
    have qf := (mem_inter.mp qs).2
    have dq := card_le_card (subRow q qf sq.ne.symm tq.ne.symm)
    rw [card_pair ne] at dq
    have high := fullF q qf tq.ne.symm
    have rq := row q qf
    have incl : A∪B⊆C\W q := by
      intro x xm
      rcases mem_union.mp xm with a|b
      · exact mem_sdiff.mpr ⟨aC a,fun xq => disjoint_left.mp (mask_disjoint G sat.prop C sq) a xq⟩
      · exact mem_sdiff.mpr ⟨bC b,fun xq => disjoint_left.mp (mask_disjoint G sat.prop C tq) b xq⟩
    have h := card_le_card incl
    rw [←split,card_union_of_disjoint sep,bc,card_sdiff_of_subset (show W q⊆C from inter_subset_right),cc] at h
    change (J q).card≤2 at dq
    omega
  obtain ⟨r,rm⟩ := card_pos.mp (show 0<(J t).card by omega)
  have rf := (mem_inter.mp rm).2
  have tr := (G.mem_neighborFinset _ _).mp (mem_inter.mp rm).1
  have rs : r≠s := fun e => st (e ▸ tr.symm)
  have sr : ¬G.Adj s r := fun a => disjoint_left.mp noShared (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr a,rf⟩) rm
  have rsub : J r⊆{t,s} := by rw [pair_comm]; exact subRow r rf rs tr.ne.symm
  have cr : B∪W r=C := complement t r rf tr (fullF r rf tr.ne.symm) bc (privateRow t s r tf tr sr rsub)
  have lower (x) (xc : x∈C) : 7≤G.degree x := by
    by_cases e : x=c
    · exact e ▸ c7.ge
    · rw [fullC x xc e]; decide
  -- Private leaves at both centers now have complementary central rows.
  -- Every central edge joins D to E, or the intersection I to the outside H.
  have dRow (x) (xd : x∈D) : W x⊆E ∧ 2≤(W x).card ∧ (x≠c → 3≤(W x).card) := by
    obtain ⟨xa,xb⟩ := mem_sdiff.mp xd
    have xc := aC xa
    have sx := (G.mem_neighborFinset _ _).mp (mem_inter.mp xa).1
    have small := privateBound s t x tf sx st xc xb
    have line := rowC x xc; have lo := lower x xc
    refine ⟨fun y ym => mem_sdiff.mpr ⟨compSub t r x xc xb cr ym,fun ya =>
      disjoint_left.mp (mask_disjoint G sat.prop C sx.symm) ym ya⟩,by omega,?_⟩
    intro nx; have hi := fullC x xc nx; omega
  have iRow (x) (xi : x∈I) : W x⊆H ∧ 3≤(W x).card := by
    obtain ⟨xa,xb⟩ := mem_inter.mp xi
    have xc := aC xa
    have sx := (G.mem_neighborFinset _ _).mp (mem_inter.mp xa).1
    have tx := (G.mem_neighborFinset _ _).mp (mem_inter.mp xb).1
    have js : J x⊆F\(J s∪J t) := fun y ym => mem_sdiff.mpr ⟨(mem_inter.mp ym).2,fun m =>
      (mem_union.mp m).elim (fun a => disjoint_left.mp (mask_disjoint G sat.prop F sx.symm) ym a)
        (fun b => disjoint_left.mp (mask_disjoint G sat.prop F tx.symm) ym b)⟩
    have small := card_le_card js
    rw [card_sdiff_of_subset (union_subset (show J s⊆F from inter_subset_right) (show J t⊆F from inter_subset_right)),
      fc,card_union_of_disjoint noShared,ds,dt] at small
    have line := rowC x xc; have lo := lower x xc
    exact ⟨fun y ym => mem_sdiff.mpr ⟨(mem_inter.mp ym).2,fun m => (mem_union.mp m).elim
      (fun a => disjoint_left.mp (mask_disjoint G sat.prop C sx.symm) ym a)
      (fun b => disjoint_left.mp (mask_disjoint G sat.prop C tx.symm) ym b)⟩,by omega⟩
  have hRow (x) (xh : x∈H) : W x⊆I ∧ 1≤(W x).card := by
    obtain ⟨xc,out⟩ := mem_sdiff.mp xh
    have xa : x∉A := fun m => out (mem_union_left _ m)
    have xb : x∉B := fun m => out (mem_union_right _ m)
    have hi := fullC x xc (fun e => xa (e.symm ▸ ca))
    have js : J x⊆F\{s,t} := by
      intro y ym
      refine mem_sdiff.mpr ⟨(mem_inter.mp ym).2,?_⟩
      intro yst
      rcases mem_insert.mp yst with e|e
      · exact missing x s xc xa (e ▸ ym)
      · exact missing x t xc xb ((mem_singleton.mp e) ▸ ym)
    have small := card_le_card js
    rw [card_sdiff_of_subset (insert_subset sf (singleton_subset_iff.mpr tf)),fc,card_pair ne] at small
    have line := rowC x xc
    exact ⟨fun y ym => mem_inter.mpr ⟨compSub s z x xc xa cz ym,compSub t r x xc xb cr ym⟩,by omega⟩
  let U := (N u).erase v
  let T := (N v).erase u
  have core : U∪T=C := by
    ext x
    by_cases e : x=u
    · subst x; simp [U,T,C,N]
    by_cases f : x=v
    · subst x; simp [U,T,C,N]
    simp [U,T,C,N,e,f]
  have u6 : U.card=6 := by change ((N u).erase v).card=6; rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr uv),G.card_neighborFinset_eq_degree,du]
  have t6 : T.card=6 := by change ((N v).erase u).card=6; rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr uv.symm),G.card_neighborFinset_eq_degree,dv]
  have ind (x y : V) : Independent G ((N x).erase y) := fun j jm k km =>
    neighbor_independent G sat.prop x j k (mem_erase.mp jm).2 (mem_erase.mp km).2
  have sepSides : Disjoint U T := Finset.disjoint_left.mpr fun x xu xt =>
    neighbor_independent G sat.prop x u v ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_erase.mp xu).2).symm)
      ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_erase.mp xt).2).symm) uv
  -- Each root side is independent, so all the required neighbors in the
  -- paired region must fit on the opposite six-vertex side.
  let n (S P : Finset V) := (S∩P).card
  have localBounds (P Q : Finset V) (whole : P∪Q=C) (indep : Independent G P) :
      (0<n E P → 2≤n D Q) ∧ (0<n D P → 2≤n E Q) ∧ (2≤n D P → 3≤n E Q) ∧
      (0<n H P → 1≤n I Q) ∧ (0<n I P → 3≤n H Q) := by
    have bound (x) (xp : x∈P) (S : Finset V) (sub : W x⊆S) : (W x).card≤n S Q := by
      apply card_le_card
      intro y ym
      exact mem_inter.mpr ⟨sub ym,(mem_union.mp (whole.symm ▸ (mem_inter.mp ym).2)).resolve_left
        (fun yp => indep x xp y yp ((G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1))⟩
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro pos; obtain ⟨x,xm⟩ := card_pos.mp pos
      obtain ⟨sub,lo⟩ := eRow x (mem_inter.mp xm).1
      exact lo.trans (bound x (mem_inter.mp xm).2 D sub)
    · intro pos; obtain ⟨x,xm⟩ := card_pos.mp pos
      obtain ⟨sub,lo,_⟩ := dRow x (mem_inter.mp xm).1
      exact lo.trans (bound x (mem_inter.mp xm).2 E sub)
    · intro two
      obtain ⟨x,xm,ne⟩ := Finset.exists_mem_ne (s:=D∩P) two c
      obtain ⟨sub,_,lo⟩ := dRow x (mem_inter.mp xm).1
      exact (lo ne).trans (bound x (mem_inter.mp xm).2 E sub)
    · intro pos; obtain ⟨x,xm⟩ := card_pos.mp pos
      obtain ⟨sub,lo⟩ := hRow x (mem_inter.mp xm).1
      exact lo.trans (bound x (mem_inter.mp xm).2 I sub)
    · intro pos; obtain ⟨x,xm⟩ := card_pos.mp pos
      obtain ⟨sub,lo⟩ := iRow x (mem_inter.mp xm).1
      exact lo.trans (bound x (mem_inter.mp xm).2 H sub)
  have cardSides (S : Finset V) (sub : S⊆C) : n S U+n S T=S.card := by
    change (S∩U).card+(S∩T).card=S.card
    rw [←card_union_of_disjoint (sepSides.mono (show S∩U⊆U from inter_subset_right) (show S∩T⊆T from inter_subset_right)),
      ←inter_union_distrib_left,core,inter_eq_left.mpr sub]
  have decomp (P : Finset V) (pc : P⊆C) : n D P+n E P+n I P+n H P=P.card := by
    have counts (X Y : Finset V) : n (X\Y) P+n (X∩Y) P=n X P := by
      have de : (X\Y)∩P=(X∩P)\(Y∩P) := by ext x; simp; tauto
      have ie : (X∩Y)∩P=(X∩P)∩(Y∩P) := by ext x; simp
      dsimp [n]; rw [de,ie,card_sdiff_add_card_inter]
    have a := counts A B
    have b := counts B A
    rw [inter_comm B A] at b
    have h := counts C (A∪B)
    rw [inter_eq_right.mpr (union_subset aC bC)] at h
    have unionCount := card_union_add_card_inter (A∩P) (B∩P)
    have un : A∩P∪B∩P=(A∪B)∩P := by ext x; simp; tauto
    have it : (A∩P)∩(B∩P)=I∩P := by ext x; simp [I]
    rw [un,it] at unionCount
    change n (A∪B) P+n I P=n A P+n B P at unionCount
    have cp : n C P=P.card := congrArg card (inter_eq_right.mpr pc)
    change n D P+n I P=n A P at a; change n E P+n I P=n B P at b
    change n H P+n (A∪B) P=n C P at h
    omega
  have dsub : D⊆C := (show D⊆A from sdiff_subset).trans aC
  have esub : E⊆C := (show E⊆B from sdiff_subset).trans bC
  have isub : I⊆C := (show I⊆A from inter_subset_left).trans aC
  have sumD := card_sdiff_add_card_inter A B
  have sumE := card_sdiff_add_card_inter B A
  rw [inter_comm B A,bc] at sumE; rw [ac] at sumD
  change D.card+I.card=5 at sumD; change E.card+I.card=5 at sumE
  have d := cardSides D dsub; have e' := cardSides E esub
  have i := cardSides I isub
  apply no_side_counts (n D U) (n E U) (n I U) (n H U) (n D T) (n E T) (n I T) (n H T) D.card
  · exact (decomp U (core ▸ subset_union_left)).trans u6
  · exact (decomp T (core ▸ subset_union_right)).trans t6
  · exact d
  · omega
  · omega
  · omega
  · exact localBounds U T core (ind u v)
  · exact localBounds T U ((union_comm ..).trans core) (ind v u)

#print axioms adjacent_sevens_five_cut_86

/-- For every adjacent pair of degree-seven roots in a counterexample,
the edge count on their common nonneighbors lies between six and thirteen. -/
theorem adjacent_sevens_six_to_thirteen_86 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) (bad : ¬∃ b : V → Bool,lossOn G univ b≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let e := (G.induce (F : Set V)).edgeFinset.card
    6≤e ∧ e≤13 := by
  classical
  intro F e
  obtain ⟨_,deficit,lo,_⟩ := adjacent_sevens_window_86 G sat.prop order mass cap uv du dv bad
  change 8≤2*e+_ at lo
  have three : e≠3 := fun h => bad (adjacent_sevens_three_cut_86 G sat.prop order mass cap uv du dv h)
  have four : e≠4 := fun h => bad (adjacent_sevens_four_cut_86 G sat order mass cap uv du dv h)
  have five : e≠5 := fun h => bad (adjacent_sevens_five_cut_86 G sat order mass cap uv du dv h)
  have upper : ¬14≤e := fun h => bad (adjacent_sevens_dense_cut_86 G sat.prop order mass cap uv du dv h)
  omega

#print axioms adjacent_sevens_six_to_thirteen_86
end Erdos23AdjacentNine
