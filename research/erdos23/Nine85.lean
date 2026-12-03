import AdjacentNine

/-! Independent nine-sets and the structure of their complements at 85 edges. -/
open Finset SimpleGraph
namespace Erdos23AdjacentNine.Nine85
private def charge (p q z : ℕ) := min (p+z) q+min (q+z) p

-- The thirteen residual vertices leave at most six active positions on either side.
private def validCharge (a d p q z : ℕ) : Bool :=
  if 5≤a ∧ p≤a ∧ z+a≤8 ∧ p+q+z≤8 ∧ 4*q+19≤(a-p)*q+20+d ∧ 3*p≤(5-q)*p+d then
    decide (charge p q z≤(if a=6 ∧ d=1 then (if p+q+z=8 then 2 else 5) else (if p+q+z=8 then 3 else 4)))
  else true

private theorem charge_table :
    (List.range 7).all (fun a => (List.range 2).all (fun d => (List.range 7).all (fun p =>
      (List.range 6).all (fun q => (List.range 4).all (fun z => validCharge a d p q z)))))=true := by decide +kernel

private theorem charge_check : ∀ (a : Fin 7) (d : Fin 2) (p : Fin 7) (q : Fin 6) (z : Fin 4),
    let A : ℕ := a.val
    let D : ℕ := d.val
    let P : ℕ := p.val
    let Q : ℕ := q.val
    let Z : ℕ := z.val
    5≤A → P≤A → Z+A≤8 → P+Q+Z≤8 →
    4*Q+19≤(A-P)*Q+20+D → 3*P≤(5-Q)*P+D →
    charge P Q Z≤(if A=6 ∧ D=1 then (if P+Q+Z=8 then 2 else 5)
    else (if P+Q+Z=8 then 3 else 4)) := by
  intro a d p q z
  dsimp only
  intro amin pmax zmax deg xbud pbud
  have table := charge_table
  simp only [List.all_eq_true,List.mem_range] at table
  have result := table a.val a.isLt d.val d.isLt p.val p.isLt q.val q.isLt z.val z.isLt
  simpa [validCharge,amin,pmax,zmax,deg,xbud,pbud] using result

open scoped Classical
open private Independent mask mask_add mask_disjoint independent_zero volume_peel volume_union
  split_row_coloring loss_by_sides shift_into neighbor_independent internal_sum FiveHighParts.induced_volume from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private noncomputable abbrev N (x : V) := G.neighborFinset x
private noncomputable abbrev n (S : Finset V) (x : V) := (N G x∩S).card

private theorem nine_budget (order : Fintype.card V=22) (mass : G.edgeFinset.card=85)
    (cap : ∀ x,G.degree x≤8) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    (I : Finset V) (nine : I.card=9) (ind : Independent G I) :
    let T := Iᶜ
    let J := I.filter fun x => G.degree x=8
    let d := ∑ x∈T,(8-G.degree x)
    let v := ∑ x∈T,n G T x
    T.card=13 ∧ 3+d≤J.card ∧ d≤1 ∧ v+2*d=38 ∧
      ∀ x∈T,7≤G.degree x ∧ 4≤n G I x ∧ n G T x≤4 := by
  classical
  intro T J d v
  let δ (x : V) := 8-G.degree x
  have bal (S : Finset V) : (∑ x∈S,δ x)+(∑ x∈S,G.degree x)=S.card*8 := by
    have eq := sum_congr (s₁:=S) rfl (fun x _ => show δ x+G.degree x=8 from Nat.sub_add_cancel (cap x))
    simpa only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] using eq
  have total := bal univ
  rw [G.sum_degrees_eq_twice_card_edges,mass,card_univ,order] at total
  have split : (∑ x∈I,δ x)+d=6 := by
    have e := sum_add_sum_compl I δ
    change _+d=_ at e; omega
  have local' := bal I; rw [nine] at local'
  let c (x : V) := decide (x∈I)
  have l := independent_identity G I ind
  change lossOn G univ c+2*(∑ x∈I,G.degree x)=2*G.edgeFinset.card at l
  rw [mass] at l
  have lower : 34<lossOn G univ c := by by_contra! h; exact bad ⟨c,h⟩
  have upper : d≤1 := by omega
  have sid := loss_by_sides G I
  rw [independent_zero G I ind,zero_add] at sid
  change lossOn G univ c=v at sid
  have exactVol : v+2*d=38 := by omega
  have low := sum_le_sum (s:=I\J) (fun x hx => show 1≤δ x by
    have h := mem_sdiff.mp hx
    have no : G.degree x≠8 := fun e => h.2 (mem_filter.mpr ⟨h.1,e⟩)
    dsimp [δ]; have := cap x; omega)
  rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_one,card_sdiff_of_subset (show J⊆I from filter_subset _ _),nine] at low
  have sz := sum_le_sum_of_subset (f:=δ) (show I\J⊆I from sdiff_subset)
  refine ⟨by rw [show T=Iᶜ from rfl,card_compl,order,nine],by omega,upper,exactVol,?_⟩
  intro x hx
  have dx : 8-G.degree x≤d := single_le_sum (f:=δ) (fun _ _ => Nat.zero_le _) hx
  have deg := cap x
  have ds := mask_add G x I Iᶜ disjoint_compl_right
  rw [union_compl,show (mask G univ x).card=G.degree x by simp [mask]] at ds
  change G.degree x=n G I x+n G T x at ds
  have di : Disjoint I {x} := disjoint_left.mpr fun y hy h => mem_compl.mp hx (mem_singleton.mp h ▸ hy)
  have si : Independent G {x} := fun i hi j hj => by rw [mem_singleton.mp hi,mem_singleton.mp hj]; exact G.loopless.irrefl _
  have e := shift_into G I {x} di si
  simp only [sum_singleton] at e
  let c' (y : V) := decide (y∈I∪{x})
  change lossOn G univ c'+2*G.degree x=lossOn G univ c+4*n G I x at e
  have lo : 34<lossOn G univ c' := by by_contra! h; exact bad ⟨c',h⟩
  clear * - upper dx deg ds sid exactVol lo e
  omega

private theorem cover_five (T H : Finset V) (hT : H⊆T)
    (vol : 36≤∑ x∈T,(mask G T x).card) (cap : ∀ x∈T,(mask G T x).card≤4)
    (ind : Independent G (T\H)) : 5≤H.card := by
  classical
  have dis : Disjoint (T\H) H := disjoint_left.mpr fun _ hx => (mem_sdiff.mp hx).2
  have p := volume_peel G (T\H) H dis
  rw [show T\H∪H=T by rw [union_comm,union_sdiff_of_subset hT],independent_zero G _ ind] at p
  have b := sum_le_sum (s:=H) (fun x hx => cap x (hT hx))
  rw [sum_const,Nat.nsmul_eq_mul] at b; omega

/-- Distinct independent eight-sets in a subquartic thirteen-vertex graph
with at least eighteen edges miss at most one vertex in common. -/
private theorem two_complements (T P R : Finset V) (thirteen : T.card=13)
    (vol : 36≤∑ x∈T,(mask G T x).card) (cap : ∀ x∈T,(mask G T x).card≤4)
    (pt : P⊆T) (rt : R⊆T) (p8 : P.card=8) (r8 : R.card=8)
    (ip : Independent G P) (ir : Independent G R) (ne : P≠R) :
    ((T\P)∩(T\R)).card≤1 := by
  classical
  let U := P∪R
  let O := T\U
  let D := R\P
  let j := D.card
  have ut : U⊆T := union_subset pt rt
  have di : Disjoint P D := disjoint_left.mpr fun _ hp hd => (mem_sdiff.mp hd).2 hp
  have pd : P∪D=U := by ext x; simp [D,U]
  have id' : Independent G D := fun x hx y hy => ir x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1
  have den := volume_union G P D di
  rw [pd,independent_zero G P ip,independent_zero G D id'] at den
  have diff := card_sdiff_add_card_inter P R
  have other := card_sdiff_add_card_inter R P; rw [inter_comm R P] at other
  have equal : (P\R).card=j := by change (P\R).card=(R\P).card; omega
  have rows := sum_le_sum (s:=D) (fun x hx => (card_le_card (show mask G P x⊆P\R from fun y hy =>
    mem_sdiff.mpr ⟨(mem_inter.mp hy).2,fun yr => ir x (mem_sdiff.mp hx).1 y yr ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1)⟩)).trans_eq equal)
  rw [sum_const,Nat.nsmul_eq_mul] at rows
  have peel := volume_peel G U O (disjoint_left.mpr fun _ hu ho => (mem_sdiff.mp ho).2 hu)
  rw [show U∪O=T from union_sdiff_of_subset ut] at peel
  have capO := sum_le_sum (s:=O) (fun x hx => cap x (mem_sdiff.mp hx).1)
  rw [sum_const,Nat.nsmul_eq_mul] at capO
  have count : U.card=P.card+j := pd ▸ card_union_of_disjoint di
  have size : O.card+U.card=T.card := card_sdiff_add_card_eq_card ut
  have cross : (∑ x∈D,(mask G P x).card)≤j*j := rows
  have pos : j≠0 := by
    intro zero
    have sub : R⊆P := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp zero)
    exact ne (eq_of_subset_of_card_le sub (by omega)).symm
  have sets : (T\P)∩(T\R)=O := by ext x; simp [O,U]; tauto
  rw [sets]
  by_contra! large
  have budget : 36≤2*(j*j)+2*(O.card*4) := by omega
  rcases (show j=1 ∨ j=2 ∨ j=3 by omega) with h|h|h <;> rw [h] at budget <;> omega

private theorem two_types (T : Finset V) (thirteen : T.card=13)
    (vol : 36≤∑ x∈T,(mask G T x).card) (cap : ∀ x∈T,(mask G T x).card≤4)
    (P R S : Finset V) (pt : P⊆T) (rt : R⊆T) (st : S⊆T)
    (p8 : P.card=8) (r8 : R.card=8) (s8 : S.card=8)
    (ip : Independent G P) (ir : Independent G R) (is' : Independent G S) :
    P=R ∨ P=S ∨ R=S := by
  classical
  by_contra! ne
  let X := T\P
  let Y := T\R
  let Z := T\S
  let H := (X∩Y)∪(X∩Z)∪(Y∩Z)
  have xy := two_complements G T P R thirteen vol cap pt rt p8 r8 ip ir ne.1
  have xz := two_complements G T P S thirteen vol cap pt st p8 s8 ip is' ne.2.1
  have yz := two_complements G T R S thirteen vol cap rt st r8 s8 ir is' ne.2.2
  change (X∩Y).card≤1 at xy; change (X∩Z).card≤1 at xz; change (Y∩Z).card≤1 at yz
  have h1 := card_union_le (X∩Y) (X∩Z)
  have h2 := card_union_le ((X∩Y)∪(X∩Z)) (Y∩Z)
  have small : H.card≤3 := by dsimp [H]; omega
  have sub : H⊆T := union_subset (union_subset (inter_subset_left.trans sdiff_subset)
    (inter_subset_left.trans sdiff_subset)) (inter_subset_left.trans sdiff_subset)
  have ind : Independent G (T\H) := by
    intro x hx y hy edge
    have xt := (mem_sdiff.mp hx).1; have yt := (mem_sdiff.mp hy).1
    have outside (A : Finset V) (ia : Independent G A) : x∈T\A ∨ y∈T\A := by
      by_cases xa : x∈A
      · exact Or.inr (mem_sdiff.mpr ⟨yt,fun ya => ia x xa y ya edge⟩)
      · exact Or.inl (mem_sdiff.mpr ⟨xt,xa⟩)
    have p : x∈X ∨ y∈X := outside P ip
    have r : x∈Y ∨ y∈Y := outside R ir
    have s : x∈Z ∨ y∈Z := outside S is'
    have nx := (mem_sdiff.mp hx).2; have ny := (mem_sdiff.mp hy).2
    simp only [H,mem_union,mem_inter] at nx ny
    clear * - p r s nx ny; tauto
  have n := cover_five G T H sub vol cap ind; omega

private theorem repeated_row (ht : G.CliqueFree 3) (I : Finset V) (ind : Independent G I)
    (thirteen : Iᶜ.card=13) (many : 3≤(I.filter fun x => G.degree x=8).card)
    (vol : 36≤∑ x∈Iᶜ,n G Iᶜ x) (cap : ∀ x∈Iᶜ,n G Iᶜ x≤4) :
    ∃ i∈I,∃ j∈I,i≠j ∧ G.degree i=8 ∧ N G i=N G j := by
  classical
  let J := I.filter fun x => G.degree x=8
  have incl (i) (hi : i∈J) : N G i⊆Iᶜ := fun x hx => mem_compl.mpr fun ix =>
    ind i (mem_filter.mp hi).1 x ix ((G.mem_neighborFinset _ _).mp hx)
  have eight (i) (hi : i∈J) : (N G i).card=8 := (G.card_neighborFinset_eq_degree _).trans (mem_filter.mp hi).2
  have ii (i) : Independent G (N G i) := fun x hx y hy => neighbor_independent G ht i x y hx hy
  obtain ⟨S,sub,sz⟩ := exists_subset_card_eq (show 3≤J.card from many)
  obtain ⟨a,b,c,ab,ac,bc,eq⟩ := card_eq_three.mp sz
  have ja : a∈J := sub (eq ▸ by simp)
  have jb : b∈J := sub (eq ▸ by simp)
  have jc : c∈J := sub (eq ▸ by simp)
  have choice := two_types G Iᶜ thirteen vol cap (N G a) (N G b) (N G c)
    (incl a ja) (incl b jb) (incl c jc) (eight a ja) (eight b jb) (eight c jc) (ii a) (ii b) (ii c)
  rcases choice with h|h|h
  · exact ⟨a,(mem_filter.mp ja).1,b,(mem_filter.mp jb).1,ab,(mem_filter.mp ja).2,h⟩
  · exact ⟨a,(mem_filter.mp ja).1,c,(mem_filter.mp jc).1,ac,(mem_filter.mp ja).2,h⟩
  · exact ⟨b,(mem_filter.mp jb).1,c,(mem_filter.mp jc).1,bc,(mem_filter.mp jb).2,h⟩

set_option maxHeartbeats 1200000 in
/-- At 85 edges and maximum degree at most eight, an independent nine-set
suffices to make a triangle-free graph of order 22 bipartite with 17 deletions. -/
theorem independent_nine_cut_85 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8) (I : Finset V)
    (nine : I.card=9) (ind : ∀ x∈I,∀ y∈I,¬G.Adj x y) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let T := Iᶜ
  let J := I.filter fun x => G.degree x=8
  let δ (x : V) := 8-G.degree x
  let d := ∑ x∈T,δ x
  let t := n G T
  obtain ⟨ts,j3,d1,vol,rows⟩ := nine_budget G order mass cap bad I nine ind
  change T.card=13 at ts; change 3+d≤J.card at j3; change d≤1 at d1
  change (∑ x∈T,t x)+2*d=38 at vol
  obtain ⟨i,ii,j,ji,ne,di,twin⟩ := repeated_row G ht I ind ts (show 3≤J.card by omega)
    (show 36≤∑ x∈T,t x by omega) (fun x hx => (rows x hx).2.2)
  let P := N G i
  let X := T\P
  have pt : P⊆T := fun x hx => mem_compl.mpr fun ix => ind i ii x ix ((G.mem_neighborFinset _ _).mp hx)
  have ps : P.card=8 := (G.card_neighborFinset_eq_degree _).trans di
  have cov : P∪X=T := union_sdiff_of_subset pt
  have xp : Disjoint X P := sdiff_disjoint
  have xs : X.card=5 := by dsimp only [X]; rw [card_sdiff_of_subset pt,ts,ps]
  have ip : Independent G P := fun x hx y hy => neighbor_independent G ht i x y hx hy
  have ix : Independent G X := by
    intro x hx y hy adj
    let S := I\{i,j}
    have ss : S.card=7 := by dsimp only [S]; rw [card_sdiff_of_subset (insert_subset ii (singleton_subset_iff.mpr ji)),nine,card_pair ne]
    have shy (v) (hv : v∈X) : mask G I v⊆S := by
      intro u hu
      have vu := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp hu).1).symm
      refine mem_sdiff.mpr ⟨(mem_inter.mp hu).2,?_⟩
      intro h
      rcases mem_insert.mp h with e|e
      · subst u; exact (mem_sdiff.mp hv).2 vu
      · obtain rfl := mem_singleton.mp e; exact (mem_sdiff.mp hv).2 (show v∈N G i by rw [twin]; exact vu)
    have h := card_le_card (union_subset (shy x hx) (shy y hy))
    rw [card_union_of_disjoint (mask_disjoint G ht I adj),ss] at h
    have a := (rows x (mem_sdiff.mp hx).1).2.1; have b := (rows y (mem_sdiff.mp hy).1).2.1
    change n G I x+n G I y≤7 at h; omega
  let A := P.filter fun x => 0<t x
  let Z := P\A
  have ap : A⊆P := filter_subset _ _
  have az : Disjoint A Z := disjoint_left.mpr fun _ ha hz => (mem_sdiff.mp hz).2 ha
  have paz : A∪Z=P := union_sdiff_of_subset ap
  have ac : A.card+Z.card=8 := by rw [←card_union_of_disjoint az,paz,ps]
  have iso (z) (hz : z∈Z) : t z=0 := by
    have h := mem_sdiff.mp hz
    by_contra nz; exact h.2 (mem_filter.mpr ⟨h.1,Nat.pos_of_ne_zero nz⟩)
  have active (x) (hx : x∈A) : 3≤t x+δ x := by
    obtain ⟨y,hy⟩ := card_pos.mp ((mem_filter.mp hx).2)
    have yt := (mem_inter.mp hy).2
    have adj := (G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1
    have h := card_le_card (show mask G I x∪mask G I y⊆I from union_subset inter_subset_right inter_subset_right)
    rw [card_union_of_disjoint (mask_disjoint G ht I adj),nine] at h
    have yl := (rows y yt).2.1
    have eq := mask_add G x I Iᶜ disjoint_compl_right
    rw [union_compl,show (mask G univ x).card=G.degree x by simp [mask]] at eq
    change G.degree x=n G I x+t x at eq; change n G I x+n G I y≤9 at h
    dsimp only [δ]; have := cap x; omega
  have cross (B C : Finset V) (bc : Disjoint B C) (uni : B∪C=T) (ib : Independent G B) (ic : Independent G C) :
      2*(∑ x∈C,t x)=(∑ x∈T,t x) := by
    have h := volume_peel G B C bc
    rw [uni,independent_zero G B ib,independent_zero G C ic,zero_add,add_zero] at h
    exact h.symm
  have xsum := cross P X xp.symm cov ip ix
  have psum := cross X P xp ((union_comm _ _).trans cov) ix ip
  let e := ∑ x∈X,t x
  have ec : e+d=19 := by change 2*e=_ at xsum; omega
  have aSum : (∑ x∈A,t x)=e := by
    rw [sum_subset ap (fun x hx out => iso x (mem_sdiff.mpr ⟨hx,out⟩))]
    change 2*e=_ at xsum; omega
  have capT (x) (hx : x∈T) : t x≤4 := (rows x hx).2.2
  have AC : 5≤A.card ∧ A.card≤6 := by
    have top := sum_le_sum (s:=A) (fun x hx => capT x (pt (ap hx)))
    have floor := sum_le_sum (s:=A) active
    simp only [sum_const,Nat.nsmul_eq_mul,sum_add_distrib,aSum] at top floor
    have low : (∑ x∈A,δ x)≤d := sum_le_sum_of_subset (ap.trans pt)
    omega
  have xrow (x) (hx : x∈X) : N G x∩T⊆A := by
    intro y hy
    have xy := (G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1
    have yp : y∈P := by
      by_contra no
      exact ix x hx y (mem_sdiff.mpr ⟨(mem_inter.mp hy).2,no⟩) xy
    exact mem_filter.mpr ⟨yp,card_pos.mpr ⟨x,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy.symm,(mem_sdiff.mp hx).1⟩⟩⟩
  have arow (x) (hx : x∈A) : N G x∩T⊆X := fun _ hy => mem_sdiff.mpr
    ⟨(mem_inter.mp hy).2,fun yp => ip x (ap hx) _ yp ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1)⟩
  have room (i x) (B : Finset V) (xi : x∈N G i) (sub : N G x∩T⊆B) : t x≤B.card-n G B i := by
    have incl : N G x∩T⊆B\(N G i∩B) := fun _ h => mem_sdiff.mpr
      ⟨sub h,fun k => neighbor_independent G ht i x _ xi (mem_inter.mp k).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1)⟩
    simpa only [card_sdiff_of_subset (show N G i∩B⊆B from inter_subset_right)] using card_le_card incl
  have colorBound (i) (hi : i∈I) :
      let p := n G A i
      let q := n G X i
      let z := n G Z i
      if A.card=6 ∧ d=1 then charge p q z≤(if G.degree i=8 then 2 else 5)
      else charge p q z≤(if G.degree i=8 then 3 else 4) := by
    intro p q z
    have p0 : p≤A.card := card_le_card inter_subset_right
    have q0 : q≤5 := (card_le_card (show N G i∩X⊆X from inter_subset_right)).trans_eq xs
    have z0 : z≤Z.card := card_le_card inter_subset_right
    have unionT : n G T i=n G P i+q := cov ▸ mask_add G i P X xp.symm
    have unionP : n G P i=p+z := paz ▸ mask_add G i A Z az
    have ni : N G i⊆T := fun _ h => mem_compl.mpr fun hI => ind i hi _ hI ((G.mem_neighborFinset _ _).mp h)
    have nt : n G T i=G.degree i := by change (N G i∩T).card=_; rw [inter_eq_left.mpr ni,G.card_neighborFinset_eq_degree]
    have sz : p+q+z=G.degree i := by omega
    have dxs := sum_congr (s₁:=X) rfl (fun x hx => show (4-t x)+t x=4 from Nat.sub_add_cancel (capT x (mem_sdiff.mp hx).1))
    rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,xs] at dxs
    change (∑ x∈X,(4-t x))+e=5*4 at dxs
    let Q := N G i∩X
    have qbud : 4*q+19≤(A.card-p)*q+20+d := by
      have qcap := sum_le_sum (s:=Q) (fun x hx => room i x A (mem_inter.mp hx).1 (xrow x (mem_inter.mp hx).2))
      have eq := sum_congr (s₁:=Q) rfl (fun x hx => show (4-t x)+t x=4 from Nat.sub_add_cancel (capT x (mem_sdiff.mp (mem_inter.mp hx).2).1))
      have low := sum_le_sum_of_subset (f:=fun x => 4-t x) (show Q⊆X from inter_subset_right)
      rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at eq
      rw [sum_const,Nat.nsmul_eq_mul] at qcap
      change (∑ x∈Q,t x)≤q*(A.card-p) at qcap; rw [Nat.mul_comm q] at qcap
      change _=q*4 at eq; omega
    let R := N G i∩A
    have pbud : 3*p≤(5-q)*p+d := by
      have pcap := sum_le_sum (s:=R) (fun x hx => room i x X (mem_inter.mp hx).1 (arow x (mem_inter.mp hx).2))
      have low := sum_le_sum (s:=R) (fun x hx => active x (mem_inter.mp hx).2)
      have lim : (∑ x∈R,δ x)≤d := sum_le_sum_of_subset (show R⊆T from inter_subset_right.trans (ap.trans pt))
      rw [sum_const,Nat.nsmul_eq_mul,xs] at pcap
      rw [sum_const,Nat.nsmul_eq_mul,sum_add_distrib] at low
      change (∑ x∈R,t x)≤p*(5-q) at pcap; rw [Nat.mul_comm p] at pcap
      change p*3≤_ at low; omega
    let a' : Fin 7 := ⟨A.card,by omega⟩
    let d' : Fin 2 := ⟨d,by omega⟩
    let p' : Fin 7 := ⟨p,by omega⟩
    let q' : Fin 6 := ⟨q,by omega⟩
    let z' : Fin 4 := ⟨z,by omega⟩
    have b := charge_check a' d' p' q' z' AC.1 p0 (show z+A.card≤8 by omega) (sz ▸ cap i) qbud pbud
    change charge p q z≤(if A.card=6 ∧ d=1 then (if p+q+z=8 then 2 else 5) else (if p+q+z=8 then 3 else 4)) at b
    by_cases ex : A.card=6 ∧ d=1 <;> simpa [ex,sz] using b
  let C (i : V) := charge (n G A i) (n G X i) (n G Z i)
  have total : (∑ i∈I,C i)≤35 := by
    have js : J⊆I := filter_subset _ _
    have sj := card_sdiff_add_card_eq_card js
    rw [nine] at sj
    have calcSum (m n' : ℕ) (h : ∀ i∈I,C i≤(if G.degree i=8 then m else n')) :
        (∑ i∈I,C i)≤(I\J).card*n'+J.card*m := by
      have s := sum_le_sum (s:=J) (fun i hi => (h i (js hi)).trans_eq (if_pos (mem_filter.mp hi).2))
      have u := sum_le_sum (s:=I\J) (fun i hi => (h i (mem_sdiff.mp hi).1).trans_eq
        (if_neg (fun df => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,df⟩))))
      rw [sum_const,Nat.nsmul_eq_mul] at s u
      simpa only [←sum_union (show Disjoint (I\J) J from sdiff_disjoint),sdiff_union_of_subset js] using Nat.add_le_add u s
    by_cases h : A.card=6 ∧ d=1
    · have bound := calcSum 2 5 (fun i hi => by simpa only [if_pos h] using colorBound i hi)
      have := h.2; omega
    · have bound := calcSum 3 4 (fun i hi => by simpa only [if_neg h] using colorBound i hi)
      omega
  have coverCost (B H : Finset V) (di : Disjoint B H) (cover : B∪H=T)
      (ib : Independent G B) (ih : Independent G H) :
      17<(∑ i∈I,min (n G B i) (n G H i)) := by
    have sep : Disjoint (B∪H) I := cover ▸ disjoint_compl_left
    obtain ⟨c,h⟩ := split_row_coloring G B H I di sep ib ind
    rw [cover,show T∪I=univ by dsimp only [T]; rw [union_comm,union_compl],independent_zero G H ih,zero_add] at h
    by_contra! le
    exact bad ⟨c,by change _=2*(∑ i∈I,min (n G B i) (n G H i)) at h; omega⟩
  have izx : Independent G (X∪Z) := by
    intro x hx y hy adj
    have empty (z) (hz : z∈Z) : N G z∩T=∅ := card_eq_zero.mp (iso z hz)
    have inT : X∪Z⊆T := union_subset sdiff_subset (sdiff_subset.trans pt)
    have no (v) (hv : v∈Z) (u) (hu : u∈T) (e : G.Adj v u) : False := by
      have mem : u∈N G v∩T := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,hu⟩
      rw [empty v hv] at mem; exact notMem_empty _ mem
    rcases mem_union.mp hx with xx|xz
    · rcases mem_union.mp hy with yx|yz
      · exact ix x xx y yx adj
      · exact no y yz x (inT hx) adj.symm
    · exact no x xz y (inT hy) adj
  have xz : Disjoint X Z := xp.mono_right sdiff_subset
  have ia : Independent G A := fun x hx y hy => ip x (ap hx) y (ap hy)
  have split2 : (X∪Z)∪A=T := by rw [union_assoc,union_comm Z A,paz,union_comm,cov]
  have one := coverCost P X xp.symm cov ip ix
  have two := coverCost (X∪Z) A (disjoint_union_left.mpr ⟨xp.mono_right ap,az.symm⟩) split2 izx ia
  have eq (i) : C i=min (n G P i) (n G X i)+min (n G (X∪Z) i) (n G A i) := by
    dsimp only [C,charge]; rw [show n G P i=n G A i+n G Z i from paz ▸ mask_add G i A Z az,
      show n G (X∪Z) i=n G X i+n G Z i from mask_add G i X Z xz]
  rw [sum_congr rfl (fun i _ => eq i),sum_add_distrib] at total
  omega

/-- In this density and degree range every obstruction has independence number eight. -/
theorem independence_in_obstruction_85 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) : G.indepNum=8 := by
  classical
  have high : ∃ x,G.degree x=8 := by
    by_contra! none
    have s := sum_le_sum (s:=(univ : Finset V)) (fun x _ => show G.degree x≤7 by have := cap x; have := none x; omega)
    rw [sum_const,card_univ,order,Nat.nsmul_eq_mul,G.sum_degrees_eq_twice_card_edges,mass] at s
    omega
  obtain ⟨x,dx⟩ := high
  have ind : G.IsIndepSet (G.neighborFinset x) := fun _ hy _ hz _ => neighbor_independent G ht x _ _ hy hz
  have floor := ind.card_le_indepNum
  rw [G.card_neighborFinset_eq_degree,dx] at floor
  obtain ⟨I,hI⟩ := SimpleGraph.maximumIndepSet_exists (G:=G)
  have top := SimpleGraph.maximumIndepSet_card_eq_indepNum I hI
  by_contra! neq
  obtain ⟨S,sub,sz⟩ := exists_subset_card_eq (show 9≤I.card by omega)
  exact bad (independent_nine_cut_85 G ht order mass cap S sz (fun _ hu _ hv edge => hI.isIndepSet (sub hu) (sub hv) edge.ne edge))

#print axioms independent_nine_cut_85
#print axioms independence_in_obstruction_85
end Erdos23AdjacentNine.Nine85
