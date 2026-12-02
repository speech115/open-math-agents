import SparseCycle

/-! A nine-edge residual pentagon leaves three independent vertices.
Counting their incidences on the two root sides forces two empty rows
on each side. These rows are incompatible with the pentagon. -/
open SimpleGraph Finset
namespace Erdos23AdjacentNine.NineRim
open private mask mask_add internal_sum neighbor_independent residual_edge_frame FiveHighParts.induced_volume from AdjacentNine
open private ElevenBipartite.pack ElevenBipartite.unpack ElevenBipartite.pop from ElevenBipartite
open private SquareCut.counts SquareCut.sum_types SquareCut.dot SquareCut.dot_eq from SquareCut
open private root_sides from BicliqueRoot
open private TwelveResidual.central_pairs from CubicResidual
open private FullCycle.around FullCycle.incidence FullCycle.apart FullCycle.nonroot_budget from FullCycle
open private ResidualSupports.common_neighbor from Support13

private abbrev Count := Fin 8 → ℕ
private def bit (k : Fin 8) (i : Fin 3) := k.val.testBit i.val
private def clear (k l : Fin 8) := decide (k.val &&& l.val = 0)
private theorem clear_iff : ∀ k l,clear k l=true ↔ ∀ i,¬(bit k i=true ∧ bit l i=true) := by decide
private theorem clear_zero : ∀ k,clear k 0=true ∧ clear 0 k=true := by decide
private def col (a : Count) (i : Fin 3) := SquareCut.dot a (fun k => if bit k i then 1 else 0)
private def room (a : Count) (k : Fin 8) := SquareCut.dot a (fun l => if clear k l then 1 else 0)
private def fits (a b : Count) := ∀ k : Fin 8,0<a k → 5≤ElevenBipartite.pop k+room b k
private def tight (a b : Count) := a 0=2 ∧ ∀ k : Fin 8,k≠0 → 0<a k → ElevenBipartite.pop k+room b k=5
private instance (a b : Count) : Decidable (fits a b) := by unfold fits; infer_instance
private instance (a b : Count) : Decidable (tight a b) := by unfold tight; infer_instance
-- With column sums i,j,k, the four counts for masks 3,5,6,7
-- determine the three singletons and the number of empty rows.
private def group (i j : ℕ) : List Count := do
  if (10 < i + j) then [] else
  let k := 10-i-j
  let t ← List.range (min (min i j) k+1)
  let p ← List.range (min (i-t) (j-t)+1)
  let q ← List.range (min (i-t-p) (k-t)+1)
  let r ← List.range (min (j-t-p) (k-t-q)+1)
  let x := i-t-p-q
  let y := j-t-p-r
  let z := k-t-q-r
  let n := x+y+z+p+q+r+t
  if n≤6 then return ![6-n,x,y,p,z,q,r,t] else []
private theorem inGroup (a : Count) (six : (∑ i,a i)=6) (weight : SquareCut.dot a ElevenBipartite.pop=10) :
    a∈group (col a 0) (col a 1) := by
  have cells : a 0+a 1+a 2+a 3+a 4+a 5+a 6+a 7=6 := by simpa [Fin.sum_univ_succ,←add_assoc] using six
  change a 0*0+a 1*1+a 2*1+a 3*2+a 4*1+a 5*2+a 6*2+a 7*3=10 at weight
  have fst : col a 0=a 1+a 3+a 5+a 7 := by simp +decide [col,SquareCut.dot]
  have snd : col a 1=a 2+a 3+a 6+a 7 := by simp +decide [col,SquareCut.dot]
  unfold group
  rw [if_neg (by omega)]
  simp only [List.bind_eq_flatMap,List.mem_flatMap,List.mem_range]
  refine ⟨a 7,by omega,a 3,by omega,a 5,by omega,a 6,by omega,?_⟩
  simp only [Nat.sub_sub]
  split
  · apply List.mem_singleton.mpr
    funext k; fin_cases k <;> dsimp <;> omega
  · omega
private def test (i j k l : ℕ) :=
  if (6 ≤ i + k ∧ 6 ≤ j + l ∧ i + j + k + l ≤ 14) then
    (group i j).all (fun a => (group k l).all (fun b => decide (fits a b → fits b a → tight a b)))
  else true

set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem scan : ∀ i j k l : Fin 7,test i.val j.val k.val l.val=true := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem histogram (a b : Count) (ac : (∑ i,a i)=6) (bc : (∑ i,b i)=6)
    (aw : SquareCut.dot a ElevenBipartite.pop=10) (bw : SquareCut.dot b ElevenBipartite.pop=10)
    (cols : ∀ i,6≤col a i+col b i) (f : fits a b) (g : fits b a) : tight a b := by
  have bounds (a : Count) (ac : (∑ i,a i)=6) (aw : SquareCut.dot a ElevenBipartite.pop=10) :
      (∀ i,col a i<7) ∧ col a 0+col a 1+col a 2=10 := by
    constructor
    · intro i
      unfold col; rw [SquareCut.dot_eq]
      have h := sum_le_sum (s:=univ) (fun k _ => show a k*(if bit k i then 1 else 0)≤a k by split <;> simp)
      omega
    · simp only [col,SquareCut.dot_eq,←sum_add_distrib,←Nat.mul_add]
      rw [←aw,SquareCut.dot_eq]
      apply sum_congr rfl
      intro k _; congr 1
  have ba := bounds a ac aw
  have bb := bounds b bc bw
  have lim : 6≤col a 0+col b 0 ∧ 6≤col a 1+col b 1 ∧ col a 0+col a 1+col b 0+col b 1≤14 := by
    have := cols 2
    exact ⟨cols 0,cols 1,by omega⟩
  have h := scan ⟨_,ba.1 0⟩ ⟨_,ba.1 1⟩ ⟨_,bb.1 0⟩ ⟨_,bb.1 1⟩
  simp only [test,if_pos lim] at h
  exact (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h _ (inGroup a ac aw)) _ (inGroup b bc bw))) f g

open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem at_most_two : ∀ a b c d : Fin 5,FullCycle.step a d=true →
    FullCycle.step b d=true → FullCycle.step c d=true → a=b ∨ a=c ∨ b=c := by decide

private theorem zero_rows (U D : Finset V) (tag : V → Fin 8) (label : V → Fin 5)
    (u0 : (U.filter (fun x => tag x=0)).card=2)
    (cost : ∀ x∈U,tag x=0 → (D\G.neighborFinset x).card=1)
    (cost' : ∀ y∈D,tag y=0 → (U\G.neighborFinset y).card=1)
    (leftAll : ∀ x∈U,∀ y∈D,tag x≠0 → tag y=0 → G.Adj x y)
    (rightAll : ∀ x∈U,∀ y∈D,tag x=0 → tag y≠0 → G.Adj x y)
    (edge : ∃ p∈U,∃ q∈D,tag p≠0 ∧ tag q≠0 ∧ G.Adj p q)
    (rule : ∀ x∈U,∀ y∈D,G.Adj x y ↔
      FullCycle.step (label x) (label y)=true ∧ clear (tag x) (tag y)=true) : False := by
  classical
  obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp u0
  have am : a∈U.filter (fun x => tag x=0) := eq ▸ (by simp)
  have bm : b∈U.filter (fun x => tag x=0) := eq ▸ (by simp)
  obtain ⟨au,az⟩ := mem_filter.mp am
  obtain ⟨bu,bz⟩ := mem_filter.mp bm
  obtain ⟨p,pu,q,qd,pn,qn,pq⟩ := edge
  have miss (x) (xu : x∈U) (xz : tag x=0) : ∃ t∈D,tag t=0 ∧ ¬G.Adj x t := by
    obtain ⟨t,tm⟩ := card_pos.mp (show 0<(D\G.neighborFinset x).card by rw [cost x xu xz]; decide)
    obtain ⟨td,off⟩ := mem_sdiff.mp tm
    have na : ¬G.Adj x t := fun h => off ((G.mem_neighborFinset _ _).mpr h)
    exact ⟨t,td,not_not.mp (fun nz => na (rightAll x xu t td xz nz)),na⟩
  have off_label (x) (xu : x∈U) (t) (td : t∈D) (tz : tag t=0) (na : ¬G.Adj x t) :
      FullCycle.step (label x) (label t)≠true := fun h =>
    na ((rule x xu t td).mpr ⟨h,tz ▸ (clear_zero _).1⟩)
  have diff (x) (xu : x∈U) (xz : tag x=0) : label x≠label p := by
    obtain ⟨t,td,tz,na⟩ := miss x xu xz
    have on := ((rule p pu t td).mp (leftAll p pu t td pn tz)).1
    intro eq
    exact off_label x xu t td tz na (eq ▸ on)
  have dab : label a≠label b := by
    obtain ⟨t,td,tz,na⟩ := miss a au az
    intro h
    have nb : ¬G.Adj b t := fun e => off_label a au t td tz na (h ▸ ((rule b bu t td).mp e).1)
    have ma : a∈U\G.neighborFinset t := mem_sdiff.mpr ⟨au,fun m => na ((G.mem_neighborFinset _ _).mp m).symm⟩
    have mb : b∈U\G.neighborFinset t := mem_sdiff.mpr ⟨bu,fun m => nb ((G.mem_neighborFinset _ _).mp m).symm⟩
    exact ab ((Finset.card_le_one.mp (le_of_eq (cost' t td tz))) _ ma _ mb)
  exact (at_most_two (label a) (label b) (label p) (label q)
    ((rule a au q qd).mp (rightAll a au q qd az qn)).1
    ((rule b bu q qd).mp (rightAll b bu q qd bz qn)).1
    ((rule p pu q qd).mp pq).1).elim dab (fun h => h.elim (diff a au az) (diff b bu bz))

private theorem incompatible (U D : Finset V) (tag : V → Fin 8) (label : V → Fin 5)
    (uc : U.card=6) (dc : D.card=6)
    (wu : (∑ x∈U,ElevenBipartite.pop (tag x))=10) (wd : (∑ x∈D,ElevenBipartite.pop (tag x))=10)
    (cols : ∀ i,6≤col (SquareCut.counts tag U) i+col (SquareCut.counts tag D) i)
    (leftDeg : ∀ x∈U,(mask G D x).card+ElevenBipartite.pop (tag x)=5)
    (rightDeg : ∀ y∈D,(mask G U y).card+ElevenBipartite.pop (tag y)=5)
    (rule : ∀ x∈U,∀ y∈D,G.Adj x y ↔
      FullCycle.step (label x) (label y)=true ∧ clear (tag x) (tag y)=true) : False := by
  classical
  let cnt := SquareCut.counts tag
  have size (S : Finset V) (sc : S.card=6) : (∑ i,cnt S i)=6 := by
    simpa [cnt,sc] using SquareCut.sum_types tag S (fun _ => 1)
  have vol (S : Finset V) : SquareCut.dot (cnt S) ElevenBipartite.pop=∑ x∈S,ElevenBipartite.pop (tag x) := by
    rw [SquareCut.dot_eq,SquareCut.sum_types]
  have eligible (S : Finset V) (k) : room (cnt S) k=(S.filter (fun x => clear k (tag x))).card := by
    rw [room,SquareCut.dot_eq,SquareCut.sum_types,card_filter]
  have flip : ∀ k l,clear k l=clear l k := by decide
  have rev (x) (xd : x∈D) (y) (yu : y∈U) (xy : G.Adj x y) : clear (tag x) (tag y)=true :=
    (flip ..).trans (((rule y yu x xd).mp xy.symm).2)
  have fw (x) (xu : x∈U) (y) (yd : y∈D) (xy : G.Adj x y) := ((rule x xu y yd).mp xy).2
  have subset (S T : Finset V) (allow : ∀ x∈S,∀ y∈T,G.Adj x y → clear (tag x) (tag y)=true)
      (x) (xm : x∈S) : mask G T x⊆T.filter (fun y => clear (tag x) (tag y)) := by
    intro y ym
    obtain ⟨xy,yt⟩ := mem_inter.mp ym
    exact mem_filter.mpr ⟨yt,allow x xm y yt ((G.mem_neighborFinset _ _).mp xy)⟩
  have pos (S : Finset V) (x) (xm : x∈S) : 0<cnt S (tag x) :=
    card_pos.mpr ⟨x,mem_filter.mpr ⟨xm,rfl⟩⟩
  have fit (S T : Finset V) (allow : ∀ x∈S,∀ y∈T,G.Adj x y → clear (tag x) (tag y)=true)
      (deg : ∀ x∈S,(mask G T x).card+ElevenBipartite.pop (tag x)=5) : fits (cnt S) (cnt T) := by
    intro k nz
    obtain ⟨x,xm⟩ := card_pos.mp (show 0<(S.filter (fun t => tag t=k)).card from nz)
    obtain ⟨xs,rfl⟩ := mem_filter.mp xm
    rw [eligible]
    have h := card_le_card (subset S T allow x xs)
    have := deg x xs
    omega
  have f := fit U D fw leftDeg
  have g := fit D U rev rightDeg
  have wU := (vol U).trans wu
  have wD := (vol D).trans wd
  have a := histogram _ _ (size U uc) (size D dc) wU wD cols f g
  have b := histogram _ _ (size D dc) (size U uc) wD wU (fun i => by simpa [Nat.add_comm] using cols i) g f
  have allZero (S T : Finset V) (h : tight (cnt S) (cnt T))
      (allow : ∀ x∈S,∀ y∈T,G.Adj x y → clear (tag x) (tag y)=true)
      (deg : ∀ x∈S,(mask G T x).card+ElevenBipartite.pop (tag x)=5)
      (x) (xs : x∈S) (y) (yt : y∈T) (xn : tag x≠0) (yz : tag y=0) : G.Adj x y := by
    have t := h.2 (tag x) xn (pos S x xs)
    rw [eligible] at t
    have := deg x xs
    have eq := eq_of_subset_of_card_le (subset S T allow x xs) (by omega)
    exact (G.mem_neighborFinset _ _).mp (mem_inter.mp (eq.symm ▸ (mem_filter.mpr ⟨yt,yz ▸ (clear_zero _).1⟩))).1
  have miss (T : Finset V) (tc : T.card=6) (x) (xz : tag x=0)
      (deg : (mask G T x).card+ElevenBipartite.pop (tag x)=5) : (T\G.neighborFinset x).card=1 := by
    rw [xz] at deg
    change (mask G T x).card+0=5 at deg
    rw [card_sdiff,tc]
    change 6-(mask G T x).card=1
    omega
  apply zero_rows G U D tag label a.1 (fun x xu xz => miss D dc x xz (leftDeg x xu))
    (fun y yd yz => miss U uc y yz (rightDeg y yd)) (allZero U D a fw leftDeg)
    (fun x xu y yd xz yn => (allZero D U b rev rightDeg y yd x xu yn xz).symm) _ rule
  let Z := U.filter (fun x => tag x=0)
  have zc : Z.card=2 := a.1
  have out : (U\Z).card=4 := by rw [card_sdiff_of_subset (filter_subset ..),uc,zc]
  have small : ∃ x∈U\Z,ElevenBipartite.pop (tag x)<3 := by
    by_contra! large
    have bound := (sum_le_sum large).trans (sum_le_sum_of_subset (f:=fun x => ElevenBipartite.pop (tag x)) sdiff_subset)
    rw [sum_const,out,Nat.nsmul_eq_mul,wu] at bound
    omega
  obtain ⟨p,pm,low⟩ := small
  obtain ⟨pu,pz⟩ := mem_sdiff.mp pm
  have pn : tag p≠0 := fun h => pz (mem_filter.mpr ⟨pu,h⟩)
  by_contra! none
  have inc : mask G D p⊆D.filter (fun x => tag x=0) := by
    intro x xm
    obtain ⟨px,xd⟩ := mem_inter.mp xm
    apply mem_filter.mpr
    exact ⟨xd,not_not.mp (fun xn => none p pu x xd pn xn ((G.mem_neighborFinset _ _).mp px))⟩
  have limit := card_le_card inc
  have two : (D.filter (fun x => tag x=0)).card=2 := b.1
  rw [two] at limit
  have := leftDeg p pu
  omega

private theorem label_card {n : ℕ} (s : Fin n → V) (inj : Function.Injective s) (x : V) :
    (univ.filter (fun i => G.Adj (s i) x)).card=(mask G (univ.image s) x).card := by
  classical
  let S := univ.filter (fun i => G.Adj (s i) x)
  have eq : S.image s=mask G (univ.image s) x := by
    ext y
    constructor
    · intro h
      obtain ⟨i,im,rfl⟩ := mem_image.mp h
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (mem_filter.mp im).2.symm,mem_image_of_mem _ (mem_univ _)⟩
    · intro h
      obtain ⟨xy,ym⟩ := mem_inter.mp h
      obtain ⟨i,_,rfl⟩ := mem_image.mp ym
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,((G.mem_neighborFinset _ _).mp xy).symm⟩,rfl⟩
  rw [←eq,card_image_of_injective _ inj]

/-- At nine residual edges a pentagon would exhaust the degree deficit on
the cycle. The other three residual vertices and the central vertices are
then regular of degree eight, forcing incompatible incidences. -/
theorem adjacent_sevens_nine_no_pentagon_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=9 →
    ¬∃ f : Fin 5 → V,Function.Injective f ∧ (∀ i,f i∈F) ∧
      ∀ i j,FullCycle.step i j=true → G.Adj (f i) (f j) := by
  classical
  intro F size ⟨f,inj,inside,cycle⟩
  let Y := univ.image f
  let R := F\Y
  let U := (G.neighborFinset u).erase v
  let D := (G.neighborFinset v).erase u
  let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
  let K := ({u,v}:Finset V)ᶜ
  let d (x : V) := 8-G.degree x
  obtain ⟨join,sep,uc,dc,_,_⟩ := root_sides G sat.prop uv du dv
  change U∪D=C at join
  change Disjoint U D at sep
  change U.card=6 at uc
  change D.card=6 at dc
  have subU : U⊆C := join ▸ subset_union_left
  have subD : D⊆C := join ▸ subset_union_right
  have fy : Y.card=5 := by simp [Y,card_image_of_injective _ inj]
  have sub : Y⊆F := by
    intro y hym
    obtain ⟨i,_,rfl⟩ := mem_image.mp hym
    exact inside i
  obtain ⟨fc,cc,_,volume,_⟩ := residual_edge_frame G sat.prop order cap uv du dv
  change F.card=8 at fc
  change C.card=12 at cc
  have rc : R.card=3 := by rw [card_sdiff_of_subset sub,fc,fy]
  have split : Y∪R=F := union_sdiff_of_subset sub
  have dis : Disjoint Y R := disjoint_sdiff
  have fk : F⊆K := by
    intro y yf
    have n : ¬G.Adj u y ∧ ¬G.Adj v y := by simpa [F] using yf
    apply mem_compl.mpr
    simp only [mem_insert,mem_singleton]; rintro (rfl|rfl)
    · exact n.2 uv.symm
    · exact n.1 uv
  obtain ⟨low,atEq⟩ := SparseCycle.adjacent_sevens_pentagon_budget_86 G sat order mass cap uv du dv f inj inside cycle
  change 9+(G.induce (R:Set V)).edgeFinset.card≤(G.induce (F:Set V)).edgeFinset.card at low
  have empty : (G.induce (R:Set V)).edgeFinset.card=0 := by omega
  obtain ⟨paid,two⟩ := atEq (by change (G.induce (F:Set V)).edgeFinset.card=9+(G.induce (R:Set V)).edgeFinset.card; omega)
  change (∑ y∈Y,d y)=2 at paid
  change ∀ x∈C,(mask G Y x).card=2 at two
  have budget := FullCycle.nonroot_budget G order mass cap uv du dv K disjoint_compl_right
  change (∑ z∈K,d z)≤2 at budget
  have regular (x) (xk : x∈K) (xy : x∉Y) : d x=0 := by
    have lim := (sum_le_sum_of_subset (f:=d) (insert_subset xk (sub.trans fk))).trans budget
    rw [sum_insert xy,paid] at lim
    omega
  have freeC (x) (xc : x∈C) : d x=0 := regular x (mem_compl.mpr (mem_sdiff.mp xc).2)
    (fun m => mem_compl.mp (sub m) (mem_sdiff.mp xc).1)
  have freeR (x) (xr : x∈R) : d x=0 := regular x (fk (mem_sdiff.mp xr).1) (mem_sdiff.mp xr).2
  let away (i : Fin 5) : ¬G.Adj u (f i) ∧ ¬G.Adj v (f i) := by simpa [F] using inside i
  let T (x : V) := univ.filter (fun i => G.Adj (f i) x)
  have shape := (FullCycle.incidence G sat.prop f away cycle).1
  have count (x) : (T x).card=(mask G Y x).card := label_card G f inj x
  have typed (x : V) : ∃ i : Fin 5,x∈C → T x=FullCycle.around i := by
    by_cases xc : x∈C
    · obtain ⟨i,h⟩ := (shape x).2 ((count x).trans (two x xc))
      exact ⟨i,fun _ => h⟩
    · exact ⟨0,fun h => (xc h).elim⟩
  choose label spec using typed
  let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe R).trans rc)).symm
  let s (i : Fin 3) := (e i).1
  have sinj : Function.Injective s := fun _ _ h => e.injective (Subtype.ext h)
  have img : univ.image s=R := by
    ext x
    constructor
    · intro m; obtain ⟨i,_,rfl⟩ := mem_image.mp m; exact (e i).2
    · intro m; obtain ⟨i,h⟩ := e.surjective ⟨x,m⟩; exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val h⟩
  let tag (x : V) := ElevenBipartite.pack (decide (G.Adj (s 0) x)) (decide (G.Adj (s 1) x)) (decide (G.Adj (s 2) x))
  have marked (x : V) (i : Fin 3) : bit (tag x) i=true ↔ G.Adj (s i) x := by
    have h := ElevenBipartite.unpack (decide (G.Adj (s 0) x)) (decide (G.Adj (s 1) x)) (decide (G.Adj (s 2) x))
    fin_cases i
    · exact (Iff.of_eq (congrArg (·=true) h.1)).trans decide_eq_true_iff
    · exact (Iff.of_eq (congrArg (·=true) h.2.1)).trans decide_eq_true_iff
    · exact (Iff.of_eq (congrArg (·=true) h.2.2)).trans decide_eq_true_iff
  have pop (x : V) : ElevenBipartite.pop (tag x)=(mask G R x).card := by
    have h := label_card G s sinj x
    rw [img] at h
    rw [←h,card_filter]
    have same := fun i => (marked x i).symm
    simp_rw [same]
    change ElevenBipartite.pop (tag x)=∑ i : Fin 3,if bit (tag x) i then 1 else 0
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,←add_assoc]
    rfl
  have parts (x) : (mask G F x).card=(mask G Y x).card+(mask G R x).card := by rw [←split,mask_add G _ Y R dis]
  obtain ⟨rU,rD⟩ := TwelveResidual.central_pairs G sat cap uv du dv
  have degree (S Q : Finset V) (qc : Q.card=6) (sc : S⊆C)
      (row : ∀ x∈S,(Q\G.neighborFinset x).card+1=(mask G F x).card+d x) (x) (xs : x∈S) :
      (mask G Q x).card+ElevenBipartite.pop (tag x)=5 := by
    have h := row x xs
    rw [card_sdiff,qc,parts,two x (sc xs),freeC x (sc xs),←pop] at h
    change 6-(mask G Q x).card+1=2+ElevenBipartite.pop (tag x)+0 at h
    have m := card_le_card (show mask G Q x⊆Q from inter_subset_right)
    rw [qc] at m
    omega
  have l := degree U D dc subU rU
  have r := degree D U uc subD rD
  have total := sum_congr (s₁:=F) rfl (fun x xm => volume x xm)
  change (∑ x∈F,((mask G C x).card+((mask G F x).card+d x)))=∑ _x∈F,8 at total
  have res : (∑ x∈F,(mask G F x).card)=2*(G.induce (F:Set V)).edgeFinset.card := FiveHighParts.induced_volume G F
  have deficit : (∑ x∈F,d x)=2 := by rw [←split,sum_union dis,paid,sum_eq_zero freeR,Nat.add_zero]
  rw [sum_add_distrib,sum_add_distrib,res,size,deficit,internal_sum G F C,sum_const,fc,Nat.nsmul_eq_mul] at total
  have widths := sum_congr (s₁:=C) rfl (fun x xc => (parts x).trans (congrArg₂ (·+·) (two x xc) (pop x).symm))
  rw [sum_add_distrib,sum_const,cc,Nat.nsmul_eq_mul] at widths
  have side := sum_union (f:=fun x => ElevenBipartite.pop (tag x)) sep
  rw [join] at side
  have degrees (S Q : Finset V) (sc : S.card=6) (h : ∀ x∈S,(mask G Q x).card+ElevenBipartite.pop (tag x)=5) :
      (∑ x∈S,(mask G Q x).card)+(∑ x∈S,ElevenBipartite.pop (tag x))=30 := by
    simpa only [sum_add_distrib,sum_const,sc,Nat.nsmul_eq_mul] using sum_congr rfl h
  have du' := degrees U D uc l
  have dv' := degrees D U dc r
  rw [internal_sum G U D] at du'
  have roomR (i : Fin 3) : 6≤(mask G C (s i)).card := by
    have hi := volume (s i) (mem_sdiff.mp (e i).2).1
    change (mask G C (s i)).card+((mask G F (s i)).card+d (s i))=8 at hi
    have rz : (∑ x∈R,(mask G R x).card)=0 := (FiveHighParts.induced_volume G R).trans (by rw [empty])
    have no := sum_eq_zero_iff.mp rz (s i) (e i).2
    rw [parts,freeR _ (e i).2,no] at hi
    have yl : (T (s i)).card≤2 := (shape (s i)).1
    have yp := count (s i)
    omega
  have wt (X : Finset V) (i : Fin 3) : col (SquareCut.counts tag X) i=(mask G X (s i)).card := by
    rw [col,SquareCut.dot_eq,SquareCut.sum_types]
    rw [show mask G X (s i)=X.filter (G.Adj (s i)) by ext; simp [mask,and_comm],card_filter]
    exact sum_congr rfl (fun x _ => if_congr (marked x i) rfl rfl)
  refine incompatible G U D tag label uc dc (by omega) (by omega) ?_ l r ?_
  · intro i
    rw [wt,wt,←mask_add G _ U D sep,join]
    exact roomR i
  · intro x xu y yd
    have tg := FullCycle.apart (label x) (label y)
    rw [←spec x (subU xu),←spec y (subD yd)] at tg
    constructor
    · intro xy
      have apart (z : V) (zx : G.Adj z x) (zy : G.Adj z y) : False := neighbor_independent G sat.prop z x y
        ((G.mem_neighborFinset _ _).mpr zx) ((G.mem_neighborFinset _ _).mpr zy) xy
      exact ⟨tg.mp (Finset.disjoint_left.mpr (fun i ix iy => apart (f i) (mem_filter.mp ix).2 (mem_filter.mp iy).2)),
        (clear_iff ..).mpr (fun i h => apart (s i) ((marked x i).mp h.1) ((marked y i).mp h.2))⟩
    · rintro ⟨on,clear'⟩
      by_contra no
      obtain ⟨w,xw,yw⟩ := ResidualSupports.common_neighbor G sat
        (show x≠y from fun h => Finset.disjoint_left.mp sep xu (h ▸ yd)) no
      have wf : w∈F := mem_compl.mpr (fun hm => (mem_union.mp hm).elim
        (fun uw => neighbor_independent G sat.prop u x w (mem_erase.mp xu).2 uw xw)
        (fun vw => neighbor_independent G sat.prop v y w (mem_erase.mp yd).2 vw yw))
      by_cases wy : w∈Y
      · obtain ⟨i,_,rfl⟩ := mem_image.mp wy
        exact Finset.disjoint_left.mp (tg.mpr on) (mem_filter.mpr ⟨mem_univ i,xw.symm⟩) (mem_filter.mpr ⟨mem_univ i,yw.symm⟩)
      · obtain ⟨i,_,h⟩ := mem_image.mp (img.symm ▸ (show w∈R from mem_sdiff.mpr ⟨wf,wy⟩))
        exact (clear_iff ..).mp clear' i ⟨(marked x i).mpr (h ▸ xw.symm),(marked y i).mpr (h ▸ yw.symm)⟩
#print axioms adjacent_sevens_nine_no_pentagon_86

/-- Every residual with at most nine edges has a proper two-colouring. -/
theorem adjacent_sevens_nine_bipartite_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card≤9 →
      ∃ c : V → Bool,∀ a∈F,∀ b∈F,G.Adj a b → c a≠c b := by
  classical
  intro F size
  rcases SparseCycle.adjacent_sevens_sparse_pentagon_alternative_86 G sat order mass cap uv du dv size with col|⟨nine,f,inj,inside,cycle,_⟩
  · exact col
  · exact False.elim (adjacent_sevens_nine_no_pentagon_86 G sat order mass cap uv du dv nine ⟨f,inj,inside,cycle⟩)
#print axioms adjacent_sevens_nine_bipartite_86

/-- Any counterexample to the seventeen-edge deletion bound in this branch
has a bipartite residual, with seven, eight or nine edges, at every adjacent
degree-seven root pair. -/
theorem adjacent_sevens_counterexample_bipartite_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    (¬∃ c : V → Bool,lossOn G univ c≤34) →
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let e := (G.induce (F:Set V)).edgeFinset.card
    7≤e ∧ e≤9 ∧ ∃ c : V → Bool,∀ a∈F,∀ b∈F,G.Adj a b → c a≠c b := by
  intro bad F e
  obtain ⟨lo,hi⟩ := TenFinish.adjacent_sevens_counterexample_seven_to_nine_86 G sat order mass cap uv du dv bad
  exact ⟨lo,hi,adjacent_sevens_nine_bipartite_86 G sat order mass cap uv du dv hi⟩
#print axioms adjacent_sevens_counterexample_bipartite_86
end Erdos23AdjacentNine.NineRim
