import OneFour86

/-! Traces of the high neighbourhoods at four- and five-point root overlaps. -/
open Finset SimpleGraph
namespace Erdos23AdjacentNine.SharedFour86
open private Independent meet_one_side deficit_identity mask mask_add neighbor_independent FiveHighParts.missing_cross from AdjacentNine
open private SevenPairs86.high_pair_balance_86 from SevenPairs86
open private TripleClass86.distinct_bound from TripleClass86
open private CloseRows86.not_seven from CloseRows86
open private Repeated86.Obs Repeated86.Obs.mk Repeated86.deg Repeated86.lows Repeated86.ns Repeated86.other_cost Repeated86.rem_size from Repeated86
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private abbrev Close (m : ℕ) := m=6 ∨ m=8

/-- Entries are (number outside the root union, number common to both
roots, smaller exclusive count, larger exclusive count). -/
def allowedRows (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  if n=4 then {(2,1,2,4),(2,2,2,3),(2,3,2,2),(2,4,1,2)}
  else if n=5 then {(1,4,0,4),(1,5,0,3),(3,2,1,3),(3,2,0,4),
    (3,3,1,2),(3,3,0,3),(3,4,1,1),(3,4,0,2),(3,5,0,1)}
  else ∅

/- The edge budget is eight missing pairs on five by five, or three on
four by four. A close pair forces every residual neighbour to cover the
exclusive vertices missed by the high row. -/
private abbrev Fits (n f p q : ℕ) :=
  f≤n ∧ p≤9-n ∧ q≤9-n ∧ f+p+q<9 ∧ 9≤f+p+q+(n-2) ∧
  f+p≠7 ∧ f+q≠7 ∧ p*q≤(if n=4 then 8 else 3) ∧
  (Close (f+p) → (q=0 → 5≤n) ∧ (0<q → f=n)) ∧
  (Close (f+q) → (p=0 → 5≤n) ∧ (0<p → f=n)) ∧
  (Close (f+p) → Close (f+q) → (9-n-p)*(9-n-q)≤(if n=4 then 8 else 3))

set_option synthInstance.maxSize 4096 in
private instance (n f p q : ℕ) : Decidable (Fits n f p q) := by unfold Fits Close; infer_instance

private def testRow (n f p q : ℕ) : Bool :=
  if Fits n f p q then decide ((9-(f+p+q),f,min p q,max p q)∈allowedRows n) else true

private def enumerate (n : ℕ) : Bool :=
  (List.range 6).all fun f => (List.range 6).all fun p => (List.range 6).all fun q => testRow n f p q

private theorem table_four : enumerate 4=true := by decide +kernel
private theorem table_five : enumerate 5=true := by decide +kernel

private theorem use_table {n f p q : ℕ} (checked : enumerate n=true) (hf : f<6) (hp : p<6) (hq : q<6) (fits : Fits n f p q) :
    (9-(f+p+q),f,min p q,max p q)∈allowedRows n := by
  have a := List.all_eq_true.mp checked f (List.mem_range.mpr hf)
  have b := List.all_eq_true.mp a p (List.mem_range.mpr hp)
  have t := List.all_eq_true.mp b q (List.mem_range.mpr hq)
  change testRow n f p q=true at t
  unfold testRow at t
  rw [if_pos fits] at t
  exact of_decide_eq_true t

open scoped Classical
private noncomputable abbrev N (v : V) := G.neighborFinset v
private noncomputable abbrev r (T : Finset V) (v : V) := (N G v∩T).card

private theorem close_side (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (six : (univ.filter (fun x => G.degree x=9)).card=6) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    {a b i : V} (da : G.degree a=9) (db : G.degree b=9) (di : G.degree i=9)
    (near : Close (r G (N G a) i)) :
    let S := N G a
    let R := N G b
    let F := S∩R
    let P := S\R
    let Q := R\S
    (r G Q i=0 → 5≤F.card) ∧ (0<r G Q i → r G F i=F.card) ∧
      ∀ x∈N G i,x∉S → P.card-r G P i≤r G P x := by
  classical
  intro S R F P Q
  have comp := (SevenPairs86.six_close_pair_cut_86 G ht order mass cap six bad a i da di
    (by simpa only [r,N,inter_comm] using near)).1
  have force (x) (hx : x∈N G i) (notS : x∉S) (v) (vs : v∈S) (miss : v∉N G i) : G.Adj v x :=
    comp v (mem_sdiff.mpr ⟨vs,miss⟩) x (mem_sdiff.mpr ⟨hx,notS⟩)
  refine ⟨?_,?_,?_⟩
  · intro zero
    have high := (SixBlocks86.residual_counts G ht order mass cap six bad a i da di
      (by simpa only [r,N,inter_comm] using near)).2.2.2.2 b (mem_filter.mpr ⟨mem_univ _,db⟩)
    have sub : R∩(S∪N G i)⊆F := by
      intro z hz; obtain ⟨zr,h⟩ := mem_inter.mp hz; refine mem_inter.mpr ⟨?_,zr⟩
      rcases mem_union.mp h with s|c
      · exact s
      · by_contra no
        have mem : z∈N G i∩Q := mem_inter.mpr ⟨c,mem_sdiff.mpr ⟨zr,no⟩⟩
        have pos := card_pos.mpr (show (N G i∩Q).Nonempty from ⟨z,mem⟩)
        change 0<r G Q i at pos; omega
    exact high.trans (card_le_card sub)
  · intro pos
    obtain ⟨z,hz⟩ := card_pos.mp pos
    obtain ⟨zi,zq⟩ := mem_inter.mp hz
    have sub : F⊆N G i := by
      intro v hv; by_contra miss
      exact neighbor_independent G ht b v z (mem_inter.mp hv).2 (mem_sdiff.mp zq).1
        (force z zi (mem_sdiff.mp zq).2 v (mem_inter.mp hv).1 miss)
    exact congrArg Finset.card (inter_eq_right.mpr sub)
  · intro x hx out
    have sub : P\N G i⊆N G x∩P := by
      intro v hv; obtain ⟨vp,miss⟩ := mem_sdiff.mp hv
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (force x hx out v (mem_sdiff.mp vp).1 miss).symm,vp⟩
    have size := card_sdiff_add_card_inter P (N G i)
    rw [inter_comm P] at size
    change (P\N G i).card+r G P i=P.card at size
    have le := card_le_card sub
    change (P\N G i).card≤r G P x at le; omega

set_option maxHeartbeats 1200000 in
/-- The possible counts on the four low blocks for any high row meeting the
low remainder. The two root neighbourhoods need not have twins. -/
theorem high_row_profile (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (six : (univ.filter (fun x => G.degree x=9)).card=6) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    (a b i : V) (da : G.degree a=9) (db : G.degree b=9) (di : G.degree i=9) :
    let S := G.neighborFinset a
    let R := G.neighborFinset b
    let F := S∩R
    let n := F.card
    let K := (univ.filter (fun x => G.degree x=9))ᶜ\(S∪R)
    let count (T : Finset V) := (G.neighborFinset i∩T).card
    let p := count (S\R)
    let q := count (R\S)
    (n=4 ∨ n=5) → 0<count K → (count K,count F,min p q,max p q)∈allowedRows n := by
  classical
  intro S R F n K count p q cases pos
  let o : Repeated86.Obs G := Repeated86.Obs.mk ht order mass cap six bad
  let P := S\R
  let Q := R\S
  let W := S∪R
  let A := univ.filter fun x => G.degree x=9
  let f := count F
  let k := count K
  have sf : F∪P=S := by ext; simp [F,P]; tauto
  have rf : F∪Q=R := by ext; simp [F,Q]; tauto
  have fp : Disjoint F P := Finset.disjoint_left.mpr fun _ h t => (mem_sdiff.mp t).2 (mem_inter.mp h).2
  have fq : Disjoint F Q := Finset.disjoint_left.mpr fun _ h t => (mem_sdiff.mp t).2 (mem_inter.mp h).1
  have sq : Disjoint S Q := Finset.disjoint_left.mpr fun _ h t => (mem_sdiff.mp t).2 h
  have part (B C : Finset V) (dj : Disjoint B C) : count (B∪C)=count B+count C := mask_add G i B C dj
  have s := part F P fp; rw [sf] at s; change r G S i=f+p at s
  have t := part F Q fq; rw [rf] at t; change r G R i=f+q at t
  have sv : S∪Q=W := by ext; simp [W,Q]
  have whole := part S Q sq; rw [sv] at whole
  have wl : W⊆Aᶜ := union_subset (Repeated86.lows G o da) (Repeated86.lows G o db)
  have wk : W∪K=Aᶜ := union_sdiff_of_subset wl
  have total := part W K disjoint_sdiff
  rw [wk] at total
  have all : count Aᶜ=9 := (congrArg Finset.card (inter_eq_left.mpr (Repeated86.lows G o di))).trans (Repeated86.ns G di)
  rw [all] at total
  change count W=count S+q at whole
  change 9=count W+k at total
  have tally : f+p+q+k=9 := by change count S=f+p at s; clear * - s whole total; omega
  have diff : S≠R := by
    intro eq
    have h : n=9 := by dsimp only [n,F]; rw [eq,inter_self,Repeated86.ns G db]
    clear * - cases h; omega
  have sk := Repeated86.rem_size G o da db
  change K.card+2=n at sk
  have pk := card_sdiff_add_card_inter S R; rw [show S.card=9 from Repeated86.ns G da] at pk; change P.card+n=9 at pk
  have qk := card_sdiff_add_card_inter R S
  rw [inter_comm R S,show R.card=9 from Repeated86.ns G db] at qk
  change Q.card+n=9 at qk
  have pcap : p≤P.card := card_le_card inter_subset_right
  have qcap : q≤Q.card := card_le_card inter_subset_right
  have fcap : f≤n := card_le_card inter_subset_right
  have kcap : k≤K.card := card_le_card inter_subset_right
  have noS := CloseRows86.not_seven G ht order mass cap six bad a i da di
  have noR := CloseRows86.not_seven G ht order mass cap six bad b i db di
  change r G S i≠7 at noS; change r G R i≠7 at noR
  let B : FiveHighParts V := ⟨S,R,∅,∅⟩
  have floor := (SevenPairs86.high_pair_balance_86 G ht order mass cap bad a b da db diff).2.2.2.2.2.1
  change 8*Q.card+_≤A.card+2*B.crossEdges G at floor
  rw [show A.card=6 from six] at floor
  have missing (v : V) : r G P v*r G Q v≤(if n=4 then 8 else 3) := by
    have h := (FiveHighParts.missing_cross G B ht v).1
    change B.crossEdges G+r G P v*r G Q v≤P.card*Q.card at h
    rcases cases with e|e
    · rw [if_pos e]; rw [show P.card=5 by clear * - pk e; omega,show Q.card=5 by clear * - qk e; omega] at h
      have width : Q.card=5 := by clear * - qk e; omega
      rw [width] at floor
      clear * - floor h; omega
    · rw [if_neg (show n≠4 by clear * - e; omega)]; rw [show P.card=4 by clear * - pk e; omega,show Q.card=4 by clear * - qk e; omega] at h
      have width : Q.card=4 := by clear * - qk e; omega
      rw [width] at floor
      clear * - floor h; omega
  have sideA (h : Close (f+p)) := close_side G ht order mass cap six bad da db di (s ▸ h)
  have sideB (h : Close (f+q)) := close_side G ht order mass cap six bad db da di (t ▸ h)
  have sf' : R∩S=F := inter_comm _ _
  have testA (h : Close (f+p)) : (q=0 → 5≤n) ∧ (0<q → f=n) := ⟨(sideA h).1,(sideA h).2.1⟩
  have testB (h : Close (f+q)) : (p=0 → 5≤n) ∧ (0<p → f=n) := by
    have bnd := sideB h
    change (_ → 5≤(R∩S).card) ∧ (_ → r G (R∩S) i=(R∩S).card) ∧ _ at bnd
    rw [sf'] at bnd; exact ⟨bnd.1,bnd.2.1⟩
  obtain ⟨x,xi⟩ := card_pos.mp pos
  obtain ⟨xc,xk⟩ := mem_inter.mp xi
  have out := (mem_sdiff.mp xk).2
  have both (ha : Close (f+p)) (hb : Close (f+q)) :
      (9-n-p)*(9-n-q)≤(if n=4 then 8 else 3) := by
    have u := (sideA ha).2.2 x xc (fun h => out (mem_union_left _ h))
    have v := (sideB hb).2.2 x xc (fun h => out (mem_union_right _ h))
    change P.card-p≤r G P x at u; change Q.card-q≤r G Q x at v
    rw [show P.card=9-n by clear * - pk; omega] at u; rw [show Q.card=9-n by clear * - qk; omega] at v
    exact (Nat.mul_le_mul u v).trans (missing x)
  have fits : Fits n f p q := ⟨fcap,by clear * - pk pcap; omega,by clear * - qk qcap; omega,
    by change 0<k at pos; clear * - tally pos; omega,by clear * - tally sk kcap; omega,
    s ▸ noS,t ▸ noR,missing i,testA,testB,both⟩
  change (k,f,min p q,max p q)∈allowedRows n
  rw [show k=9-(f+p+q) by clear * - tally; omega]
  exact use_table (cases.elim (fun e => e ▸ table_four) (fun e => e ▸ table_five))
    (by clear * - fcap cases; omega) (by clear * - pk pcap cases; omega) (by clear * - qk qcap cases; omega) fits

omit [Fintype V] in
private theorem partition_left (s t : Finset V) : (s∩t)∪(s\t)=s := by
  ext z; simp only [mem_union,mem_inter,mem_sdiff]; tauto

private theorem same_trace {c d : V} (T : Finset V) (ind : Independent G T)
    (comp : ∀ u∈N G c\N G d,∀ v∈N G d\N G c,G.Adj u v)
    (eq : r G T c=r G T d) : N G c∩T=N G d∩T := by
  classical
  have nest := meet_one_side G (N G c) (N G d) T ind comp
  rcases nest with left|right
  · apply Eq.symm
    apply eq_of_subset_of_card_le _ eq.le
    intro j h
    exact mem_inter.mpr ⟨left (mem_inter.mpr ⟨(mem_inter.mp h).2,mem_union_right _ (mem_inter.mp h).1⟩),(mem_inter.mp h).2⟩
  · apply eq_of_subset_of_card_le _ eq.ge
    intro j h
    exact mem_inter.mpr ⟨right (mem_inter.mpr ⟨(mem_inter.mp h).2,mem_union_left _ (mem_inter.mp h).1⟩),(mem_inter.mp h).2⟩

set_option maxHeartbeats 1200000 in
/-- Two repeated high neighbourhoods meeting in four vertices already
give a cut with at most seventeen monochromatic edges. -/
theorem repeated_four_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (six : (univ.filter (fun x => G.degree x=9)).card=6)
    (a b : V) (da : G.degree a=9) (db : G.degree b=9) (four : (G.neighborFinset a∩G.neighborFinset b).card=4)
    (ta : 2≤((univ.filter fun x => G.degree x=9).filter (fun j => G.neighborFinset j=G.neighborFinset a)).card)
    (tb : 2≤((univ.filter fun x => G.degree x=9).filter (fun j => G.neighborFinset j=G.neighborFinset b)).card) :
    ∃ h : V → Bool,lossOn G univ h≤34 := by
  classical
  by_contra bad
  let o : Repeated86.Obs G := Repeated86.Obs.mk sat.prop order mass cap six bad
  let S := N G a
  let R := N G b
  let W := S∪R
  let F := S∩R
  let A := univ.filter fun j => G.degree j=9
  let L := Aᶜ
  let K := L\W
  let C (v : V) := A.filter fun j => N G j=N G v
  let E := A\(C a∪C b)
  have diff : S≠R := by intro h; change (S∩R).card=4 at four; rw [h,inter_self,Repeated86.ns G db] at four; omega
  have wl : W⊆L := union_subset (Repeated86.lows G o da) (Repeated86.lows G o db)
  have fl : F⊆L := fun _ h => wl (mem_union_left _ (mem_inter.mp h).1)
  have kl : K⊆L := sdiff_subset
  have all : W∪K=L := union_sdiff_of_subset wl
  have ns (v : V) (h : v∈A) := Repeated86.lows G o (Repeated86.deg G h)
  have es : E.card=2 := (Repeated86.other_cost G o da db diff ta tb).1
  obtain ⟨c,d,ne,set⟩ := card_eq_two.mp es
  have ec : c∈E := set ▸ by simp
  have ed : d∈E := set ▸ by simp
  have dc := Repeated86.deg G (mem_sdiff.mp ec).1
  have dd := Repeated86.deg G (mem_sdiff.mp ed).1
  have kbase := Repeated86.rem_size G o da db
  change K.card+2=F.card at kbase
  have k2 : K.card=2 := by change F.card=4 at four; clear * - four kbase; omega
  have ls : L.card=16 := by dsimp only [L]; rw [card_compl,order,show A.card=6 from six]
  have off (j) (high : j∈A) (out : j∉E) : N G j⊆W := by
    have h : j∈C a∪C b := by by_contra no; exact out (mem_sdiff.mpr ⟨high,no⟩)
    rcases mem_union.mp h with h|h
    · exact (mem_filter.mp h).2 ▸ (show S⊆W from subset_union_left)
    · exact (mem_filter.mp h).2 ▸ (show R⊆W from subset_union_right)
  have rows (j) (h : j∈E) :
      (r G K j,r G F j,min (r G (S\R) j) (r G (R\S) j),max (r G (S\R) j) (r G (R\S) j))∈allowedRows 4 := by
    obtain ⟨hi,out⟩ := mem_sdiff.mp h
    have dj := Repeated86.deg G hi
    have ja : N G j≠S := fun e => out (mem_union_left _ (mem_filter.mpr ⟨hi,e⟩))
    have jb : N G j≠R := fun e => out (mem_union_right _ (mem_filter.mpr ⟨hi,e⟩))
    obtain ⟨z,edge,low,za,zb⟩ := OneFour86.repeated_pair_escape G sat order mass cap six bad a b j da db dj diff ja jb ta tb
    have hit : z∈N G j := (G.mem_neighborFinset _ _).mpr edge
    have zk : z∈K := mem_sdiff.mpr ⟨ns j hi hit,fun hw => (mem_union.mp hw).elim
      (fun m => za ((G.mem_neighborFinset _ _).mp m)) (fun m => zb ((G.mem_neighborFinset _ _).mp m))⟩
    have pos : 0<r G K j := card_pos.mpr ⟨z,mem_inter.mpr ⟨hit,zk⟩⟩
    have profile := high_row_profile G sat.prop order mass cap six bad a b j da db dj (.inl four) pos
    rwa [four] at profile
  have full (j) (h : j∈E) : K⊆N G j := by
    have table := rows j h
    simp [allowedRows] at table
    have two : r G K j=2 := by rcases table with a|a|a|a <;> exact a.1
    have eq : N G j∩K=K := eq_of_subset_of_card_le inter_subset_right (k2.trans two.symm).le
    exact fun _ hk => (mem_inter.mp (eq.ge hk)).1
  have distinct : N G c≠N G d := by
    intro eq
    let T : Finset (Finset V) := {S,R,N G d}
    have sub : A.image (N G)⊆T := by
      intro t ht; obtain ⟨j,hi,rfl⟩ := mem_image.mp ht
      by_cases e : j∈E
      · rw [set] at e
        rcases mem_insert.mp e with rfl|jd
        · simp [T,eq]
        · simp [T,mem_singleton.mp jd]
      · have cl : j∈C a∪C b := by by_contra n; exact e (mem_sdiff.mpr ⟨hi,n⟩)
        rcases mem_union.mp cl with v|v <;> simp [T,(mem_filter.mp v).2,S,R]
    have bound := card_le_card sub
    have fourN := (TripleClass86.twin_classes_at_most_two G sat order mass cap bad).2.1
    change 4≤(A.image (N G)).card at fourN
    have small := card_insert_le S ({R,N G d} : Finset (Finset V))
    have smaller := card_insert_le R ({N G d} : Finset (Finset V))
    rw [card_singleton] at smaller; change T.card≤_ at small; clear * - fourN bound small smaller; omega
  have ind (v : V) : Independent G (N G v) := fun i hi j hj => neighbor_independent G sat.prop v i j hi hj
  have noW (i) (hi : i∈F) (j) (hj : j∈W) : ¬G.Adj i j := (mem_union.mp hj).elim
    (fun s => ind a i (mem_inter.mp hi).1 j s) (fun t => ind b i (mem_inter.mp hi).2 j t)
  have df (v) (hv : v∈F) : G.degree v≤6 := by
    have sub : N G v⊆A∪K := by
      intro j hj; by_cases ax : j∈A
      · exact mem_union_left _ ax
      · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_compl.mpr ax,fun w => noW v hv j w ((G.mem_neighborFinset _ _).mp hj)⟩)
    by_cases any : (N G v∩K).Nonempty
    · obtain ⟨x,hx⟩ := any
      have small : N G v⊆(A\E)∪K := by
        intro j hj
        rcases mem_union.mp (sub hj) with ax|kx
        · refine mem_union_left _ (mem_sdiff.mpr ⟨ax,fun e => ?_⟩)
          exact ind v j hj x (mem_inter.mp hx).1 ((G.mem_neighborFinset _ _).mp (full j e (mem_inter.mp hx).2))
        · exact mem_union_right _ kx
      have bound := (card_le_card small).trans (card_union_le _ _)
      rw [card_sdiff_of_subset (show E⊆A from sdiff_subset),six,es,k2] at bound
      exact (G.card_neighborFinset_eq_degree _).symm.le.trans bound
    · have small : N G v⊆A := fun j hj => (mem_union.mp (sub hj)).resolve_right (fun kx => any ⟨j,mem_inter.mpr ⟨hj,kx⟩⟩)
      exact (G.card_neighborFinset_eq_degree _).symm.le.trans ((card_le_card small).trans (show A.card=6 from six).le)
  let Z := N G c∪N G d
  let m := (N G c∩N G d).card
  have zl : Z⊆L := union_subset (ns c (mem_sdiff.mp ec).1) (ns d (mem_sdiff.mp ed).1)
  have sz := card_union_add_card_inter (N G c) (N G d)
  rw [Repeated86.ns G dc,Repeated86.ns G dd] at sz
  change Z.card+m=9+9 at sz
  have dk (x) (xk : x∈K) : G.degree x≤m := by
    have sub : N G x⊆E∪(L\Z) := by
      intro j hj; have e := ((G.mem_neighborFinset _ _).mp hj).symm
      by_cases high : j∈A
      · exact mem_union_left _ (by by_contra outside; exact (mem_sdiff.mp xk).2 (off j high outside ((G.mem_neighborFinset _ _).mpr e)))
      · refine mem_union_right _ (mem_sdiff.mpr ⟨mem_compl.mpr high,fun h => ?_⟩)
        exact (mem_union.mp h).elim (fun jc => ind c j jc x (full c ec xk) e) (fun jd => ind d j jd x (full d ed xk) e)
    have bound := (card_le_card sub).trans (card_union_le _ _)
    rw [card_sdiff_of_subset zl,ls,es] at bound
    have fit := card_le_card zl; rw [ls] at fit
    change (N G x).card≤_ at bound; rw [show (N G x).card=G.degree x from G.card_neighborFinset_eq_degree _] at bound
    clear * - sz fit bound; omega
  have ge : 7≤m := by
    let δ (x : V) := 8-G.degree x
    have tot := deficit_identity G order cap
    change (∑ i∈L,δ i)+2*G.edgeFinset.card=176+A.card at tot
    rw [mass,show A.card=6 from six] at tot
    have fk : Disjoint F K := Finset.disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 (mem_union_left _ (mem_inter.mp h).1)
    have sub := sum_le_sum_of_subset (f:=δ) (union_subset fl kl)
    rw [sum_union fk] at sub
    have lf := sum_le_sum (s:=F) (fun v hv => show 2≤δ v by have := df v hv; dsimp [δ]; omega)
    have lk := sum_le_sum (s:=K) (fun v hv => show 8-m≤δ v by have := dk v hv; dsimp [δ]; omega)
    rw [sum_const,Nat.nsmul_eq_mul,show F.card=4 from four] at lf
    rw [sum_const,Nat.nsmul_eq_mul,k2] at lk; clear * - tot sub lf lk; omega
  have no7 : m≠7 := CloseRows86.not_seven G sat.prop order mass cap six bad d c dd dc
  have less := TripleClass86.distinct_bound G dd dc distinct
  change m≤8 at less
  have eight : m=8 := by clear * - ge no7 less; omega
  have near : (N G c∩N G d).card=6 ∨ (N G c∩N G d).card=8 := .inr eight
  have comp := (SevenPairs86.six_close_pair_cut_86 G sat.prop order mass cap six bad c d dc dd near).1
  have diffW (u v : V) (hu : u∈E) (hv : v∈E) : N G u\N G v⊆W := by
    intro z hz
    exact (mem_union.mp (all.ge (ns u (mem_sdiff.mp hu).1 (mem_sdiff.mp hz).1))).resolve_right
      (fun hk => (mem_sdiff.mp hz).2 (full v hv hk))
  have diffNE (u v : V) (du : G.degree u=9) (dv : G.degree v=9) (dif : N G u≠N G v) :
      (N G u\N G v).Nonempty := by
    by_contra empty
    have sub := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp empty)
    exact dif (eq_of_subset_of_card_le sub (by rw [Repeated86.ns G dv,Repeated86.ns G du]))
  have fcommon (v) (hv : v∈F) : v∈N G c∩N G d := by
    have vz : v∈Z := by
      by_contra no
      have k : v∈L\Z := mem_sdiff.mpr ⟨fl hv,no⟩
      have reg := ((SixBlocks86.residual_counts G sat.prop order mass cap six bad c d dc dd near).2.2.2.1 v k).1
      have small := df v hv; clear * - small reg; omega
    rcases mem_union.mp vz with vc|vd
    · refine mem_inter.mpr ⟨vc,?_⟩; by_contra miss
      obtain ⟨j,hj⟩ := diffNE d c dd dc distinct.symm
      exact noW v hv j (diffW d c ed ec hj) (comp v (mem_sdiff.mpr ⟨vc,miss⟩) j hj)
    · refine mem_inter.mpr ⟨?_,vd⟩; by_contra miss
      obtain ⟨j,hj⟩ := diffNE c d dc dd distinct
      exact noW v hv j (diffW c d ec ed hj) (comp j hj v (mem_sdiff.mpr ⟨vd,miss⟩)).symm
  have orient (j) (ej : j∈E) (inc : F⊆N G j) : (r G S j=6 ∧ r G R j=5) ∨ (r G S j=5 ∧ r G R j=6) := by
    have rf : r G F j=4 := (congrArg Finset.card (inter_eq_right.mpr inc)).trans four
    have tab := rows j ej
    simp [allowedRows,rf] at tab
    have part (T B : Finset V) (set : F∪B=T) (dis : Disjoint F B) : r G T j=4+r G B j := by
      have h := mask_add G j F B dis
      change r G (F∪B) j=r G F j+r G B j at h; rwa [set,rf] at h
    have ps := part S (S\R) (partition_left S R)
      (Finset.disjoint_left.mpr fun _ h p => (mem_sdiff.mp p).2 (mem_inter.mp h).2)
    have qs := part R (R\S) (by dsimp only [F]; rw [inter_comm S R]; exact partition_left R S)
      (Finset.disjoint_left.mpr fun _ h q => (mem_sdiff.mp q).2 (mem_inter.mp h).1)
    clear * - tab ps qs; omega
  have oc := orient c ec (fun v h => (mem_inter.mp (fcommon v h)).1)
  have od := orient d ed (fun v h => (mem_inter.mp (fcommon v h)).2)
  have unequal (s : r G S c=r G S d) (t : r G R c=r G R d) : False := by
    have left := same_trace G S (ind a) comp s
    have right := same_trace G R (ind b) comp t
    apply distinct; ext z
    by_cases w : z∈W
    · rcases mem_union.mp w with h|h
      · simpa [h] using (Finset.ext_iff.mp left z)
      · simpa [h] using (Finset.ext_iff.mp right z)
    · constructor
      · intro h; exact full d ed (mem_sdiff.mpr ⟨ns c (mem_sdiff.mp ec).1 h,w⟩)
      · intro h; exact full c ec (mem_sdiff.mpr ⟨ns d (mem_sdiff.mp ed).1 h,w⟩)
  obtain ⟨x,xk⟩ := card_pos.mp (show 0<K.card by clear * - k2; omega)
  have outside := (mem_sdiff.mp xk).2
  have hit (u v j : V) (du : G.degree u=9) (dv : G.degree v=9) (ej : j∈E)
      (ov : (N G u∩N G v).card=4) (nr : r G (N G u) j=6) (out : x∉N G u) (common : N G u∩N G v⊆N G j) :
      3≤r G (N G u\N G v) x := by
    have rem := (close_side G sat.prop order mass cap six bad du dv (Repeated86.deg G (mem_sdiff.mp ej).1) (.inl nr)).2.2 x (full j ej xk) out
    have sz := card_sdiff_add_card_inter (N G u) (N G v)
    rw [ov,Repeated86.ns G du] at sz
    let T := N G u∩N G v
    let B := N G u\N G v
    have part : T∪B=N G u := partition_left _ _
    have h := mask_add G j T B (Finset.disjoint_left.mpr fun _ t p => (mem_sdiff.mp p).2 (mem_inter.mp t).2)
    change r G (T∪B) j=r G T j+r G B j at h
    have cf : r G T j=4 := (congrArg Finset.card (inter_eq_right.mpr common)).trans ov
    rw [part,nr,cf] at h
    change B.card-r G B j≤r G B x at rem; change B.card+4=9 at sz
    change 3≤r G B x; clear * - h sz rem; omega
  have rev : (R∩S).card=4 := by simpa only [inter_comm] using four
  have common (j) (ej : j∈E) : F⊆N G j := by
    intro v hv
    rcases (show j=c ∨ j=d by simpa [set] using ej) with rfl|rfl
    · exact (mem_inter.mp (fcommon v hv)).1
    · exact (mem_inter.mp (fcommon v hv)).2
  have left (j) (ej : j∈E) (nr : r G S j=6) : 3≤r G (S\R) x := hit a b j da db ej four nr
    (fun h => outside (mem_union_left _ h)) (common j ej)
  have right (j) (ej : j∈E) (nr : r G R j=6) : 3≤r G (R\S) x := hit b a j db da ej rev nr
    (fun h => outside (mem_union_right _ h)) (fun _ h => common j ej (mem_inter.mpr ⟨(mem_inter.mp h).2,(mem_inter.mp h).1⟩))
  let B : FiveHighParts V := ⟨S,R,∅,∅⟩
  have floor := (SevenPairs86.high_pair_balance_86 G sat.prop order mass cap bad a b da db diff).2.2.2.2.2.1
  have block := (FiveHighParts.missing_cross G B sat.prop x).1
  have ps := card_sdiff_add_card_inter S R; rw [four,Repeated86.ns G da] at ps
  have qs := card_sdiff_add_card_inter R S; rw [rev,Repeated86.ns G db] at qs
  change 8*(R\S).card+_≤A.card+2*B.crossEdges G at floor
  change B.crossEdges G+r G (S\R) x*r G (R\S) x≤(S\R).card*(R\S).card at block
  rw [show (R\S).card=5 by clear * - qs; omega,show A.card=6 from six] at floor
  rw [show (S\R).card=5 by clear * - ps; omega,show (R\S).card=5 by clear * - qs; omega] at block
  rcases oc with h|h <;> rcases od with k|k
  · exact unequal (h.1.trans k.1.symm) (h.2.trans k.2.symm)
  · have prod := Nat.mul_le_mul (left c ec h.1) (right d ed k.2); clear * - floor block prod; omega
  · have prod := Nat.mul_le_mul (left d ed k.1) (right c ec h.2); clear * - floor block prod; omega
  · exact unequal (h.1.trans k.1.symm) (h.2.trans k.2.symm)


/-- In a maximal obstruction any distinct pair of repeated high neighbourhoods
must therefore have exactly five common neighbours. -/
theorem repeated_overlap_five (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (six : (univ.filter (fun x => G.degree x=9)).card=6) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    (a b : V) (da : G.degree a=9) (db : G.degree b=9) (diff : G.neighborFinset a≠G.neighborFinset b)
    (ta : 2≤((univ.filter fun x => G.degree x=9).filter (fun j => G.neighborFinset j=G.neighborFinset a)).card)
    (tb : 2≤((univ.filter fun x => G.degree x=9).filter (fun j => G.neighborFinset j=G.neighborFinset b)).card) :
    (G.neighborFinset a∩G.neighborFinset b).card=5 := by
  exact (Repeated86.repeated_pair_four_or_five G sat.prop order mass cap six bad a b da db diff ta tb).resolve_left
    (fun four => bad (repeated_four_cut G sat order mass cap six a b da db four ta tb))

#print axioms high_row_profile
#print axioms repeated_four_cut
#print axioms repeated_overlap_five
end Erdos23AdjacentNine.SharedFour86
