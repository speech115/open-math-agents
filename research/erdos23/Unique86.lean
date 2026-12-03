import SingleFive86

/-! At most one degree-nine neighbourhood can be repeated in a maximal obstruction. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.Unique86
open private Independent neighbor_independent deficit_identity FiveHighParts.missing_cross from AdjacentNine
open private Repeated86.Obs Repeated86.Obs.mk Repeated86.ns Repeated86.lows Repeated86.deg Repeated86.rem_size Repeated86.other_cost Repeated86.two_each from Repeated86
open private SevenPairs86.high_pair_balance_86 from SevenPairs86
open private TripleClass86.distinct_bound from TripleClass86
open private CloseRows86.not_seven from CloseRows86
variable {V : Type*} [Fintype V] (G : SimpleGraph V)
private noncomputable abbrev N (v : V) := G.neighborFinset v
private noncomputable abbrev r (T : Finset V) (v : V) := (N G v∩T).card
private noncomputable abbrev H := univ.filter fun j => G.degree j=9
private noncomputable abbrev cl (v : V) := (H G).filter fun j => N G j=N G v
private noncomputable abbrev K (a b : V) := (H G)ᶜ\(N G a∪N G b)

/- The singleton row c differs from the first root by one exchange.
Vertices in the opposite exclusive set then have degree eight. If one of
them saw the full row d, it could have at most four low and three high
neighbours. Thus d has just two neighbours outside the close-pair union,
a forbidden residual count at overlap eight. -/
private theorem mixed_near (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9) (six : (H G).card=6)
    (bad : ¬∃ color : V → Bool,lossOn G univ color≤34) {a b c d : V}
    (da : G.degree a=9) (db : G.degree b=9) (dc : G.degree c=9) (dd : G.degree d=9)
    (five : (N G a∩N G b).card=5) (tb : 2≤(cl G b).card)
    (roles : H G\(cl G a∪cl G b)={c,d})
    (one : r G (K G a b) c=1) (near : r G (N G a) c=8) (full : K G a b⊆N G d) : False := by
  classical
  let o : Repeated86.Obs G := Repeated86.Obs.mk ht order mass cap six bad
  let S := N G a
  let R := N G b
  let T := K G a b
  let D := K G c a
  let P := S\R
  let Q := R\S
  have three : T.card=3 := by
    have e := Repeated86.rem_size G o da db
    change T.card+2=(N G a∩N G b).card at e; omega
  have ps : P.card=4 := by
    have e := card_sdiff_add_card_inter (N G a) (N G b)
    rw [five,Repeated86.ns G da] at e; change (N G a\N G b).card=4; omega
  have two := Repeated86.two_each G o db tb
  obtain ⟨x,single⟩ := card_eq_one.mp one
  change N G c∩T={x} at single
  have hx : x∈N G c∩T := single ▸ mem_singleton_self _
  obtain ⟨xc,xt⟩ := mem_inter.mp hx
  have xs : x∉S := fun h => (mem_sdiff.mp xt).2 (mem_union_left _ h)
  have ex : N G c\S={x} := by
    have e := card_sdiff_add_card_inter (N G c) S
    rw [show (N G c∩S).card=8 from near,Repeated86.ns G dc] at e
    apply Eq.symm; apply eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨xc,xs⟩))
    rw [card_singleton]; omega
  have only (v) (hc : v∈N G c) (out : v∉S) : v=x :=
    mem_singleton.mp (ex ▸ (show v∈N G c\S from mem_sdiff.mpr ⟨hc,out⟩))
  have inD (v) (vq : v∈Q) : v∈D := by
    obtain ⟨vr,vs⟩ := mem_sdiff.mp vq
    refine mem_sdiff.mpr ⟨Repeated86.lows G o db vr,fun h => ?_⟩
    rcases mem_union.mp h with vc|va
    · exact (mem_sdiff.mp xt).2 (mem_union_right _ ((only v vc vs) ▸ vr))
    · exact vs va
  have miss (v) (vq : v∈Q) : v∉N G d := by
    intro vd
    have eight := ((SixBlocks86.residual_counts G ht order mass cap six bad c a dc da (.inr near)).2.2.2.1 v (inD v vq)).1
    have nb : N G v⊆(P∪cl G b)∪{d} := by
      intro j hj; have adj := (G.mem_neighborFinset _ _).mp hj
      have vj := (G.mem_neighborFinset _ _).mpr adj.symm
      by_cases high : j∈H G
      · by_cases classes : j∈cl G a∪cl G b
        · rcases mem_union.mp classes with ja|jb
          · exact False.elim ((mem_sdiff.mp vq).2 (show v∈N G a from (mem_filter.mp ja).2 ▸ vj))
          · exact mem_union_left _ (mem_union_right _ jb)
        · have h := roles.le (mem_sdiff.mpr ⟨high,classes⟩)
          rcases mem_insert.mp h with e|e
          · subst j; exact False.elim ((mem_sdiff.mp (inD v vq)).2 (mem_union_left _ vj))
          · exact mem_union_right _ e
      · have jr : j∉R := fun h => neighbor_independent G ht b v j (mem_sdiff.mp vq).1 h adj
        have js : j∈S := by
          by_contra no
          have jt : j∈T := mem_sdiff.mpr ⟨mem_compl.mpr high,fun h => (mem_union.mp h).elim no jr⟩
          exact neighbor_independent G ht d v j vd (full jt) adj
        exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨js,jr⟩))
    have u := (card_le_card nb).trans (card_union_le _ _); have w := card_union_le P (cl G b)
    change (cl G b).card=2 at two
    rw [card_singleton,show (N G v).card=8 from (G.card_neighborFinset_eq_degree _).trans eight] at u
    rw [ps,two] at w; omega
  have eq : N G d∩D=T.erase x := by
    ext j; constructor
    · intro h; obtain ⟨jd,jD⟩ := mem_inter.mp h
      obtain ⟨jl,jo⟩ := mem_sdiff.mp jD
      have js : j∉S := fun h => jo (mem_union_right _ h)
      have jr : j∉R := fun h => miss j (mem_sdiff.mpr ⟨h,js⟩) jd
      exact mem_erase.mpr ⟨fun e => jo (mem_union_left _ (e ▸ xc)),mem_sdiff.mpr ⟨jl,fun h => (mem_union.mp h).elim js jr⟩⟩
    · intro h; obtain ⟨ne,jt⟩ := mem_erase.mp h
      obtain ⟨jl,jo⟩ := mem_sdiff.mp jt
      have js : j∉S := fun h => jo (mem_union_left _ h)
      exact mem_inter.mpr ⟨full jt,mem_sdiff.mpr ⟨jl,fun h => (mem_union.mp h).elim (fun t => ne (only j t js)) js⟩⟩
  have count : (N G d∩D).card=2 := by rw [eq,card_erase_of_mem xt,three]
  have allowed := (CloseRows86.residual_high_rows G ht order mass cap six bad c a dc da (.inr near) d (mem_filter.mpr ⟨mem_univ _,dd⟩)).2.2.2.2 near
  change (N G d∩D).card=0 ∨ (N G d∩D).card=3 ∨ (N G d∩D).card=4 at allowed
  omega

/- If both remaining high rows see the low remainder, at least one vertex
there has degree seven or eight. Its low neighbours must lie outside the
union of those two high rows. That exterior splits three and three across
the original exclusive sets, where at most three cross-edges are missing. -/
private theorem both_full (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (six : (H G).card=6) (bad : ¬∃ color : V → Bool,lossOn G univ color≤34)
    (a b : V) (da : G.degree a=9) (db : G.degree b=9) (diff : N G a≠N G b)
    (five : (N G a∩N G b).card=5) (ta : 2≤(cl G a).card) (tb : 2≤(cl G b).card)
    (full : ∀ j∈H G\(cl G a∪cl G b),K G a b⊆N G j) : False := by
  classical
  let o : Repeated86.Obs G := Repeated86.Obs.mk sat.prop order mass cap six bad
  let S := N G a
  let R := N G b
  let W := S∪R
  let F := S∩R
  let A := H G
  let L := Aᶜ
  let T := K G a b
  let C := cl G
  let E := A\(C a∪C b)
  have wl : W⊆L := union_subset (Repeated86.lows G o da) (Repeated86.lows G o db)
  have fl : F⊆L := fun _ h => wl (mem_union_left _ (mem_inter.mp h).1)
  have all : W∪T=L := union_sdiff_of_subset wl
  have ns (v : V) (h : v∈A) := Repeated86.lows G o (Repeated86.deg G h)
  have es : E.card=2 := (Repeated86.other_cost G o da db diff ta tb).1
  obtain ⟨c,d,ne,set⟩ := card_eq_two.mp es
  have ec : c∈E := set ▸ by simp
  have ed : d∈E := set ▸ by simp
  have dc := Repeated86.deg G (mem_sdiff.mp ec).1
  have dd := Repeated86.deg G (mem_sdiff.mp ed).1
  have sz := Repeated86.rem_size G o da db
  change T.card+2=F.card at sz
  have t3 : T.card=3 := by change F.card=5 at five; omega
  have ls : L.card=16 := by dsimp only [L]; rw [card_compl,order,show A.card=6 from six]
  have off (j) (high : j∈A) (out : j∉E) : N G j⊆W := by
    have h : j∈C a∪C b := by by_contra no; exact out (mem_sdiff.mpr ⟨high,no⟩)
    rcases mem_union.mp h with h|h
    · exact (mem_filter.mp h).2 ▸ (show S⊆W from subset_union_left)
    · exact (mem_filter.mp h).2 ▸ (show R⊆W from subset_union_right)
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
  have df (v) (hv : v∈F) : G.degree v≤7 := by
    have sub : N G v⊆A∪T := by
      intro j hj; by_cases ax : j∈A
      · exact mem_union_left _ ax
      · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_compl.mpr ax,fun w => noW v hv j w ((G.mem_neighborFinset _ _).mp hj)⟩)
    by_cases any : (N G v∩T).Nonempty
    · obtain ⟨x,hx⟩ := any
      have small : N G v⊆(A\E)∪T := by
        intro j hj
        rcases mem_union.mp (sub hj) with ax|kx
        · refine mem_union_left _ (mem_sdiff.mpr ⟨ax,fun e => ?_⟩)
          exact ind v j hj x (mem_inter.mp hx).1 ((G.mem_neighborFinset _ _).mp (full j e (mem_inter.mp hx).2))
        · exact mem_union_right _ kx
      have bound := (card_le_card small).trans (card_union_le _ _)
      rw [card_sdiff_of_subset (show E⊆A from sdiff_subset),six,es,t3] at bound
      exact (G.card_neighborFinset_eq_degree _).symm.le.trans bound
    · have small : N G v⊆A := fun j hj => (mem_union.mp (sub hj)).resolve_right (fun kx => any ⟨j,mem_inter.mpr ⟨hj,kx⟩⟩)
      exact (G.card_neighborFinset_eq_degree _).symm.le.trans ((card_le_card small).trans (show A.card≤7 by rw [show A.card=6 from six]; decide))
  obtain ⟨x,xt,dx⟩ : ∃ x∈T,7≤G.degree x := by
    by_contra! no
    let δ (i : V) := 8-G.degree i
    have tot := deficit_identity G order cap
    change (∑ i∈L,δ i)+2*G.edgeFinset.card=176+A.card at tot
    rw [mass,show A.card=6 from six] at tot
    have ft : Disjoint F T := disjoint_left.mpr fun _ h t => (mem_sdiff.mp t).2 (mem_union_left _ (mem_inter.mp h).1)
    have sub := sum_le_sum_of_subset (f:=δ) (union_subset fl (show T⊆L from sdiff_subset))
    rw [sum_union ft] at sub
    have lf := sum_le_sum (s:=F) (fun i h => show 1≤δ i by have := df i h; dsimp [δ]; omega)
    have lt := sum_le_sum (s:=T) (fun i h => show 2≤δ i by have := no i h; dsimp [δ]; omega)
    rw [sum_const,Nat.nsmul_eq_mul,show F.card=5 from five] at lf
    rw [sum_const,Nat.nsmul_eq_mul,t3] at lt; omega
  let Z := N G c∪N G d
  let D := L\Z
  let m := (N G c∩N G d).card
  have zl : Z⊆L := union_subset (ns c (mem_sdiff.mp ec).1) (ns d (mem_sdiff.mp ed).1)
  have zu := card_union_add_card_inter (N G c) (N G d)
  rw [Repeated86.ns G dc,Repeated86.ns G dd] at zu
  change Z.card+m=9+9 at zu
  have dz := card_sdiff_of_subset zl
  change D.card=L.card-Z.card at dz
  have fit := card_le_card zl
  have left : N G x⊆E∪D := by
    intro j hj; have e := ((G.mem_neighborFinset _ _).mp hj).symm
    by_cases high : j∈A
    · exact mem_union_left _ (by by_contra outside; exact (mem_sdiff.mp xt).2 (off j high outside ((G.mem_neighborFinset _ _).mpr e)))
    · refine mem_union_right _ (mem_sdiff.mpr ⟨mem_compl.mpr high,fun h => ?_⟩)
      exact (mem_union.mp h).elim (fun jc => ind c j jc x (full c ec xt) e) (fun jd => ind d j jd x (full d ed xt) e)
  have lim := (card_le_card left).trans (card_union_le _ _)
  change (N G x).card≤E.card+D.card at lim
  rw [show (N G x).card=G.degree x from G.card_neighborFinset_eq_degree _,es] at lim
  have upper := TripleClass86.distinct_bound G dd dc distinct
  change m≤8 at upper
  have no7 : m≠7 := CloseRows86.not_seven G sat.prop order mass cap six bad d c dd dc
  have m8 : m=8 := by clear * - dx lim dz ls zu fit upper no7; omega
  have sixD : D.card=6 := by clear * - dz ls zu m8; omega
  have near : (N G c∩N G d).card=6 ∨ (N G c∩N G d).card=8 := .inr m8
  have inW : D⊆W := by
    intro j h; rcases mem_union.mp (all.ge (mem_sdiff.mp h).1) with w|t
    · exact w
    · exact False.elim ((mem_sdiff.mp h).2 (mem_union_left _ (full c ec t)))
  have noF : Disjoint F D := disjoint_left.mpr fun j jf jd => by
    have deg := ((SixBlocks86.residual_counts G sat.prop order mass cap six bad c d dc dd near).2.2.2.1 j jd).1
    have small := df j jf; omega
  have sides : (S∩D)∪(R∩D)=D := by rw [←union_inter_distrib_right]; exact inter_eq_right.mpr inW
  have dj : Disjoint (S∩D) (R∩D) := disjoint_left.mpr fun _ h t =>
    disjoint_left.mp noF (mem_inter.mpr ⟨(mem_inter.mp h).1,(mem_inter.mp t).1⟩) (mem_inter.mp h).2
  have sizes := card_union_of_disjoint dj
  rw [sides,sixD] at sizes
  have opts (v) (dv : G.degree v=9) : r G D v=0 ∨ r G D v=3 ∨ r G D v=4 :=
    (CloseRows86.residual_high_rows G sat.prop order mass cap six bad c d dc dd near v (mem_filter.mpr ⟨mem_univ _,dv⟩)).2.2.2.2 m8
  have as := opts a da; have bs := opts b db
  change (S∩D).card=0 ∨ (S∩D).card=3 ∨ (S∩D).card=4 at as
  change (R∩D).card=0 ∨ (R∩D).card=3 ∨ (R∩D).card=4 at bs
  have a3 : (S∩D).card=3 := by clear * - as bs sizes; omega
  have b3 : (R∩D).card=3 := by clear * - a3 sizes; omega
  let I := N G x∩(S∩D)
  let J := N G x∩(R∩D)
  have sum : 5≤I.card+J.card := by
    have sub : N G x⊆E∪(I∪J) := by
      intro j hj
      rcases mem_union.mp (left hj) with e|d'
      · exact mem_union_left _ e
      · rcases mem_union.mp (sides.ge d') with s|t
        · exact mem_union_right _ (mem_union_left _ (mem_inter.mpr ⟨hj,s⟩))
        · exact mem_union_right _ (mem_union_right _ (mem_inter.mpr ⟨hj,t⟩))
    have bound := (card_le_card sub).trans (card_union_le _ _)
    have bnd := card_union_le I J
    rw [show (N G x).card=G.degree x from G.card_neighborFinset_eq_degree _,es] at bound; omega
  have ai : I.card≤3 := (card_le_card inter_subset_right).trans a3.le
  have bj : J.card≤3 := (card_le_card inter_subset_right).trans b3.le
  have il : I⊆N G x∩(S\R) := by
    intro j h; obtain ⟨jx,s⟩ := mem_inter.mp h; obtain ⟨js,jd⟩ := mem_inter.mp s
    exact mem_inter.mpr ⟨jx,mem_sdiff.mpr ⟨js,fun jr => disjoint_left.mp noF (mem_inter.mpr ⟨js,jr⟩) jd⟩⟩
  have jr : J⊆N G x∩(R\S) := by
    intro j h; obtain ⟨jx,s⟩ := mem_inter.mp h; obtain ⟨jt,jd⟩ := mem_inter.mp s
    exact mem_inter.mpr ⟨jx,mem_sdiff.mpr ⟨jt,fun js => disjoint_left.mp noF (mem_inter.mpr ⟨js,jt⟩) jd⟩⟩
  have hi : 2≤r G (S\R) x := (show 2≤I.card by omega).trans (card_le_card il)
  have hj : 2≤r G (R\S) x := (show 2≤J.card by omega).trans (card_le_card jr)
  let B : FiveHighParts V := ⟨S,R,∅,∅⟩
  have floor := (SevenPairs86.high_pair_balance_86 G sat.prop order mass cap bad a b da db diff).2.2.2.2.2.1
  have missing := (FiveHighParts.missing_cross G B sat.prop x).1
  have ps := card_sdiff_add_card_inter S R; rw [five,Repeated86.ns G da] at ps
  have qs := card_sdiff_add_card_inter R S; rw [inter_comm R S,five,Repeated86.ns G db] at qs
  change 8*(R\S).card+_≤A.card+2*B.crossEdges G at floor
  change B.crossEdges G+r G (S\R) x*r G (R\S) x≤(S\R).card*(R\S).card at missing
  rw [show (R\S).card=4 by clear * - qs; omega,show A.card=6 from six] at floor
  rw [show (S\R).card=4 by clear * - ps; omega,show (R\S).card=4 by clear * - qs; omega] at missing
  have prod := Nat.mul_le_mul hi hj; clear * - floor missing prod; omega

/-- Two distinct degree-nine neighbourhoods, each with at least two
representatives, suffice for a cut with at most seventeen monochromatic edges. -/
theorem two_repeated_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (a b : V) (da : G.degree a=9) (db : G.degree b=9) (diff : G.neighborFinset a≠G.neighborFinset b)
    (ta : 2≤((univ.filter fun x => G.degree x=9).filter (fun j => G.neighborFinset j=G.neighborFinset a)).card)
    (tb : 2≤((univ.filter fun x => G.degree x=9).filter (fun j => G.neighborFinset j=G.neighborFinset b)).card) :
    ∃ color : V → Bool,lossOn G univ color≤34 := by
  classical
  by_contra bad
  have six := (SevenPairs86.exactly_six G sat order mass cap bad).1
  let o : Repeated86.Obs G := Repeated86.Obs.mk sat.prop order mass cap six bad
  let T := K G a b
  let E := H G\(cl G a∪cl G b)
  have five := SharedFour86.repeated_overlap_five G sat order mass cap six bad a b da db diff ta tb
  obtain ⟨three,d,hd,nda,ndb,full⟩ := SingleFive86.full_residual_row G sat order mass cap six bad a b da db diff ta tb
  have ed : d∈E := mem_sdiff.mpr ⟨hd,fun h => (mem_union.mp h).elim (fun h => nda (mem_filter.mp h).2) (fun h => ndb (mem_filter.mp h).2)⟩
  apply both_full G sat order mass cap six bad a b da db diff five ta tb
  intro i ei
  by_contra partialRow
  have ne : i≠d := fun eq => partialRow (eq ▸ full)
  obtain ⟨hi,no⟩ := mem_sdiff.mp ei
  have ia : N G i≠N G a := fun eq => no (mem_union_left _ (mem_filter.mpr ⟨hi,eq⟩))
  have ib : N G i≠N G b := fun eq => no (mem_union_right _ (mem_filter.mpr ⟨hi,eq⟩))
  have nonempty := Repeated86.five_overlap_hits_remainder G sat order mass cap six bad a b da db five ta tb i hi ia ib
  have di := Repeated86.deg G hi
  have dd := Repeated86.deg G hd
  have row := SharedFour86.high_row_profile G sat.prop order mass cap six bad a b i da db di (.inr five) (card_pos.mpr nonempty)
  rw [five] at row
  have fromTable {k f p q : ℕ} (h : (k,f,p,q)∈SharedFour86.allowedRows 5) : k=1 ∨ k=3 := by
    simp [SharedFour86.allowedRows] at h
    rcases h with h|h|h|h|h|h|h|h|h
    all_goals first | exact Or.inl h.1 | exact Or.inr h.1
  have size : r G T i=1 ∨ r G T i=3 := fromTable row
  have one : r G T i=1 := size.resolve_right fun e => partialRow (by
    have h : N G i∩T=T := eq_of_subset_of_card_le inter_subset_right (three.trans e.symm).le
    exact fun _ hj => (mem_inter.mp (h.ge hj)).1)
  have roles : E={i,d} := by
    apply Eq.symm; apply eq_of_subset_of_card_le (insert_subset ei (singleton_subset_iff.mpr ed))
    rw [show E.card=2 from (Repeated86.other_cost G o da db diff ta tb).1,card_pair ne]
  rcases SingleFive86.singleton_near_root G sat.prop order mass cap six bad a b i da db di five one with ca|cb
  · exact mixed_near G sat.prop order mass cap six bad da db di dd five tb roles one ca full
  · have rev : (N G b∩N G a).card=5 := by rw [inter_comm]; exact five
    have kt : K G b a=T := by change (H G)ᶜ\(N G b∪N G a)=(H G)ᶜ\(N G a∪N G b); rw [union_comm]
    have er : H G\(cl G b∪cl G a)={i,d} := by rw [union_comm]; exact roles
    exact mixed_near G sat.prop order mass cap six bad db da di dd rev ta er (kt ▸ one) cb (kt ▸ full)

/-- In the maximal 86-edge stratum with degree cap nine a counterexample
would need at least five distinct neighbourhoods among its six high vertices. -/
theorem five_high_types (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (bad : ¬∃ color : V → Bool,lossOn G univ color≤34) :
    let A := univ.filter fun i => G.degree i=9
    A.card=6 ∧ 5≤(A.image (fun i => G.neighborFinset i)).card := by
  classical
  intro A
  obtain ⟨six,_,two⟩ := TripleClass86.twin_classes_at_most_two G sat order mass cap bad
  refine ⟨six,?_⟩
  have inject (B : Finset V) (sub : B⊆A) (small : ∀ i∈B,(cl G i).card≤1) : Set.InjOn (N G) (B : Set V) := by
    intro i hi j hj eq
    apply card_le_one.mp (small i hi)
    · exact mem_filter.mpr ⟨sub hi,rfl⟩
    · exact mem_filter.mpr ⟨sub hj,eq.symm⟩
  by_cases rep : ∃ a∈A,2≤(cl G a).card
  · obtain ⟨a,ha,many⟩ := rep
    let B := A\cl G a
    have twoA : (cl G a).card=2 := le_antisymm (two a ha) many
    have b4 : B.card=4 := by dsimp only [B]; rw [card_sdiff_of_subset (filter_subset _ _),show A.card=6 from six,twoA]
    have inj := inject B sdiff_subset (by
      intro j hj; by_contra! manyJ
      obtain ⟨high,no⟩ := mem_sdiff.mp hj
      have diff : N G a≠N G j := fun e => no (mem_filter.mpr ⟨high,e.symm⟩)
      exact bad (two_repeated_cut G sat order mass cap a j (mem_filter.mp ha).2 (mem_filter.mp high).2 diff many manyJ))
    have out : N G a∉B.image (N G) := by
      intro h; obtain ⟨j,hj,eq⟩ := mem_image.mp h
      exact (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨(mem_sdiff.mp hj).1,eq⟩)
    have sub : insert (N G a) (B.image (N G))⊆A.image (N G) :=
      insert_subset (mem_image_of_mem _ ha) (image_subset_image sdiff_subset)
    have h := card_le_card sub
    rw [card_insert_of_notMem out,card_image_of_injOn inj,b4] at h
    exact h
  · push Not at rep
    have inj := inject A Subset.rfl (fun j hj => by have := rep j hj; omega)
    change 5≤(A.image (N G)).card
    rw [card_image_of_injOn inj,show A.card=6 from six]; decide

/-- Among the degree-nine vertices there must be a pair differing by one
neighbour. A six-point overlap alone cannot support a maximal obstruction. -/
theorem eight_overlap_necessary (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (bad : ¬∃ color : V → Bool,lossOn G univ color≤34) :
    ∃ i j,G.degree i=9 ∧ G.degree j=9 ∧ (G.neighborFinset i∩G.neighborFinset j).card=8 := by
  classical
  by_contra missing
  have never (i j : V) (di : G.degree i=9) (dj : G.degree j=9) : (N G i∩N G j).card≠8 :=
    fun e => missing ⟨i,j,di,dj,e⟩
  obtain ⟨six,five⟩ := five_high_types G sat order mass cap bad
  let o : Repeated86.Obs G := Repeated86.Obs.mk sat.prop order mass cap six bad
  obtain ⟨a,b,da,db,close⟩ := SixBlocks86.close_pair G sat.prop order mass cap six bad
  have ab : (N G a∩N G b).card=6 := close.resolve_right (never a b da db)
  let A := H G
  let T := K G a b
  let B := A.filter fun j => N G j≠N G a ∧ N G j≠N G b
  let W := N G a∪N G b
  have bounds := SixBlocks86.residual_counts G sat.prop order mass cap six bad a b da db close
  have ts := bounds.1; change T.card+2=(N G a∩N G b).card at ts
  have t4 : T.card=4 := by omega
  have tally := bounds.2.1
  change (∑ i∈A,r G T i)+_+7=4*T.card at tally
  have size (i) (hi : i∈B) : 3≤r G T i := by
    obtain ⟨ih,ia,ib⟩ := mem_filter.mp hi
    have di := Repeated86.deg G ih
    have row := CloseRows86.residual_high_rows G sat.prop order mass cap six bad a b da db close i ih
    have opts := row.2.2.2.1
    have nz := mt row.2.2.1.mp (not_or.mpr ⟨ia,ib⟩)
    have notOne : r G T i≠1 := by
      intro one
      have eq := row.1
      change r G W i+r G T i=9 at eq
      have eight : r G W i=8 := by omega
      rcases row.2.1 with h|h
      · exact never i a di da ((congrArg Finset.card h).symm.trans eight)
      · exact never i b di db ((congrArg Finset.card h).symm.trans eight)
    change r G T i=0 ∨ r G T i=1 ∨ r G T i=3 ∨ r G T i=4 at opts
    change r G T i≠0 at nz; omega
  have cost := sum_le_sum size
  rw [sum_const,Nat.nsmul_eq_mul] at cost
  have subcost := sum_le_sum_of_subset (f:=r G T) (show B⊆A from filter_subset _ _)
  have b3 : B.card≤3 := by clear * - cost subcost tally t4; omega
  have cover : A.image (N G)⊆insert (N G a) (insert (N G b) (B.image (N G))) := by
    intro n h; obtain ⟨i,ih,rfl⟩ := mem_image.mp h
    by_cases ia : N G i=N G a
    · exact mem_insert.mpr (.inl ia)
    by_cases ib : N G i=N G b
    · exact mem_insert_of_mem (mem_insert.mpr (.inl ib))
    exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨ih,ia,ib⟩)))
  have lo := card_le_card cover
  have fa := card_insert_le (N G a) (insert (N G b) (B.image (N G)))
  have fb := card_insert_le (N G b) (B.image (N G))
  change 5≤(A.image (N G)).card at five
  obtain ⟨U,hu,V',hv,uv⟩ := one_lt_card.mp (show 1<(B.image (N G)).card by omega)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
  have di := Repeated86.deg G (mem_filter.mp hi).1
  have dj := Repeated86.deg G (mem_filter.mp hj).1
  let I := N G i∩T
  let J := N G j∩T
  have e := card_union_add_card_inter I J
  have into := card_le_card (show I∪J⊆T from union_subset inter_subset_right inter_subset_right)
  have si : 3≤I.card := size i hi
  have sj : 3≤J.card := size j hj
  obtain ⟨k,hk⟩ := card_pos.mp (show 0<(I∩J).card by clear * - e into t4 si sj; omega)
  obtain ⟨ki,kt⟩ := mem_inter.mp (mem_inter.mp hk).1
  have kj := (mem_inter.mp (mem_inter.mp hk).2).1
  have dk := (bounds.2.2.2.1 k kt).1
  have highs : N G k∩A⊆B := by
    intro v h
    have kv := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1).symm
    have out := (mem_sdiff.mp kt).2
    exact mem_filter.mpr ⟨(mem_inter.mp h).2,fun eq => out (mem_union_left _ (eq ▸ kv)),fun eq => out (mem_union_right _ (eq ▸ kv))⟩
  let L := N G k\A
  have sum := card_sdiff_add_card_inter (N G k) A
  rw [G.card_neighborFinset_eq_degree,dk] at sum
  have up := card_le_card highs
  have l5 : 5≤L.card := by change 5≤(N G k\A).card; omega
  let Z := N G i∪N G j
  have indep (v) (kv : k∈N G v) : Disjoint (N G v) L :=
    disjoint_left.mpr fun y yv yl => neighbor_independent G sat.prop v k y kv yv ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp yl).1)
  have dis : Disjoint Z L := disjoint_union_left.mpr ⟨indep i ki,indep j kj⟩
  have low : Z∪L⊆Aᶜ := union_subset (union_subset (Repeated86.lows G o di) (Repeated86.lows G o dj))
    (fun _ h => mem_compl.mpr (mem_sdiff.mp h).2)
  have maxZ := card_le_card low
  rw [card_union_of_disjoint dis,card_compl,order,show A.card=6 from six] at maxZ
  have both := card_union_add_card_inter (N G i) (N G j)
  rw [Repeated86.ns G di,Repeated86.ns G dj] at both
  change Z.card+(N G i∩N G j).card=9+9 at both
  have cap8 := TripleClass86.distinct_bound G dj di uv
  change (N G i∩N G j).card≤8 at cap8
  have no7 := CloseRows86.not_seven G sat.prop order mass cap six bad j i dj di
  change (N G i∩N G j).card≠7 at no7
  exact never i j di dj (by clear * - cap8 no7 maxZ l5 both; omega)

#print axioms two_repeated_cut
#print axioms five_high_types
#print axioms eight_overlap_necessary

end Erdos23AdjacentNine.Unique86
