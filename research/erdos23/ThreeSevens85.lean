import TripleTwo85

/-! Exchanges involving equal degree-seven neighbourhoods at 85 edges. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.ThreeSevens85
open private N S F symN sameSize clean_repeats singleton_profile fiberSum from Deficit85
open private Independent mask maximum_family complete_to_independent neighbor_independent equal_of_neighbor_subset from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- If a unique full row meets only one deficient vertex, each endpoint of its
exchange has a unique neighbourhood, even among vertices of the same degree. -/
theorem single_exchange_endpoints_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ i,G.degree i≤8)
    (x a : V) (dx : G.degree x=8) (da : 5≤G.degree a) (low : G.degree a<8)
    (ax : a∈G.neighborFinset x) (clean : ∀ i∈(G.neighborFinset x).erase a,G.degree i=8)
    (unique : ∀ y,G.neighborFinset y=G.neighborFinset x → y=x)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    (∀ y,G.neighborFinset y=G.neighborFinset a → y=a) ∧
    ∃ z,G.Adj a z ∧ G.degree z<8 ∧ G.degree a+G.degree z≤13 ∧
      (∀ y,G.neighborFinset y=G.neighborFinset z → y=z) ∧
      2≤(univ.filter fun v => G.neighborFinset v=insert z ((G.neighborFinset x).erase a)).card := by
  classical
  obtain ⟨z,dz,az,_,small,two⟩ := LowExchange85.deficient_replacement_85 G sat order mass cap x a dx da ax clean unique bad
  obtain ⟨w,wm⟩ := card_pos.mp (Nat.zero_lt_of_lt (show 1<_ from two))
  have row := (mem_filter.mp wm).2
  change N G w=insert z ((N G x).erase a) at row
  have zw : z∈N G w := row.symm ▸ mem_insert_self _ _
  refine ⟨?_,z,az,dz,small,?_,two⟩
  · intro y eq
    change N G y=N G a at eq
    have yx := symN G (show x∈N G y from eq.symm ▸ symN G ax)
    by_contra ne
    have h := clean y (mem_erase.mpr ⟨ne,yx⟩)
    have d := sameSize G eq
    omega
  · intro y eq
    change N G y=N G z at eq
    have yw := symN G (show w∈N G y from eq.symm ▸ symN G zw)
    exact (mem_insert.mp (row ▸ yw)).resolve_right fun rest => by
      have h := clean y rest
      have d := sameSize G eq
      omega

#print axioms single_exchange_endpoints_85

/-- Simultaneously exchanging a whole class of twins inside a singleton
neighbourhood creates at least one more copy than the size of the exchanged class. -/
theorem twin_block_exchange_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ i,G.degree i≤8)
    (x a : V) (dx : G.degree x=8) (unique : ∀ y,G.neighborFinset y=G.neighborFinset x → y=x)
    (P : Finset V) (inc : P⊆G.neighborFinset x) (small : P.card<8)
    (twin : ∀ i∈P,G.neighborFinset i=G.neighborFinset a)
    (full : ∀ q∈G.neighborFinset x\P,G.degree q=8)
    (exterior : ∀ y w,y∉G.neighborFinset x → w∉G.neighborFinset x → y≠w →
      G.neighborFinset y=G.neighborFinset w → G.degree y=8)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let A := G.neighborFinset x
    ∃ E T : Finset V,Disjoint A E ∧ E.card=P.card ∧ P.card+1≤T.card ∧
      (∀ y∈T,G.neighborFinset y=(A\P)∪E) ∧
      (∀ z∈E,G.neighborFinset z∩A=P) := by
  classical
  intro A
  let Q := A\P
  let B := Q.biUnion (N G)
  let F := univ.filter fun v => ∀ q∈Q,v∈N G q
  let E := Aᶜ.filter fun z => Disjoint (N G z) Q
  have aa : A.card=8 := (G.card_neighborFinset_eq_degree _).trans dx
  have qq : Q.card=8-P.card := by rw [show Q.card=_ from card_sdiff_of_subset inc,aa]
  have alpha := (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad).le
  have bound (I : Finset V) (ind : Independent G I) : I.card≤8 :=
    (show G.IsIndepSet I from fun _ ha _ hb _ => ind _ ha _ hb).card_le_indepNum.trans alpha
  have qpos : Q.Nonempty := card_pos.mp (by omega)
  have haj := maximum_family G (N G) Q 8 (fun q m => (G.card_neighborFinset_eq_degree _).trans (full q m))
    (fun j _ u hu v hv => neighbor_independent G sat.prop j u v hu hv) bound qpos
  change 16≤B.card+F.card at haj
  have ia : Independent G A := fun v vm w wm => neighbor_independent G sat.prop x v w vm wm
  have bsub : B⊆Aᶜ := by
    intro v vm; obtain ⟨q,qm,hit⟩ := mem_biUnion.mp vm
    exact mem_compl.mpr fun m => ia q (mem_sdiff.mp qm).1 v m ((G.mem_neighborFinset _ _).mp hit)
  have comp : E=Aᶜ\B := by
    ext v; simp only [E,mem_filter,mem_sdiff,B,mem_biUnion]
    constructor
    · rintro ⟨va,h⟩; exact ⟨va,fun ⟨q,qm,hit⟩ => Finset.disjoint_left.mp h (symN G hit) qm⟩
    · rintro ⟨va,h⟩; exact ⟨va,Finset.disjoint_left.mpr fun q qv qm => h ⟨q,qm,symN G qv⟩⟩
  have bal := card_sdiff_add_card_inter Aᶜ B
  rw [←comp,inter_eq_right.mpr bsub,card_compl,aa,order] at bal
  have fbig : 2+E.card≤F.card := by omega
  have extOff (z) (zm : z∈E) : z∉A := mem_compl.mp (mem_filter.mp zm).1

  change ∀ i∈P,N G i=N G a at twin
  have eqAdj (z i) (ip : i∈P) : i∈N G z ↔ a∈N G z :=
    ⟨fun m => symN G (show z∈N G a from twin i ip ▸ symN G m),
     fun m => symN G (show z∈N G i from (twin i ip).symm ▸ symN G m)⟩
  have hit (z) (zm : z∈E) : a∈N G z := by
    by_contra no
    have none (v) (vm : v∈A) : ¬G.Adj z v := by
      intro e
      have h := (G.mem_neighborFinset _ _).mpr e
      by_cases vp : v∈P
      · exact no ((eqAdj z v vp).mp h)
      · exact Finset.disjoint_left.mp (mem_filter.mp zm).2 h (mem_sdiff.mpr ⟨vm,vp⟩)
    have ind : Independent G (insert z A) := by
      intro v vm w wm; rcases mem_insert.mp vm with rfl|vA <;> rcases mem_insert.mp wm with rfl|wA
      · exact G.loopless.irrefl _
      · exact none _ wA
      · exact fun e => none _ vA e.symm
      · exact ia _ vA _ wA
    have max := bound _ ind; rw [card_insert_of_notMem (extOff _ zm),aa] at max; omega
  have dis : Disjoint Q E := Finset.disjoint_left.mpr fun z zq ze => extOff _ ze (mem_sdiff.mp zq).1
  have ind : Independent G (Q∪E) := by
    intro v vm w wm; rcases mem_union.mp vm with vq|ve <;> rcases mem_union.mp wm with wq|we
    · exact ia _ (mem_sdiff.mp vq).1 _ (mem_sdiff.mp wq).1
    · exact fun h => Finset.disjoint_left.mp (mem_filter.mp we).2 ((G.mem_neighborFinset _ _).mpr h.symm) vq
    · exact fun h => Finset.disjoint_left.mp (mem_filter.mp ve).2 ((G.mem_neighborFinset _ _).mpr h) wq
    · exact neighbor_independent G sat.prop a v w (symN G (hit v ve)) (symN G (hit w we))
  have im (y) (ym : y∈F) (q) (qm : q∈Q) : q∈N G y := symN G ((mem_filter.mp ym).2 q qm)
  have outside (y) (ym : y∈F) : y∉A := by
    obtain ⟨q,qm⟩ := qpos; exact fun m => ia y m q (mem_sdiff.mp qm).1 ((G.mem_neighborFinset _ _).mp (im y ym q qm))
  have forced (y) (ym : y∈F) (yn : y≠x) : N G y=Q∪E := by
    have ex (z) (zy : z∈N G y) (za : z∉A) : z∈E := mem_filter.mpr ⟨mem_compl.mpr za,
      Finset.disjoint_left.mpr fun q qz qm => neighbor_independent G sat.prop y z q zy (im y ym q qm) ((G.mem_neighborFinset _ _).mp qz)⟩
    obtain ⟨z,zy,za⟩ := not_subset.mp (show ¬N G y⊆A from fun h => yn (unique y (equal_of_neighbor_subset G sat h)))
    have ze := ex z zy za
    apply complete_to_independent G sat ind
    · obtain ⟨q,qm⟩ := qpos
      exact fun m => ind y m q (mem_union_left _ qm) ((G.mem_neighborFinset _ _).mp (im y ym q qm))
    · intro w wy; by_cases wa : w∈A
      · apply mem_union_left; apply mem_sdiff.mpr; refine ⟨wa,?_⟩

        intro wp
        exact neighbor_independent G sat.prop y z w zy wy ((G.mem_neighborFinset _ _).mp ((eqAdj z w wp).mpr (hit z ze)))
      · exact mem_union_right _ (ex w wy wa)
  have xf : x∈F := mem_filter.mpr ⟨mem_univ _,fun q qm => symN G (mem_sdiff.mp qm).1⟩
  let T := F.erase x
  have alt (y) (ym : y∈T) := forced y (mem_of_mem_erase ym) (ne_of_mem_erase ym)
  have enough : E.card+1≤T.card := by
    rw [show T=F.erase x from rfl,card_erase_of_mem xf]; omega
  obtain ⟨y,ym⟩ := card_pos.mp (show 0<T.card by omega)
  have non : E.Nonempty := by
    obtain ⟨z,zy,za⟩ := not_subset.mp (show ¬N G y⊆A from fun sub =>
      ne_of_mem_erase ym (unique y (equal_of_neighbor_subset G sat sub)))
    exact ⟨z,(mem_union.mp (alt y ym ▸ zy)).resolve_left (fun q => za (mem_sdiff.mp q).1)⟩
  have pos := card_pos.mpr non
  obtain ⟨w,wm,wy⟩ := Finset.exists_mem_ne (s:=T) (by omega) y
  have dy := exterior y w (outside y (mem_of_mem_erase ym)) (outside w (mem_of_mem_erase wm)) wy.symm ((alt y ym).trans (alt w wm).symm)
  have card := congrArg Finset.card (alt y ym)
  rw [G.card_neighborFinset_eq_degree,dy,card_union_of_disjoint dis,qq] at card
  refine ⟨E,T,Finset.disjoint_left.mpr (fun _ za ze => extOff _ ze za),by omega,by omega,alt,?_⟩
  intro z zm
  apply Subset.antisymm
  · intro i m
    by_contra off
    exact Finset.disjoint_left.mp (mem_filter.mp zm).2 (mem_inter.mp m).1 (mem_sdiff.mpr ⟨(mem_inter.mp m).2,off⟩)
  · intro i ip; exact mem_inter.mpr ⟨(eqAdj z i ip).mpr (hit z zm),inc ip⟩

#print axioms twin_block_exchange_85

private theorem multiplicity_budget (order : Fintype.card V=22) (types : 14≤(univ.image (N G)).card)
    (L : Finset (Finset V)) (many : ∀ Y∈L,2≤(F G Y).card) :
    6+(∑ Y∈L,((F G Y).card-2))≤(S G).card := by
  classical
  let O := (S G)ᶜ
  let J := O.image (N G)
  let f (Y : Finset V) := (O.filter fun v => N G v=Y).card
  have two (Y) (hy : Y∈J) : 2≤f Y := by
    obtain ⟨x,xo,rfl⟩ := mem_image.mp hy
    have other : ∃ y,N G y=N G x ∧ y≠x := by
      by_contra! neg
      exact mem_compl.mp xo (mem_filter.mpr ⟨mem_univ _,neg⟩)
    obtain ⟨y,e,ne⟩ := other
    have yo : y∈O := mem_compl.mpr fun ys => ne ((mem_filter.mp ys).2 x e.symm).symm
    have sub : ({y,x}:Finset V)⊆O.filter fun i => N G i=N G x := insert_subset
      (mem_filter.mpr ⟨yo,e⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨xo,rfl⟩))
    exact (card_pair ne) ▸ card_le_card sub
  have count := fiberSum G O
  change (∑ Y∈J,f Y)=O.card at count
  have w := sum_congr (s₁:=J) rfl (fun y m => Nat.sub_add_cancel (two y m))
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,count] at w
  have cover : (S G).image (N G)∪J=univ.image (N G) := by rw [←image_union,show S G∪O=univ from union_compl _]
  have size := card_union_le ((S G).image (N G)) J
  rw [cover] at size
  have sz := card_image_le (s:=S G) (f:=N G)
  have out : O.card+(S G).card=22 := by change (S G)ᶜ.card+_=22; rw [card_compl,order]; have h := card_le_univ (S G); rw [order] at h; omega
  have allout (Y) (ym : Y∈L) : F G Y⊆O := by
    intro x xm
    apply mem_compl.mpr
    intro xs
    have one := card_le_card (show F G Y⊆{x} from fun y hy => mem_singleton.mpr
      ((mem_filter.mp xs).2 y ((mem_filter.mp hy).2.trans (mem_filter.mp xm).2.symm)))
    have n := many Y ym; rw [card_singleton] at one; omega
  have lj : L⊆J := by
    intro Y ym; obtain ⟨x,xm⟩ := card_pos.mp (show 0<(F G Y).card by have := many Y ym; omega)
    exact mem_image.mpr ⟨x,allout Y ym xm,(mem_filter.mp xm).2⟩
  have eq (Y) (ym : Y∈L) : f Y=(F G Y).card := congrArg Finset.card (Subset.antisymm
    (fun x h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩)
    (fun x h => mem_filter.mpr ⟨allout Y ym h,(mem_filter.mp h).2⟩))
  have le := sum_le_sum_of_subset_of_nonneg (f:=fun Y => f Y-2) lj (fun _ _ _ => Nat.zero_le _)
  rw [sum_congr rfl (fun Y ym => congrArg (fun k => k-2) (eq Y ym))] at le
  omega

/-- If all three sevens have the same open neighbourhood, the seventeen-edge cut exists. -/
theorem three_equal_sevens_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ i,G.degree i≤8)
    (types : 14≤(univ.image (fun i => G.neighborFinset i)).card)
    (p a : V) (dp : G.degree p=5) (da : G.degree a=7)
    (P : Finset V) (pc : P.card=3)
    (twin : ∀ v∈P,G.neighborFinset v=G.neighborFinset a)
    (full : ∀ v,v≠p → v∉P → G.degree v=8) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  change ∀ v∈P,N G v=N G a at twin
  let C := N G a
  have cc : C.card=7 := (G.card_neighborFinset_eq_degree _).trans da
  have copies := card_le_card (show P⊆F G C from fun i im => mem_filter.mpr ⟨mem_univ _,twin i im⟩)
  rw [pc] at copies
  have notsingle (v) (vp : v∈P) : v∉S G := by
    intro vs
    obtain ⟨w,wp,ne⟩ := Finset.exists_mem_ne (s:=P) (by omega) v
    exact ne ((mem_filter.mp vs).2 w ((twin w wp).trans (twin v vp).symm))
  have seven := multiplicity_budget G order types {C} (by intro y ym; rw [mem_singleton.mp ym]; omega)
  rw [sum_singleton] at seven
  have alpha := (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad).le
  have inC (x) (xs : x∈S G) (xp : x≠p) : x∈C := by
    by_contra off
    have dx := full x xp (fun h => notsingle x h xs)
    have misses (i) (im : i∈N G x) : i∉P := fun ip => off (show x∈N G a from twin i ip ▸ symN G im)
    by_cases px : p∈N G x
    · have clean (i) (im : i∈(N G x).erase p) := full i (ne_of_mem_erase im) (misses i (mem_of_mem_erase im))
      obtain ⟨_,z,pz,zlow,_,unique,_⟩ := single_exchange_endpoints_85 G sat order mass cap x p dx dp.ge (by omega) px clean (mem_filter.mp xs).2 bad
      have zp : z∈P := by by_contra h; have d := full z pz.ne.symm h; omega
      exact notsingle z zp (mem_filter.mpr ⟨mem_univ _,unique⟩)
    · exact clean_repeats G sat.prop order cap alpha x dx
        (fun i im => full i (fun e => px (e ▸ im)) (misses i im)) xs
  have bound := card_le_card (show S G⊆insert p C from fun x xs => by
    by_cases e : x=p
    · exact mem_insert.mpr (.inl e)
    · exact mem_insert_of_mem (inC x xs e))
  have ub := card_insert_le p C
  have out : ∃ x∈S G,x∉insert p (N G p) := by
    by_contra! h
    have u := card_le_card (show S G⊆insert p (N G p) from h)
    have n := card_insert_le p (N G p)
    rw [G.card_neighborFinset_eq_degree,dp] at n; omega
  obtain ⟨x,xs,off⟩ := out
  have xp : x≠p := fun e => off (mem_insert.mpr (.inl e))
  have xp' : x∉N G p := fun m => off (mem_insert_of_mem m)
  have dx := full x xp (fun h => notsingle x h xs)
  have xc := inC x xs xp
  have inc : P⊆N G x := fun i ip => symN G (show x∈N G i from (twin i ip).symm ▸ (show x∈N G a from xc))
  have rowfull (q) (qm : q∈N G x\P) := full q (fun e => xp' (show x∈N G p from e ▸ symN G (mem_sdiff.mp qm).1)) (mem_sdiff.mp qm).2
  have outside (y w) (yo : y∉N G x) (wo : w∉N G x) (ne : y≠w) (eq : N G y=N G w) : G.degree y=8 := by
    by_cases yp : y=p
    · have wp : w≠p := fun e => ne (yp.trans e.symm)
      have dw := full w wp (fun h => wo (inc h))
      exact (sameSize G eq).trans dw
    · exact full y yp (fun h => yo (inc h))
  obtain ⟨E,T,sep,ec,tc,alt,_⟩ := twin_block_exchange_85 G sat order mass cap x a dx (mem_filter.mp xs).2 P inc (by omega) twin rowfull outside bad
  let Y := (N G x\P)∪E
  have large := card_le_card (show T⊆F G Y from fun i im => mem_filter.mpr ⟨mem_univ _,alt i im⟩)
  have cy : C≠Y := by
    have dis := sep.mono_left (show N G x\P⊆N G x from sdiff_subset)
    have yc : Y.card=8 := by
      rw [show Y=(N G x\P)∪E from rfl,card_union_of_disjoint dis,card_sdiff_of_subset inc,G.card_neighborFinset_eq_degree,dx,ec,pc]
    intro e; rw [e] at cc; omega
  have budget := multiplicity_budget G order types {C,Y} (by
    intro q qm; rcases mem_insert.mp qm with e|m
    · rw [e]; omega
    · rw [mem_singleton.mp m]; omega)
  rw [sum_pair cy] at budget
  omega

#print axioms three_equal_sevens_cut_85

open private two_exterior from Singleton85

omit [Fintype V] in
private theorem common_of_nonedge (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    {p q : V} (ne : p≠q) (no : ¬G.Adj p q) : ∃ t,G.Adj p t ∧ G.Adj q t := by
  classical
  obtain ⟨C,ip,iq,cx,cy⟩ := exists_of_maximal_cliqueFree_not_adj (n:=2) sat ne no
  have one : C.card=1 := by have size := cx.2; rw [card_insert_of_notMem ip] at size; omega
  obtain ⟨t,rfl⟩ := card_eq_one.mp one
  exact ⟨t,cx.1 (by simp) (by simp) (by simpa using ip),cy.1 (by simp) (by simp) (by simpa using iq)⟩



/-- An isolated contact with the two equal seven-rows fixes the root row from
the neighbours of the five. This description is independent of the choice of root. -/
private theorem pair_data (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ i,G.degree i≤8)
    (p a c : V) (dp : G.degree p=5) (da : G.degree a=7) (dc : G.degree c=7)
    (P : Finset V) (pc : P.card=2) (ap : a∈P) (twin : ∀ v∈P,N G v=N G a)
    (full : ∀ v,v≠p → v≠c → v∉P → G.degree v=8)
    (x : V) (dx : G.degree x=8) (unique : ∀ y,N G y=N G x → y=x)
    (inc : P⊆N G x) (px : p∉N G x) (cx : c∉N G x)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let T := N G p\P
    P⊆N G p ∧ T.card=3 ∧
    (∀ v∈T,G.degree v=8 ∧ N G x=(N G v\N G a)∪P ∧ N G v⊆N G x∪N G a) ∧
    (∀ i∈T,∀ j∈T,N G i=N G j) := by
  classical
  intro T
  let A := N G x
  let C := N G a
  have ac : A.card=8 := (G.card_neighborFinset_eq_degree _).trans dx
  change P⊆A at inc
  have rowfull (q) (qm : q∈A\P) := full q (fun e => px (e ▸ (mem_sdiff.mp qm).1)) (fun e => cx (e ▸ (mem_sdiff.mp qm).1)) (mem_sdiff.mp qm).2
  have exterior (y w) (yo : y∉A) (wo : w∉A) (ne : y≠w) (same : N G y=N G w) : G.degree y=8 := by
    have d := sameSize G same
    have hi (i) (im : i∉A) : i=p ∨ i=c ∨ G.degree i=8 := by
      by_cases ep : i=p
      · exact .inl ep
      by_cases ec : i=c
      · exact .inr (.inl ec)
      exact .inr (.inr (full i ep ec (fun h => im (inc h))))
    rcases hi y yo with ep|ep|h <;> rcases hi w wo with ew|ew|h' <;> first
      | exact h | exact d.trans h' | exact (ne (ep.trans ew.symm)).elim | (rw [ep,ew] at d; omega)
  obtain ⟨E,H,ae,ec,hc,rows,inside⟩ := twin_block_exchange_85 G sat order mass cap x a dx unique P inc (by omega) twin rowfull exterior bad
  change Disjoint A E at ae
  change ∀ y∈H,N G y=(A\P)∪E at rows
  change ∀ z∈E,N G z∩A=P at inside
  obtain ⟨u,v,uv,ee⟩ := card_eq_two.mp (ec.trans pc)
  have um : u∈E := ee.symm ▸ mem_insert_self _ _
  have vm : v∈E := ee.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have sevens (i) (ip : i∈P) : G.degree i=7 := (sameSize G (twin i ip)).trans da
  have light : (∑ i∈A,G.degree i)=62 := by
    rw [←sdiff_union_of_subset inc,sum_union (show Disjoint (A\P) P from sdiff_disjoint),
      sum_congr rfl rowfull,sum_congr rfl sevens,sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,
      card_sdiff_of_subset inc,ac,pc]
  have away (z) (zm : z∈E) : z∉A := fun h => Finset.disjoint_left.mp ae h zm
  have ia : Independent G A := fun i im j jm => neighbor_independent G sat.prop x i j im jm
  have pe : p∈E := by
    by_contra no
    have high (z) (zm : z∈E) : 7≤G.degree z := by
      by_cases eq : z=c
      · rw [eq,dc]
      · rw [full z (fun ep => no (ep ▸ zm)) eq (fun ip => away z zm (inc ip))]; decide
    exact bad (two_exterior G sat.prop mass A P ia light.ge pc.le uv (away u um) (away v vm) (high u um) (high v vm)
      (by rw [inside u um]) (by rw [inside v vm]))
  have pn : P⊆N G p := fun _ ip => (mem_inter.mp ((inside p pe).symm ▸ ip)).1
  have he : H⊆T := by
    intro y ym
    have n : p∈N G y := (rows y ym).symm ▸ mem_union_right _ pe
    have ya : y∉P := by
      intro yp
      have nc := congrArg Finset.card (rows y ym)
      rw [G.card_neighborFinset_eq_degree,sevens y yp,card_union_of_disjoint (ae.mono_left sdiff_subset),
        card_sdiff_of_subset inc,ac,ec,pc] at nc
      omega
    exact mem_sdiff.mpr ⟨symN G n,ya⟩
  have tc : T.card=3 := by rw [show T.card=_ from card_sdiff_of_subset pn,G.card_neighborFinset_eq_degree,dp,pc]
  have eqHT : H=T := eq_of_subset_of_card_le he (by omega)
  have eC : E⊆C := fun z zm => symN G (mem_inter.mp ((inside z zm).symm ▸ ap)).1
  have aC : Disjoint A C := Finset.disjoint_left.mpr fun i im ic => ia a (inc ap) i im ((G.mem_neighborFinset _ _).mp ic)
  refine ⟨pn,tc,?_,?_⟩
  · intro y ym
    have r := rows y (eqHT.symm ▸ ym)
    have n := congrArg Finset.card r
    rw [G.card_neighborFinset_eq_degree,card_union_of_disjoint (ae.mono_left sdiff_subset),card_sdiff_of_subset inc,ac,ec,pc] at n
    have recover : N G y\C=A\P := by
      rw [r]
      apply Subset.antisymm
      · intro i m
        exact (mem_union.mp (mem_sdiff.mp m).1).resolve_right (fun ie => (mem_sdiff.mp m).2 (eC ie))
      · intro i ip; exact mem_sdiff.mpr ⟨mem_union_left _ ip,fun ic => Finset.disjoint_left.mp aC (mem_sdiff.mp ip).1 ic⟩
    exact ⟨by omega,by change A=(N G y\C)∪P; rw [recover,sdiff_union_of_subset inc],
      r.symm ▸ union_subset_union sdiff_subset eC⟩
  · intro i im j jm
    exact (rows i (eqHT.symm ▸ im)).trans (rows j (eqHT.symm ▸ jm)).symm

/-- A full singleton seeing the equal pair of sevens, but neither the five nor
the third seven, already forces the required cut. -/
theorem equal_pair_contact_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ i,G.degree i≤8)
    (types : 14≤(univ.image (fun i => G.neighborFinset i)).card)
    (p a c : V) (dp : G.degree p=5) (da : G.degree a=7) (dc : G.degree c=7)
    (P : Finset V) (pc : P.card=2) (ap : a∈P) (cp : c∉P)
    (twin : ∀ v∈P,G.neighborFinset v=G.neighborFinset a)
    (full : ∀ v,v≠p → v≠c → v∉P → G.degree v=8)
    (x : V) (dx : G.degree x=8) (unique : ∀ y,G.neighborFinset y=G.neighborFinset x → y=x)
    (inc : P⊆G.neighborFinset x) (px : p∉G.neighborFinset x) (cx : c∉G.neighborFinset x) :
    ∃ f : V → Bool,lossOn G univ f≤34 := by
  classical
  by_contra bad
  change ∀ v∈P,N G v=N G a at twin
  let C := N G a
  let T := N G p\P
  obtain ⟨pn,tc,frame,tw⟩ := pair_data G sat order mass cap p a c dp da dc P pc ap twin full x dx unique inc px cx bad
  change T.card=3 at tc
  change ∀ v∈T,G.degree v=8 ∧ N G x=(N G v\C)∪P ∧ N G v⊆N G x∪C at frame
  change ∀ i∈T,∀ j∈T,N G i=N G j at tw
  have union : P∪T=N G p := union_sdiff_of_subset pn
  have pcl : ¬G.Adj p c := by
    intro e
    have ct : c∈T := mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr e,cp⟩
    have := (frame c ct).1; omega
  have cC : c∈C := by
    obtain ⟨w,pw,cw⟩ := common_of_nonedge G sat (show p≠c by rintro rfl; omega) pcl
    have wm : w∈P∪T := union.symm ▸ (G.mem_neighborFinset p w).mpr pw
    rcases mem_union.mp wm with wp|wt
    · exact (show c∈N G a from twin w wp ▸ (G.mem_neighborFinset w c).mpr cw.symm)
    · exact (mem_union.mp ((frame w wt).2.2 ((G.mem_neighborFinset w c).mpr cw.symm))).resolve_left cx
  have ns (L : Finset V) (many : 1<L.card) (same : ∀ i∈L,∀ j∈L,N G i=N G j) (i) (im : i∈L) : i∉S G := by
    obtain ⟨j,jm,ne⟩ := Finset.exists_mem_ne many i
    exact fun is' => ne ((mem_filter.mp is').2 j (same j jm i im))
  have noP := ns P (by omega) (fun i im j jm => (twin i im).trans (twin j jm).symm)
  have noT := ns T (by omega) tw
  have notp (y) (ys : y∈S G) : p∉N G y := by
    intro py
    exact (mem_union.mp (union.symm ▸ symN G py)).elim (fun m => noP y m ys) (fun m => noT y m ys)
  have alpha := (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad).le
  obtain ⟨w,wt⟩ := card_pos.mp (show 0<T.card by omega)
  have only (y) (ys : y∈S G) (yp : y≠p) (yc : y≠c) : y=x := by
    have dy := full y yp yc (fun h => noP y h ys)
    have uniq := (mem_filter.mp ys).2
    have yC : y∈C := by
      by_contra off
      have misses (i) (im : i∈N G y) : i∉P := fun ip => off (show y∈N G a from twin i ip ▸ symN G im)
      by_cases cy : c∈N G y
      · have clean (i) (im : i∈(N G y).erase c) := full i (fun e => notp y ys (e ▸ mem_of_mem_erase im)) (ne_of_mem_erase im) (misses i (mem_of_mem_erase im))
        obtain ⟨z,cz,_,sum,_⟩ := Deficit85.exchange_obstruction_85 G sat order mass cap dy cy clean uniq bad
        have zp : z=p := by
          by_contra diff
          by_cases zc : z=c
          · rw [zc,dc] at sum; omega
          by_cases iz : z∈P
          · have d := (sameSize G (twin z iz)).trans da; omega
          have := full z diff zc iz; omega
        exact pcl (zp ▸ cz.symm)
      · exact clean_repeats G sat.prop order cap alpha y dy
          (fun i im => full i (fun e => notp y ys (e ▸ im)) (fun e => cy (e ▸ im)) (misses i im)) ys
    have yc' : c∉N G y := fun m => neighbor_independent G sat.prop a y c yC cC ((G.mem_neighborFinset _ _).mp m)
    have py : P⊆N G y := fun i ip => symN G (show y∈N G i from (twin i ip).symm ▸ (show y∈N G a from yC))
    obtain ⟨_,_,frame',_⟩ := pair_data G sat order mass cap p a c dp da dc P pc ap twin full y dy uniq py (notp y ys) yc' bad
    exact unique y ((frame' w wt).2.1.trans (frame w wt).2.1.symm)
  have bound := card_le_card (show S G⊆{p,c,x} from fun y ys => by
    by_cases ep : y=p
    · simp [ep]
    by_cases ec : y=c
    · simp [ec]
    · simp [only y ys ep ec])
  have enough := (singleton_profile G order types).1
  have b1 := card_insert_le p ({c,x}:Finset V)
  have b2 := card_insert_le c ({x}:Finset V)
  rw [card_singleton] at b2
  omega

#print axioms equal_pair_contact_cut_85

/-- With just two equal sevens, the five and the remaining seven meet every
singleton of degree eight in a putative obstruction. If those two are
nonadjacent, each such singleton sees at least two deficient vertices. -/
theorem pair_cover_5777_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ i,G.degree i≤8)
    (types : 14≤(univ.image (fun i => G.neighborFinset i)).card)
    (p a c : V) (dp : G.degree p=5) (da : G.degree a=7) (dc : G.degree c=7)
    (P : Finset V) (pc : P.card=2) (ap : a∈P) (cp : c∉P)
    (twin : ∀ v∈P,G.neighborFinset v=G.neighborFinset a)
    (full : ∀ v,v≠p → v≠c → v∉P → G.degree v=8)
    (bad : ¬∃ f : V → Bool,lossOn G univ f≤34) (x : V) (dx : G.degree x=8)
    (unique : ∀ y,G.neighborFinset y=G.neighborFinset x → y=x) :
    (p∈G.neighborFinset x ∨ c∈G.neighborFinset x) ∧
      (¬G.Adj p c → 2≤(G.neighborFinset x∩insert p (insert c P)).card) := by
  classical
  change ∀ i∈P,N G i=N G a at twin
  have group (i) (ip : i∈P) (ix : i∈N G x) : P⊆N G x := fun j jp =>
    symN G (show x∈N G j from ((twin i ip).trans (twin j jp).symm) ▸ symN G ix)
  have alpha := (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad).le
  have covered : p∈N G x ∨ c∈N G x := by
    by_contra! h
    by_cases hit : ∃ i∈P,i∈N G x
    · obtain ⟨i,ip,ix⟩ := hit
      exact bad (equal_pair_contact_cut_85 G sat order mass cap types p a c dp da dc P pc ap cp twin full x dx unique (group i ip ix) h.1 h.2)
    · exact clean_repeats G sat.prop order cap alpha x dx
        (fun i im => full i (fun e => h.1 (e ▸ im)) (fun e => h.2 (e ▸ im)) (fun ip => hit ⟨i,ip,im⟩)) (mem_filter.mpr ⟨mem_univ _,unique⟩)
  refine ⟨covered,?_⟩
  intro no
  let L := insert p (insert c P)
  let H := N G x∩L
  have outside (i) (off : i∉L) : G.degree i=8 := by
    simp only [L,mem_insert,not_or] at off; exact full i off.1 off.2.1 off.2.2
  have non : H.Nonempty := covered.elim (fun px => ⟨p,mem_inter.mpr ⟨px,mem_insert_self _ _⟩⟩)
    (fun cx => ⟨c,mem_inter.mpr ⟨cx,mem_insert_of_mem (mem_insert_self _ _)⟩⟩)
  change 2≤H.card
  by_contra! upper
  obtain ⟨j,row⟩ := card_eq_one.mp (show H.card=1 by have := card_pos.mpr non; omega)
  have jm : j∈H := row.symm ▸ mem_singleton_self j
  have jc : j=p ∨ j=c := covered.elim
    (fun m => .inl (mem_singleton.mp (row ▸ (show p∈H from mem_inter.mpr ⟨m,mem_insert_self _ _⟩))).symm)
    (fun m => .inr (mem_singleton.mp (row ▸ (show c∈H from mem_inter.mpr ⟨m,mem_insert_of_mem (mem_insert_self _ _)⟩))).symm)
  have clean (i) (im : i∈(N G x).erase j) := outside i (fun il =>
    ne_of_mem_erase im (mem_singleton.mp (row ▸ (show i∈H from mem_inter.mpr ⟨mem_of_mem_erase im,il⟩))))
  have dj : G.degree j=5 ∨ G.degree j=7 := jc.elim (fun h => .inl (h ▸ dp)) (fun h => .inr (h ▸ dc))
  obtain ⟨_,z,jz,low,small,zsing,_⟩ := single_exchange_endpoints_85 G sat order mass cap x j dx (by omega) (by omega) (mem_inter.mp jm).1 clean unique bad
  have off : z∉P := by
    intro zp
    obtain ⟨w,wp,ne⟩ := Finset.exists_mem_ne (s:=P) (by omega) z
    exact ne (zsing w ((twin w wp).trans (twin z zp).symm))
  have zp : z=p ∨ z=c := by
    by_contra! h; have := full z h.1 h.2 off; omega
  rcases jc with rfl|rfl <;> rcases zp with rfl|rfl <;> first
    | exact G.loopless.irrefl _ jz | exact no jz | exact no jz.symm

#print axioms pair_cover_5777_85


open private exchange_slots from LowExchange85
open private no_proper_containment from Deficit85

/-- In the equal-pair branch some degree-eight singleton sees the twin pair
together with at least one of the other two deficient vertices. -/
theorem triple_contact_at_equal_pair_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ i,G.degree i≤8)
    (types : 14≤(univ.image (fun i => G.neighborFinset i)).card)
    (p a c : V) (dp : G.degree p=5) (da : G.degree a=7) (dc : G.degree c=7)
    (P : Finset V) (pc : P.card=2) (ap : a∈P) (cp : c∉P)
    (twin : ∀ v∈P,G.neighborFinset v=G.neighborFinset a)
    (full : ∀ v,v≠p → v≠c → v∉P → G.degree v=8)
    (bad : ¬∃ f : V → Bool,lossOn G univ f≤34) :
    ∃ x,G.degree x=8 ∧ (∀ y,G.neighborFinset y=G.neighborFinset x → y=x) ∧
      P⊆G.neighborFinset x ∧ (p∈G.neighborFinset x ∨ c∈G.neighborFinset x) := by
  classical
  change ∀ i∈P,N G i=N G a at twin
  have ne : p≠c := by rintro rfl; omega
  have dP (i) (im : i∈P) : G.degree i=7 := (sameSize G (twin i im)).trans da
  have noP (i) (im : i∈P) : i∉S G := by
    obtain ⟨j,jm,ji⟩ := Finset.exists_mem_ne (s:=P) (by omega) i
    exact fun is' => ji ((mem_filter.mp is').2 j ((twin j jm).trans (twin i im).symm))
  have diff : N G c≠N G a := by
    intro eq
    apply bad (three_equal_sevens_cut_85 G sat order mass cap types p a dp da (insert c P) (by rw [card_insert_of_notMem cp,pc]) ?_ ?_)
    · intro i m
      exact (mem_insert.mp m).elim (fun e => e ▸ eq) (twin i)
    · intro i ip m; exact full i ip (fun e => m (mem_insert.mpr (.inl e))) (fun ii => m (mem_insert_of_mem ii))
  have ps : p∈S G := by
    apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩; intro i same
    have d := sameSize G same
    by_contra ip
    by_cases ic : i=c
    · rw [ic,dc,dp] at d; omega
    by_cases ii : i∈P
    · have := dP i ii; omega
    have := full i ip ic ii; omega
  have cs : c∈S G := by
    apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩; intro i same
    have d := sameSize G same
    by_contra ic
    by_cases ip : i=p
    · rw [ip,dp,dc] at d; omega
    by_cases ii : i∈P
    · exact diff (same.symm.trans (twin i ii))
    have := full i ip ic ii; omega
  let U := S G\{p,c}
  have pcs : ({p,c}:Finset V)⊆S G := insert_subset ps (singleton_subset_iff.mpr cs)
  have sizes := card_sdiff_add_card_eq_card pcs
  change U.card+({p,c}:Finset V).card=(S G).card at sizes
  rw [card_pair ne] at sizes
  obtain ⟨six,even⟩ := singleton_profile G order types
  have dy (i) (im : i∈U) : G.degree i=8 := full i
    (fun e => (mem_sdiff.mp im).2 (mem_insert.mpr (.inl e)))
    (fun e => (mem_sdiff.mp im).2 (mem_insert_of_mem (mem_singleton.mpr e)))
    (fun ii => noP i ii (mem_sdiff.mp im).1)
  have cov (i) (im : i∈U) := pair_cover_5777_85 G sat order mass cap types p a c dp da dc P pc ap cp twin full bad i (dy i im) (mem_filter.mp (mem_sdiff.mp im).1).2
  by_contra absent
  have avoid (x) (xm : x∈U) (j) (jp : j∈P) : j∉N G x := by
    intro jx
    have hit : P⊆N G x := fun k kp => symN G (show x∈N G k from ((twin j jp).trans (twin k kp).symm) ▸ symN G jx)
    exact absent ⟨x,dy x xm,(mem_filter.mp (mem_sdiff.mp xm).1).2,hit,(cov x xm).1⟩
  by_cases adj : G.Adj p c
  · have count (u v : V) (labels : (u=p ∧ v=c) ∨ (u=c ∧ v=p)) (edge : G.Adj u v) :
        2*(U∩N G u).card+(U∩N G v).card+1≤G.degree v := by
      have us : u∈S G := labels.elim (fun h => h.1 ▸ ps) (fun h => h.1 ▸ cs)
      have um : u∈({p,c}:Finset V) := by rcases labels with h|h <;> simp [h.1]
      apply exchange_slots G _ _ u v edge us (fun m => (mem_sdiff.mp (mem_inter.mp m).1).2 um)
        (fun _ m => (mem_sdiff.mp (mem_inter.mp m).1).1) inter_subset_right
      · intro x xm
        have ux := symN G (mem_inter.mp xm).2
        exact ⟨(mem_sdiff.mp (mem_inter.mp xm).1).1,ux,fun vx => neighbor_independent G sat.prop x u v ux vx edge⟩
      · intro x xm
        have xu := (mem_inter.mp xm).1
        have ux := symN G (mem_inter.mp xm).2
        have vx : v∉N G x := fun h => neighbor_independent G sat.prop x u v ux h edge
        have clean (i) (im : i∈(N G x).erase u) : G.degree i=8 := by
          have missv : i≠v := fun e => vx (e ▸ mem_of_mem_erase im)
          have missu := ne_of_mem_erase im
          have off : i∉P := fun ii => avoid x xu i ii (mem_of_mem_erase im)
          rcases labels with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
          · exact full i missu missv off
          · exact full i missv missu off
        have du : G.degree u=5 ∨ G.degree u=7 := labels.elim (fun h => .inl (h.1 ▸ dp)) (fun h => .inr (h.1 ▸ dc))
        obtain ⟨_,z,uz,low,_,zs,tw⟩ := single_exchange_endpoints_85 G sat order mass cap x u (dy x xu) (by omega) (by omega) ux clean (mem_filter.mp (mem_sdiff.mp xu).1).2 bad
        have off : z∉P := fun zp => noP z zp (mem_filter.mpr ⟨mem_univ _,zs⟩)
        have eq : z=v := by
          by_contra no
          have hi : G.degree z=8 := by
            rcases labels with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
            · exact full z uz.ne.symm no off
            · exact full z no uz.ne.symm off
          omega
        exact eq ▸ tw
    have first := count p c (.inl ⟨rfl,rfl⟩) adj
    have last := count c p (.inr ⟨rfl,rfl⟩) adj.symm
    have cover : (U∩N G p)∪(U∩N G c)=U := Subset.antisymm (union_subset inter_subset_left inter_subset_left)
      (fun i im => ((cov i im).1).elim (fun h => mem_union_left _ (mem_inter.mpr ⟨im,symN G h⟩))
        (fun h => mem_union_right _ (mem_inter.mpr ⟨im,symN G h⟩)))
    have ub := card_union_le (U∩N G p) (U∩N G c)
    rw [cover] at ub; omega
  · have both (x) (xm : x∈U) : x∈N G p ∧ x∈N G c := by
      let D := N G x∩insert p (insert c P)
      have two : 2≤D.card := (cov x xm).2 adj
      have sub : D⊆{p,c} := by
        intro i im
        rcases mem_insert.mp (mem_inter.mp im).2 with ep|rest
        · exact mem_insert.mpr (.inl ep)
        rcases mem_insert.mp rest with ec|ip
        · exact mem_insert_of_mem (mem_singleton.mpr ec)
        · exact (avoid x xm i ip (mem_inter.mp im).1).elim
      have eq := eq_of_subset_of_card_le sub (by rw [card_pair ne]; omega)
      exact ⟨symN G (mem_inter.mp (show p∈D from eq.symm ▸ mem_insert_self _ _)).1,
        symN G (mem_inter.mp (show c∈D from eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1⟩
    have up : U⊆N G p := fun x m => (both x m).1
    have small : U.card<5 := by
      by_contra! five
      have eq := eq_of_subset_of_card_le up (by rw [G.card_neighborFinset_eq_degree,dp]; omega)
      have contained : N G p⊆N G c := fun x m => (both x (eq.symm ▸ m)).2
      have d := sameSize G (no_proper_containment G sat contained); omega
    have par := (even (by omega)).2 p
    have eq : N G p∩S G=U := Subset.antisymm (fun i im => mem_sdiff.mpr ⟨(mem_inter.mp im).2,fun m => by
      have e := (G.mem_neighborFinset _ _).mp (mem_inter.mp im).1
      rcases mem_insert.mp m with ep|ec
      · exact G.loopless.irrefl p (ep ▸ e)
      · exact adj (mem_singleton.mp ec ▸ e)⟩) (fun i im => mem_inter.mpr ⟨up im,(mem_sdiff.mp im).1⟩)
    have rest := card_sdiff_add_card_inter (N G p) (S G)
    rw [eq,G.card_neighborFinset_eq_degree,dp] at rest
    omega

#print axioms triple_contact_at_equal_pair_85

/-- A remaining degree-five obstruction contains at least two different
neighbourhoods among its three degree-seven vertices. -/
theorem distinct_seven_rows_at_five_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ i,G.degree i≤8)
    (types : 14≤(univ.image (fun i => G.neighborFinset i)).card) (p : V) (dp : G.degree p=5)
    (bad : ¬∃ f : V → Bool,lossOn G univ f≤34) :
    ∃ a b,G.degree a=7 ∧ G.degree b=7 ∧ G.neighborFinset a≠G.neighborFinset b := by
  classical
  obtain ⟨unique,zero,three⟩ := TripleTwo85.minimum_five_remaining_85 G sat order mass cap types p dp bad
  let P := univ.filter fun i => G.degree i=7
  change P.card=3 at three
  obtain ⟨a,ap⟩ := card_pos.mp (show 0<P.card by omega)
  have da := (mem_filter.mp ap).2
  have floor := (FourFinish85.remaining_five_six_85 G sat order mass cap types bad).1
  by_contra! eq
  have full (i) (ip : i≠p) (off : i∉P) : G.degree i=8 := by
    have n5 : G.degree i≠5 := fun h => ip (unique i h)
    have n6 : G.degree i≠6 := fun h => by
      have m : i∈(univ.filter fun i => G.degree i=6) := mem_filter.mpr ⟨mem_univ _,h⟩
      exact notMem_empty i (card_eq_zero.mp zero ▸ m)
    have n7 : G.degree i≠7 := fun h => off (mem_filter.mpr ⟨mem_univ _,h⟩)
    have l := floor i; have h := cap i; omega
  exact bad (three_equal_sevens_cut_85 G sat order mass cap types p a dp da P three (fun i im => eq i a (mem_filter.mp im).2 da) full)

#print axioms distinct_seven_rows_at_five_85
end Erdos23AdjacentNine.ThreeSevens85
