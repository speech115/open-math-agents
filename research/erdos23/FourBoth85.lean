import FourSeparate85

/-! Both sevens adjacent to the degree-four vertex at 85 edges. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FourBoth85
open private N S symN clean_repeats singleton_profile sameSize from Deficit85
open private Independent mask transfer neighbor_independent maximum_family complete_to_independent equal_of_neighbor_subset from AdjacentNine
open private two_exterior from Singleton85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem no_double_root (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (l a b x : V) (ne : a≠b) (dl : G.degree l=4) (da : G.degree a=7) (db : G.degree b=7)
    (full : ∀ v,v≠l → v≠a → v≠b → G.degree v=8) (dx : G.degree x=8) (sx : x∈S G)
    (lx : l∉N G x) (ax : a∈N G x) (bx : b∈N G x) (la : G.Adj l a) (lb : G.Adj l b)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) : False := by
  classical
  have alpha := (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad).le
  let A := N G x
  let P : Finset V := {a,b}
  let Q := A\P
  let B := Q.biUnion (N G)
  let F := univ.filter fun v => ∀ q∈Q,v∈N G q
  let E := Aᶜ.filter fun z => Disjoint (N G z) Q
  have aa : A.card=8 := (G.card_neighborFinset_eq_degree _).trans dx
  have pp : P.card=2 := card_pair ne
  have inc : P⊆A := insert_subset ax (singleton_subset_iff.mpr bx)
  have qq : Q.card=6 := by rw [show Q=A\P from rfl,card_sdiff_of_subset inc,aa,pp]
  have fq (q) (qm : q∈Q) : G.degree q=8 := by
    obtain ⟨inA,no⟩ := mem_sdiff.mp qm
    simp only [P,mem_insert,mem_singleton,not_or] at no
    exact full q (fun e => lx (e ▸ inA)) no.1 no.2
  have bound (I : Finset V) (ind : Independent G I) : I.card≤8 :=
    (show G.IsIndepSet I from fun _ ha _ hb _ => ind _ ha _ hb).card_le_indepNum.trans alpha
  have qpos : Q.Nonempty := card_pos.mp (by omega)
  have haj := maximum_family G (N G) Q 8 (fun q m => (G.card_neighborFinset_eq_degree _).trans (fq q m))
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
  have sub (u) (um : u∈E) : N G u∩A⊆P := by
    intro v m; by_contra vp; exact Finset.disjoint_left.mp (mem_filter.mp um).2 (mem_inter.mp m).1 (mem_sdiff.mpr ⟨(mem_inter.mp m).2,vp⟩)
  have degs := sum_sdiff inc (f:=fun v => G.degree v)
  have sp : (∑ v∈P,G.degree v)=14 := by simp [P,ne,da,db]
  rw [sum_congr rfl fq,sum_const,Nat.nsmul_eq_mul,qq,sp] at degs
  have hit (z) (zm : z∈E) : a∈N G z ∧ b∈N G z := by
    by_cases zl : z=l
    · subst z; exact ⟨(G.mem_neighborFinset _ _).mpr la,(G.mem_neighborFinset _ _).mpr lb⟩
    have dz := full z zl (fun e => extOff _ zm (e.symm ▸ ax)) (fun e => extOff _ zm (e.symm ▸ bx))
    have tr := transfer G A {z} (Finset.disjoint_singleton_right.mpr (extOff _ zm)) ia
      (fun v vm w wm => by rw [mem_singleton.mp vm,mem_singleton.mp wm]; exact G.loopless.irrefl _)
    rw [sum_singleton,sum_singleton,dz,mass,←degs] at tr
    have lower : 34<lossOn G univ (fun v => decide (v∈A∪{z})) := Nat.lt_of_not_ge (fun h => bad ⟨_,h⟩)
    have wide : P=N G z∩A := (eq_of_subset_of_card_le (sub _ zm) (by change P.card≤(mask G A z).card; omega)).symm
    exact ⟨(mem_inter.mp (wide ▸ (show a∈P by simp [P]))).1,(mem_inter.mp (wide ▸ (show b∈P by simp [P]))).1⟩
  have dis : Disjoint Q E := Finset.disjoint_left.mpr fun z zq ze => extOff _ ze (mem_sdiff.mp zq).1
  have ind : Independent G (Q∪E) := by
    intro v vm w wm; rcases mem_union.mp vm with vq|ve <;> rcases mem_union.mp wm with wq|we
    · exact ia _ (mem_sdiff.mp vq).1 _ (mem_sdiff.mp wq).1
    · exact fun h => Finset.disjoint_left.mp (mem_filter.mp we).2 ((G.mem_neighborFinset _ _).mpr h.symm) vq
    · exact fun h => Finset.disjoint_left.mp (mem_filter.mp ve).2 ((G.mem_neighborFinset _ _).mpr h) wq
    · exact neighbor_independent G sat.prop a v w (symN G (hit v ve).1) (symN G (hit w we).1)
  have im (y) (ym : y∈F) (q) (qm : q∈Q) : q∈N G y := symN G ((mem_filter.mp ym).2 q qm)
  have outside (y) (ym : y∈F) : y∉A := by
    obtain ⟨q,qm⟩ := qpos; exact fun m => ia y m q (mem_sdiff.mp qm).1 ((G.mem_neighborFinset _ _).mp (im y ym q qm))
  have forced (y) (ym : y∈F) (yn : y≠x) : N G y=Q∪E := by
    have ex (z) (zy : z∈N G y) (za : z∉A) : z∈E := mem_filter.mpr ⟨mem_compl.mpr za,
      Finset.disjoint_left.mpr fun q qz qm => neighbor_independent G sat.prop y z q zy (im y ym q qm) ((G.mem_neighborFinset _ _).mp qz)⟩
    obtain ⟨z,zy,za⟩ := not_subset.mp (show ¬N G y⊆A from fun h => yn ((mem_filter.mp sx).2 y (equal_of_neighbor_subset G sat h)))
    have ze := ex z zy za
    apply complete_to_independent G sat ind
    · obtain ⟨q,qm⟩ := qpos
      exact fun m => ind y m q (mem_union_left _ qm) ((G.mem_neighborFinset _ _).mp (im y ym q qm))
    · intro w wy; by_cases wa : w∈A
      · apply mem_union_left; apply mem_sdiff.mpr; refine ⟨wa,?_⟩
        intro wp; simp only [P,mem_insert,mem_singleton] at wp; rcases wp with rfl|rfl
        · exact neighbor_independent G sat.prop y z _ zy wy ((G.mem_neighborFinset _ _).mp (hit _ ze).1)
        · exact neighbor_independent G sat.prop y z _ zy wy ((G.mem_neighborFinset _ _).mp (hit _ ze).2)
      · exact mem_union_right _ (ex w wy wa)
  obtain ⟨y,ym,yn⟩ := Finset.exists_mem_ne (s:=F) (by omega) x
  have count := congrArg card (forced y ym yn)
  rw [G.card_neighborFinset_eq_degree,card_union_of_disjoint dis,qq] at count
  have yl : y≠l := by intro h; subst y; omega
  have ya : y≠a := fun e => outside y ym (e.symm ▸ ax)
  have yb : y≠b := fun e => outside y ym (e.symm ▸ bx)
  have dy := full y yl ya yb
  have ec : E.card=2 := by omega
  obtain ⟨z,w,zw,pair⟩ := card_eq_two.mp ec
  have zm : z∈E := pair.symm ▸ mem_insert_self _ _
  have wm : w∈E := pair.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have le : l∈E := by
    by_contra no
    have highE (u) (um : u∈E) : G.degree u=8 :=
      full u (fun e => no (e ▸ um)) (fun e => extOff _ um (e.symm ▸ ax)) (fun e => extOff _ um (e.symm ▸ bx))
    exact bad (two_exterior G sat.prop mass A P ia (by omega) pp.le zw (extOff _ zm) (extOff _ wm)
      (by rw [highE _ zm]; decide) (by rw [highE _ wm]; decide) (sub _ zm) (sub _ wm))
  have pl : P⊆N G l := insert_subset (hit _ le).1 (singleton_subset_iff.mpr (hit _ le).2)
  have slots : F.erase x⊆N G l\P := by
    intro v vm
    obtain ⟨vx,vf⟩ := mem_erase.mp vm
    have vl : l∈N G v := (forced v vf vx).symm ▸ mem_union_right _ le
    exact mem_sdiff.mpr ⟨symN G vl,fun vp => outside v vf (inc vp)⟩
  have lim := card_le_card slots
  rw [card_sdiff_of_subset pl,G.card_neighborFinset_eq_degree,dl,pp] at lim
  by_cases xf : x∈F
  · rw [card_erase_of_mem xf] at lim; omega
  · rw [erase_eq_of_notMem xf] at lim; omega

/-- If the degree-four vertex meets both degree-seven vertices, a cut loses
at most seventeen edges. -/
theorem both_sevens_four_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (types : 14≤(univ.image (fun v => G.neighborFinset v)).card) (l a b : V) (ne : a≠b)
    (dl : G.degree l=4) (da : G.degree a=7) (db : G.degree b=7) (la : G.Adj l a) (lb : G.Adj l b)
    (full : ∀ v,v≠l → v≠a → v≠b → G.degree v=8) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let L : Finset V := {l,a,b}
  let B := N G l
  let U := S G\L
  let P := B\{a,b}
  have al : a≠l := by intro e; subst a; omega
  have bl : b≠l := by intro e; subst b; omega
  have lc : L.card=3 := by simp [L,al.symm,bl.symm,ne]
  have bc : B.card=4 := (G.card_neighborFinset_eq_degree _).trans dl
  have pair : ({a,b} : Finset V)⊆B := insert_subset ((G.mem_neighborFinset _ _).mpr la)
    (singleton_subset_iff.mpr ((G.mem_neighborFinset _ _).mpr lb))
  have pc : P.card=2 := by rw [show P=B\{a,b} from rfl,card_sdiff_of_subset pair,card_pair ne,bc]
  have six := (singleton_profile G order types).1
  have partition := card_sdiff_add_card_inter (S G) L
  have low := card_le_card (show S G∩L⊆L from inter_subset_right)
  have need : 3≤U.card := by change U.card+_=_ at partition; omega
  have eight (x) (xm : x∈U) : G.degree x=8 := by
    have off := (mem_sdiff.mp xm).2; simp only [L,mem_insert,mem_singleton,not_or] at off
    exact full x off.1 off.2.1 off.2.2
  have slot (x) (xu : x∈U) (xb : x∈B) : x∈P :=
    mem_sdiff.mpr ⟨xb,fun m => (mem_sdiff.mp xu).2 (mem_insert_of_mem m)⟩
  have ex : ∃ x∈U,x∉B := by
    by_contra! h; have bound := card_le_card (show U⊆P from fun x m => slot x m (h x m)); omega
  let replacement (x p : V) := insert l ((N G x).erase p)
  have swap (x) (xu : x∈U) (xb : x∉B) : ∃ p∈({a,b} : Finset V),p∈N G x ∧
      ∀ z∈P,N G z=replacement x p := by
    have lx : l∉N G x := fun m => xb (symN G m)
    have sx := (mem_sdiff.mp xu).1
    have rule (p q) (dp : G.degree p=7) (dq : G.degree q=7) (px : p∈N G x) (qx : q∉N G x)
        (prof : ∀ v,v≠l → v≠p → v≠q → G.degree v=8) : ∀ z∈P,N G z=replacement x p := by
      obtain ⟨z,pz,_,lim,many⟩ := Deficit85.exchange_obstruction_85 G sat order mass cap (eight _ xu) px
        (fun v m => prof v (fun e => lx (e ▸ mem_of_mem_erase m)) (mem_erase.mp m).1
          (fun e => qx (e ▸ mem_of_mem_erase m))) (mem_filter.mp sx).2 bad
      have zl : z=l := by
        by_contra nl; by_cases nq : z=q
        · subst z; omega
        · have := prof z nl pz.ne.symm nq; omega
      subst z
      let F := univ.filter fun y => N G y=replacement x p
      change 2≤F.card at many
      have subset : F⊆P := by
        intro v vm; have eq := (mem_filter.mp vm).2
        have inB : v∈B := symN G (show l∈N G v from eq.symm ▸ mem_insert_self _ _)
        have d := congrArg card eq
        change (N G v).card=(insert l ((N G x).erase p)).card at d
        rw [card_insert_of_notMem (fun h => lx (mem_of_mem_erase h)),card_erase_of_mem px,
          G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree,eight _ xu] at d
        refine mem_sdiff.mpr ⟨inB,?_⟩
        intro h; rcases mem_insert.mp h with e|m
        · subst v; omega
        · have e := mem_singleton.mp m; subst v; omega
      have eq : F=P := eq_of_subset_of_card_le subset (by omega)
      intro v vm; exact (mem_filter.mp (show v∈F from eq.symm ▸ vm)).2
    by_cases ax : a∈N G x <;> by_cases bx : b∈N G x
    · exact False.elim (no_double_root G sat order mass cap l a b x ne dl da db full (eight _ xu) sx lx ax bx la lb bad)
    · exact ⟨a,by simp,ax,rule a b da db ax bx full⟩
    · exact ⟨b,by simp,bx,rule b a db da bx ax (fun v i j k => full v i k j)⟩
    · have alpha := (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad).le
      exact False.elim (clean_repeats G sat.prop order cap alpha x (eight _ xu)
        (fun v m => full v (fun e => lx (e ▸ m)) (fun e => ax (e ▸ m)) (fun e => bx (e ▸ m))) sx)
  obtain ⟨x,xu,xb⟩ := ex
  obtain ⟨p,_,_,rows⟩ := swap x xu xb
  have outside (u) (um : u∈U) : u∉B := by
    intro ub; have up := slot u um ub
    have sub : P⊆{u} := fun z zm => mem_singleton.mpr
      ((mem_filter.mp (mem_sdiff.mp um).1).2 z ((rows _ zm).trans (rows _ up).symm))
    have sz := card_le_card sub; rw [card_singleton] at sz; omega
  obtain ⟨z,zm⟩ := Finset.card_pos.mp (show 0<P.card by omega)
  let original (q : V) := insert q ((N G z).erase l)
  have incl : U.image (N G)⊆{original a,original b} := by
    intro Y h; obtain ⟨u,um,rfl⟩ := mem_image.mp h
    obtain ⟨q,qm,qu,row⟩ := swap u um (outside u um)
    have lx : l∉N G u := fun m => outside _ um (symN G m)
    have e : original q=N G u := by
      unfold original; rw [row z zm,show replacement u q=insert l ((N G u).erase q) from rfl,
        erase_insert (fun m => lx (mem_of_mem_erase m)),insert_erase qu]
    rw [←e]; rcases mem_insert.mp qm with h|h
    · rw [h]; exact mem_insert_self _ _
    · rw [mem_singleton.mp h]; simp
  have inj : Set.InjOn (N G) (↑U) := fun u _ v vm e => (mem_filter.mp (mem_sdiff.mp vm).1).2 u e
  have sz := card_le_card incl; rw [card_image_of_injOn inj] at sz
  have up := card_insert_le (original a) {original b}; rw [card_singleton] at up
  omega

#print axioms both_sevens_four_cut_85

/-- Exactly one of the two nonadjacent sevens meets the degree-four vertex
in a putative obstruction. Name this vertex a. -/
theorem exactly_one_seven_at_four_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (types : 14≤(univ.image (fun v => G.neighborFinset v)).card) (l : V) (dl : G.degree l=4)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    ∃ a b,a≠b ∧ G.degree a=7 ∧ G.degree b=7 ∧ ¬G.Adj a b ∧
      G.Adj l a ∧ ¬G.Adj l b ∧ ∀ v,v≠l → v≠a → v≠b → G.degree v=8 := by
  obtain ⟨a,b,ne,da,db,ab,_,hits,full⟩ := FourSeparate85.four_meets_seven_85 G sat order mass cap types l dl bad
  have both (la : G.Adj l a) (lb : G.Adj l b) := bad (both_sevens_four_cut_85 G sat order mass cap types l a b ne dl da db la lb full)
  rcases hits with la|lb
  · exact ⟨a,b,ne,da,db,ab,la,both la,full⟩
  · exact ⟨b,a,ne.symm,db,da,fun e => ab e.symm,lb,fun la => both la lb,fun v h i j => full v h j i⟩

#print axioms exactly_one_seven_at_four_85
end Erdos23AdjacentNine.FourBoth85
