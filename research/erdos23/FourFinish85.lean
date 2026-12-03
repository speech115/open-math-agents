import FourBoth85

/-! Closing the degree-four branch at 85 edges. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FourFinish85
open private N S symN clean_repeats singleton_profile sameSize from Deficit85
open private Independent independent_zero mask mask_add volume_union FiveHighParts.induced_volume transfer neighbor_independent maximum_family complete_to_independent equal_of_neighbor_subset from AdjacentNine
open private two_exterior from Singleton85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private noncomputable def residue (l a b y : V) : Finset V :=
  (N G y).filter fun v => v≠l ∧ v≠b ∧ ¬G.Adj a v

private noncomputable def decode (l a b y : V) : Finset V :=
  let Q := residue G l a b y
  if Q.card=7 then insert a Q else insert a (insert b Q)

private theorem two_nonsingletons (T : Finset V)
    (few : (T.image (N G)).card<T.card) : 2≤(T\S G).card := by
  classical
  obtain ⟨v,vm,w,wm,same,ne⟩ : ∃ v∈T,∃ w∈T,N G v=N G w ∧ v≠w := by
    by_contra! h; have eq := card_image_of_injOn (show Set.InjOn (N G) (↑T) from h)
    omega
  have vs : v∉S G := fun m => ne ((mem_filter.mp m).2 w same.symm).symm
  have ws : w∉S G := fun m => ne ((mem_filter.mp m).2 v same)
  have inc : ({v,w} : Finset V)⊆T\S G := insert_subset (mem_sdiff.mpr ⟨vm,vs⟩)
    (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨wm,ws⟩))
  exact (card_pair ne).symm.le.trans (card_le_card inc)

private theorem double_support (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (l a b x : V) (ne : a≠b) (dl : G.degree l=4) (da : G.degree a=7) (db : G.degree b=7)
    (full : ∀ v,v≠l → v≠a → v≠b → G.degree v=8) (dx : G.degree x=8) (sx : x∈S G)
    (lx : l∉N G x) (ax : a∈N G x) (bx : b∈N G x) (la : G.Adj l a)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    ∃ T⊆(N G l).erase a,2≤T.card ∧ 2≤(T\S G).card ∧ ∀ y∈T,decode G l a b y=N G x := by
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
  let H := E.erase l
  let T := F.erase x
  have highH (z) (zm : z∈H) : G.degree z=8 := full z (mem_erase.mp zm).1
    (fun e => extOff _ (mem_of_mem_erase zm) (e.symm ▸ ax)) (fun e => extOff _ (mem_of_mem_erase zm) (e.symm ▸ bx))
  have smallH : H.card≤1 := by
    apply card_le_one.mpr; intro z zm w wm; by_contra ne'
    exact bad (two_exterior G sat.prop mass A P ia (by omega) pp.le ne' (extOff _ (mem_of_mem_erase zm))
      (extOff _ (mem_of_mem_erase wm)) (by rw [highH _ zm]; decide) (by rw [highH _ wm]; decide)
      (sub _ (mem_of_mem_erase zm)) (sub _ (mem_of_mem_erase wm)))
  have hitH (z) (zm : z∈H) : a∈N G z ∧ b∈N G z := by
    have tr := transfer G A {z} (Finset.disjoint_singleton_right.mpr (extOff _ (mem_of_mem_erase zm))) ia
      (fun v vm w wm => by rw [mem_singleton.mp vm,mem_singleton.mp wm]; exact G.loopless.irrefl _)
    rw [sum_singleton,sum_singleton,highH _ zm,mass,←degs] at tr
    have lower : 34<lossOn G univ (fun v => decide (v∈A∪{z})) := Nat.lt_of_not_ge (fun h => bad ⟨_,h⟩)
    have wide : P=N G z∩A := (eq_of_subset_of_card_le (sub _ (mem_of_mem_erase zm)) (by change P.card≤(mask G A z).card; omega)).symm
    exact ⟨(mem_inter.mp (wide ▸ (show a∈P by simp [P]))).1,(mem_inter.mp (wide ▸ (show b∈P by simp [P]))).1⟩
  have im (y) (ym : y∈F) (q) (qm : q∈Q) : q∈N G y := symN G ((mem_filter.mp ym).2 q qm)
  have outside (y) (ym : y∈F) : y∉A := by
    obtain ⟨q,qm⟩ := qpos; exact fun m => ia y m q (mem_sdiff.mp qm).1 ((G.mem_neighborFinset _ _).mp (im y ym q qm))
  have near (y) (ym : y∈T) : ∃ v∈insert b H,N G y=insert v (insert l Q) := by
    obtain ⟨yn,yf⟩ := mem_erase.mp ym
    have qy := im y yf
    have ex (z) (zy : z∈N G y) (za : z∉A) : z∈E := mem_filter.mpr ⟨mem_compl.mpr za,
      Finset.disjoint_left.mpr fun q qz qm => neighbor_independent G sat.prop y z q zy (qy q qm) ((G.mem_neighborFinset _ _).mp qz)⟩
    have dy : G.degree y=8 := by
      have size := card_le_card (show Q⊆N G y from qy); rw [G.card_neighborFinset_eq_degree] at size
      exact full y (fun e => by subst y; omega) (fun e => outside _ yf (e.symm ▸ ax)) (fun e => outside _ yf (e.symm ▸ bx))
    have count : (N G y).card=8 := (G.card_neighborFinset_eq_degree _).trans dy
    obtain ⟨z,zy,za⟩ := not_subset.mp (show ¬N G y⊆A from fun h => yn ((mem_filter.mp sx).2 y (equal_of_neighbor_subset G sat h)))
    have ze := ex _ zy za
    have ly : l∈N G y := by
      by_contra no
      have Hn : z∈H := mem_erase.mpr ⟨fun e => no (e ▸ zy),ze⟩
      have env : N G y⊆Q∪H := by
        intro w wy; by_cases wa : w∈A
        · apply mem_union_left; apply mem_sdiff.mpr; refine ⟨wa,?_⟩
          intro wp; rcases mem_insert.mp wp with e|eh
          · rw [e] at wy; exact neighbor_independent G sat.prop y z a zy wy ((G.mem_neighborFinset _ _).mp (hitH _ Hn).1)
          · rw [mem_singleton.mp eh] at wy; exact neighbor_independent G sat.prop y z b zy wy ((G.mem_neighborFinset _ _).mp (hitH _ Hn).2)
        · exact mem_union_right _ (mem_erase.mpr ⟨fun e => no (e ▸ wy),ex _ wy wa⟩)
      have := card_le_card env; have := card_union_le Q H; omega
    have lq : l∉Q := fun h => lx (mem_sdiff.mp h).1
    have qs : insert l Q⊆N G y := insert_subset ly qy
    have sz : (N G y\insert l Q).card=1 := by rw [card_sdiff_of_subset qs,count,card_insert_of_notMem lq,qq]
    obtain ⟨u,eu⟩ := card_eq_one.mp sz
    have um : u∈N G y\insert l Q := eu.symm ▸ mem_singleton_self _
    have uy := (mem_sdiff.mp um).1
    have ul : u≠l := fun e => (mem_sdiff.mp um).2 (mem_insert.mpr (.inl e))
    have uq : u∉Q := fun m => (mem_sdiff.mp um).2 (mem_insert_of_mem m)
    have name : u∈insert b H := by
      by_cases ua : u∈A
      · have up : u∈P := by by_contra no; exact uq (mem_sdiff.mpr ⟨ua,no⟩)
        rcases mem_insert.mp up with e|h
        · rw [e] at uy; exact False.elim (neighbor_independent G sat.prop y l a ly uy la)
        · exact mem_insert.mpr (.inl (mem_singleton.mp h))
      · exact mem_insert_of_mem (mem_erase.mpr ⟨ul,ex _ uy ua⟩)
    refine ⟨u,name,?_⟩
    have h := sdiff_union_of_subset qs; rw [eu,singleton_union] at h; exact h.symm
  have tx : x∈F := mem_filter.mpr ⟨mem_univ _,fun q h => symN G (mem_sdiff.mp h).1⟩
  have ts : T.card+1=F.card := by rw [show T=F.erase x from rfl,card_erase_of_mem tx]; have := card_pos.mpr ⟨x,tx⟩; omega
  obtain ⟨y,ym⟩ := card_pos.mp (show 0<T.card by omega)
  obtain ⟨u,_,eq⟩ := near y ym
  have le : l∈E := by
    have ly : l∈N G y := eq.symm ▸ mem_insert_of_mem (mem_insert_self _ _)
    exact mem_filter.mpr ⟨mem_compl.mpr lx,Finset.disjoint_left.mpr fun q ql qm =>
      neighbor_independent G sat.prop y l q ly (im _ (mem_of_mem_erase ym) _ qm) ((G.mem_neighborFinset _ _).mp ql)⟩
  have hs : H.card+1=E.card := by rw [show H=E.erase l from rfl,card_erase_of_mem le]; have := card_pos.mpr ⟨l,le⟩; omega
  have few : (T.image (N G)).card<T.card := by
    let f (v : V) := insert v (insert l Q)
    have inc : T.image (N G)⊆(insert b H).image f := by
      intro Y h; obtain ⟨w,wm,rfl⟩ := mem_image.mp h; obtain ⟨v,vm,eq⟩ := near w wm
      exact mem_image.mpr ⟨v,vm,eq.symm⟩
    have := card_le_card inc; have := card_image_le (s:=insert b H) (f:=f); have := card_insert_le b H; omega
  refine ⟨T,?_,by omega,two_nonsingletons G T few,?_⟩
  · intro w wm; obtain ⟨v,_,eq⟩ := near w wm
    have ly : l∈N G w := eq.symm ▸ mem_insert_of_mem (mem_insert_self _ _)
    exact mem_erase.mpr ⟨fun e => outside w (mem_of_mem_erase wm) (e.symm ▸ ax),symN G ly⟩
  · intro w wm; obtain ⟨v,vm,eq⟩ := near w wm
    have res : residue G l a b w=Q := by
      ext q; constructor
      · intro m; obtain ⟨qy,ql,qb,qa⟩ := mem_filter.mp m
        rw [eq] at qy
        rcases mem_insert.mp qy with h|h
        · subst q; rcases mem_insert.mp vm with e|vh
          · exact False.elim (qb e)
          · exact False.elim (qa ((G.mem_neighborFinset _ _).mp (hitH v vh).1).symm)
        · exact (mem_insert.mp h).resolve_left ql
      · intro m; obtain ⟨qA,np⟩ := mem_sdiff.mp m
        exact mem_filter.mpr ⟨im _ (mem_of_mem_erase wm) _ m,fun e => lx (e ▸ qA),
          fun e => np (mem_insert_of_mem (mem_singleton.mpr e)),ia a ax q qA⟩
    simp only [decode,res,qq,show ¬(6:ℕ)=7 from by decide,if_false]
    change insert a (insert b Q)=A
    have h := sdiff_union_of_subset inc; change Q∪P=A at h; rw [←h]; ext; simp [P]

private theorem root_support (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (l a b x : V) (ne : a≠b) (dl : G.degree l=4) (da : G.degree a=7) (db : G.degree b=7)
    (full : ∀ v,v≠l → v≠a → v≠b → G.degree v=8) (dx : G.degree x=8) (sx : x∈S G)
    (lx : l∉N G x) (la : G.Adj l a) (lb : ¬G.Adj l b)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    ∃ T⊆(N G l).erase a,2≤T.card ∧ 2≤(T\S G).card ∧ ∀ y∈T,decode G l a b y=N G x := by
  classical
  have exchange (p q) (dp : G.degree p=7) (dq : G.degree q=7) (px : p∈N G x) (qx : q∉N G x)
      (prof : ∀ v,v≠l → v≠p → v≠q → G.degree v=8) :
      G.Adj p l ∧ 2≤(univ.filter fun v => N G v=insert l ((N G x).erase p)).card := by
    obtain ⟨z,pz,_,lim,many⟩ := Deficit85.exchange_obstruction_85 G sat order mass cap dx px
      (fun v m => prof v (fun e => lx (e ▸ mem_of_mem_erase m)) (mem_erase.mp m).1
        (fun e => qx (e ▸ mem_of_mem_erase m))) (mem_filter.mp sx).2 bad
    have zl : z=l := by
      by_contra nl; by_cases nq : z=q
      · subst z; omega
      · have := prof z nl pz.ne.symm nq; omega
    subst z; exact ⟨pz,many⟩
  by_cases ax : a∈N G x <;> by_cases bx : b∈N G x
  · exact double_support G sat order mass cap l a b x ne dl da db full dx sx lx ax bx la bad
  · let Q := (N G x).erase a
    let T := univ.filter fun v => N G v=insert l Q
    have sz : 2≤T.card := (exchange a b da db ax bx full).2
    have qq : Q.card=7 := by rw [show Q=(N G x).erase a from rfl,card_erase_of_mem ax,G.card_neighborFinset_eq_degree,dx]
    have lq : l∉Q := fun m => lx (mem_of_mem_erase m)
    have few : (T.image (N G)).card<T.card := by
      have sub : T.image (N G)⊆{insert l Q} := by intro v vm; obtain ⟨z,zm,rfl⟩ := mem_image.mp vm; exact mem_singleton.mpr (mem_filter.mp zm).2
      have h := card_le_card sub; rw [card_singleton] at h; omega
    refine ⟨T,?_,sz,two_nonsingletons G T few,?_⟩
    · intro y ym; have row := (mem_filter.mp ym).2
      have ly : l∈N G y := row.symm ▸ mem_insert_self _ _
      have cnt := congrArg card row
      change (N G y).card=(insert l Q).card at cnt
      rw [card_insert_of_notMem lq,qq,G.card_neighborFinset_eq_degree] at cnt
      exact mem_erase.mpr ⟨fun e => by subst y; omega,symN G ly⟩
    · intro y ym; have row := (mem_filter.mp ym).2
      have res : residue G l a b y=Q := by
        ext q; constructor
        · intro m; obtain ⟨qy,ql,_,_⟩ := mem_filter.mp m
          rw [row] at qy; exact (mem_insert.mp qy).resolve_left ql
        · intro m
          have qx := mem_of_mem_erase m
          exact mem_filter.mpr ⟨row.symm ▸ mem_insert_of_mem m,fun e => lx (e ▸ qx),
            fun e => bx (e ▸ qx),neighbor_independent G sat.prop x a q ax qx⟩
      simpa only [decode,res,qq,if_true] using insert_erase ax
  · exact False.elim (lb (exchange b a db da bx ax (fun v i j k => full v i k j)).1.symm)
  · have alpha := (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad).le
    exact False.elim (clean_repeats G sat.prop order cap alpha x dx
      (fun v m => full v (fun e => lx (e ▸ m)) (fun e => ax (e ▸ m)) (fun e => bx (e ▸ m))) sx)

private theorem all_roots (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (types : 14≤(univ.image (fun v => G.neighborFinset v)).card) (l a b : V) (ne : a≠b)
    (dl : G.degree l=4) (da : G.degree a=7) (db : G.degree b=7) (la : G.Adj l a) (lb : ¬G.Adj l b)
    (full : ∀ v,v≠l → v≠a → v≠b → G.degree v=8)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) : S G=N G l∪{l,b} ∧ (S G).card=6 := by
  classical
  let L : Finset V := {l,a,b}
  let B := N G l
  let P := B.erase a
  let U := S G\L
  let O := U\B
  have al : a≠l := by intro e; subst a; omega
  have bl : b≠l := by intro e; subst b; omega
  have lc : L.card=3 := by simp [L,al.symm,bl.symm,ne]
  have bc : B.card=4 := (G.card_neighborFinset_eq_degree _).trans dl
  have aB : a∈B := (G.mem_neighborFinset _ _).mpr la
  have bB : b∉B := fun m => lb ((G.mem_neighborFinset _ _).mp m)
  have lB : l∉B := by simp [B,N]
  have pc : P.card=3 := by rw [show P=B.erase a from rfl,card_erase_of_mem aB,bc]
  have six := (singleton_profile G order types).1
  have count := card_sdiff_add_card_inter (S G) L
  change U.card+_=_ at count
  have low := card_le_card (show S G∩L⊆L from inter_subset_right)
  have need : 3≤U.card := by omega
  have slot : U∩B⊆P := fun u h => mem_erase.mpr
    ⟨fun e => (mem_sdiff.mp (mem_inter.mp h).1).2 (e.symm ▸ (show a∈L by simp [L])),(mem_inter.mp h).2⟩
  have data (x) (xm : x∈O) : ∃ T⊆P,2≤T.card ∧ 2≤(T\S G).card ∧ ∀ y∈T,decode G l a b y=N G x := by
    obtain ⟨xu,xb⟩ := mem_sdiff.mp xm
    obtain ⟨sx,off⟩ := mem_sdiff.mp xu
    simp only [L,mem_insert,mem_singleton,not_or] at off
    exact root_support G sat order mass cap l a b x ne dl da db full (full x off.1 off.2.1 off.2.2) sx
      (fun m => xb (symN G m)) la lb bad
  have limit : O.card≤1 := by
    apply card_le_one.mpr; intro x xm y ym; by_contra ne'
    obtain ⟨T,tp,ts,_,row⟩ := data _ xm
    obtain ⟨W,wp,ws,_,other⟩ := data _ ym
    have dis : Disjoint T W := Finset.disjoint_left.mpr fun z zt zw => ne'
      ((mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp ym).1).1).2 x ((row _ zt).symm.trans (other _ zw)))
    have h := card_le_card (union_subset tp wp); rw [card_union_of_disjoint dis] at h; omega
  have inside : U⊆B := by
    intro x xu; by_contra xb
    obtain ⟨T,tp,_,repeatSz,_⟩ := data x (mem_sdiff.mpr ⟨xu,xb⟩)
    have dis : Disjoint (U∩B) (T\S G) := Finset.disjoint_left.mpr fun v vu vt =>
      (mem_sdiff.mp vt).2 (mem_sdiff.mp (mem_inter.mp vu).1).1
    have lim := card_le_card (union_subset slot ((sdiff_subset : T\S G⊆T).trans tp))
    rw [card_union_of_disjoint dis] at lim
    have bal := card_sdiff_add_card_inter U B
    change O.card+_=U.card at bal; omega
  have up : U⊆P := fun v m => slot (mem_inter.mpr ⟨m,inside m⟩)
  have eq : U=P := eq_of_subset_of_card_le up (by omega)
  have u3 : U.card=3 := eq ▸ pc
  have sc : (S G).card=6 := by omega
  have allL : L⊆S G := by
    have e : S G∩L=L := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact fun v m => (mem_inter.mp (show v∈S G∩L from e.symm ▸ m)).1
  have parts : S G=U∪L := (sdiff_union_of_subset allL).symm
  refine ⟨?_,sc⟩
  rw [parts,eq]; change B.erase a∪L=B∪{l,b}
  ext v; by_cases e : v=a
  · subst v; simp [L,aB]
  · simp [L,e]


/-- An 85-edge graph in the H3 range with a degree-four vertex admits a cut
with at most seventeen monochromatic edges. -/
theorem degree_four_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (types : 14≤(univ.image (fun v => G.neighborFinset v)).card) (l : V) (dl : G.degree l=4) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  obtain ⟨a,b,ne,da,db,ab,la,lb,full⟩ :=
    FourBoth85.exactly_one_seven_at_four_85 G sat order mass cap types l dl bad
  obtain ⟨shape,sc⟩ := all_roots G sat order mass cap types l a b ne dl da db la lb full bad
  let B := N G l
  let P := B.erase a
  let C := S G
  let R := Cᶜ
  change C=B∪{l,b} at shape
  have lne : l≠b := by intro h; subst b; omega
  have aB : a∈B := (G.mem_neighborFinset _ _).mpr la
  have bB : b∉B := fun h => lb ((G.mem_neighborFinset _ _).mp h)
  have lB : l∉B := by simp [B,N]
  have bc : B.card=4 := (G.card_neighborFinset_eq_degree _).trans dl
  have pc : P.card=3 := by rw [show P=B.erase a from rfl,card_erase_of_mem aB,bc]
  have ib : Independent G B := fun v vm w wm => neighbor_independent G sat.prop l v w vm wm
  have high (v) (vm : v∈P) : G.degree v=8 := by
    obtain ⟨va,vB⟩ := mem_erase.mp vm
    exact full v (fun e => lB (e ▸ vB)) va (fun e => bB (e ▸ vB))
  obtain ⟨pairs,even⟩ := (singleton_profile G order types).2 sc
  have pb (v) (vm : v∈P) : b∈N G v := by
    by_contra no
    have vB := mem_of_mem_erase vm
    have eq : N G v∩C={l} := by
      apply Subset.antisymm
      · intro w wm
        obtain ⟨wv,wC⟩ := mem_inter.mp wm
        rw [shape] at wC
        rcases mem_union.mp wC with wB|wp
        · exact False.elim (ib v vB w wB ((G.mem_neighborFinset _ _).mp wv))
        · rcases mem_insert.mp wp with e|wb
          · exact mem_singleton.mpr e
          · exact False.elim (no ((mem_singleton.mp wb) ▸ wv))
      · exact singleton_subset_iff.mpr (mem_inter.mpr ⟨symN G vB,shape.symm ▸ mem_union_right _ (mem_insert_self _ _)⟩)
    have h := card_sdiff_add_card_inter (N G v) C
    rw [eq,card_singleton,show (N G v).card=8 from (G.card_neighborFinset_eq_degree _).trans (high v vm)] at h
    obtain ⟨k,hk⟩ := even v
    change (N G v\C).card=2*k at hk
    omega
  have mb : mask G B b=P := by
    ext v; constructor
    · intro m
      obtain ⟨vb,vB⟩ := mem_inter.mp m
      exact mem_erase.mpr ⟨fun e => ab ((G.mem_neighborFinset _ _).mp (show a∈N G b from e ▸ vb)).symm,vB⟩
    · intro m; exact mem_inter.mpr ⟨symN G (pb _ m),mem_of_mem_erase m⟩
  have ml : mask G B l=B := by simp [mask,B,N]
  have ip : Independent G {l,b} := by
    intro i hi j hj
    simp only [mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
    · exact G.loopless.irrefl _
    · exact lb
    · exact fun e => lb e.symm
    · exact G.loopless.irrefl _
  have dis : Disjoint B {l,b} := by
    apply Finset.disjoint_left.mpr
    intro v vB vp
    rcases mem_insert.mp vp with e|m
    · exact lB (e ▸ vB)
    · exact bB ((mem_singleton.mp m) ▸ vB)
  have inside := volume_union G B {l,b} dis
  rw [←shape,independent_zero G B ib,independent_zero G {l,b} ip,
    sum_insert (show l∉({b} : Finset V) by simpa using lne),sum_singleton,ml,mb,bc,pc] at inside
  have rc : R.card=16 := by rw [show R=Cᶜ from rfl,card_compl,order,show C.card=6 from sc]
  have highR (v) (vm : v∈R) : G.degree v=8 := by
    have h := mem_compl.mp vm
    rw [shape] at h
    simp only [mem_union,mem_insert,mem_singleton,not_or] at h
    exact full v h.2.1 (fun e => h.1 (e.symm ▸ aB)) h.2.2
  obtain ⟨D,_,ep,_⟩ := OneTriple85.pair_representatives G R pairs
  have deg (v) : G.degree v=(mask G C v).card+(mask G R v).card := by
    rw [←mask_add G v C R disjoint_compl_right,show C∪R=univ from union_compl C]; simp [mask]
  have degrees := sum_congr (s₁:=R) rfl (fun v _ => deg v)
  rw [sum_congr rfl highR,sum_const,Nat.nsmul_eq_mul,rc,sum_add_distrib] at degrees
  have vol := volume_union G C R disjoint_compl_right
  rw [show C∪R=univ from union_compl _,sum_congr rfl (fun v _ => show (mask G univ v).card=G.degree v by simp [mask]),
    G.sum_degrees_eq_twice_card_edges,mass] at vol
  have rv := FiveHighParts.induced_volume G R
  change (∑ x∈R,(mask G R x).card)=2*(G.induce (R : Set V)).edgeFinset.card at rv
  omega

#print axioms degree_four_cut_85

/-- Under the 85-edge degree cap, every remaining obstruction has minimum
degree five or six. -/
theorem remaining_five_six_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (types : 14≤(univ.image (fun v => G.neighborFinset v)).card)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    (∀ v,5≤G.degree v) ∧ ∃ v,G.degree v≤6 := by
  obtain ⟨low,existsLow⟩ := CoreLift85.remaining_low_degrees_85 G sat order mass cap types bad
  refine ⟨fun v => ?_,existsLow⟩
  have four := low v
  have ne : G.degree v≠4 := fun eq => bad (degree_four_cut_85 G sat order mass cap types v eq)
  omega

#print axioms remaining_five_six_85
end Erdos23AdjacentNine.FourFinish85
