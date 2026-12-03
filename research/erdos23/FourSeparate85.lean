import FourTwin85

/-! Independent deficient vertices in the degree-four branch at 85 edges. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FourSeparate85
open private N S symN clean_repeats singleton_profile sameSize from Deficit85
open private Independent mask mask_add volume_union FiveHighParts.induced_volume transfer neighbor_independent maximum_family complete_to_independent equal_of_neighbor_subset from AdjacentNine
open private two_exterior from Singleton85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

open private edge edge_sum meets_four from FourSevens85

private theorem outside_root (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (l a b x : V) (ne : a≠b) (dl : G.degree l=4) (da : G.degree a=7) (db : G.degree b=7)
    (full : ∀ v,v≠l → v≠a → v≠b → G.degree v=8)
    (dx : G.degree x=8) (sx : x∈S G) (lx : l∉N G x)
    (la : ¬G.Adj l a) (lb : ¬G.Adj l b)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) : False := by
  classical
  have alpha := (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad).le
  have one (p q : V) (dp : G.degree p=7) (dq : G.degree q=7) (lp : ¬G.Adj l p)
      (prof : ∀ v,v≠l → v≠p → v≠q → G.degree v=8)
      (px : p∈N G x) (qx : q∉N G x) : False := by
    obtain ⟨z,pz,_,small,_⟩ := Deficit85.exchange_obstruction_85 G sat order mass cap dx px
      (fun v m => prof v (fun e => lx (e ▸ mem_of_mem_erase m)) (mem_erase.mp m).1
        (fun e => qx (e ▸ mem_of_mem_erase m))) (mem_filter.mp sx).2 bad
    have zl : z≠l := fun e => lp (e ▸ pz.symm)
    by_cases zq : z=q
    · subst z; omega
    · have := prof z zl pz.ne.symm zq; omega
  have both : a∈N G x ∧ b∈N G x := by
    by_cases ax : a∈N G x <;> by_cases bx : b∈N G x
    · exact ⟨ax,bx⟩
    · exact False.elim (one a b da db la full ax bx)
    · exact False.elim (one b a db da lb (fun v i j k => full v i k j) bx ax)
    · exact False.elim (clean_repeats G sat.prop order cap alpha x dx
        (fun v m => full v (fun e => lx (e ▸ m)) (fun e => ax (e ▸ m)) (fun e => bx (e ▸ m))) sx)
  obtain ⟨ax,bx⟩ := both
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
  have el : l∉E := by
    intro m
    have miss : N G l∩A=∅ := eq_empty_iff_forall_notMem.mpr (fun v vm => by
      have vp := sub l m vm
      have adj := (G.mem_neighborFinset _ _).mp (mem_inter.mp vm).1
      simp only [P,mem_insert,mem_singleton] at vp; rcases vp with rfl|rfl <;> contradiction)
    have h := meets_four G sat x l (fun e => by subst x; omega) lx
    change 0<(N G l∩A).card at h; rw [miss,card_empty] at h; omega
  have highE (u) (um : u∈E) : G.degree u=8 := full u (fun e => el (e ▸ um))
    (fun e => extOff _ um (e.symm ▸ ax)) (fun e => extOff _ um (e.symm ▸ bx))
  have degs := sum_sdiff inc (f:=fun v => G.degree v)
  have sp : (∑ v∈P,G.degree v)=14 := by simp [P,ne,da,db]
  rw [sum_congr rfl fq,sum_const,Nat.nsmul_eq_mul,qq,sp] at degs
  have hit (z) (zm : z∈E) : a∈N G z ∧ b∈N G z := by
    have tr := transfer G A {z} (Finset.disjoint_singleton_right.mpr (extOff z zm)) ia
      (fun v vm w wm => by rw [mem_singleton.mp vm,mem_singleton.mp wm]; exact G.loopless.irrefl _)
    rw [sum_singleton,sum_singleton,highE _ zm,mass,←degs] at tr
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
  exact bad (two_exterior G sat.prop mass A P ia (by omega) pp.le zw (extOff _ zm) (extOff _ wm)
      (by rw [highE _ zm]; decide) (by rw [highE _ wm]; decide) (sub _ zm) (sub _ wm))

private theorem singleton_shape (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (types : 14≤(univ.image (fun v => G.neighborFinset v)).card) (l a b : V)
    (ne : a≠b) (dl : G.degree l=4) (da : G.degree a=7) (db : G.degree b=7)
    (la : ¬G.Adj l a) (lb : ¬G.Adj l b)
    (full : ∀ v,v≠l → v≠a → v≠b → G.degree v=8)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    S G=N G l∪{l,a,b} ∧ (∀ x∈N G l,G.degree x=8) := by
  classical
  let B := N G l
  let L : Finset V := {l,a,b}
  let U := S G\L
  have lone : l≠a := by intro h; subst a; omega
  have ltwo : l≠b := by intro h; subst b; omega
  have lc : L.card=3 := by simp [L,lone,ltwo,ne]
  have bc : B.card=4 := (G.card_neighborFinset_eq_degree _).trans dl
  have dis : Disjoint B L := by
    apply Finset.disjoint_left.mpr
    intro v vb vm; have e := (G.mem_neighborFinset _ _).mp vb
    simp only [L,mem_insert,mem_singleton] at vm; rcases vm with rfl|rfl|rfl
    · exact G.loopless.irrefl _ e
    · exact la e
    · exact lb e
  have eight (x) (h : x∉L) : G.degree x=8 := by
    simp only [L,mem_insert,mem_singleton,not_or] at h; exact full x h.1 h.2.1 h.2.2
  have high (x) (xb : x∈B) := eight x (Finset.disjoint_left.mp dis xb)
  have inside : U⊆B := by
    intro x xu; by_contra xb
    obtain ⟨sx,xL⟩ := mem_sdiff.mp xu
    exact outside_root G sat order mass cap l a b x ne dl da db full (eight x xL) sx (fun m => xb (symN G m)) la lb bad
  obtain ⟨six,par⟩ := singleton_profile G order types
  have count := card_sdiff_add_card_inter (S G) L
  change U.card+_= _ at count
  have sl := card_le_card (show S G∩L⊆L from inter_subset_right)
  have ub := card_le_card inside
  have eq : U=B := by
    apply eq_of_subset_of_card_le inside
    by_contra! small
    have uc : U.card=3 := by omega
    have sc : (S G).card=6 := by omega
    have eq : B∩S G=U := by
      apply Subset.antisymm
      · intro v m; exact mem_sdiff.mpr ⟨(mem_inter.mp m).2,Finset.disjoint_left.mp dis (mem_inter.mp m).1⟩
      · intro v m; exact mem_inter.mpr ⟨inside m,(mem_sdiff.mp m).1⟩
    obtain ⟨k,h⟩ := (par sc).2 l
    have bal := card_sdiff_add_card_inter B (S G)
    rw [eq,uc,bc] at bal; change (B\S G).card=_ at h; omega
  have allL : L⊆S G := by
    by_contra no
    obtain ⟨v,vm,vs⟩ := not_subset.mp no
    -- A nonsingleton seven would have the same row as the other seven.
    have rep : ∃ w,N G w=N G v ∧ w≠v := by by_contra! h; exact vs (mem_filter.mpr ⟨mem_univ _,h⟩)
    obtain ⟨w,row,wv⟩ := rep
    have dw := sameSize G row
    have vw : w∈L := by
      by_contra off; have h := eight w off
      simp only [L,mem_insert,mem_singleton] at vm; rcases vm with rfl|rfl|rfl <;> omega
    simp only [L,mem_insert,mem_singleton] at vm vw
    have different : N G a≠N G b := fun h => bad (FourTwin85.twin_sevens_four_cut_85 G sat order mass cap types l a b ne dl da db h full)
    have n1 : N G l≠N G a := fun h => by have e := sameSize G h; omega
    have n2 : N G l≠N G b := fun h => by have e := sameSize G h; omega
    rcases vm with ev|ev|ev <;> rcases vw with ew|ew|ew <;> simp only [ev,ew] at row dw wv <;>
      first | exact wv rfl | exact n1 row | exact n1 row.symm | exact n2 row | exact n2 row.symm | exact different row | exact different row.symm
  exact ⟨(sdiff_union_of_subset allL).symm.trans (congrArg (·∪L) eq),high⟩

omit [Fintype V] in
private theorem incidence_eq (v w : V) : edge G v w=(if G.Adj v w then 1 else 0) := rfl

private theorem independent_core_impossible (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (l a b t : V) (dl : G.degree l=4) (da : G.degree a=7) (db : G.degree b=7)
    (dt : G.degree t=8) (ne : a≠b) (ab : ¬G.Adj a b) (fullB : ∀ v∈N G l,G.degree v=8)
    (toff : t∉N G l)
    (C : Finset V) (cover : C=insert t (insert b (insert a (insert l (N G l)))))
    (parity : ∀ v,∃ k,G.degree v=(mask G C v).card+2*k)
    (full : ∀ v,v≠l → v≠a → v≠b → G.degree v=8)
    (odd : (G.induce (C : Set V)).edgeFinset.card%2=1) : False := by
  classical
  let B := N G l
  let d (v : V) := (mask G B v).card
  let c (v : V) := (mask G C v).card
  have bs : B.card=4 := (G.card_neighborFinset_eq_degree _).trans dl
  have al : a≠l := by intro h; subst a; omega
  have bl : b≠l := by intro h; subst b; omega
  have tl : t≠l := by intro h; subst t; omega
  have ta : t≠a := by intro h; subst t; omega
  have tb : t≠b := by intro h; subst t; omega
  have ao : a∉B := fun m => by have := fullB a m; omega
  have bo : b∉B := fun m => by have := fullB b m; omega
  have lo : l∉B := by simp [B,N]
  have ha : a∉insert l B := by simp [al,ao]
  have hb : b∉insert a (insert l B) := by simp [ne.symm,bl,bo]
  have ht : t∉insert b (insert a (insert l B)) := by simp [ta,tb,tl,show t∉B from toff]
  have localDeg (v) : c v=d v+edge G v l+edge G v a+edge G v b+edge G v t := by
    dsimp only [c,d]; rw [cover,←edge_sum,←edge_sum,sum_insert ht,sum_insert hb,sum_insert ha,sum_insert lo]
    simp only [incidence_eq,G.adj_comm t v,G.adj_comm b v,G.adj_comm a v,G.adj_comm l v]; omega
  have tnot : ¬G.Adj l t := fun e => toff ((G.mem_neighborFinset _ _).mpr e)
  have anot : ¬G.Adj l a := fun e => ao ((G.mem_neighborFinset _ _).mpr e)
  have bnot : ¬G.Adj l b := fun e => bo ((G.mem_neighborFinset _ _).mpr e)
  have ab' : ¬G.Adj b a := fun e => ab e.symm
  have zeroLeaf (v) (vm : v∈B) : d v=0 := by
    have emp : mask G B v=∅ := eq_empty_iff_forall_notMem.mpr fun w m => neighbor_independent G sat.prop l v w vm
      (mem_inter.mp m).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)
    simp [d,emp]
  have leaf (v) (vm : v∈B) : c v=1+(edge G v a+edge G v b+edge G v t) := by
    have e : edge G v l=1 := by simp [incidence_eq,((G.mem_neighborFinset _ _).mp vm).symm]
    have h := localDeg v; rw [zeroLeaf _ vm,e] at h; omega
  have leaves := sum_congr (s₁:=B) rfl leaf
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,edge_sum,edge_sum,edge_sum,sum_const,Nat.nsmul_eq_mul,bs] at leaves
  change (∑ v∈B,c v)=4*1+(d a+d b+d t) at leaves
  choose k hk using parity
  have global := sum_congr (s₁:=B) rfl (fun v _ => hk v)
  rw [sum_congr rfl fullB,sum_const,Nat.nsmul_eq_mul,bs,sum_add_distrib,←mul_sum] at global
  change 4*8=(∑ v∈B,c v)+2*∑ v∈B,k v at global
  have d0 : d l=4 := by simpa only [d,mask,B,N,inter_self] using bs
  have cl : c l=4 := by simpa [incidence_eq,anot,bnot,tnot,d0] using localDeg l
  have ca : c a=d a+edge G a t := by simpa [incidence_eq,ab,show ¬G.Adj a l from fun e => anot e.symm] using localDeg a
  have cb : c b=d b+edge G b t := by simpa [incidence_eq,ab',show ¬G.Adj b l from fun e => bnot e.symm] using localDeg b
  have ct : c t=d t+edge G a t+edge G b t := by
    simpa [incidence_eq,G.adj_comm t a,G.adj_comm t b,show ¬G.Adj t l from fun e => tnot e.symm] using localDeg t
  have vol := FiveHighParts.induced_volume G C
  change (∑ v∈C,c v)=2*_ at vol
  rw [cover,sum_insert ht,sum_insert hb,sum_insert ha,sum_insert lo,leaves,cl,ca,cb,ct] at vol
  rw [cover] at odd
  have bound (v w : V) : edge G v w≤1 := by rw [incidence_eq]; split <;> decide
  have et : edge G a t+edge G b t=1 := by have := bound a t; have := bound b t; omega
  have link : G.Adj a t ∨ G.Adj b t := by by_contra! h; simp [incidence_eq,h.1,h.2] at et
  have one (v) (vm : v∈B) : edge G v a+edge G v b+edge G v t=1 := by
    have lim (p q : V) (pq : G.Adj p q) : edge G v p+edge G v q≤1 := by
      by_cases vp : G.Adj v p <;> by_cases vq : G.Adj v q
      · exact False.elim (neighbor_independent G sat.prop v p q ((G.mem_neighborFinset _ _).mpr vp) ((G.mem_neighborFinset _ _).mpr vq) pq)
      all_goals simp [incidence_eq,vp,vq]
    have ev := hk v; change G.degree v=c v+2*k v at ev; rw [fullB v vm,leaf v vm] at ev
    rcases link with h|h
    · have := lim a t h; have := bound v b; omega
    · have := lim b t h; have := bound v a; omega
  have rows := sum_congr (s₁:=B) rfl one
  rw [sum_add_distrib,sum_add_distrib,edge_sum,edge_sum,edge_sum,sum_const,Nat.nsmul_eq_mul,bs] at rows
  change d a+d b+d t=4*1 at rows
  have pa := hk a; have pb := hk b; have pt := hk t
  change G.degree a=c a+2*k a at pa; change G.degree b=c b+2*k b at pb; change G.degree t=c t+2*k t at pt
  have apos : 0<d a := meets_four G sat l a al.symm ao
  have bpos : 0<d b := meets_four G sat l b bl.symm bo
  have tpos : 0<d t := meets_four G sat l t tl.symm toff
  have t1 : d t=1 := by omega
  have common := meets_four G sat a b ne (fun m => ab ((G.mem_neighborFinset _ _).mp m))
  obtain ⟨w,wm⟩ := card_pos.mp common
  have wa := (G.mem_neighborFinset _ _).mp (mem_inter.mp wm).2
  have wb := (G.mem_neighborFinset _ _).mp (mem_inter.mp wm).1
  have wout : w∉B := by
    intro m; have u := one w m; simp [incidence_eq,wa.symm,wb.symm] at u; omega
  have wl : w≠l := fun e => anot (e ▸ wa.symm)
  have wt : ¬G.Adj w t := by
    intro e; rcases link with at'|bt'
    · exact neighbor_independent G sat.prop w a t ((G.mem_neighborFinset _ _).mpr wa.symm) ((G.mem_neighborFinset _ _).mpr e) at'
    · exact neighbor_independent G sat.prop w b t ((G.mem_neighborFinset _ _).mpr wb.symm) ((G.mem_neighborFinset _ _).mpr e) bt'
  have sub : mask G B w⊆mask G B t := by
    intro v m; obtain ⟨vw,vB⟩ := mem_inter.mp m
    have vanish (p) (wp : G.Adj w p) : ¬G.Adj v p := neighbor_independent G sat.prop w v p vw ((G.mem_neighborFinset _ _).mpr wp)
    have u := one v vB
    by_cases vt : G.Adj v t
    · exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr vt.symm,vB⟩
    · simp [incidence_eq,vanish a wa.symm,vanish b wb.symm,vt] at u
  have capw : d w≤d t := card_le_card sub
  have posw : 0<d w := meets_four G sat l w wl.symm wout
  have degw := full w wl wa.ne.symm wb.ne.symm
  have cw := localDeg w
  have wnot : ¬G.Adj w l := fun h => wout ((G.mem_neighborFinset _ _).mpr h.symm)
  simp [incidence_eq,wnot,wt,wa.symm,wb.symm] at cw
  have pw := hk w; change G.degree w=c w+2*k w at pw
  omega

/-- When the degree-four vertex misses both sevens the graph has a cut losing at most seventeen edges. -/
theorem separated_four_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (types : 14≤(univ.image (fun v => G.neighborFinset v)).card) (l a b : V)
    (dl : G.degree l=4) (da : G.degree a=7) (db : G.degree b=7) (ne : a≠b) (la0 : ¬G.Adj l a) (lb0 : ¬G.Adj l b)
    (full : ∀ v,v≠l → v≠a → v≠b → G.degree v=8) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_cases ab : G.Adj a b
  · exact FourSevens85.adjacent_sevens_four_cut_85 G sat order mass cap types l a b dl da db ab full
  by_contra bad
  obtain ⟨sing,high⟩ := singleton_shape G sat order mass cap types l a b ne dl da db la0 lb0 full bad
  let B := N G l
  have lb : l∉B := by simp [B,N]
  have ab' : a∉B := fun m => by have := high a m; omega
  have bb : b∉B := fun m => by have := high b m; omega
  have la : l≠a := by intro h; subst a; omega
  have ln : l≠b := by intro h; subst b; omega
  have el : S G=insert b (insert a (insert l B)) := by rw [sing]; ext v; simp [B]; tauto
  have ha : a∉insert l B := by simp [ab',la.symm]
  have hb : b∉insert a (insert l B) := by simp [bb,ln.symm,ne.symm]
  have sc : (S G).card=7 := by
    rw [el,card_insert_of_notMem hb,card_insert_of_notMem ha,card_insert_of_notMem lb,
      show B.card=4 from (G.card_neighborFinset_eq_degree _).trans dl]
  obtain ⟨t,toff,pairs⟩ := FourSevens85.seven_singletons_pairs G order types sc
  change t∉S G at toff
  let C := insert t (S G)
  let P := Cᶜ
  change ∀ Y∈P.image (N G),(P.filter fun v => N G v=Y).card=2 at pairs
  have cs : C.card=8 := by rw [show C=insert t (S G) from rfl,card_insert_of_notMem toff,sc]
  have pc : P.card=14 := by rw [show P=Cᶜ from rfl,card_compl,order,cs]
  have tlow (v) (vm : v∉S G) : G.degree v=8 := by
    rw [sing] at vm
    simp only [mem_union,mem_insert,mem_singleton,not_or] at vm
    exact full v vm.2.1 vm.2.2.1 vm.2.2.2
  have highP (v) (vm : v∈P) : G.degree v=8 := tlow v (fun m => mem_compl.mp vm (mem_insert_of_mem m))
  obtain ⟨D,_,ep,twice⟩ := OneTriple85.pair_representatives G P pairs
  have deg (v) : G.degree v=(mask G C v).card+(mask G P v).card := by
    rw [←mask_add G v C P disjoint_compl_right,show C∪P=univ from union_compl C]; simp [mask]
  have degrees := sum_congr (s₁:=P) rfl (fun v _ => deg v)
  rw [sum_congr rfl highP,sum_const,Nat.nsmul_eq_mul,pc,sum_add_distrib] at degrees
  have vol := volume_union G C P disjoint_compl_right
  rw [show C∪P=univ from union_compl _,sum_congr rfl (fun v _ => show (mask G univ v).card=G.degree v by simp [mask]),
    G.sum_degrees_eq_twice_card_edges,mass] at vol
  have pv := FiveHighParts.induced_volume G P
  have cv := FiveHighParts.induced_volume G C
  change (∑ x∈P,(mask G P x).card)=2*(G.induce (P : Set V)).edgeFinset.card at pv
  change (∑ x∈C,(mask G C x).card)=2*(G.induce (C : Set V)).edgeFinset.card at cv
  have odd : (G.induce (C : Set V)).edgeFinset.card%2=1 := by omega
  exact independent_core_impossible G sat l a b t dl da db (tlow t toff) ne ab high
    (fun m => toff (sing.symm ▸ mem_union_left _ m))
    C (congrArg (insert t) el) (fun v => ⟨_,(deg v).trans (congrArg (_+·) (twice v))⟩) full odd

#print axioms separated_four_cut_85

/-- Any remaining obstruction of minimum degree four has an edge from its
degree-four vertex to one of the two distinct, nonadjacent seven-rows. -/
theorem four_meets_seven_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (types : 14≤(univ.image (fun v => G.neighborFinset v)).card) (l : V) (dl : G.degree l=4)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    ∃ a b,a≠b ∧ G.degree a=7 ∧ G.degree b=7 ∧ ¬G.Adj a b ∧
      G.neighborFinset a≠G.neighborFinset b ∧ (G.Adj l a ∨ G.Adj l b) ∧
      ∀ v,v≠l → v≠a → v≠b → G.degree v=8 := by
  obtain ⟨a,b,ne,da,db,ab,rows,full⟩ := FourTwin85.distinct_sevens_at_four_85 G sat order mass cap types l dl bad
  refine ⟨a,b,ne,da,db,ab,rows,?_,full⟩
  by_contra! none
  exact bad (separated_four_cut_85 G sat order mass cap types l a b dl da db ne none.1 none.2 full)

#print axioms four_meets_seven_85
end Erdos23AdjacentNine.FourSeparate85
