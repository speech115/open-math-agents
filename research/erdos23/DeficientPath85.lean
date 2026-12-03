import SixSeven85

/-! Two-colour cuts when the three deficient vertices span a path. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.DeficientPath85
open private N symN totalDeficit from Deficit85
open private mask mask_disjoint mask_add transfer shift_into neighbor_independent Independent volume_union volume_peel independent_zero loss_by_sides insert_independent_vertex from AdjacentNine
open private minimum_loss from ExchangeTwins85
open private meets_four from FourSevens85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Selecting two copies of the exchanged row leaves ten residual vertices.
The counts hold for any degree of the removed vertex. -/
theorem path_exchange_residual (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (x p z : V) (dx : G.degree x=8) (dz : G.degree z=8)
    (px : p∈G.neighborFinset x) (pz : G.Adj p z)
    (common : G.neighborFinset z∩G.neighborFinset x={p})
    (pair : 2≤(univ.filter fun v => G.neighborFinset v=insert z ((G.neighborFinset x).erase p)).card) :
    let A := G.neighborFinset x
    let D := A∪{z}
    ∃ J : Finset V,
      let W := G.neighborFinset p∩J
      let Z := G.neighborFinset z∩J
      J.card=10 ∧ J⊆Dᶜ ∧ W.card+2=G.degree p ∧ Z.card=5 ∧
      (∀ v,v∉D → G.degree v≠8 → v∈J) ∧
      (∀ v∈J,(G.neighborFinset v∩J).card+(G.neighborFinset v∩D).card=G.degree v) ∧
      (∀ h∈J\(W∪Z),1≤(G.neighborFinset h∩W).card) ∧
      (∑ v∈J,(G.neighborFinset v∩J).card)+2=lossOn G univ (fun v => decide (v∈D)) := by
  classical
  intro A D
  obtain ⟨T,subset,tc⟩ := exists_subset_card_eq pair
  let F := insert x T
  let J := Dᶜ\F
  let W := N G p∩J
  let Z := N G z∩J
  let H := J\(W∪Z)
  have tri := sat.prop
  have ac : A.card=8 := (G.card_neighborFinset_eq_degree x).trans dx
  have seven : (A.erase p).card=7 := by rw [card_erase_of_mem px,ac]
  have ia : Independent G A := fun v vm w wm => neighbor_independent G tri x v w vm wm
  have za : z∉A := fun m => ia p px z m pz
  have az : Disjoint A {z} := Finset.disjoint_left.mpr fun _ m h => za (mem_singleton.mp h ▸ m)
  have iz : Independent G {z} := fun v vm w wm => by
    rw [mem_singleton.mp vm,mem_singleton.mp wm]; exact G.loopless.irrefl _
  have row (u) (um : u∈T) : N G u=insert z (A.erase p) := (mem_filter.mp (subset um)).2
  have xz : x≠z := by
    intro e; subst z
    have all : A∩A={p} := common
    rw [inter_self] at all
    have h := congrArg card all; rw [card_singleton,ac] at h; omega
  have xo : x∈Dᶜ := by simp [D,A,xz]
  have xT : x∉T := fun m => za (show z∈N G x from (row x m).symm ▸ mem_insert_self _ _)
  have pz' : p≠z := pz.ne
  have zo : z∈D := mem_union_right _ (mem_singleton_self _)
  have pd : p∈D := mem_union_left _ px
  have zd (v) (vm : v∈T) : z∈N G v := (row _ vm).symm ▸ mem_insert_self _ _
  have noP (v) (vm : v∈T) : p∉N G v := by rw [row _ vm]; simp [pz']
  have subF : F⊆Dᶜ := by
    intro v vm
    rcases mem_insert.mp vm with rfl|vt
    · exact xo
    apply mem_compl.mpr
    intro vd
    rcases mem_union.mp vd with va|vz
    · have subQ : A.erase p⊆A∩N G v := fun q m => mem_inter.mpr
        ⟨mem_of_mem_erase m,(row _ vt).symm ▸ mem_insert_of_mem m⟩
      obtain ⟨w,wm⟩ := card_pos.mp (show 0<(A.erase p).card by omega)
      exact ia v va w (mem_of_mem_erase wm) ((G.mem_neighborFinset _ _).mp (mem_inter.mp (subQ wm)).2)
    · exact G.loopless.irrefl z ((G.mem_neighborFinset _ _).mp (show z∈N G z from mem_singleton.mp vz ▸ zd v vt))
  have rowSub (v) (vm : v∈F) : N G v⊆D := by
    rcases mem_insert.mp vm with rfl|vt
    · exact subset_union_left
    rw [row _ vt]
    exact insert_subset zo ((erase_subset _ _).trans subset_union_left)
  have fullF (v) (vm : v∈F) : G.degree v=8 := by
    rcases mem_insert.mp vm with rfl|vt
    · exact dx
    rw [←G.card_neighborFinset_eq_degree,show G.neighborFinset v=insert z (A.erase p) from row v vt,
      card_insert_of_notMem (fun h => za (mem_of_mem_erase h)),seven]
  have pD : N G p∩D={z} := by
    apply Subset.antisymm
    · intro w wm; rcases mem_union.mp (mem_inter.mp wm).2 with h|h
      · exact False.elim (ia p px w h ((G.mem_neighborFinset _ _).mp (mem_inter.mp wm).1))
      · exact h
    · exact singleton_subset_iff.mpr (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr pz,zo⟩)
  have zD : N G z∩D={p} := by
    change N G z∩(A∪{z})={p}
    rw [inter_union_distrib_left,show N G z∩A={p} from common]
    simp [N]
  have pf : N G p∩F={x} := by
    apply Subset.antisymm
    · intro v m; exact mem_singleton.mpr ((mem_insert.mp (mem_inter.mp m).2).resolve_right
        (fun vt => noP _ vt (symN G (mem_inter.mp m).1)))
    · exact singleton_subset_iff.mpr (mem_inter.mpr ⟨symN G px,mem_insert_self _ _⟩)
  have zf : N G z∩F=T := by
    apply Subset.antisymm
    · intro v m; rcases mem_insert.mp (mem_inter.mp m).2 with h|h
      · exact False.elim (za (symN G (h ▸ (mem_inter.mp m).1)))
      · exact h
    · exact fun v vt => mem_inter.mpr ⟨symN G (zd _ vt),mem_insert_of_mem vt⟩
  have counts (v) : (N G v∩J).card+(N G v∩F).card+(N G v∩D).card=G.degree v := by
    have partition : J∪F=Dᶜ := sdiff_union_of_subset subF
    have a := mask_add G v J F sdiff_disjoint
    have b := mask_add G v Dᶜ D disjoint_compl_left
    rw [partition] at a; rw [show Dᶜ∪D=univ by rw [union_comm,union_compl],show (mask G univ v).card=G.degree v by simp [mask]] at b
    exact (congrArg (·+(N G v∩D).card) a.symm).trans b.symm
  have wc := counts p
  rw [pf,pD,card_singleton,card_singleton] at wc
  have zc := counts z
  rw [zf,zD,card_singleton,dz] at zc
  change W.card+1+1=G.degree p at wc
  change Z.card+T.card+1=8 at zc
  have hits (h) (hm : h∈H) : 1≤(mask G W h).card := by
    obtain ⟨hj,no⟩ := mem_sdiff.mp hm
    have hd := mem_compl.mp (mem_sdiff.mp hj).1
    have hp : h∉N G p := fun m => no (mem_union_left _ (mem_inter.mpr ⟨m,hj⟩))
    have hz : h∉N G z := fun m => no (mem_union_right _ (mem_inter.mpr ⟨m,hj⟩))
    obtain ⟨y,ym⟩ := card_pos.mp (meets_four G sat p h (fun e => hd (e ▸ pd)) hp)
    obtain ⟨yh,yp⟩ := mem_inter.mp ym
    have yd : y∉D := by
      intro m
      rcases mem_union.mp m with ya|yz
      · exact neighbor_independent G sat.prop x p y px ya ((G.mem_neighborFinset _ _).mp yp)
      · exact hz (mem_singleton.mp yz ▸ symN G yh)
    have yf : y∉F := fun m => hd (rowSub y m (symN G yh))
    exact card_pos.mpr ⟨y,mem_inter.mpr ⟨yh,mem_inter.mpr ⟨yp,mem_sdiff.mpr ⟨mem_compl.mpr yd,yf⟩⟩⟩⟩
  have fc : F.card=3 := by rw [show F=insert x T from rfl,card_insert_of_notMem xT,tc]
  have dc : D.card=9 := by rw [show D=A∪{z} from rfl,card_union_of_disjoint az,ac,card_singleton]
  have jc : J.card=10 := by
    change (Dᶜ\F).card=10
    rw [card_sdiff_of_subset subF,card_compl,order,dc,fc]
  have outside : J⊆Dᶜ := sdiff_subset
  have rowJ (v) (vm : v∈J) : (N G v∩J).card+(N G v∩D).card=G.degree v := by
    have empty : N G v∩F=∅ := eq_empty_iff_forall_notMem.mpr fun w m =>
      mem_compl.mp (outside vm) (rowSub w (mem_inter.mp m).2 (symN G (mem_inter.mp m).1))
    simpa only [empty,card_empty,add_zero] using counts v
  have one : (mask G A z).card=1 := by change (N G z∩N G x).card=1; rw [common,card_singleton]
  have inside := volume_union G A {z} az
  rw [independent_zero G A ia,independent_zero G {z} iz,sum_singleton,one] at inside
  have empty (S : Finset V) (sub : S⊆Dᶜ) (v) (vf : v∈F) : (mask G S v).card=0 :=
    card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun w wm =>
      mem_compl.mp (sub (mem_inter.mp wm).2) (rowSub v vf (mem_inter.mp wm).1))
  have peel := volume_peel G J F sdiff_disjoint
  rw [show J∪F=Dᶜ from sdiff_union_of_subset subF,sum_congr rfl (empty F subF),sum_const_zero,
    sum_congr rfl (empty Dᶜ (Subset.rfl)),sum_const_zero] at peel
  have loss := loss_by_sides G D
  change (∑ v∈D,(mask G D v).card)=_ at inside
  refine ⟨J,jc,outside,(show W.card+2=G.degree p by omega),(show Z.card=5 by omega),?_,rowJ,hits,?_⟩
  · exact fun v vd deg => mem_sdiff.mpr ⟨mem_compl.mpr vd,fun vf => deg (fullF v vf)⟩
  · change (∑ v∈J,(mask G J v).card)+2=_
    omega

#print axioms path_exchange_residual

/-- A ten-vertex residual graph forces a cut for any deficient path centre. -/
theorem path_exchange_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85)
    (x p q z : V) (dx : G.degree x=8) (dp : 5≤G.degree p) (pmax : G.degree p≤7)
    (dq : G.degree q≤7) (dz : G.degree z=8) (px : p∈G.neighborFinset x) (qx : q∉G.neighborFinset x)
    (pz : G.Adj p z) (pq : G.Adj p q) (weight : (∑ v∈G.neighborFinset x,G.degree v)+G.degree q=66)
    (full : ∀ v,v∉G.neighborFinset x → v≠q → G.degree v=8)
    (common : G.neighborFinset z∩G.neighborFinset x={p})
    (pair : 2≤(univ.filter fun v => G.neighborFinset v=insert z ((G.neighborFinset x).erase p)).card) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let A := N G x
  let D := A∪{z}
  let Y := D.erase p
  obtain ⟨J,jc,outside,wc,zc,includeLow,rows,hits,volume⟩ :=
    path_exchange_residual G sat order x p z dx dz px pz common pair
  let W := N G p∩J
  let Z := N G z∩J
  let H := J\(W∪Z)
  change J⊆Dᶜ at outside
  change W.card+2=G.degree p at wc
  change Z.card=5 at zc
  change ∀ h∈H,1≤(mask G W h).card at hits
  change ∀ v∈J,(mask G J v).card+(mask G D v).card=G.degree v at rows
  change (∑ v∈J,(mask G J v).card)+2=lossOn G univ (fun v => decide (v∈D)) at volume
  have ia : Independent G A := fun i im j jm => neighbor_independent G sat.prop x i j im jm
  have za : z∉A := fun m => ia p px z m pz
  have az : Disjoint A {z} := Finset.disjoint_left.mpr fun _ m h => za (mem_singleton.mp h ▸ m)
  have single (v : V) : Independent G {v} := by
    intro a am b bm; rw [mem_singleton.mp am,mem_singleton.mp bm]; exact G.loopless.irrefl _
  have base := transfer G A {z} az ia (single z)
  have one : (mask G A z).card=1 := by change (N G z∩N G x).card=1; rw [common,card_singleton]
  change (∑ v∈A,G.degree v)+G.degree q=66 at weight
  rw [sum_singleton,sum_singleton,one,dz,mass] at base
  change lossOn G univ (fun v => decide (v∈D))+_= _ at base
  have qz : q≠z := by rintro rfl; omega
  have qj := includeLow q (by simpa [A,qz] using qx) (by omega)
  have qw : q∈W := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr pq,qj⟩
  have ws : W⊆J := inter_subset_right
  have zs : Z⊆J := inter_subset_right
  have wz : Disjoint W Z := Finset.disjoint_left.mpr fun i wi zi => neighbor_independent G sat.prop i p z
    (symN G (mem_inter.mp wi).1) (symN G (mem_inter.mp zi).1) pz
  have iw : Independent G W := fun a am b bm => neighbor_independent G sat.prop p a b (mem_inter.mp am).1 (mem_inter.mp bm).1
  have iz : Independent G Z := fun a am b bm => neighbor_independent G sat.prop z a b (mem_inter.mp am).1 (mem_inter.mp bm).1
  have high (v) (vj : v∈J) := full v (fun m => mem_compl.mp (outside vj) (mem_union_left _ m))

  -- Deleting W leaves the five independent vertices Z and at most two further vertices.
  let K := Z∪H
  have hs : H⊆J := sdiff_subset
  have wh : Disjoint W H := Finset.disjoint_left.mpr fun i wi hi => (mem_sdiff.mp hi).2 (mem_union_left _ wi)
  have zh : Disjoint Z H := Finset.disjoint_left.mpr fun i zi hi => (mem_sdiff.mp hi).2 (mem_union_right _ zi)
  have wk : Disjoint W K := disjoint_union_right.mpr ⟨wz,wh⟩
  have join : W∪K=J := by
    rw [show W∪K=(W∪Z)∪H from (union_assoc _ _ _).symm,union_sdiff_of_subset (union_subset ws zs)]
  have hc : H.card+G.degree p=7 := by
    rw [show H=J\(W∪Z) from rfl,card_sdiff_of_subset (union_subset ws zs),card_union_of_disjoint wz,jc,zc]
    omega
  have fullH (v) (vh : v∈H) : G.degree v=8 := high v (hs vh) (fun e => Finset.disjoint_left.mp wh qw (e ▸ vh))
  have kVol := volume_union G Z H zh
  change (∑ i∈K,(mask G K i).card)=_ at kVol
  rw [independent_zero G Z iz,zero_add] at kVol
  have kBound : 7*G.degree p+(∑ i∈K,(mask G K i).card)≤50 := by
    by_cases empty : H=∅
    · rw [empty,sum_empty,sum_empty] at kVol
      omega
    by_cases ih : Independent G H
    · have minHits := sum_le_sum hits
      rw [sum_const,Nat.nsmul_eq_mul,mul_one] at minHits
      have rowSum := sum_congr (s₁:=H) rfl (fun v vm => rows v (hs vm))
      rw [sum_add_distrib,sum_congr rfl fullH,sum_const,Nat.nsmul_eq_mul] at rowSum
      have dis : Disjoint D H := Finset.disjoint_left.mpr fun _ di hi => mem_compl.mp (outside (hs hi)) di
      have move := shift_into G D H dis ih
      rw [sum_congr rfl fullH,sum_const,Nat.nsmul_eq_mul] at move
      have min := minimum_loss G bad (D∪H)
      have count (i : V) : (mask G J i).card=(mask G W i).card+((mask G Z i).card+(mask G H i).card) := by
        rw [←join,mask_add G i W K wk,show K=Z∪H from rfl,mask_add G i Z H zh]
      have split := sum_congr (s₁:=H) rfl (fun i _ => count i)
      simp only [sum_add_distrib,independent_zero G H ih,add_zero] at split kVol
      have pos := card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
      omega
    · obtain ⟨i,im,j,jm,edge⟩ : ∃ i∈H,∃ j∈H,G.Adj i j := by by_contra! no; exact ih no
      have eq : ({i,j} : Finset V)=H := eq_of_subset_of_card_le (insert_subset im (singleton_subset_iff.mpr jm))
        (by rw [card_pair edge.ne]; omega)
      have inner (a b : V) (e : G.Adj a b) : (mask G {a,b} a).card=1 := by
        change (G.neighborFinset a∩{a,b}).card=1
        have m := (G.mem_neighborFinset _ _).mpr e
        simp [inter_insert_of_notMem,m,inter_singleton_of_mem]
      have no := card_le_card (union_subset (show mask G Z i⊆Z from inter_subset_right) (show mask G Z j⊆Z from inter_subset_right))
      rw [card_union_of_disjoint (mask_disjoint G sat.prop Z edge),zc] at no
      have inside : (∑ v∈H,(mask G H v).card)=2 := by
        rw [←eq,sum_pair edge.ne,inner i j edge,show ({i,j}:Finset V)={j,i} from pair_comm i j,inner j i edge.symm]
      have count := congrArg card eq
      rw [card_pair edge.ne] at count
      rw [inside,←eq,sum_pair edge.ne] at kVol
      omega
  -- For the cut with side Y ∪ W, the preceding bound gives at least 68 crossing edges.
  have sumW := volume_peel G K W wk.symm
  rw [union_comm K W,join,independent_zero G W iw,add_zero] at sumW
  have totalW := sum_erase_add W (fun i => G.degree i) qw
  rw [sum_congr rfl (fun i (m : i∈W.erase q) => high i (ws (mem_of_mem_erase m)) (ne_of_mem_erase m)),
    sum_const,Nat.nsmul_eq_mul,card_erase_of_mem qw] at totalW
  have pd : p∈D := mem_union_left _ px
  have totD : (∑ v∈D,G.degree v)+G.degree q=74 := by
    rw [show D=A∪{z} from rfl,sum_union az,sum_singleton,dz]
    omega
  have totY := sum_erase_add D (fun i => G.degree i) pd
  change (∑ i∈Y,G.degree i)+G.degree p=_ at totY
  have iy : Independent G Y := by
    intro a am b bm edge
    obtain ⟨an,ad⟩ := mem_erase.mp am
    obtain ⟨bn,bd⟩ := mem_erase.mp bm
    rcases mem_union.mp ad with aa|ae <;> rcases mem_union.mp bd with ba|be
    · exact ia _ aa _ ba edge
    · exact an (mem_singleton.mp (common ▸ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (mem_singleton.mp be ▸ edge.symm),aa⟩ : a∈N G z∩A)))
    · exact bn (mem_singleton.mp (common ▸ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (mem_singleton.mp ae ▸ edge),ba⟩ : b∈N G z∩A)))
    · exact edge.ne ((mem_singleton.mp ae).trans (mem_singleton.mp be).symm)
  have yd : Disjoint Y {p} := Finset.disjoint_left.mpr fun _ ym e => (ne_of_mem_erase ym) (mem_singleton.mp e)
  have singleP (w) (wm : w∈W) : (mask G {p} w).card=1 := by
    change (N G w∩{p}).card=1
    rw [inter_eq_right.mpr (singleton_subset_iff.mpr (symN G (mem_inter.mp wm).1)),card_singleton]
  have rowW (w) (wm : w∈W) : (mask G J w).card+((mask G Y w).card+1)=G.degree w := by
    have decomp := mask_add G w Y {p} yd
    rw [show Y∪{p}=D by rw [union_singleton,insert_erase pd],singleP w wm] at decomp
    rw [←decomp]; exact rows w (ws wm)
  have rowTotal := sum_congr (s₁:=W) rfl rowW
  simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,mul_one] at rowTotal
  have yw : Disjoint Y W := Finset.disjoint_left.mpr fun _ ym wm => mem_compl.mp (outside (ws wm)) (mem_of_mem_erase ym)
  have cut := transfer G Y W yw iy iw
  rw [mass] at cut
  exact bad ⟨fun v => decide (v∈Y∪W),by omega⟩

#print axioms path_exchange_cut_85

/-- For any choice of centre among the three deficient vertices, a
hypothetical obstruction exchanges a leaf for an exterior full vertex. -/
theorem deficient_path_exchange_567_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ w,G.degree w≤8)
    (types : 14≤(univ.image (fun w => G.neighborFinset w)).card) (u v t q a b : V)
    (du : G.degree u=5) (dv : G.degree v=6) (dt : G.degree t=7)
    (labels : ({q,a,b} : Finset V)={u,v,t}) (ab : a≠b) (qa : G.Adj q a) (qb : G.Adj q b)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    ∃ x p z,G.degree x=8 ∧ G.degree z=8 ∧ p∈({a,b} : Finset V) ∧ G.Adj p q ∧
      q∉G.neighborFinset x ∧ p∈G.neighborFinset x ∧ G.Adj p z ∧
      (∑ i∈G.neighborFinset x,G.degree i)=48+G.degree a+G.degree b ∧
      (∀ w,w∉G.neighborFinset x → w≠q → G.degree w=8) ∧
      G.neighborFinset z∩G.neighborFinset x={p} ∧
      2≤(univ.filter fun y => G.neighborFinset y=insert z ((G.neighborFinset x).erase p)).card := by
  classical
  have uv : u≠v := by rintro rfl; omega
  have ut : u≠t := by rintro rfl; omega
  have vt : v≠t := by rintro rfl; omega
  have full (w) (wu : w≠u) (wv : w≠v) (wt : w≠t) : G.degree w=8 := by
    have lim := sum_le_sum_of_subset_of_nonneg (f:=fun i => 8-G.degree i)
      (show ({w,u,v,t} : Finset V)⊆univ from subset_univ _) (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert (by simp [wu,wv,wt]),sum_insert (by simp [uv,ut]),sum_insert (by simpa using vt),
      sum_singleton,du,dv,dt,totalDeficit G order mass cap] at lim
    have top := cap w; omega
  obtain ⟨x,dx,unique,hit⟩ := PathLow85.double_contact_567_85 G sat order mass cap types u v t du dv dt full bad
  let A := N G x
  let L : Finset V := {q,a,b}
  have hitL : 2≤(A∩L).card := by simpa only [L,labels] using hit
  have ia : Independent G A := fun i im j jm => neighbor_independent G sat.prop x i j im jm
  have qx : q∉A := by
    intro m
    have sub : A∩L⊆{q} := by
      intro w wm
      rcases mem_insert.mp (mem_inter.mp wm).2 with e|s
      · exact mem_singleton.mpr e
      rcases mem_insert.mp s with e|s
      · exact (ia q m a (e ▸ (mem_inter.mp wm).1) qa).elim
      · exact (ia q m b (mem_singleton.mp s ▸ (mem_inter.mp wm).1) qb).elim
    have k := card_le_card sub; rw [card_singleton] at k; omega
  have sub : A∩L⊆{a,b} := by
    intro w wm
    exact (mem_insert.mp (mem_inter.mp wm).2).resolve_left (fun e => qx (e ▸ (mem_inter.mp wm).1))
  have eq := eq_of_subset_of_card_le sub (by simpa [ab] using hitL)
  have ax : a∈A := (mem_inter.mp (eq.symm ▸ (mem_insert_self a {b}))).1
  have tt : b∈({a,b} : Finset V) := by simp
  have bx : b∈A := (mem_inter.mp (show b∈A∩L from eq.symm ▸ tt)).1
  have ac : A.card=8 := (G.card_neighborFinset_eq_degree x).trans dx
  have acnt : (A∩L).card=2 := by simp [eq,ab]
  obtain ⟨Y,_,keep,eqs,_,_,sharp,pair⟩ :=
    Contact85.repeated_exchange_567_85 G sat order mass cap u v t du dv dt full x dx unique hit bad
  change A\{u,v,t}⊆Y at keep
  rw [←labels] at keep
  have one := sharp (show (A∩{u,v,t}).card=2 by rw [←labels]; exact acnt)
  obtain ⟨p,pm⟩ := card_eq_one.mp (eqs.trans one)
  obtain ⟨z,zm⟩ := card_eq_one.mp one
  change A\Y={p} at pm
  change Y\A={z} at zm
  have ⟨pa,py⟩ := mem_sdiff.mp (show p∈A\Y from pm.symm ▸ mem_singleton_self p)
  have ⟨zy,za⟩ := mem_sdiff.mp (show z∈Y\A from zm.symm ▸ mem_singleton_self z)
  have pl : p∈L := by by_contra n; exact py (keep (mem_sdiff.mpr ⟨pa,n⟩))
  have ps : p∈({a,b} : Finset V) := eq ▸ (mem_inter.mpr ⟨pa,pl⟩ : p∈A∩L)
  have retained {i : V} (im : i∈A) (ip : i≠p) : i∈Y := by
    by_contra n
    exact ip (mem_singleton.mp (pm ▸ (mem_sdiff.mpr ⟨im,n⟩ : i∈A\Y)))
  have row : Y=insert z (A.erase p) := by
    apply Subset.antisymm
    · intro i im; by_cases m : i∈A
      · exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => py (e ▸ im),m⟩)
      · exact mem_insert.mpr (.inl (mem_singleton.mp (zm ▸ (mem_sdiff.mpr ⟨im,m⟩ : i∈Y\A))))
    · exact insert_subset zy (fun i im => retained (mem_of_mem_erase im) (ne_of_mem_erase im))
  obtain ⟨y,ym⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0<2) pair)
  have yr : G.neighborFinset y=Y := (mem_filter.mp ym).2
  have iy : Independent G Y := fun i im j jm => neighbor_independent G sat.prop y i j (yr.symm ▸ im) (yr.symm ▸ jm)
  have overlap : N G z∩A⊆{p} := by
    intro i m
    by_contra n
    have im := retained (mem_inter.mp m).2 (fun e => n (mem_singleton.mpr e))
    exact iy z zy i im ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)
  have pz : G.Adj p z := by
    by_contra no
    have larger := insert_independent_vertex G A ia z (by
      intro i im edge
      have ip := mem_singleton.mp (overlap (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr edge,im⟩))
      exact no (ip ▸ edge.symm))
    have independent : G.IsIndepSet (↑(insert z A) : Set V) := fun _ m _ n _ => larger _ m _ n
    have lim := independent.card_le_indepNum.trans (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad).le
    rw [card_insert_of_notMem za,ac] at lim
    omega
  have common : N G z∩A={p} := Subset.antisymm overlap
    (singleton_subset_iff.mpr (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr pz.symm,pa⟩))
  rw [row] at pair
  have zq : z≠q := by
    intro e
    have ap := mem_singleton.mp (common ▸ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (e ▸ qa),ax⟩ : a∈N G z∩A))
    have bp := mem_singleton.mp (common ▸ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (e ▸ qb),bx⟩ : b∈N G z∩A))
    exact ab (ap.trans bp.symm)
  have high (w) (off : w∉L) : G.degree w=8 := by
    change w∉({q,a,b}:Finset V) at off
    rw [labels] at off
    simp only [mem_insert,mem_singleton,not_or] at off
    exact full w off.1 off.2.1 off.2.2
  have outer (w) (wa : w∉A) (wq : w≠q) : G.degree w=8 :=
    high w (by simp [L,wq,show w≠a from fun e => wa (e.symm ▸ ax),show w≠b from fun e => wa (e.symm ▸ bx)])
  have allHigh (w) (wm : w∈A\L) := high w (mem_sdiff.mp wm).2
  have count := card_sdiff_add_card_inter A L
  have partition : A\L∪(A∩L)=A := by ext w; simp; tauto
  have dis : Disjoint (A\L) (A∩L) := Finset.disjoint_left.mpr fun _ m n => (mem_sdiff.mp m).2 (mem_inter.mp n).2
  have wt := sum_union dis (f:=fun i => G.degree i)
  rw [partition,eq,sum_insert (by simpa using ab),sum_singleton,sum_congr rfl allHigh,sum_const,Nat.nsmul_eq_mul] at wt
  have pq : G.Adj p q := by
    rcases mem_insert.mp ps with e|e
    · exact e.symm ▸ qa.symm
    · exact (mem_singleton.mp e).symm ▸ qb.symm
  exact ⟨x,p,z,dx,outer z za zq,ps,pq,qx,pa,pz,(by change (∑ i∈A,G.degree i)=_; omega),outer,common,pair⟩

#print axioms deficient_path_exchange_567_85

/-- In the (5,6,7) profile, any two edges among the deficient vertices
force a cut with at most seventeen monochromatic edges. -/
theorem deficient_path_cut_567_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ w,G.degree w≤8)
    (types : 14≤(univ.image (fun w => G.neighborFinset w)).card) (u v t : V)
    (du : G.degree u=5) (dv : G.degree v=6) (dt : G.degree t=7)
    (path : (G.Adj u v ∧ G.Adj u t) ∨ (G.Adj v u ∧ G.Adj v t) ∨ (G.Adj t u ∧ G.Adj t v)) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  have solve (q a b : V) (labels : ({q,a,b}:Finset V)={u,v,t}) (ab : a≠b) (qa : G.Adj q a) (qb : G.Adj q b)
      (asum : G.degree a+G.degree b+G.degree q=18) (da : 5≤G.degree a ∧ G.degree a≤7)
      (db : 5≤G.degree b ∧ G.degree b≤7) (dq : G.degree q≤7) : False := by
    obtain ⟨x,p,z,dx,dz,ps,pq,qx,px,pz,weight,full,common,pair⟩ :=
      deficient_path_exchange_567_85 G sat order mass cap types u v t q a b du dv dt labels ab qa qb bad
    have bounds : 5≤G.degree p ∧ G.degree p≤7 :=
      (mem_insert.mp ps).elim (fun e => e.symm ▸ da) (fun m => (mem_singleton.mp m).symm ▸ db)
    exact bad (path_exchange_cut_85 G sat order mass x p q z dx bounds.1 bounds.2 dq dz px qx pz pq
      (by omega) full common pair)
  rcases path with ⟨e,f⟩|⟨e,f⟩|⟨e,f⟩
  · exact solve u v t rfl (by rintro rfl; omega) e f (by omega) (by omega) (by omega) (by omega)
  · exact solve v u t (by ext; simp; tauto) (by rintro rfl; omega) e f (by omega) (by omega) (by omega) (by omega)
  · exact solve t u v (by ext; simp; tauto) (by rintro rfl; omega) e f (by omega) (by omega) (by omega) (by omega)

#print axioms deficient_path_cut_567_85

end Erdos23AdjacentNine.DeficientPath85
