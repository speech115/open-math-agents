import Contact85

/-! The degree-five centre in the 5, 6, 7 degree sequence. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SixSeven85
open private N symN totalDeficit from Deficit85
open private mask mask_disjoint mask_add shift_into transfer neighbor_independent Independent internal_sum volume_union volume_peel independent_zero FiveHighParts.induced_volume loss_by_sides from AdjacentNine
open private cost_budget star_bound from ExchangeTwins85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

set_option maxHeartbeats 900000 in
private theorem exchange_budget (tri : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=85) (x p z : V) (dx : G.degree x=8) (dp : 6≤G.degree p)
    (dz : G.degree z=8) (px : p∈G.neighborFinset x) (pz : G.Adj p z)
    (weightA : (∑ v∈G.neighborFinset x,G.degree v)=61)
    (common : G.neighborFinset z∩G.neighborFinset x={p})
    (pair : 2≤(univ.filter fun v => G.neighborFinset v=insert z ((G.neighborFinset x).erase p)).card)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let A := G.neighborFinset x
    let D := A∪{z}
    let T := univ.filter fun v => G.neighborFinset v=insert z (A.erase p)
    let J := Dᶜ\(insert x T)
    let cost := fun v => 2*(G.neighborFinset v∩D).card-G.degree v
    T.card=2 ∧ J.card=10 ∧ (∑ v∈J,cost v)=9 ∧
      G.degree p≤(∑ w∈G.neighborFinset p∩J,cost w)+2 ∧ 4≤(∑ w∈G.neighborFinset z∩J,cost w) ∧
      (G.neighborFinset p∩J).card+2=G.degree p ∧ (G.neighborFinset z∩J).card=5 ∧
      (∑ v∈J,(G.neighborFinset v∩J).card)=34 ∧
      (∀ v∈J,2*(G.neighborFinset v∩J).card+cost v=G.degree v) ∧
      ∀ v∈J,cost v+G.degree v=2*(G.neighborFinset v∩D).card := by
  classical
  intro A D T J c
  let F := insert x T
  have ac : A.card=8 := (G.card_neighborFinset_eq_degree x).trans dx
  have seven : (A.erase p).card=7 := by rw [card_erase_of_mem px,ac]
  have wA : (∑ v∈A,G.degree v)=61 := weightA
  have ia : Independent G A := fun v vm w wm => neighbor_independent G tri x v w vm wm
  have za : z∉A := fun m => ia p px z m pz
  have az : Disjoint A {z} := Finset.disjoint_left.mpr fun _ m h => za (mem_singleton.mp h ▸ m)
  have iz : Independent G {z} := fun v vm w wm => by
    rw [mem_singleton.mp vm,mem_singleton.mp wm]; exact G.loopless.irrefl _
  have weight : (∑ v∈D,G.degree v)=69 := by
    change (∑ v∈A∪{z},G.degree v)=69
    rw [sum_union az,sum_singleton,dz,wA]
  have base := transfer G A {z} az ia iz
  have one : (mask G A z).card=1 := by change (N G z∩N G x).card=1; rw [common,card_singleton]
  rw [sum_singleton,sum_singleton,one,mass,dz,wA] at base
  have eqBase : lossOn G univ (fun v => decide (v∈D))=36 := by change lossOn G univ (fun v => decide (v∈A∪{z}))=36; omega
  obtain ⟨localCost,budget⟩ := cost_budget G D mass weight eqBase bad
  have row (u) (um : u∈T) : N G u=insert z (A.erase p) := (mem_filter.mp um).2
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
  have price (v) (vm : v∈F) : c v=8 := by
    change 2*(N G v∩D).card-G.degree v=8
    rw [inter_eq_left.mpr (rowSub _ vm),G.card_neighborFinset_eq_degree,fullF _ vm]
  have fc : F.card=T.card+1 := card_insert_of_notMem xT
  have portion := sum_sdiff subF (f:=c)
  change (∑ v∈J,c v)+(∑ v∈F,c v)=∑ v∈Dᶜ,c v at portion
  change (∑ v∈Dᶜ,c v)=33 at budget
  rw [sum_congr rfl price,sum_const,Nat.nsmul_eq_mul,fc,budget] at portion
  let W := N G p∩J
  let Z := N G z∩J
  have wh : ∀ w∈W,p∈N G w := fun _ h => symN G (mem_inter.mp h).1
  have zh : ∀ w∈Z,z∈N G w := fun _ h => symN G (mem_inter.mp h).1
  have wo : W⊆Dᶜ := fun _ h => (mem_sdiff.mp (mem_inter.mp h).2).1
  have zo' : Z⊆Dᶜ := fun _ h => (mem_sdiff.mp (mem_inter.mp h).2).1
  have iW : Independent G W := fun v h w k => neighbor_independent G tri p v w (mem_inter.mp h).1 (mem_inter.mp k).1
  have iZ : Independent G Z := fun v h w k => neighbor_independent G tri z v w (mem_inter.mp h).1 (mem_inter.mp k).1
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
  have er (v : V) : mask G (D.erase v) v=N G v∩D := by
    ext w; by_cases e : w=v <;> simp [mask,N,e]
  have wp' := star_bound G D W p pd (by rw [er,pD,card_singleton]) wo iW wh eqBase localCost bad
  have wz' := star_bound G D Z z zo (by rw [er,zD,card_singleton]) zo' iZ zh eqBase localCost bad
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
  change 2*W.card+2≤G.degree p+∑ w∈W,c w at wp'
  change 2*Z.card+2≤G.degree z+∑ w∈Z,c w at wz'; rw [dz] at wz'
  have inJ : W⊆J := inter_subset_right
  have priceW := sum_le_sum_of_subset_of_nonneg (f:=c) inJ (fun _ _ _ => Nat.zero_le _)
  change 2≤T.card at pair
  have tc : T.card=2 := by omega
  have dc : D.card=9 := by rw [show D=A∪{z} from rfl,card_union_of_disjoint az,ac,card_singleton]
  have jc : J.card=10 := by
    change (Dᶜ\F).card=10
    rw [card_sdiff_of_subset subF,card_compl,order,dc,fc,tc]
  have jb : ∀ v∈J,2*(N G v∩J).card+c v=G.degree v := by
    intro v vm
    have empty : N G v∩F=∅ := eq_empty_iff_forall_notMem.mpr fun w m =>
      mem_compl.mp (mem_sdiff.mp vm).1 (rowSub w (mem_inter.mp m).2 (symN G (mem_inter.mp m).1))
    have cnt := counts v; rw [empty,card_empty] at cnt
    have pr := localCost v (mem_sdiff.mp vm).1
    change c v+G.degree v=2*(N G v∩D).card at pr
    omega
  have degs := sum_add_sum_compl D (fun v => G.degree v)
  rw [weight,G.sum_degrees_eq_twice_card_edges,mass] at degs
  have partDeg := sum_sdiff subF (f:=fun v => G.degree v)
  change (∑ v∈J,G.degree v)+(∑ v∈F,G.degree v)=_ at partDeg
  rw [sum_congr rfl fullF,sum_const,Nat.nsmul_eq_mul,fc,tc] at partDeg
  have bal := sum_congr (s₁:=J) rfl jb
  rw [sum_add_distrib,←mul_sum] at bal
  change T.card=2 ∧ J.card=10 ∧ (∑ v∈J,c v)=9 ∧ G.degree p≤(∑ w∈W,c w)+2 ∧ 4≤(∑ w∈Z,c w) ∧
    W.card+2=G.degree p ∧ Z.card=5 ∧
    (∑ v∈J,(N G v∩J).card)=34 ∧ (∀ v∈J,2*(N G v∩J).card+c v=G.degree v) ∧
    ∀ v∈J,c v+G.degree v=2*(N G v∩D).card
  exact ⟨tc,jc,by omega,by omega,by omega,by omega,by omega,by omega,jb,fun v vm => localCost v (mem_sdiff.mp vm).1⟩

private theorem residual_budget (J W Z : Finset V) (c : V → ℕ) (q : V)
    (dq : G.degree q=5) (full : ∀ v∈J,v≠q → G.degree v=8)
    (ws : W⊆J) (zs : Z⊆J) (wz : Disjoint W Z) (iz : Independent G Z)
    (wc : 4≤W.card) (zc : Z.card=5)
    (budget : (∑ v∈J,c v)=9) (wcost : W.card≤∑ v∈W,c v) (z4 : 4≤∑ v∈Z,c v)
    (vol : (∑ v∈J,(mask G J v).card)=34)
    (bal : ∀ v∈J,2*(mask G J v).card+c v=G.degree v) :
    q∈Z ∧ (G.induce ((J\Z : Finset V) : Set V)).edgeFinset.card=1 := by
  classical
  let B := J\Z
  have partition : B∪Z=J := sdiff_union_of_subset zs
  have peel := volume_peel G B Z sdiff_disjoint
  rw [partition,vol,independent_zero G Z iz,add_zero] at peel
  have vb := FiveHighParts.induced_volume G B
  change (∑ v∈B,(mask G B v).card)=2*(G.induce (B : Set V)).edgeFinset.card at vb
  have split := sum_sdiff (union_subset ws zs) (f:=c)
  rw [sum_union wz,budget] at split
  have bZ := sum_congr (s₁:=Z) rfl (fun v m => bal v (zs m))
  rw [sum_add_distrib,←mul_sum] at bZ
  have high (U : Finset V) (sub : U⊆J) (no : q∉U) :
      (∑ v∈U,G.degree v)=U.card*8 := by
    rw [sum_congr rfl (fun v (m : v∈U) => full v (sub m) (fun e => no (e ▸ m))),sum_const,Nat.nsmul_eq_mul]
  by_cases qz : q∈Z
  · have rem := sum_erase_add Z (fun v => G.degree v) qz
    rw [high (Z.erase q) ((erase_subset _ _).trans zs) (notMem_erase _ _),card_erase_of_mem qz,zc,dq] at rem
    change q∈Z ∧ (G.induce (B : Set V)).edgeFinset.card=1
    exact ⟨qz,by omega⟩
  · have hZ := high Z zs qz
    rw [zc] at hZ
    omega

/-- When the original row has degree sum 61 and its exchanged entry has
degree at least six, a repeated full replacement yields a seventeen-edge cut
if the exterior has just one possible exception of degree five. -/
theorem six_seven_exchange_cut_85 (tri : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=85) (x p q z : V) (dx : G.degree x=8) (dp : 6≤G.degree p)
    (dq : G.degree q=5) (dz : G.degree z=8) (px : p∈G.neighborFinset x) (pz : G.Adj p z)
    (weightA : (∑ v∈G.neighborFinset x,G.degree v)=61)
    (full : ∀ v,v∉G.neighborFinset x → v≠q → G.degree v=8)
    (common : G.neighborFinset z∩G.neighborFinset x={p})
    (pair : 2≤(univ.filter fun v => G.neighborFinset v=insert z ((G.neighborFinset x).erase p)).card) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let A := N G x
  let D := A∪{z}
  let T := univ.filter fun v => N G v=insert z (A.erase p)
  let J := Dᶜ\insert x T
  let W := N G p∩J
  let Z := N G z∩J
  let B := J\Z
  let c := fun v => 2*(N G v∩D).card-G.degree v
  obtain ⟨_,_,total,wp,zp,wc,zc,vol,bal,lc⟩ :=
    exchange_budget G tri order mass x p z dx dp dz px pz weightA common pair bad
  change (∑ v∈J,c v)=9 at total
  change G.degree p≤(∑ w∈W,c w)+2 at wp
  change W.card+2=G.degree p at wc
  change 4≤∑ w∈Z,c w at zp
  change Z.card=5 at zc
  change ∀ v∈J,2*(mask G J v).card+c v=G.degree v at bal
  change ∀ v∈J,c v+G.degree v=2*(mask G D v).card at lc
  have ws : W⊆J := inter_subset_right
  have zs : Z⊆J := inter_subset_right
  have wz : Disjoint W Z := Finset.disjoint_left.mpr fun v vw vz => neighbor_independent G tri v p z
    (symN G (mem_inter.mp vw).1) (symN G (mem_inter.mp vz).1) pz
  have iz : Independent G Z := fun u um v vm => neighbor_independent G tri z u v
    (mem_inter.mp um).1 (mem_inter.mp vm).1
  have hi (v) (vj : v∈J) := full v (fun va => mem_compl.mp (mem_sdiff.mp vj).1 (mem_union_left _ va))
  obtain ⟨qz,be⟩ := residual_budget G J W Z c q dq hi ws zs wz iz (by omega) zc total (by omega) zp vol bal
  have bv := FiveHighParts.induced_volume G B
  change (∑ v∈B,(mask G B v).card)=2*(G.induce (B : Set V)).edgeFinset.card at bv
  change (G.induce (B : Set V)).edgeFinset.card=1 at be
  rw [be] at bv
  obtain ⟨a,ab,b,bb,edge⟩ : ∃ a∈B,∃ b∈B,G.Adj a b := by
    by_contra! none
    have h := independent_zero G B none
    omega
  have Drow (v) (vb : v∈B) : mask G D v=mask G A v := by
    have nz : z∉N G v := fun vz => (mem_sdiff.mp vb).2 (mem_inter.mpr ⟨symN G vz,(mem_sdiff.mp vb).1⟩)
    change N G v∩(A∪{z})=N G v∩A
    rw [inter_union_distrib_left,inter_singleton_of_notMem nz,union_empty]
  have fullB (v) (vb : v∈B) := hi v (mem_sdiff.mp vb).1 (fun e => (mem_sdiff.mp vb).2 (e.symm ▸ qz))
  have grow (v) (vb : v∈B) : c v+8=2*(mask G A v).card := by
    simpa only [Drow v vb,fullB v vb] using lc v (mem_sdiff.mp vb).1
  have disjoint_bound (S : Finset V) : (mask G S a).card+(mask G S b).card≤S.card := by
    rw [←card_union_of_disjoint (mask_disjoint G tri S edge)]
    exact card_le_card (union_subset inter_subset_right inter_subset_right)
  have ca := grow a ab
  have cb := grow b bb
  have al := disjoint_bound A
  have ac : A.card=8 := (G.card_neighborFinset_eq_degree x).trans dx
  have ja := bal a (mem_sdiff.mp ab).1
  have jb := bal b (mem_sdiff.mp bb).1
  rw [fullB a ab] at ja
  rw [fullB b bb] at jb
  have part (v : V) := mask_add G v B Z (show Disjoint B Z from sdiff_disjoint)
  have join : B∪Z=J := sdiff_union_of_subset zs
  have pa := part a; have pb := part b
  rw [join] at pa pb
  have zl := disjoint_bound Z
  have two := sum_le_sum_of_subset_of_nonneg (f:=fun v => (mask G B v).card)
    (show ({a,b} : Finset V)⊆B from insert_subset ab (singleton_subset_iff.mpr bb)) (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (by simpa using edge.ne),sum_singleton,bv] at two
  omega

#print axioms six_seven_exchange_cut_85

open private insert_independent_vertex from AdjacentNine

/-- In an obstruction, a singleton adjacent to the six and seven alone
exchanges to the five. The five sees exactly the discarded entry in that row. -/
theorem six_seven_contact_forces_five_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (u v t : V) (du : G.degree u=5) (dv : G.degree v=6) (dt : G.degree t=7)
    (full : ∀ i,i≠u → i≠v → i≠t → G.degree i=8)
    (x : V) (dx : G.degree x=8) (unique : ∀ y,G.neighborFinset y=G.neighborFinset x → y=x)
    (ux : u∉G.neighborFinset x) (vx : v∈G.neighborFinset x) (tx : t∈G.neighborFinset x)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    ∃ p∈({v,t} : Finset V),G.neighborFinset u∩G.neighborFinset x={p} ∧
      2≤(univ.filter fun y => G.neighborFinset y=insert u ((G.neighborFinset x).erase p)).card := by
  classical
  let A := N G x
  let L : Finset V := {u,v,t}
  have ia : Independent G A := fun i im j jm => neighbor_independent G sat.prop x i j im jm
  have ac : A.card=8 := (G.card_neighborFinset_eq_degree x).trans dx
  have vt : v≠t := by rintro rfl; omega
  have low : A∩L={v,t} := by
    ext i
    simp only [L,mem_inter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨m,e|e|e⟩
      · exact (ux (e ▸ m)).elim
      · exact .inl e
      · exact .inr e
    · rintro (rfl|rfl)
      · exact ⟨vx,.inr (.inl rfl)⟩
      · exact ⟨tx,.inr (.inr rfl)⟩
  have two : (A∩L).card=2 := by simp [low,vt]
  obtain ⟨Y,_,keep,eqs,_,_,sharp,pair⟩ :=
    Contact85.repeated_exchange_567_85 G sat order mass cap u v t du dv dt full x dx unique two.ge bad
  change A\L⊆Y at keep
  have one := sharp two
  obtain ⟨p,pm⟩ := card_eq_one.mp (eqs.trans one)
  obtain ⟨z,zm⟩ := card_eq_one.mp one
  change A\Y={p} at pm
  change Y\A={z} at zm
  have ⟨pa,py⟩ := mem_sdiff.mp (show p∈A\Y from pm.symm ▸ mem_singleton_self p)
  have ⟨zy,za⟩ := mem_sdiff.mp (show z∈Y\A from zm.symm ▸ mem_singleton_self z)
  have pl : p∈L := by by_contra n; exact py (keep (mem_sdiff.mpr ⟨pa,n⟩))
  have ps : p∈({v,t} : Finset V) := low ▸ (mem_inter.mpr ⟨pa,pl⟩ : p∈A∩L)
  have dp : 6≤G.degree p := by
    rcases mem_insert.mp ps with e|e
    · rw [e,dv]
    · rw [mem_singleton.mp e,dt]; decide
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
  by_cases e : z=u
  · exact ⟨p,ps,e ▸ common,e ▸ pair⟩
  have outer (w) (wa : w∉A) (wu : w≠u) := full w wu (fun e => wa (e.symm ▸ vx)) (fun e => wa (e.symm ▸ tx))
  have allHigh (w) (wm : w∈A\L) : G.degree w=8 := by
    have off := (mem_sdiff.mp wm).2
    simp only [L,mem_insert,mem_singleton,not_or] at off
    exact full w off.1 off.2.1 off.2.2
  have count := card_sdiff_add_card_inter A L
  have partition : A\L∪(A∩L)=A := by ext w; simp; tauto
  have dis : Disjoint (A\L) (A∩L) := Finset.disjoint_left.mpr fun _ m n => (mem_sdiff.mp m).2 (mem_inter.mp n).2
  have wt := sum_union dis (f:=fun i => G.degree i)
  rw [partition,low,sum_insert (by simpa using vt),sum_singleton,dv,dt,sum_congr rfl allHigh,sum_const,Nat.nsmul_eq_mul] at wt
  exact (bad (six_seven_exchange_cut_85 G sat.prop order mass x p u z dx dp du (outer z za e) pa pz
    (by change (∑ i∈A,G.degree i)=61; omega) outer common pair)).elim

#print axioms six_seven_contact_forces_five_85

/-- The degree-five vertex adjacent to both other deficient vertices forces
a cut crossing at least 68 of the 85 edges. -/
theorem five_centre_cut_567_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ w,G.degree w≤8)
    (types : 14≤(univ.image (fun w => G.neighborFinset w)).card) (u v t : V)
    (du : G.degree u=5) (dv : G.degree v=6) (dt : G.degree t=7)
    (uv : G.Adj u v) (ut : G.Adj u t) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  have vt : v≠t := by rintro rfl; omega
  have full (w) (wu : w≠u) (wv : w≠v) (wt : w≠t) : G.degree w=8 := by
    have lim := sum_le_sum_of_subset_of_nonneg (f:=fun i => 8-G.degree i)
      (show ({w,u,v,t} : Finset V)⊆univ from subset_univ _) (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert (by simp [wu,wv,wt]),sum_insert (by simp [uv.ne,ut.ne]),sum_insert (by simpa using vt),
      sum_singleton,du,dv,dt,totalDeficit G order mass cap] at lim
    have top := cap w; omega
  obtain ⟨x,dx,unique,hit⟩ := PathLow85.double_contact_567_85 G sat order mass cap types u v t du dv dt full bad
  let A := N G x
  let L : Finset V := {u,v,t}
  change 2≤(A∩L).card at hit
  have ia : Independent G A := fun i im j jm => neighbor_independent G sat.prop x i j im jm
  have ux : u∉A := by
    intro m
    have sub : A∩L⊆{u} := by
      intro w wm
      rcases mem_insert.mp (mem_inter.mp wm).2 with e|s
      · exact mem_singleton.mpr e
      rcases mem_insert.mp s with e|s
      · exact (ia u m v (e ▸ (mem_inter.mp wm).1) uv).elim
      · exact (ia u m t (mem_singleton.mp s ▸ (mem_inter.mp wm).1) ut).elim
    have k := card_le_card sub; rw [card_singleton] at k; omega
  have sub : A∩L⊆{v,t} := by
    intro w wm
    exact (mem_insert.mp (mem_inter.mp wm).2).resolve_left (fun e => ux (e ▸ (mem_inter.mp wm).1))
  have eq := eq_of_subset_of_card_le sub (by simpa [vt] using hit)
  have vx : v∈A := (mem_inter.mp (eq.symm ▸ (mem_insert_self v {t}))).1
  have tt : t∈({v,t} : Finset V) := by simp
  have tx : t∈A := (mem_inter.mp (show t∈A∩L from eq.symm ▸ tt)).1
  obtain ⟨p,_,common,_⟩ := six_seven_contact_forces_five_85 G sat order mass cap u v t du dv dt full x dx unique ux vx tx bad
  change N G u∩A={p} at common
  have vp := mem_singleton.mp (common ▸ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr uv,vx⟩ : v∈N G u∩A))
  have tp := mem_singleton.mp (common ▸ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ut,tx⟩ : t∈N G u∩A))
  exact vt (vp.trans tp.symm)

#print axioms five_centre_cut_567_85

end Erdos23AdjacentNine.SixSeven85
