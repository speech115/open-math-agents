import TwoFives85

/-! Local changes to the 67-edge cut in the two-five degree sequence. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.ExchangeTwins85
open private N symN totalDeficit from Deficit85
open private mask mask_disjoint mask_add shift_into transfer neighbor_independent Independent internal_sum volume_union volume_peel independent_zero FiveHighParts.induced_volume loss_by_sides from AdjacentNine
open private even_loss from Singleton85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private noncomputable abbrev cost (D : Finset V) (v : V) :=
  2*(mask G D v).card-G.degree v

private theorem minimum_loss (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (B : Finset V) :
    36≤lossOn G univ (fun v => decide (v∈B)) := by
  have h : 34<lossOn G univ (fun v => decide (v∈B)) := Nat.lt_of_not_ge fun n => bad ⟨_,n⟩
  obtain ⟨k,hk⟩ := even_loss G (fun v => decide (v∈B))
  omega

private theorem cost_budget (D : Finset V) (mass : G.edgeFinset.card=85)
    (weight : (∑ v∈D,G.degree v)=69) (base : lossOn G univ (fun v => decide (v∈D))=36)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    (∀ v∈Dᶜ,cost G D v+G.degree v=2*(mask G D v).card) ∧ (∑ v∈Dᶜ,cost G D v)=33 := by
  classical
  have localCost (v) (outside : v∈Dᶜ) : cost G D v+G.degree v=2*(mask G D v).card := by
    have dis : Disjoint D {v} := Finset.disjoint_left.mpr fun w wm s => mem_compl.mp outside (mem_singleton.mp s ▸ wm)
    have ind : Independent G {v} := fun i hi j hj => by
      rw [mem_singleton.mp hi,mem_singleton.mp hj]; exact G.loopless.irrefl _
    have move := shift_into G D {v} dis ind
    rw [sum_singleton,sum_singleton,base] at move
    have bound := minimum_loss G bad (D∪{v})
    exact Nat.sub_add_cancel (by omega)
  refine ⟨localCost,?_⟩
  have degrees := sum_add_sum_compl D (fun v => G.degree v)
  rw [G.sum_degrees_eq_twice_card_edges,mass,weight] at degrees
  have vol := volume_union G D Dᶜ disjoint_compl_right
  rw [union_compl,sum_congr rfl (fun v _ => show (mask G univ v).card=G.degree v by simp [mask]),
    G.sum_degrees_eq_twice_card_edges,mass,←loss_by_sides,base] at vol
  have ct := sum_congr (s₁:=Dᶜ) rfl localCost
  rw [sum_add_distrib,←mul_sum] at ct
  omega

/-- Move the centre of a star out of the cut side and an independent set
of its exterior neighbours in. -/
private theorem star_bound (D W : Finset V) (p : V) (pd : p∈D)
    (inner : (mask G (D.erase p) p).card=1) (outside : W⊆Dᶜ)
    (ip : Independent G W) (adj : ∀ w∈W,p∈N G w)
    (base : lossOn G univ (fun v => decide (v∈D))=36)
    (localCost : ∀ v∈Dᶜ,cost G D v+G.degree v=2*(mask G D v).card)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    2*W.card+2 ≤ G.degree p+∑ w∈W,cost G D w := by
  classical
  let I := D.erase p
  have split : I∪{p}=D := by rw [union_singleton,insert_erase pd]
  have dis : Disjoint I {p} := Finset.disjoint_left.mpr fun w wm sm => (ne_of_mem_erase wm) (mem_singleton.mp sm)
  have single : Independent G {p} := fun i hi j hj => by
    rw [mem_singleton.mp hi,mem_singleton.mp hj]; exact G.loopless.irrefl _
  have remove := shift_into G I {p} dis single
  rw [split,base,sum_singleton,sum_singleton,inner] at remove
  have iw : Disjoint I W := Finset.disjoint_left.mpr fun _ m w => mem_compl.mp (outside w) (mem_of_mem_erase m)
  have move := shift_into G I W iw ip
  have bound := minimum_loss G bad (I∪W)
  have atW (w) (wm : w∈W) : (mask G D w).card=(mask G I w).card+1 := by
    have add := mask_add G w I {p} dis
    rw [split] at add
    have one : mask G {p} w={p} := inter_eq_right.mpr (singleton_subset_iff.mpr (adj w wm))
    rwa [one,card_singleton] at add
  have sumMask := sum_congr (s₁:=W) rfl atW
  simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,mul_one] at sumMask
  have total := sum_congr (s₁:=W) rfl (fun w wm => localCost w (outside wm))
  rw [sum_add_distrib,←mul_sum] at total
  omega

set_option maxHeartbeats 900000 in
/-- At a full exchange, exactly two vertices have the exchanged row. The
remaining ten exterior vertices have total switching cost nine. -/
theorem exchange_pair_budget_85 (tri : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=85) (x p z : V) (dx : G.degree x=8) (dp : G.degree p=5)
    (dz : G.degree z=8) (px : p∈G.neighborFinset x) (pz : G.Adj p z)
    (clean : ∀ v∈(G.neighborFinset x).erase p,G.degree v=8)
    (common : G.neighborFinset z∩G.neighborFinset x={p})
    (pair : 2≤(univ.filter fun v => G.neighborFinset v=insert z ((G.neighborFinset x).erase p)).card)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let A := G.neighborFinset x
    let D := A∪{z}
    let T := univ.filter fun v => G.neighborFinset v=insert z (A.erase p)
    let J := Dᶜ\(insert x T)
    let cost := fun v => 2*(G.neighborFinset v∩D).card-G.degree v
    T.card=2 ∧ J.card=10 ∧ (∑ v∈J,cost v)=9 ∧
      3≤(∑ w∈G.neighborFinset p∩J,cost w) ∧ 4≤(∑ w∈G.neighborFinset z∩J,cost w) ∧
      (∑ w∈J\(G.neighborFinset p∪G.neighborFinset z),cost w)≤2 ∧
      (G.neighborFinset p∩J).card=3 ∧ (G.neighborFinset z∩J).card=5 ∧
      (∑ v∈J,(G.neighborFinset v∩J).card)=34 ∧
      (∀ v∈J,2*(G.neighborFinset v∩J).card+cost v=G.degree v) ∧
      ∀ v∈J,cost v+G.degree v=2*(G.neighborFinset v∩D).card := by
  classical
  intro A D T J c
  let F := insert x T
  have ac : A.card=8 := (G.card_neighborFinset_eq_degree x).trans dx
  have seven : (A.erase p).card=7 := by rw [card_erase_of_mem px,ac]
  have wA := sum_erase_add A (fun v => G.degree v) px
  rw [sum_congr rfl clean,sum_const,Nat.nsmul_eq_mul,seven,dp] at wA
  have ia : Independent G A := fun v vm w wm => neighbor_independent G tri x v w vm wm
  have za : z∉A := fun m => ia p px z m pz
  have az : Disjoint A {z} := Finset.disjoint_left.mpr fun _ m h => za (mem_singleton.mp h ▸ m)
  have iz : Independent G {z} := fun v vm w wm => by
    rw [mem_singleton.mp vm,mem_singleton.mp wm]; exact G.loopless.irrefl _
  have weight : (∑ v∈D,G.degree v)=69 := by
    change (∑ v∈A∪{z},G.degree v)=69
    rw [sum_union az,sum_singleton,dz,←wA]
  have base := transfer G A {z} az ia iz
  have one : (mask G A z).card=1 := by change (N G z∩N G x).card=1; rw [common,card_singleton]
  rw [sum_singleton,sum_singleton,one,mass,dz,←wA] at base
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
  rw [pf,pD,card_singleton,card_singleton,dp] at wc
  have zc := counts z
  rw [zf,zD,card_singleton,dz] at zc
  change W.card+1+1=5 at wc
  change Z.card+T.card+1=8 at zc
  change 2*W.card+2≤G.degree p+∑ w∈W,c w at wp'; rw [dp] at wp'
  change 2*Z.card+2≤G.degree z+∑ w∈Z,c w at wz'; rw [dz] at wz'
  have inJ : W⊆J := inter_subset_right
  have priceW := sum_le_sum_of_subset_of_nonneg (f:=c) inJ (fun _ _ _ => Nat.zero_le _)
  change 2≤T.card at pair
  have tc : T.card=2 := by omega
  have dc : D.card=9 := by rw [show D=A∪{z} from rfl,card_union_of_disjoint az,ac,card_singleton]
  have jc : J.card=10 := by
    change (Dᶜ\F).card=10
    rw [card_sdiff_of_subset subF,card_compl,order,dc,fc,tc]
  have split : Disjoint W Z := Finset.disjoint_left.mpr fun v vm zm =>
    neighbor_independent G tri v p z (wh _ vm) (zh _ zm) pz
  have sets : W∪Z=(N G p∪N G z)∩J := by
    ext v; simp only [W,Z,mem_union,mem_inter,or_and_right]
  have rest := sum_sdiff (union_subset inJ (show Z⊆J from inter_subset_right)) (f:=c)
  rw [sum_union split] at rest
  have diff : J\(W∪Z)=J\(N G p∪N G z) := by rw [sets]; ext v; simp
  rw [diff] at rest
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
  change T.card=2 ∧ J.card=10 ∧ (∑ v∈J,c v)=9 ∧ 3≤(∑ w∈W,c w) ∧ 4≤(∑ w∈Z,c w) ∧
    (∑ w∈J\(N G p∪N G z),c w)≤2 ∧ W.card=3 ∧ Z.card=5 ∧
    (∑ v∈J,(N G v∩J).card)=34 ∧ (∀ v∈J,2*(N G v∩J).card+c v=G.degree v) ∧
    ∀ v∈J,c v+G.degree v=2*(N G v∩D).card
  exact ⟨tc,jc,by omega,by omega,by omega,by omega,by omega,by omega,by omega,jb,fun v vm => localCost v (mem_sdiff.mp vm).1⟩

#print axioms exchange_pair_budget_85

private theorem residual_dichotomy (J W Z : Finset V) (c : V → ℕ) (q : V)
    (dq : G.degree q=5) (full : ∀ v∈J,v≠q → G.degree v=8)
    (ws : W⊆J) (zs : Z⊆J) (wz : Disjoint W Z) (iz : Independent G Z)
    (wc : W.card=3) (zc : Z.card=5)
    (budget : (∑ v∈J,c v)=9) (w3 : 3≤∑ v∈W,c v) (z4 : 4≤∑ v∈Z,c v)
    (vol : (∑ v∈J,(mask G J v).card)=34)
    (bal : ∀ v∈J,2*(mask G J v).card+c v=G.degree v) :
    ((q∈W ∧ (G.induce ((J\Z : Finset V) : Set V)).edgeFinset.card=0 ∧ (∑ v∈Z,c v)=6 ∧ (∑ v∈W,c v)=3) ∨
     (q∈Z ∧ (G.induce ((J\Z : Finset V) : Set V)).edgeFinset.card=1 ∧ (∑ v∈Z,c v)=5 ∧ (∑ v∈W,c v)=4)) ∧
     (∑ v∈J\(W∪Z),c v)=0 := by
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
  have bW := sum_congr (s₁:=W) rfl (fun v m => bal v (ws m))
  rw [sum_add_distrib,←mul_sum] at bZ bW
  have high (U : Finset V) (sub : U⊆J) (no : q∉U) :
      (∑ v∈U,G.degree v)=U.card*8 := by
    rw [sum_congr rfl (fun v (m : v∈U) => full v (sub m) (fun e => no (e ▸ m))),sum_const,Nat.nsmul_eq_mul]
  by_cases qz : q∈Z
  · have qw : q∉W := fun m => Finset.disjoint_left.mp wz m qz
    have hW := high W ws qw; rw [wc] at hW
    have rem := sum_erase_add Z (fun v => G.degree v) qz
    rw [high (Z.erase q) ((erase_subset _ _).trans zs) (notMem_erase _ _),card_erase_of_mem qz,zc,dq] at rem
    change ((q∈W ∧ (G.induce (B : Set V)).edgeFinset.card=0 ∧ _) ∨
      (q∈Z ∧ (G.induce (B : Set V)).edgeFinset.card=1 ∧ _)) ∧ _
    exact ⟨.inr ⟨qz,by omega,by omega,by omega⟩,by omega⟩
  · have hZ := high Z zs qz; rw [zc] at hZ
    have qw : q∈W := by
      by_contra missing
      have hW := high W ws missing; rw [wc] at hW; omega
    change ((q∈W ∧ (G.induce (B : Set V)).edgeFinset.card=0 ∧ _) ∨
      (q∈Z ∧ (G.induce (B : Set V)).edgeFinset.card=1 ∧ _)) ∧ _
    exact ⟨.inl ⟨qw,by omega,by omega,by omega⟩,by omega⟩

private theorem zero_case_impossible (tri : G.CliqueFree 3) (Q J W Z : Finset V) (c : V → ℕ) (q : V)
    (qq : Q.card=7) (jc : J.card=10) (wc : W.card=3) (zc : Z.card=5) (ws : W⊆J) (zs : Z⊆J)
    (wz : Disjoint W Z) (qw : q∈W) (dq : G.degree q=5) (full : ∀ v∈J,v≠q → G.degree v=8)
    (bal : ∀ v∈J,2*(mask G J v).card+c v=G.degree v)
    (bound : ∀ v∈J,c v+G.degree v≤2*((mask G Q v).card+1))
    (off : ∀ v∈J\(W∪Z),c v+G.degree v=2*(mask G Q v).card)
    (free : (∑ v∈J\(W∪Z),c v)=0) (six : (∑ v∈Z,c v)=6)
    (empty : (G.induce ((J\Z : Finset V) : Set V)).edgeFinset.card=0) : False := by
  classical
  let H := J\(W∪Z)
  let B := J\Z
  have sz : H.card=2 := by
    rw [show H=J\(W∪Z) from rfl,card_sdiff_of_subset (union_subset ws zs),card_union_of_disjoint wz,jc,wc,zc]
  obtain ⟨h,hm⟩ := card_pos.mp (show 0<H.card by omega)
  obtain ⟨hj,other⟩ := mem_sdiff.mp hm
  have hb : h∈B := mem_sdiff.mpr ⟨hj,fun hz => other (mem_union_right _ hz)⟩
  have ch := single_le_sum (f:=c) (fun _ _ => Nat.zero_le _) hm
  change c h≤∑ v∈J\(W∪Z),c v at ch
  rw [free] at ch
  have dh := full h hj (fun e => other (mem_union_left _ (e.symm ▸ qw)))
  have qh := off h hm; have jh := bal h hj
  let M := mask G J h
  have m4 : M.card=4 := by change (mask G J h).card=4; omega
  have bv := FiveHighParts.induced_volume G B
  change (∑ v∈B,(mask G B v).card)=2*(G.induce (B : Set V)).edgeFinset.card at bv
  change (G.induce (B : Set V)).edgeFinset.card=0 at empty
  rw [empty,mul_zero] at bv
  have hrow := single_le_sum (s:=B) (f:=fun v => (mask G B v).card) (fun _ _ => Nat.zero_le _) hb
  rw [bv] at hrow
  have mz : M⊆Z := by
    intro v vm; by_contra nv
    have inB : v∈B := mem_sdiff.mpr ⟨(mem_inter.mp vm).2,nv⟩
    have pos := card_pos.mpr (show (mask G B h).Nonempty from ⟨v,mem_inter.mpr ⟨(mem_inter.mp vm).1,inB⟩⟩)
    omega
  have noOverlap (u v) (e : G.Adj u v) : (mask G Q u).card+(mask G Q v).card≤7 := by
    have h := card_le_card (union_subset (show mask G Q u⊆Q from inter_subset_right)
      (show mask G Q v⊆Q from inter_subset_right))
    rw [card_union_of_disjoint (mask_disjoint G tri Q e),qq] at h; exact h
  have dz' (v) (vz : v∈Z) : G.degree v=8 :=
    full v (zs vz) (fun e => Finset.disjoint_left.mp wz qw (e ▸ vz))
  have zero (v) (vm : v∈M) : c v=0 := by
    have lim := noOverlap h v ((G.mem_neighborFinset _ _).mp (mem_inter.mp vm).1)
    have dg := dz' v (mz vm)
    have hi := bound v (zs (mz vm)); omega
  have one : (Z\M).card=1 := by rw [card_sdiff_of_subset mz,zc,m4]
  obtain ⟨y,yt⟩ := card_eq_one.mp one
  have ym : y∈Z\M := yt.symm ▸ mem_singleton_self y
  have yz := (mem_sdiff.mp ym).1
  have add := sum_sdiff mz (f:=c)
  rw [yt,sum_singleton,sum_congr rfl zero,sum_const_zero,six] at add
  have dy := dz' y yz; have yj := bal y (zs yz); have yq := bound y (zs yz)
  obtain ⟨v,vm⟩ := card_pos.mp (show 0<(mask G J y).card by omega)
  have lim := noOverlap y v ((G.mem_neighborFinset _ _).mp (mem_inter.mp vm).1)
  have cv := bound v (mem_inter.mp vm).2
  by_cases eq : v=q
  · subst v; omega
  · have dv := full v (mem_inter.mp vm).2 eq; omega

/-- For each full exchange, the other degree-five vertex meets its replacement.
On the ten residual vertices the five neighbours of the replacement form
one independent side, and the opposite side induces exactly one edge. -/
theorem residual_one_edge_85 (tri : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=85) (x p q z : V) (dx : G.degree x=8) (dp : G.degree p=5)
    (dq : G.degree q=5) (dz : G.degree z=8) (px : p∈G.neighborFinset x) (qx : q∉G.neighborFinset x)
    (pz : G.Adj p z) (full : ∀ v,v≠p → v≠q → G.degree v=8)
    (common : G.neighborFinset z∩G.neighborFinset x={p})
    (pair : 2≤(univ.filter fun v => G.neighborFinset v=insert z ((G.neighborFinset x).erase p)).card)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let A := G.neighborFinset x
    let D := A∪{z}
    let T := univ.filter fun v => G.neighborFinset v=insert z (A.erase p)
    let J := Dᶜ\insert x T
    let W := G.neighborFinset p∩J
    let Z := G.neighborFinset z∩J
    let H := J\(W∪Z)
    let B := J\Z
    let c := fun v => 2*(G.neighborFinset v∩D).card-G.degree v
    T.card=2 ∧ J.card=10 ∧ Z.card=5 ∧ B.card=5 ∧ q∈Z ∧
      (G.induce (J : Set V)).edgeFinset.card=17 ∧ (G.induce (B : Set V)).edgeFinset.card=1 ∧
      (∑ w∈W,c w)=4 ∧ (∑ w∈Z,c w)=5 ∧
      (∀ h∈H,(G.neighborFinset h∩A.erase p).card=4) ∧
      (∀ v∈W∪Z,c v+G.degree v=2*((G.neighborFinset v∩A.erase p).card+1)) ∧
      ∀ v∈J,2*(G.neighborFinset v∩J).card+c v=G.degree v := by
  classical
  intro A D T J W Z H B c
  let Q := A.erase p
  have clean (v) (m : v∈Q) := full v (ne_of_mem_erase m) (fun e => qx (e ▸ mem_of_mem_erase m))
  obtain ⟨tc,jc,total,wp,zp,_,wc,zc,volume,bal,lc⟩ :=
    exchange_pair_budget_85 G tri order mass x p z dx dp dz px pz clean common pair bad
  change (∑ v∈J,c v)=9 at total
  change 3≤∑ v∈W,c v at wp; change 4≤∑ v∈Z,c v at zp
  change ∀ v∈J,2*(mask G J v).card+c v=G.degree v at bal
  change ∀ v∈J,c v+G.degree v=2*(mask G D v).card at lc
  have ws : W⊆J := inter_subset_right
  have zs : Z⊆J := inter_subset_right
  have wz : Disjoint W Z := Finset.disjoint_left.mpr fun v vw vz => neighbor_independent G tri v p z
    (symN G (mem_inter.mp vw).1) (symN G (mem_inter.mp vz).1) pz
  have iz : Independent G Z := fun u um v vm => neighbor_independent G tri z u v
    (mem_inter.mp um).1 (mem_inter.mp vm).1
  have pd : p∈D := mem_union_left _ px
  have hi (v) (vj : v∈J) (vq : v≠q) := full v (fun e => mem_compl.mp (mem_sdiff.mp vj).1 (e.symm ▸ pd)) vq
  obtain ⟨cases,rest⟩ := residual_dichotomy G J W Z c q dq hi ws zs wz iz wc zc total wp zp volume bal
  have qq : Q.card=7 := by rw [show Q=A.erase p from rfl,card_erase_of_mem px,show A.card=8 from (G.card_neighborFinset_eq_degree x).trans dx]
  have next : D=Q∪{p,z} := by
    change A∪{z}=(A.erase p)∪{p,z}
    ext v; by_cases h : v=p
    · subst v; simp [show p∈A from px]
    · simp [h]
  have dis : Disjoint Q {p,z} := Finset.disjoint_left.mpr (by
    intro i m ij; rcases mem_insert.mp ij with e|e
    · exact (ne_of_mem_erase m) e
    · exact neighbor_independent G tri x p z px ((mem_singleton.mp e) ▸ mem_of_mem_erase m) pz)
  have exclusive (v) : (mask G {p,z} v).card≤1 := by
    by_cases m : p∈N G v
    · have nz : z∉N G v := fun zm => neighbor_independent G tri v p z m zm pz
      have sub : mask G {p,z} v⊆{p} := fun i ih => (mem_insert.mp (mem_inter.mp ih).2).elim
        (fun e => mem_singleton.mpr e) (fun e => False.elim (nz ((mem_singleton.mp e) ▸ (mem_inter.mp ih).1)))
      exact (card_le_card sub).trans_eq (card_singleton _)
    · have sub : mask G {p,z} v⊆{z} := fun i ih => (mem_insert.mp (mem_inter.mp ih).2).elim
        (fun e => False.elim (m (e ▸ (mem_inter.mp ih).1))) id
      exact (card_le_card sub).trans_eq (card_singleton _)
  have att (v) (vj : v∈J) : c v+G.degree v=2*((mask G Q v).card+(mask G {p,z} v).card) := by
    rw [←mask_add G v Q {p,z} dis,←next]; exact lc v vj
  have off (v) (vm : v∈H) : c v+G.degree v=2*(mask G Q v).card := by
    obtain ⟨vj,no⟩ := mem_sdiff.mp vm
    have nothing : mask G {p,z} v=∅ := eq_empty_iff_forall_notMem.mpr (by
      intro i ih
      rcases mem_insert.mp (mem_inter.mp ih).2 with e|e
      · exact no (mem_union_left _ (mem_inter.mpr ⟨symN G (e ▸ (mem_inter.mp ih).1),vj⟩))
      · exact no (mem_union_right _ (mem_inter.mpr ⟨symN G ((mem_singleton.mp e) ▸ (mem_inter.mp ih).1),vj⟩)))
    simpa only [nothing,card_empty,add_zero] using att v vj
  have ve := FiveHighParts.induced_volume G J
  change (∑ v∈J,(N G v∩J).card)=2*(G.induce (J : Set V)).edgeFinset.card at ve
  change (∑ v∈J,(N G v∩J).card)=34 at volume
  have bc : B.card=5 := by rw [show B=J\Z from rfl,card_sdiff_of_subset zs,jc,zc]
  rcases cases with ⟨qw,empty,six,_⟩|⟨qz,one,five,four⟩
  · exact False.elim (zero_case_impossible G tri Q J W Z c q qq jc wc zc ws zs wz qw dq hi bal
      (fun v vm => by have h := att v vm; have k := exclusive v; omega) off rest six empty)
  · refine ⟨tc,jc,zc,bc,qz,by omega,one,four,five,?_,?_,bal⟩
    · intro h hm
      have le := single_le_sum (f:=c) (fun _ _ => Nat.zero_le _) hm
      change c h≤∑ v∈J\(W∪Z),c v at le
      have d := hi h (mem_sdiff.mp hm).1 (fun e => (mem_sdiff.mp hm).2 (mem_union_right _ (e.symm ▸ qz)))
      have obs := off h hm
      change (mask G Q h).card=4; omega
    · intro v vm
      have m : (mask G {p,z} v).Nonempty := by
        rcases mem_union.mp vm with w|w
        · exact ⟨p,mem_inter.mpr ⟨symN G (mem_inter.mp w).1,mem_insert_self _ _⟩⟩
        · exact ⟨z,mem_inter.mpr ⟨symN G (mem_inter.mp w).1,mem_insert_of_mem (mem_singleton_self _)⟩⟩
      have eq : (mask G {p,z} v).card=1 := Nat.le_antisymm (exclusive v) (card_pos.mpr m)
      exact eq ▸ att v (union_subset ws zs vm)

#print axioms residual_one_edge_85


/-- In the 85-edge layer, two vertices of degree five with all other
degrees eight always have a cut losing at most seventeen edges. -/
theorem two_fives_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (types : 14≤(univ.image (fun v => G.neighborFinset v)).card) (a b : V) (ne : a≠b)
    (da : G.degree a=5) (db : G.degree b=5) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  have deficit := totalDeficit G order mass cap
  have full (v) (va : v≠a) (vb : v≠b) : G.degree v=8 := by
    have lim := sum_le_sum_of_subset_of_nonneg (f:=fun i => 8-G.degree i)
      (show ({v,a,b} : Finset V)⊆univ from subset_univ _) (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert (by simp [va,vb]),sum_insert (by simpa using ne),sum_singleton,da,db,deficit] at lim
    have top := cap v; omega
  obtain ⟨p,q,x,z,labs,dx,_,px,qx,dz,pz,common,pair⟩ :=
    TwoFives85.full_exchange_85 G sat order mass cap types a b ne da db full bad
  have dp : G.degree p=5 := by rcases labs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption
  have dq : G.degree q=5 := by rcases labs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption
  have high (v) (vp : v≠p) (vq : v≠q) : G.degree v=8 := by
    rcases labs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact full v vp vq
    · exact full v vq vp
  let A := N G x
  let Q := A.erase p
  let D := A∪{z}
  let T := univ.filter fun v => N G v=insert z Q
  let J := Dᶜ\insert x T
  let W := N G p∩J
  let Z := N G z∩J
  let H := J\(W∪Z)
  let B := J\Z
  let c := cost G D
  let n := fun v => (mask G Q v).card
  obtain ⟨_,jc,zc,bc,qz,_,be,wSum,zSum,h4,sides,bal⟩ :=
    residual_one_edge_85 G sat.prop order mass x p q z dx dp dq dz px qx pz high common pair bad
  change J.card=10 at jc; change Z.card=5 at zc; change B.card=5 at bc
  change q∈Z at qz; change (G.induce (B : Set V)).edgeFinset.card=1 at be
  change (∑ v∈W,c v)=4 at wSum; change (∑ v∈Z,c v)=5 at zSum
  change ∀ h∈H,n h=4 at h4
  change ∀ v∈W∪Z,c v+G.degree v=2*(n v+1) at sides
  change ∀ v∈J,2*(mask G J v).card+c v=G.degree v at bal
  have clean (v) (m : v∈Q) := high v (ne_of_mem_erase m) (fun e => qx (e ▸ mem_of_mem_erase m))
  have frame := exchange_pair_budget_85 G sat.prop order mass x p z dx dp dz px pz clean common pair bad
  have wc : W.card=3 := frame.2.2.2.2.2.2.1
  have ws : W⊆J := inter_subset_right
  have zs : Z⊆J := inter_subset_right
  have wz : Disjoint W Z := Finset.disjoint_left.mpr fun v vw vz => neighbor_independent G sat.prop v p z
    (symN G (mem_inter.mp vw).1) (symN G (mem_inter.mp vz).1) pz
  have hc : H.card=2 := by
    rw [show H=J\(W∪Z) from rfl,card_sdiff_of_subset (union_subset ws zs),card_union_of_disjoint wz,jc,wc,zc]
  have qq : Q.card=7 := by rw [show Q=A.erase p from rfl,card_erase_of_mem px,show A.card=8 from (G.card_neighborFinset_eq_degree x).trans dx]
  have pd : p∈D := mem_union_left _ px
  have fullJ (v) (vj : v∈J) := high v (fun e => mem_compl.mp (mem_sdiff.mp vj).1 (e.symm ▸ pd))
  have fullW (v) (vw : v∈W) : G.degree v=8 := fullJ v (ws vw) (fun e => Finset.disjoint_left.mp wz (e ▸ vw) qz)
  have limit (u v) (uv : G.Adj u v) : n u+n v≤7 := by
    have m := card_le_card (union_subset (show mask G Q u⊆Q from inter_subset_right)
      (show mask G Q v⊆Q from inter_subset_right))
    rw [card_union_of_disjoint (mask_disjoint G sat.prop Q uv),qq] at m; exact m
  have parts : W∪H=B := by
    ext v; constructor
    · intro m; rcases mem_union.mp m with w|h
      · exact mem_sdiff.mpr ⟨ws w,fun vz => Finset.disjoint_left.mp wz w vz⟩
      · exact mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,fun vz => (mem_sdiff.mp h).2 (mem_union_right _ vz)⟩
    · intro m
      by_cases w : v∈W
      · exact mem_union_left _ w
      · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_sdiff.mp m).1,fun vz => (mem_union.mp vz).elim w (mem_sdiff.mp m).2⟩)
  have iw : Independent G W := fun u um v vm => neighbor_independent G sat.prop p u v
    (mem_inter.mp um).1 (mem_inter.mp vm).1
  have iz : Independent G Z := fun u um v vm => neighbor_independent G sat.prop z u v
    (mem_inter.mp um).1 (mem_inter.mp vm).1
  have ih : Independent G H := by
    intro u um v vm edge
    have no := limit _ _ edge; rw [h4 u um,h4 v vm] at no; omega
  have independentNeighbors (v) (vz : v∈Z) : mask G J v⊆B := by
    intro u um
    exact mem_sdiff.mpr ⟨(mem_inter.mp um).2,fun uz => iz v vz u uz ((G.mem_neighborFinset _ _).mp (mem_inter.mp um).1)⟩
  have floorW (v) (vw : v∈W) : 3≤n v := by
    have h := sides v (mem_union_left _ vw); rw [fullW v vw] at h; omega
  have largeW : ∃ v∈W,4≤n v := by
    by_contra! no
    have zero (v) (vw : v∈W) : c v=0 := by
      have h := sides v (mem_union_left _ vw); rw [fullW v vw] at h; have k := no v vw; omega
    rw [sum_congr rfl zero,sum_const_zero] at wSum; omega
  have onlyQ (v) (vz : v∈Z) (vq : v≠q) : c v=0 := by
    have dg := fullJ v (zs vz) vq
    have rel := sides v (mem_union_right _ vz); rw [dg] at rel
    have ins := bal v (zs vz); rw [dg] at ins
    have price := single_le_sum (s:=Z) (f:=c) (fun _ _ => Nat.zero_le _) vz
    rw [zSum] at price
    by_contra positive
    have large : 4≤n v := by omega
    have bound (u) (um : u∈mask G J v) : n v+n u≤7 :=
      limit _ _ ((G.mem_neighborFinset _ _).mp (mem_inter.mp um).1)
    have sub : mask G J v⊆W := by
      intro u um
      rcases mem_union.mp (parts.symm ▸ independentNeighbors v vz um) with uw|uh
      · exact uw
      · have h := bound u um; rw [h4 u uh] at h; omega
    obtain ⟨u,um⟩ := card_pos.mp (show 0<(mask G J v).card by omega)
    have upper := bound u um; have lower := floorW u (sub um)
    have size : (mask G J v).card=3 := by omega
    have eq := eq_of_subset_of_card_le sub (wc ▸ size.ge)
    obtain ⟨w,wm,highMask⟩ := largeW
    have h := bound w (eq.symm ▸ wm); omega
  have qcost := sum_erase_add Z c qz
  rw [sum_congr rfl (fun v (m : v∈Z.erase q) => onlyQ v (mem_of_mem_erase m) (ne_of_mem_erase m)),
    sum_const_zero,zSum] at qcost
  have qbal := bal q (zs qz); rw [dq] at qbal
  have isolated : mask G J q=∅ := card_eq_zero.mp (by omega)
  have wh : Disjoint W H := Finset.disjoint_left.mpr fun v vw vh => (mem_sdiff.mp vh).2 (mem_union_left _ vw)
  have between := volume_union G W H wh
  rw [parts,independent_zero G W iw,independent_zero G H ih] at between
  have volB := FiveHighParts.induced_volume G B
  change (∑ v∈B,(mask G B v).card)=2*(G.induce (B : Set V)).edgeFinset.card at volB
  rw [be] at volB
  obtain ⟨h,hm,zero⟩ : ∃ h∈H,(mask G W h).card=0 := by
    by_contra! all
    have bound := sum_le_sum (s:=H) (fun v vm => Nat.one_le_iff_ne_zero.mpr (all v vm))
    rw [sum_const,Nat.nsmul_eq_mul,hc] at bound; omega
  have hj := (mem_sdiff.mp hm).1
  have dh := fullJ h hj (fun e => (mem_sdiff.mp hm).2 (mem_union_right _ (e.symm ▸ qz)))
  have inD : (mask G D h)=(mask G Q h) := by
    ext w; constructor
    · intro wm
      obtain ⟨nw,wd⟩ := mem_inter.mp wm
      rcases mem_union.mp wd with wa|wz'
      · exact mem_inter.mpr ⟨nw,mem_erase.mpr ⟨fun e => (mem_sdiff.mp hm).2
          (mem_union_left _ (mem_inter.mpr ⟨symN G (e ▸ nw),hj⟩)),wa⟩⟩
      · exact False.elim ((mem_sdiff.mp hm).2 (mem_union_right _
          (mem_inter.mpr ⟨symN G ((mem_singleton.mp wz') ▸ nw),hj⟩)))
    · exact fun m => mem_inter.mpr ⟨(mem_inter.mp m).1,mem_union_left _ (mem_of_mem_erase (mem_inter.mp m).2)⟩
  have ch : c h=0 := by
    change 2*(mask G D h).card-G.degree h=0; rw [inD,dh]; change 2*n h-8=0; rw [h4 h hm]
  have size := bal h hj; rw [dh,ch] at size
  have within : mask G J h⊆Z.erase q := by
    intro v vm
    have edge := (G.mem_neighborFinset _ _).mp (mem_inter.mp vm).1
    have vq : v≠q := by
      intro e; subst v
      have m : h∈mask G J q := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr edge.symm,hj⟩
      rw [isolated] at m; exact notMem_empty _ m
    refine mem_erase.mpr ⟨vq,?_⟩
    by_contra no
    have vb : v∈B := mem_sdiff.mpr ⟨(mem_inter.mp vm).2,no⟩
    rcases mem_union.mp (parts.symm ▸ vb) with vw|vh
    · have m : v∈mask G W h := mem_inter.mpr ⟨(mem_inter.mp vm).1,vw⟩
      rw [card_eq_zero.mp zero] at m; exact notMem_empty _ m
    · exact ih h hm v vh edge
  let U := mask G Q h
  let R := Z.erase q
  have rc : R.card=4 := by rw [show R=Z.erase q from rfl,card_erase_of_mem qz,zc]
  have allR : mask G J h=R := eq_of_subset_of_card_le within (by omega)
  have core : U∪R⊆N G h := union_subset inter_subset_left (allR ▸ (show mask G J h⊆N G h from inter_subset_left))
  have sep : Disjoint U R := Finset.disjoint_left.mpr fun v vu vr =>
    mem_compl.mp (mem_sdiff.mp (zs (mem_of_mem_erase vr))).1
      (mem_union_left _ (mem_of_mem_erase (mem_inter.mp vu).2))
  have avoid (v) (vm : v∈U∪R) : ¬G.Adj p v := by
    rcases mem_union.mp vm with vu|vr
    · exact neighbor_independent G sat.prop x p v px (mem_of_mem_erase (mem_inter.mp vu).2)
    · exact neighbor_independent G sat.prop z p v ((G.mem_neighborFinset _ _).mpr pz.symm)
        (mem_inter.mp (mem_of_mem_erase vr)).1
  have pn : p∉U∪R := by
    intro m; rcases mem_union.mp m with u|r
    · exact notMem_erase _ _ (mem_inter.mp u).2
    · exact mem_compl.mp (mem_sdiff.mp (zs (mem_of_mem_erase r))).1 pd
  have independent : G.IsIndepSet (insert p (U∪R) : Finset V) := by
    intro u um v vm _
    change u∈insert p (U∪R) at um; change v∈insert p (U∪R) at vm
    rcases mem_insert.mp um with rfl|um
    · rcases mem_insert.mp vm with rfl|vm
      · exact G.loopless.irrefl _
      · exact avoid _ vm
    · rcases mem_insert.mp vm with rfl|vm
      · exact fun e => avoid _ um e.symm
      · exact neighbor_independent G sat.prop h u v (core um) (core vm)
  have impossible := independent.card_le_indepNum.trans
    (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad).le
  rw [card_insert_of_notMem pn,card_union_of_disjoint sep,show U.card=4 from h4 h hm,rc] at impossible
  omega

#print axioms two_fives_cut_85

/-- When a five remains, it is unique and the remaining sub-eight
degrees are either six and seven, or three sevens. -/
theorem minimum_five_profiles_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (types : 14≤(univ.image (fun v => G.neighborFinset v)).card) (p : V) (dp : G.degree p=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    (∀ v,G.degree v=5 → v=p) ∧
      let n₆ := (univ.filter fun v => G.degree v=6).card
      let n₇ := (univ.filter fun v => G.degree v=7).card
      (n₆=1 ∧ n₇=1) ∨ (n₆=0 ∧ n₇=3) := by
  classical
  have unique (v) (dv : G.degree v=5) : v=p := by
    by_contra ne; exact bad (two_fives_cut_85 G sat order mass cap types v p ne dv dp)
  refine ⟨unique,?_⟩
  dsimp only
  have lower := (FourFinish85.remaining_five_six_85 G sat order mass cap types bad).1
  have pt (v) : 8-G.degree v=(if v=p then 3 else 0)+(if G.degree v=6 then 2 else 0)+
      (if G.degree v=7 then 1 else 0) := by
    by_cases eq : v=p
    · subst v; simp [dp]
    have d := lower v; have hi := cap v
    have nf : G.degree v≠5 := fun h => eq (unique v h)
    rcases (show G.degree v=6 ∨ G.degree v=7 ∨ G.degree v=8 by omega) with h|h|h <;> simp [eq,h]
  have count := sum_congr (s₁:=(univ : Finset V)) rfl (fun v _ => pt v)
  rw [totalDeficit G order mass cap] at count
  simp only [sum_add_distrib] at count
  have one : (∑ v : V,if v=p then 3 else 0)=(3:ℕ) := by simp
  have weight (k d : ℕ) : (∑ v : V,if G.degree v=k then d else 0)=(univ.filter fun v => G.degree v=k).card*d := by
    rw [←sum_filter,sum_const,Nat.nsmul_eq_mul]
  rw [one,weight,weight] at count; omega

#print axioms minimum_five_profiles_85
end Erdos23AdjacentNine.ExchangeTwins85
