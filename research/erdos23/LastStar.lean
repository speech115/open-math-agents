import IsolatedStar
/-! A global cut for every twelve-edge residual containing an independent five-set. -/
open Finset SimpleGraph
namespace Erdos23AdjacentNine
namespace LastStar

-- Columns correspond to a five-neighbor hub x, a common neighbor q of
-- all three vertices in the small part, and its exceptional vertex z.
-- A central vertex sees none, x alone, q alone, z alone, or both x and z.
private abbrev Count := Fin 5 → ℕ
private def kind (x q z : Bool) : Fin 5 :=
  if q then 2 else if x then (if z then 4 else 1) else if z then 3 else 0
private def bits (k : Fin 5) : Fin 3 → Bool :=
  ![decide (k=1 ∨ k=4),decide (k=2),decide (k=3 ∨ k=4)]
private def width : Count := ![5,2,5,4,3]
private def coll (i j : Fin 5) := decide (∃ t : Fin 3,bits i t=true ∧ bits j t=true)
private def weight (a : Count) (t : Fin 3) :=
  if t=0 then a 1+a 4 else if t=1 then a 2 else a 3+a 4
private def holes (a : Count) : Count := ![0,weight a 0,weight a 1,weight a 2,a 1+a 3+a 4]
private def fee (a b : Count) :=
  a 1*(weight b 0-1)+a 2*(weight b 1-4)+a 3*(weight b 2-3)+a 4*(b 1+b 3+b 4-2)
private def goodSide (a : Count) := decide (
  0<weight a 0 ∧ weight a 0<3 ∧ 0<weight a 1 ∧ weight a 1<5 ∧ 0<weight a 2)
private def possible (a b : Count) :=
  let x := weight a 0+weight b 0
  let q := weight a 1+weight b 1
  let z := weight a 2+weight b 2
  decide (z=6 ∧ ((x=3 ∧ q≤5 ∧ 2≤a 4+b 4 ∧ 5-q+fee a b+fee b a≤2) ∨
    (x=2 ∧ q=5 ∧ fee a b+fee b a=0)))
private def profiles := (List.Nat.antidiagonalTuple 5 6).filter goodSide
private def bucket (i : ℕ) := profiles.filter fun a => decide (weight a 0=i)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 6000000 in
private theorem scan : ∀ i : Fin 2,(bucket (i.val+1)).all (fun a => profiles.all (fun b => !possible a b))=true := by
  intro i; fin_cases i <;> decide +kernel

open private PentagonTwelve.dot PentagonTwelve.dot_eq from PentagonTwelve
open private FullCycle.counts FullCycle.sum_types from PentagonBridge
private theorem weight_sum (a : Count) (t : Fin 3) :
    weight a t=∑ i,a i*(if bits i t then 1 else 0) := by
  rw [←PentagonTwelve.dot_eq]
  fin_cases t
  · change a 1+a 4=a 0*0+a 1*1+a 2*0+a 3*0+a 4*1
    omega
  · change a 2=a 0*0+a 1*0+a 2*1+a 3*0+a 4*0
    omega
  · change a 3+a 4=a 0*0+a 1*0+a 2*0+a 3*1+a 4*1
    omega
private theorem holes_sum (a : Count) (i : Fin 5) :
    holes a i=∑ j,a j*(if coll i j then 1 else 0) := by
  rw [←PentagonTwelve.dot_eq]
  fin_cases i
  · change 0=a 0*0+a 1*0+a 2*0+a 3*0+a 4*0
    omega
  · change a 1+a 4=a 0*0+a 1*1+a 2*0+a 3*0+a 4*1
    omega
  · change a 2=a 0*0+a 1*0+a 2*1+a 3*0+a 4*0
    omega
  · change a 3+a 4=a 0*0+a 1*0+a 2*0+a 3*1+a 4*1
    omega
  · change a 1+a 3+a 4=a 0*0+a 1*1+a 2*0+a 3*1+a 4*1
    omega
private theorem fee_sum (a b : Count) :
    fee a b=∑ i,a i*(holes b i+1-width i) := by
  rw [←PentagonTwelve.dot_eq]
  change _=a 0*0+a 1*(weight b 0+1-2)+a 2*(weight b 1+1-5)+
    a 3*(weight b 2+1-4)+a 4*(b 1+b 3+b 4+1-3)
  have s (r n : ℕ) : r+1-(n+1)=r-n := by omega
  rw [Nat.mul_zero,Nat.zero_add,s (weight b 0) 1,s (weight b 1) 4,s (weight b 2) 3,s (b 1+b 3+b 4) 2]
  rfl

open scoped Classical
open private mask mask_add neighbor_independent residual_edge_frame Independent from AdjacentNine
open private root_sides from BicliqueRoot
open private TwelveResidual.central_pairs from CubicResidual
open private FullCycle.nonroot_budget from FullCycle
open private ResidualSupports.common_neighbor from Support13
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem rule_out (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    (F P I : Finset V) (defF : F=(G.neighborFinset u∪G.neighborFinset v)ᶜ)
    (cover : P∪I=F) (dis : Disjoint P I) (ip : Independent G P) (ii : Independent G I)
    (pc : P.card=3) (ic : I.card=5) (x y z : V) (parts : P={x,y,z})
    (xy : x≠y) (xz : x≠z) (yz : y≠z) (sorted : G.degree y≤G.degree x)
    (two : (G.neighborFinset z∩I).card=2) (all : ∀ h∈P,h≠z → ∀ t∈I,G.Adj h t) : False := by
  classical
  subst F
  let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
  let U := (G.neighborFinset u).erase v
  let D := (G.neighborFinset v).erase u
  let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
  let K := ({u,v}:Finset V)ᶜ
  let d (i : V) := 8-G.degree i
  change P∪I=F at cover
  let J := mask G F
  have xm : x∈P := by simp [parts]
  have ym : y∈P := by simp [parts]
  have zm : z∈P := by simp [parts]
  have xf : x∈F := cover ▸ mem_union_left I xm
  have yf : y∈F := cover ▸ mem_union_left I ym
  have zf : z∈F := cover ▸ mem_union_left I zm
  obtain ⟨q,hitQ⟩ := card_pos.mp (show 0<(G.neighborFinset z∩I).card by omega)
  have qm := (mem_inter.mp hitQ).2
  have qf : q∈F := cover ▸ mem_union_right P qm
  have zq := (G.mem_neighborFinset _ _).mp (mem_inter.mp hitQ).1
  have xq := all x xm xz q qm
  have yq := all y ym yz q qm
  have tri {a b c : V} (ab : G.Adj a b) (ac : G.Adj a c) : ¬G.Adj b c :=
    neighbor_independent G sat.prop a b c ((G.mem_neighborFinset _ _).mpr ab) ((G.mem_neighborFinset _ _).mpr ac)
  have inner (A : Finset V) (ind : Independent G A) {i : V} (im : i∈A) : mask G A i=∅ :=
    eq_empty_iff_forall_notMem.mpr (fun j jm => ind i im j (mem_inter.mp jm).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1))
  have exactX : J x=I := subset_antisymm (fun t tm =>
    (mem_union.mp (cover.symm ▸ (mem_inter.mp tm).2)).resolve_left
      (fun tp => ip x xm t tp ((G.mem_neighborFinset _ _).mp (mem_inter.mp tm).1)))
    (fun t tm => mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (all x xm xz t tm),cover ▸ mem_union_right P tm⟩)
  have exactQ : J q=P := by
    apply subset_antisymm
    · intro t tm
      exact (mem_union.mp (cover.symm ▸ (mem_inter.mp tm).2)).resolve_right
        (fun ti => ii q qm t ti ((G.mem_neighborFinset _ _).mp (mem_inter.mp tm).1))
    · intro t tm
      have ad : G.Adj q t := by
        rw [parts] at tm
        simp only [mem_insert,mem_singleton] at tm
        rcases tm with rfl|rfl|rfl
        · exact xq.symm
        · exact yq.symm
        · exact zq.symm
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ad,cover ▸ mem_union_left I tm⟩
  have dzF : (J z).card=2 := by
    have eq := mask_add G z P I dis
    rw [cover,inner P ip zm,card_empty,zero_add] at eq
    exact eq.trans two
  let pin : Fin 3 → V := ![x,q,z]
  let tag (w : V) := kind (decide (G.Adj w x)) (decide (G.Adj w q)) (decide (G.Adj w z))
  have marks (w) (i : Fin 3) : bits (tag w) i=true ↔ G.Adj w (pin i) := by
    fin_cases i <;> by_cases hx : G.Adj w x <;> by_cases hq : G.Adj w q <;> by_cases hz : G.Adj w z <;>
      first | exact False.elim (tri hx hq xq) | exact False.elim (tri hz hq zq) | simp [tag,kind,bits,pin,hx,hq,hz]
  have bound (w : V) : (J w).card≤width (tag w) := by
    have pure (h) (hm : h∈P) (hz : h≠z) (wh : G.Adj w h) : J w⊆P := by
      intro a am
      exact (mem_union.mp (cover.symm ▸ (mem_inter.mp am).2)).resolve_right (fun ai =>
        tri wh ((G.mem_neighborFinset _ _).mp (mem_inter.mp am).1) (all h hm hz a ai))
    have zWidth (wz : G.Adj w z) : (J w).card≤4 := by
      by_cases wh : G.Adj w x ∨ G.Adj w y
      · have subset := wh.elim (pure x xm xz) (pure y ym yz)
        have := card_le_card subset; omega
      · have sub : J w⊆insert z (I\G.neighborFinset z) := by
          intro a am
          have wa := (G.mem_neighborFinset _ _).mp (mem_inter.mp am).1
          rcases mem_union.mp (cover.symm ▸ (mem_inter.mp am).2) with m|m
          · simp only [parts,mem_insert,mem_singleton] at m
            rcases m with rfl|rfl|rfl
            · exact False.elim (wh (Or.inl wa))
            · exact False.elim (wh (Or.inr wa))
            · exact mem_insert_self ..
          · exact mem_insert_of_mem (mem_sdiff.mpr ⟨m,fun h => tri wz wa ((G.mem_neighborFinset _ _).mp h)⟩)
        have small := (card_le_card sub).trans (card_insert_le ..)
        rw [card_sdiff] at small
        omega
    by_cases wq : G.Adj w q
    · have sub : J w⊆I := fun a am =>
        (mem_union.mp (cover.symm ▸ (mem_inter.mp am).2)).resolve_left (fun ap =>
          tri wq ((G.mem_neighborFinset _ _).mp (mem_inter.mp am).1)
            ((G.mem_neighborFinset _ _).mp (mem_inter.mp (exactQ.symm ▸ ap : a∈J q)).1))
      simpa [tag,kind,width,wq] using ((card_le_card sub).trans_eq ic)
    by_cases wx : G.Adj w x
    · have sub := pure x xm xz wx
      by_cases wz : G.Adj w z
      · simpa [tag,kind,width,wq,wx,wz] using ((card_le_card sub).trans_eq pc)
      · have sub' : J w⊆P.erase z := fun i im => mem_erase.mpr
            ⟨fun e => wz (e ▸ (G.mem_neighborFinset _ _).mp (mem_inter.mp im).1),sub im⟩
        have l := card_le_card sub'
        rw [card_erase_of_mem zm,pc] at l
        simpa [tag,kind,width,wq,wx,wz] using l
    by_cases wz : G.Adj w z
    · simpa [tag,kind,width,wq,wx,wz] using zWidth wz
    by_cases wy : G.Adj w y
    · have h := card_le_card (pure y ym yz wy)
      simp [tag,kind,width,wq,wx,wz]; omega
    · have sub : J w⊆I := by
        intro a am
        apply (mem_union.mp (cover.symm ▸ (mem_inter.mp am).2)).resolve_left
        intro m
        have wa := (G.mem_neighborFinset _ _).mp (mem_inter.mp am).1
        simp only [parts,mem_insert,mem_singleton] at m
        rcases m with rfl|rfl|rfl
        · exact wx wa
        · exact wy wa
        · exact wz wa
      simpa [tag,kind,width,wq,wx,wz] using ((card_le_card sub).trans_eq ic)
  obtain ⟨join,sep,uc,dc,_,_⟩ := root_sides G sat.prop uv du dv
  change U∪D=C at join
  change Disjoint U D at sep
  have inF (i : Fin 3) : pin i∈F := by fin_cases i <;> first | exact xf | exact qf | exact zf
  let f (X : Finset V) := FullCycle.counts tag X
  have wt (X : Finset V) (i : Fin 3) : weight (f X) i=(mask G X (pin i)).card := by
    rw [weight_sum,FullCycle.sum_types]
    rw [show mask G X (pin i)=X.filter (fun x => G.Adj x (pin i)) by ext x; simp [mask,G.adj_comm,and_comm],card_filter]
    exact sum_congr rfl (fun x _ => if_congr (marks x i) rfl rfl)
  let room : Fin 3 → ℕ := ![3,5,6]
  have vol (i : Fin 3) : weight (f U) i+weight (f D) i+d (pin i)=room i := by
    rw [wt,wt]
    have h := (residual_edge_frame G sat.prop order cap uv du dv).2.2.2.1 _ (inF i)
    change (mask G C (pin i)).card+((J (pin i)).card+d (pin i))=8 at h
    rw [←join,mask_add G _ U D sep] at h
    fin_cases i
    · change (mask G U x).card+(mask G D x).card+((J x).card+d x)=8 at h
      rw [exactX,ic] at h
      change (mask G U x).card+(mask G D x).card+d x=3
      omega
    · change (mask G U q).card+(mask G D q).card+((J q).card+d q)=8 at h
      rw [exactQ,pc] at h
      change (mask G U q).card+(mask G D q).card+d q=5
      omega
    · change (mask G U z).card+(mask G D z).card+((J z).card+d z)=8 at h
      rw [dzF] at h
      change (mask G U z).card+(mask G D z).card+d z=6
      omega
  have touch (s t : V) (st : G.Adj s t) (x : V) (sx : ¬G.Adj s x) (tx : ¬G.Adj t x) :
      0<(mask G ((G.neighborFinset s).erase t) x).card := by
    obtain ⟨w,sw,xw⟩ := ResidualSupports.common_neighbor G sat (show s≠x from fun eq => tx (eq ▸ st.symm)) sx
    exact card_pos.mpr ⟨w,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xw,
      mem_erase.mpr ⟨fun eq => tx (eq ▸ xw.symm),(G.mem_neighborFinset _ _).mpr sw⟩⟩⟩
  have hit (i : Fin 3) : 0<weight (f U) i ∧ 0<weight (f D) i := by
    have n : ¬G.Adj u (pin i) ∧ ¬G.Adj v (pin i) := by simpa [F] using inF i
    rw [wt,wt]; exact ⟨touch u v uv _ n.1 n.2,touch v u uv.symm _ n.2 n.1⟩
  have hx := vol 0
  have hq := vol 1
  have hz := vol 2
  change weight (f U) 0+weight (f D) 0+d x=3 at hx
  change weight (f U) 1+weight (f D) 1+d q=5 at hq
  change weight (f U) 2+weight (f D) 2+d z=6 at hz
  have posX := hit 0
  have posQ := hit 1
  have posZ := hit 2
  have eligible (X : Finset V) (six : X.card=6) (ok : goodSide (f X)=true) : f X∈profiles := by
    apply List.mem_filter.mpr
    refine ⟨List.Nat.mem_antidiagonalTuple.mpr ?_,ok⟩
    simpa [f,six] using FullCycle.sum_types tag X (fun _ => 1)
  have eU := eligible U uc (decide_eq_true (show 0<weight (f U) 0 ∧ _ from
    ⟨posX.1,by omega,posQ.1,by omega,posZ.1⟩))
  have eD := eligible D dc (decide_eq_true (show 0<weight (f D) 0 ∧ _ from
    ⟨posX.2,by omega,posQ.2,by omega,posZ.2⟩))
  have fees (L R : Finset V) (row : ∀ x∈L,(R\G.neighborFinset x).card+1=(J x).card+d x) :
      fee (f L) (f R)≤∑ x∈L,d x := by
    rw [fee_sum,FullCycle.sum_types]
    apply sum_le_sum
    intro x xm
    have same : holes (f R) (tag x)=(R.filter (fun y => coll (tag x) (tag y))).card := by
      rw [holes_sum,FullCycle.sum_types,card_filter]
    have subset : R.filter (fun y => coll (tag x) (tag y))⊆R\G.neighborFinset x := by
      intro y ym
      obtain ⟨yr,shared⟩ := mem_filter.mp ym
      obtain ⟨i,xi,yi⟩ := of_decide_eq_true shared
      exact mem_sdiff.mpr ⟨yr,fun xy => tri ((marks x i).mp xi).symm ((marks y i).mp yi).symm ((G.mem_neighborFinset _ _).mp xy)⟩
    have small := card_le_card subset
    have h := row x xm
    have w := bound x
    rw [same]
    omega
  obtain ⟨ur,dr⟩ := TwelveResidual.central_pairs G sat cap uv du dv
  have fU := fees U D ur
  have fD := fees D U dr
  have inK (i) (im : i∈F) : i∈K := by
    have n : ¬G.Adj u i ∧ ¬G.Adj v i := by simpa [F] using im
    apply mem_compl.mpr
    simp only [mem_insert,mem_singleton]; rintro (rfl|rfl)
    · exact n.2 uv.symm
    · exact n.1 uv
  have separate : Disjoint C F := Finset.disjoint_left.mpr (fun _ cm fm => (mem_compl.mp fm) (mem_sdiff.mp cm).1)
  have total := sum_le_sum_of_subset (f:=d) (union_subset (show C⊆K from fun _ cm => mem_compl.mpr (mem_sdiff.mp cm).2) inK)
  rw [sum_union separate,←join,sum_union sep] at total
  have budget := FullCycle.nonroot_budget G order mass cap uv du dv K disjoint_compl_right
  change (∑ i∈K,d i)≤2 at budget
  have four := sum_le_sum_of_subset (f:=d) (s:=({x,y,z,q}:Finset V))
    (insert_subset xf (insert_subset yf (insert_subset zf (singleton_subset_iff.mpr qf))))
  rw [sum_insert (by simp [xy,xz,xq.ne]),sum_insert (by simp [yz,yq.ne]),sum_pair zq.ne] at four
  have feasible : possible (f U) (f D)=true := by
    unfold possible
    apply decide_eq_true
    by_cases full : G.degree x=8
    · have dx : d x=0 := by simp [d,full]
      have obstruction := AttachmentCut.five_neighbor_obstruction_86 G sat.prop order mass cap bad uv
        x xf full (show (J x).card=5 by rw [exactX,ic])
      have notNear : z∉G.neighborFinset x := fun m => ip x xm z zm ((G.mem_neighborFinset _ _).mp m)
      have outside : z∉G.neighborFinset x∪{u,v} := fun m =>
        (mem_union.mp m).elim notNear (mem_compl.mp (inK z zf))
      have whole := obstruction.2.1 z outside
      have zero : d z=0 := by simp [d,whole]
      have common := obstruction.2.2 z (mem_sdiff.mpr ⟨zf,notNear⟩)
      let A := U.filter (fun t => tag t=4)
      let B := D.filter (fun t => tag t=4)
      have sub : G.neighborFinset z∩G.neighborFinset x ⊆ (A∪B)∪J z := by
        intro t tm
        obtain ⟨zt,xt⟩ := mem_inter.mp tm
        have frame := (residual_edge_frame G sat.prop order cap uv du dv).2.2.1 z zf
        change mask G C z∪J z=G.neighborFinset z at frame
        rcases mem_union.mp (frame.symm ▸ zt) with central|res
        · have side := mem_union.mp (join.symm ▸ (mem_inter.mp central).2)
          have tx := ((G.mem_neighborFinset _ _).mp xt).symm
          have tz := ((G.mem_neighborFinset _ _).mp zt).symm
          have tq : ¬G.Adj t q := fun edge => tri tx edge xq
          have same : tag t=4 := by simp [tag,kind,tx,tq,tz]
          exact mem_union_left _ (side.elim (fun l => mem_union_left B (mem_filter.mpr ⟨l,same⟩))
            (fun r => mem_union_right A (mem_filter.mpr ⟨r,same⟩)))
        · exact mem_union_right _ res
      have small := (card_le_card sub).trans (card_union_le ..)
      have ab := card_union_le A B
      change 4≤(G.neighborFinset z∩G.neighborFinset x).card at common
      have crossCount : 2≤A.card+B.card := by omega
      change 2≤f U 4+f D 4 at crossCount
      exact ⟨by omega,Or.inl ⟨by omega,by omega,crossCount,by omega⟩⟩
    · have cx := cap x
      have dx : 1≤d x := by dsimp [d]; omega
      have dy : 1≤d y := by dsimp [d]; omega
      exact ⟨by omega,Or.inr ⟨by omega,by omega,by omega⟩⟩
  let i : Fin 2 := ⟨weight (f U) 0-1,by omega⟩
  have bU : f U∈bucket (i.val+1) := List.mem_filter.mpr ⟨eU,decide_eq_true (by dsimp [i]; omega)⟩
  have no := List.all_eq_true.mp (List.all_eq_true.mp (scan i) _ bU) _ eD
  simp [feasible] at no

/-- At twelve residual edges any independent five-set suffices for the
seventeen-deletion bound in the entire graph. -/
theorem adjacent_sevens_twelve_independent_five_cut_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=12 →
    ∀ I⊆F,I.card=5 → (∀ a∈I,∀ b∈I,¬G.Adj a b) →
      ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro F size I sub ic ind
  by_contra bad
  rcases IsolatedStar.adjacent_sevens_twelve_five_set_unique_shape_86 G sat order mass cap uv du dv size I sub ic ind with cut|shape
  · obtain ⟨c,low⟩ := cut; exact bad ⟨c,by omega⟩
  obtain ⟨ip,z,zm,two,all⟩ := shape
  let P := F\I
  have fc : F.card=8 := (residual_edge_frame G sat.prop order cap uv du dv).1
  have pc : P.card=3 := by rw [card_sdiff_of_subset sub,fc,ic]
  have twoH : (P.erase z).card=2 := by rw [card_erase_of_mem (show z∈P from zm),pc]
  obtain ⟨x,y,xy,pair⟩ := card_eq_two.mp twoH
  have xz := (mem_erase.mp (pair.symm ▸ (mem_insert_self x {y}) : x∈P.erase z)).1
  have yz := (mem_erase.mp (pair.symm ▸ (show y∈({x,y}:Finset V) by simp) : y∈P.erase z)).1
  have parts : P={x,y,z} := by rw [←insert_erase (show z∈P from zm),pair]; ext; simp; tauto
  have join : P∪I=F := sdiff_union_of_subset sub
  have sep : Disjoint P I := disjoint_sdiff.symm
  rcases le_total (G.degree y) (G.degree x) with le|le
  · exact rule_out G sat order mass cap uv du dv bad F P I rfl join sep ip ind pc ic x y z parts xy xz yz le two all
  · have swapped : P={y,x,z} := by rw [parts]; ext; simp; tauto
    exact rule_out G sat order mass cap uv du dv bad F P I rfl join sep ip ind pc ic y x z swapped xy.symm yz xz le two all

#print axioms adjacent_sevens_twelve_independent_five_cut_86

open private TwelveResidual.near_edge from CubicResidual

/-- A counterexample with twelve residual edges has independence number four.
Every bipartition of that residual therefore has two sides of size four. -/
theorem adjacent_sevens_twelve_four_bound_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=12 →
      (∀ A⊆F,(∀ i∈A,∀ j∈A,¬G.Adj i j) → A.card≤4) ∧
      (∃ A⊆F,A.card=4 ∧ (∀ i∈A,∀ j∈A,¬G.Adj i j)) ∧
      (∀ P Q : Finset V,P∪Q=F → Disjoint P Q →
        (∀ i∈P,∀ j∈P,¬G.Adj i j) → (∀ i∈Q,∀ j∈Q,¬G.Adj i j) → P.card=4 ∧ Q.card=4) := by
  classical
  intro F size
  have upper (A : Finset V) (sub : A⊆F) (ind : Independent G A) : A.card≤4 := by
    by_contra! hi
    obtain ⟨I,isub,ic⟩ := exists_subset_card_eq (show 5≤A.card by omega)
    exact bad (adjacent_sevens_twelve_independent_five_cut_86 G sat order mass cap uv du dv size I
      (isub.trans sub) ic (fun i im j jm => ind i (isub im) j (isub jm)))
  have fc : F.card=8 := (residual_edge_frame G sat.prop order cap uv du dv).1
  refine ⟨upper,?_,?_⟩
  · let N := mask G F
    have nc := TwelveResidual.adjacent_sevens_not_cubic_86 G sat order mass cap uv du dv
    obtain ⟨x,_,y,_,_,wide⟩ := TwelveResidual.near_edge G sat.prop F fc size nc
    have free (v : V) : Independent G (N v) := fun i im j jm =>
      neighbor_independent G sat.prop v i j (mem_inter.mp im).1 (mem_inter.mp jm).1
    have sub (v : V) : N v⊆F := inter_subset_right
    have ux := upper (N x) (sub x) (free x)
    have uy := upper (N y) (sub y) (free y)
    change 7≤(N x∪N y).card at wide
    have total := card_union_le (N x) (N y)
    by_cases h : (N x).card=4
    · exact ⟨N x,sub x,h,free x⟩
    · exact ⟨N y,sub y,by omega,free y⟩
  · intro P Q cover sep ip iq
    have up := upper P (cover ▸ subset_union_left) ip
    have uq := upper Q (cover ▸ subset_union_right) iq
    have sum := card_union_of_disjoint sep
    rw [cover,fc] at sum
    omega

#print axioms adjacent_sevens_twelve_four_bound_86

end LastStar
end Erdos23AdjacentNine
