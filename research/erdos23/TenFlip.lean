import TenRows
import TenCover

open SimpleGraph Finset
namespace Erdos23AdjacentNine.TenFlip
open scoped Classical
open private mask mask_add mask_disjoint Independent neighbor_independent residual_edge_frame
  loss_on_union hits mono insert_loss from AdjacentNine
open private root_sides from BicliqueRoot
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- In one of the two orientations of a properly coloured block, at most
half its external edges are monochromatic. Loss counts ordered pairs. -/
private theorem flip_block (S T : Finset V) (sep : Disjoint S T) (c f : V → Bool)
    (proper : ∀ x∈T,∀ y∈T,G.Adj x y → f x≠f y) :
    ∃ d, lossOn G (S∪T) d ≤ lossOn G S c + ∑ x∈T,(mask G S x).card := by
  classical
  let d (b : Bool) (x : V) := if x∈T then f x ^^ b else c x
  have old (b x) (h : x∈S) : d b x=c x := if_neg (fun m => disjoint_left.mp sep h m)
  have newc (b x) (h : x∈T) : d b x=(f x ^^ b) := if_pos h
  let cross (b : Bool) := ∑ x∈T,∑ y∈S,mono G (d b) x y
  have score (b) : lossOn G (S∪T) (d b)=lossOn G S c+2*cross b := by
    have s : lossOn G S (d b)=lossOn G S c := sum_congr rfl fun x hx => sum_congr rfl
      fun y hy => by simp [mono,old b x hx,old b y hy]
    have t : lossOn G T (d b)=0 := sum_eq_zero fun x hx => sum_eq_zero fun y hy => by
      by_cases edge : G.Adj x y
      · have ne := proper x hx y hy edge
        cases b <;> simp [mono,newc _ x hx,newc _ y hy,ne]
      · simp [mono,edge]
    rw [loss_on_union G S T sep,s,t,add_zero]
  have both : cross false+cross true=∑ x∈T,(mask G S x).card := by
    unfold cross
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    rw [←sum_add_distrib]
    have each (y) (hy : y∈S) : mono G (d false) x y+mono G (d true) x y =
        if G.Adj x y then 1 else 0 := by
      simp only [mono,newc _ x hx,old _ y hy]
      cases f x <;> cases c y <;> by_cases h : G.Adj x y <;> simp [h]
    rw [sum_congr rfl each,sum_boole]
    exact congrArg card (by ext y; simp [mask,and_comm])
  by_cases h : cross false≤cross true
  · exact ⟨d false,by rw [score]; omega⟩
  · exact ⟨d true,by rw [score]; omega⟩

/-- Colour two independent classes differently and give z the colour
of a class in which it has at most two neighbours. -/
private theorem add_to_classes (X Y : Finset V) (z : V) (sep : Disjoint X Y)
    (ix : Independent G X) (iy : Independent G Y) (fresh : z∉X∪Y)
    (small : (mask G X z).card≤2 ∨ (mask G Y z).card≤2) :
    ∃ c,lossOn G (insert z (X∪Y)) c≤4 := by
  classical
  let c (x : V) := decide (x∈X)
  have blue (x) (h : x∈X) : c x=true := by simp [c,h]
  have red (x) (h : x∈Y) : c x=false := by
    simp [c,show x∉X from fun hx => disjoint_left.mp sep hx h]
  have zero : lossOn G (X∪Y) c=0 := sum_eq_zero fun x hx => sum_eq_zero fun y hy => by
    rcases mem_union.mp hx with h|h <;> rcases mem_union.mp hy with k|k
    · simp [mono,ix x h y k]
    · simp [mono,blue x h,red y k]
    · simp [mono,red x h,blue y k]
    · simp [mono,iy x h y k]
  have count (b : Bool) : hits G (X∪Y) c z b =
      (if b then (mask G X z).card else (mask G Y z).card) := by
    unfold hits
    rw [sum_boole]
    apply Eq.trans (congrArg card (show (X∪Y).filter (fun y => G.Adj z y ∧ b=c y) =
      if b then mask G X z else mask G Y z by
      ext y
      by_cases hx : y∈X
      · have hy : y∉Y := fun m => disjoint_left.mp sep hx m
        cases b <;> simp [mask,blue y hx,hx,hy]
      · by_cases hy : y∈Y
        · cases b <;> simp [mask,red y hy,hx,hy]
        · cases b <;> simp [mask,hx,hy]))
    cases b <;> rfl
  rcases small with k|k
  · exact ⟨Function.update c z true,by rw [insert_loss G _ c z fresh,zero,count]; simp; omega⟩
  · exact ⟨Function.update c z false,by rw [insert_loss G _ c z fresh,zero,count]; simp; omega⟩

/-- On the retained biclique and the eight residual vertices, a pair of
opposite rows covers seven residual vertices. Only the eighth vertex can
cause monochromatic edges. -/
private theorem retained (ht : G.CliqueFree 3) (F A B : Finset V) (fc : F.card=8)
    (away : Disjoint F (A∪B)) (complete : ∀ a∈A,∀ b∈B,G.Adj a b)
    (a b : V) (am : a∈A) (bm : b∈B) (p4 : (mask G F a).card=4)
    (q3 : (mask G F b).card=3) (limit : ∀ z∈F,(mask G F z).card≤4)
    (widthA : ∀ x∈A,∀ z∈F,G.Adj z x → (mask G F x).card=4)
    (widthB : ∀ x∈B,∀ z∈F,G.Adj z x → (mask G F x).card=3) :
    ∃ c,lossOn G (F∪(A∪B)) c≤4 := by
  classical
  let P := mask G F a
  let Q := mask G F b
  have pf : P⊆F := inter_subset_right
  have qf : Q⊆F := inter_subset_right
  have pq := mask_disjoint G ht F (complete a am b bm)
  have sz : (F\(P∪Q)).card=1 := by
    rw [card_sdiff_of_subset (union_subset pf qf),card_union_of_disjoint pq,fc,p4,q3]
  obtain ⟨z,hz⟩ := card_eq_one.mp sz
  have zm : z∈F\(P∪Q) := hz.symm ▸ mem_singleton_self _
  obtain ⟨zf,zout⟩ := mem_sdiff.mp zm
  let X := A∪Q
  let Y := B∪P
  have xn : X⊆G.neighborFinset b := union_subset
    (fun x xm => (G.mem_neighborFinset _ _).mpr (complete x xm b bm).symm) inter_subset_left
  have yn : Y⊆G.neighborFinset a := union_subset
    (fun x xm => (G.mem_neighborFinset _ _).mpr (complete a am x xm)) inter_subset_left
  have sep : Disjoint X Y := (show Disjoint (G.neighborFinset b) (G.neighborFinset a) by
    simpa [mask] using mask_disjoint G ht univ (complete a am b bm).symm).mono xn yn
  have zoff := fun h => disjoint_left.mp away zf h
  have fresh : z∉X∪Y := by
    simp only [X,Y,mem_union] at *
    tauto
  have cover : insert z (X∪Y)=F∪(A∪B) := by
    have part := sdiff_union_of_subset (union_subset pf qf)
    rw [hz] at part
    change {z}∪(P∪Q)=F at part
    change insert z ((A∪Q)∪(B∪P))=_
    rw [insert_eq,←part]
    ac_rfl
  -- A neighbour x of z has an independent row disjoint from the opposite
  -- pivot row L. At most one residual vertex outside L escapes x's row.
  have spare (K L : Finset V) (kf : K⊆F) (lf : L⊆F) (kl : Disjoint K L)
      (x : V) (zx : G.Adj z x) (sepL : Disjoint (mask G F x) L)
      (seven : L.card+(mask G F x).card=7) : (mask G K z).card≤1 := by
    have sub : mask G F x⊆F\L := fun t tm => mem_sdiff.mpr
      ⟨(mem_inter.mp tm).2,fun h => disjoint_left.mp sepL tm h⟩
    have bound : mask G K z⊆(F\L)\mask G F x := by
      intro t tm
      obtain ⟨n,k⟩ := mem_inter.mp tm
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨kf k,fun l => disjoint_left.mp kl k l⟩,
        fun h => disjoint_left.mp (mask_disjoint G ht F zx) (mem_inter.mpr ⟨n,kf k⟩) h⟩
    have h := card_le_card bound
    rw [card_sdiff_of_subset sub,card_sdiff_of_subset lf,fc] at h
    omega
  have emptyMask (K : Finset V) (none : ¬∃ x∈K,G.Adj z x) : mask G K z=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x h
    exact none ⟨x,(mem_inter.mp h).2,(G.mem_neighborFinset _ _).mp (mem_inter.mp h).1⟩
  have aq : Disjoint A Q := away.symm.mono subset_union_left qf
  have bp : Disjoint B P := away.symm.mono subset_union_right pf
  have small : (mask G X z).card≤2 ∨ (mask G Y z).card≤2 := by
    rw [mask_add G z A Q aq,mask_add G z B P bp]
    by_cases touch : ∃ x∈A,G.Adj z x
    · obtain ⟨x,xm,zx⟩ := touch
      have none : ¬∃ y∈B,G.Adj z y := by
        rintro ⟨y,ym,zy⟩
        exact neighbor_independent G ht z x y (by simpa using zx) (by simpa using zy) (complete x xm y ym)
      have h := spare P Q pf qf pq x zx (mask_disjoint G ht F (complete x xm b bm))
        (by rw [q3,widthA x xm z zf zx])
      rw [emptyMask B none,card_empty,zero_add]
      exact Or.inr (by omega)
    rw [emptyMask A touch,card_empty,zero_add]
    by_cases touchB : ∃ y∈B,G.Adj z y
    · obtain ⟨y,ym,zy⟩ := touchB
      have h := spare Q P qf pf pq.symm y zy (mask_disjoint G ht F (complete a am y ym).symm)
        (by rw [p4,widthB y ym z zf zy])
      exact Or.inl (by omega)
    rw [emptyMask B touchB,card_empty,zero_add]
    have sub : mask G (P∪Q) z⊆mask G F z := fun _ h => mem_inter.mpr ⟨(mem_inter.mp h).1,(union_subset pf qf) (mem_inter.mp h).2⟩
    have h := (card_le_card sub).trans (limit z zf)
    rw [mask_add G z P Q pq] at h
    omega
  rw [←cover]
  exact add_to_classes G X Y z sep
    (fun x xm y ym => neighbor_independent G ht b x y (xn xm) (xn ym))
    (fun x xm y ym => neighbor_independent G ht a x y (yn xm) (yn ym)) fresh small

/-- If the eight common nonneighbors span a nonbipartite ten-edge graph,
the whole graph admits a cut with at most seventeen monochromatic edges. -/
theorem adjacent_sevens_ten_nonbipartite_cut_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=10 →
    (¬∃ c : V → Bool,∀ x∈F,∀ y∈F,G.Adj x y → c x≠c y) →
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro F size nonbip
  let N := G.neighborFinset
  let U := (N u).erase v
  let D := (N v).erase u
  let J := mask G F
  let Uw := U.filter (fun x => (J x).card=4)
  let Dw := D.filter (fun x => (J x).card=4)
  let Us := U\Uw
  let Ds := D\Dw
  obtain ⟨_,ud,uc,dc,iu,id⟩ := root_sides G sat.prop uv du dv
  obtain ⟨uw,_,rowU,shortU⟩ := TenRows.adjacent_sevens_ten_nonbipartite_structure_86
    G sat order mass cap uv du dv size nonbip U D (Or.inl ⟨rfl,rfl⟩)
  obtain ⟨dw,_,_,shortD⟩ := TenRows.adjacent_sevens_ten_nonbipartite_structure_86
    G sat order mass cap uv du dv size nonbip D U (Or.inr ⟨rfl,rfl⟩)
  change Uw.card=3 at uw
  change Dw.card=3 at dw
  have usw : Us.card=3 := by change (U\Uw).card=3; rw [card_sdiff_of_subset (filter_subset ..),uc,uw]
  have dsw : Ds.card=3 := by change (D\Dw).card=3; rw [card_sdiff_of_subset (filter_subset ..),dc,dw]
  have vn : v∈N u := (G.mem_neighborFinset _ _).mpr uv
  have un : u∈N v := (G.mem_neighborFinset _ _).mpr uv.symm
  let A := insert v Uw
  let B := insert u Ds
  let T := Us∪Dw
  let S := F∪(A∪B)
  have an : A⊆N u := insert_subset vn ((filter_subset ..).trans (erase_subset ..))
  have bn : B⊆N v := insert_subset un (sdiff_subset.trans (erase_subset ..))
  have sn : Us⊆N u := sdiff_subset.trans (erase_subset ..)
  have wn : Dw⊆N v := (filter_subset ..).trans (erase_subset ..)
  have dis : Disjoint (N u) (N v) := by simpa [N,mask] using mask_disjoint G sat.prop univ uv
  have fa : Disjoint F (A∪B) := (show Disjoint F (N u∪N v) from disjoint_compl_left).mono_right
    (union_subset_union an bn)
  have complete (x) (xm : x∈A) (y) (ym : y∈B) : G.Adj x y := by
    rcases mem_insert.mp xm with rfl|xw
    · exact (G.mem_neighborFinset _ _).mp (bn ym)
    rcases mem_insert.mp ym with rfl|ys
    · exact ((G.mem_neighborFinset _ _).mp (an (mem_insert_of_mem xw))).symm
    have hit : y∈G.neighborFinset x∩D := by rw [rowU x xw]; exact ys
    exact (G.mem_neighborFinset _ _).mp (mem_inter.mp hit).1
  have fc : F.card=8 := (residual_edge_frame G sat.prop order cap uv du dv).1
  have limit (x : V) : (J x).card≤4 := by
    by_contra! high
    obtain ⟨I,sub,sz⟩ := exists_subset_card_eq (show 5≤(J x).card by omega)
    exact nonbip (TenFive.adjacent_sevens_ten_independent_five_86 G sat order mass cap uv du dv
      size I (sub.trans inter_subset_right) sz (fun i im j jm => neighbor_independent G sat.prop x i j
        (mem_inter.mp (sub im)).1 (mem_inter.mp (sub jm)).1))
  obtain ⟨a,am⟩ := card_pos.mp (show 0<Uw.card by omega)
  obtain ⟨b,bm⟩ := card_pos.mp (show 0<Ds.card by omega)
  have off (z) (zf : z∈F) : z∉N u∪N v := mem_compl.mp zf
  obtain ⟨c,hc⟩ := retained G sat.prop F A B fc fa complete a b (mem_insert_of_mem am)
    (mem_insert_of_mem bm) (mem_filter.mp am).2 (shortD b bm).1 (fun z _ => limit z)
    (by
      intro x xm z zf zx
      rcases mem_insert.mp xm with rfl|m
      · exact False.elim (off z zf (mem_union_right _ ((G.mem_neighborFinset _ _).mpr zx.symm)))
      · exact (mem_filter.mp m).2)
    (by
      intro x xm z zf zx
      rcases mem_insert.mp xm with rfl|m
      · exact False.elim (off z zf (mem_union_left _ ((G.mem_neighborFinset _ _).mpr zx.symm)))
      · exact (shortD x m).1)
  have sd : Disjoint Us Dw := dis.mono sn wn
  have au : Disjoint A Us := disjoint_left.mpr (by
    intro x xm xs
    rcases mem_insert.mp xm with rfl|w
    · exact (mem_erase.mp (mem_sdiff.mp xs).1).1 rfl
    · exact (mem_sdiff.mp xs).2 w)
  have bd : Disjoint B Dw := disjoint_left.mpr (by
    intro x xm xw
    rcases mem_insert.mp xm with rfl|s
    · exact (mem_erase.mp (mem_filter.mp xw).1).1 rfl
    · exact (mem_sdiff.mp s).2 xw)
  have sep : Disjoint S T := disjoint_union_left.mpr ⟨disjoint_compl_left.mono_right
    (union_subset_union sn wn),disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨au,dis.mono an wn⟩,
       disjoint_union_right.mpr ⟨dis.symm.mono bn sn,bd⟩⟩⟩
  have full : S∪T=univ := by
    have left : A∪Us=N u := by
      change insert v Uw∪(U\Uw)=N u
      rw [insert_union,union_comm Uw,sdiff_union_of_subset (filter_subset ..),insert_erase vn]
    have right : B∪Dw=N v := by
      change insert u (D\Dw)∪Dw=N v
      rw [insert_union,sdiff_union_of_subset (filter_subset ..),insert_erase un]
    calc
      S∪T = F∪((A∪Us)∪(B∪Dw)) := by dsimp only [S,T]; ac_rfl
      _ = univ := by
        rw [left,right]
        ext x
        simp only [F,N,mem_union,mem_compl,mem_univ,iff_true]
        tauto
  have bic (x) (xm : x∈Us) (y) (ym : y∈Dw) : G.Adj x y :=
    (G.mem_neighborFinset _ _).mp ((shortU x xm).2.1 ym)
  have row (x) (xm : x∈T) : (mask G S x).card≤5 := by
    have inside : 3≤(mask G T x).card := by
      rcases mem_union.mp xm with xs|xw
      · rw [←dw]
        exact card_le_card (fun y ym => mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (bic x xs y ym),mem_union_right _ ym⟩)
      · rw [←usw]
        exact card_le_card (fun y ym => mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (bic y ym x xw).symm,mem_union_left _ ym⟩)
    have deg := mask_add G x S T sep
    rw [full] at deg
    have eq : (mask G univ x).card=G.degree x := by simp [mask]
    rw [eq] at deg
    have := cap x
    omega
  let f (x : V) := decide (x∈Us)
  have proper (x) (xm : x∈T) (y) (ym : y∈T) (edge : G.Adj x y) : f x≠f y := by
    by_cases xs : x∈Us <;> by_cases ys : y∈Us
    · exact False.elim (iu x (mem_sdiff.mp xs).1 y (mem_sdiff.mp ys).1 edge)
    · simp [f,xs,ys]
    · simp [f,xs,ys]
    · have xw := (mem_union.mp xm).resolve_left xs
      have yw := (mem_union.mp ym).resolve_left ys
      exact False.elim (id x (mem_filter.mp xw).1 y (mem_filter.mp yw).1 edge)
  have bound := sum_le_sum (s:=T) row
  have tc : T.card=6 := by rw [show T=Us∪Dw from rfl,card_union_of_disjoint sd,usw,dw]
  rw [sum_const,Nat.nsmul_eq_mul,tc] at bound
  obtain ⟨d,hd⟩ := flip_block G S T sep c f proper
  rw [full] at hd
  change lossOn G S c≤4 at hc
  exact ⟨d,by omega⟩
#print axioms adjacent_sevens_ten_nonbipartite_cut_86

/-- In any remaining ten-edge obstruction a proper bipartition of the
residual has smaller side of size three or four. -/
theorem adjacent_sevens_ten_obstruction_partition_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=10 →
    (¬∃ c : V → Bool,lossOn G univ c≤34) →
    ∃ P⊆F, (P.card=3 ∨ P.card=4) ∧
      (∀ i∈P,∀ j∈P,¬G.Adj i j) ∧ (∀ i∈F\P,∀ j∈F\P,¬G.Adj i j) := by
  classical
  intro F size bad
  obtain ⟨c,proper⟩ : ∃ c : V → Bool,∀ i∈F,∀ j∈F,G.Adj i j → c i≠c j := by
    by_contra h
    exact bad (adjacent_sevens_ten_nonbipartite_cut_86 G sat order mass cap uv du dv size h)
  let side (b : Bool) := F.filter (fun x => c x=b)
  have join : side true∪side false=F := by ext x; cases h : c x <;> simp [side,h]
  have sep : Disjoint (side true) (side false) := disjoint_left.mpr (by
    intro x ht hf
    exact Bool.noConfusion ((mem_filter.mp ht).2.symm.trans (mem_filter.mp hf).2))
  have ind (b) : Independent G (side b) := fun i im j jm ij => proper i (mem_filter.mp im).1
    j (mem_filter.mp jm).1 ij ((mem_filter.mp im).2.trans (mem_filter.mp jm).2.symm)
  have limit := (TenSix.adjacent_sevens_counterexample_range_86 G sat order mass cap uv du dv bad).2.2 size
  have small (P Q : Finset V) (cover : P∪Q=F) (dis : Disjoint P Q)
      (ip : Independent G P) (iq : Independent G Q) (le : P.card≤Q.card) :
      P⊆F ∧ (P.card=3 ∨ P.card=4) ∧ Independent G P ∧ Independent G (F\P) := by
    have pf : P⊆F := cover ▸ subset_union_left
    have qf : Q⊆F := cover ▸ subset_union_right
    have count := card_union_of_disjoint dis
    have fc : F.card=8 := (residual_edge_frame G sat.prop order cap uv du dv).1
    rw [cover,fc] at count
    have high := limit Q qf iq
    have sub : F\P⊆Q := fun i m => (mem_union.mp (cover.symm ▸ (mem_sdiff.mp m).1)).resolve_left (mem_sdiff.mp m).2
    exact ⟨pf,by omega,ip,fun i im j jm => iq i (sub im) j (sub jm)⟩
  by_cases le : (side true).card≤(side false).card
  · exact ⟨_,small _ _ join sep (ind true) (ind false) le⟩
  · exact ⟨_,small _ _ ((union_comm ..).trans join) sep.symm (ind false) (ind true) (le_of_not_ge le)⟩
#print axioms adjacent_sevens_ten_obstruction_partition_86

end Erdos23AdjacentNine.TenFlip
