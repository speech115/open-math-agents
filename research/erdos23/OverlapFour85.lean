import RowBound85

/-! The exterior pair at overlap four in the 85-edge minimum-seven branch. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.OverlapFour85
open private Independent mask mask_add mask_disjoint neighbor_independent volume_union independent_zero
  volume_peel shift_into loss_by_sides equal_of_neighbor_subset complete_to_independent from AdjacentNine
open private six_low symm_mem row_at from FivePair85
open private ind_union from FiveAvoid85
open private trace_product from PairTypes85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Maximality reconstructs a common neighbour row from its exterior trace. -/
theorem exterior_trace_row (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (A E : Finset V) (ind : ∀ a∈A,∀ b∈A,¬G.Adj a b) (f : V)
    (pos : (G.neighborFinset f).Nonempty) (env : G.neighborFinset f⊆A∪E) :
    let T := G.neighborFinset f∩E
    G.neighborFinset f=T∪(A\T.biUnion fun t => G.neighborFinset t) := by
  classical
  intro T
  let U := A\T.biUnion fun t => G.neighborFinset t
  have sub : G.neighborFinset f⊆T∪U := by
    intro v vm
    rcases mem_union.mp (env vm) with va|ve
    · apply mem_union_right _ (mem_sdiff.mpr ⟨va,?_⟩)
      intro h; obtain ⟨t,tm,vt⟩ := mem_biUnion.mp h
      exact neighbor_independent G sat.prop f t v (mem_inter.mp tm).1 vm ((G.mem_neighborFinset _ _).mp vt)
    · exact mem_union_left _ (mem_inter.mpr ⟨vm,ve⟩)
  have ii : Independent G (T∪U) := ind_union G T U
    (fun a am b bm => neighbor_independent G sat.prop f a b (mem_inter.mp am).1 (mem_inter.mp bm).1)
    (fun a am b bm => ind a (mem_sdiff.mp am).1 b (mem_sdiff.mp bm).1)
    (fun t tm u um e => (mem_sdiff.mp um).2 (mem_biUnion.mpr ⟨t,tm,(G.mem_neighborFinset _ _).mpr e⟩))
  obtain ⟨q,qf⟩ := pos
  exact complete_to_independent G sat ii (fun fm => ii f fm q (sub qf) ((G.mem_neighborFinset _ _).mp qf)) sub

#print axioms exterior_trace_row

/-- The degree and residual edge constraints forced by a hypothetical exterior edge. -/
theorem exterior_edge_frame_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (floor : ∀ v,7≤G.degree v) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    (x : V) (dx : G.degree x=8) (unique : ∀ v,G.neighborFinset v=G.neighborFinset x → v=x)
    (P : Finset V) (inside : P⊆G.neighborFinset x) (four : P.card=4) (low : ∀ p∈P,G.degree p=7)
    (full : ∀ t∈G.neighborFinset x\P,G.degree t=8)
    (q r : V) (qm : q∈G.neighborFinset x\P) (rm : r∈G.neighborFinset x\P)
    (diff : G.neighborFinset q≠G.neighborFinset r)
    (rows : ∀ t∈G.neighborFinset x\P,G.neighborFinset t=G.neighborFinset q ∨ G.neighborFinset t=G.neighborFinset r)
    (fc : (G.neighborFinset q∩G.neighborFinset r).card=4)
    (i j : V) (pair : (G.neighborFinset x)ᶜ\(G.neighborFinset q∪G.neighborFinset r)={i,j})
    (edge : G.Adj i j) :
    let A := G.neighborFinset x
    let F := G.neighborFinset q∩G.neighborFinset r
    let R := (A∪{i,j})ᶜ\F
    (∑ v∈R,(G.neighborFinset v∩R).card)=28 ∧
    ∃ u v,((u=i ∧ v=j) ∨ (u=j ∧ v=i)) ∧ G.degree u=8 ∧ G.degree v=7 ∧
      (G.neighborFinset u∩A).card=2 ∧ (G.neighborFinset u∩R).card=4 := by
  classical
  intro A F R
  let N (v : V) := G.neighborFinset v
  let E : Finset V := {i,j}
  let S := A∪E
  let B := N q∪N r
  let I (a : V) := mask G A a
  let T (a : V) := mask G F a
  have sym {t w} (h : t∈N w) : w∈N t := symm_mem G h
  have size (v) : (N v).card=G.degree v := G.card_neighborFinset_eq_degree _
  have ic : i∈E := mem_insert_self _ _
  have jc : j∈E := mem_insert_of_mem (mem_singleton_self _)
  change Aᶜ\B=E at pair
  change ∀ t∈A\P,N t=N q ∨ N t=N r at rows
  have dq := full q qm; have dr := full r rm
  have ac : A.card=8 := (size x).trans dx
  have ay := (mem_sdiff.mp qm).1
  have ia : Independent G A := fun a ma b mb => neighbor_independent G sat.prop x a b ma mb
  have xF : x∈F := mem_inter.mpr ⟨sym (mem_sdiff.mp qm).1,sym (mem_sdiff.mp rm).1⟩
  have out (a) (am : a∈E) := mem_compl.mp (mem_sdiff.mp (pair.symm ▸ am)).1
  have avoidB (a) (am : a∈E) := (mem_sdiff.mp (pair.symm ▸ am)).2
  have dis : Disjoint A E := Finset.disjoint_left.mpr fun a m e => out a e m
  have ip (a) (am : a∈E) : I a⊆P := by
    intro t m; by_contra np
    have at' := sym (mem_inter.mp m).1
    rcases rows t (mem_sdiff.mpr ⟨(mem_inter.mp m).2,np⟩) with e|e
    · exact avoidB a am (mem_union_left _ (e ▸ at'))
    · exact avoidB a am (mem_union_right _ (e ▸ at'))
  have ine (a) (am : a∈E) : (I a).Nonempty := by
    have nx : a≠x := fun e => avoidB a am (mem_union_left _ (e.symm ▸ sym (mem_sdiff.mp qm).1))
    obtain ⟨s,ha,hx,ca,cx⟩ := exists_of_maximal_cliqueFree_not_adj (n:=2) sat nx
      (fun e => out a am ((G.mem_neighborFinset _ _).mpr e.symm))
    have one : s.card=1 := by have h := ca.2; rw [card_insert_of_notMem ha] at h; omega
    obtain ⟨t,rfl⟩ := card_eq_one.mp one
    exact ⟨t,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (ca.1 (by simp) (by simp) (by simpa using ha)),
      (G.mem_neighborFinset _ _).mpr (cx.1 (by simp) (by simp) (by simpa using hx))⟩⟩
  obtain ⟨_,_,_,env0⟩ := RowBound85.two_pair_intersection_85 G sat order x dx unique q r (mem_sdiff.mp qm).1 (mem_sdiff.mp rm).1 dq dr diff
  have env (f) (fm : f∈F) : N f⊆S := by have h := env0 f fm; rw [show (G.neighborFinset x)ᶜ\(G.neighborFinset q∪G.neighborFinset r)=E from pair] at h; exact h
  have fs : F⊆Sᶜ := by
    intro f fm; apply mem_compl.mpr; intro h
    rcases mem_union.mp h with fa|fe
    · exact ia q ay f fa ((G.mem_neighborFinset _ _).mp (mem_inter.mp fm).1)
    · exact avoidB f fe (mem_union_left _ (mem_inter.mp fm).1)
  have coverR : R∪F=Sᶜ := sdiff_union_of_subset fs
  have rf : Disjoint R F := sdiff_disjoint
  have fi : Independent G F := fun a ma b mb => neighbor_independent G sat.prop q a b (mem_inter.mp ma).1 (mem_inter.mp mb).1
  have bound (K : Finset V) (ik : Independent G K) : K.card≤8 :=
    (show G.IsIndepSet K from fun _ h _ m _ => ik _ h _ m).card_le_indepNum.trans
      (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad).le
  have rcap (a) : (mask G R a).card≤4 := by
    have h := bound _ (ind_union G F (mask G R a) fi
      (fun v m w n => neighbor_independent G sat.prop a v w (mem_inter.mp m).1 (mem_inter.mp n).1)
      (fun f fm v vm e => mem_compl.mp (mem_sdiff.mp (mem_inter.mp vm).2).1 (env f fm ((G.mem_neighborFinset _ _).mpr e))))
    have dd : Disjoint F (mask G R a) := rf.symm.mono_right inter_subset_right
    rw [card_union_of_disjoint dd,fc] at h; omega
  have part (a) : G.degree a=(I a).card+(mask G E a).card+(T a).card+(mask G R a).card := by
    have h := mask_add G a S Sᶜ disjoint_compl_right
    have h' := mask_add G a R F rf; rw [coverR] at h'
    rw [union_compl,show (mask G univ a).card=G.degree a by simp [mask],h',show S=A∪E from rfl,mask_add G a A E dis] at h
    change G.degree a=(mask G A a).card+(mask G E a).card+(mask G F a).card+(mask G R a).card
    omega
  have adjPair {a b : V} (ab : G.Adj a b) (eq : ({a,b}:Finset V)=E) : mask G E a={b} := by
    rw [←eq]; ext t; simp [mask,ab]
  have adjacent {a b : V} (orient : (a=i ∧ b=j) ∨ (a=j ∧ b=i)) : G.Adj a b ∧ ({a,b}:Finset V)=E := by
    rcases orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨edge,rfl⟩
    · exact ⟨edge.symm,pair_comm ..⟩
  have anti {a b : V} (ab : G.Adj a b) : Disjoint (T a) (T b) := mask_disjoint G sat.prop F ab
  have family : insert x (T i∪T j)=F := by
    ext f; constructor
    · intro m; rcases mem_insert.mp m with e|h
      · exact e ▸ xF
      · exact (mem_union.mp h).elim (fun m => (mem_inter.mp m).2) (fun m => (mem_inter.mp m).2)
    · intro fm; by_cases fx : f=x
      · exact mem_insert.mpr (Or.inl fx)
      obtain ⟨t,tf,ta⟩ := not_subset.mp (show ¬N f⊆A from fun h => fx (unique f (equal_of_neighbor_subset G sat h)))
      have tz := (mem_union.mp (env f fm tf)).resolve_left ta
      apply mem_insert_of_mem
      rcases mem_insert.mp tz with ti|tj
      · exact mem_union_left _ (mem_inter.mpr ⟨sym (ti ▸ tf),fm⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨sym (mem_singleton.mp tj ▸ tf),fm⟩)
  have xout (a) (am : a∈E) : x∉T a := fun m => out a am (sym (mem_inter.mp m).1)
  have ts := congrArg Finset.card family
  rw [card_insert_of_notMem (fun m => (mem_union.mp m).elim (xout i ic) (xout j jc)),card_union_of_disjoint (anti edge),fc] at ts
  have seen (a b) (orient : (a=i ∧ b=j) ∨ (a=j ∧ b=i)) : (T b).Nonempty := by
    obtain ⟨ab,eq⟩ := adjacent orient
    have am : a∈E := eq ▸ mem_insert_self _ _
    obtain ⟨p,pm⟩ := ine a am
    have pa := (mem_inter.mp pm).2
    have pp := ip a am pm
    have ep : mask G E p={a} := by
      have ap := sym (mem_inter.mp pm).1
      have bp : b∉N p := fun bp => neighbor_independent G sat.prop p a b ap bp ab
      rw [←eq]; ext t
      simp only [mask,mem_inter,mem_insert,mem_singleton]
      constructor
      · rintro ⟨h,e|e⟩
        · exact e
        · exact False.elim (bp (e ▸ h))
      · rintro rfl; exact ⟨ap,Or.inl rfl⟩
    have family' : insert x (T a∪T b)=F := by
      rcases orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact family
      · rwa [union_comm] at family
    have subF : T p⊆insert x (T b) := by
      intro f fm
      rcases mem_insert.mp (family'.symm ▸ (mem_inter.mp fm).2) with fx|h
      · exact mem_insert.mpr (Or.inl fx)
      · exact mem_insert_of_mem ((mem_union.mp h).resolve_left (fun fa => neighbor_independent G sat.prop f p a
          (sym (mem_inter.mp fm).1) (sym (mem_inter.mp fa).1) ((G.mem_neighborFinset _ _).mp (mem_inter.mp pm).1).symm))
    have subcard := card_le_card subF
    have h := part p
    have empty : I p=∅ := eq_empty_iff_forall_notMem.mpr fun t m => ia p pa t (mem_inter.mp m).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)
    rw [empty,ep,card_empty,card_singleton,low p pp] at h
    have := rcap p; have := card_insert_le x (T b); exact card_pos.mp (by omega)
  have ti := seen j i (Or.inr ⟨rfl,rfl⟩)
  have tj := seen i j (Or.inl ⟨rfl,rfl⟩)
  have ydeg (a b) (orient : (a=i ∧ b=j) ∨ (a=j ∧ b=i)) (y) (ym : y∈T a) :
      G.degree y=1+(8-(I a).card) := by
    obtain ⟨ab,eq⟩ := adjacent orient
    have am : a∈E := eq ▸ mem_insert_self _ _
    have h := row_at G sat A ia a b y (out a am) ab ((G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1).symm
      (eq.symm ▸ env y (mem_inter.mp ym).2)
    have c := congrArg Finset.card h
    rw [card_insert_of_notMem (fun m => out a am (mem_sdiff.mp m).1),card_sdiff] at c
    change (G.neighborFinset y).card=(A.card-(I a).card)+1 at c
    rw [G.card_neighborFinset_eq_degree,ac] at c; omega
  have limits (a b) (orient : (a=i ∧ b=j) ∨ (a=j ∧ b=i)) (non : (T a).Nonempty) : (I a).card=1 ∨ (I a).card=2 := by
    obtain ⟨y,ym⟩ := non
    have h := ydeg a b orient y ym
    have am : a∈E := (adjacent orient).2 ▸ mem_insert_self _ _
    have c := (card_le_card (ip a am)).trans_eq four
    have := cap y; have := floor y; omega
  have ijO : (i=i ∧ j=j) ∨ (i=j ∧ j=i) := Or.inl ⟨rfl,rfl⟩
  have jiO : (j=i ∧ i=j) ∨ (j=j ∧ i=i) := Or.inr ⟨rfl,rfl⟩
  have ii := limits i j ijO ti
  have jj := limits j i jiO tj
  have weight : (∑ a∈A,G.degree a)=60 := by
    have h := sum_sdiff inside (f:=fun t => G.degree t)
    rw [sum_congr rfl full,sum_congr (s₁:=P) rfl low,sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,
      card_sdiff_of_subset inside,four,show (G.neighborFinset x).card=8 from ac] at h
    exact h.symm
  have vi (v : V) : Independent G {v} := by intro a am b bm; rw [mem_singleton.mp am,mem_singleton.mp bm]; exact G.loopless.irrefl _
  have ga : Disjoint A {i} := dis.mono_right (by intro _ m; exact mem_insert.mpr (Or.inl (mem_singleton.mp m)))
  have gd : Disjoint (A∪{i}) {j} := Finset.disjoint_left.mpr fun t m tj' =>
    (mem_union.mp (mem_singleton.mp tj' ▸ m)).elim (out j jc) (fun h => edge.ne (mem_singleton.mp h).symm)
  have split : (A∪{i})∪{j}=S := by ext; simp [S,E]
  have mji : mask G {i} j={i} := inter_eq_right.mpr (singleton_subset_iff.mpr ((G.mem_neighborFinset _ _).mpr edge.symm))
  have start := independent_identity G A ia
  rw [weight,mass] at start
  have a1 := shift_into G A {i} ga (vi i)
  have a2 := shift_into G (A∪{i}) {j} gd (vi j)
  simp only [sum_singleton,mask_add G j A {i} ga,mji,card_singleton,split] at a1 a2
  let loss := lossOn G univ (fun v => decide (v∈S))
  have cost : loss+2*(G.degree i+G.degree j)=54+4*((I i).card+(I j).card) := by
    change loss+2*G.degree j=_ at a2
    change loss+2*(G.degree i+G.degree j)=54+4*((mask G A i).card+(mask G A j).card)
    omega
  have far : 34<loss := Nat.lt_of_not_ge fun h => bad ⟨_,h⟩
  have sum3 : 3≤(I i).card+(I j).card := by have := floor i; have := floor j; omega
  have uniqueE (a b) (orient : (a=i ∧ b=j) ∨ (a=j ∧ b=i)) (v) (eq : N v=N a) : v=a := by
    obtain ⟨ab,cover⟩ := adjacent orient
    have am : a∈E := cover ▸ mem_insert_self _ _
    obtain ⟨p,pm⟩ := ine a am
    have va : v∉A := fun h => ia v h p (mem_inter.mp pm).2 ((G.mem_neighborFinset _ _).mp (show p∈N v by rw [eq]; exact (mem_inter.mp pm).1))
    have vb : v∉B := fun h => (mem_union.mp h).elim
      (fun h => avoidB a am (mem_union_left _ (sym (eq ▸ sym h))))
      (fun h => avoidB a am (mem_union_right _ (sym (eq ▸ sym h))))
    have ve : v∈E := pair ▸ mem_sdiff.mpr ⟨mem_compl.mpr va,vb⟩
    rcases mem_insert.mp (cover.symm ▸ ve) with e|e
    · exact e
    · have bv : b∈N v := eq.symm ▸ ((G.mem_neighborFinset _ _).mpr ab)
      exact False.elim (G.loopless.irrefl b ((G.mem_neighborFinset _ _).mp (mem_singleton.mp e ▸ bv)))
  have oneLow : G.degree i=7 ∨ G.degree j=7 := by
    by_contra! both
    have di : G.degree i=8 := by have := cap i; have := floor i; omega
    have dj : G.degree j=8 := by have := cap j; have := floor j; omega
    exact (PairHigh85.singleton_low_overlap_85 G sat order mass cap floor i j di dj (uniqueE i j ijO) (uniqueE j i jiO) bad).2 edge
  have distinct : ¬((I i).card=2 ∧ (I j).card=2) := by
    rintro ⟨li,lj⟩
    have ds : Disjoint P (T i∪T j) := Finset.disjoint_left.mpr fun a pa m =>
      mem_compl.mp (fs ((mem_union.mp m).elim (fun h => (mem_inter.mp h).2) (fun h => (mem_inter.mp h).2))) (mem_union_left _ (inside pa))
    have b := six_low G order mass cap (P∪(T i∪T j)) (fun v m => (mem_union.mp m).elim (low v) (fun k =>
      (mem_union.mp k).elim (fun h => by rw [ydeg i j ijO v h,li]) (fun h => by rw [ydeg j i jiO v h,lj])))
    rw [card_union_of_disjoint ds,four,card_union_of_disjoint (anti edge)] at b; omega
  obtain ⟨u,v,orient,ui,vi'⟩ : ∃ u v,((u=i ∧ v=j) ∨ (u=j ∧ v=i)) ∧ (I u).card=2 ∧ (I v).card=1 := by
    by_cases e : (I i).card=2
    · exact ⟨i,j,ijO,e,by omega⟩
    · exact ⟨j,i,jiO,by omega,by omega⟩
  obtain ⟨uv,ue⟩ := adjacent orient
  have um : u∈E := ue ▸ mem_insert_self _ _
  have vm : v∈E := ue ▸ mem_insert_of_mem (mem_singleton_self _)
  have u7 (t) (tm : t∈T u) : G.degree t=7 := by rw [ydeg u v orient t tm,ui]
  have un : (T u).Nonempty := by rcases orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩; exact ti; exact tj
  obtain ⟨f,fm⟩ := un
  have fl : f∉P := fun fp => mem_compl.mp (fs (mem_inter.mp fm).2) (mem_union_left _ (inside fp))
  have fe : f∉E := fun m => mem_compl.mp (fs (mem_inter.mp fm).2) (mem_union_right _ m)
  have ell : ∃ l∈E,G.degree l=7 := oneLow.elim (fun h => ⟨i,ic,h⟩) (fun h => ⟨j,jc,h⟩)
  obtain ⟨l,lm,dl⟩ := ell
  let D := insert f (insert l P)
  have lo (t) (tm : t∈D) : G.degree t=7 := (mem_insert.mp tm).elim (fun e => e ▸ u7 f fm)
    (fun m => (mem_insert.mp m).elim (fun e => e ▸ dl) (low t))
  have lp : l∉P := fun m => out l lm (inside m)
  have dc : D.card=6 := by
    change (insert f (insert l P)).card=6
    rw [card_insert_of_notMem (show f∉insert l P by intro h; rcases mem_insert.mp h with e|hp; exact fe (e ▸ lm); exact fl hp),card_insert_of_notMem lp,four]
  have only (t) (dt : G.degree t=7) : t∈D := by
    by_contra no
    have h := six_low G order mass cap (insert t D) (fun a m => (mem_insert.mp m).elim (fun e => e ▸ dt) (lo a))
    rw [card_insert_of_notMem no,dc] at h; omega
  have tf : T u={f} := by
    apply Subset.antisymm _ (singleton_subset_iff.mpr fm)
    intro t m
    rcases mem_insert.mp (only t (u7 t m)) with eq|k
    · exact mem_singleton.mpr eq
    · have ts : t∉S := mem_compl.mp (fs (mem_inter.mp m).2)
      exact False.elim ((mem_insert.mp k).elim (fun e => ts (mem_union_right _ (e.symm ▸ lm))) (fun p => ts (mem_union_left _ (inside p))))
  have v7 : G.degree v=7 := by
    by_contra no
    have dv : G.degree v=8 := by have := cap v; have := floor v; omega
    let K := (N v).filter fun t => G.degree t=7
    have many : 4≤K.card := PairHigh85.singleton_four_seven_85 G sat order mass cap floor v dv
      (fun t eq => uniqueE v u (by rcases orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩; exact jiO; exact ijO) t eq) bad
    have sub : K⊆insert f (insert l (I v)) := by
      intro t tm
      have k := only t (mem_filter.mp tm).2
      rcases mem_insert.mp k with e|k
      · exact mem_insert.mpr (Or.inl e)
      · rcases mem_insert.mp k with e|p
        · exact mem_insert_of_mem (mem_insert.mpr (Or.inl e))
        · exact mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr ⟨(mem_filter.mp tm).1,inside p⟩))
    have h := card_le_card sub; have := card_insert_le f (insert l (I v)); have := card_insert_le l (I v); omega
  have ll : l=v := by
    rcases mem_insert.mp (only v v7) with e|m
    · exact False.elim (fe (e ▸ vm))
    · exact ((mem_insert.mp m).resolve_right (fun p => out v vm (inside p))).symm
  have du : G.degree u=8 := by
    by_contra no
    have d : G.degree u=7 := by have := cap u; have := floor u; omega
    rcases mem_insert.mp (only u d) with e|h
    · exact fe (e ▸ um)
    · exact (mem_insert.mp h).elim (fun e => uv.ne (e.trans ll)) (fun p => out u um (inside p))
  have ur : (mask G R u).card=4 := by
    have h := part u; rw [du,ui,adjPair uv ue,tf] at h; simp only [card_singleton] at h; omega
  have ds : G.degree i+G.degree j=15 := by rcases orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  have ns : (I i).card+(I j).card=3 := by rcases orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  have volA := volume_union G A {i} ga
  have volS := volume_union G (A∪{i}) {j} gd
  rw [independent_zero G A ia,independent_zero G {i} (vi i),sum_singleton] at volA
  rw [split,independent_zero G {j} (vi j),sum_singleton,mask_add G j A {i} ga,mji,card_singleton] at volS
  have lossSides := loss_by_sides G S
  change loss=(∑ a∈S,(mask G S a).card)+∑ a∈Sᶜ,(mask G Sᶜ a).card at lossSides
  change loss+2*(G.degree i+G.degree j)=54+4*((mask G A i).card+(mask G A j).card) at cost
  change (mask G A i).card+(mask G A j).card=3 at ns
  have vt : (∑ a∈Sᶜ,(mask G Sᶜ a).card)=28 := by omega
  have off (t) (tm : t∈F) : (mask G Sᶜ t).card=0 := by
    apply card_eq_zero.mpr; exact eq_empty_iff_forall_notMem.mpr fun a m =>
      mem_compl.mp (mem_inter.mp m).2 (env t tm (mem_inter.mp m).1)
  have peel := volume_peel G R F rf
  rw [coverR,vt,independent_zero G F fi,sum_eq_zero off] at peel
  exact ⟨(by change (∑ t∈R,(mask G R t).card)=28; omega),u,v,orient,du,v7,ui,ur⟩

#print axioms exterior_edge_frame_85

/-- At overlap four, an exterior edge gives a cut losing at most seventeen edges. -/
theorem overlap_four_exterior_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (floor : ∀ v,7≤G.degree v)
    (x : V) (dx : G.degree x=8) (unique : ∀ v,G.neighborFinset v=G.neighborFinset x → v=x)
    (P : Finset V) (inside : P⊆G.neighborFinset x) (four : P.card=4) (low : ∀ p∈P,G.degree p=7)
    (full : ∀ t∈G.neighborFinset x\P,G.degree t=8)
    (q r : V) (qm : q∈G.neighborFinset x\P) (rm : r∈G.neighborFinset x\P)
    (diff : G.neighborFinset q≠G.neighborFinset r)
    (rows : ∀ t∈G.neighborFinset x\P,G.neighborFinset t=G.neighborFinset q ∨ G.neighborFinset t=G.neighborFinset r)
    (qpair : ((G.neighborFinset x\P).filter fun t => G.neighborFinset t=G.neighborFinset q).card=2)
    (rpair : ((G.neighborFinset x\P).filter fun t => G.neighborFinset t=G.neighborFinset r).card=2)
    (fc : (G.neighborFinset q∩G.neighborFinset r).card=4)
    (i j : V) (pair : (G.neighborFinset x)ᶜ\(G.neighborFinset q∪G.neighborFinset r)={i,j})
    (edge : G.Adj i j) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let N (t : V) := G.neighborFinset t
  let A := N x
  let E : Finset V := {i,j}
  let F := N q∩N r
  let R := (A∪E)ᶜ\F
  let L := N q\N r
  let H := N r\N q
  have frame := exterior_edge_frame_85 G sat order mass cap floor bad x dx unique P inside four low full
    q r qm rm diff rows fc i j pair edge
  obtain ⟨vol,u,v,orient,_,_,iu,wu⟩ := frame
  change (∑ t∈R,(mask G R t).card)=28 at vol
  change (mask G R u).card=4 at wu
  change (mask G A u).card=2 at iu
  change Aᶜ\(N q∪N r)=E at pair
  have ia : Independent G A := fun a ma b mb => neighbor_independent G sat.prop x a b ma mb
  have outside {t : V} (tm : t∈N q∪N r) : t∉A := fun ta =>
    (mem_union.mp tm).elim (fun m => ia q (mem_sdiff.mp qm).1 t ta ((G.mem_neighborFinset _ _).mp m))
      (fun m => ia r (mem_sdiff.mp rm).1 t ta ((G.mem_neighborFinset _ _).mp m))
  have cov0 : L∪H=R := by
    ext t
    have oq : t∈N q → t∉A := fun m => outside (mem_union_left _ m)
    have or' : t∈N r → t∉A := fun m => outside (mem_union_right _ m)
    change t∈(N q\N r)∪(N r\N q) ↔ t∈(A∪E)ᶜ\(N q∩N r)
    rw [←pair]
    by_cases tq : t∈N q
    · simp [tq,oq tq]
    · by_cases tr : t∈N r
      · simp [tq,tr,or' tr]
      · simp [tq,tr]
  have dis0 : Disjoint L H := Finset.disjoint_left.mpr fun _ l h => (mem_sdiff.mp l).2 (mem_sdiff.mp h).1
  have l0 : L.card=4 := by
    change (N q\N r).card=4
    rw [card_sdiff,inter_comm (N r) (N q),fc,show (N q).card=8 from (G.card_neighborFinset_eq_degree _).trans (full q qm)]
  have h0 : H.card=4 := by
    change (N r\N q).card=4
    rw [card_sdiff,fc,show (N r).card=8 from (G.card_neighborFinset_eq_degree _).trans (full r rm)]
  have indL : Independent G L := fun a ma b mb => neighbor_independent G sat.prop q a b (mem_sdiff.mp ma).1 (mem_sdiff.mp mb).1
  have indH : Independent G H := fun a ma b mb => neighbor_independent G sat.prop r a b (mem_sdiff.mp ma).1 (mem_sdiff.mp mb).1
  have dens := volume_union G H L dis0.symm
  rw [union_comm H L,cov0,vol,independent_zero G H indH,independent_zero G L indL] at dens
  have prod := trace_product G sat.prop L H l0 h0 (by omega) u
  have sum := mask_add G u L H dis0
  rw [cov0,wu] at sum
  generalize aa : (mask G L u).card=l at sum prod
  generalize bb : (mask G H u).card=h at sum prod
  have small (a b : ℕ) (s : a+b=4) (p : a*b≤2) : a=4 ∨ b=4 := by
    have hi : a≤4 := by omega
    interval_cases a <;> omega
  have subside (K : Finset V) (inc : K⊆R) (c : K.card=4) (mc : (mask G K u).card=4) : mask G R u=K := by
    have k : mask G K u=K := eq_of_subset_of_card_le inter_subset_right (by omega)
    have ss : K⊆mask G R u := k ▸ inter_subset_inter_left inc
    exact (eq_of_subset_of_card_le ss (by omega)).symm
  have sides : mask G R u=L ∨ mask G R u=H := (small l h sum.symm prod).elim
    (fun n => Or.inl (subside L (cov0 ▸ subset_union_left) l0 (aa.trans n)))
    (fun n => Or.inr (subside H (cov0 ▸ subset_union_right) h0 (bb.trans n)))
  have exu : u∈E ∧ v∈E ∧ G.Adj u v := by
    rcases orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [E,edge,edge.symm]
  have av : v∉A := mem_compl.mp (mem_sdiff.mp (pair.symm ▸ exu.2.1)).1
  have noRow (t) (m : t∈E) : t∉N q∪N r := (mem_sdiff.mp (pair.symm ▸ m)).2
  let W := mask G R u
  let I := mask G A u
  let K := insert v (W∪I)
  have ss : K⊆N u := insert_subset ((G.mem_neighborFinset _ _).mpr exu.2.2) (union_subset inter_subset_left inter_subset_left)
  have wi : Disjoint W I := Finset.disjoint_left.mpr fun _ m n =>
    mem_compl.mp (mem_sdiff.mp (mem_inter.mp m).2).1 (mem_union_left _ (mem_inter.mp n).2)
  have nv : v∉W∪I := fun m => (mem_union.mp m).elim
    (fun n => mem_compl.mp (mem_sdiff.mp (mem_inter.mp n).2).1 (mem_union_right _ exu.2.1))
    (fun n => av (mem_inter.mp n).2)
  have kc : K.card=7 := by
    change (insert v (W∪I)).card=7
    rw [card_insert_of_notMem nv,card_union_of_disjoint wi,show W.card=4 from wu,show I.card=2 from iu]
  have ik : Independent G K := fun a ma b mb => neighbor_independent G sat.prop u a b (ss ma) (ss mb)
  have finish (b : V) (Z : Finset V) (zc : Z.card=2) (za : Z⊆A)
      (zr : ∀ z∈Z,N z=N b) (ub : u∉N b) (vb : v∉N b) (wb : ∀ w∈W,w∉N b) : False := by
    have dz : Disjoint Z K := Finset.disjoint_left.mpr fun z zm km =>
      ub (zr z zm ▸ (show u∈N z from symm_mem G (ss km)))
    have izk : Independent G (Z∪K) := ind_union G Z K (fun a m c n => ia a (za m) c (za n)) ik (by
      intro z zm k km e
      have kb : k∈N b := zr z zm ▸ (show k∈N z from (G.mem_neighborFinset _ _).mpr e)
      rcases mem_insert.mp km with eq|m
      · exact vb (eq ▸ kb)
      · rcases mem_union.mp m with w|a
        · exact wb k w kb
        · exact ia z (za zm) k (mem_inter.mp a).2 e)
    have bound := (show G.IsIndepSet (Z∪K : Finset V) from fun _ h _ m _ => izk _ h _ m).card_le_indepNum.trans
      (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad).le
    change (Z∪K).card≤8 at bound
    rw [card_union_of_disjoint dz,zc,kc] at bound; omega
  rcases sides with left|right
  · exact finish r _ rpair (fun _ m => (mem_sdiff.mp (mem_filter.mp m).1).1) (fun _ m => (mem_filter.mp m).2)
      (fun m => noRow u exu.1 (mem_union_right _ m)) (fun m => noRow v exu.2.1 (mem_union_right _ m))
      (fun _ m => (mem_sdiff.mp (left ▸ (show _∈mask G R u from m))).2)
  · exact finish q _ qpair (fun _ m => (mem_sdiff.mp (mem_filter.mp m).1).1) (fun _ m => (mem_filter.mp m).2)
      (fun m => noRow u exu.1 (mem_union_left _ m)) (fun m => noRow v exu.2.1 (mem_union_left _ m))
      (fun _ m => (mem_sdiff.mp (right ▸ (show _∈mask G R u from m))).2)

#print axioms overlap_four_exterior_cut_85

/-- The two exterior vertices are independent at overlap four, and every common row
    is determined by its exterior neighbours at every possible overlap. -/
theorem four_low_exterior_frontier_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (floor : ∀ v,7≤G.degree v) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    (x : V) (dx : G.degree x=8) (unique : ∀ v,G.neighborFinset v=G.neighborFinset x → v=x)
    (P : Finset V) (inside : P⊆G.neighborFinset x) (four : P.card=4) (low : ∀ p∈P,G.degree p=7)
    (full : ∀ t∈G.neighborFinset x\P,G.degree t=8) :
    let A := G.neighborFinset x
    let Q := A\P
    ∃ q∈Q,∃ r∈Q,G.neighborFinset q≠G.neighborFinset r ∧
      (∀ t∈Q,G.neighborFinset t=G.neighborFinset q ∨ G.neighborFinset t=G.neighborFinset r) ∧
      (Q.filter fun t => G.neighborFinset t=G.neighborFinset q).card=2 ∧
      (Q.filter fun t => G.neighborFinset t=G.neighborFinset r).card=2 ∧
      let F := G.neighborFinset q∩G.neighborFinset r
      let E := Aᶜ\(G.neighborFinset q∪G.neighborFinset r)
      4≤F.card ∧ F.card≤7 ∧ E.card+2=F.card ∧
      (F.card=4 → ∀ i∈E,∀ j∈E,¬G.Adj i j) ∧
      ∀ f∈F,let T := G.neighborFinset f∩E
            G.neighborFinset f=T∪(A\T.biUnion fun t => G.neighborFinset t) := by
  classical
  intro A Q
  obtain ⟨q,qm,r,rm,diff,rows,qc,rc,lb,ub,ec⟩ := RowBound85.four_low_frontier_85 G sat order mass cap floor bad
    x dx unique P inside four low full
  refine ⟨q,qm,r,rm,diff,rows,qc,rc,lb,ub,ec,?_,?_⟩
  · intro fc i im j jm edge
    let E := Aᶜ\(G.neighborFinset q∪G.neighborFinset r)
    have size : E.card=2 := by change E.card+2=_ at ec; omega
    have cover : E={i,j} := (eq_of_subset_of_card_le (insert_subset im (singleton_subset_iff.mpr jm))
      (by rw [size,card_pair edge.ne])).symm
    exact bad (overlap_four_exterior_cut_85 G sat order mass cap floor x dx unique P inside four low full
      q r qm rm diff rows qc rc fc i j cover edge)
  · intro f fm
    obtain ⟨_,_,_,env⟩ := RowBound85.two_pair_intersection_85 G sat order x dx unique q r (mem_sdiff.mp qm).1
      (mem_sdiff.mp rm).1 (full q qm) (full r rm) diff
    have pos : (G.neighborFinset f).Nonempty := card_pos.mp (by rw [G.card_neighborFinset_eq_degree]; have := floor f; omega)
    exact exterior_trace_row G sat A _ (fun a am b bm => neighbor_independent G sat.prop x a b am bm) f pos (env f fm)

#print axioms four_low_exterior_frontier_85
end Erdos23AdjacentNine.OverlapFour85
