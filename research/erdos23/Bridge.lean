import FiveHub

/-! Two adjacent residual vertices whose other incident edges exhaust the central vertices. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine
open private mask mask_disjoint mask_add Independent neighbor_independent residual_edge_frame residual_clean_twin from AdjacentNine
open private one_central_root from FiveHub
open private tight_edge_witness from FiveResidual
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Two disjoint tight edges at the ends of a residual path. If the middle
vertex of residual degree three has a unique residual neighborhood, the
seventeen-deletion cut follows. No maximality or restriction on the other
residual edges is required. -/
theorem adjacent_sevens_tight_path_86 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let d := fun x => (G.neighborFinset x∩F).card
    ∀ s∈F,∀ z∈F,∀ q∈F,∀ r∈F,G.Adj s z → G.Adj s q → G.Adj q r →
      d s=3 → d z=1 → (d q=2 ∨ d q=3) → d q+d r=4 →
      G.degree s=8 → G.degree z=8 → G.degree q=8 → G.degree r=8 →
      (∀ t∈F,G.neighborFinset t∩F=G.neighborFinset s∩F → t=s) →
      ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro F d s sf z zf q qf r rf sz sq qr ds dz dq dr hs hz hq hr uniqueS
  by_contra bad
  let N (x : V) := G.neighborFinset x
  let R : Finset V := {u,v}
  let C := (N u∪N v)\R
  let W (x : V) := mask G C x
  let δ (x : V) := 8-G.degree x
  let H := C\(W s∪W q)
  obtain ⟨fc,cc,parts,row,_⟩ := residual_edge_frame G ht order cap uv du dv
  change F.card=8 at fc; change C.card=12 at cc
  change ∀ x∈F,(W x).card+(d x+δ x)=8 at row
  have fullRow (x) (xm : x∈F) (hx : G.degree x=8) : (W x).card+d x=8 := by simpa [δ,hx] using row x xm
  have rs := fullRow s sf hs; have rz := fullRow z zf hz
  have rq := fullRow q qf hq; have rr := fullRow r rf hr
  have pair (a b : V) (edge : G.Adj a b) (sum : (W a).card+(W b).card=12) : W a∪W b=C := by
    apply eq_of_subset_of_card_le (union_subset inter_subset_right inter_subset_right)
    change C.card≤(W a∪W b).card
    rw [card_union_of_disjoint (show Disjoint (W a) (W b) from mask_disjoint G ht C edge),cc,sum]
  have coverZ := pair s z sz (by omega)
  have coverR := pair q r qr (by omega)
  have hc : H.card+4=3+d q := by
    have sub : W s∪W q⊆C := union_subset inter_subset_right inter_subset_right
    have h := card_sdiff_of_subset sub
    change H.card=C.card-(W s∪W q).card at h
    rw [card_union_of_disjoint (show Disjoint (W s) (W q) from mask_disjoint G ht C sq),cc] at h
    omega
  have zr (w) (wm : w∈H) : w∈W z ∧ w∈W r := by
    obtain ⟨wc,off⟩ := mem_sdiff.mp wm
    exact ⟨(mem_union.mp (coverZ.symm ▸ wc)).resolve_left (fun m => off (mem_union_left _ m)),
      (mem_union.mp (coverR.symm ▸ wc)).resolve_left (fun m => off (mem_union_right _ m))⟩
  have ci (x) : Independent G (W x) := fun i im j jm => neighbor_independent G ht x i j (mem_inter.mp im).1 (mem_inter.mp jm).1
  have isolated (w) (wm : w∈H) : W w=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j jm
    have wc := (mem_inter.mp jm).2
    have wj := (G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1
    rcases mem_union.mp (coverZ.symm ▸ wc) with js|jz
    · have jr := (mem_union.mp (coverR.symm ▸ wc)).resolve_left (fun jq => disjoint_left.mp (mask_disjoint G ht C sq) js jq)
      exact ci r w (zr w wm).2 j jr wj
    · exact ci z w (zr w wm).1 j jz wj
  have sc : ¬G.Adj r s := neighbor_independent G ht q r s ((G.mem_neighborFinset _ _).mpr qr) ((G.mem_neighborFinset _ _).mpr sq.symm)
  have wr : R⊆N u∪N v := insert_subset (mem_union_right _ ((G.mem_neighborFinset _ _).mpr uv.symm))
    (singleton_subset_iff.mpr (mem_union_left _ ((G.mem_neighborFinset _ _).mpr uv)))
  have rC : Disjoint R C := disjoint_left.mpr fun _ rm cm => (mem_sdiff.mp cm).2 rm
  have wall : R∪C=N u∪N v := union_sdiff_of_subset wr
  have charge (w) (wm : w∈H) : d r≤δ w := by
    have wc := (mem_sdiff.mp wm).1
    have one : (mask G R w).card=1 := one_central_root G ht uv wc
    have total : (mask G R w).card+(W w).card+d w=G.degree w := by
      change (mask G R w).card+(mask G C w).card+(mask G F w).card=_
      rw [←mask_add G w R C rC,wall,←mask_add G w (N u∪N v) F (show Disjoint (N u∪N v) F from disjoint_compl_right),show (N u∪N v)∪F=univ from union_compl _]
      simp [mask]
    rw [one,isolated w wm,card_empty] at total
    have sf' : s∉mask G F r := fun m => sc ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)
    have sub : insert s (mask G F r)⊆F := insert_subset sf inter_subset_right
    have avoid : mask G F w⊆F\insert s (mask G F r) := by
      intro j jm
      refine mem_sdiff.mpr ⟨(mem_inter.mp jm).2,?_⟩
      rintro m
      rcases mem_insert.mp m with e|jr
      · subst j
        exact (mem_sdiff.mp wm).2 (mem_union_left _ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1).symm,wc⟩))
      · exact neighbor_independent G ht r w j (mem_inter.mp (zr w wm).2).1 (mem_inter.mp jr).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1)
    have k := card_le_card avoid
    rw [card_sdiff_of_subset sub,card_insert_of_notMem sf',fc] at k
    change d w≤8-(d r+1) at k
    dsimp only [δ]; omega
  have pay := sum_le_sum (s:=H) charge
  rw [sum_const,Nat.nsmul_eq_mul] at pay
  have spent : 2≤∑ w∈H,δ w := by
    rcases dq with h|h
    · rw [show H.card=1 by omega,show d r=2 by omega] at pay; omega
    · rw [show H.card=2 by omega,show d r=1 by omega] at pay; omega
  have total := sum_congr (s₁:=(univ : Finset V)) rfl (fun x _ => Nat.sub_add_cancel (cap x))
  change (∑ x : V,(δ x+G.degree x))=_ at total
  rw [sum_add_distrib,sum_const,card_univ,order,G.sum_degrees_eq_twice_card_edges,mass] at total
  have roots : (∑ i∈R,δ i)=2 := by change (∑ i∈({u,v}:Finset V),δ i)=2; rw [sum_pair uv.ne]; simp [δ,du,dv]
  have noRoot (j) (jm : j∈N s) : j∉R := by
    intro m
    have sj : s∈N j := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp jm).symm
    rcases mem_insert.mp m with a|a
    · exact mem_compl.mp sf (mem_union_left _ (a ▸ sj))
    · exact mem_compl.mp sf (mem_union_right _ ((mem_singleton.mp a) ▸ sj))
  have clean (j) (jm : j∈N s) : G.degree j=8 := by
    have noH : j∉H := fun m => (mem_sdiff.mp m).2 (mem_union_left _ (mem_inter.mpr ⟨jm,(mem_sdiff.mp m).1⟩))
    have h := sum_le_sum_of_subset (f:=δ) (subset_univ (insert j (R∪H)))
    rw [sum_insert (by simpa only [mem_union,not_or] using And.intro (noRoot j jm) noH),
      sum_union (rC.mono_right (show H⊆C from sdiff_subset)),roots] at h
    have dj : δ j+G.degree j=8 := Nat.sub_add_cancel (cap j)
    norm_num at total; omega
  obtain ⟨t,tf,ts,eq⟩ := residual_clean_twin G ht order mass cap bad s sf hs clean
  exact ts (uniqueS t tf (congrArg (fun A : Finset V => A∩F) eq))

#print axioms adjacent_sevens_tight_path_86

-- Every vertex outside a two-vertex cover sees only the covering vertices
-- within the residual graph. This also identifies a degree-three center.
private theorem cover_rows (F : Finset V) {s t : V} (sf : s∈F) (tf : t∈F) (st : s≠t)
    (cover : ∀ i∈F,∀ j∈F,G.Adj i j → i=s ∨ i=t ∨ j=s ∨ j=t)
    (three : (mask G F s).card=3) (dist : G.Adj s t ∨ (mask G F t).card=2) :
    (∀ x∈F,x≠s → x≠t → mask G F x⊆{s,t}) ∧
    (∀ x∈F,x≠s → x≠t → G.Adj s x → ¬G.Adj t x → (mask G F x).card=1) ∧
    (∀ x∈F,x≠s → x≠t → G.Adj s x → G.Adj t x → (mask G F x).card=2) ∧
    (∀ x∈F,mask G F x=mask G F s → x=s) := by
  classical
  have sub (x) (xf : x∈F) (xs : x≠s) (xt : x≠t) : mask G F x⊆{s,t} := by
    intro i im
    have h := cover x xf i (mem_inter.mp im).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp im).1)
    simpa only [mem_insert,mem_singleton] using (h.resolve_left xs).resolve_left xt
  refine ⟨sub,?_,?_,?_⟩
  · intro x xf xs xt sx tx
    have one : mask G F x={s} := by
      apply Subset.antisymm _ (singleton_subset_iff.mpr (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr sx.symm,sf⟩))
      intro j jm
      rcases mem_insert.mp (sub x xf xs xt jm) with e|e
      · exact mem_singleton.mpr e
      · have jt := mem_singleton.mp e; subst j
        exact False.elim (tx ((G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1).symm)
    rw [one,card_singleton]
  · intro x xf xs xt sx tx
    have two : mask G F x={s,t} := Subset.antisymm (sub x xf xs xt) (insert_subset
      (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr sx.symm,sf⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr tx.symm,tf⟩)))
    rw [two,card_pair st]
  · intro x xf eq
    by_contra xs
    by_cases xt : x=t
    · subst x
      rcases dist with e|d
      · have bad : s∈mask G F s := eq ▸ mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e.symm,sf⟩
        exact G.loopless.irrefl s ((G.mem_neighborFinset _ _).mp (mem_inter.mp bad).1)
      · rw [eq,three] at d; contradiction
    · have small := card_le_card (sub x xf xs xt)
      rw [eq,three,card_pair st] at small; omega

-- Two neighbors outside a prescribed set of size at most two include
-- an exclusive neighbor of the degree-three center.
private theorem private_leaf (ht : G.CliqueFree 3) (F : Finset V) {s t : V}
    (deg : (mask G F s).card=3) (alt : G.Adj s t ∨ (mask G F t).card=2) :
    ∃ z∈F,G.Adj s z ∧ z≠t ∧ ¬G.Adj t z := by
  classical
  by_cases st : G.Adj s t
  · obtain ⟨z,zm,zt⟩ := Finset.exists_mem_ne (s:=mask G F s) (by omega) t
    exact ⟨z,(mem_inter.mp zm).2,(G.mem_neighborFinset _ _).mp (mem_inter.mp zm).1,zt,
      neighbor_independent G ht s t z ((G.mem_neighborFinset _ _).mpr st) (mem_inter.mp zm).1⟩
  · have dt := alt.resolve_left st
    obtain ⟨z,zm,out⟩ : ∃ z∈mask G F s,z∉mask G F t := by
      by_contra! sub
      have h := card_le_card (show mask G F s⊆mask G F t from sub)
      omega
    have sz := (G.mem_neighborFinset _ _).mp (mem_inter.mp zm).1
    exact ⟨z,(mem_inter.mp zm).2,sz,fun eq => st (eq ▸ sz),
      fun e => out (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,(mem_inter.mp zm).2⟩)⟩

private theorem swap_ends {a b c d : Prop} : a ∨ b ∨ c ∨ d → b ∨ a ∨ d ∨ c := by tauto

/-- If the five residual edges all have full-degree endpoints in the
ambient graph, a cut with at most seventeen deletions exists. Residual
isolates may have any ambient degree allowed by the hypotheses. -/
theorem adjacent_sevens_five_regular_support_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F : Set V)).edgeFinset.card=5 →
    (∀ x∈F,(G.neighborFinset x∩F).Nonempty → G.degree x=8) →
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro F size full
  by_contra bad
  let d (x : V) := (mask G F x).card
  obtain ⟨_,s,sf,t,tf,st,cover,types⟩ := adjacent_sevens_five_cover_degrees_86 G sat order mass cap uv du dv bad size
  change (G.Adj s t ∧ d s=3 ∧ d t=3) ∨ (¬G.Adj s t ∧ ((d s=3 ∧ d t=2) ∨ (d s=2 ∧ d t=3))) at types
  have rule (s) (sf : s∈F) (t) (tf : t∈F) (ne : s≠t)
      (cov : ∀ i∈F,∀ j∈F,G.Adj i j → i=s ∨ i=t ∨ j=s ∨ j=t)
      (ds : d s=3) (alt : (G.Adj s t ∧ d t=3) ∨ (¬G.Adj s t ∧ d t=2)) : False := by
    have dist : G.Adj s t ∨ d t=2 := alt.imp And.left And.right
    obtain ⟨_,leaf,both,unique⟩ := cover_rows G F sf tf ne cov ds dist
    obtain ⟨z,zf,sz,zt,ntz⟩ := private_leaf G sat.prop F ds dist
    have dz : d z=1 := leaf z zf sz.ne.symm zt sz ntz
    have high (i) (im : i∈F) (pos : 0<d i) : G.degree i=8 := full i im (card_pos.mp pos)
    have close (q) (qf : q∈F) (r) (rf : r∈F) (sq : G.Adj s q) (qr : G.Adj q r)
        (dq : d q=2 ∨ d q=3) (dr : d q+d r=4) : False :=
      bad (adjacent_sevens_tight_path_86 G sat.prop order mass cap uv du dv s sf z zf q qf r rf sz sq qr ds dz dq dr
        (high s sf (by omega)) (high z zf (by omega)) (high q qf (by omega)) (high r rf (by omega)) unique)
    rcases alt with ⟨edge,dt⟩|⟨off,dt⟩
    · obtain ⟨r,rm,rs⟩ := Finset.exists_mem_ne (s:=mask G F t) (show 1<d t by omega) s
      have tr := (G.mem_neighborFinset _ _).mp (mem_inter.mp rm).1
      have rf := (mem_inter.mp rm).2
      have no := neighbor_independent G sat.prop t s r ((G.mem_neighborFinset _ _).mpr edge.symm) (mem_inter.mp rm).1
      have swap : ∀ i∈F,∀ j∈F,G.Adj i j → i=t ∨ i=s ∨ j=t ∨ j=s := by
        intro i im j jm ij; exact swap_ends (cov i im j jm ij)
      have degR : d r=1 := (cover_rows G F tf sf ne.symm swap dt (Or.inl edge.symm)).2.1 r rf tr.ne.symm rs tr no
      exact close t tf r rf edge tr (Or.inr dt) (by omega)
    · obtain ⟨q,qm⟩ := card_pos.mp (show 0<d t by omega)
      have tq := (G.mem_neighborFinset _ _).mp (mem_inter.mp qm).1
      have qf := (mem_inter.mp qm).2
      have qs : q≠s := fun eq => off (eq ▸ tq.symm)
      have pos : 0<d q := card_pos.mpr ⟨t,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr tq.symm,tf⟩⟩
      have weight := (residual_edge_frame G sat.prop order cap uv du dv).2.2.2.2 t tf q qf tq
      change 4≤d t+(8-G.degree t)+(d q+(8-G.degree q)) at weight
      rw [high t tf (by omega),high q qf pos] at weight
      have sq : G.Adj s q := by
        by_contra no
        have h : mask G F q⊆{t} := by
          intro j jm
          have e := (G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1
          rcases cov q qf j (mem_inter.mp jm).2 e with x|x|x|x
          · exact False.elim (qs x)
          · exact False.elim (tq.ne.symm x)
          · exact False.elim (no (x ▸ e.symm))
          · exact mem_singleton.mpr x
        have count := card_le_card h; rw [card_singleton] at count
        change d q≤1 at count; omega
      have dq : d q=2 := both q qf qs tq.ne.symm sq tq
      exact close q qf t tf sq tq.symm (Or.inl dq) (by omega)
  rcases types with ⟨a,b,c⟩|⟨a,⟨b,c⟩|⟨b,c⟩⟩
  · exact rule s sf t tf st cover b (Or.inl ⟨a,c⟩)
  · exact rule s sf t tf st cover b (Or.inr ⟨a,c⟩)
  · apply rule t tf s sf st.symm _ c (Or.inr ⟨fun e => a e.symm,b⟩)
    intro i im j jm ij; exact swap_ends (cover i im j jm ij)

#print axioms adjacent_sevens_five_regular_support_86

private theorem strict_five (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let w := fun x => (mask G F x).card+(8-G.degree x)
    (G.induce (F : Set V)).edgeFinset.card=5 → (∑ x∈F,(8-G.degree x))=2 →
    ∀ a∈F,∀ b∈F,∀ r∈F,∀ s∈F,G.Adj a b → G.Adj r s → Disjoint ({a,b}:Finset V) {r,s} →
      ∀ i∈F,∀ j∈F,G.Adj i j → 5≤w i+w j := by
  classical
  intro F w size df a af b bf r rf s sf ab rs sep i im j jm ij
  have lo : 4≤w i+w j := (residual_edge_frame G sat.prop order cap uv du dv).2.2.2.2 i im j jm ij
  by_contra! fail
  have eq : w i+w j=4 := by omega
  obtain ⟨x,ne,off,avoid⟩ := tight_edge_witness G sat.prop order mass cap uv du dv bad
    (show (G.induce (F : Set V)).edgeFinset.card≠7 by omega) df a af b bf r rf s sf ab rs sep i im j jm ij eq
  have no : ¬G.Adj x i := fun e => off ((G.mem_neighborFinset _ _).mpr e.symm)
  obtain ⟨L,ix,ii,cx,ci⟩ := exists_of_maximal_cliqueFree_not_adj (n:=2) sat ne no
  have one : L.card=1 := by have k := cx.2; rw [card_insert_of_notMem ix] at k; omega
  obtain ⟨z,rfl⟩ := card_eq_one.mp one
  exact avoid z ((G.mem_neighborFinset _ _).mpr (ci.1 (by simp) (by simp) (by simpa using ii)))
    (cx.1 (by simp) (by simp) (by simpa using ix))

-- At deficit two there is one deficit on the second center and one on
-- either the first center or any chosen exclusive leaf of that center.
private theorem cover_spending (ht : G.CliqueFree 3) (F : Finset V) {s t : V}
    (sf : s∈F) (tf : t∈F) (ne : s≠t) (D : V → ℕ) (df : (∑ i∈F,D i)=2)
    (cov : ∀ i∈F,∀ j∈F,G.Adj i j → i=s ∨ i=t ∨ j=s ∨ j=t)
    (ds : (mask G F s).card=3)
    (alt : (G.Adj s t ∧ (mask G F t).card=3) ∨ (¬G.Adj s t ∧ (mask G F t).card=2))
    (strict : ∀ i∈F,∀ j∈F,G.Adj i j → 5≤((mask G F i).card+D i)+((mask G F j).card+D j)) :
    ∀ z∈F,G.Adj s z → z≠t → ¬G.Adj t z → D t=1 ∧ D s+D z=1 ∧
      (∀ x∈F,x≠s → x≠t → x≠z → D x=0) ∧
      (¬G.Adj s t → mask G F t⊆mask G F s) := by
  classical
  intro z zf sz zt tz
  let d (x : V) := (mask G F x).card
  let Y := (mask G F t).erase s
  let P : Finset V := {s,z}
  have dist := alt.imp And.left And.right
  obtain ⟨sub,leaf,_,_⟩ := cover_rows G F sf tf ne cov ds dist
  have dz := leaf z zf sz.ne.symm zt sz tz
  have paid := strict s sf z zf sz; rw [ds,dz] at paid
  have yc : Y.card=2 := by
    rcases alt with ⟨e,dt⟩|⟨e,dt⟩
    · have sm : s∈mask G F t := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e.symm,sf⟩
      change ((mask G F t).erase s).card=2; rw [card_erase_of_mem sm,dt]
    · have outside : s∉mask G F t := fun m => e ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1).symm
      change ((mask G F t).erase s).card=2; rwa [erase_eq_of_notMem outside]
  have yf : Y⊆F := (erase_subset ..).trans inter_subset_right
  have pf : P⊆F := insert_subset sf (singleton_subset_iff.mpr zf)
  have py : Disjoint P Y := disjoint_left.mpr (fun i pm ym => by
    obtain ⟨ns,mt⟩ := mem_erase.mp ym
    rcases mem_insert.mp pm with e|e
    · exact ns e
    · exact tz ((mem_singleton.mp e) ▸ (G.mem_neighborFinset _ _).mp (mem_inter.mp mt).1))
  have leaves (y) (ym : y∈Y) : (mask G F t).card+(mask G F y).card≤4 := by
    obtain ⟨ys,yt⟩ := mem_erase.mp ym
    have ty := (G.mem_neighborFinset _ _).mp (mem_inter.mp yt).1
    have fy := (mem_inter.mp yt).2
    have sub' := sub y fy ys ty.ne.symm
    rcases alt with ⟨e,dt⟩|⟨_,dt⟩
    · have sy := neighbor_independent G ht t s y ((G.mem_neighborFinset _ _).mpr e.symm) (mem_inter.mp yt).1
      have bound : mask G F y⊆{t} := fun j jm =>
        (mem_insert.mp (sub' jm)).resolve_left (fun eq => sy (eq ▸ ((G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1).symm))
      have h := card_le_card bound; rw [card_singleton] at h; omega
    · have h := card_le_card sub'; rw [card_pair ne] at h; omega
  have tp : t∉P := by simp [P,ne.symm,zt.symm]
  have spend := sum_le_sum_of_subset (f:=D) (insert_subset tf pf)
  rw [sum_insert tp,show (∑ i∈P,D i)=_ from sum_pair sz.ne,df] at spend
  have pos : 0<D t := by
    by_contra! no
    have cost := sum_le_sum (s:=Y) (fun y ym => show 1≤D y by
      have p := strict t tf y (yf ym) ((G.mem_neighborFinset _ _).mp (mem_inter.mp (mem_erase.mp ym).2).1)
      have h := leaves y ym; omega)
    rw [sum_const,yc,Nat.nsmul_eq_mul] at cost
    have tot := sum_le_sum_of_subset (f:=D) (union_subset pf yf)
    rw [sum_union py,show (∑ i∈P,D i)=_ from sum_pair sz.ne,df] at tot; omega
  have rest (x) (xf : x∈F) (xs : x≠s) (xt : x≠t) (xz : x≠z) : D x=0 := by
    have h := sum_le_sum_of_subset (f:=D) (insert_subset xf (insert_subset tf pf))
    rw [sum_insert (by simp [P,xt,xs,xz]),sum_insert tp,show (∑ i∈P,D i)=_ from sum_pair sz.ne,df] at h; omega
  refine ⟨by omega,by omega,rest,?_⟩
  intro off y ym
  have ty := (G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1
  have fy := (mem_inter.mp ym).2
  have ys : y≠s := fun eq => off (eq ▸ ty.symm)
  have y0 := rest y fy ys ty.ne.symm (fun eq => tz (eq ▸ ty))
  have dt := alt.resolve_left (fun h => off h.1)
  by_contra no
  have lim : mask G F y⊆{t} := fun j jm =>
    (mem_insert.mp (sub y fy ys ty.ne.symm jm)).resolve_left (fun eq => no
      (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (eq ▸ ((G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1).symm),fy⟩))
  have n := card_le_card lim; rw [card_singleton] at n
  have cost := strict t tf y fy ty; omega

/-- A total residual deficit of two determines where it can occur. For
nonadjacent centers both neighbors of the degree-two center must be shared. -/
theorem adjacent_sevens_five_deficit_two_shapes_86 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let J := fun x => G.neighborFinset x∩F
    let D := fun x => 8-G.degree x
    (G.induce (F : Set V)).edgeFinset.card=5 → (∑ i∈F,D i)=2 →
      ∃ s∈F,∃ t∈F,∃ z∈F,s≠t ∧ z≠t ∧ G.Adj s z ∧ ¬G.Adj t z ∧
        (∀ i∈F,∀ j∈F,G.Adj i j → i=s ∨ i=t ∨ j=s ∨ j=t) ∧
        (J s).card=3 ∧ (J z).card=1 ∧ D t=1 ∧ D s+D z=1 ∧
        (∀ x∈F,x≠s → x≠t → x≠z → D x=0) ∧
        ((G.Adj s t ∧ (J t).card=3 ∧ D s=1) ∨
          (¬G.Adj s t ∧ (J t).card=2 ∧ J t⊆J s)) := by
  classical
  intro F J D size df
  obtain ⟨_,s,sf,t,tf,ne,cov,types⟩ := adjacent_sevens_five_cover_degrees_86 G sat order mass cap uv du dv bad size
  let covers (s t : V) := ∀ i∈F,∀ j∈F,G.Adj i j → i=s ∨ i=t ∨ j=s ∨ j=t
  have ordered : ∃ s∈F,∃ t∈F,s≠t ∧ covers s t ∧ (J s).card=3 ∧
      ((G.Adj s t ∧ (J t).card=3) ∨ (¬G.Adj s t ∧ (J t).card=2)) := by
    rcases types with ⟨a,b,c⟩|⟨a,⟨b,c⟩|⟨b,c⟩⟩
    · exact ⟨s,sf,t,tf,ne,cov,b,Or.inl ⟨a,c⟩⟩
    · exact ⟨s,sf,t,tf,ne,cov,b,Or.inr ⟨a,c⟩⟩
    · exact ⟨t,tf,s,sf,ne.symm,(fun i im j jm ij => swap_ends (cov i im j jm ij)),c,Or.inr ⟨fun h => a h.symm,b⟩⟩
  clear s t sf tf ne cov types
  obtain ⟨s,sf,t,tf,ne,cov,ds,alt⟩ := ordered
  have dist := alt.imp And.left And.right
  obtain ⟨z,zf,sz,zt,tz⟩ := private_leaf G sat.prop F ds dist
  have dz := (cover_rows G F sf tf ne cov ds dist).2.1 z zf sz.ne.symm zt sz tz
  obtain ⟨r,rm,rs⟩ := Finset.exists_mem_ne (s:=J t) (show 1<(J t).card by rcases alt with ⟨_,h⟩|⟨_,h⟩ <;> omega) s
  have tr := (G.mem_neighborFinset _ _).mp (mem_inter.mp rm).1
  have zr : z≠r := fun e => tz (e ▸ tr)
  have sep : Disjoint ({s,z}:Finset V) {t,r} := disjoint_left.mpr (fun x m n => by
    rcases mem_insert.mp m with h|h
    · subst x; simp [ne,rs.symm] at n
    · have e := mem_singleton.mp h; subst x; simp [zt,zr] at n)
  have strict := strict_five G sat order mass cap uv du dv bad size df s sf z zf t tf r (mem_inter.mp rm).2 sz tr sep
  obtain ⟨dt,sp,rest,shared⟩ := cover_spending G sat.prop F sf tf ne D df cov ds alt strict z zf sz zt tz
  refine ⟨s,sf,t,tf,z,zf,ne,zt,sz,tz,cov,ds,dz,dt,sp,rest,?_⟩
  rcases alt with ⟨st,three⟩|⟨no,two⟩
  · obtain ⟨y,yf,ty,ys,sy⟩ := private_leaf G sat.prop F three (Or.inl st.symm)
    have cov' : covers t s := fun i im j jm ij => swap_ends (cov i im j jm ij)
    have swap := cover_spending G sat.prop F tf sf ne.symm D df cov' three (Or.inl ⟨st.symm,ds⟩) strict y yf ty ys sy
    exact Or.inl ⟨st,three,swap.1⟩
  · exact Or.inr ⟨no,two,shared no⟩

#print axioms adjacent_sevens_five_deficit_two_shapes_86

/-- With both remaining degree-deficit units in the residual graph, a
five-edge obstruction must be the double star with adjacent degree-seven
centers. The other six residual vertices have ambient degree eight. -/
theorem adjacent_sevens_five_deficit_two_double_star_86 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F : Set V)).edgeFinset.card=5 → (∑ i∈F,(8-G.degree i))=2 →
      ∃ s∈F,∃ t∈F,G.Adj s t ∧ G.degree s=7 ∧ G.degree t=7 ∧
        (G.neighborFinset s∩F).card=3 ∧ (G.neighborFinset t∩F).card=3 ∧
        (∀ x∈F,x≠s → x≠t → G.degree x=8) ∧
        ∀ i∈F,∀ j∈F,G.Adj i j → i=s ∨ i=t ∨ j=s ∨ j=t := by
  classical
  intro F size df
  let N (x : V) := G.neighborFinset x
  let J (x : V) := N x∩F
  let D (x : V) := 8-G.degree x
  let R : Finset V := {u,v}
  obtain ⟨s,sf,t,tf,z,zf,st,zt,sz,tz,cov,ds,dz,dt,pay,regular,shape⟩ :=
    adjacent_sevens_five_deficit_two_shapes_86 G sat order mass cap uv du dv bad size df
  change (J s).card=3 at ds; change (J z).card=1 at dz
  change D t=1 at dt; change D s+D z=1 at pay
  change ∀ x∈F,x≠s → x≠t → x≠z → D x=0 at regular
  have high (x) (h : D x=0) : G.degree x=8 := by have := cap x; dsimp [D] at h; omega
  have seven (x) (h : D x=1) : G.degree x=7 := by dsimp [D] at h; omega
  rcases shape with ⟨edge,td,sd⟩|⟨apart,td,shared⟩
  · change D s=1 at sd
    refine ⟨s,sf,t,tf,edge,seven s sd,seven t dt,ds,td,?_,cov⟩
    intro i im is' it
    by_cases iz : i=z
    · subst i; exact high z (by omega)
    · exact high i (regular i im is' it iz)
  change J t⊆J s at shared; change (J t).card=2 at td
  have wr : R⊆N u∪N v := insert_subset (mem_union_right _ ((G.mem_neighborFinset _ _).mpr uv.symm))
    (singleton_subset_iff.mpr (mem_union_left _ ((G.mem_neighborFinset _ _).mpr uv)))
  have rF : Disjoint R F := disjoint_left.mpr (fun _ rm fm => mem_compl.mp fm (wr rm))
  have total := sum_congr (s₁:=(univ : Finset V)) rfl (fun x _ => Nat.sub_add_cancel (cap x))
  change (∑ x : V,(D x+G.degree x))=_ at total
  rw [sum_add_distrib,sum_const,card_univ,order,G.sum_degrees_eq_twice_card_edges,mass] at total
  norm_num at total
  change (∑ x∈F,D x)=2 at df
  have roots : (∑ i∈R,D i)=2 := by change (∑ i∈({u,v}:Finset V),D i)=2; rw [sum_pair uv.ne]; simp [D,du,dv]
  have noRoot (i) (im : i∈F) (j) (jm : j∈N i) : j∉R := by
    intro m
    have ji : i∈N j := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp jm).symm
    rcases mem_insert.mp m with e|e
    · exact mem_compl.mp im (mem_union_left _ (e ▸ ji))
    · exact mem_compl.mp im (mem_union_right _ ((mem_singleton.mp e) ▸ ji))
  have full (i) (im : i∈F) (no : ¬G.Adj t i) (j) (jm : j∈N i) (js : j≠s) (jz : j≠z) : G.degree j=8 := by
    by_cases jf : j∈F
    · exact high j (regular j jf js (fun eq => no (eq ▸ ((G.mem_neighborFinset _ _).mp jm).symm)) jz)
    · have h := sum_le_sum_of_subset (f:=D) (subset_univ (insert j (R∪F)))
      rw [sum_insert (by simp [noRoot i im j jm,jf]),sum_union rF,roots,df] at h
      exact high j (by omega)
  have cs (j) (jm : j∈(N s).erase z) : G.degree j=8 := full s sf (fun e => apart e.symm) j (mem_erase.mp jm).2
    ((G.mem_neighborFinset _ _).mp (mem_erase.mp jm).2).ne.symm (mem_erase.mp jm).1
  have cz (j) (jm : j∈(N z).erase s) : G.degree j=8 := full z zf tz j (mem_erase.mp jm).2
    (mem_erase.mp jm).1 ((G.mem_neighborFinset _ _).mp (mem_erase.mp jm).2).ne.symm
  have tfull (x y : V) (xf : x∈F) (eq : N y=N x) : y∈F := by
    apply mem_compl.mpr
    have move (j) (ym : y∈N j) : x∈N j := by
      have jx : j∈N x := eq ▸ (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp ym).symm
      exact (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp jx).symm
    intro m
    exact mem_compl.mp xf ((mem_union.mp m).elim (fun h => mem_union_left _ (move u h)) (fun h => mem_union_right _ (move v h)))
  have uniqueS (y) (eq : N y=N s) : y=s := (cover_rows G F sf tf st cov ds (Or.inr td)).2.2.2 y (tfull s y sf eq)
    (congrArg (fun A : Finset V => A∩F) eq)
  have holes : (J s\J t).card=1 := by rw [card_sdiff_of_subset shared,ds,td]
  have uniqZ (y) (eq : N y=N z) : y=z := by
    have mem (y) (h : N y=N z) : y∈J s\J t := by
      have sm : s∈N y := h.symm ▸ (show s∈N z from (G.mem_neighborFinset _ _).mpr sz.symm)
      have sy : G.Adj s y := ((G.mem_neighborFinset _ _).mp sm).symm
      refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr sy,tfull z y zf h⟩,?_⟩
      intro yt
      have ty : t∈N y := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp yt).1).symm
      have tm : t∈N z := h ▸ ty
      exact tz ((G.mem_neighborFinset _ _).mp tm).symm
    obtain ⟨a,one⟩ := card_eq_one.mp holes
    have yz := mem y eq; have zz := mem z rfl
    rw [one,mem_singleton] at yz zz
    exact yz.trans zz.symm
  have restore (A : Finset V) (l : V) (dl : G.degree l=8) (all : ∀ j∈A.erase l,G.degree j=8) : ∀ j∈A,G.degree j=8 :=
    fun j jm => by by_cases e : j=l; exact e ▸ dl; exact all j (mem_erase.mpr ⟨e,jm⟩)
  exfalso
  rcases (show D s=0 ∨ D z=0 by omega) with h|h
  · exact bad (singleton_seven_cut_86 G sat order mass cap (high s h) ((G.mem_neighborFinset _ _).mpr sz)
      (seven z (by omega)) cs (restore (N z) s (high s h) cz) uniqueS)
  · exact bad (singleton_seven_cut_86 G sat order mass cap (high z h) ((G.mem_neighborFinset _ _).mpr sz.symm)
      (seven s (by omega)) cz (restore (N s) z (high z h) cs) uniqZ)

#print axioms adjacent_sevens_five_deficit_two_double_star_86

/-- A residual four-cycle rules out the double star, by providing four
distinct vertices of degree at least two. -/
theorem adjacent_sevens_five_square_cut_86 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F : Set V)).edgeFinset.card=5 → (∑ i∈F,(8-G.degree i))=2 →
    ∀ f : Fin 4 ↪ V,(∀ i,f i∈F) → G.Adj (f 0) (f 1) → G.Adj (f 1) (f 2) →
      G.Adj (f 2) (f 3) → G.Adj (f 3) (f 0) → ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro F size df f inc e01 e12 e23 e30
  by_contra bad
  obtain ⟨s,sf,t,tf,st,_,_,ds,_,_,cov⟩ := adjacent_sevens_five_deficit_two_double_star_86 G sat order mass cap uv du dv bad size df
  have sub := (cover_rows G F sf tf st.ne cov ds (Or.inl st)).1
  have center (i j k : Fin 4) (ij : G.Adj (f i) (f j)) (ik : G.Adj (f i) (f k)) (jk : j≠k) : f i∈({s,t}:Finset V) := by
    by_contra h
    have lo : ({f j,f k}:Finset V)⊆mask G F (f i) := insert_subset (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ij,inc j⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ik,inc k⟩))
    have hi := sub (f i) (inc i) (fun e => h (mem_insert.mpr (Or.inl e))) (fun e => h (mem_insert_of_mem (mem_singleton.mpr e)))
    have eq : ({f j,f k}:Finset V)={s,t} := eq_of_subset_of_card_le (lo.trans hi) (by rw [card_pair st.ne,card_pair (fun e => jk (f.injective e))])
    have mem (x) (m : x∈({s,t}:Finset V)) : x∈G.neighborFinset (f i) := (mem_inter.mp (lo (eq.symm ▸ m))).1
    exact neighbor_independent G sat.prop (f i) s t (mem s (mem_insert_self _ _)) (mem t (mem_insert_of_mem (mem_singleton_self _))) st
  have included : (univ.map f)⊆({s,t}:Finset V) := by
    intro y ym
    obtain ⟨i,_,rfl⟩ := mem_map.mp ym
    fin_cases i
    · exact center 0 1 3 e01 e30.symm (by decide)
    · exact center 1 0 2 e01.symm e12 (by decide)
    · exact center 2 1 3 e12.symm e23 (by decide)
    · exact center 3 2 0 e23.symm e30 (by decide)
  have n := card_le_card included
  simp [card_pair st.ne] at n

#print axioms adjacent_sevens_five_square_cut_86
end Erdos23AdjacentNine
