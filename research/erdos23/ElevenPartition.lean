import ElevenPath

/-! Every eleven-edge residual has a partition with at most one internal edge. -/
open Finset SimpleGraph
namespace Erdos23AdjacentNine
namespace ElevenPartition
open private mask mask_add mask_disjoint neighbor_independent residual_edge_frame Independent
  independent_zero internal_sum FiveHighParts.induced_volume volume_union three_internal from AdjacentNine
open private AttachmentCut.cover_count from AttachmentCut
open private DenseThirteen.holes DenseThirteen.count_holes from Thirteen
open private TwelveFinish.li TwelveFinish.ri TwelveFinish.labels TwelveFinish.formulas TwelveFinish.raw
  TwelveFinish.code TwelveFinish.indexFirst TwelveFinish.first_zero from TwelveFinish
open TwelveFinish
private def side (c : Fin 8 → Bool) (b : Bool) := univ.filter (fun i => c i=b)
private def arcs (f : Fin 8 → Bool) (S : Finset (Fin 8)) :=
  ∑ i∈S, ∑ j∈S,if TwelveFinish.raw f i j=true then (1:ℕ) else 0
-- A colouring supplies the cut. In the remaining numberings a permutation
-- identifies the residual ruled out by the root-side degree budgets.
private def choice : ℕ → (Fin 8 → Bool) ⊕ (Fin 8 → Fin 8)
  | 30 => Sum.inl ![true,true,true,true,false,false,false,false]
  | 46 => Sum.inl ![true,true,true,true,false,false,false,false]
  | 51 => Sum.inr ![0,1,2,4,5,3,6,7]
  | 53 => Sum.inr ![0,2,1,4,5,3,6,7]
  | 54 => Sum.inl ![false,true,true,false,true,true,false,false]
  | 59 => Sum.inl ![true,true,false,true,true,true,false,false]
  | 61 => Sum.inl ![true,false,true,true,true,true,false,false]
  | 78 => Sum.inl ![true,true,true,true,false,false,false,false]
  | 83 => Sum.inr ![0,1,2,4,6,3,5,7]
  | 85 => Sum.inr ![0,2,1,4,6,3,5,7]
  | 86 => Sum.inl ![false,true,true,false,true,false,true,false]
  | 91 => Sum.inl ![true,true,false,true,true,false,true,false]
  | 93 => Sum.inl ![true,false,true,true,true,false,true,false]
  | 99 => Sum.inr ![0,1,2,5,6,3,4,7]
  | 101 => Sum.inr ![0,2,1,5,6,3,4,7]
  | 102 => Sum.inl ![false,true,true,false,false,true,true,false]
  | 107 => Sum.inl ![true,true,false,true,false,true,true,false]
  | 109 => Sum.inl ![true,false,true,true,false,true,true,false]
  | _ => Sum.inl (fun _ => false)
private theorem certificates : ∀ f : Fin 8 → Bool, f 7=false →
    (univ.filter (fun i => f (TwelveFinish.li i))).card=2 →
    let b := (univ.filter (fun i => f (TwelveFinish.ri i))).card
    ((b=2 ∧ ¬(f 0=true ∧ f 3=true)) ∨ (b=3 ∧ f 0=true ∧ f 3=true)) →
    (match choice (TwelveFinish.code f) with
    | .inl c => decide (arcs f (side c true)+arcs f (side c false)≤2)
    | .inr t => decide (Function.Injective t ∧ ∀ i j,ElevenPath.fringe i j=TwelveFinish.raw f (t i) (t j)))=true := by decide +kernel
open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)
private abbrev Small (F : Finset V) := ∃ P Q : Finset V,P∪Q=F ∧ Disjoint P Q ∧
  (G.induce (P:Set V)).edgeFinset.card+(G.induce (Q:Set V)).edgeFinset.card≤1
private theorem realize (F : Finset V) (e : Fin 8 ≃ ↥F) (f c : Fin 8 → Bool)
    (rel : ∀ i j,G.Adj (e i).1 (e j).1 ↔ TwelveFinish.raw f i j=true)
    (small : arcs f (side c true)+arcs f (side c false)≤2) : Small G F := by
  classical
  let v (i : Fin 8) := (e i).1
  have inj : Function.Injective v := fun _ _ eq => e.injective (Subtype.ext eq)
  have measure (S : Finset (Fin 8)) : arcs f S=2*(G.induce (↑(S.image v):Set V)).edgeFinset.card := by
    rw [←FiveHighParts.induced_volume]
    unfold arcs
    rw [sum_image (fun _ _ _ _ h => inj h)]
    apply sum_congr rfl
    intro i _
    have eq : G.neighborFinset (v i)∩S.image v=(S.filter (fun j => TwelveFinish.raw f i j=true)).image v := by
      ext x
      simp only [mem_inter,mem_image,mem_filter,G.mem_neighborFinset]
      constructor
      · rintro ⟨ad,j,jm,rfl⟩
        exact ⟨j,⟨jm,(rel i j).mp ad⟩,rfl⟩
      · rintro ⟨j,⟨jm,yes⟩,rfl⟩
        exact ⟨(rel i j).mpr yes,j,jm,rfl⟩
    change _=(G.neighborFinset (v i)∩S.image v).card
    rw [eq,card_image_of_injective _ inj,card_filter]
  have cover : side c true∪side c false=univ := by ext i; cases h : c i <;> simp [side,h]
  have dis : Disjoint (side c true) (side c false) := Finset.disjoint_left.mpr (by
    intro i im jm; exact Bool.noConfusion ((mem_filter.mp im).2.symm.trans (mem_filter.mp jm).2))
  have whole : univ.image v=F := by
    ext x
    constructor
    · intro h; obtain ⟨i,_,rfl⟩ := mem_image.mp h; exact (e i).2
    · intro h; exact mem_image.mpr ⟨e.symm ⟨x,h⟩,mem_univ _,congrArg Subtype.val (e.apply_symm_apply ⟨x,h⟩)⟩
  refine ⟨(side c true).image v,(side c false).image v,?_,?_,?_⟩
  · rw [←image_union,cover,whole]
  · exact Finset.disjoint_left.mpr (by
      intro x xm ym
      obtain ⟨i,im,rfl⟩ := mem_image.mp xm
      obtain ⟨j,jm,eq⟩ := mem_image.mp ym
      exact Finset.disjoint_left.mp dis im (inj eq ▸ jm))
  · rw [measure,measure] at small
    omega
private theorem number (F : Finset V) {z : V} (zf : z∈F) (P Q : Finset V)
    (join : P∪Q=F.erase z) (sep : Disjoint P Q) (pc : P.card=3) (qc : Q.card=4)
    (ip : Independent G P) (iq : Independent G Q)
    (A B : Finset V) (defA : A=G.neighborFinset z∩P) (defB : B=G.neighborFinset z∩Q)
    (ac : A.card=2) (p q : V) (pP : p∈P) (qQ : q∈Q)
    (cases : (B.card=2 ∧ ¬(p∈A ∧ q∈B)) ∨ (B.card=3 ∧ p∈A ∧ q∈B))
    (missing : ∀ x∈P,∀ y∈Q,¬G.Adj x y ↔ (x∈A ∧ y∈B) ∨ (x=p ∧ y=q))
    (exclude : ¬∃ e : Fin 8 ≃ ↥F,∀ i j,G.Adj (e i).1 (e j).1 ↔ ElevenPath.fringe i j=true) :
    Small G F := by
  classical
  let l := TwelveFinish.indexFirst P pc ⟨p,pP⟩
  let r := TwelveFinish.indexFirst Q qc ⟨q,qQ⟩
  have lp : (l 0).1=p := congrArg Subtype.val (TwelveFinish.first_zero P pc ⟨p,pP⟩)
  have rq : (r 0).1=q := congrArg Subtype.val (TwelveFinish.first_zero Q qc ⟨q,qQ⟩)
  have left0 (i : Fin 3) : (l i).1=p ↔ i=0 :=
    ⟨fun h => l.injective (Subtype.ext (h.trans lp.symm)),fun h => h ▸ lp⟩
  have right0 (i : Fin 4) : (r i).1=q ↔ i=0 :=
    ⟨fun h => r.injective (Subtype.ext (h.trans rq.symm)),fun h => h ▸ rq⟩
  let v : Fin 8 → V := ![(l 0).1,(l 1).1,(l 2).1,(r 0).1,(r 1).1,(r 2).1,(r 3).1,z]
  have vl (i) : v (TwelveFinish.li i)=(l i).1 := by fin_cases i <;> rfl
  have vr (i) : v (TwelveFinish.ri i)=(r i).1 := by fin_cases i <;> rfl
  have vz : v 7=z := rfl
  have subP : P⊆F.erase z := join ▸ subset_union_left
  have subQ : Q⊆F.erase z := join ▸ subset_union_right
  have vf (i) : v i∈F := by
    rcases TwelveFinish.labels i with ⟨t,rfl⟩|⟨t,rfl⟩|rfl
    · exact vl t ▸ (mem_erase.mp (subP (l t).2)).2
    · exact vr t ▸ (mem_erase.mp (subQ (r t).2)).2
    · exact zf
  let f (i) : ↥F := ⟨v i,vf i⟩
  have sur : Function.Surjective f := by
    intro x
    by_cases eq : x.1=z
    · exact ⟨7,Subtype.ext (vz.trans eq.symm)⟩
    have both := mem_union.mp (join.symm ▸ (mem_erase.mpr ⟨eq,x.2⟩ : x.1∈F.erase z))
    rcases both with m|m
    · obtain ⟨i,h⟩ := l.surjective ⟨x.1,m⟩
      exact ⟨TwelveFinish.li i,Subtype.ext ((vl i).trans (congrArg Subtype.val h))⟩
    · obtain ⟨i,h⟩ := r.surjective ⟨x.1,m⟩
      exact ⟨TwelveFinish.ri i,Subtype.ext ((vr i).trans (congrArg Subtype.val h))⟩
  have fc := congrArg card join
  rw [card_union_of_disjoint sep,pc,qc,card_erase_of_mem zf] at fc
  have same : Fintype.card (Fin 8)=Fintype.card ↥F := by rw [Fintype.card_fin,Fintype.card_coe]; omega
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨sur,same⟩)
  let flags (i : Fin 8) := decide (G.Adj z (v i))
  have onL (i) : flags (TwelveFinish.li i)=true ↔ (l i).1∈A := by simp [flags,vl,defA,(l i).2]
  have onR (i) : flags (TwelveFinish.ri i)=true ↔ (r i).1∈B := by simp [flags,vr,defB,(r i).2]
  have at7 : flags 7=false := by simp [flags,vz]
  have cardS {n : ℕ} (S T : Finset V) (sub : T⊆S) (perm : Fin n ≃ ↥S)
      (t : Fin n → Bool) (spec : ∀ i,t i=true ↔ (perm i).1∈T) :
      (univ.filter (fun i => t i)).card=T.card := by
    let X := univ.filter (fun i => t i)
    have eq : X.image (fun i => (perm i).1)=T := by
      ext x
      constructor
      · rintro m
        obtain ⟨i,im,rfl⟩ := mem_image.mp m; exact (spec i).mp (mem_filter.mp im).2
      · intro m
        obtain ⟨i,h⟩ := perm.surjective ⟨x,sub m⟩
        have hv : (perm i).1=x := congrArg Subtype.val h
        exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(spec i).mpr (hv.symm ▸ m)⟩,hv⟩
    rw [←eq,card_image_of_injective _ (fun i j h => perm.injective (Subtype.ext h))]
  have lcard := cardS P A (defA ▸ inter_subset_right) l _ onL
  have rcard := cardS Q B (defB ▸ inter_subset_right) r _ onR
  have marked : (flags 0=true ∧ flags 3=true) ↔ (p∈A ∧ q∈B) := by
    change (flags (TwelveFinish.li 0)=true ∧ flags (TwelveFinish.ri 0)=true) ↔ _
    rw [onL,onR,lp,rq]
  have ok := certificates flags at7 (lcard.trans ac) (by
    rw [rcard,marked]; exact cases)
  obtain ⟨ll,rr,comm,zz,lr⟩ := TwelveFinish.formulas flags at7
  have across (i j) : G.Adj (v (TwelveFinish.li i)) (v (TwelveFinish.ri j)) ↔ TwelveFinish.raw flags (TwelveFinish.li i) (TwelveFinish.ri j)=true := by
    rw [lr,vl,vr,onL,onR,←left0,←right0]
    have h := missing _ (l i).2 _ (r j).2
    tauto
  have adj (i j) : G.Adj (v i) (v j) ↔ TwelveFinish.raw flags i j=true := by
    rcases TwelveFinish.labels i with ⟨t,rfl⟩|⟨t,rfl⟩|rfl <;> rcases TwelveFinish.labels j with ⟨s,rfl⟩|⟨s,rfl⟩|rfl
    · rw [ll,vl,vl]; simp [ip _ (l t).2 _ (l s).2]
    · exact across ..
    · rw [comm,zz,vz,G.adj_comm]; exact decide_eq_true_iff.symm
    · rw [comm,G.adj_comm]; exact across ..
    · rw [rr,vr,vr]; simp [iq _ (r t).2 _ (r s).2]
    · rw [comm,zz,vz,G.adj_comm]; exact decide_eq_true_iff.symm
    all_goals rw [zz,vz]; exact decide_eq_true_iff.symm
  cases eq : choice (TwelveFinish.code flags) with
  | inl c =>
    rw [eq] at ok
    exact realize G F e flags c adj (of_decide_eq_true ok)
  | inr t =>
    rw [eq] at ok
    obtain ⟨inj,graph⟩ := of_decide_eq_true ok
    let perm := Equiv.ofBijective t ⟨inj,Finite.surjective_of_injective inj⟩
    exfalso
    apply exclude
    refine ⟨perm.trans e,fun i j => ?_⟩
    change G.Adj (v (t i)) (v (t j)) ↔ ElevenPath.fringe i j=true
    rw [graph]; exact adj ..

private theorem empty_edges (S : Finset V) (free : Independent G S) :
    (G.induce (S:Set V)).edgeFinset.card=0 := by
  have h := FiveHighParts.induced_volume G S
  change (∑ i∈S,(mask G S i).card)=2*(G.induce (S:Set V)).edgeFinset.card at h
  rw [independent_zero G S free] at h
  omega

-- When an internal degree reaches four, counting the edges outside that
-- neighbourhood forces an edge whose endpoint neighbourhoods cover seven.
private theorem near (ht : G.CliqueFree 3) (F : Finset V) (fc : F.card=8)
    (size : (G.induce (F:Set V)).edgeFinset.card=11) {x : V} (xf : x∈F) (four : 4≤(mask G F x).card) :
    ∃ y∈F,G.Adj x y ∧ 7≤(mask G F x∪mask G F y).card := by
  classical
  let S := mask G F x
  let D := F\S
  let R := D.erase x
  have sf : S⊆F := inter_subset_right
  have dx : x∈D := mem_sdiff.mpr ⟨xf,fun m => ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1).ne rfl⟩
  have rc : R.card≤3 := by
    change (D.erase x).card≤3
    rw [card_erase_of_mem dx,card_sdiff_of_subset sf,fc]
    change 4≤S.card at four
    omega
  have tr : (G.induce (R:Set V)).CliqueFree (2+1) := (G.cliqueFree_induce_iff _ _).mpr ht.cliqueFreeOn
  have maxR : (G.induce (R:Set V)).edgeFinset.card≤2 := by
    have mt : (G.induce (R:Set V)).edgeFinset.card≤(R.card^2-(R.card%2)^2)*(2-1)/(2*2)+(R.card%2).choose 2 := by
      have mt := tr.card_edgeFinset_le
      dsimp only at mt
      rw [show Fintype.card (R:Set V)=R.card from Fintype.card_coe R] at mt
      exact mt
    have ar (n : ℕ) (h : n≤3) : (n^2-(n%2)^2)*(2-1)/(2*2)+(n%2).choose 2≤2 := by interval_cases n <;> decide
    exact mt.trans (ar _ rc)
  have no : mask G R x=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y ym
    have yd := mem_erase.mp (mem_inter.mp ym).2
    have yf := mem_sdiff.mp yd.2
    exact yf.2 (mem_inter.mpr ⟨(mem_inter.mp ym).1,yf.1⟩)
  have eqD : (G.induce (D:Set V)).edgeFinset.card=(G.induce (R:Set V)).edgeFinset.card := by
    have h := volume_union G R {x} (disjoint_singleton_right.mpr (notMem_erase x D))
    have one : Independent G {x} := fun i im j jm a => a.ne ((mem_singleton.mp im).trans (mem_singleton.mp jm).symm)
    rw [independent_zero G _ one,sum_singleton,no,card_empty] at h
    have join : R∪{x}=D := by rw [union_singleton,insert_erase dx]
    rw [join] at h
    have vol (T : Finset V) : (∑ i∈T,(mask G T i).card)=2*(G.induce (T:Set V)).edgeFinset.card := FiveHighParts.induced_volume G T
    rw [vol,vol] at h
    omega
  have isS : Independent G S := fun i im j jm => neighbor_independent G ht x i j (mem_inter.mp im).1 (mem_inter.mp jm).1
  have count := (AttachmentCut.cover_count G F S sf isS).1
  change (G.induce (F:Set V)).edgeFinset.card=(G.induce (D:Set V)).edgeFinset.card+∑ i∈S,(mask G D i).card at count
  rw [size,eqD] at count
  by_contra! fail
  have upper (y) (ym : y∈S) : (mask G D y).card≤6-S.card := by
    have xy := (G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1
    have h := fail y (sf ym) xy
    rw [card_union_of_disjoint (mask_disjoint G ht F xy)] at h
    change S.card+_ < 7 at h
    have sub : mask G D y⊆mask G F y := fun z zm => mem_inter.mpr ⟨(mem_inter.mp zm).1,(mem_sdiff.mp (mem_inter.mp zm).2).1⟩
    have small := card_le_card sub
    omega
  have total := sum_le_sum upper
  rw [sum_const,Nat.nsmul_eq_mul] at total
  have n := card_le_card sf
  rw [fc] at n
  change 4≤S.card at four
  have num (k : ℕ) (lo : 4≤k) (hi : k≤8) : k*(6-k)≤8 := by interval_cases k <;> decide
  have fin := total.trans (num _ four n)
  omega

private theorem subcubic (F P : Finset V) (size : (G.induce (F:Set V)).edgeFinset.card=11)
    (fc : F.card=8) (sub : P⊆F) (pc : P.card=4) (ip : Independent G P)
    (cap : ∀ x∈F,(mask G F x).card≤3) : Small G F := by
  classical
  let Q := F\P
  have qc : Q.card=4 := by rw [card_sdiff_of_subset sub,fc,pc]
  have h := (AttachmentCut.cover_count G F P sub ip).1
  change (G.induce (F:Set V)).edgeFinset.card=(G.induce (Q:Set V)).edgeFinset.card+∑ i∈P,(mask G Q i).card at h
  have row := sum_le_sum (s:=Q) (fun i im => cap i (mem_sdiff.mp im).1)
  rw [sum_const,qc,Nat.nsmul_eq_mul] at row
  have join : P∪Q=F := union_sdiff_of_subset sub
  have dis : Disjoint P Q := disjoint_sdiff
  have bound : (∑ i∈Q,(mask G F i).card)=(∑ i∈P,(mask G Q i).card)+2*(G.induce (Q:Set V)).edgeFinset.card := by
    simp_rw [←join,mask_add G _ P Q dis,sum_add_distrib,internal_sum G Q P]
    rw [←FiveHighParts.induced_volume]; rfl
  rw [bound] at row
  exact ⟨P,Q,join,dis,by rw [empty_edges G P ip]; omega⟩
/-- A single edge deletion suffices inside the eleven-edge induced residual
outside two adjacent degree-seven root neighbourhoods. -/
theorem adjacent_sevens_eleven_one_edge_partition_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=11 → ∃ X Y : Finset V,X∪Y=F ∧ Disjoint X Y ∧
      (G.induce (X:Set V)).edgeFinset.card+(G.induce (Y:Set V)).edgeFinset.card≤1 := by
  classical
  intro F size
  change Small G F
  have ht := sat.prop
  have fc : F.card=8 := (residual_edge_frame G ht order cap uv du dv).1
  let N := mask G F
  by_cases cubic : ∀ x∈F,(N x).card≤3
  · let U := (G.neighborFinset u).erase v
    have wide := TwelveResidual.adjacent_sevens_wide_rows_86 G sat order mass cap uv du dv U (mem_insert_self ..)
    obtain ⟨z,_,big⟩ := wide.2 (by change (G.induce (F:Set V)).edgeFinset.card≤12; omega)
    obtain ⟨P,sub,pc⟩ := exists_subset_card_eq big
    apply subcubic G F P size fc (sub.trans inter_subset_right) pc _ cubic
    exact fun i im j jm => neighbor_independent G ht z i j (mem_inter.mp (sub im)).1 (mem_inter.mp (sub jm)).1
  push Not at cubic
  obtain ⟨u',uf,large⟩ := cubic
  obtain ⟨v',vf,uv',near⟩ := near G ht F fc size uf large
  have ordered : ∃ r∈F,∃ s∈F,G.Adj r s ∧ 7≤(N r∪N s).card ∧ (N r).card≤(N s).card := by
    by_cases small : (N u').card≤(N v').card
    · exact ⟨u',uf,v',vf,uv',near,small⟩
    · exact ⟨v',vf,u',uf,uv'.symm,(union_comm (N v') (N u')).symm ▸ near,(le_of_not_ge small)⟩
  obtain ⟨r,rf,s,sf,rs,seven,sort⟩ := ordered
  let P := N r
  let Q := N s
  have ps : P⊆F := inter_subset_right
  have qs : Q⊆F := inter_subset_right
  have sub := union_subset ps qs
  have sep : Disjoint P Q := mask_disjoint G ht F rs
  have free (x) : Independent G (N x) := fun i im j jm => neighbor_independent G ht x i j (mem_inter.mp im).1 (mem_inter.mp jm).1
  by_cases all' : P∪Q=F
  · exact ⟨P,Q,all',sep,by rw [empty_edges G P (free r),empty_edges G Q (free s)]; decide⟩
  have short := card_lt_card (ssubset_of_subset_of_ne sub all')
  change 7≤(P∪Q).card at seven
  have pc : (P∪Q).card=7 := by omega
  have pc' := card_union_of_disjoint sep
  have one : (F\(P∪Q)).card=1 := by rw [card_sdiff_of_subset sub,fc,pc]
  obtain ⟨z,one⟩ := card_eq_one.mp one
  have zm : z∈F\(P∪Q) := one.symm ▸ mem_singleton_self _
  obtain ⟨zf,off⟩ := mem_sdiff.mp zm
  have zp : z∉P := fun m => off (mem_union_left Q m)
  have zq : z∉Q := fun m => off (mem_union_right P m)
  have cover : (P∪Q)∪{z}=F := one ▸ union_sdiff_of_subset sub
  have erase : P∪Q=F.erase z := by rw [←cover,union_singleton,erase_insert off]
  let A := mask G P z
  let B := mask G Q z
  have side (S R : Finset V) (j : S∪R=F.erase z) (d : Disjoint S R) (isS : Independent G S)
      (isR : Independent G R) (one : (mask G S z).card≤1) :
      ∃ P Q : Finset V,P∪Q=F ∧ Disjoint P Q ∧
        (G.induce (P:Set V)).edgeFinset.card+(G.induce (Q:Set V)).edgeFinset.card≤1 := by
    have off : z∉S∪R := j ▸ notMem_erase z F
    have zs : z∉S := fun m => off (mem_union_left R m)
    have zr : z∉R := fun m => off (mem_union_right S m)
    have ie : Independent G {z} := fun x xm y ym xy => xy.ne ((mem_singleton.mp xm).trans (mem_singleton.mp ym).symm)
    have v := volume_union G S {z} (disjoint_singleton_right.mpr zs)
    rw [independent_zero G S isS,independent_zero G {z} ie,sum_singleton] at v
    have k := FiveHighParts.induced_volume G (S∪{z})
    change (∑ i∈S∪{z},(mask G (S∪{z}) i).card)=2*(G.induce (↑(S∪{z} : Finset V) : Set V)).edgeFinset.card at k
    refine ⟨S∪{z},R,?_,disjoint_union_left.mpr ⟨d,disjoint_singleton_left.mpr zr⟩,?_⟩
    · rw [union_singleton,insert_union,j,insert_erase zf]
    · rw [empty_edges G R isR]; omega
  by_cases smallA : A.card≤1
  · exact side P Q erase sep (free r) (free s) smallA
  by_cases smallB : B.card≤1
  · exact side Q P ((union_comm ..).trans erase) sep.symm (free s) (free r) smallB
  have missed (x t) (tF : t∈F) (xt : G.Adj x t) (out : z∉N t) : (mask G (N x) z).card<(N x).card := by
    apply card_lt_card (ssubset_of_subset_of_ne inter_subset_right ?_)
    intro eq
    have tm : t∈N x := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xt,tF⟩
    have included : t∈G.neighborFinset z∩N x := eq.symm ▸ tm
    have tz := (G.mem_neighborFinset _ _).mp (mem_inter.mp included).1
    exact out (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr tz.symm,zf⟩)
  have aLt := missed r s sf rs zq
  have bLt := missed s r rf rs.symm zp
  let H := DenseThirteen.holes G P Q
  have rect : A ×ˢ B⊆H := by
    intro xy m
    obtain ⟨am,bm⟩ := mem_product.mp m
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_inter.mp am).2,(mem_inter.mp bm).2⟩,
      neighbor_independent G ht z _ _ (mem_inter.mp am).1 (mem_inter.mp bm).1⟩
  have forced := card_le_card rect
  rw [card_product] at forced
  have gaps := DenseThirteen.count_holes G P Q
  change (∑ i∈P,(mask G Q i).card)+H.card=P.card*Q.card at gaps
  have inner := volume_union G P Q sep
  rw [independent_zero G P (free r),independent_zero G Q (free s),internal_sum G Q P] at inner
  have outer := volume_union G (P∪Q) {z} (disjoint_singleton_right.mpr off)
  have iz : Independent G {z} := fun x xm y ym xy => xy.ne ((mem_singleton.mp xm).trans (mem_singleton.mp ym).symm)
  have vol := FiveHighParts.induced_volume G F
  change (∑ x∈F,(mask G F x).card)=2*(G.induce (F:Set V)).edgeFinset.card at vol
  rw [cover,vol,size,inner,independent_zero G {z} iz,sum_singleton,mask_add G z P Q sep] at outer
  change 2*11=_+0+2*(A.card+B.card) at outer
  change A.card<P.card at aLt
  change B.card<Q.card at bLt
  have parts : P.card+Q.card=7 := by rwa [←card_union_of_disjoint sep]
  change P.card≤Q.card at sort
  have p3 : P.card=3 := by omega
  have q4 : Q.card=4 := by omega
  have a2 : A.card=2 := by omega
  have balance : 11+H.card=P.card*Q.card+A.card+B.card := by omega
  rw [p3,q4,a2] at balance
  have rest : (H \ (A ×ˢ B)).card=H.card-2*B.card := by rw [card_sdiff_of_subset rect,card_product,a2]
  have excluded := ElevenPath.adjacent_sevens_no_eleven_fringe_86 G sat order mass cap uv du dv size
  have finish {p q : V} (pP : p∈P) (qQ : q∈Q)
      (counts : (B.card=2 ∧ ¬(p∈A ∧ q∈B)) ∨ (B.card=3 ∧ p∈A ∧ q∈B))
      (gap : ¬G.Adj p q) (allMiss : ∀ i∈P,∀ j∈Q,¬G.Adj i j → (i∈A ∧ j∈B) ∨ (i=p ∧ j=q)) :
      Small G F := by
    refine number G F zf P Q erase sep p3 q4 (free r) (free s) A B rfl rfl a2 p q pP qQ counts (fun i im j jm => ⟨allMiss i im j jm,?_⟩) excluded
    rintro (ab|⟨rfl,rfl⟩)
    · exact (mem_filter.mp (rect (show (i,j)∈A ×ˢ B from mem_product.mpr ab))).2
    · exact gap
  by_cases two : B.card=2
  · have single : (H \ (A ×ˢ B)).card=1 := by omega
    obtain ⟨⟨p,q⟩,eq⟩ := card_eq_one.mp single
    have loc : (p,q)∈H \ (A ×ˢ B) := eq.symm ▸ mem_singleton_self _
    obtain ⟨pq,off⟩ := mem_sdiff.mp loc
    obtain ⟨pr,gap⟩ := mem_filter.mp pq
    obtain ⟨pP,qQ⟩ := mem_product.mp pr
    apply finish pP qQ (Or.inl ⟨two,fun m => off (mem_product.mpr m)⟩) gap
    intro i im j jm no
    by_cases ab : (i,j)∈A ×ˢ B
    · exact Or.inl (mem_product.mp ab)
    · have m : (i,j)∈H \ (A ×ˢ B) := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨im,jm⟩,no⟩,ab⟩
      exact Or.inr (Prod.mk.inj (mem_singleton.mp (eq ▸ m)))
  · have three : B.card=3 := by omega
    have eq : A ×ˢ B=H := eq_of_subset_of_card_le rect (by rw [card_product,a2,three]; omega)
    obtain ⟨p,pm⟩ := card_pos.mp (show 0<A.card by omega)
    obtain ⟨q,qm⟩ := card_pos.mp (show 0<B.card by omega)
    have gap := neighbor_independent G ht z p q (mem_inter.mp pm).1 (mem_inter.mp qm).1
    apply finish (mem_inter.mp pm).2 (mem_inter.mp qm).2 (Or.inr ⟨three,pm,qm⟩) gap
    intro i im j jm no
    have mem : (i,j)∈H := mem_filter.mpr ⟨mem_product.mpr ⟨im,jm⟩,no⟩
    exact Or.inl (mem_product.mp (eq.symm ▸ mem))

#print axioms adjacent_sevens_eleven_one_edge_partition_86

/-- For a partition losing at most one residual edge, its two extensions
by the root neighbourhoods give an exact test for the global target. -/
theorem adjacent_sevens_eleven_extensions_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let F := (A∪B)ᶜ
    let count (X Y : Finset V) := ∑ i∈X,(G.neighborFinset i∩Y).card
    (G.induce (F:Set V)).edgeFinset.card=11 →
    ∃ P Q : Finset V,P∪Q=F ∧ Disjoint P Q ∧
      let k := (G.induce (P:Set V)).edgeFinset.card+(G.induce (Q:Set V)).edgeFinset.card
      k≤1 ∧ ((lossOn G univ (fun z => decide (z∈A∪P))≤34 ∨ lossOn G univ (fun z => decide (z∈A∪Q))≤34) ↔
        8+2*k≤(∑ i∈F,(8-G.degree i))+Nat.dist (count P A+count Q B) (count Q A+count P B)) := by
  classical
  intro A B F count size
  obtain ⟨P,Q,join,sep,small⟩ := adjacent_sevens_eleven_one_edge_partition_86 G sat order mass cap uv du dv size
  refine ⟨P,Q,join,sep,small,?_⟩
  have identity := AttachmentCut.adjacent_sevens_orientation_identity G sat.prop order cap uv du dv P Q join sep
  let c (X : Finset V) := fun z => decide (z∈A∪X)
  change min (lossOn G univ (c P)) (lossOn G univ (c Q))+2*(G.induce (F:Set V)).edgeFinset.card+
    (∑ i∈F,(8-G.degree i))+Nat.dist (count P A+count Q B) (count Q A+count P B)=_ at identity
  rw [size] at identity
  change (lossOn G univ (c P)≤34 ∨ lossOn G univ (c Q)≤34) ↔ _
  rw [←min_le_iff]
  omega

#print axioms adjacent_sevens_eleven_extensions_86
end ElevenPartition
end Erdos23AdjacentNine
