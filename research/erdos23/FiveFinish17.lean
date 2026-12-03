import FiveSideCert17
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FiveFinish17
open private N S symN fiberSum from Deficit85
open private Independent mask mask_add volume_peel independent_zero neighbor_independent FiveHighParts.induced_volume from AdjacentNine
open private tag_size from FourPairLows85
open private repeated_class_size from ContactBudget85
open private complementary tag same_traces from NineteenPairs85
open FiveSideCert17
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- At seventeen neighbourhood types the remaining degree-five branch always
has a cut with at most seventeen monochromatic edges. -/
theorem seventeen_exact_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (types : (univ.image (fun v => G.neighborFinset v)).card=17) (p : V) (dp : G.degree p=5) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let B := S G
  let L := univ.filter fun v => G.degree v<8
  let P := Bᶜ
  let J := P.image (N G)
  let U := B\L
  let M := U.filter fun v => (mask G L v).card=1
  let e := (G.induce (L : Set V)).edgeFinset.card
  let r := (G.induce (P : Set V)).edgeFinset.card
  let s := (G.induce (U : Set V)).edgeFinset.card
  have ht : 14≤(univ.image (N G)).card := by change (univ.image (N G)).card=17 at types; omega
  obtain ⟨pc,jc,pairs⟩ := FourFinish17.five_pairs_required_85 G sat order mass cap types p dp bad
  change P.card=10 at pc
  change J.card=5 at jc
  change ∀ Y∈J,(P.filter fun v => N G v=Y).card=2 at pairs
  obtain ⟨lc,sub,_,_⟩ := ContactBudget85.low_contact_budget_85 G sat order mass cap ht p dp bad
  change L.card=4 at lc
  change L⊆B at sub
  have uc : U.card=8 := by
    have h := card_compl_add_card B
    change P.card+B.card=Fintype.card V at h
    rw [show U=B\L from rfl,card_sdiff_of_subset sub,lc]; omega
  have full (x) (xl : x∉L) : G.degree x=8 := by
    have h := cap x; by_contra ne
    exact xl (mem_filter.mpr ⟨mem_univ _,by omega⟩)
  have fu (x) (xm : x∈U) := full x (mem_sdiff.mp xm).2
  have fp (x) (xm : x∈P) := full x (fun h => mem_compl.mp xm (sub h))
  have only (x) (xm : x∈U) : ∀ y,N G y=N G x → y=x := (mem_filter.mp (mem_sdiff.mp xm).1).2
  let idx := Fintype.equivFinOfCardEq (α:=↥J) (show Fintype.card ↥J=5 by simpa using jc)
  let label (Y : Finset V) : Fin 5 := if h : Y∈J then idx ⟨Y,h⟩ else 0
  let f (v : V) := label (N G v)
  let Q (v : V) := (mask G P v).image f
  have inj : Set.InjOn label J := by
    intro a am b bm eq
    simp only [label,dif_pos (show a∈J from am),dif_pos (show b∈J from bm)] at eq
    exact congrArg Subtype.val (idx.injective eq)
  have elem (v) (vm : v∈P) := mem_image_of_mem (N G) vm
  have sees (v) (vp : v∈P) (x) : f v∈Q x ↔ v∈N G x := by
    constructor
    · intro h
      obtain ⟨w,wm,we⟩ := mem_image.mp h
      have eq := inj (elem w (mem_inter.mp wm).2) (elem v vp) we
      have xw := symN G (mem_inter.mp wm).1
      rw [eq] at xw; exact symN G xw
    · exact fun vx => mem_image_of_mem f (mem_inter.mpr ⟨vx,vp⟩)
  have twice (x) : (mask G P x).card=2*(Q x).card := by
    have eq : Q x=(tag G P x).image label := by simp only [Q,f,tag,Finset.image_image]; rfl
    rw [eq,card_image_of_injOn (inj.mono (show tag G P x⊆J from image_subset_image inter_subset_right))]
    exact tag_size G P x pairs
  have parts (x) : (mask G L x).card+(mask G U x).card+(mask G P x).card=G.degree x := by
    have h := mask_add G x B P disjoint_compl_right
    have k := mask_add G x L U (show Disjoint L U from disjoint_sdiff)
    rw [show L∪U=B from union_sdiff_of_subset sub] at k
    rw [show B∪P=univ from union_compl _,show mask G univ x=N G x by simp [mask],G.card_neighborFinset_eq_degree,k] at h
    exact h.symm
  have group (j : Fin 5) : (P.filter fun v => f v=j).card=2 := by
    let Y := idx.symm j
    have lj : label Y.val=j := by simp [label,Y]
    have eq : P.filter (fun v => f v=j)=P.filter (fun v => N G v=Y.val) := by
      ext v
      simp only [mem_filter]
      constructor
      · rintro ⟨vp,vj⟩; exact ⟨vp,inj (elem v vp) Y.property (vj.trans lj.symm)⟩
      · rintro ⟨vp,vr⟩; exact ⟨vp,by change label (N G v)=j; rw [vr,lj]⟩
    exact eq ▸ pairs Y.val Y.property
  obtain ⟨_,two0,adj0⟩ := PairExchange17.active_double_contacts_85 G sat order mass cap types p dp bad
  have asU : (univ.filter fun x => (∀ y,G.neighborFinset y=G.neighborFinset x → y=x) ∧ G.degree x=8)=U := by
    ext x
    have hi := cap x
    simp [U,B,L,S]; omega
  rw [asU] at two0 adj0
  have two (v) (vu : v∈U) : (mask G L v).card=2 := two0 v vu
  obtain ⟨a,au,b,bu,ab⟩ := adj0
  have mc := PairExchange17.no_single_contact_85 G sat order mass cap types p dp bad
  change M.card=0 at mc
  obtain ⟨_,bal,_,_⟩ := PairCut17.five_pair_budget_85 G sat order mass cap types p dp bad
  change r+M.card=11+e+s at bal
  have pick (j : Fin 5) : ∃ v∈P,f v=j := by
    let Y := idx.symm j
    obtain ⟨v,vp,vr⟩ := mem_image.mp Y.property
    exact ⟨v,vp,by change label (N G v)=j; rw [vr]; simp [label,Y]⟩
  choose rep rp lab using pick
  let C := G.comap rep
  let H := C.edgeFinset.image Sym2.toFinset
  have ei : Function.Injective (Sym2.toFinset : Sym2 (Fin 5) → Trace) := fun _ _ eq =>
    Sym2.ext (fun j => by rw [←Sym2.mem_toFinset,←Sym2.mem_toFinset,eq])
  have hc : H.card=C.edgeFinset.card := card_image_of_injective _ ei
  have ph (j k : Fin 5) : ({j,k} : Trace)∈H ↔ G.Adj (rep j) (rep k) := by
    rw [←Sym2.toFinset_mk_eq]
    change s(j,k).toFinset∈C.edgeFinset.image Sym2.toFinset ↔ _
    constructor
    · intro m
      obtain ⟨u,um,eq⟩ := mem_image.mp m
      exact C.mem_edgeFinset.mp (ei eq ▸ um)
    · exact fun adj => mem_image_of_mem _ (C.mem_edgeFinset.mpr adj)
  have hp (t) (tm : t∈H) : t.card=2 := by
    obtain ⟨ed,em,rfl⟩ := mem_image.mp tm
    exact card_toFinset_mem_edgeFinset (G:=C) ⟨ed,em⟩
  have ht3 (t : Trace) (tc : t.card=3) : ¬t.powersetCard 2⊆H := by
    intro subH
    have adj (j k) (jm : j∈t) (km : k∈t) (ne : j≠k) := (ph j k).mp
      (subH (mem_powersetCard.mpr ⟨insert_subset jm (singleton_subset_iff.mpr km),card_pair ne⟩))
    obtain ⟨i,j,k,ij,ik,jk,eq⟩ := card_eq_three.mp tc
    have im : i∈t := eq ▸ mem_insert_self _ _
    have jm : j∈t := eq ▸ mem_insert_of_mem (mem_insert_self _ _)
    have km : k∈t := eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
    exact neighbor_independent G sat.prop (rep i) (rep j) (rep k)
      ((G.mem_neighborFinset _ _).mpr (adj i j im jm ij))
      ((G.mem_neighborFinset _ _).mpr (adj i k im km ik)) (adj j k jm km jk)
  have seen (v) (j) : j∈Q v ↔ rep j∈N G v := by
    have h := sees (rep j) (rp j) v
    rwa [lab j] at h
  have row (v) (vp : v∈P) : Q v=C.neighborFinset (f v) := by
    have eq := inj (elem v vp) (elem (rep (f v)) (rp _)) (lab (f v)).symm
    ext j
    rw [seen,eq]
    exact ⟨fun h => (C.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp h),
      fun h => (G.mem_neighborFinset _ _).mpr ((C.mem_neighborFinset _ _).mp h)⟩
  have scaled : r=4*H.card := by
    have vol := FiveHighParts.induced_volume G P
    change (∑ v∈P,(mask G P v).card)=2*r at vol
    have re := sum_fiberwise_of_maps_to (s:=P) (t:=(univ : Finset (Fin 5))) (g:=f) (fun _ _ => mem_univ _) (fun v => C.degree (f v))
    have term (j : Fin 5) : (∑ v∈P.filter (fun v => f v=j),C.degree (f v))=2*C.degree j := by
      rw [sum_congr rfl (fun v vm => show C.degree (f v)=C.degree j by rw [(mem_filter.mp vm).2]),sum_const,Nat.nsmul_eq_mul,group]
    rw [sum_congr rfl (fun j _ => term j),←mul_sum,C.sum_degrees_eq_twice_card_edges] at re
    rw [sum_congr rfl (fun v (vm : v∈P) => (twice v).trans (by rw [row v vm,C.card_neighborFinset_eq_degree])),←mul_sum,←re] at vol
    rw [hc]; omega
  have notEdge (x) : Q x∉H := by
    intro h
    obtain ⟨i,j,_,eq⟩ := card_eq_two.mp (hp _ h)
    exact neighbor_independent G sat.prop x (rep i) (rep j)
      ((seen x i).mp (eq ▸ mem_insert_self _ _))
      ((seen x j).mp (eq ▸ mem_insert_of_mem (mem_singleton_self _)))
      ((ph i j).mp (eq ▸ h))
  let degU (v : V) := (mask G U v).card
  have dv (v) (vu : v∈U) : 2*(Q v).card+degU v=6 := by
    have h := parts v
    rw [two v vu,twice,fu v vu] at h
    change 2*(Q v).card+(mask G U v).card=6
    omega
  let side (T : Finset V) := U.filter fun x => mask G L x=T ∧ 0<degU x
  have injSide (T) : Set.InjOn Q (side T) := by
    intro x xm y ym eq
    obtain ⟨xu,xlow,_⟩ := mem_filter.mp xm
    obtain ⟨yu,ylow,_⟩ := mem_filter.mp ym
    apply same_traces G sat B L lc two (fun v vm => (mem_filter.mp vm).2) xu yu (xlow.trans ylow.symm)
    have repr (v) : Q v=(tag G P v).image label := by simp only [Q,f,tag,image_image]; rfl
    rw [repr,repr] at eq
    exact (image_eq_image_iff_of_injOn inj (image_subset_image inter_subset_right) (image_subset_image inter_subset_right)).mp eq
  have dis (v w) (vw : G.Adj v w) : Disjoint (Q v) (Q w) := by
    apply Finset.disjoint_left.mpr
    intro j jv jw
    exact neighbor_independent G sat.prop (rep j) v w (symN G ((seen v j).mp jv)) (symN G ((seen w j).mp jw)) vw
  have across (R F : Finset V) (flip : L\R=F) (t) (tm : t∈(side R).image Q) :
      d t≤(((side F).image Q).filter fun u => Disjoint t u).card := by
    obtain ⟨v,vm,rfl⟩ := mem_image.mp tm
    obtain ⟨vu,vr,_⟩ := mem_filter.mp vm
    have dest (w) (wm : w∈mask G U v) : w∈side F ∧ Disjoint (Q v) (Q w) := by
      obtain ⟨wv,wu⟩ := mem_inter.mp wm
      have vw := (G.mem_neighborFinset _ _).mp wv
      have low := complementary G sat.prop L lc vw (two v vu) (two w wu)
      rw [vr,flip] at low
      exact ⟨mem_filter.mpr ⟨wu,low,card_pos.mpr ⟨v,mem_inter.mpr ⟨symN G wv,vu⟩⟩⟩,dis v w vw⟩
    have sub' : (mask G U v).image Q⊆(((side F).image Q).filter fun u => Disjoint (Q v) u) := by
      intro u um
      obtain ⟨w,wm,rfl⟩ := mem_image.mp um
      exact mem_filter.mpr ⟨mem_image_of_mem _ (dest w wm).1,(dest w wm).2⟩
    have le := card_le_card sub'
    rw [card_image_of_injOn ((injSide F).mono (fun w wm => (dest w wm).1))] at le
    have eq := dv v vu
    change 2*(Q v).card+(mask G U v).card=6 at eq
    unfold d; omega
  have poolOK (R) (t) (tm : t∈(side R).image Q) : t.card≤2 ∧ t∉H := by
    obtain ⟨v,vm,rfl⟩ := mem_image.mp tm
    obtain ⟨vu,_,pos⟩ := mem_filter.mp vm
    have h := dv v vu
    exact ⟨by omega,notEdge v⟩
  have finish (R F : Finset V) (rc : R.card=2) (rf : L\R=F) (fr : L\F=R)
      (non : (side R).Nonempty) (small : (side R).card≤4) : False := by
    let T := side R
    have subT : T⊆U := filter_subset _ _
    obtain ⟨l,lm⟩ := card_pos.mp (show 0<R.card by omega)
    have connected (v) (vm : v∈T) : v∈N G l := symN G (mem_inter.mp
      (show l∈mask G L v from (mem_filter.mp vm).2.1.symm ▸ lm)).1
    have ind : Independent G T := fun v vm w wm => neighbor_independent G sat.prop l v w (connected v vm) (connected w wm)
    have zero := independent_zero G T ind
    have account := volume_peel G (U\T) T disjoint_sdiff.symm
    rw [show U\T∪T=U from sdiff_union_of_subset subT,zero] at account
    have volume := FiveHighParts.induced_volume G U
    change (∑ v∈U,(mask G U v).card)=2*s at volume
    rw [volume] at account
    have degSum : (∑ t∈T.image Q,d t)=∑ v∈T,(mask G U v).card := by
      rw [sum_image (injSide R)]
      apply sum_congr rfl
      intro v vm
      have h := dv v (subT vm)
      change d (Q v)=degU v
      unfold d; omega
    apply no_side H (T.image Q) ((side F).image Q) hp ht3
      ⟨non.image _,(card_image_le.trans small)⟩ (poolOK R) (poolOK F) _ (across R F rf) (across F R fr)
    rw [degSum]; omega
  let R := mask G L a
  let F := mask G L b
  have rf : L\R=F := (complementary G sat.prop L lc ab (two a au) (two b bu)).symm
  have fr : L\F=R := (complementary G sat.prop L lc ab.symm (two b bu) (two a au)).symm
  have disRF : Disjoint R F := rf ▸ disjoint_sdiff
  have different : R≠F := fun eq => by
    have h := eq ▸ disRF
    have em : F=∅ := disjoint_self.mp (show Disjoint F F from h)
    have c : F.card=2 := two b bu
    simp [em] at c
  have sa : a∈side R := mem_filter.mpr ⟨au,rfl,card_pos.mpr ⟨b,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ab,bu⟩⟩⟩
  have sb : b∈side F := mem_filter.mpr ⟨bu,rfl,card_pos.mpr ⟨a,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ab.symm,au⟩⟩⟩
  have ds : Disjoint (side R) (side F) := Finset.disjoint_left.mpr (fun w wm wn =>
    different ((mem_filter.mp wm).2.1.symm.trans (mem_filter.mp wn).2.1))
  have bound := card_le_card (union_subset (filter_subset _ U : side R⊆U) (filter_subset _ U : side F⊆U))
  rw [card_union_of_disjoint ds,uc] at bound
  by_cases small : (side R).card≤4
  · exact finish R F (two a au) rf fr ⟨a,sa⟩ small
  · exact finish F R (two b bu) fr rf ⟨b,sb⟩ (by omega)

#print axioms seventeen_exact_cut_85

/-- Seventeen or more distinct open neighbourhoods suffice in this
85-edge, maximum-degree-eight branch with a degree-five vertex. -/
theorem seventeen_types_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (types : 17≤(univ.image (fun v => G.neighborFinset v)).card) (p : V) (dp : G.degree p=5) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  by_cases eq : (univ.image (fun v => G.neighborFinset v)).card=17
  · exact seventeen_exact_cut_85 G sat order mass cap eq p dp
  · exact EighteenCut85.eighteen_types_cut_85 G sat order mass cap (by omega) p dp

#print axioms seventeen_types_cut_85
/-- With sixteen distinct rows, the six excess vertices are distributed
among double and triple classes in just four multiplicity profiles. -/
theorem sixteen_profiles_85 (tri : G.CliqueFree 3)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (types : (univ.image (fun v => G.neighborFinset v)).card=16)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let P := (univ.filter fun x => ∀ y,G.neighborFinset y=G.neighborFinset x → y=x)ᶜ
    let J := P.image (fun v => G.neighborFinset v)
    let size := fun Y => (P.filter fun v => G.neighborFinset v=Y).card
    let triples := J.filter fun Y => size Y=3
    (∀ Y∈J,size Y=2 ∨ size Y=3) ∧ 3≤J.card ∧ J.card≤6 ∧
      P.card=J.card+6 ∧ J.card+triples.card=6 := by
  classical
  intro P J size triples
  let B := S G
  have count := fiberSum G P
  change (∑ Y∈J,size Y)=P.card at count
  have cls (Y) (ym : Y∈J) : size Y=2 ∨ size Y=3 := by
    obtain ⟨x,xp,row⟩ := mem_image.mp ym
    have low := repeated_class_size G P rfl Y ym
    have high := RowBound85.twin_cap_85 G tri order mass cap bad x (P.filter fun v => N G v=Y)
      (fun v vm => (mem_filter.mp vm).2.trans row.symm)
    change 2≤size Y at low
    change size Y≤3 at high
    omega
  have inj : Set.InjOn (N G) B := fun _ _ _ ym eq => (mem_filter.mp ym).2 _ eq
  have ds : Disjoint (B.image (N G)) J := by
    apply Finset.disjoint_left.mpr
    intro Y yb yp
    obtain ⟨x,xm,rfl⟩ := mem_image.mp yb
    obtain ⟨v,vm,eq⟩ := mem_image.mp yp
    exact mem_compl.mp vm (((mem_filter.mp xm).2 v eq).symm ▸ xm)
  have total := card_compl_add_card B
  change P.card+B.card=Fintype.card V at total
  have parts : B.card+J.card=16 := by
    rw [←card_image_of_injOn inj,←card_union_of_disjoint ds,show J=P.image (N G) from rfl,
      ←image_union,show B∪P=univ from union_compl _,types]
  have form := sum_congr (s₁:=J) rfl (fun Y ym => show size Y=2+(if size Y=3 then 1 else 0) by
    rcases cls Y ym with h|h <;> simp [h])
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,sum_boole,Nat.cast_id,count] at form
  change P.card=J.card*2+triples.card at form
  have few : triples.card≤J.card := card_le_card (filter_subset _ _)
  exact ⟨cls,by omega,by omega,by omega,by omega⟩

#print axioms sixteen_profiles_85
end Erdos23AdjacentNine.FiveFinish17
