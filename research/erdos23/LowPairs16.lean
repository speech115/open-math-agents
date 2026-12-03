import TripleSixteen

/-! The low pairs and repeated neighbours of the eight full singletons
in the two-pair, two-triple branch of the 85-edge problem. -/

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.LowPairs16
open SixteenExchange
open private common_of_nonedge from ThreeSevens85
open private N S from Deficit85
open private mask volume_union volume_peel neighbor_independent FiveHighParts.induced_volume from AdjacentNine
open private complementary same_traces tag from NineteenPairs85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

noncomputable abbrev lowPair (x : V) := G.neighborFinset x∩lows G
noncomputable abbrev repeatedRow (x : V) := G.neighborFinset x∩(uniques G)ᶜ

private theorem double_rows (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (fun v => G.neighborFinset v)).card=16) (p : V) (dp : G.degree p=5)
    (jc : (((uniques G)ᶜ).image (fun v => G.neighborFinset v)).card=4)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    (lows G).card=4 ∧ lows G⊆uniques G ∧ (fullRows G).card=8 ∧
    ∀ x∈fullRows G,(lowPair G x).card=2 := by
  have zero := TripleSixteen.four_classes_no_original_85 G sat order mass cap types p dp jc bad
  have allO : others G=fullRows G := by
    change fullRows G\originals G=_
    rw [card_eq_zero.mp zero,sdiff_empty]
  obtain ⟨oc,two,_⟩ := TripleSixteen.four_classes_frontier_85 G sat order mass cap types p dp jc bad
  rw [allO] at oc two
  obtain ⟨lc,sub,_,_⟩ := ContactBudget85.low_contact_budget_85 G sat order mass cap
    (show 14≤(univ.image (fun i => G.neighborFinset i)).card by omega) p dp bad
  exact ⟨lc,sub,oc,two⟩

/-- For two full singletons, the low pair and the repeated neighbours
decide adjacency. Saturation rules out a nonedge across complementary
low pairs with disjoint repeated neighbours. -/
theorem adjacency_iff_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (fun v => G.neighborFinset v)).card=16) (p : V) (dp : G.degree p=5)
    (jc : (((uniques G)ᶜ).image (fun v => G.neighborFinset v)).card=4)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (x y : V) (xu : x∈fullRows G) (yu : y∈fullRows G) :
    G.Adj x y ↔ lowPair G y=lows G\lowPair G x ∧ Disjoint (repeatedRow G x) (repeatedRow G y) := by
  obtain ⟨lc,_,_,two⟩ := double_rows G sat order mass cap types p dp jc bad
  constructor
  · intro xy
    refine ⟨complementary G sat.prop (lows G) lc xy (two x xu) (two y yu),disjoint_left.mpr ?_⟩
    intro w wx wy
    exact neighbor_independent G sat.prop x y w ((G.mem_neighborFinset _ _).mpr xy)
      (mem_inter.mp wx).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp wy).1)
  · rintro ⟨op,dis⟩
    have sep : Disjoint (lowPair G x) (lowPair G y) := op ▸ disjoint_sdiff
    obtain ⟨i,ix⟩ := card_pos.mp (show 0<(lowPair G x).card by rw [two x xu]; decide)
    have ne : x≠y := by rintro rfl; exact disjoint_left.mp sep ix ix
    by_contra non
    obtain ⟨w,xw,yw⟩ := common_of_nonedge G sat ne non
    have wx := (G.mem_neighborFinset _ _).mpr xw
    have wy := (G.mem_neighborFinset _ _).mpr yw
    by_cases wl : w∈lows G
    · exact disjoint_left.mp sep (mem_inter.mpr ⟨wx,wl⟩) (mem_inter.mpr ⟨wy,wl⟩)
    by_cases wr : w∈(uniques G)ᶜ
    · exact disjoint_left.mp dis (mem_inter.mpr ⟨wx,wr⟩) (mem_inter.mpr ⟨wy,wr⟩)
    have wu : w∈fullRows G := mem_sdiff.mpr ⟨notMem_compl.mp wr,wl⟩
    have eq : lowPair G w=lowPair G y :=
      (complementary G sat.prop (lows G) lc xw (two x xu) (two w wu)).trans op.symm
    obtain ⟨l,lw⟩ := card_pos.mp (show 0<(lowPair G w).card by rw [two w wu]; decide)
    have ly : l∈lowPair G y := eq ▸ lw
    exact neighbor_independent G sat.prop y w l wy (mem_inter.mp ly).1
      ((G.mem_neighborFinset _ _).mp (mem_inter.mp lw).1)

#print axioms adjacency_iff_85

/-- A low edge forbids its own endpoints on any low side. It also forbids
the complementary pair on an active side, since some opposite side occurs. -/
private theorem missing_pair (tri : G.CliqueFree 3) (L U : Finset V) (lc : L.card=4)
    (two : ∀ x∈U,(mask G L x).card=2) (a b : V) (al : a∈L) (bl : b∈L) (ab : G.Adj a b)
    (l : V) :
    ∃ F∈(L.erase l).powersetCard 2,∀ x∈U,(G.neighborFinset x∩U).Nonempty → mask G L x≠F := by
  classical
  let E : Finset V := {a,b}
  have sub : E⊆L := insert_subset al (singleton_subset_iff.mpr bl)
  have ec : E.card=2 := card_pair ab.ne
  have cc : (L\E).card=2 := by rw [card_sdiff_of_subset sub,lc,ec]
  have off (x : V) : mask G L x≠E := by
    intro eq
    have ax : a∈mask G L x := eq ▸ mem_insert_self _ _
    have bx : b∈mask G L x := eq ▸ mem_insert_of_mem (mem_singleton_self _)
    exact neighbor_independent G tri x a b (mem_inter.mp ax).1 (mem_inter.mp bx).1 ab
  by_cases le : l∈E
  · refine ⟨L\E,mem_powersetCard.mpr ⟨?_,cc⟩,?_⟩
    · intro v vm
      exact mem_erase.mpr ⟨fun eq => (mem_sdiff.mp vm).2 (eq ▸ le),(mem_sdiff.mp vm).1⟩
    · rintro x xu ⟨y,ym⟩ eq
      obtain ⟨yx,yu⟩ := mem_inter.mp ym
      have cmp := complementary G tri L lc ((G.mem_neighborFinset _ _).mp yx) (two x xu) (two y yu)
      rw [eq,Finset.sdiff_sdiff_eq_self sub] at cmp
      exact off y cmp
  · refine ⟨E,mem_powersetCard.mpr ⟨?_,ec⟩,fun x _ _ => off x⟩
    intro v vm
    exact mem_erase.mpr ⟨fun eq => le (eq ▸ vm),sub vm⟩

/-- If the lows span an edge, at most two active full singletons can
have the same repeated neighbours when one of these neighbours sees a low. -/
theorem active_multiplicity_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (fun v => G.neighborFinset v)).card=16) (p : V) (dp : G.degree p=5)
    (jc : (((uniques G)ᶜ).image (fun v => G.neighborFinset v)).card=4)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (a b : V) (al : a∈lows G) (bl : b∈lows G)
    (ab : G.Adj a b) (R : Finset V) (l : V) (ll : l∈lows G) (hit : (R∩G.neighborFinset l).Nonempty) :
    ((fullRows G).filter fun x => repeatedRow G x=R ∧ (G.neighborFinset x∩fullRows G).Nonempty).card≤2 := by
  classical
  obtain ⟨lc,_,_,two⟩ := double_rows G sat order mass cap types p dp jc bad
  let U := fullRows G
  let L := lows G
  let A := U.filter fun x => repeatedRow G x=R ∧ (G.neighborFinset x∩U).Nonempty
  obtain ⟨F,fm,miss⟩ := missing_pair G sat.prop L U lc two a b al bl ab l
  obtain ⟨v,vm⟩ := hit
  have eligible : A.image (lowPair G)⊆((L.erase l).powersetCard 2).erase F := by
    rintro t tm
    obtain ⟨x,xm,rfl⟩ := mem_image.mp tm
    obtain ⟨xu,eq,act⟩ := mem_filter.mp xm
    have vx : v∈repeatedRow G x := eq ▸ (mem_inter.mp vm).1
    have avoid : l∉lowPair G x := fun h => neighbor_independent G sat.prop x l v
      (mem_inter.mp h).1 (mem_inter.mp vx).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp vm).2)
    refine mem_erase.mpr ⟨miss x xu act,mem_powersetCard.mpr ⟨?_,two x xu⟩⟩
    intro i im
    exact mem_erase.mpr ⟨fun eq => avoid (eq ▸ im),(mem_inter.mp im).2⟩
  have inj : Set.InjOn (lowPair G) A := by
    intro x xm y ym eq
    obtain ⟨xu,xr,_⟩ := mem_filter.mp xm
    obtain ⟨yu,yr,_⟩ := mem_filter.mp ym
    exact same_traces G sat (uniques G) L lc two (fun v h => (mem_filter.mp h).2) xu yu eq
      (congrArg (Finset.image (N G)) (xr.trans yr.symm))
  have h := card_le_card eligible
  rw [card_image_of_injOn inj,card_erase_of_mem fm,card_powersetCard,card_erase_of_mem ll,lc] at h
  exact h

#print axioms active_multiplicity_85
/-- For the partition into four lows, eight full singletons and ten repeated
vertices, the repeated vertices span eleven more edges than the two other
parts combined. -/
theorem internal_balance_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (fun v => G.neighborFinset v)).card=16) (p : V) (dp : G.degree p=5)
    (jc : (((uniques G)ᶜ).image (fun v => G.neighborFinset v)).card=4)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let L := lows G
    let U := fullRows G
    let P := (uniques G)ᶜ
    let e := (G.induce (L : Set V)).edgeFinset.card
    let s := (G.induce (U : Set V)).edgeFinset.card
    let r := (G.induce (P : Set V)).edgeFinset.card
    r=11+e+s ∧ e≤4 := by
  classical
  intro L U P e s r
  obtain ⟨lc,sub,uc,two⟩ := double_rows G sat order mass cap types p dp jc bad
  change L.card=4 at lc
  change U.card=8 at uc
  have pc : P.card=10 := by
    have b := card_compl_add_card (uniques G)
    have k := card_sdiff_of_subset sub
    change U.card=(uniques G).card-L.card at k
    change P.card+(uniques G).card=Fintype.card V at b
    omega
  change ∀ v∈U,(mask G L v).card=2 at two
  have ul : (∑ v∈U,(mask G L v).card)=16 := by
    rw [sum_congr rfl (fun v vm => two v vm),sum_const,Nat.nsmul_eq_mul,uc]
  have full (x) (xl : x∉L) : G.degree x=8 := by
    have h := cap x; by_contra no
    exact xl (mem_filter.mpr ⟨mem_univ _,by omega⟩)
  have lp := FiveHighParts.induced_volume G L
  have up := FiveHighParts.induced_volume G U
  have pp := FiveHighParts.induced_volume G P
  change (∑ v∈L,(mask G L v).card)=2*e at lp
  change (∑ v∈U,(mask G U v).card)=2*s at up
  change (∑ v∈P,(mask G P v).card)=2*r at pp
  have inner := volume_union G L U (show Disjoint L U from disjoint_sdiff)
  rw [show L∪U=uniques G from union_sdiff_of_subset sub,lp,up] at inner
  have total := volume_peel G (uniques G) P disjoint_compl_right
  rw [show uniques G∪P=univ from union_compl _,pp,inner] at total
  simp_rw [show ∀ v,(mask G univ v).card=G.degree v by intro v; simp [mask]] at total
  rw [G.sum_degrees_eq_twice_card_edges,mass,
    sum_congr (s₁:=P) rfl (fun v (vm : v∈P) => full v (fun h => mem_compl.mp vm (sub h))),
    sum_const,Nat.nsmul_eq_mul,pc] at total
  have tr := ((G.cliqueFree_induce_iff (L : Set V) 3).mpr sat.prop.cliqueFreeOn).card_edgeFinset_le (r:=2)
  rw [show Fintype.card (L : Set V)=4 from (Fintype.card_coe L).trans lc] at tr
  exact ⟨by omega,tr⟩

#print axioms internal_balance_85
/-- Each low edge removes one available low pair. Within any fixed repeated
row all remaining pairs are distinct, including those of inactive vertices. -/
theorem row_multiplicity_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (fun v => G.neighborFinset v)).card=16) (p : V) (dp : G.degree p=5)
    (jc : (((uniques G)ᶜ).image (fun v => G.neighborFinset v)).card=4)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (R : Finset V) :
    ((fullRows G).filter fun x => repeatedRow G x=R).card+
      (G.induce (lows G : Set V)).edgeFinset.card≤6 := by
  classical
  let L := lows G
  let U := fullRows G
  let A := U.filter fun x => repeatedRow G x=R
  let K := G.induce (L : Set V)
  let emb : ↥L ↪ V := Function.Embedding.subtype _
  let ends (ed : Sym2 ↥L) := ed.toFinset.map emb
  let H := K.edgeFinset.image ends
  let B := A.image (lowPair G)
  obtain ⟨lc,_,_,two⟩ := double_rows G sat order mass cap types p dp jc bad
  have ei : Function.Injective ends := by
    intro ed ed' eq
    have h := Finset.map_inj.mp eq
    exact Sym2.ext (fun j => by rw [←Sym2.mem_toFinset,←Sym2.mem_toFinset,h])
  have hc : H.card=K.edgeFinset.card := card_image_of_injective _ ei
  have bc : B.card=A.card := card_image_of_injOn (by
    intro x xm y ym eq
    obtain ⟨xu,xr⟩ := mem_filter.mp xm
    obtain ⟨yu,yr⟩ := mem_filter.mp ym
    exact same_traces G sat (uniques G) L lc two (fun v h => (mem_filter.mp h).2) xu yu eq
      (congrArg (Finset.image (N G)) (xr.trans yr.symm)))
  have subH : H⊆L.powersetCard 2 := by
    intro t tm
    obtain ⟨ed,em,rfl⟩ := mem_image.mp tm
    refine mem_powersetCard.mpr ⟨?_,(card_map emb).trans (card_toFinset_mem_edgeFinset (G:=K) ⟨ed,em⟩)⟩
    intro v vm
    obtain ⟨i,_,rfl⟩ := mem_map.mp vm
    exact i.property
  have subB : B⊆L.powersetCard 2 := by
    intro t tm
    obtain ⟨v,vm,rfl⟩ := mem_image.mp tm
    exact mem_powersetCard.mpr ⟨inter_subset_right,two v (mem_filter.mp vm).1⟩
  have off (v : V) (ed : Sym2 ↥L) : ed∈K.edgeFinset → ends ed≠lowPair G v := by
    induction ed using Sym2.inductionOn with
    | _ i j =>
      intro ed eq
      have edge : G.Adj i.val j.val := K.mem_edgeFinset.mp ed
      have inside (u : ↥L) (m : u∈s(i,j).toFinset) : u.val∈lowPair G v :=
        eq ▸ mem_map_of_mem emb m
      have vi := inside i (by simp)
      have vj := inside j (by simp)
      exact neighbor_independent G sat.prop v _ _ (mem_inter.mp vi).1 (mem_inter.mp vj).1 edge
  have dis : Disjoint B H := by
    apply Finset.disjoint_left.mpr
    intro t tb th
    obtain ⟨v,_,rfl⟩ := mem_image.mp tb
    obtain ⟨ed,em,eq⟩ := mem_image.mp th
    exact off v ed em eq
  have bound := card_le_card (union_subset subB subH)
  change L.card=4 at lc
  rw [card_union_of_disjoint dis,hc,bc,card_powersetCard,lc] at bound
  exact bound

#print axioms row_multiplicity_85
end Erdos23AdjacentNine.LowPairs16
