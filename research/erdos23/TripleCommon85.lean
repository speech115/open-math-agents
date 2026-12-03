import TwinRegion85

/-! Two nonadjacent triple classes have very little room outside their
neighbourhoods. Even with multiplicities there are at most two distinct
common-neighbour rows. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.TripleCommon85
open TwinRegion85
open FiveTotals16 (edgesOn)
open SmallPathRows15 (rows edge volume Word)
open private model from SmallPathRows15
open private mask neighbor_independent FiveHighParts.induced_volume from AdjacentNine
open private N symN totalDeficit from Deficit85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private def dense (w : Word) : Bool :=
  let b := fun i j : Fin 4 => edge w (false,false,false,false) i j
  decide ((∀ i j k,b i j=true → b j k=true → b i k=false) → 8≤volume b →
    volume b=8 ∧ (rows b).card≤2 ∧ ∀ s∈rows b,s.card=2)

private theorem dense_table : ∀ w,dense w=true := by decide +kernel

private theorem small_core (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (a b : V) (H : Region G a b) (cap : ∀ x,G.degree x≤8) (ec : (ends G a b).card=6)
    (n : Nat) (dc : (rest G a b).card=n) (num : n=3 ∨ n=4)
    (four : n=4 → 4≤edgesOn G (rest G a b)) :
    ((shared G a b).image (N G)).card≤2 ∧
      (n=4 → edgesOn G (rest G a b)=4 ∧ ∀ x∈shared G a b,G.degree x=8) := by
  classical
  let D := rest G a b
  let E := ends G a b
  let X := shared G a b
  let e := D.equivFinOfCardEq dc
  let f := e.symm.toEmbedding.trans (Function.Embedding.subtype (·∈D))
  have cover : univ.map f=D := by
    ext v
    exact ⟨fun m => by obtain ⟨i,_,rfl⟩ := mem_map.mp m; exact (e.symm i).property,
      fun m => mem_map.mpr ⟨e ⟨v,m⟩,mem_univ _,by simp [f]⟩⟩
  have inD (i : Fin n) : f i∈D := (e.symm i).property
  obtain ⟨w,r,ok,rel⟩ := model G f (num.imp_right Or.inl)
  let B := fun i j : Fin n => edge w r i j
  change ∀ i j,G.Adj (f i) (f j) ↔ B i j=true at rel
  let row := fun (x : V) => univ.filter fun j => G.Adj x (f j)
  have actual (x) : (row x).map f=mask G D x := by
    ext v; constructor
    · intro m
      obtain ⟨i,im,rfl⟩ := mem_map.mp m
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (mem_filter.mp im).2,inD i⟩
    · intro m
      obtain ⟨xv,vd⟩ := mem_inter.mp m
      obtain ⟨i,_,rfl⟩ := mem_map.mp (cover.symm ▸ vd)
      exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(G.mem_neighborFinset _ _).mp xv⟩,rfl⟩
  have eqsize (x) : (row x).card=(mask G D x).card := (card_map ..).symm.trans (congrArg card (actual x))
  have ed : Disjoint E D := Finset.disjoint_left.mpr fun _ em dm => mem_compl.mp dm (mem_union_left _ em)
  have deg (x) (xm : x∈X) : G.degree x=6+(row x).card := by
    have h := ((G.card_neighborFinset_eq_degree x).symm.trans (congrArg card (H.row x xm))).trans
      (card_union_of_disjoint (ed.mono_right inter_subset_right))
    rw [eqsize]; exact ec ▸ h
  have valid (x) (xm : x∈X) : row x∈rows B := by
    refine mem_filter.mpr ⟨mem_univ _,by have := cap x; have := deg x xm; omega,?_,?_⟩
    · intro i im j jm
      exact Bool.eq_false_iff.mpr fun ij => neighbor_independent G sat.prop x _ _
        ((G.mem_neighborFinset _ _).mpr (mem_filter.mp im).2)
        ((G.mem_neighborFinset _ _).mpr (mem_filter.mp jm).2) ((rel i j).mpr ij)
    · intro i off
      have outside : f i∉mask G D x := fun m => off (mem_filter.mpr ⟨mem_univ _,(G.mem_neighborFinset _ _).mp (mem_inter.mp m).1⟩)
      obtain ⟨v,vm,iv⟩ := H.maximal x xm (f i) (mem_sdiff.mpr ⟨inD i,outside⟩)
      obtain ⟨j,jm,rfl⟩ := mem_map.mp ((actual x).symm ▸ vm)
      exact ⟨j,jm,(rel i j).mp iv⟩
  have tf (i j h) (ij : B i j=true) (jh : B j h=true) : B i h=false :=
    Bool.eq_false_iff.mpr fun ih => neighbor_independent G sat.prop (f j) _ _
      ((G.mem_neighborFinset _ _).mpr ((rel i j).mpr ij).symm)
      ((G.mem_neighborFinset _ _).mpr ((rel j h).mpr jh)) ((rel i h).mpr ih)
  have vol : volume B=2*edgesOn G D := by
    have eq (i : Fin n) : (univ.filter fun j => B i j).card=(mask G D (f i)).card := by
      rw [←eqsize]; apply congrArg card; exact filter_congr fun j _ => (rel i j).symm
    unfold volume; simp_rw [eq]
    have swap := sum_map univ f (fun x => (mask G D x).card)
    rw [cover] at swap
    exact swap.symm.trans (FiveHighParts.induced_volume G D)
  let lift := fun s : Finset (Fin n) => E∪s.map f
  have sub : X.image (N G)⊆(rows B).image lift := by
    intro v m; obtain ⟨x,xm,rfl⟩ := mem_image.mp m
    exact mem_image.mpr ⟨row x,valid x xm,(congrArg (fun t => E∪t) (actual x)).trans (H.row x xm).symm⟩
  have le := (card_le_card sub).trans card_image_le
  change (X.image (N G)).card≤2 ∧ (n=4 → edgesOn G D=4 ∧ ∀ x∈X,G.degree x=8)
  change n=4 → 4≤edgesOn G D at four
  rcases num with rfl|rfl
  · have small := ((of_decide_eq_true ok) tf).1 rfl
    change (rows B).card<3 at small
    exact ⟨by omega,fun e => by contradiction⟩
  · have matrix : B=fun i j : Fin 4 => edge w (false,false,false,false) i j := by
      funext i j; fin_cases i <;> fin_cases j <;> rfl
    have table := of_decide_eq_true (dense_table w)
    change ((∀ i j k : Fin 4,_ → _ → _) → _ → _) at table
    rw [←matrix] at table
    obtain ⟨v8,rc,tw⟩ := table tf (by have := four rfl; omega)
    exact ⟨le.trans rc,fun _ => ⟨by omega,fun x xm => by rw [deg x xm,tw _ (valid x xm)]⟩⟩

/-- In an obstruction, two distinct nonadjacent degree-eight triple classes
have three or four common neighbours, representing at most two rows. With
four neighbours the four residual vertices span four edges. -/
theorem shared_types_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (bad : ¬∃ col : V → Bool,lossOn G univ col≤34)
    (a b : V) (different : N G a≠N G b) (non : ¬G.Adj a b)
    (da : G.degree a=8) (db : G.degree b=8) (ta : (twins G a).card=3) (tb : (twins G b).card=3) :
    let X := shared G a b
    let D := rest G a b
    (X.card=3 ∨ X.card=4) ∧ (X.image (N G)).card≤2 ∧
      (X.card=4 → D.card=4 ∧ edgesOn G D=4 ∧ ∀ x∈X,G.degree x=8) := by
  classical
  intro X D
  let E := ends G a b
  let U := around G a b
  let W := E∪D
  have H := region G sat a b different non
  have ec : E.card=6 := by rw [show E.card=_ from H.classes,ta,tb]
  have uc := card_union_add_card_inter (N G a) (N G b)
  change U.card+X.card=_ at uc
  rw [G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree,da,db] at uc
  have dc : D.card=22-(6+U.card) := by
    change (E∪U)ᶜ.card=_
    rw [card_compl,card_union_of_disjoint H.separated,ec,order]
  have low := RepeatedLayout15.twin_overlap G sat.prop
    (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad).le a b db non (twins G a) (fun _ m => (mem_filter.mp m).2)
  change (twins G a).card≤X.card at low
  have ind (v) (vm : v∈E) (u) (um : u∈E) (vu : G.Adj v u) : False :=
    Finset.disjoint_left.mp H.separated um (H.clean v vm ((G.mem_neighborFinset _ _).mpr vu))
  have large := SixNeighbourUnion85.twelve_neighbours_85 G sat.prop order mass cap bad E ec ind
  have cov : E.biUnion (N G)⊆U := by
    intro v m; obtain ⟨u,um,uv⟩ := mem_biUnion.mp m; exact H.clean u um uv
  have ux := large.trans (card_le_card cov)
  have sizes : X.card=3 ∨ X.card=4 := by omega
  have same : D.card=X.card := by omega
  have denseD (d4 : D.card=4) : 4≤edgesOn G D := by
    have ed : Disjoint E D := Finset.disjoint_left.mpr fun _ em dm => mem_compl.mp dm (mem_union_left _ em)
    have wc : W.card=10 := by rw [show W=E∪D from rfl,card_union_of_disjoint ed,ec,d4]
    have loss := cut_volume G a b H
    change lossOn G univ (fun x => decide (x∈W))+2*(∑ x∈W,G.degree x)=2*G.edgeFinset.card+4*edgesOn G D at loss
    have total := sum_le_sum_of_subset (f:=fun x => 8-G.degree x) (subset_univ W)
    rw [totalDeficit G order mass cap] at total
    have sum := sum_congr (s₁:=W) rfl (fun x _ => Nat.sub_add_cancel (cap x))
    rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,wc] at sum
    have fail := (not_exists.mp bad) (fun x => decide (x∈W))
    rw [mass] at loss; omega
  obtain ⟨bound,four⟩ := small_core G sat a b H cap ec _ rfl (same.symm ▸ sizes) denseD
  refine ⟨sizes,bound,fun x4 => ?_⟩
  have d4 := same.trans x4
  exact ⟨d4,four d4⟩

#print axioms shared_types_85
end Erdos23AdjacentNine.TripleCommon85
