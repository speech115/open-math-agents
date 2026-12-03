import FiveBlock16

/-! Label the five repeated neighbourhoods with the triple at zero.
This records the full vertex fibres, so a label can be lifted back to all
of its vertices when constructing a cut or an independent set. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FiveLowModel16
open FiveBlock16
open SixteenExchange (uniques lows fullRows)
open LowPairs16 (repeatedRow lowPair)
open private mask mask_add from AdjacentNine
open private N symN from Deficit85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

def size (j : Label) := 2 + if j=0 then 1 else 0
structure Labels where
  label : V → Label
  rep : Label → V
  repeated : ∀ j,rep j∈(uniques G)ᶜ
  section_eq : ∀ j,label (rep j)=j
  same_row : ∀ v∈(uniques G)ᶜ,G.neighborFinset v=G.neighborFinset (rep (label v))
  count : ∀ j,(((uniques G)ᶜ).filter fun v => label v=j).card=size j

theorem five_labels_85 (tri : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (fun v => G.neighborFinset v)).card=16)
    (jc : (((uniques G)ᶜ).image (fun v => G.neighborFinset v)).card=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) : Nonempty (Labels G) := by
  classical
  let P := (uniques G)ᶜ
  let J := P.image (N G)
  let mult := fun Y => (P.filter fun v => N G v=Y).card
  let T := J.filter fun Y => mult Y=3
  obtain ⟨sizes,_,_,_,total⟩ := FiveFinish17.sixteen_profiles_85 G tri order mass cap types bad
  change J.card+T.card=6 at total
  change J.card=5 at jc
  obtain ⟨big,bigEq⟩ := card_eq_one.mp (show T.card=1 by omega)
  have bigM : big∈T := bigEq ▸ mem_singleton_self _
  obtain ⟨bigJ,bigSize⟩ := mem_filter.mp bigM
  let e := Fintype.equivFinOfCardEq (α:=↥J) (show Fintype.card ↥J=5 by simpa using jc)
  let index := e.trans (Equiv.swap (e ⟨big,bigJ⟩) 0)
  let row (j : Label) := (index.symm j).val
  have r0 : row 0=big := by simp [row,index]
  have ri : Function.Injective row := fun i j h => index.symm.injective (Subtype.ext h)
  let code (v : V) := if h : N G v∈J then index ⟨N G v,h⟩ else 0
  have decode (v) (vp : v∈P) : row (code v)=N G v := by
    simp [row,code,show N G v∈J from mem_image_of_mem _ vp]
  choose rep rp rn using (fun j => mem_image.mp (show row j∈J from (index.symm j).property))
  have repCode (j) : code (rep j)=j := ri ((decode _ (rp j)).trans (rn j))
  refine ⟨⟨code,rep,rp,repCode,fun v vp => (decode v vp).symm.trans (rn _).symm,?_⟩⟩
  intro j
  have fibre : P.filter (fun v => code v=j)=P.filter (fun v => N G v=row j) := by
    ext v; simp only [mem_filter]; apply and_congr_right; intro vp
    rw [←decode v vp]; exact ri.eq_iff.symm
  change (P.filter _).card=size j
  rw [fibre]; change mult (row j)=size j
  by_cases z : j=0
  · subst j; rw [r0]; exact bigSize
  · have nz : mult (row j)≠3 := by
      intro h
      have m : row j∈T := mem_filter.mpr ⟨(index.symm j).property,h⟩
      exact z (ri ((mem_singleton.mp (bigEq ▸ m)).trans r0.symm))
    exact (show mult (row j)=2 from (sizes _ (index.symm j).property).resolve_right nz).trans (by simp [size,z])

noncomputable def trace (M : Labels G) (v : V) := (repeatedRow G v).image M.label

private theorem sees (M : Labels G) (x v : V) (vp : v∈(uniques G)ᶜ) :
    M.label v∈trace G M x ↔ v∈G.neighborFinset x := by
  constructor
  · intro h
    obtain ⟨w,wm,eq⟩ := mem_image.mp h
    have xw := symN G (mem_inter.mp wm).1
    change x∈G.neighborFinset w at xw
    rw [M.same_row w (mem_inter.mp wm).2,eq,←M.same_row v vp] at xw
    exact symN G xw
  · exact fun vx => mem_image_of_mem _ (mem_inter.mpr ⟨vx,vp⟩)

theorem seen (M : Labels G) (x : V) (j : Label) : j∈trace G M x ↔ M.rep j∈G.neighborFinset x := by
  simpa only [M.section_eq] using sees G M x (M.rep j) (M.repeated j)

theorem separate (M : Labels G) (x y : V) :
    Disjoint (trace G M x) (trace G M y) ↔ Disjoint (repeatedRow G x) (repeatedRow G y) := by
  constructor
  · intro h; exact Finset.disjoint_left.mpr (fun v vx vy => Finset.disjoint_left.mp h
      (mem_image_of_mem M.label vx) (mem_image_of_mem M.label vy))
  · intro h; exact Finset.disjoint_left.mpr (fun j jx jy => Finset.disjoint_left.mp h
      (mem_inter.mpr ⟨(seen G M x j).mp jx,M.repeated j⟩)
      (mem_inter.mpr ⟨(seen G M y j).mp jy,M.repeated j⟩))

theorem recover (M : Labels G) {x y : V} (h : trace G M x=trace G M y) :
    repeatedRow G x=repeatedRow G y := by
  ext v; simp only [repeatedRow,mem_inter]
  by_cases vp : v∈(uniques G)ᶜ
  · simp only [vp,and_true,←sees G M x v vp,←sees G M y v vp,h]
  · exact iff_of_false (fun m => vp m.2) (fun m => vp m.2)

private theorem weight_sum : ∀ t : Trace,(∑ j∈t,size j)=weight t := by decide +kernel

theorem trace_weight (M : Labels G) (x : V) : (repeatedRow G x).card=weight (trace G M x) := by
  classical
  let P := (uniques G)ᶜ
  have part := sum_card_fiberwise_eq_card_filter P (trace G M x) M.label
  have eq : P.filter (fun v => M.label v∈trace G M x)=repeatedRow G x := by
    ext v; simp only [mem_filter,repeatedRow,mem_inter]; constructor
    · rintro ⟨vp,jm⟩; exact ⟨(sees G M x v vp).mp jm,vp⟩
    · rintro ⟨vm,vp⟩; exact ⟨vp,(sees G M x v vp).mpr vm⟩
  rw [eq,sum_congr rfl (fun j _ => M.count j),weight_sum] at part
  exact part.symm

noncomputable abbrev inside (x : V) := (G.neighborFinset x∩fullRows G).card
noncomputable abbrev sector (R : Finset V) :=
  (fullRows G).filter fun x => lowPair G x=R ∧ 0 < inside G x

theorem full_degree (M : Labels G) (cap : ∀ x,G.degree x≤8) (sub : lows G⊆uniques G)
    (two : ∀ x∈fullRows G,(lowPair G x).card=2) (x : V) (xu : x∈fullRows G) :
    weight (trace G M x)+inside G x=6 := by
  have full : G.degree x=8 := by
    have h := cap x; by_contra off
    exact (mem_sdiff.mp xu).2 (mem_filter.mpr ⟨mem_univ _,by omega⟩)
  have part := mask_add G x (lows G) (fullRows G) (show Disjoint _ _ from disjoint_sdiff)
  rw [show lows G∪fullRows G=uniques G from union_sdiff_of_subset sub] at part
  have total := mask_add G x (uniques G) (uniques G)ᶜ disjoint_compl_right
  rw [union_compl _,show mask G univ x=G.neighborFinset x by simp [mask],G.card_neighborFinset_eq_degree,part,full] at total
  change 8=(lowPair G x).card+inside G x+(repeatedRow G x).card at total
  rw [two x xu,trace_weight G M x] at total; omega

#print axioms five_labels_85
end Erdos23AdjacentNine.FiveLowModel16
