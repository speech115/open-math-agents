import FiveCatalogue16

/-! Every obstruction in the five-class branch gives an entry in the
finite catalogue, including multiplicities of traces on different sides. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FiveCatalogueGraph16
open FiveBlock16 (Label Trace Side weight exactSide)
open FiveLowModel16 (Labels trace inside sector full_degree)
open FiveTotals16 (activeVertices)
open FiveCatalogue16 (Bag catalogue)
open SixteenExchange (uniques fullRows lows)
open LowPairs16 (lowPair)
open FourSides16 (opposite)
open private partition_sides six_sum active_nonempty from FiveTotals16
open private inject_side exact_sector from FiveSectors16

attribute [local irreducible] catalogue FiveCatalogue16.blocks

variable {V : Type*} [Fintype V] (G : SimpleGraph V)
omit [Fintype V] in
private theorem count_rows (f : V → Trace) (U : Finset V) (t : Trace) :
    (U.val.map f).count t=∑ x∈U,if t=f x then 1 else 0 := by
  rw [Multiset.count_map,sum_boole]; rfl

/-- Decompose the actual full singleton vertices into three blocks and
an isolated multiset, using all six sectors of the four low vertices. -/
theorem catalogue_of_obstruction_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (fun v => G.neighborFinset v)).card=16)
    (p : V) (dp : G.degree p=5) (jc : (((uniques G)ᶜ).image (fun v => G.neighborFinset v)).card=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (M : Labels G) :
    (fullRows G).val.map (trace G M)∈catalogue := by
  classical
  obtain ⟨lc,sub,_,_⟩ := ContactBudget85.low_contact_budget_85 G sat order mass cap
    (show 14≤(univ.image (fun i => G.neighborFinset i)).card by omega) p dp bad
  obtain ⟨_,uc,two⟩ := FiveAssigned16.five_classes_two_contacts_85 G sat order mass cap types p dp jc bad
  obtain ⟨pair,_,cmp,dist⟩ := partition_sides G lc two
  let A := activeVertices G
  let U := fullRows G
  let Q := U\A
  let tr := trace G M
  let X (i : Fin 6) : Side := (sector G (pair i)).image tr
  let rows (i : Fin 6) := (X i).val
  have val (i) : rows i=(sector G (pair i)).val.map tr :=
    image_val_of_injOn (inject_side G M sat lc two _)
  have eqSides (i j : Fin 6) (ij : opposite i=j) : exactSide (X i) (X j) := by
    have h := exact_sector G M sat cap lc sub two (pair i)
    rw [←cmp,ij] at h; exact h
  have split : A.val.map tr=(rows 0+rows 1)+(rows 2+rows 3)+(rows 4+rows 5) := by
    apply Multiset.ext.mpr; intro t
    simp only [Multiset.count_add,val,count_rows]
    have h := dist (fun x => if t=tr x then 1 else 0)
    rw [six_sum] at h; exact h.trans (by omega)
  have au : A⊆U := filter_subset _ _
  have total : A.val.map tr+Q.val.map tr=U.val.map tr := by
    apply Multiset.ext.mpr; intro t
    simp only [Multiset.count_add,count_rows]
    exact (Nat.add_comm ..).trans (sum_sdiff au)
  have qwt : ∀ t∈Q.val.map tr,weight t=6 := by
    intro t tm; obtain ⟨x,xm,rfl⟩ := Multiset.mem_map.mp tm
    obtain ⟨xu,xa⟩ := mem_sdiff.mp xm
    have z : inside G x=0 := Nat.eq_zero_of_not_pos (fun pos => xa (mem_filter.mpr ⟨xu,pos⟩))
    have h := full_degree G M cap sub two _ xu
    rwa [z,Nat.add_zero] at h
  have non := active_nonempty G M cap sub two uc (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad).le
  have ac : 0<A.card := card_pos.mpr non
  have nz : (rows 0+rows 1)+(rows 2+rows 3)+(rows 4+rows 5)≠0 := by
    rw [←split]; intro z
    have h := congrArg Multiset.card z
    simp only [Multiset.card_map,Multiset.card_zero,card_val] at h; omega
  have seven : ((rows 0+rows 1)+(rows 2+rows 3)+(rows 4+rows 5)+Q.val.map tr).card=7 := by
    rw [←split,total,Multiset.card_map,card_val]; exact uc
  have size := seven
  simp only [Multiset.card_add] at size
  have b01 := FiveCatalogue16.block_mem (X 0) (X 1) (by change (rows 0).card+(rows 1).card≤7; omega)
    (eqSides 0 1 rfl) (eqSides 1 0 rfl)
  have b23 := FiveCatalogue16.block_mem (X 2) (X 3) (by change (rows 2).card+(rows 3).card≤7; omega)
    (eqSides 2 3 rfl) (eqSides 3 2 rfl)
  have b45 := FiveCatalogue16.block_mem (X 4) (X 5) (by change (rows 4).card+(rows 5).card≤7; omega)
    (eqSides 4 5 rfl) (eqSides 5 4 rfl)
  change U.val.map tr∈catalogue
  rw [←total,split]
  exact FiveCatalogue16.gather (rows 0+rows 1) (rows 2+rows 3) (rows 4+rows 5) (Q.val.map tr) b01.1 b23.1 b45.1 b01.2 b23.2 b45.2 nz seven qwt

#print axioms catalogue_of_obstruction_85
end Erdos23AdjacentNine.FiveCatalogueGraph16
