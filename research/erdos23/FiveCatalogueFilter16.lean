import FiveCatalogueGraph16

/-! A finite test using only the labelled trace multiset. Candidate edges
join classes that never occur in the same trace. -/
open Finset SimpleGraph
namespace Erdos23AdjacentNine.FiveCatalogueFilter16
open FiveBlock16 (Label Trace Side weight demand)
open FiveLowModel16 (Labels trace seen full_degree inside)
open FiveCatalogue16 (Bag catalogue)
open FiveQuotient16 (core core_pair classRow volume)
open SixteenExchange (uniques fullRows lows)
open LowPairs16 (lowPair)
open FourCatalog16 (allOn)
open private allOn_iff from FourCatalog16
open private neighbor_independent FiveHighParts.induced_volume from AdjacentNine

def possible (b : Bag) : Side :=
  ((univ : Trace).powersetCard 2).filter fun e => ∀ t∈b.toFinset,¬e⊆t

def hits (b : Bag) (j : Label) := (b.filter (fun t => j∈t)).card
def load (b : Bag) (C : Side) (j : Label) := hits b j+weight (classRow C j)

def valid (b : Bag) (C : Side) : Bool :=
  decide (34+(b.map demand).sum≤volume C) &&
  allOn univ (fun j => decide (load b C j≤8)) &&
  allOn b.toFinset (fun t => allOn t fun j =>
    decide (b.count t≤Nat.choose (4-(8-load b C j)) 2))

def viable (b : Bag) := !allOn (possible b).powerset (fun C => !valid b C)

open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The actual graph on representatives certifies all three numerical
tests for its singleton multiset. -/
theorem viable_of_obstruction_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (fun v => G.neighborFinset v)).card=16)
    (p : V) (dp : G.degree p=5) (jc : (((uniques G)ᶜ).image (fun v => G.neighborFinset v)).card=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (M : Labels G) :
    viable ((fullRows G).val.map (trace G M))=true := by
  classical
  let U := fullRows G
  let b := U.val.map (trace G M)
  let C := core G M
  obtain ⟨lc,sub,_,_⟩ := ContactBudget85.low_contact_budget_85 G sat order mass cap
    (show 14≤(univ.image (fun i => G.neighborFinset i)).card by omega) p dp bad
  obtain ⟨_,_,two⟩ := FiveAssigned16.five_classes_two_contacts_85 G sat order mass cap types p dp jc bad
  have cp : C⊆possible b := by
    intro F fm
    obtain ⟨e,em,rfl⟩ := mem_image.mp fm
    induction e using Sym2.ind with
    | h i j =>
      have adj : G.Adj (M.rep i) (M.rep j) := (G.comap M.rep).mem_edgeFinset.mp em
      rw [Sym2.toFinset_mk_eq]
      apply mem_filter.mpr
      refine ⟨mem_powersetCard.mpr ⟨subset_univ _,card_pair (fun eq => adj.ne (congrArg M.rep eq))⟩,?_⟩
      intro t tm fit
      obtain ⟨x,_,rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp tm : t∈b)
      exact neighbor_independent G sat.prop x _ _ ((seen G M x i).mp (fit (mem_insert_self ..)))
        ((seen G M x j).mp (fit (mem_insert_of_mem (mem_singleton_self _)))) adj
  have reads (j) : hits b j=(U.filter fun x => j∈trace G M x).card := by
    unfold hits b; rw [Multiset.filter_map,Multiset.card_map]; rfl
  have rep (j) : (lowPair G (M.rep j)).card+load b C j=8 := by
    have d := FiveQuotient16.representative_degree G M sub j
    have eight : G.degree (M.rep j)=8 := by
      have le := cap (M.rep j); by_contra off
      exact mem_compl.mp (M.repeated j) (sub (mem_filter.mpr ⟨mem_univ _,by omega⟩))
    rw [eight] at d; unfold load; rw [reads]; exact (Nat.add_assoc ..).symm.trans d
  have energy : (b.map demand).sum=2*(G.induce (U : Set V)).edgeFinset.card := by
    have d := FiveHighParts.induced_volume G U
    change (∑ x∈U,inside G x)=_ at d
    unfold b; rw [Multiset.map_map]
    change (∑ x∈U,demand (trace G M x))=_
    rw [←d]; apply sum_congr rfl
    intro x xu
    have h := full_degree G M cap sub two x xu; unfold demand; omega
  have vol := FiveQuotient16.core_volume G M
  have balance := (FiveTotals16.five_edge_balance_85 G sat order mass cap types p dp jc bad).1
  have hvol : 34+(b.map demand).sum≤volume C := by
    change volume C=2*_ at vol
    change _=17+_+(G.induce (U : Set V)).edgeFinset.card at balance
    omega
  have validC : valid b C=true := by
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨⟨hvol,allOn_iff.mpr (fun j _ => decide_eq_true (by have h := rep j; omega))⟩,?_⟩
    apply allOn_iff.mpr; intro t _
    apply allOn_iff.mpr; intro j jt; apply decide_eq_true
    have h := FiveTotals16.trace_capacity G M sat lc two t j jt
    have left : b.count t=(U.filter fun x => trace G M x=t).card := by
      unfold b; rw [Multiset.count_map]
      change (U.filter fun x => t=trace G M x).card=_
      exact congrArg card (filter_congr (fun _ _ => eq_comm))
    have d := rep j
    rwa [left,show 8-load b C j=(lowPair G (M.rep j)).card by omega]
  change (!allOn (possible b).powerset (fun S => !valid b S))=true
  simp only [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro h
  have no := allOn_iff.mp h C (mem_powerset.mpr cp)
  simp [validC] at no

#print axioms viable_of_obstruction_85
end Erdos23AdjacentNine.FiveCatalogueFilter16
