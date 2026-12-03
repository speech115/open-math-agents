import FiveCanonical16

/-! Normalize the larger active block. The other block is empty or has
order three, so its labelled trace multiset is one of six choices. -/
open Finset SimpleGraph
namespace Erdos23AdjacentNine.FiveReduced16
open FiveBlock16 (Label Trace weight)
open FiveCatalogue16 (Bag blocks catalogue)
open FiveCanonical16 (forms three)
open FiveCatalogueOrbit16 (renamed test)
open private perm fixes relabel bag_relabel from FiveCatalogueOrbit16
open private active isolated isoTrace iso_iff isolated_mem from FiveCatalogue16
open FourCatalog16 (allOn)
open private allOn_iff from FourCatalog16
open SixteenExchange (uniques fullRows)
open FiveLowModel16 (Labels trace)

def reduced (a b : Bag) := !decide (a.card+b.card≤7) ||
  allOn (isolated (7-(a.card+b.card))) (fun q => test (a+b+q))
def table := allOn forms (fun a => allOn (insert 0 three) (reduced a))

private theorem cards : ∀ a∈forms,3≤a.card := by
  have h : allOn forms (fun b => decide (3≤b.card))=true := by decide +kernel
  exact fun a m => of_decide_eq_true (allOn_iff.mp h a m)
private theorem small_closed : ∀ i j k,allOn three (fun a => decide (renamed (perm i j k) a∈three))=true := by
  intro i; fin_cases i <;> decide +kernel

private theorem card_rename (e : Equiv.Perm Label) (a : Bag) : (renamed e a).card=a.card :=
  Multiset.card_map _ _

attribute [local irreducible] FiveCanonical16.normalizeBlocks blocks catalogue active forms three table

private theorem lower (normal : FiveCanonical16.normalizeBlocks=true) (a : Bag) (am : a∈blocks) (nonzero : a≠0) : 3≤a.card := by
  obtain ⟨⟨i,j,k,h⟩,_⟩ := (FiveCanonical16.block_forms normal a am).resolve_left nonzero
  rw [←card_rename (perm i j k) a]; exact cards _ h

private theorem iso_members (n : ℕ) (q : Bag) (qm : q∈isolated n) : q.card=n ∧ ∀ t∈q,weight t=6 := by
  induction n generalizing q with
  | zero =>
    have z : q=0 := mem_singleton.mp qm
    subst q; simp
  | succ n ih =>
    obtain ⟨b,bm,qm⟩ := mem_biUnion.mp qm
    obtain ⟨t,tm,rfl⟩ := mem_image.mp qm
    obtain ⟨bc,wt⟩ := ih b bm
    refine ⟨by simp [bc],?_⟩
    intro u um
    rcases Multiset.mem_cons.mp um with rfl|ub
    · exact (iso_iff _).mpr tm
    · exact wt _ ub

private theorem weight_rename (e : Equiv.Perm Label) (zero : e 0=0) (t : Trace) :
    weight (t.map e.toEmbedding)=weight t := by
  have same : 0∈t.map e.toEmbedding ↔ 0∈t := by
    nth_rw 1 [←zero]; exact mem_map' e.toEmbedding
  simp only [weight,card_map,same]

private theorem normalized (normal : FiveCanonical16.normalizeBlocks=true) (checked : table=true) (a b q : Bag)
    (am : a∈blocks) (bm : b∈blocks) (nz : a+b≠0) (ordered : b.card≤a.card)
    (room : a.card+b.card≤7) (qm : q∈isolated (7-(a.card+b.card))) :
    ∃ i j k,test (renamed (perm i j k) (a+b+q))=true := by
  have nonzero : a≠0 := by
    rintro rfl
    have z := Multiset.card_eq_zero.mp (show b.card=0 by simpa using ordered)
    exact nz (by simp [z])
  obtain ⟨⟨i,j,k,h⟩,_⟩ := (FiveCanonical16.block_forms normal a am).resolve_left nonzero
  let e := perm i j k
  have small : renamed e b∈insert 0 three := by
    by_cases zero : b=0
    · simp [zero,renamed]
    · have lo := lower normal b bm zero
      have eq : b.card=3 := by omega
      have mem := ((FiveCanonical16.block_forms normal b bm).resolve_left zero).2 eq
      exact mem_insert_of_mem (of_decide_eq_true (allOn_iff.mp (small_closed i j k) b mem))
  rw [table] at checked
  have entry := allOn_iff.mp (allOn_iff.mp checked _ h) _ small
  change reduced (renamed e a) (renamed e b)=true at entry
  simp only [reduced,card_rename,room,decide_true,Bool.not_true,Bool.false_or] at entry
  obtain ⟨qc,wt⟩ := iso_members _ q qm
  have qmem : renamed e q∈isolated (7-(a.card+b.card)) := by
    rw [←qc,←card_rename e q]
    apply isolated_mem; intro t tm
    obtain ⟨u,um,rfl⟩ := Multiset.mem_map.mp tm
    rw [weight_rename e (fixes i j k) u]; exact wt u um
  exact ⟨i,j,k,by simpa only [renamed,Multiset.map_add] using allOn_iff.mp entry _ qmem⟩

private theorem normalized_catalogue (normal : FiveCanonical16.normalizeBlocks=true) (checked : table=true) (d : Bag) (dm : d∈catalogue) :
    ∃ i j k,test (renamed (perm i j k) d)=true := by
  rw [catalogue] at dm
  obtain ⟨u,um,dm⟩ := mem_biUnion.mp dm
  obtain ⟨q,qm,rfl⟩ := mem_image.mp dm
  rw [active] at um
  obtain ⟨nz,um⟩ := mem_erase.mp um
  obtain ⟨a,am,um⟩ := mem_biUnion.mp um
  obtain ⟨b,bm,rfl⟩ := mem_image.mp um
  obtain ⟨bm,room⟩ := mem_filter.mp bm
  rw [Multiset.card_add] at qm
  rcases le_total b.card a.card with ba|ab
  · exact normalized normal checked a b q am bm nz ba room qm
  · rw [add_comm a b]; exact normalized normal checked b a q bm am (by rwa [add_comm]) ab (by omega) (by rwa [Nat.add_comm])

open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- A test on twelve possible larger blocks suffices for the five-class cut. -/
theorem cut_of_reduced_table_85 (normal : FiveCanonical16.normalizeBlocks=true) (checked : table=true)
    (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (fun v => G.neighborFinset v)).card=16)
    (p : V) (dp : G.degree p=5) (jc : (((uniques G)ᶜ).image (fun v => G.neighborFinset v)).card=5) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  by_contra bad
  obtain ⟨M⟩ := FiveLowModel16.five_labels_85 G sat.prop order mass cap types jc bad
  have member := FiveCatalogueGraph16.catalogue_of_obstruction_85 G sat order mass cap types p dp jc bad M
  obtain ⟨i,j,k,ok⟩ := normalized_catalogue normal checked _ member
  let e := perm i j k
  let R := relabel G M e (fixes i j k)
  rw [←bag_relabel G M e (fixes i j k)] at ok
  have viable := FiveCatalogueFilter16.viable_of_obstruction_85 G sat order mass cap types p dp jc bad R
  change test ((fullRows G).val.map (trace G R))=true at ok
  simp only [test,viable,Bool.not_true,Bool.false_or] at ok
  exact bad (FiveCatalogueOrbit16.orbit_cut_85 G sat order mass cap types p dp jc R ok)

#print axioms cut_of_reduced_table_85
end Erdos23AdjacentNine.FiveReduced16
