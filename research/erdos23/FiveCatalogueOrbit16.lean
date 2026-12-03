import FiveCatalogueFilter16

/-! Relabel the four pair classes while fixing the triple. The remaining
finite test refers only to the multiset of traces and finite label graphs. -/
open Finset SimpleGraph
namespace Erdos23AdjacentNine.FiveCatalogueOrbit16
open FiveBlock16 (Trace Label)
open FiveCatalogue16 (Bag catalogue)
open FiveLowModel16 (Labels size trace)
open SixteenExchange (uniques fullRows)
open FourCatalog16 (allOn)
open private allOn_iff from FourCatalog16

private def perm (a : Fin 4) (b : Fin 3) (c : Fin 2) : Equiv.Perm Label :=
  ((Equiv.swap 4 (Fin.ofNat 5 (1+a.val))).trans
    (Equiv.swap 3 (Fin.ofNat 5 (1+b.val)))).trans (Equiv.swap 2 (Fin.ofNat 5 (1+c.val)))
private theorem fixes : ∀ a b c,perm a b c 0=0 := by decide +kernel

def renamed (e : Equiv.Perm Label) (b : Bag) := b.map (fun t => t.map e.toEmbedding)

private def recognized (b : Bag) := b=univ.val.map FiveCross16.rowTrace ∨ b=univ.val.map FiveIndependent16.secondTrace
private instance (b : Bag) : Decidable (recognized b) := by unfold recognized; infer_instance

def orbit (b : Bag) := decide (∃ a b' c,recognized (renamed (perm a b' c) b))
def test (b : Bag) := !FiveCatalogueFilter16.viable b || orbit b
def table := allOn catalogue test

open scoped Classical
attribute [local irreducible] catalogue
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private noncomputable def relabel (M : Labels G) (e : Equiv.Perm Label) (zero : e 0=0) : Labels G where
  label x := e (M.label x)
  rep j := M.rep (e.symm j)
  repeated j := M.repeated _
  section_eq j := by rw [M.section_eq,e.apply_symm_apply]
  same_row v vp := by rw [e.symm_apply_apply]; exact M.same_row v vp
  count j := by
    have eq : ((uniques G)ᶜ.filter fun x => e (M.label x)=j)=
        ((uniques G)ᶜ.filter fun x => M.label x=e.symm j) :=
      filter_congr (fun _ _ => e.eq_symm_apply.symm)
    rw [eq,M.count]
    have z : e.symm j=0 ↔ j=0 := by rw [e.symm_apply_eq,zero]
    simp only [size,z]

private theorem bag_relabel (M : Labels G) (e : Equiv.Perm Label) (zero : e 0=0) :
    (fullRows G).val.map (trace G (relabel G M e zero))=
    renamed e ((fullRows G).val.map (trace G M)) := by
  unfold renamed; rw [Multiset.map_map]
  congr 1; funext x
  change (LowPairs16.repeatedRow G x).image (fun v => e (M.label v))=((LowPairs16.repeatedRow G x).image M.label).map e.toEmbedding
  rw [map_eq_image,image_image]; rfl

/-- Every viable catalogue entry in either orbit yields the required cut
independently of the original names of the four pair classes. -/
theorem orbit_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (fun v => G.neighborFinset v)).card=16)
    (p : V) (dp : G.degree p=5) (jc : (((uniques G)ᶜ).image (fun v => G.neighborFinset v)).card=5)
    (M : Labels G) (ok : orbit ((fullRows G).val.map (trace G M))=true) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  obtain ⟨a,b,c,h⟩ := of_decide_eq_true ok
  let e := perm a b c
  let R := relabel G M e (fixes a b c)
  change recognized (renamed e _) at h
  rw [←bag_relabel G M e (fixes a b c)] at h
  exact FiveTraceBags16.two_trace_multisets_cut_85 G sat order mass cap types p dp jc R h

/-- It suffices to certify a single closed Boolean for the whole
four-pair, one-triple branch. -/
theorem cut_of_table_85 (checked : table=true)
    (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (fun v => G.neighborFinset v)).card=16)
    (p : V) (dp : G.degree p=5) (jc : (((uniques G)ᶜ).image (fun v => G.neighborFinset v)).card=5) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  by_contra bad
  obtain ⟨M⟩ := FiveLowModel16.five_labels_85 G sat.prop order mass cap types jc bad
  have member := FiveCatalogueGraph16.catalogue_of_obstruction_85 G sat order mass cap types p dp jc bad M
  have viable := FiveCatalogueFilter16.viable_of_obstruction_85 G sat order mass cap types p dp jc bad M
  have ok := allOn_iff.mp checked _ member
  simp only [test,viable,Bool.not_true,Bool.false_or] at ok
  exact bad (orbit_cut_85 G sat order mass cap types p dp jc M ok)

#print axioms orbit_cut_85
#print axioms cut_of_table_85
end Erdos23AdjacentNine.FiveCatalogueOrbit16
