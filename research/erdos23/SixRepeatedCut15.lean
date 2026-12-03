import SevenWithLeaf15
import FiveCycleSeven15
import SevenResidual15
import SevenPairBudget15
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SixRepeatedCut15
open RepeatedLayout15 (repeated)
open SixClasses15
open private N S from Deficit85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The seventeen-edge cut holds throughout the fifteen-neighbourhood case with
six repeated neighbourhoods, without fixing any transversal or its edge set. -/
theorem six_repeated_cut_85 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (N G)).card=15) (p : V) (dp : G.degree p=5)
    (six : ((repeated G).image (N G)).card=6) : ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let K : Case G p := ⟨sat,order,mass,cap,types,dp,six,bad⟩
  obtain ⟨R,sub,cover,inj⟩ := SixQuotientCycle15.transversal G (repeated G)
  obtain ⟨k,f,either,allv,shape⟩ := SevenResidual15.remaining_shapes G K R sub cover inj
  have near (i : SixTraceLabels15.Label) : f i∈repeated G := sub (allv ▸ mem_map.mpr ⟨i,mem_univ _,rfl⟩)
  have covers (x : V) (hx : x∈repeated G) : ∃ i,N G x=N G (f i) := by
    obtain ⟨v,vr,e⟩ := mem_image.mp (cover ▸ mem_image_of_mem (N G) hx : N G x∈R.image (N G))
    obtain ⟨i,_,rfl⟩ := mem_map.mp (allv.symm ▸ vr : v∈univ.map f)
    exact ⟨i,e.symm⟩
  have cert : Nonempty (SevenShapeCut15.Checked k) := by
    rcases either with rfl|rfl
    · exact SevenWithLeaf15.checked_shape
    · exact FiveCycleSeven15.checked_shape
  exact bad (SevenShapeCut15.shape_cut_85 G cert.some sat order mass cap types p dp six f near covers shape)

/-- With fifteen distinct open neighbourhoods a counterexample must contain
seven doubletons and no tripletons. -/
theorem seven_doubletons {p : V} (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (N G)).card=15) (dp : G.degree p=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    ((repeated G).image (N G)).card=7 ∧ (TripleProfileFrontier85.tripleTypes G).card=0 := by
  have large : 14≤(univ.image (N G)).card := by omega
  obtain ⟨_,six|seven⟩|small := TripleProfileFrontier85.remaining_counts_85 G sat order mass cap large p dp bad
  · exact False.elim (bad (six_repeated_cut_85 G sat order mass cap types p dp six.1))
  · exact seven
  · have wrong : (univ.image (N G)).card=14 := small.1; omega

/-- For fifteen types, choose one vertex in each repeated class. Every such
choice leaves just two possibilities for the two induced edge counts. -/
theorem fifteen_frontier {p : V} (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (N G)).card=15) (dp : G.degree p=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (R : Finset V)
    (cover : R.image (N G)=(repeated G).image (N G)) (inj : Set.InjOn (N G) (↑R)) :
    R.card=7 ∧ ((FiveTotals16.edgesOn G R=9 ∧ FiveTotals16.edgesOn G (S G)=9) ∨
      (FiveTotals16.edgesOn G R=10 ∧ FiveTotals16.edgesOn G (S G)=13)) := by
  have seven := (seven_doubletons G sat order mass cap types dp bad).1
  have count : R.card=7 := (card_image_of_injOn inj).symm.trans ((congrArg card cover).trans seven)
  exact ⟨count,SevenPairBudget15.pair_budget G sat order mass cap types dp bad seven R cover inj⟩

#print axioms six_repeated_cut_85
#print axioms seven_doubletons
#print axioms fifteen_frontier
end Erdos23AdjacentNine.SixRepeatedCut15
