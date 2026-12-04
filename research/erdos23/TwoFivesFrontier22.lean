import FivePairOverlap22
import ExteriorSpectrum22

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.TwoFivesFrontier22
open FiveTotals16 (edgesOn)
open TripleExteriorFrame85 (exterior)
open TwinRegion85 (twins)
open ExteriorBalance22 (high shortfall)
open private mask Independent neighbor_independent from AdjacentNine
open private N from Deficit85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Two nonadjacent degree-five vertices, both globally full, are the
only high exterior vertices which can remain. Their neighbourhoods
overlap in at least three vertices. -/
theorem remaining (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (many : 14≤(univ.image (N G)).card) (a : V) (deg : G.degree a=8)
    (three : (twins G a).card=3) (m : edgesOn G (exterior G a)=22)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let B := exterior G a
    let d := fun x => (mask G B x).card
    (∀ x∈B,2≤d x ∧ d x≤5) ∧
    ((B.filter fun x => d x=3).card+2*(B.filter fun x => d x=2).card=2) ∧
    ∃ p∈B,∃ q∈B,p≠q ∧ ¬G.Adj p q ∧ (B.filter fun x => d x=5)={p,q} ∧
      G.degree p=8 ∧ G.degree q=8 ∧ 3≤(mask G B p∩mask G B q).card := by
  classical
  let A := N G a
  let B := exterior G a
  let d := fun x => (mask G B x).card
  let n := fun k => (B.filter fun x => d x=k).card
  have F := TripleExteriorFrame85.frame G sat.prop order mass a deg three
  have ia : Independent G A := fun i hi j hj => neighbor_independent G sat.prop a i j hi hj
  have dom : SingleContact23.Dominates G A B := fun _ h _ k o => ExteriorTypes85.dominates G sat h k o
  obtain ⟨ind,pos,small⟩ := AdjacentHighCut22.remaining G sat order mass cap many a deg three m bad
  have ⟨bounds,lo,hi⟩ := ExteriorSpectrum22.counts G B F.sizeB m small
  change n 3+2*n 2=shortfall G B at lo
  change n 5+2*n 6=shortfall G B at hi
  change 1≤shortfall G B at pos
  change shortfall G B≤2 at small
  have nosix {x} (xb : x∈B) : d x≠6 := by
    intro six
    obtain ⟨c,h⟩ := SixNeighbours22.cut G sat.prop F cap ia dom m small xb six
    exact bad ⟨c,by omega⟩
  have zero : n 6=0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr (fun x h =>
    nosix (mem_filter.mp h).1 (mem_filter.mp h).2))
  have sf : shortfall G B=2 := by
    by_contra no
    obtain ⟨v,vm⟩ := card_pos.mp (show 0<(B.filter fun x => d x=5).card by change 0<n 5; omega)
    obtain ⟨vb,dv⟩ := mem_filter.mp vm
    let X := mask G B v
    have ix : Independent G X := fun i h j k => neighbor_independent G sat.prop v i j (mem_inter.mp h).1 (mem_inter.mp k).1
    have un : ∀ x∈X,d x≤4 := by
      intro x xm
      by_contra! large
      exact ind v (mem_filter.mpr ⟨vb,dv.ge⟩) x (mem_filter.mpr ⟨(mem_inter.mp xm).2,large⟩)
        ((G.mem_neighborFinset _ _).mp (mem_inter.mp xm).1)
    exact bad (ShortfallOneCut22.cut G sat order mass cap many a deg three m (show shortfall G B≤1 by omega) X inter_subset_right dv ix un)
  have two : (B.filter fun x => d x=5).card=2 := by change n 5=2; omega
  obtain ⟨p,q,ne,only⟩ := card_eq_two.mp two
  have pm := mem_filter.mp (only.symm ▸ mem_insert_self p {q} : p∈B.filter fun x => d x=5)
  have qm := mem_filter.mp (only.symm ▸ mem_insert_of_mem (mem_singleton_self q) : q∈B.filter fun x => d x=5)
  have non := ind p (mem_filter.mpr ⟨pm.1,pm.2.ge⟩) q (mem_filter.mpr ⟨qm.1,qm.2.ge⟩)
  have ⟨gp,gq⟩ := FivePairOverlap22.full G F cap m pm.1 qm.1 ne non pm.2 qm.2 bad
  have floor := (FourteenCut85.remaining_degrees_85 G sat order mass cap many bad).1
  have common := FivePairOverlap22.three G sat.prop F cap floor m pm.1 qm.1 ne non pm.2 qm.2 bad
  refine ⟨?_,lo.trans sf,p,pm.1,q,qm.1,ne,non,only,gp,gq,common⟩
  intro x xb
  have h := bounds x xb
  change 2≤d x ∧ d x≤6 at h
  exact ⟨h.1,show d x≤5 by have := nosix xb; omega⟩

#print axioms remaining
end Erdos23AdjacentNine.TwoFivesFrontier22
