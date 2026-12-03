import TraceColourParts15
import TraceBags15
import PentagonTraceCodes15
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.TraceTableLift15
open SixTraceLabels15 SixTraceColour15 SixTraceBound15 SixClasses15 PentagonTraceCodes15
open private S from Deficit85
open private neighbor_independent mono from AdjacentNine
def tableCost (r : Label → Trace) (b : Label) (L : List ℕ) (C : Palette) :=
  coreLoss r (side b C.1) + 2*tally L (spoke b C) + tally L (fun v => tally L (overlapCost C v))

variable {V : Type*} [Fintype V] (G : SimpleGraph V) (M : Labels G)

/-- Count only pairs of singletons whose traces are disjoint.
A shared representative would form a triangle with an edge between them. -/
theorem lift_table (b : Label) (r : Label → Trace) (A : List ℕ) (limit : ℕ)
    (triangleFree : G.CliqueFree 3) (nine : (S G).card=9)
    (rows : ∀ i,trace G M (M.rep i)=r i)
    (totalWeights : (∑ x∈S G,weight (digit b) (trace G M x))=columns r (digit b))
    (sorted : A.Pairwise (·≥·)) (valid : ∀ t,quiet r t → code b t∈A)
    (disjointCodes : ∀ n∈A,∀ m∈A,Disjoint (decode b n) (decode b m) → n &&& m=0)
    (table : ∀ L∈TraceBags15.bags 9 A (columns r (digit b)),∃ C,tableCost r b L C≤limit) :
    ∃ c : V → Bool,lossOn G univ c≤limit := by
  classical
  let get x := code b (trace G M x)
  have tag (x) : get x ∈ A := by
    apply valid
    intro i im j jm edge
    rw [←rows i] at edge
    exact neighbor_independent G triangleFree x _ _ ((G.mem_neighborFinset _ _).mpr ((seen G M x i).mp im))
      ((G.mem_neighborFinset _ _).mpr ((seen G M x j).mp jm)) ((seen G M _ _).mp edge)
  let B := (S G).val.map get
  have num : B.card=9 := by
    change ((S G).val.map get).card=9
    rw [Multiset.card_map,←Finset.card_def]
    exact nine
  have total : B.sum=columns r (digit b) := totalWeights
  have sub (x) (xm : x∈B) : x∈A := by
    obtain ⟨y,_,rfl⟩ := Multiset.mem_map.mp xm
    exact tag y
  obtain ⟨L,lm,eq⟩ := TraceBags15.complete _ _ _ B sorted num total sub
  obtain ⟨C,budget⟩ := table L lm
  have listSum (f : ℕ → ℕ) : tally L f = ∑ x∈S G,f (get x) := by
    change (((L : Multiset ℕ).map f).sum)=_
    rw [eq]; simp only [B,Multiset.map_map]; rfl
  obtain ⟨c,cs,joined⟩ := TraceColourParts15.parts G M (side b C.1) (fun t => pick C (code b t))
  simp only [rows] at joined
  have sp : tally L (spoke b C)=∑ x∈S G,pay (side b C.1) (pick C (get x)) (trace G M x) := by
    rw [listSum]
    apply sum_congr rfl; intro x _
    simp only [spoke,get,inverse]
  have upper : lossOn G (S G) c ≤ tally L (fun v => tally L (overlapCost C v)) := by
    rw [listSum]
    apply sum_le_sum; intro x xm
    rw [listSum]; apply sum_le_sum; intro y ym
    by_cases h : G.Adj x y ∧ c x=c y
    · have d : Disjoint (trace G M x) (trace G M y) := by
        apply Finset.disjoint_left.mpr; intro i ix iy
        exact neighbor_independent G triangleFree (M.rep i) _ _
          ((G.mem_neighborFinset _ _).mpr ((seen G M x i).mp ix).symm)
          ((G.mem_neighborFinset _ _).mpr ((seen G M y i).mp iy).symm) h.1
      have zero : get x &&& get y=0 := disjointCodes _ (tag x) _ (tag y) (by simpa only [get,inverse] using d)
      have same : pick C (get x)=pick C (get y) := (cs x xm).symm.trans (h.2.trans (cs y ym))
      simp [mono,h,overlapCost,zero,same]
    · simp [mono,h]
  change lossOn G univ c=coreLoss r (side b C.1)+lossOn G (S G) c+
    2*∑ x∈S G,pay (side b C.1) (pick C (get x)) (trace G M x) at joined
  unfold tableCost at budget
  rw [sp] at budget
  exact ⟨c,by omega⟩

#print axioms lift_table
end Erdos23AdjacentNine.TraceTableLift15
