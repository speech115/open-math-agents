import TraceTableLift15
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.ActualTraceBag15
open SixTraceLabels15 SixTraceColour15 SixTraceBound15 SixClasses15 PentagonTraceCodes15
open private S from Deficit85
open private neighbor_independent mono from AdjacentNine
open TraceTableLift15 (tableCost)
variable {V : Type*} [Fintype V] (G : SimpleGraph V) (M : Labels G)
noncomputable def bag (b : Label) := (S G).val.map (fun x => code b (trace G M x))

theorem enumerate (b : Label) (r : Label → Trace) (A : List ℕ)
    (nine : (S G).card=9)
    (totalWeights : (∑ x∈S G,weight (digit b) (trace G M x))=columns r (digit b))
    (sorted : A.Pairwise (·≥·)) (valid : ∀ x∈S G,code b (trace G M x)∈A) :
    ∃ L∈TraceBags15.bags 9 A (columns r (digit b)),(L : Multiset ℕ)=bag G M b := by
  classical
  let get x := code b (trace G M x)
  let B := (S G).val.map get
  have num : B.card=9 := by
    change ((S G).val.map get).card=9
    rw [Multiset.card_map,←Finset.card_def]
    exact nine
  have total : B.sum=columns r (digit b) := totalWeights
  have sub (x) (xm : x∈B) : x∈A := by
    obtain ⟨y,ym,rfl⟩ := Multiset.mem_map.mp xm
    exact valid y ym
  exact TraceBags15.complete _ _ _ B sorted num total sub

theorem tally_eq (b : Label) (L : List ℕ) (eq : (L : Multiset ℕ)=bag G M b) (f : ℕ → ℕ) :
    tally L f=∑ x∈S G,f (code b (trace G M x)) := by
  change (((L : Multiset ℕ).map f).sum)=_
  rw [eq]; simp only [bag,Multiset.map_map]; rfl

theorem lift (b : Label) (r : Label → Trace) (triangleFree : G.CliqueFree 3)
    (rows : ∀ i,trace G M (M.rep i)=r i) (L : List ℕ) (eq : (L : Multiset ℕ)=bag G M b)
    (split : ∀ x∈S G,∀ y∈S G,Disjoint (trace G M x) (trace G M y) →
       code b (trace G M x) &&& code b (trace G M y)=0) (C : Palette) :
    ∃ c : V → Bool,lossOn G univ c≤tableCost r b L C := by
  classical
  let get x := code b (trace G M x)
  have listSum (f : ℕ → ℕ) : tally L f = ∑ x∈S G,f (get x) := by
    change (((L : Multiset ℕ).map f).sum)=_
    rw [eq]; simp only [bag,Multiset.map_map]; rfl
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
      have zero : get x &&& get y=0 := split x xm y ym d
      have same : pick C (get x)=pick C (get y) := (cs x xm).symm.trans (h.2.trans (cs y ym))
      simp [mono,h,overlapCost,zero,same]
    · simp [mono,h]
  change lossOn G univ c=coreLoss r (side b C.1)+lossOn G (S G) c+
    2*∑ x∈S G,pay (side b C.1) (pick C (get x)) (trace G M x) at joined
  refine ⟨c,?_⟩
  unfold tableCost
  rw [sp]; omega

#print axioms enumerate
#print axioms lift
end Erdos23AdjacentNine.ActualTraceBag15
