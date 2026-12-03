import SixCycleCertificate15
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.HexagonCut15
open SixClasses15 SixTraceLabels15 SixCycleCertificate15
open RepeatedLayout15 (repeated)
open TwinRegion85 (twins)
open private N from Deficit85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The starting label is arbitrary. Rotate the hexagon to put its unique
triple neighbourhood first, then use the weighted singleton trace bound. -/
theorem hexagon_cut_85 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (N G)).card=15) (p : V) (dp : G.degree p=5)
    (six : ((repeated G).image (N G)).card=6) (g : Label → V)
    (near : ∀ i,g i∈repeated G) (cover : ∀ x∈repeated G,∃ i,N G x=N G (g i))
    (shape : ∀ i j,G.Adj (g i) (g j) ↔ linked i j) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let K : Case G p := ⟨sat,order,mass,cap,types,dp,six,bad⟩
  obtain ⟨a,ar,ta⟩ := PairTransversal15.triple_exists G K
  obtain ⟨k,ak⟩ := cover a ar
  let f (i : Label) := g (k+i)
  have fshape (i j) : G.Adj (f i) (f j) ↔ linked i j := (shape _ _).trans (rotate k i j)
  have fc (x) (xr : x∈repeated G) : ∃ i,N G x=N G (f i) := by
    obtain ⟨i,hi⟩ := cover x xr
    obtain ⟨j,hj⟩ := covered k i
    exact ⟨j,by simpa only [f,hj] using hi⟩
  have fi : Function.Injective (fun i => N G (f i)) := by
    intro i j eq
    change N G (f i)=N G (f j) at eq
    apply distinct_rows i j
    intro t
    rw [←fshape,←fshape,←G.mem_neighborFinset,←G.mem_neighborFinset]
    change f t∈N G (f i) ↔ f t∈N G (f j)
    rw [eq]
  have big : (twins G (f 0)).card=3 := by simpa only [twins,f,add_zero,ak] using ta
  obtain ⟨M,rep⟩ := label_rows G K f (fun i => near _) fc fi big
  have rows (i) : trace G M (M.rep i)=neighbours i := by
    ext j; rw [seen,rep]; simpa [neighbours] using fshape i j
  obtain ⟨z,v,t⟩ := totals
  exact SixTraceBound15.certificate G K M neighbours rows side pick coefficients 6 row_bound (by rw [z,v,t])

#print axioms hexagon_cut_85
end Erdos23AdjacentNine.HexagonCut15
