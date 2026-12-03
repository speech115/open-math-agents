import PentagonLeafTable15
import PentagonLeafLift15
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.PentagonLeafCut15
open SixClasses15 SixTraceLabels15 PentagonTraceCodes15
open RepeatedLayout15 (repeated)
open TwinRegion85 (twins)
open private N from Deficit85
open private even_loss from Singleton85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- For the exact obstruction profile the table gives at most sixteen
monochromatic edges. The loss counts each edge in both orientations. -/
theorem profile_cut {p} (K : Case G p) (M : Labels G) (b : Label)
    (rows : ∀ i,trace G M (M.rep i)=row b i) : ∃ c : V → Bool,lossOn G univ c≤32 := by
  obtain ⟨c,h⟩ := PentagonLeafLift15.lift_table G K M b rows (PentagonLeafTable15.colour b)
  obtain ⟨k,hk⟩ := even_loss G c
  exact ⟨c,by omega⟩

/-- Number the pentagon cyclically by 0 through 4 and the pendant vertex by 5.
The triple class can occupy any vertex. -/
theorem pentagon_leaf_cut_85 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (N G)).card=15) (p : V) (dp : G.degree p=5)
    (six : ((repeated G).image (N G)).card=6) (g : Label → V)
    (near : ∀ i,g i∈repeated G) (cover : ∀ x∈repeated G,∃ i,N G x=N G (g i))
    (shape : ∀ i j,G.Adj (g i) (g j) ↔ baseEdge i j=true) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let K : Case G p := ⟨sat,order,mass,cap,types,dp,six,bad⟩
  obtain ⟨a,ar,ta⟩ := PairTransversal15.triple_exists G K
  obtain ⟨b,ab⟩ := cover a ar
  let f (i : Label) := g (swap b i)
  have fc (x) (xr : x∈repeated G) : ∃ i,N G x=N G (f i) := by
    obtain ⟨i,hi⟩ := cover x xr
    exact ⟨swap b i,by simpa only [f,involution] using hi⟩
  have gi : Function.Injective (fun i => N G (g i)) := by
    intro i j eq
    change N G (g i)=N G (g j) at eq
    apply distinct_rows i j
    intro k
    have same : (baseEdge i k=true ↔ baseEdge j k=true) := by
      rw [←shape,←shape,←G.mem_neighborFinset,←G.mem_neighborFinset]
      change g k∈N G (g i) ↔ g k∈N G (g j)
      rw [eq]
    cases e : baseEdge i k <;> cases d : baseEdge j k <;> simp_all
  have fi : Function.Injective (fun i => N G (f i)) := by
    intro i j h
    have eq : swap b i=swap b j := gi h
    simpa only [involution] using congrArg (swap b) eq
  have big : (twins G (f 0)).card=3 := by
    have fz : f 0=g b := by simp [f,swap]
    simpa only [fz,twins,ab] using ta
  obtain ⟨M,rep⟩ := label_rows G K f (fun i => near _) fc fi big
  have rows (i) : trace G M (M.rep i)=row b i := by
    ext j; rw [seen,rep]; simpa [f,row] using shape (swap b i) (swap b j)
  obtain ⟨c,h⟩ := profile_cut G K M b rows
  exact bad ⟨c,by omega⟩

#print axioms profile_cut
#print axioms pentagon_leaf_cut_85
end Erdos23AdjacentNine.PentagonLeafCut15
