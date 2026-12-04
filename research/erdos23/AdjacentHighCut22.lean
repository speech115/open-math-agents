import OneTwoCut22

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.AdjacentHighCut22
open FiveTotals16 (edgesOn)
open TripleExteriorFrame85 (exterior)
open TwinRegion85 (twins)
open ExteriorBalance22 (high shortfall)
open private mask Independent from AdjacentNine
open private N from Deficit85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- A counterexample with 22 exterior edges has independent high
exterior vertices and total shortfall one or two. -/
theorem remaining (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (many : 14≤(univ.image (N G)).card) (a : V) (deg : G.degree a=8)
    (three : (twins G a).card=3) (m : edgesOn G (exterior G a)=22)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let B := exterior G a
    Independent G (high G B) ∧ 1≤shortfall G B ∧ shortfall G B≤2 := by
  rcases ShoreFrontier22.remaining G sat order mass cap many a deg three m bad with done|layout
  · exact done
  obtain ⟨s,sb,t,tb,st,z,L,options⟩ := layout
  have tx : t∈mask G (exterior G a) s := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr st,tb⟩
  have sy : s∈mask G (exterior G a) t := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr st.symm,sb⟩
  rcases options with ⟨u,v⟩|⟨u,v,_⟩
  · exact (bad (OneTwoCut22.cut G sat order mass cap many a deg three m L sy tx rfl rfl u v)).elim
  · exact (bad (TwoThreeCut22.cut G sat order mass cap many a deg three m L sy rfl rfl u v)).elim

#print axioms remaining
end Erdos23AdjacentNine.AdjacentHighCut22
