import BalancedShape
open Finset SimpleGraph
namespace Erdos23AdjacentNine
namespace ElevenBalanced
open private mask neighbor_independent from AdjacentNine
open private IsolatedStar.exclude_markers IsolatedStar.Census.width IsolatedStar.Census.kind from IsolatedStar
open private ResidualSupports.row_card from Support13
open IsolatedStar.Census
open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

-- In shape 0 vertices 4 and 1 have residual degrees four and three,
-- respectively. Vertex 7 is isolated. A row using both parts must
-- use just the endpoints of the single missing edge in the 3-by-4 core.
private theorem row_bound : ∀ S : Finset (Fin 8),(∀ i∈S,∀ j∈S,shape 0 i j=false) →
    S.card≤IsolatedStar.Census.width (IsolatedStar.Census.kind (decide (4∈S)) (decide (1∈S)) (decide (7∈S))) := by decide +kernel
private theorem no_isolated_model (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    ¬∃ e : Fin 8 ≃ ↥F,∀ i j,G.Adj (e i).1 (e j).1 ↔ shape 0 i j=true := by
  classical
  intro F ⟨e,rel⟩
  let v (i : Fin 8) := (e i).1
  let row (x : V) := univ.filter (fun i => G.Adj x (v i))
  have mem (x i) : i∈row x ↔ G.Adj x (v i) := by simp [row]
  have count (x) : (row x).card=(mask G F x).card := ResidualSupports.row_card G e x
  have degree (i) : (mask G F (v i)).card=(univ.filter (fun j => shape 0 i j)).card := by
    rw [←count]; exact congrArg card (filter_congr (s:=univ) (fun j _ => rel i j))
  have dp := (degree 4).trans (by decide : (univ.filter (fun j => shape 0 4 j)).card=4)
  have dq := (degree 1).trans (by decide : (univ.filter (fun j => shape 0 1 j)).card=3)
  have dz := (degree 7).trans (by decide : (univ.filter (fun j => shape 0 7 j)).card=0)
  have inj : Function.Injective v := fun _ _ h => e.injective (Subtype.ext h)
  apply IsolatedStar.exclude_markers G sat order mass cap uv du dv (v 7) (e 7).2 (card_eq_zero.mp dz)
    (v 4) (e 4).2 (v 1) (e 1).2 (fun h => (by decide : (4:Fin 8)≠7) (inj h))
    (fun h => (by decide : (1:Fin 8)≠7) (inj h)) ((rel 4 1).mpr (by decide)) dp dq
  intro x
  have w := row_bound (row x) (by
    intro i im j jm
    exact Bool.eq_false_iff.mpr (fun edge => neighbor_independent G sat.prop x _ _
      ((G.mem_neighborFinset _ _).mpr ((mem x i).mp im)) ((G.mem_neighborFinset _ _).mpr ((mem x j).mp jm)) ((rel ..).mpr edge)))
  simpa only [count,mem] using w

/-- For adjacent degree-seven roots in the 86-edge case, any eleven-edge
residual gives a global cut losing at most sixteen edges. -/
theorem adjacent_sevens_eleven_cut_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=11 → ∃ c : V → Bool,lossOn G univ c≤32 := by
  classical
  intro F size
  obtain ⟨P,sub,four,pf,qf⟩|cut := ElevenUnbalanced.adjacent_sevens_eleven_balanced_or_cut_86 G sat order mass cap uv du dv size
  · exact False.elim (no_isolated_model G sat order mass cap uv du dv
      (adjacent_sevens_eleven_balanced_shape_86 G sat order mass cap uv du dv size P sub four pf qf))
  · exact cut
#print axioms adjacent_sevens_eleven_cut_86
end ElevenBalanced
end Erdos23AdjacentNine
