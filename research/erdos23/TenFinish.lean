import TenSingleEdge
import TenBalancedPairs
import TenBalancedAtlas

open Finset SimpleGraph
namespace Erdos23AdjacentNine.TenFinish
open private TenFinish.classify from TenBalancedAtlas
open private TenFinish.pathIndex TenFinish.exclude_path from TenBalancedPaths
open private TenFinish.pairIndex TenFinish.exclude_pair from TenBalancedPairs
open private mask neighbor_independent from AdjacentNine
open private ResidualSupports.row_card from Support13
private theorem small_isolate : ∀ m : Fin 23,m.val<3 → ∃ i : Fin 8,∀ j,shape m i j=false := by decide
private theorem single_width : ∀ S : Finset (Fin 8),(∀ i∈S,∀ j∈S,shape 3 i j=false) →
    S.card≤4 := by decide +kernel
open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

-- In K(3,3) plus a disjoint edge, every independent row meets at most
-- one side of K(3,3) and one endpoint of the edge.
private theorem exclude_single (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=10 →
    ¬∃ e : Fin 8 ≃ ↥F,∀ i j,G.Adj (e i).1 (e j).1 ↔ shape 3 i j=true := by
  classical
  intro F size ⟨e,rel⟩
  let v (i : Fin 8) := (e i).1
  let row (x : V) := univ.filter (fun i => G.Adj x (v i))
  have mem (x i) : i∈row x ↔ G.Adj x (v i) := by simp [row]
  have count (x) : (row x).card=(mask G F x).card := ResidualSupports.row_card G e x
  have degree (i) : (mask G F (v i)).card=(univ.filter (fun j => shape 3 i j)).card := by
    rw [←count]; exact congrArg card (filter_congr (s:=univ) (fun j _ => rel i j))
  have dp := (degree 0).trans (by decide : (univ.filter (fun j => shape 3 0 j)).card=1)
  have dq := (degree 7).trans (by decide : (univ.filter (fun j => shape 3 7 j)).card=1)
  obtain ⟨x,_,lower⟩ := adjacent_sevens_ten_single_edge_wide_86 G sat order mass cap uv du dv size
    _ (e 0).2 _ (e 7).2 ((rel 0 7).mpr (by decide)) dp dq
  have upper := single_width (row x) (by
    intro i im j jm
    exact Bool.eq_false_iff.mpr (fun edge => neighbor_independent G sat.prop x _ _
      ((G.mem_neighborFinset _ _).mpr ((mem x i).mp im)) ((G.mem_neighborFinset _ _).mpr ((mem x j).mp jm)) ((rel ..).mpr edge)))
  rw [count] at upper
  change 5≤(mask G F x).card at lower
  omega

/-- If the eight common nonneighbours of two adjacent degree-seven roots span
ten edges, deleting at most seventeen edges makes the whole graph bipartite. -/
theorem adjacent_sevens_ten_cut_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=10 → ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro F size
  by_contra bad
  obtain ⟨P,sub,four,_,ip,iq⟩ := TenUnbalanced.adjacent_sevens_ten_obstruction_balanced_86 G sat order mass cap uv du dv size bad
  obtain ⟨m,e,adj⟩ := TenFinish.classify G sat order cap uv du dv size P sub four ip iq
  by_cases small : m.val<3
  · obtain ⟨i,off⟩ := small_isolate m small
    apply bad (TenUnbalanced.adjacent_sevens_ten_isolate_cut_86 G sat order mass cap uv du dv size (e i).1 (e i).2 ?_)
    intro y yf xy
    obtain ⟨j,jy⟩ := e.surjective ⟨y,yf⟩
    exact Bool.noConfusion ((off j).symm.trans ((adj i j).mp ((congrArg Subtype.val jy).symm ▸ xy)))
  by_cases single : m=3
  · subst m
    exact exclude_single G sat order mass cap uv du dv size ⟨e,adj⟩
  by_cases path : m.val<7
  · let k : Fin 3 := ⟨m.val-4,by omega⟩
    have gt : m.val≠3 := fun h => single (Fin.ext h)
    have eq : TenFinish.pathIndex k=m := by apply Fin.ext; dsimp [TenFinish.pathIndex,k]; omega
    exact TenFinish.exclude_path G sat order mass cap uv du dv size k ⟨e,eq.symm ▸ adj⟩
  · let k : Fin 16 := ⟨m.val-7,by omega⟩
    have eq : TenFinish.pairIndex k=m := by apply Fin.ext; dsimp [TenFinish.pairIndex,k]; omega
    exact TenFinish.exclude_pair G sat order mass cap uv du dv size k ⟨e,eq.symm ▸ adj⟩
#print axioms adjacent_sevens_ten_cut_86

/-- The residual of a counterexample in this branch has seven, eight or nine edges. -/
theorem adjacent_sevens_counterexample_seven_to_nine_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    (¬∃ c : V → Bool,lossOn G univ c≤34) →
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let e := (G.induce (F:Set V)).edgeFinset.card
    7≤e ∧ e≤9 := by
  intro bad F e
  obtain ⟨lo,hi,_⟩ := TenSix.adjacent_sevens_counterexample_range_86 G sat order mass cap uv du dv bad
  change 7≤e at lo
  change e≤10 at hi
  have notTen : e≠10 := fun h => bad (adjacent_sevens_ten_cut_86 G sat order mass cap uv du dv h)
  omega
#print axioms adjacent_sevens_counterexample_seven_to_nine_86
end Erdos23AdjacentNine.TenFinish
