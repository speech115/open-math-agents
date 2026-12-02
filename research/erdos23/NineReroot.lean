import NineFrame

open Finset SimpleGraph
namespace Erdos23AdjacentNine.NineCover
open private mask mask_add mask_disjoint neighbor_independent residual_edge_frame independent_zero Independent
  FiveHighParts.induced_volume general_cut mono from AdjacentNine
open private TenFlip.flip_block from TenFlip
open private TwelveResidual.central_pairs from CubicResidual
open private root_sides from BicliqueRoot
open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

omit [Fintype V] in
private theorem proper (P Q : Finset V) (ip : Independent G P) (iq : Independent G Q) :
    ∀ a∈P∪Q,∀ b∈P∪Q,G.Adj a b → decide (a∈P)≠decide (b∈P) := by
  intro a am b bm edge same
  by_cases ap : a∈P
  · have bp : b∈P := by simpa [ap] using same.symm
    exact ip a ap b bp edge
  · have bp : b∉P := by simpa [ap] using same.symm
    exact iq a ((mem_union.mp am).resolve_left ap) b ((mem_union.mp bm).resolve_left bp) edge

-- Independently reverse the colours on the six remaining vertices.
-- Parity matters when the boundary has 35 edges.
private theorem six_outside (ht : G.CliqueFree 3) (cap : ∀ x,G.degree x≤8)
    (x y : V) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let W := G.neighborFinset x∪G.neighborFinset y
    let R := Wᶜ
    R.card=6 → (∃ f : V → Bool,∀ a∈R,∀ b∈R,G.Adj a b → f a≠f b) →
    2*(G.induce (R:Set V)).edgeFinset.card+(∑ i∈R,(8-G.degree i))≤12 := by
  classical
  intro W R six ⟨f,properR⟩
  let c (z : V) := decide (z∈G.neighborFinset x)
  have nfree (v : V) : Independent G (G.neighborFinset v) :=
    fun a am b bm => neighbor_independent G ht v a b am bm
  have clean := proper G _ _ (nfree x) (nfree y)
  have zero : lossOn G W c=0 := sum_eq_zero (fun a am => sum_eq_zero (fun b bm => by
    by_cases ab : G.Adj a b
    · exact if_neg (fun h => clean a am b bm ab h.2)
    · exact if_neg (fun h => ab h.1)))
  obtain ⟨g,loss⟩ := TenFlip.flip_block G W R disjoint_compl_right c f properR
  have whole : W∪R=univ := union_compl _
  rw [whole,zero,zero_add] at loss
  have bound : 34<lossOn G univ g := Nat.lt_of_not_ge (fun h => bad ⟨g,h⟩)
  let S := univ.filter (fun i => g i=true)
  have col : (fun i => decide (i∈S))=g := by
    funext i
    simp [S]
  have parity := general_cut G S
  rw [col] at parity
  have inc (i) : (mask G W i).card+(mask G R i).card=G.degree i := by
    rw [←mask_add G i W R disjoint_compl_right,whole]; simp [mask]
  have tally := sum_congr (s₁:=R) rfl (fun i _ => show (mask G W i).card+(mask G R i).card+(8-G.degree i)=8 by
    rw [inc]; have := cap i; omega)
  have vol : (∑ i∈R,(mask G R i).card)=2*(G.induce (R:Set V)).edgeFinset.card := FiveHighParts.induced_volume G R
  rw [sum_add_distrib,sum_add_distrib,vol,sum_const,six,Nat.nsmul_eq_mul] at tally
  omega

/-- Re-root a putative obstruction at an eight-eight edge. The six common
nonneighbours split into two independent triples and have at most six edges.
Each degree deficit on these six vertices tightens the edge bound. -/
theorem adjacent_sevens_sparse_second_roots_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let U := (G.neighborFinset u).erase v
    let D := (G.neighborFinset v).erase u
    (G.induce (F:Set V)).edgeFinset.card≤9 →
    (∀ I⊆F,(∀ a∈I,∀ b∈I,¬G.Adj a b) → I.card≤4) →
    (¬∃ c : V → Bool,lossOn G univ c≤34) →
    ∃ x∈U,∃ y∈D,G.Adj x y ∧ G.degree x=8 ∧ G.degree y=8 ∧
      let R := (G.neighborFinset x∪G.neighborFinset y)ᶜ
      let P := U\G.neighborFinset y
      let Q := D\G.neighborFinset x
      P.card=3 ∧ Q.card=3 ∧ Disjoint P Q ∧ P∪Q=R ∧
      (∀ a∈P,∀ b∈P,¬G.Adj a b) ∧ (∀ a∈Q,∀ b∈Q,¬G.Adj a b) ∧
      2*(G.induce (R:Set V)).edgeFinset.card+(∑ i∈R,(8-G.degree i))≤12 := by
  classical
  intro F U D size alpha bad
  obtain ⟨x,xu,y,yd,xy,dx,dy,wx,wy,_,_⟩ := adjacent_sevens_sparse_complementary_fours_86 G sat order mass cap uv du dv size alpha
  refine ⟨x,xu,y,yd,xy,dx,dy,?_⟩
  intro R P Q
  obtain ⟨_,sep,_,_,iu,id'⟩ := root_sides G sat.prop uv du dv
  change Disjoint U D at sep
  obtain ⟨rowU,rowD⟩ := TwelveResidual.central_pairs G sat cap uv du dv
  have up := rowU x xu
  have down := rowD y yd
  change Q.card+1=(G.neighborFinset x∩F).card+(8-G.degree x) at up
  change P.card+1=(G.neighborFinset y∩F).card+(8-G.degree y) at down
  rw [wx,dx] at up
  rw [wy,dy] at down
  have pc : P.card=3 := by omega
  have qc : Q.card=3 := by omega
  have dis : Disjoint P Q := sep.mono sdiff_subset sdiff_subset
  have cardR : R.card=6 := by
    have disN : Disjoint (G.neighborFinset x) (G.neighborFinset y) := by
      simpa [mask] using mask_disjoint G sat.prop univ xy
    rw [show R=(G.neighborFinset x∪G.neighborFinset y)ᶜ from rfl,card_compl,order,card_union_of_disjoint disN]
    simp [dx,dy]
  have cover : P∪Q=R := by
    apply eq_of_subset_of_card_le _ (by rw [card_union_of_disjoint dis,pc,qc,cardR])
    intro i im
    apply mem_compl.mpr
    rcases mem_union.mp im with pm|qm
    · obtain ⟨iU,notY⟩ := mem_sdiff.mp pm
      exact fun h => (mem_union.mp h).elim (fun ix => iu x xu i iU ((G.mem_neighborFinset _ _).mp ix)) notY
    · obtain ⟨iD,notX⟩ := mem_sdiff.mp qm
      exact fun h => (mem_union.mp h).elim notX (fun iy => id' y yd i iD ((G.mem_neighborFinset _ _).mp iy))
  have ip : Independent G P := fun a am b bm => iu a (mem_sdiff.mp am).1 b (mem_sdiff.mp bm).1
  have iq : Independent G Q := fun a am b bm => id' a (mem_sdiff.mp am).1 b (mem_sdiff.mp bm).1
  exact ⟨pc,qc,dis,cover,ip,iq,six_outside G sat.prop cap x y bad cardR ⟨_,cover ▸ proper G P Q ip iq⟩⟩
#print axioms adjacent_sevens_sparse_second_roots_86
end Erdos23AdjacentNine.NineCover
