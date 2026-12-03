import ThreeOuterTips15
open SimpleGraph Finset
open scoped Classical
namespace Erdos23AdjacentNine.ThreeOuterExcluded15
open TripleWing15 OuterRows15 ThreeOuterTips15
open private N from Deficit85
open private mask mask_disjoint neighbor_independent from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V) {a b p : V} (K : Config G a b p)
include K

/-- The two wing neighbours of p must meet different isolated residual
vertices. Their forced crossing degrees then leave at most one opposite
wing neighbour for one of the isolated vertices, whereas it needs two. -/
theorem not_three (three : (mask G (outer G a b) p).card=3) : False := by
  classical
  let L := wing G a b
  let R := wing G b a
  let D := outer G a b
  let E := spare G a b p
  have swap : outer G b a=outer G a b := by simp only [outer,union_comm (N G b) (N G a)]
  obtain ⟨lh,rh,_⟩ := WingFive15.five_contacts G K.sat K.adj (left G K) (remote G K) K.dp
  obtain ⟨i,im⟩ := card_pos.mp lh
  obtain ⟨j,jm⟩ := card_pos.mp rh
  have il : i∈L := (mem_inter.mp im).2
  have jr : j∈R := (mem_inter.mp jm).2
  have pi' := (G.mem_neighborFinset _ _).mp (mem_inter.mp im).1
  have pj := (G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1
  let X := mask G E i
  let Y := mask G E j
  obtain ⟨nx,ix⟩ := tip G K rfl (left G K) K.tb il pi' three
  obtain ⟨ny,jy⟩ := tip G K swap (right G K) K.ta jr pj three
  change X.Nonempty at nx; change Y.Nonempty at ny
  change (mask G R i).card+X.card=4 at ix
  change (mask G L j).card+Y.card=4 at jy
  have ec : E.card=2 := pair_size G K three
  have xs : X⊆E := inter_subset_right
  have ys : Y⊆E := inter_subset_right
  have xle := (card_le_card xs).trans_eq ec
  have yle := (card_le_card ys).trans_eq ec
  have high {z} (ze : z∈E) : 7≤G.degree z := by
    have zp : z≠p := fun e => (mem_sdiff.mp ze).2 (mem_insert.mpr (.inl e))
    rcases degrees G K zp with h|h <;> omega
  have capped (U : Finset V) (uc : U.card=5) {u z} (uz : G.Adj u z) :
      (mask G U u).card+(mask G U z).card≤5 := by
    rw [←card_union_of_disjoint (mask_disjoint G K.sat.prop U uz),←uc]
    exact card_le_card (union_subset inter_subset_right inter_subset_right)
  have dis : Disjoint X Y := Finset.disjoint_left.mpr (by
    intro z zx zy
    have ze := xs zx
    have d := high ze
    have rc := capped R (right G K).size ((G.mem_neighborFinset _ _).mp (mem_inter.mp zx).1)
    have lc := capped L (left G K).size ((G.mem_neighborFinset _ _).mp (mem_inter.mp zy).1)
    have total := (left G K).outerDegree z (mem_sdiff.mp ze).1
    rw [isolated G K three ze,card_empty] at total
    change G.degree z=(mask G L z).card+(mask G R z).card+0 at total
    omega)
  have size := card_le_card (union_subset xs ys)
  rw [card_union_of_disjoint dis,ec] at size
  have xp := card_pos.mpr nx
  have yp := card_pos.mpr ny
  obtain ⟨z,zx⟩ := nx
  have ze := xs zx
  have zj : ¬G.Adj z j := fun h => Finset.disjoint_left.mp dis zx (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h.symm,ze⟩)
  have ij : ¬G.Adj i j := neighbor_independent G K.sat.prop p i j (mem_inter.mp im).1 (mem_inter.mp jm).1
  have iz := (G.mem_neighborFinset _ _).mp (mem_inter.mp zx).1
  have subset : mask G R i∪mask G R z⊆R.erase j := by
    intro v vm
    rcases mem_union.mp vm with h|h
    · exact mem_erase.mpr ⟨fun e => ij (e ▸ (G.mem_neighborFinset _ _).mp (mem_inter.mp h).1),(mem_inter.mp h).2⟩
    · exact mem_erase.mpr ⟨fun e => zj (e ▸ (G.mem_neighborFinset _ _).mp (mem_inter.mp h).1),(mem_inter.mp h).2⟩
  have sum := card_le_card subset
  rw [card_union_of_disjoint (mask_disjoint G K.sat.prop R iz),card_erase_of_mem jr,show R.card=5 from (right G K).size] at sum
  have lower := (right G K).overlap z (swap.symm ▸ (mem_sdiff.mp ze).1)
  change G.degree z≤5+(mask G R z).card at lower
  have d := high ze
  omega

#print axioms not_three
end Erdos23AdjacentNine.ThreeOuterExcluded15
