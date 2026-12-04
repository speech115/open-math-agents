import BalancedHoles85

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.BalancedRows85
open BalancedHoles85 (Layout extra)
open private mask Independent neighbor_independent from AdjacentNine
open private holes from DenseNeighborhoodCut
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

theorem missing {X Y : Finset V} {z x y : V} (hx : x∈X) (hy : y∈Y) (no : ¬G.Adj x y) :
    (x∈mask G X z ∧ y∈mask G Y z) ∨ (x,y)∈extra G X Y z := by
  classical
  by_cases h : (x∈mask G X z ∧ y∈mask G Y z)
  · exact Or.inl h
  · exact Or.inr (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,no⟩,fun m => h (mem_product.mp m)⟩)

/-- Only endpoints of extra missing pairs can split either of the two
ordinary row types on a shore. The remaining vertex contributes one row. -/
theorem exterior_row_cover (tri : G.CliqueFree 3) {B X Y : Finset V} {z : V}
    (ix : Independent G X) (iy : Independent G Y) (sep : Disjoint X Y)
    (cover : (X∪Y)∪{z}=B) (out : z∉X∪Y) :
    ∃ C : Finset (Finset V),C.card≤5 ∧ B.image (mask G B)⊆C∪
      (((extra G X Y z).image Prod.fst∪(extra G X Y z).image Prod.snd).image (mask G B)) := by
  classical
  let D := extra G X Y z
  let U := mask G X z
  let W := mask G Y z
  let badX := D.image Prod.fst
  let badY := D.image Prod.snd
  have clean (P Q J : Finset V) (x : V) (xp : x∈P) (ip : Independent G P)
      (d : Disjoint P Q) (c : (P∪Q)∪{z}=B) (out : z∉P∪Q)
      (rule : ∀ y∈Q,¬G.Adj x y ↔ x∈mask G P z ∧ y∈J) :
      mask G B x=if x∈mask G P z then insert z (Q\J) else Q := by
    have zb : z∈B := c ▸ mem_union_right _ (mem_singleton_self _)
    have zq : z∉Q := fun m => out (mem_union_right _ m)
    have zx : G.Adj x z ↔ x∈mask G P z := by simp [mask,xp,G.adj_comm x z]
    ext w
    by_cases wz : w=z
    · subst w; split
      · rename_i yes; simp [mask,zb,zx.mpr yes]
      · rename_i no; simp [mask,zq,show ¬G.Adj x z from fun h => no (zx.mp h)]
    · by_cases wp : w∈P
      · have off := ip x xp w wp
        have wq : w∉Q := disjoint_left.mp d wp
        split <;> simp [mask,off,wq,wz]
      · by_cases wq : w∈Q
        · have wb : w∈B := c ▸ mem_union_left _ (mem_union_right _ wq)
          have iff' := rule w wq
          split <;> simp only [mask,mem_inter,SimpleGraph.mem_neighborFinset,wb,and_true,
            mem_insert,mem_sdiff,wz,false_or,wq,true_and] <;> tauto
        · have wb : w∉B := by rw [←c]; simp [wp,wq,wz]
          split <;> simp [mask,wb,wq,wz]
  have left (x) (hx : x∈X) (off : x∉badX) : mask G B x=if x∈U then insert z (Y\W) else Y := by
    apply clean X Y W x hx ix sep cover out
    intro y hy
    constructor
    · intro no
      exact (missing G (z:=z) hx hy no).resolve_right (fun h => off (mem_image_of_mem Prod.fst h))
    · rintro ⟨h,j⟩; exact neighbor_independent G tri z x y (mem_inter.mp h).1 (mem_inter.mp j).1
  have right (y) (hy : y∈Y) (off : y∉badY) : mask G B y=if y∈W then insert z (X\U) else X := by
    apply clean Y X U y hy iy sep.symm (by rw [union_comm Y X,cover]) (by rw [union_comm Y X]; exact out)
    intro x hx
    constructor
    · intro no
      exact ((missing G (z:=z) hx hy (fun h => no h.symm)).resolve_right (fun h => off (mem_image_of_mem Prod.snd h))).symm
    · rintro ⟨h,j⟩ e
      exact tri _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨(G.mem_neighborFinset _ _).mp (mem_inter.mp h).1,
        (G.mem_neighborFinset _ _).mp (mem_inter.mp j).1,e⟩)
  let cleanRows : Finset (Finset V) := {mask G B z,insert z (Y\W),Y,insert z (X\U),X}
  have sub : B.image (mask G B)⊆cleanRows∪(badX∪badY).image (mask G B) := by
    intro R h; obtain ⟨w,wb,rfl⟩ := mem_image.mp h
    rcases mem_union.mp (cover.symm ▸ wb) with m|single
    · rcases mem_union.mp m with wx|wy
      · by_cases b : w∈badX
        · exact mem_union_right _ (mem_image_of_mem _ (mem_union_left _ b))
        · apply mem_union_left; rw [left w wx b]; split <;> simp [cleanRows]
      · by_cases b : w∈badY
        · exact mem_union_right _ (mem_image_of_mem _ (mem_union_right _ b))
        · apply mem_union_left; rw [right w wy b]; split <;> simp [cleanRows]
    · rw [mem_singleton.mp single]; exact mem_union_left _ (by simp [cleanRows])
  have five : cleanRows.card≤5 := by
    dsimp only [cleanRows]
    calc
      _ ≤ _ := card_insert_le _ _
      _ ≤ _ := Nat.add_le_add_right (card_insert_le _ _) 1
      _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (card_insert_le _ _) 1) 1
      _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (card_insert_le _ _) 1) 1) 1
      _ = _ := by rw [card_singleton]
  exact ⟨cleanRows,five,sub⟩

theorem exterior_rows_of_partition (tri : G.CliqueFree 3) {B X Y : Finset V} {z : V}
    (ix : Independent G X) (iy : Independent G Y) (sep : Disjoint X Y)
    (cover : (X∪Y)∪{z}=B) (out : z∉X∪Y) :
    (B.image (mask G B)).card≤5+2*(extra G X Y z).card := by
  classical
  let D := extra G X Y z
  let badX := D.image Prod.fst
  let badY := D.image Prod.snd
  obtain ⟨C,five,sub⟩ := exterior_row_cover G tri ix iy sep cover out
  change B.image (mask G B)⊆C∪(badX∪badY).image (mask G B) at sub
  have a := (card_le_card sub).trans (card_union_le _ _)
  have b := card_image_le (s:=badX∪badY) (f:=mask G B)
  have c := card_union_le badX badY
  have x : badX.card≤D.card := card_image_le
  have y : badY.card≤D.card := card_image_le
  change _≤5+2*D.card; omega

theorem exterior_rows (tri : G.CliqueFree 3) {B X Y : Finset V} {z : V} (L : Layout G B X Y z) :
    (B.image (mask G B)).card≤5+2*(extra G X Y z).card :=
  exterior_rows_of_partition G tri L.ix L.iy L.dis L.cover L.out

#print axioms exterior_row_cover
#print axioms exterior_rows_of_partition
#print axioms exterior_rows
end Erdos23AdjacentNine.BalancedRows85
