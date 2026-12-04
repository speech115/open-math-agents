import DenseExterior85

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.PentagonExterior85
open DenseExterior85 (Exceptional)
open FiveTotals16 (edgesOn)
open private mask Independent from AdjacentNine
open private holes from DenseNeighborhoodCut
open private DenseExterior85.zero DenseExterior85.add_one from DenseExterior85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- In the exceptional layout a five-vertex independent set is a whole
shore. Its complement spans just the two edges from the omitted vertex. -/
theorem five_set (B S : Finset V) (layout : Exceptional G B) (sb : S⊆B)
    (ind : Independent G S) (size : S.card=5) : edgesOn G (B\S)=2 := by
  classical
  obtain ⟨X,Y,z,p,q,dis,out,cover,ix,iy,u,v,absent⟩ := layout
  have zx : z∉X := fun h => out (mem_union_left _ h)
  have zy : z∉Y := fun h => out (mem_union_right _ h)
  have cross {x y} (xs : x∈S) (ys : y∈S) (hx : x∈X) (hy : y∈Y) :
      x∈mask G X z ∧ y∈mask G Y z := by
    have hh : (x,y)∈holes G X Y := mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,ind x xs y ys⟩
    rw [absent] at hh; exact mem_product.mp hh
  have either : (∀ x∈S,x∉X) ∨ (∀ y∈S,y∉Y) := by
    by_contra! both
    obtain ⟨⟨x,xs,hx⟩,y,ys,hy⟩ := both
    have nz : z∉S := fun zs => ind z zs x xs
      ((G.mem_neighborFinset _ _).mp (mem_inter.mp (cross xs ys hx hy).1).1)
    have sub : S⊆mask G X z∪mask G Y z := by
      intro w ws
      have loc := mem_union.mp (cover.symm ▸ sb ws)
      have neq : w∉({z} : Finset V) := fun h => nz (mem_singleton.mp h ▸ ws)
      rcases mem_union.mp (loc.resolve_right neq) with wx|wy
      · exact mem_union_left _ (cross ws ys wx hy).1
      · exact mem_union_right _ (cross xs ws hx wy).2
    have bound := (card_le_card sub).trans (card_union_le _ _)
    omega
  have one (P Q : Finset V) (miss : ∀ x∈S,x∉Q) (cover' : (P∪Q)∪{z}=B)
      (pc : P.card=5) (deg : (mask G P z).card=2) : S=P := by
    have loc (x) (xs : x∈S) : x∈P ∨ x=z := by
      rcases mem_union.mp (cover'.symm ▸ sb xs) with h|h
      · exact Or.inl ((mem_union.mp h).resolve_right (miss x xs))
      · exact Or.inr (mem_singleton.mp h)
    by_cases zs : z∈S
    · have sub : S⊆(P\mask G P z)∪{z} := by
        intro x xs
        rcases loc x xs with h|h
        · exact mem_union_left _ (mem_sdiff.mpr ⟨h,fun m => ind z zs x xs
            ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)⟩)
        · exact mem_union_right _ (mem_singleton.mpr h)
      have bound := (card_le_card sub).trans (card_union_le _ _)
      have small : (P\mask G P z).card=P.card-(mask G P z).card := card_sdiff_of_subset inter_subset_right
      rw [small,card_singleton] at bound; omega
    · apply eq_of_subset_of_card_le _ (by omega)
      exact fun x xs => (loc x xs).resolve_right (fun e => zs (e ▸ xs))
  have finish (P Q : Finset V) (d : Disjoint P Q) (zp : z∉P) (zq : z∉Q)
      (iq : Independent G Q) (c : (P∪Q)∪{z}=B) (cnt : (mask G Q z).card=2) (eq : S=P) :
      edgesOn G (B\S)=2 := by
    have dif : B\P=Q∪{z} := by
      rw [←c,union_assoc]
      exact union_sdiff_cancel_left (disjoint_union_right.mpr ⟨d,by simpa using zp⟩)
    rw [eq,dif,DenseExterior85.add_one G Q z zq,DenseExterior85.zero G Q iq,zero_add,cnt]
  have swap : (Y∪X)∪{z}=B := by rwa [union_comm Y X]
  rcases either with noX|noY
  · exact finish Y X dis.symm zy zx ix swap u (one Y X noX swap q v)
  · exact finish X Y dis zx zy iy cover v (one X Y noY cover p u)

#print axioms five_set
end Erdos23AdjacentNine.PentagonExterior85
