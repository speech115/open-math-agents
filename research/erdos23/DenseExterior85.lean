import PairTransversal15
import TwinRest85
import DenseNeighborhoodCut

/-! A dense triangle-free graph on eleven vertices has an independent shore
with few edges on the other side, apart from an explicit 25-edge pentagon blow-up. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.DenseExterior85
open FiveTotals16 (edgesOn)
open private mask Independent neighbor_independent mask_add mask_disjoint independent_zero
  FiveHighParts.induced_volume from AdjacentNine
open private rect rect_independent rect_partition induced_rect holes pair_holes attachment_holes
  count_holes from DenseNeighborhoodCut
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

def Good (B : Finset V) : Prop :=
  ∃ P⊆B, Independent G P ∧ 8*P.card+2*edgesOn G (B\P)≤42

/-- Two independent sets of size five and a vertex z. Each set contains two
neighbours of z, and exactly the four pairs between these neighbours are absent. -/
def Exceptional (B : Finset V) : Prop :=
  ∃ (X Y : Finset V) (z : V), X.card=5 ∧ Y.card=5 ∧ Disjoint X Y ∧ z∉X∪Y ∧
    (X∪Y)∪{z}=B ∧ Independent G X ∧ Independent G Y ∧
    (mask G X z).card=2 ∧ (mask G Y z).card=2 ∧
    holes G X Y=(mask G X z) ×ˢ (mask G Y z)

private theorem zero (S : Finset V) (ind : Independent G S) : edgesOn G S=0 := by
  have vol : (∑ x∈S,(mask G S x).card)=2*edgesOn G S := FiveHighParts.induced_volume G S
  rw [independent_zero G S ind] at vol; omega

private theorem add_one (S : Finset V) (z : V) (absent : z∉S) :
    edgesOn G (S∪{z})=edgesOn G S+(mask G S z).card := by
  have ind : Independent G {z} := by
    intro x hx y hy; simp only [mem_singleton] at hx hy; subst x; subst y; exact G.loopless.irrefl _
  rw [PairTransversal15.edge_union G S {z} (by simpa using absent),zero G _ ind]
  simp

private theorem numeric (p q u v m r : ℕ) (n : p+q=10) (a : u<p) (b : v<q)
    (c : r+u*v≤p*q) (d : r+u+v=m) (e : 25≤m) :
    8*p+2*v≤42 ∨ 8*q+2*u≤42 ∨ (p=5 ∧ q=5 ∧ u=2 ∧ v=2 ∧ m=25) := by
  by_cases h : 8*p+2*v≤42
  · exact Or.inl h
  by_cases j : 8*q+2*u≤42
  · exact Or.inr (Or.inl j)
  have hp : p=5 := by omega
  have hq : q=5 := by omega
  subst p; subst q
  have hu : 2≤u := by omega
  have hv : 2≤v := by omega
  right; right; interval_cases u <;> interval_cases v <;> omega

/-- The only eleven-vertex exterior with at least 25 edges for which the
independent-shore bound can fail has the explicitly described 25-edge layout. -/
theorem classify (tri : G.CliqueFree 3) (B : Finset V) (size : B.card=11)
    (dense : 25≤edgesOn G B) : Good G B ∨ (edgesOn G B=25 ∧ Exceptional G B) := by
  classical
  have vol : (∑ x∈B,(mask G B x).card)=2*edgesOn G B := FiveHighParts.induced_volume G B
  obtain ⟨s,sm,t,tm,st,deg⟩ := TwinRest85.large_degree_sum_edge G B 9 (by
    change B.card*9<2*∑ x∈B,(mask G B x).card; rw [vol,size]; omega)
  let X := mask G B s
  let Y := mask G B t
  have dis : Disjoint X Y := mask_disjoint G tri B st
  have ix : Independent G X := fun x hx y hy =>
    neighbor_independent G tri s x y (mem_inter.mp hx).1 (mem_inter.mp hy).1
  have iy : Independent G Y := fun x hx y hy =>
    neighbor_independent G tri t x y (mem_inter.mp hx).1 (mem_inter.mp hy).1
  have xb : X⊆B := inter_subset_right
  have yb : Y⊆B := inter_subset_right
  have sub : X∪Y⊆B := union_subset xb yb
  have card := card_union_of_disjoint dis
  have upper := card_le_card sub
  change 9<X.card+Y.card at deg
  by_cases full : X∪Y=B
  · left
    have eqx : B\X=Y := by rw [←full]; exact (union_sdiff_cancel_left dis)
    have eqy : B\Y=X := by rw [←full,union_comm]; exact (union_sdiff_cancel_left dis.symm)
    rw [full,size] at card
    by_cases small : X.card≤5
    · refine ⟨X,xb,ix,?_⟩; rw [eqx,zero G _ iy]; omega
    · refine ⟨Y,yb,iy,?_⟩; rw [eqy,zero G _ ix]; omega
  have less := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,full⟩)
  have sizeXY : X.card+Y.card=10 := by omega
  have rest : (B\(X∪Y)).card=1 := by rw [card_sdiff_of_subset sub]; omega
  obtain ⟨z,hz⟩ := card_eq_one.mp rest
  have outside := mem_sdiff.mp (show z∈B\(X∪Y) by rw [hz]; simp)
  have zx : z∉X := fun h => outside.2 (mem_union_left _ h)
  have zy : z∉Y := fun h => outside.2 (mem_union_right _ h)
  have cover := union_sdiff_of_subset sub
  rw [hz] at cover
  have decomp (P Q : Finset V) (d : Disjoint P Q) (zp : z∉P) (c : (P∪Q)∪{z}=B) :
      B\P=Q∪{z} := by
    rw [←c,union_assoc]
    exact union_sdiff_cancel_left (disjoint_union_right.mpr ⟨d,by simpa using zp⟩)
  have ex : edgesOn G (B\X)=(mask G Y z).card := by
    rw [decomp X Y dis zx cover,add_one G _ _ zy,zero G _ iy,zero_add]
  have ey : edgesOn G (B\Y)=(mask G X z).card := by
    rw [decomp Y X dis.symm zy (by rwa [union_comm Y X]),add_one G _ _ zx,zero G _ ix,zero_add]
  have strict (P : Finset V) (w : V) (wm : w∈P) (absent : ¬G.Adj z w) :
      (mask G P z).card<P.card := by
    apply card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_right,?_⟩)
    intro eq
    have member : w∈G.neighborFinset z∩P := by rw [eq]; exact wm
    exact absent ((G.mem_neighborFinset z w).mp (mem_inter.mp member).1)
  have smallX := strict X t (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr st,tm⟩)
    (fun h => zy (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h.symm,outside.1⟩))
  have smallY := strict Y s (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr st.symm,sm⟩)
    (fun h => zx (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h.symm,outside.1⟩))
  have eq : rect G X Y=edgesOn G (X∪Y) := by
    have h := rect_partition G X Y dis (rect_independent G X ix) (rect_independent G Y iy)
    have w : rect G (X∪Y) (X∪Y)=2*edgesOn G (X∪Y) := induced_rect G _
    omega
  have total := add_one G (X∪Y) z outside.2
  rw [cover,mask_add G z X Y dis,←eq] at total
  have bound := pair_holes G tri X Y z
  change (mask G X z).card*(mask G Y z).card+rect G X Y≤X.card*Y.card at bound
  rcases numeric X.card Y.card (mask G X z).card (mask G Y z).card (edgesOn G B) (rect G X Y)
    sizeXY smallX smallY (by simpa only [Nat.add_comm] using bound) (by omega) dense with h|h|h
  · exact Or.inl ⟨X,xb,ix,ex ▸ h⟩
  · exact Or.inl ⟨Y,yb,iy,ey ▸ h⟩
  · obtain ⟨p,q,u,v,m⟩ := h
    refine Or.inr ⟨m,X,Y,z,p,q,dis,outside.2,cover,ix,iy,u,v,?_⟩
    apply Eq.symm; apply eq_of_subset_of_card_le (attachment_holes G tri X Y z)
    rw [card_product]
    change (holes G X Y).card≤(mask G X z).card*(mask G Y z).card
    rw [u,v]
    have cnt := count_holes G X Y
    rw [p,q] at cnt
    rw [u,v,m] at total
    omega

#print axioms classify
end Erdos23AdjacentNine.DenseExterior85
