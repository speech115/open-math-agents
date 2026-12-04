import ExteriorTypes85

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.BalancedHoles85
open TripleExteriorFrame85 (Frame)
open FiveTotals16 (edgesOn)
open private mask mask_disjoint Independent neighbor_independent mask_add from AdjacentNine
open private holes rect rect_partition rect_independent induced_rect count_holes attachment_holes from DenseNeighborhoodCut
open private DenseExterior85.zero DenseExterior85.add_one from DenseExterior85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

noncomputable abbrev extra (X Y : Finset V) (z : V) :=
  holes G X Y\((mask G X z) ×ˢ (mask G Y z))

structure Layout (B X Y : Finset V) (z : V) : Prop where
  left_size : X.card=5
  right_size : Y.card=5
  dis : Disjoint X Y
  out : z∉X∪Y
  cover : (X∪Y)∪{z}=B
  ix : Independent G X
  iy : Independent G Y
  ux : 1≤(mask G X z).card
  vy : 1≤(mask G Y z).card
  uxlt : (mask G X z).card<5
  vylt : (mask G Y z).card<5
  count : (extra G X Y z).card+(mask G X z).card*(mask G Y z).card=
    1+(mask G X z).card+(mask G Y z).card

/-- A balanced exterior consists of two independent five-sets and one
vertex z. Its missing cross edges outside the forced rectangle are counted exactly. -/
theorem layout (tri : G.CliqueFree 3) (cap : ∀ x,G.degree x≤8) {A B : Finset V}
    (F : Frame G A B) (mass : edgesOn G B=24) (bad : ¬∃ c : V → Bool,lossOn G univ c≤32) :
    ∃ s∈B,∃ t∈B,G.Adj s t ∧ ∃ z,Layout G B (mask G B s) (mask G B t) z := by
  classical
  obtain ⟨s,sm,t,tm,st,p,q,one⟩ := TwentyFourExterior85.balanced_edge G tri cap F mass bad
  let X := mask G B s
  let Y := mask G B t
  have xb : X⊆B := inter_subset_right
  have yb : Y⊆B := inter_subset_right
  have dis : Disjoint X Y := mask_disjoint G tri B st
  have ix : Independent G X := fun x hx y hy => neighbor_independent G tri s x y (mem_inter.mp hx).1 (mem_inter.mp hy).1
  have iy : Independent G Y := fun x hx y hy => neighbor_independent G tri t x y (mem_inter.mp hx).1 (mem_inter.mp hy).1
  change X.card=5 at p; change Y.card=5 at q
  change (B\(X∪Y)).card=1 at one
  obtain ⟨z,hz⟩ := card_eq_one.mp one
  have oz := mem_sdiff.mp (show z∈B\(X∪Y) by rw [hz]; simp)
  have cov := union_sdiff_of_subset (union_subset xb yb)
  rw [hz] at cov
  have pos (P Q : Finset V) (ip : Independent G P) (iq : Independent G Q) (pc : P.card=5)
      (d : Disjoint P Q) (c : (P∪Q)∪{z}=B) (off : z∉P∪Q) : 1≤(mask G Q z).card := by
    by_contra! h
    have zp : z∉P := fun h => off (mem_union_left _ h)
    have zq : z∉Q := fun h => off (mem_union_right _ h)
    have diff : B\P=Q∪{z} := by rw [←c,union_assoc]; exact union_sdiff_cancel_left (disjoint_union_right.mpr ⟨d,by simpa using zp⟩)
    have sub : P⊆B := c ▸ subset_trans subset_union_left subset_union_left
    have cost := TripleExteriorFrame85.shore G F cap P sub ip
    rw [mass,pc,diff,DenseExterior85.add_one G Q z zq,DenseExterior85.zero G Q iq] at cost
    exact bad ⟨fun x => decide (x∈A∪P),by omega⟩
  have lt (P : Finset V) (w : V) (wm : w∈P) (no : ¬G.Adj z w) : (mask G P z).card<P.card := by
    apply card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_right,?_⟩)
    intro eq
    have member : w∈G.neighborFinset z∩P := by rw [eq]; exact wm
    exact no ((G.mem_neighborFinset _ _).mp (mem_inter.mp member).1)
  have l := lt X t (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr st,tm⟩) (fun e =>
    oz.2 (mem_union_right X (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e.symm,oz.1⟩ : z∈Y)))
  have r := lt Y s (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr st.symm,sm⟩) (fun e =>
    oz.2 (mem_union_left Y (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e.symm,oz.1⟩ : z∈X)))
  rw [p] at l; rw [q] at r
  refine ⟨s,sm,t,tm,st,z,p,q,dis,oz.2,cov,ix,iy,
    pos Y X iy ix q dis.symm (by rwa [union_comm Y X]) (by simpa only [union_comm Y X] using oz.2),
    pos X Y ix iy p dis cov oz.2,l,r,?_⟩
  have eq : rect G X Y=edgesOn G (X∪Y) := by
    have h := rect_partition G X Y dis (rect_independent G X ix) (rect_independent G Y iy)
    have w : rect G (X∪Y) (X∪Y)=2*edgesOn G (X∪Y) := induced_rect G _
    omega
  have tot := DenseExterior85.add_one G (X∪Y) z oz.2
  rw [cov,mass,mask_add G z X Y dis,←eq] at tot
  have all := count_holes G X Y
  rw [p,q] at all
  have sub : (mask G X z) ×ˢ (mask G Y z) ⊆ holes G X Y := attachment_holes G tri X Y z
  have sz := card_le_card sub
  rw [card_product] at sz
  change (extra G X Y z).card+(mask G X z).card*(mask G Y z).card=1+(mask G X z).card+(mask G Y z).card
  rw [extra,card_sdiff_of_subset sub,card_product]; omega

#print axioms layout
end Erdos23AdjacentNine.BalancedHoles85
