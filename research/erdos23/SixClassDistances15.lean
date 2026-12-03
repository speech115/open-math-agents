import SixClassContacts15
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SixClassDistances15
open SixClasses15
open RepeatedLayout15 (repeated)
open private N S from Deficit85
open private mask mask_disjoint from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

noncomputable abbrev core := G.induce (↑(repeated G) : Set V)
private noncomputable abbrev nearEdge (x y : V) := (N G x ∪ N G y) ∩ repeated G

variable {p : V} (K : Case G p)
include K

/-- The endpoints have sixteen distinct neighbours, at most nine of them singletons. -/
theorem edge_floor {x y} (xr : x∈repeated G) (yr : y∈repeated G) (xy : G.Adj x y) :
    7≤((N G x∪N G y)∩repeated G).card := by
  classical
  let A := N G x∪N G y
  have dis : Disjoint (N G x) (N G y) := by simpa [mask] using mask_disjoint G K.sat.prop univ xy
  have ac : A.card=16 := by
    rw [card_union_of_disjoint dis,G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree,
      repeated_full G K xr,repeated_full G K yr]
  have nine := (counts G K).2.1
  have bound := card_le_card (inter_subset_right (s₁:=A) (s₂:=S G))
  have split := card_sdiff_add_card_inter A (S G)
  rw [sdiff_eq_inter_compl] at split
  change 7≤(A∩(S G)ᶜ).card
  omega

/-- Every two edges within the repeated set have a repeated vertex adjacent to
at least one endpoint of each edge. -/
theorem edge_contact {x y u v} (xr : x∈repeated G) (yr : y∈repeated G) (xy : G.Adj x y)
    (ur : u∈repeated G) (vr : v∈repeated G) (uv : G.Adj u v) :
    ∃ z∈repeated G, (G.Adj x z ∨ G.Adj y z) ∧ (G.Adj u z ∨ G.Adj v z) := by
  classical
  let A := nearEdge G x y
  let B := nearEdge G u v
  have ac : 7≤A.card := edge_floor G K xr yr xy
  have bc : 7≤B.card := edge_floor G K ur vr uv
  have both := card_union_add_card_inter A B
  have bound := card_le_card (show A∪B⊆repeated G from union_subset inter_subset_right inter_subset_right)
  have rc := (counts G K).1
  obtain ⟨z,zm⟩ := card_pos.mp (show 0<(A∩B).card by omega)
  obtain ⟨za,zb⟩ := mem_inter.mp zm
  refine ⟨z,(mem_inter.mp za).2,?_,?_⟩
  · simpa only [mem_union,G.mem_neighborFinset] using (mem_inter.mp za).1
  · simpa only [mem_union,G.mem_neighborFinset] using (mem_inter.mp zb).1

/-- Walk length is measured in the induced graph, so no singleton can serve as
an intermediate vertex. -/
theorem short_walk (x y : (↑(repeated G) : Set V)) :
    ∃ w : (core G).Walk x y, w.length≤4 := by
  classical
  obtain ⟨a,am⟩ := SixClassContacts15.touches_repeated G K x.property
  obtain ⟨b,bm⟩ := SixClassContacts15.touches_repeated G K y.property
  obtain ⟨xa,ar⟩ := mem_inter.mp am
  obtain ⟨yb,br⟩ := mem_inter.mp bm
  have ex := (G.mem_neighborFinset _ _).mp xa
  have ey := (G.mem_neighborFinset _ _).mp yb
  obtain ⟨z,zr,hx,hy⟩ := edge_contact G K x.property ar ex y.property br ey
  let t : (↑(repeated G) : Set V) := ⟨z,zr⟩
  have step (i : (↑(repeated G) : Set V)) (j : V) (jr : j∈repeated G)
      (ij : G.Adj i.val j) (hit : G.Adj i.val z ∨ G.Adj j z) :
      ∃ w : (core G).Walk i t,w.length≤2 := by
    rcases hit with hit|hit
    · exact ⟨.cons (show (core G).Adj i t from hit) .nil,by simp⟩
    · let k : (↑(repeated G) : Set V) := ⟨j,jr⟩
      exact ⟨.cons (show (core G).Adj i k from ij) (.cons (show (core G).Adj k t from hit) .nil),by simp⟩
  obtain ⟨l,hl⟩ := step x a ar ex hx
  obtain ⟨r,hr⟩ := step y b br ey hy
  refine ⟨l.append r.reverse,?_⟩
  rw [Walk.length_append,Walk.length_reverse]
  omega

theorem connected : (core G).Connected := by
  have h := (counts G K).1
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<(repeated G).card by omega)
  let _ : Nonempty (↑(repeated G) : Set V) := ⟨⟨x,hx⟩⟩
  exact ⟨fun u v => (short_walk G K u v).choose.reachable⟩

#print axioms edge_floor
#print axioms edge_contact
#print axioms short_walk
#print axioms connected
end Erdos23AdjacentNine.SixClassDistances15
