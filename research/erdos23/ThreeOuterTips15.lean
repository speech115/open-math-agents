import MoveFive15
open SimpleGraph Finset
open scoped Classical
namespace Erdos23AdjacentNine.ThreeOuterTips15
open TripleWing15 OuterRows15 TwinRegion85
open private N symN from Deficit85
open private mask neighbor_independent Independent from AdjacentNine
open private ind_union from FiveAvoid85
variable {V : Type*} [Fintype V] (G : SimpleGraph V) {a b p : V} (K : Config G a b p)
include K

noncomputable abbrev spare (a b p : V) := outer G a b\insert p (mask G (outer G a b) p)

theorem pair_size (three : (mask G (outer G a b) p).card=3) : (spare G a b p).card=2 := by
  have off : p∉mask G (outer G a b) p := fun m => ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1).ne rfl
  rw [spare,card_sdiff_of_subset (show insert p (mask G (outer G a b) p)⊆outer G a b from insert_subset (remote G K) inter_subset_right),card_insert_of_notMem off,three,six G K]

theorem isolated (three : (mask G (outer G a b) p).card=3) {z} (zm : z∈spare G a b p) :
    mask G (outer G a b) z=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro y ym
  have zy := (G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1
  have zp : z≠p := fun e => (mem_sdiff.mp zm).2 (mem_insert.mpr (.inl e))
  have yp := (ThreeOuterStar15.star G K three (mem_sdiff.mp zm).1 (mem_inter.mp ym).2 zy).resolve_left zp
  exact (mem_sdiff.mp zm).2 (mem_insert_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (yp ▸ zy.symm),(mem_sdiff.mp zm).1⟩))

/-- A wing neighbour of p meets at least one of the two isolated residual
vertices: otherwise that wing vertex, its own-side triple and the other
five residual vertices would be an independent nine-set. -/
theorem tip {u v i : V} (sw : outer G u v=outer G a b)
    (S : Side G u v) (tv : (twins G v).card=3) (iw : i∈wing G u v) (pi' : G.Adj p i)
    (three : (mask G (outer G a b) p).card=3) :
    let X := mask G (spare G a b p) i
    X.Nonempty ∧ (mask G (wing G v u) i).card+X.card=4 := by
  classical
  intro X
  let D := outer G a b
  let B := D.erase p
  have id : i∉D := fun m => mem_compl.mp (sw.symm ▸ m : i∈outer G u v) (mem_union_left _ (mem_sdiff.mp iw).1)
  have full := (MoveFive15.tight G K three).1 i id
  have row : mask G D i=insert p X := by
    ext z
    refine ⟨fun m => ?_,fun m => ?_⟩
    · by_cases zp : z=p
      · exact mem_insert.mpr (.inl zp)
      · apply mem_insert_of_mem
        refine mem_inter.mpr ⟨(mem_inter.mp m).1,mem_sdiff.mpr ⟨(mem_inter.mp m).2,?_⟩⟩
        intro bad
        have znear := (mem_insert.mp bad).resolve_left zp
        exact neighbor_independent G K.sat.prop p i z ((G.mem_neighborFinset _ _).mpr pi') (mem_inter.mp znear).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)
    · rcases mem_insert.mp m with e|n
      · exact e ▸ mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr pi'.symm,remote G K⟩
      · exact mem_inter.mpr ⟨(mem_inter.mp n).1,(mem_sdiff.mp (mem_inter.mp n).2).1⟩
  have px : p∉X := fun m => (mem_sdiff.mp (mem_inter.mp m).2).2 (mem_insert_self _ _)
  have dg := S.wingDegree i iw
  rw [sw,show mask G (outer G a b) i=insert p X from row,card_insert_of_notMem px,full] at dg
  refine ⟨?_,by omega⟩
  by_contra! empty
  have no (z) (zm : z∈B) : ¬G.Adj i z := by
    intro iz
    have mem : z∈mask G D i := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr iz,mem_of_mem_erase zm⟩
    rw [row,empty,insert_empty_eq] at mem
    exact ne_of_mem_erase zm (mem_singleton.mp mem)
  let C := insert i (twins G v)
  have ca : C⊆N G u := insert_subset (mem_sdiff.mp iw).1 (fun z m => S.split ▸ mem_union_left _ m)
  have ci : Independent G C := fun x hx y hy => neighbor_independent G K.sat.prop u x y (ca hx) (ca hy)
  have bi : Independent G B := fun x xm y ym xy => (ThreeOuterStar15.star G K three (mem_of_mem_erase xm) (mem_of_mem_erase ym) xy).elim
    (ne_of_mem_erase xm) (ne_of_mem_erase ym)
  have ind := ind_union G C B ci bi (by
    intro x xc z zb xz
    rcases mem_insert.mp xc with e|xt
    · exact no z zb (e ▸ xz)
    · have zv : z∈N G v := (mem_filter.mp xt).2 ▸ (G.mem_neighborFinset _ _).mpr xz
      exact mem_compl.mp (sw.symm ▸ mem_of_mem_erase zb : z∈outer G u v) (mem_union_right _ zv))
  have sep : Disjoint C B := Finset.disjoint_left.mpr fun z zc zb =>
    mem_compl.mp (sw.symm ▸ mem_of_mem_erase zb : z∈outer G u v) (mem_union_left _ (ca zc))
  have lim := (show G.IsIndepSet (C∪B : Finset V) from fun _ m _ n _ => ind _ m _ n).card_le_indepNum.trans
    (Nine85.independence_in_obstruction_85 G K.sat.prop K.order K.mass K.cap K.bad).le
  rw [card_union_of_disjoint sep,show C.card=4 by rw [show C=insert i (twins G v) from rfl,card_insert_of_notMem (mem_sdiff.mp iw).2,tv],
    show B.card=5 by rw [show B=D.erase p from rfl,card_erase_of_mem (remote G K),show D.card=6 from six G K]] at lim
  omega

#print axioms pair_size
#print axioms isolated
#print axioms tip
end Erdos23AdjacentNine.ThreeOuterTips15
