import ThreeCommonCut22

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.CentreCover22
open FiveTotals16 (edgesOn)
open TwinRegion85 (twins)
open TripleExteriorFrame85 (exterior)
open private N symN from Deficit85
open private mask Independent neighbor_independent from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- At least two of the three neighbours on A of an exterior 5-centre of
global degree eight have full rows. Each of these rows omits just one vertex
of the six outside its exterior neighbourhood. -/
theorem rows (tri : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (a : V) (deg : G.degree a=8) (three : (twins G a).card=3)
    (m : edgesOn G (exterior G a)=22) {p : V} (pb : p∈exterior G a)
    (dp : (mask G (exterior G a) p).card=5) (gp : G.degree p=8) :
    let A := N G a
    let B := exterior G a
    let D := B\mask G B p
    ∃ U : Finset V,U⊆A ∧ 2≤U.card ∧ ∀ u∈U,
      p∈mask G B u ∧ ∃ v∈D,mask G B u=D.erase v := by
  classical
  let A := N G a
  let B := exterior G a
  let X := mask G B p
  let D := B\X
  have F := TripleExteriorFrame85.frame G tri order mass a deg three
  obtain ⟨w,wa,_,full⟩ := TwoFivesNormalize22.short_row G F cap m
  let T := mask G A p
  let U := T.erase w
  have t3 := F.degreeB p pb
  change G.degree p=T.card+(mask G B p).card at t3
  have tc : T.card=3 := by rw [gp,dp] at t3; omega
  have uc : 2≤U.card := by
    change 2≤(T.erase w).card
    by_cases h : w∈T
    · rw [card_erase_of_mem h,tc]
    · rw [erase_eq_of_notMem h,tc]; decide
  have dc : D.card=6 := by
    rw [show D=B\X from rfl,card_sdiff_of_subset (show X⊆B from inter_subset_right),F.sizeB,dp]
  refine ⟨U,(erase_subset _ _).trans inter_subset_right,uc,?_⟩
  intro u hu
  obtain ⟨ne,um⟩ := mem_erase.mp hu
  obtain ⟨pu,ua⟩ := mem_inter.mp um
  have pin : p∈mask G B u := mem_inter.mpr ⟨symN G pu,pb⟩
  let S := mask G B u
  have sc : S.card=5 := full u (mem_erase.mpr ⟨ne,ua⟩)
  have sub : S⊆D := by
    intro y hy
    refine mem_sdiff.mpr ⟨(mem_inter.mp hy).2,?_⟩
    intro yx
    exact neighbor_independent G tri u p y (mem_inter.mp pin).1 (mem_inter.mp hy).1
      ((G.mem_neighborFinset _ _).mp (mem_inter.mp yx).1)
  obtain ⟨v,h⟩ := card_eq_one.mp (show (D\S).card=1 by rw [card_sdiff_of_subset sub,dc,sc])
  have vm := mem_sdiff.mp (h.symm ▸ mem_singleton_self v : v∈D\S)
  refine ⟨pin,v,vm.1,Subset.antisymm (fun y hy => mem_erase.mpr ⟨fun eq => vm.2 (eq ▸ hy),sub hy⟩) ?_⟩
  intro y hy
  by_contra off
  exact (mem_erase.mp hy).1 (mem_singleton.mp (h ▸ (mem_sdiff.mpr ⟨(mem_erase.mp hy).2,off⟩ : y∈D\S)))

/-- Deleting one vertex covers every induced edge among the six exterior
non-neighbours of the centre (including the centre itself). -/
theorem star (tri : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (a : V) (deg : G.degree a=8) (three : (twins G a).card=3)
    (m : edgesOn G (exterior G a)=22) {p : V} (pb : p∈exterior G a)
    (dp : (mask G (exterior G a) p).card=5) (gp : G.degree p=8) :
    let B := exterior G a
    let D := B\mask G B p
    ∃ v∈D,v≠p ∧ ∀ i∈D,∀ j∈D,G.Adj i j → i=v ∨ j=v := by
  classical
  obtain ⟨U,_,lo,all⟩ := rows G tri order mass cap a deg three m pb dp gp
  obtain ⟨u,hu⟩ := card_pos.mp (show 0<U.card by omega)
  obtain ⟨pin,v,vm,eq⟩ := all u hu
  refine ⟨v,vm,((mem_erase.mp (eq ▸ pin)).1).symm,?_⟩
  intro i im j jm edge
  by_contra! h
  have hi := eq.symm ▸ mem_erase.mpr ⟨h.1,im⟩
  have hj := eq.symm ▸ mem_erase.mpr ⟨h.2,jm⟩
  exact neighbor_independent G tri u i j (mem_inter.mp hi).1 (mem_inter.mp hj).1 edge

#print axioms rows
#print axioms star
end Erdos23AdjacentNine.CentreCover22
