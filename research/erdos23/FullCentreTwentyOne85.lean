import FullTripleTwentyOne85

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FullCentreTwentyOne85
open FiveTotals16 (edgesOn)
open TripleExteriorFrame85 (exterior)
open TwinRegion85 (twins)
open ExteriorRowMove85 (fiber)
open private N symN from Deficit85
open private mask Independent neighbor_independent from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- A globally full exterior degree-five vertex meets three full rows on A.
If the six vertices outside its exterior neighbourhood had two edges then
these rows would all be identical. -/
theorem one_edge (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (many : 14≤(univ.image (N G)).card) (a : V) (deg : G.degree a=8)
    (three : (twins G a).card=3) (bad : ¬∃ f : V → Bool,lossOn G univ f≤34)
    {p : V} (pb : p∈exterior G a) (gp : G.degree p=8) (dp : (mask G (exterior G a) p).card=5) :
    let B := exterior G a
    let X := mask G B p
    let D := B\X
    edgesOn G D≤1 ∧ ((∀ x∈X,(mask G B x).card≠5) →
      edgesOn G D=1 ∧ ∀ x∈X,(mask G B x).card=4) := by
  classical
  let A := N G a
  let B := exterior G a
  let X := mask G B p
  let D := B\X
  let J := mask G A p
  have F := TripleExteriorFrame85.frame G sat.prop order mass a deg three
  obtain ⟨rows,_,ceiling,_,_⟩ := FullTripleTwentyOne85.profile G sat order mass cap many a deg three bad
  have jb : J⊆A := inter_subset_right
  have t := F.degreeB p pb
  rw [gp,dp] at t
  have j3 : J.card=3 := by change 8=J.card+5 at t; omega
  have six : D.card=6 := by rw [show D=B\X from rfl,card_sdiff_of_subset (show X⊆B from inter_subset_right),F.sizeB,dp]
  have ind (u) : Independent G (mask G B u) := fun i im j jm =>
    neighbor_independent G sat.prop u i j (mem_inter.mp im).1 (mem_inter.mp jm).1
  have inside (u) (uj : u∈J) : mask G B u⊆D := by
    have pin : p∈mask G B u := mem_inter.mpr ⟨symN G (mem_inter.mp uj).1,pb⟩
    exact fun x xm => mem_sdiff.mpr ⟨(mem_inter.mp xm).2,fun h =>
      ind u p pin x xm ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1)⟩
  have small : edgesOn G D≤1 := by
    by_contra! two
    obtain ⟨u,uj⟩ := card_pos.mp (show 0<J.card by omega)
    let S := mask G B u
    have sc : S.card=5 := (rows u (jb uj)).2
    obtain ⟨r,one⟩ := card_eq_one.mp (show (D\S).card=1 by rw [card_sdiff_of_subset (inside u uj),six,sc])
    have rm := mem_sdiff.mp (one.symm ▸ mem_singleton_self r : r∈D\S)
    have same : S=D.erase r := eq_of_subset_of_card_le
      (fun x xm => mem_erase.mpr ⟨fun e => rm.2 (e ▸ xm),inside u uj xm⟩)
      (by rw [card_erase_of_mem rm.1,six,sc])
    have ir : Independent G (D.erase r) := same ▸ ind u
    have sub : J⊆fiber G A B S := by
      intro y h
      exact mem_filter.mpr ⟨jb h,(TwinHubBudget22.full_row G rm.1 six two ir (inside y h)
        (ind y) (rows y (jb h)).2).trans same.symm⟩
    have bound := (card_le_card sub).trans (FullRowDiversity22.copies G sat order mass cap many a deg three bad S sc)
    omega
  refine ⟨small,?_⟩
  intro no
  have xb : X⊆B := inter_subset_right
  have bound (x) (xm : x∈X) : (mask G B x).card≤4 := by
    have hi := ceiling x (xb xm)
    have ne : (mask G B x).card≠5 := no x xm
    change (mask G B x).card≤5 at hi; omega
  have ix : Independent G X := fun i hi j hj => neighbor_independent G sat.prop p i j (mem_inter.mp hi).1 (mem_inter.mp hj).1
  have count := FiveSets23.independent_volume G B X xb ix
  rw [FullTripleTwentyOne85.remaining G sat order mass cap many a deg three bad] at count
  change edgesOn G D+(∑ x∈X,(mask G B x).card)=21 at count
  have max := sum_le_sum bound
  rw [sum_const,Nat.nsmul_eq_mul,dp] at max
  change edgesOn G D=1 ∧ ∀ x∈X,(mask G B x).card=4
  refine ⟨by omega,(sum_eq_sum_iff_of_le bound).mp ?_⟩
  rw [sum_const,Nat.nsmul_eq_mul,dp]; omega

#print axioms one_edge
end Erdos23AdjacentNine.FullCentreTwentyOne85
