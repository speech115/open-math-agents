import ThreeCommonBound22

open Finset SimpleGraph
namespace Erdos23AdjacentNine.FourCommonBudget22
open ThreeCommonCore22 (V star mem_star)
open TwoFivesEdgeCode22 (Pair free fixed ordered)

def outside : Finset V := {6,7,8}
def outerPairs : Finset Pair := {(6,7),(6,8),(7,8)}

private theorem geometry :
    (∀ z∈free 4,z=(4,5) ∨ z.2∈outside) ∧
    (∀ z∈free 4,z.1∈outside → z∈outerPairs) ∧
    (∀ z∈outerPairs,z.1∈outside ∧ z.1<z.2) ∧
    (∀ z∈fixed 4,z.1∉outside ∧ z.2∉outside) := by
  set_option maxRecDepth 10000 in decide

/-- Double-count the incidences at the three outside vertices. An outer edge has
a second incidence; the edge (4,5) has none. The twelve optional pairs give the baseline. -/
theorem ledger (K : SimpleGraph V) [DecidableRel K.Adj] {R : Finset Pair}
    (sub : R⊆free 4) (size : R.card=12) (code : ordered K=fixed 4∪R) :
    12+(R∩outerPairs).card=(R∩{(4,5)}).card+∑ j∈outside,K.degree j := by
  classical
  let H := R∩{(4,5)}
  let J := R∩outerPairs
  let W := J.image Prod.swap
  let U := outside.biUnion (fun j => star (K.neighborFinset j) j)
  have uc : U.card=∑ j∈outside,K.degree j := by
    rw [show U=outside.biUnion (fun j => star (K.neighborFinset j) j) from rfl,card_biUnion]
    · apply sum_congr rfl
      intro j _
      exact (card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)).trans (K.card_neighborFinset_eq_degree j)
    · intro j _ k _ ne
      exact Finset.disjoint_left.mpr (fun x hx hx' => ne (((mem_star _ _ _).mp hx).2.symm.trans ((mem_star _ _ _).mp hx').2))
  have um (i j : V) : (i,j)∈U ↔ j∈outside ∧ K.Adj i j := by
    constructor
    · intro h
      obtain ⟨k,km,hk⟩ := mem_biUnion.mp h
      obtain ⟨im,eq⟩ := (mem_star _ _ _).mp hk
      change j=k at eq; subst k
      exact ⟨km,((K.mem_neighborFinset _ _).mp im).symm⟩
    · rintro ⟨jm,adj⟩
      exact mem_biUnion.mpr ⟨j,jm,(mem_star _ j _).mpr ⟨(K.mem_neighborFinset _ _).mpr adj.symm,rfl⟩⟩
  have wm (i j : V) : (i,j)∈W ↔ (j,i)∈J := by
    constructor
    · intro h
      obtain ⟨⟨a,b⟩,m,eq⟩ := mem_image.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact m
    · exact fun h => mem_image_of_mem Prod.swap h
  have rwdis : Disjoint R W := by
    apply Finset.disjoint_left.mpr
    rintro ⟨i,j⟩ h w
    have l : i<j := (mem_filter.mp (sub h)).2.1
    have r : j < i := (mem_filter.mp (sub (mem_inter.mp ((wm i j).mp w)).1)).2.1
    exact lt_asymm l r
  have hudis : Disjoint H U := by
    apply Finset.disjoint_left.mpr
    rintro ⟨i,j⟩ h hm
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (mem_singleton.mp (mem_inter.mp h).2)
    exact (by decide : (5:V)∉outside) ((um 4 5).mp hm).1
  have event {i j : V} (h : (i,j)∈R) : K.Adj i j :=
    (mem_filter.mp (code.symm ▸ mem_union_right _ h : (i,j)∈ordered K)).2.2
  have cover : R∪W=H∪U := by
    ext ⟨i,j⟩
    constructor
    · intro h
      rcases mem_union.mp h with r|w
      · rcases geometry.1 _ (sub r) with only|out
        · exact mem_union_left _ (mem_inter.mpr ⟨r,mem_singleton.mpr only⟩)
        · exact mem_union_right _ ((um i j).mpr ⟨out,event r⟩)
      · obtain ⟨r,out⟩ := mem_inter.mp ((wm _ _).mp w)
        exact mem_union_right _ ((um i j).mpr ⟨(geometry.2.2.1 _ out).1,(event r).symm⟩)
    · intro h
      rcases mem_union.mp h with core|u
      · exact mem_union_left _ (mem_inter.mp core).1
      obtain ⟨outsideJ,adj⟩ := (um i j).mp u
      rcases lt_or_gt_of_ne adj.ne with lt|gt
      · have hm : (i,j)∈ordered K := mem_filter.mpr ⟨mem_univ _,lt,adj⟩
        exact mem_union_left _ ((mem_union.mp (code ▸ hm)).resolve_left (fun z => (geometry.2.2.2 _ z).2 outsideJ))
      · have hm : (j,i)∈ordered K := mem_filter.mpr ⟨mem_univ _,gt,adj.symm⟩
        have r := (mem_union.mp (code ▸ hm)).resolve_left (fun z => (geometry.2.2.2 _ z).1 outsideJ)
        exact mem_union_right _ ((wm i j).mpr (mem_inter.mpr ⟨r,geometry.2.1 _ (sub r) outsideJ⟩))
  have wc : W.card=J.card := card_image_of_injective _ Prod.swap_injective
  have count := congrArg Finset.card cover
  rw [card_union_of_disjoint rwdis,card_union_of_disjoint hudis,uc,wc,size] at count
  exact count

/-- At most one edge joins the three outside vertices. Any such edge forces
the two exclusive neighbours to be adjacent and all outside degrees to be four. -/
theorem single (K : SimpleGraph V) [DecidableRel K.Adj] {R : Finset Pair}
    (sub : R⊆free 4) (size : R.card=12) (code : ordered K=fixed 4∪R)
    (degrees : ∀ i : V,i.val<9 → K.degree i≤4) :
    (R∩outerPairs).card≤1 ∧ ((R∩outerPairs).Nonempty →
      K.Adj 4 5 ∧ ∀ i∈outside,K.degree i=4) := by
  classical
  have eq := ledger K sub size code
  have sc : outside.card=3 := by decide
  have small : ∀ i∈outside,i.val<9 := by decide
  have cap : ∀ i∈outside,K.degree i≤4 := fun i h => degrees i (small i h)
  have hi := sum_le_sum cap
  rw [sum_const,Nat.nsmul_eq_mul,sc] at hi
  have core := card_le_card (inter_subset_right : R∩{(4,5)}⊆{(4,5)})
  rw [card_singleton] at core
  refine ⟨by omega,?_⟩
  intro h
  have pos := card_pos.mpr h
  obtain ⟨z,zm⟩ := card_pos.mp (show 0<(R∩{(4,5)}).card by omega)
  obtain rfl := mem_singleton.mp (mem_inter.mp zm).2
  have edge : ((4,5):Pair)∈ordered K := code.symm ▸ mem_union_right _ (mem_inter.mp zm).1
  refine ⟨(mem_filter.mp edge).2.2,?_⟩
  apply (sum_eq_sum_iff_of_le cap).mp
  rw [sum_const,Nat.nsmul_eq_mul,sc]; omega

#print axioms ledger
#print axioms single
end Erdos23AdjacentNine.FourCommonBudget22
