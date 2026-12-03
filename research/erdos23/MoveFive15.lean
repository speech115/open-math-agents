import ThreeOuterStar15
open SimpleGraph Finset
open scoped Classical
namespace Erdos23AdjacentNine.MoveFive15
open TripleWing15 OuterRows15
open FiveTotals16 (edgesOn)
open private N from Deficit85
open private mask mask_add neighbor_independent loss_by_sides general_cut volume_union internal_sum FiveHighParts.induced_volume from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Exact cost of moving one vertex into a colour class. -/
theorem switch (W : Finset V) {v} (off : v∉W) :
    lossOn G univ (fun x => decide (x∈insert v W))+2*G.degree v =
      lossOn G univ (fun x => decide (x∈W))+4*(mask G W v).card := by
  classical
  let Z := (insert v W)ᶜ
  have vz : v∉Z := fun h => mem_compl.mp h (mem_insert_self _ _)
  have eq : Z∪{v}=Wᶜ := by
    ext i; simp only [Z,mem_union,mem_singleton,mem_compl,mem_insert]
    by_cases h : i=v
    · subst i; simp [off]
    · simp [h]
  have left := volume_union G W {v} (disjoint_singleton_right.mpr off)
  have right := volume_union G Z {v} (disjoint_singleton_right.mpr vz)
  rw [union_singleton,sum_singleton,sum_singleton] at left
  rw [eq,sum_singleton,sum_singleton] at right
  have split := mask_add G v W Wᶜ disjoint_compl_right
  have old : mask G Wᶜ v=mask G Z v := by
    rw [←eq]; ext i
    simp only [mask,mem_inter,mem_union,mem_singleton]
    exact ⟨fun m => ⟨m.1,m.2.resolve_right (fun e => ((G.mem_neighborFinset _ _).mp m.1).ne e.symm)⟩,
      fun m => ⟨m.1,.inl m.2⟩⟩
  rw [union_compl,show mask G univ v=N G v from inter_univ _,G.card_neighborFinset_eq_degree,old] at split
  rw [loss_by_sides,loss_by_sides]
  change (∑ x∈insert v W,(mask G (insert v W) x).card)+(∑ x∈Z,(mask G Z x).card)+_=_
  omega

variable {a b p : V} (K : Config G a b p)
include K
/-- The boundary of the two wings consists of thirty edges to the two
triples and all the edges from D except its internal edges. -/
theorem wing_identity :
    lossOn G univ (fun x => decide (x∈wings G a b))+2*(∑ v∈outer G a b,G.degree v)=110+4*edgesOn G (outer G a b) := by
  classical
  let D := outer G a b
  let W := wings G a b
  have swap : outer G b a=D := by simp only [D,outer,union_comm (N G b) (N G a)]
  have sideRow {u v w : V} (S : Side G u v) (ww : w∈wing G u v) :
      (N G w\wings G u v).card=3+(mask G (outer G u v) w).card := by
    have emp : mask G (wing G u v) w=∅ := eq_empty_iff_forall_notMem.mpr (by
      intro j m
      exact neighbor_independent G K.sat.prop u w j (mem_sdiff.mp ww).1 (mem_sdiff.mp (mem_inter.mp m).2).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1))
    have row : N G w∩wings G u v=mask G (wing G v u) w := by
      change N G w∩(wing G u v∪wing G v u)=_
      rw [inter_union_distrib_left,show N G w∩wing G u v=∅ from emp,empty_union]; rfl
    have h := card_sdiff_add_card_inter (N G w) (wings G u v)
    rw [row,G.card_neighborFinset_eq_degree,S.wingDegree w ww] at h; omega
  have row (x) (xw : x∈W) : (N G x\W).card=3+(mask G D x).card := by
    rcases mem_union.mp xw with l|r
    · exact sideRow (left G K) l
    · have h := sideRow (right G K) r
      rw [swap,show wings G b a=W from union_comm _ _] at h; exact h
  have cut := general_cut G W
  rw [sum_congr (s₁:=W) rfl row,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,
    show W.card=10 from ten G K,internal_sum G W D,K.mass] at cut
  have part (v) (vd : v∈D) : G.degree v=(mask G W v).card+(mask G D v).card := by
    have h := (left G K).outerDegree v vd
    rw [←mask_add G v _ _ (separated G K)] at h; exact h
  have inside := sum_congr (s₁:=D) rfl part
  rw [sum_add_distrib,show (∑ v∈D,(mask G D v).card)=2*edgesOn G D from FiveHighParts.induced_volume G D] at inside
  change lossOn G univ (fun x => decide (x∈W))+2*(∑ v∈D,G.degree v)=110+4*edgesOn G D
  omega

/-- In the three-neighbour case, moving p to the common wing colour
forces the remaining sixteen vertices outside D all to have degree eight.
The resulting cut loses exactly eighteen undirected edges. -/
theorem tight (count : (mask G (outer G a b) p).card=3) :
    (∀ x∉outer G a b,G.degree x=8) ∧
      lossOn G univ (fun x => decide (x∈insert p (wings G a b)))=36 := by
  classical
  let D := outer G a b
  let W := wings G a b
  have off : p∉W := fun w => Finset.disjoint_left.mp (wings_disjoint G) w (remote G K)
  have deg := (left G K).outerDegree p (remote G K)
  rw [←mask_add G p _ _ (separated G K),count,K.dp] at deg
  have two : (mask G W p).card=2 := by change 5=(mask G W p).card+3 at deg; omega
  have move := switch G W off
  rw [K.dp,two] at move
  have original := wing_identity G K
  rw [ThreeOuterStar15.edge_count G K count] at original
  change lossOn G univ (fun x => decide (x∈W))+2*(∑ v∈D,G.degree v)=110+4*3 at original
  have no : ¬lossOn G univ (fun x => decide (x∈insert p W))≤34 := fun h => K.bad ⟨_,h⟩
  have global := sum_add_sum_compl D (fun x => G.degree x)
  rw [G.sum_degrees_eq_twice_card_edges,K.mass] at global
  have sz : Dᶜ.card=16 := by rw [card_compl,K.order,show D.card=6 from six G K]
  have hi := sum_le_sum (s:=Dᶜ) (fun x _ => K.cap x)
  rw [sum_const,Nat.nsmul_eq_mul,sz] at hi
  have exactSum : (∑ x∈Dᶜ,G.degree x)=128 := by omega
  refine ⟨?_,by change lossOn G univ (fun x => decide (x∈insert p W))=36; omega⟩
  intro x xd
  have xm : x∈Dᶜ := mem_compl.mpr xd
  have sum := sum_erase_add Dᶜ (fun v => G.degree v) xm
  have other := sum_le_sum (s:=Dᶜ.erase x) (fun v _ => K.cap v)
  rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem xm,sz] at other
  have cap := K.cap x; omega

#print axioms switch
#print axioms wing_identity
#print axioms tight
end Erdos23AdjacentNine.MoveFive15
