import NineCover

open Finset SimpleGraph
namespace Erdos23AdjacentNine.NineCover
open private mask mask_disjoint Independent neighbor_independent residual_edge_frame from AdjacentNine
open private root_sides from BicliqueRoot
open private TwelveResidual.central_pairs from CubicResidual
open private FullCycle.nonroot_budget from FullCycle
open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- With at most nine residual edges and no independent five-set, two
adjacent degree-eight vertices on opposite root sides see complementary
independent four-sets in the residual. -/
theorem adjacent_sevens_sparse_complementary_fours_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let U := (G.neighborFinset u).erase v
    let D := (G.neighborFinset v).erase u
    let J (x : V) := G.neighborFinset x∩F
    (G.induce (F:Set V)).edgeFinset.card≤9 →
    (∀ I⊆F,(∀ a∈I,∀ b∈I,¬G.Adj a b) → I.card≤4) →
    ∃ x∈U,∃ y∈D,G.Adj x y ∧ G.degree x=8 ∧ G.degree y=8 ∧
      (J x).card=4 ∧ (J y).card=4 ∧ Disjoint (J x) (J y) ∧ J x∪J y=F := by
  classical
  intro F U D J size alpha
  let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
  let K := ({u,v}:Finset V)ᶜ
  let wide (S : Finset V) := S.filter (fun x => (J x).card=4)
  let low (S : Finset V) := (wide S).filter (fun x => G.degree x≠8)
  let reg (S : Finset V) := wide S\low S
  obtain ⟨join,sep,uc,dc,_,_⟩ := root_sides G sat.prop uv du dv
  change U∪D=C at join
  change Disjoint U D at sep
  have wsub (S) : wide S⊆S := filter_subset ..
  have lsub (S) : low S⊆wide S := filter_subset ..
  have rsub (S) : reg S⊆wide S := sdiff_subset
  have regular (S x) (h : x∈reg S) : G.degree x=8 := by
    by_contra no
    exact (mem_sdiff.mp h).2 (mem_filter.mpr ⟨rsub S h,no⟩)
  have width (x) : (J x).card≤4 := alpha (J x) inter_subset_right (by
    intro a am b bm
    exact neighbor_independent G sat.prop x a b (mem_inter.mp am).1 (mem_inter.mp bm).1)
  have widths (S : Finset V) (mem : S∈({U,D}:Finset (Finset V))) (sc : S.card=6) : 4≤(wide S).card := by
    have total := (TwelveResidual.adjacent_sevens_wide_rows_86 G sat order mass cap uv du dv S mem).1
    change 31≤(G.induce (F:Set V)).edgeFinset.card+∑ i∈S,(J i).card at total
    have lowWidth (x) (xm : x∈S\wide S) : (J x).card≤3 := by
      have ne : (J x).card≠4 := fun h => (mem_sdiff.mp xm).2 (mem_filter.mpr ⟨(mem_sdiff.mp xm).1,h⟩)
      have := width x; omega
    have upper := sum_le_sum lowWidth
    have exactWidth := sum_congr (s₁:=wide S) rfl (fun x xm => (mem_filter.mp xm).2)
    change (∑ x∈wide S,(J x).card)=∑ _x∈wide S,4 at exactWidth
    have sideSum := sum_union (f:=fun x => (J x).card) (disjoint_sdiff.symm : Disjoint (S\wide S) (wide S))
    rw [sdiff_union_of_subset (wsub S),exactWidth] at sideSum
    rw [sum_const,Nat.nsmul_eq_mul] at sideSum upper
    rw [card_sdiff_of_subset (wsub S),sc] at upper
    omega
  have au := widths U (by simp) uc
  have ad := widths D (by simp) dc
  have apart := sep.mono ((lsub U).trans (wsub U)) ((lsub D).trans (wsub D))
  have ck : C⊆K := fun _ h => mem_compl.mpr (mem_sdiff.mp h).2
  have ls : low U∪low D⊆K := (union_subset_union ((lsub U).trans (wsub U)) ((lsub D).trans (wsub D))).trans (join.symm ▸ ck)
  have budget := FullCycle.nonroot_budget G order mass cap uv du dv K disjoint_compl_right
  have counted (x) (xm : x∈low U∪low D) : 1≤8-G.degree x := by
    have ne : G.degree x≠8 := (mem_union.mp xm).elim (fun h => (mem_filter.mp h).2) (fun h => (mem_filter.mp h).2)
    have := cap x; omega
  have paid := (sum_le_sum counted).trans ((sum_le_sum_of_subset (f:=fun x => 8-G.degree x) ls).trans budget)
  rw [sum_const,Nat.nsmul_eq_mul,mul_one,card_union_of_disjoint apart] at paid
  obtain ⟨rowU,rowD⟩ := TwelveResidual.central_pairs G sat cap uv du dv
  have rc (S) : (reg S).card=(wide S).card-(low S).card := card_sdiff_of_subset (lsub S)
  have both : ∃ x∈reg U,∃ y∈reg D,G.Adj x y := by
    by_contra! off
    have misses (S T : Finset V)
        (row : ∀ x∈S,(T\G.neighborFinset x).card+1=(J x).card+(8-G.degree x))
        (avoid : ∀ x∈reg S,∀ y∈reg T,¬G.Adj x y) (x) (xm : x∈reg S) :
        reg T⊆T\G.neighborFinset x ∧ (T\G.neighborFinset x).card=3 := by
      have m := rsub S xm
      have wx : (J x).card=4 := (mem_filter.mp m).2
      have h := row x (wsub S m)
      rw [wx,regular S x xm] at h
      refine ⟨fun y ym => mem_sdiff.mpr ⟨wsub T (rsub T ym),fun e => avoid x xm y ym ((G.mem_neighborFinset _ _).mp e)⟩,by omega⟩
    have nru := rc U
    have nrd := rc D
    obtain ⟨x,xm⟩ := card_pos.mp (show 0<(reg U).card by omega)
    obtain ⟨y,ym⟩ := card_pos.mp (show 0<(reg D).card by omega)
    have mU := misses U D rowU off x xm
    have mD := misses D U rowD (fun b bm a am ba => off a am b bm ba.symm) y ym
    have lu := card_le_card mD.1
    have ld := card_le_card mU.1
    have one : (low D).card=1 := by omega
    obtain ⟨z,zOnly⟩ := card_eq_one.mp one
    have zl : z∈low D := zOnly ▸ mem_singleton_self _
    have zd := (mem_filter.mp zl).2
    have zw := lsub D zl
    have zwide : (J z).card=4 := (mem_filter.mp zw).2
    have all : reg U⊆G.neighborFinset z∩U := by
      intro a am
      obtain ⟨fixed,three⟩ := misses U D rowU off a am
      have equal := eq_of_subset_of_card_le fixed (show (D\G.neighborFinset a).card≤(reg D).card by omega)
      have za : z∈G.neighborFinset a := by
        by_contra no
        have inReg := equal.symm ▸ (mem_sdiff.mpr ⟨wsub D zw,no⟩ : z∈D\G.neighborFinset a)
        exact (mem_sdiff.mp inReg).2 zl
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp za).symm,wsub U (rsub U am)⟩
    have lower := card_le_card all
    have h := rowD z (wsub D zw)
    change (U\G.neighborFinset z).card+1=(J z).card+(8-G.degree z) at h
    rw [card_sdiff,uc,zwide] at h
    have := cap z
    omega
  obtain ⟨x,xm,y,ym,xy⟩ := both
  have wx : (J x).card=4 := (mem_filter.mp (rsub U xm)).2
  have wy : (J y).card=4 := (mem_filter.mp (rsub D ym)).2
  have dis : Disjoint (J x) (J y) := mask_disjoint G sat.prop F xy
  have fc : F.card=8 := (residual_edge_frame G sat.prop order cap uv du dv).1
  exact ⟨x,wsub U (rsub U xm),y,wsub D (rsub D ym),xy,regular U x xm,regular D y ym,wx,wy,dis,
    eq_of_subset_of_card_le (union_subset inter_subset_right inter_subset_right) (by
      rw [card_union_of_disjoint dis,wx,wy,fc])⟩
#print axioms adjacent_sevens_sparse_complementary_fours_86
end Erdos23AdjacentNine.NineCover
