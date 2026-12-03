import FiveQuotient16

/-! A second seven-trace multiset has four singleton vertices with
pairwise intersecting traces. An independent triple class and pair
class avoiding those traces supply five more vertices. -/
open Finset SimpleGraph
namespace Erdos23AdjacentNine.FiveIndependent16
open FiveBlock16 (Label Trace Side weight demand)
open FiveLowModel16 (Labels trace seen size)
open private sees weight_sum from FiveLowModel16
open FiveQuotient16 (core core_pair volume)
open SixteenExchange (lows fullRows uniques)
open FourCatalog16 (allOn)
open private allOn_iff from FourCatalog16
open private neighbor_independent from AdjacentNine

open scoped Classical in
/-- Independently selected full vertices may be augmented by every
vertex of each disjoint, mutually nonadjacent repeated class. -/
theorem mixed_independent_bound {V : Type*} [Fintype V] (G : SimpleGraph V) (M : Labels G)
    (T : Trace) (S : Finset V) (full : S⊆fullRows G) (quiet : G.IsIndepSet (S : Set V))
    (avoid : ∀ x∈S,Disjoint T (trace G M x))
    (classes : ∀ i∈T,∀ j∈T,¬G.Adj (M.rep i) (M.rep j)) : weight T+S.card≤G.indepNum := by
  classical
  let P := (uniques G)ᶜ
  let F := P.filter fun x => M.label x∈T
  have part := sum_card_fiberwise_eq_card_filter P T M.label
  rw [sum_congr rfl (fun j _ => M.count j),weight_sum] at part
  have fc : weight T=F.card := part
  have apart (x) (xs : x∈S) (y) (yf : y∈F) (h : G.Adj x y) : False :=
    Finset.disjoint_left.mp (avoid x xs) (mem_filter.mp yf).2
      ((sees G M x y (mem_filter.mp yf).1).mpr ((G.mem_neighborFinset _ _).mpr h))
  have within (x) (xf : x∈F) (y) (yf : y∈F) (h : G.Adj x y) : False := by
    have xy := (G.mem_neighborFinset _ _).mpr h
    rw [M.same_row _ (mem_filter.mp xf).1] at xy
    have yx := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp xy).symm
    rw [M.same_row _ (mem_filter.mp yf).1] at yx
    exact classes _ (mem_filter.mp xf).2 _ (mem_filter.mp yf).2 ((G.mem_neighborFinset _ _).mp yx).symm
  have dis : Disjoint F S := Finset.disjoint_left.mpr fun x xf xs =>
    mem_compl.mp (mem_filter.mp xf).1 (mem_sdiff.mp (full xs)).1
  have ind : G.IsIndepSet ((F∪S : Finset V) : Set V) := by
    intro x xm y ym ne
    rcases mem_union.mp xm with xf|xs <;> rcases mem_union.mp ym with yf|ys
    · exact within x xf y yf
    · exact fun h => apart y ys x xf h.symm
    · exact apart x xs y yf
    · exact quiet xs ys ne
  have bound := ind.card_le_indepNum
  change (F∪S).card≤G.indepNum at bound
  rwa [card_union_of_disjoint dis,←fc] at bound

def secondTrace : Fin 7 → Trace := ![{0},{1},{2,3},{0,4},{2,4},{3,4},{2,3,4}]
private def chosen : Finset (Fin 7) := {2,4,5,6}
private def classPair : Trace := {0,1}
private def candidates : Side := {{0,1},{0,2},{0,3},{1,2},{1,3},{1,4}}
private def triangle (C : Side) (j : Label) : Prop :=
  ({0,1} : Trace)∈C ∧ ({0,j} : Trace)∈C ∧ ({1,j} : Trace)∈C
private instance (C : Side) (j : Label) : Decidable (triangle C j) := by unfold triangle; infer_instance

private theorem allowed : ∀ i j : Label,i≠j → (∀ a : Fin 7,¬(i∈secondTrace a ∧ j∈secondTrace a)) →
    ({i,j} : Trace)∈candidates := by decide +kernel
private theorem forbid (C : Side) (sub : C⊆candidates) (big : 48≤volume C)
    (t2 : ¬triangle C 2) (t3 : ¬triangle C 3) : classPair∉C := by
  have ok : allOn candidates.powerset (fun S => decide
      (48≤volume S → ¬triangle S 2 → ¬triangle S 3 → classPair∉S))=true := by decide +kernel
  exact of_decide_eq_true (allOn_iff.mp ok C (mem_powerset.mpr sub)) big t2 t3
private theorem finite_data : (∑ a : Fin 7,demand (secondTrace a))=14 ∧
    weight classPair=5 ∧ chosen.card=4 ∧
    (∀ a∈chosen,Disjoint classPair (secondTrace a)) ∧
    ∀ a∈chosen,∀ b∈chosen,∃ j : Label,j∈secondTrace a ∧ j∈secondTrace b := by decide +kernel

open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The seven traces of the six-active candidate force either the cut
or an independent set of size nine in a graph of independence number eight. -/
theorem second_trace_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (fun v => G.neighborFinset v)).card=16)
    (p : V) (dp : G.degree p=5) (jc : (((uniques G)ᶜ).image (fun v => G.neighborFinset v)).card=5)
    (M : Labels G) (row : Fin 7 ↪ V) (full : ∀ a,row a∈fullRows G)
    (tr : ∀ a,trace G M (row a)=secondTrace a) : ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  obtain ⟨_,sub,_,_⟩ := ContactBudget85.low_contact_budget_85 G sat order mass cap
    (show 14≤(univ.image (fun i => G.neighborFinset i)).card by omega) p dp bad
  obtain ⟨_,uc,two⟩ := FiveAssigned16.five_classes_two_contacts_85 G sat order mass cap types p dp jc bad
  have inner := FiveQuotient16.singleton_volume G M row full uc cap sub two
  simp only [tr] at inner
  rw [finite_data.1] at inner
  have balance := (FiveTotals16.five_edge_balance_85 G sat order mass cap types p dp jc bad).1
  have vol := FiveQuotient16.core_volume G M
  have big : 48≤volume (core G M) := by omega
  have restrict := FiveQuotient16.core_restrict G M sat.prop row secondTrace tr candidates allowed
  have free (j) : ¬triangle (core G M) j := by
    rintro ⟨a,b,c⟩
    exact neighbor_independent G sat.prop (M.rep 0) _ _
      ((G.mem_neighborFinset _ _).mpr ((core_pair G M _ _).mp a))
      ((G.mem_neighborFinset _ _).mpr ((core_pair G M _ _).mp b)) ((core_pair G M _ _).mp c)
  have no := forbid _ restrict big (free 2) (free 3)
  have nc : ¬G.Adj (M.rep 0) (M.rep 1) := fun h => no ((core_pair G M 0 1).mpr h)
  let S := chosen.map row
  have qs : G.IsIndepSet (S : Set V) := by
    intro x xm y ym _ h
    obtain ⟨a,am,rfl⟩ := mem_map.mp xm
    obtain ⟨b,bm,rfl⟩ := mem_map.mp ym
    obtain ⟨j,ja,jb⟩ := finite_data.2.2.2.2 a am b bm
    have ra := (seen G M _ j).mp ((tr a).symm ▸ ja)
    have rb := (seen G M _ j).mp ((tr b).symm ▸ jb)
    exact neighbor_independent G sat.prop (row a) _ _ ((G.mem_neighborFinset _ _).mpr h) ra ((G.mem_neighborFinset _ _).mp rb)
  have bound := mixed_independent_bound G M classPair S
    (fun _ m => by obtain ⟨a,_,rfl⟩ := mem_map.mp m; exact full a) qs
    (fun _ m => by obtain ⟨a,am,rfl⟩ := mem_map.mp m; rw [tr]; exact finite_data.2.2.2.1 a am)
    (by
      intro i im j jm
      change i∈({0,1} : Trace) at im
      change j∈({0,1} : Trace) at jm
      simp only [mem_insert,mem_singleton] at im jm
      rcases im with rfl|rfl <;> rcases jm with rfl|rfl
      · exact fun h => h.ne rfl
      · exact nc
      · exact fun h => nc h.symm
      · exact fun h => h.ne rfl)
  have sc : S.card=4 := (card_map _).trans finite_data.2.2.1
  rw [finite_data.2.1,sc,Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad] at bound
  omega

#print axioms mixed_independent_bound
#print axioms second_trace_cut_85
end Erdos23AdjacentNine.FiveIndependent16
