import FourFinish16

/-! Low-side degree bounds when at least one repeated class is assigned
to a singleton with one low neighbour. -/
open Finset SimpleGraph
namespace Erdos23AdjacentNine.AssignedSides16
open SixteenExchange
open FourCatalog16 (allOn)
open private allOn_iff from FourCatalog16

private def base {n} (T t : Trace n) := 2*t.card+(t∩T).card
private def neighbours {n} (X : Side n) (t : Trace n) := (X.filter fun u => Disjoint t u).card
private def pool {n} (T : Trace n) (j : Fin n) (k : ℕ) : Side n :=
  univ.filter fun t => j∉t ∧ base T t<6 ∧ 6≤base T t+k
private def supported {n} (T : Trace n) (X Y : Side n) : Bool :=
  allOn X fun t => decide (6≤base T t+neighbours Y t)
private def checkSize {n} (T : Trace n) (j : Fin n) (room k : ℕ) : Bool :=
  allOn ((pool T j (room-k)).powersetCard k) fun X =>
    let options := (pool T j k).filter fun t => 6≤base T t+neighbours X t
    allOn options.powerset fun Y =>
      !decide (k≤Y.card ∧ k+Y.card≤room) || !supported T X Y
private def tested {n} (T : Trace n) (j : Fin n) (room : ℕ) : Bool :=
  (List.range (room/2)).all fun k => checkSize T j room (k+1)

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
private theorem fiveChecks : ∀ a j : Fin 5,tested {a} j 6=true := by
  intro a j; fin_cases a <;> fin_cases j <;> as_aux_lemma => decide +kernel
private theorem sixChecks : ∀ j : Fin 6,tested ∅ j 5=true := by
  intro j; fin_cases j <;> as_aux_lemma => decide +kernel

private theorem no_small_side {n} (T A : Trace n) (j : Fin n) (ja : j∈A) (room : ℕ)
    (test : tested T j room=true) (X Y : Side n) (pos : X.Nonempty) (xy : X.card≤Y.card)
    (bound : X.card+Y.card≤room) (ax : demands T A X Y) (ay : demands T A Y X) : False := by
  have cardX := card_pos.mpr pos
  have stage := List.all_eq_true.mp test (X.card-1) (List.mem_range.mpr (by omega))
  rw [show X.card-1+1=X.card by omega] at stage
  have info (S U : Side n) (ok : demands T A S U) (t) (tm : t∈S) :
      j∉t ∧ base T t<6 ∧ 6≤base T t+neighbours U t := by
    obtain ⟨sep,wt,need⟩ := ok t tm
    have e : weight T A t=base T t := by simp [weight,base,disjoint_iff_inter_eq_empty.mp sep]
    exact ⟨fun m => Finset.disjoint_left.mp sep m ja,e ▸ wt,e ▸ need⟩
  have pol (S U : Side n) (ok : demands T A S U) (k : ℕ) (lim : U.card≤k) : S⊆pool T j k := by
    intro t tm
    obtain ⟨off,wt,h⟩ := info S U ok t tm
    have cap : neighbours U t≤U.card := card_le_card (filter_subset _ _)
    exact mem_filter.mpr ⟨mem_univ _,off,wt,by omega⟩
  have xm : X∈(pool T j (room-X.card)).powersetCard X.card :=
    mem_powersetCard.mpr ⟨pol X Y ax _ (by omega),rfl⟩
  have ym : Y⊆(pool T j X.card).filter (fun t => 6≤base T t+neighbours X t) := by
    intro t tm
    exact mem_filter.mpr ⟨pol Y X ay _ le_rfl tm,(info Y X ay t tm).2.2⟩
  have h := allOn_iff.mp (allOn_iff.mp stage X xm) Y (mem_powerset.mpr ym)
  have supp : supported T X Y=true :=
    allOn_iff.mpr (fun t tm => decide_eq_true (info X Y ax t tm).2.2)
  simp [show X.card≤Y.card ∧ X.card+Y.card≤room from ⟨xy,bound⟩,supp] at h

/-- Positive demand forces both sides to be empty when the four or five
remaining labels are available within the five- or six-vertex budget. -/
theorem no_assigned_sides {n} (T A : Trace n) (jc : n=5 ∨ n=6) (tc : T.card+n=6)
    (non : A.Nonempty) (X Y : Side n) (bound : X.card+Y.card+A.card+n≤12)
    (ax : demands T A X Y) (ay : demands T A Y X) : X=∅ := by
  obtain ⟨j,ja⟩ := non
  have ac := card_pos.mpr (show A.Nonempty from ⟨j,ja⟩)
  have room : X.card+Y.card≤11-n := by omega
  have ok : tested T j (11-n)=true := by
    rcases jc with rfl|rfl
    · obtain ⟨a,eq⟩ := card_eq_one.mp (show T.card=1 by omega)
      rw [eq]; exact fiveChecks a j
    · rw [card_eq_zero.mp (show T.card=0 by omega)]; exact sixChecks j
  by_contra off
  have xp := nonempty_iff_ne_empty.mpr off
  by_cases xy : X.card≤Y.card
  · exact no_small_side T A j ja _ ok X Y xp xy room ax ay
  · have yp : Y.Nonempty := by
      obtain ⟨t,tm⟩ := xp
      have h := (ax t tm).2
      exact card_pos.mp (by have le := card_le_card (filter_subset (fun s => Disjoint t s) Y); omega)
    exact no_small_side T A j ja _ ok Y X yp (by omega) (by omega) ay ax

#print axioms no_assigned_sides

open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- A single-contact original forces all double-contact full singletons
to form an independent set in both remaining sixteen-type profiles. -/
theorem independent_others_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (fun v => G.neighborFinset v)).card=16) (p : V) (dp : G.degree p=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (orig : (originals G).Nonempty) :
    ∀ x∈others G,∀ y∈others G,¬G.Adj x y := by
  classical
  let n := (((uniques G)ᶜ).image (fun v => G.neighborFinset v)).card
  have jc : n=5 ∨ n=6 := by
    rcases FourFinish16.remaining_sixteen_profiles_85 G sat order mass cap types p dp bad with h|h
    · exact Or.inl h.1
    · exact Or.inr h.1
  obtain ⟨D⟩ := exchange_model_85 G sat order mass cap types p dp bad n rfl
  have non : D.assigned.Nonempty := card_pos.mp (D.assigned_count ▸ card_pos.mpr orig)
  intro x xo y yo adj
  have pos : 0<(G.neighborFinset x∩others G).card := card_pos.mpr ⟨y,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr adj,yo⟩⟩
  obtain ⟨X,Y,xt,bound,ax,ay⟩ := D.active_sides x xo pos
  have eq := no_assigned_sides D.triples D.assigned jc D.triple_count non X Y
    (by have oc := D.other_count; have uc := D.unique_count; omega) ax ay
  exact notMem_empty _ (eq ▸ xt)

#print axioms independent_others_85
end Erdos23AdjacentNine.AssignedSides16
