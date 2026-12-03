import FiveAssigned16

/-! Opposite low pairs among seven full singleton vertices for a single
triple (label zero) and four pair classes. -/
open Finset
namespace Erdos23AdjacentNine.FiveBlock16
open FourCatalog16 (allOn)
open private allOn_iff from FourCatalog16
abbrev Label := Fin 5
abbrev Trace := Finset Label
abbrev Side := Finset Trace
def weight (t : Trace) := 2*t.card + if 0∈t then 1 else 0
def demand (t : Trace) := 6-weight t
def partners (t : Trace) (S : Side) := (S.filter fun u => Disjoint t u).card
def sideEdges (S : Side) := ∑ t∈S,demand t
def exactSide (X Y : Side) := ∀ t∈X,weight t<6 ∧ demand t=partners t Y

/-- Counts of vertices on the smaller and larger sides and edges between them. -/
def shape (k h e : ℕ) : Prop :=
  (k=0 ∧ h=0 ∧ e=0) ∨ (k=1 ∧ h=2 ∧ e=2) ∨ (k=2 ∧ h=2 ∧ e=3) ∨
  (k=2 ∧ h=4 ∧ (e=4 ∨ e=5 ∨ e=7)) ∨ (k=3 ∧ h=3 ∧ e=4) ∨
  (k=3 ∧ h=4 ∧ (e=5 ∨ e=6))
instance (k h e : ℕ) : Decidable (shape k h e) := by unfold shape; infer_instance

private def alphabet : List Trace := [∅,{0},{1},{2},{3},{4},{0,1},{0,2},{0,3},{0,4},
  {1,2},{1,3},{1,4},{2,3},{2,4},{3,4}]
private theorem coverage : ∀ t : Trace,weight t<6 → t∈alphabet := by decide +kernel

private def choose : ℕ → List Trace → (Side → Bool) → Bool
  | 0,_,f => f ∅
  | _+1,[],_ => true
  | k+1,t::ts,f => choose (k+1) ts f && choose k ts (fun X => f (insert t X))
termination_by n ts _ => (ts.length,n)

private theorem from_choose (n : ℕ) (ts : List Trace) (f : Side → Bool) (ok : choose n ts f=true)
    (X : Side) (card : X.card=n) (sub : ∀ x∈X,x∈ts) : f X=true := by
  induction ts generalizing n f X with
  | nil =>
    have em : X=∅ := eq_empty_iff_forall_notMem.mpr (fun t tm => List.not_mem_nil (sub t tm))
    subst X; simp only [card_empty] at card; subst n; simpa only [choose] using ok
  | cons t ts ih =>
    cases n with
    | zero => rw [card_eq_zero.mp card]; simpa only [choose] using ok
    | succ n =>
      rw [choose,Bool.and_eq_true] at ok
      by_cases tm : t∈X
      · have res := ih n _ ok.2 (X.erase t) (by rw [card_erase_of_mem tm,card]; omega)
          (fun y ym => (List.mem_cons.mp (sub y (mem_of_mem_erase ym))).resolve_left (ne_of_mem_erase ym))
        simpa only [insert_erase tm] using res
      · apply ih _ _ ok.1 X card
        intro y ym; exact (List.mem_cons.mp (sub y ym)).resolve_left (fun eq => tm (eq ▸ ym))

private def options (X : Side) := alphabet.toFinset.filter fun t => demand t=partners t X
private def test (k : ℕ) (X : Side) := allOn (options X).powerset fun Y =>
  !decide (k≤Y.card ∧ k+Y.card≤7) ||
    !allOn X (fun t => decide (demand t=partners t Y)) || decide (shape k Y.card (sideEdges X))

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
private theorem table : ∀ k : Fin 3, choose (k.val+1) alphabet (test (k.val+1))=true := by
  intro k; fin_cases k <;>
    simp only [alphabet,choose,Bool.and_true,Bool.true_and,Bool.and_eq_true]
  all_goals repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

theorem oriented_shapes (X Y : Side) (xy : X.card≤Y.card) (room : X.card+Y.card≤7)
    (ax : exactSide X Y) (ay : exactSide Y X) : shape X.card Y.card (sideEdges X) := by
  by_cases em : X=∅
  · subst X
    have eq : Y=∅ := eq_empty_iff_forall_notMem.mpr (by
      intro t tm; obtain ⟨w,h⟩ := ay t tm; simp [partners,demand] at h; omega)
    subst Y; exact Or.inl ⟨rfl,rfl,by simp [sideEdges]⟩
  have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr em)
  let k : Fin 3 := ⟨X.card-1,by omega⟩
  have eq : k.val+1=X.card := by dsimp [k]; omega
  have data := table k
  rw [eq] at data
  have res := from_choose X.card alphabet _ data X rfl (fun t tm => coverage t (ax t tm).1)
  have opts : Y⊆options X := fun t tm => mem_filter.mpr ⟨List.mem_toFinset.mpr (coverage t (ay t tm).1),(ay t tm).2⟩
  have y := allOn_iff.mp res Y (mem_powerset.mpr opts)
  have deg : allOn X (fun t => decide (demand t=partners t Y))=true := allOn_iff.mpr (fun t tm => decide_eq_true (ax t tm).2)
  simpa [xy,room,deg] using y

#print axioms oriented_shapes
end Erdos23AdjacentNine.FiveBlock16
