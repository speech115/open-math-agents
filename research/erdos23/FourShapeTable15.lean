import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Data.Fin.VecNotation

/-! A six-bit check classifies graphs on four vertices. The tables encode
edges in the order 01, 02, 03, 12, 13, 23. -/
namespace Erdos23AdjacentNine.FourShapeTable15

abbrev Label := Fin 4
abbrev Word := Bool × Bool × Bool × Bool × Bool × Bool

def edge (u : Word) (i j : Label) : Bool :=
  match i.val,j.val with
  | 0,1 | 1,0 => u.1
  | 0,2 | 2,0 => u.2.1
  | 0,3 | 3,0 => u.2.2.1
  | 1,2 | 2,1 => u.2.2.2.1
  | 1,3 | 3,1 => u.2.2.2.2.1
  | 2,3 | 3,2 => u.2.2.2.2.2
  | _,_ => false

/-- A matching, a two-edge path and an isolate, a four-vertex path,
and a four-cycle, respectively. -/
def shape (k : Fin 4) : Word :=
  ![(true,false,false,false,false,true),(true,false,false,true,false,false),
    (true,false,false,true,false,true),(true,false,true,true,false,true)] k

private def allowed (u : Word) :=
  (∀ i j k,edge u i j=true → edge u j k=true → edge u i k=false) ∧
  (∀ i,(Finset.univ.filter fun j => edge u i j=true).card≤2) ∧
  (∀ i j,i≠j → (∃ k,edge u i k=true) ∨ (∃ k,edge u j k=true))

private def witness : Word → Fin 4 × (Label → Label)
  | (false,false,false,false,true,true) => (1,![1,3,2,0])
  | (false,false,false,true,false,true) => (1,![1,2,3,0])
  | (false,false,false,true,true,false) => (1,![2,1,3,0])
  | (false,false,true,false,false,true) => (1,![0,3,2,1])
  | (false,false,true,false,true,false) => (1,![0,3,1,2])
  | (false,false,true,true,false,false) => (0,![0,3,1,2])
  | (false,false,true,true,false,true) => (2,![0,3,2,1])
  | (false,false,true,true,true,false) => (2,![0,3,1,2])
  | (false,true,false,false,false,true) => (1,![0,2,3,1])
  | (false,true,false,false,true,false) => (0,![0,2,1,3])
  | (false,true,false,false,true,true) => (2,![0,2,3,1])
  | (false,true,false,true,false,false) => (1,![0,2,1,3])
  | (false,true,false,true,true,false) => (2,![0,2,1,3])
  | (false,true,true,false,false,false) => (1,![2,0,3,1])
  | (false,true,true,false,true,false) => (2,![1,3,0,2])
  | (false,true,true,true,false,false) => (2,![1,2,0,3])
  | (false,true,true,true,true,false) => (3,![0,2,1,3])
  | (true,false,false,false,false,true) => (0,![0,1,2,3])
  | (true,false,false,false,true,false) => (1,![0,1,3,2])
  | (true,false,false,false,true,true) => (2,![0,1,3,2])
  | (true,false,false,true,false,false) => (1,![0,1,2,3])
  | (true,false,false,true,false,true) => (2,![0,1,2,3])
  | (true,false,true,false,false,false) => (1,![1,0,3,2])
  | (true,false,true,false,false,true) => (2,![1,0,3,2])
  | (true,false,true,true,false,false) => (2,![2,1,0,3])
  | (true,false,true,true,false,true) => (3,![0,1,2,3])
  | (true,true,false,false,false,false) => (1,![1,0,2,3])
  | (true,true,false,false,false,true) => (2,![1,0,2,3])
  | (true,true,false,false,true,false) => (2,![2,0,1,3])
  | (true,true,false,false,true,true) => (3,![0,1,3,2])
  | _ => (0,id)

private instance (u : Word) : Decidable (allowed u) := by unfold allowed; infer_instance

private def certificate (u : Word) : Prop :=
  if allowed u then
    Function.Injective (witness u).2 ∧
      ∀ i j,edge u ((witness u).2 i) ((witness u).2 j)=edge (shape (witness u).1) i j
  else True

private instance (u : Word) : Decidable (certificate u) := by
  unfold certificate
  split
  · unfold Function.Injective; infer_instance
  · infer_instance

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2400000 in
private theorem checked : ∀ a b c d e f : Bool,certificate (a,b,c,d,e,f) := by decide +kernel

theorem classify (u : Word)
    (tri : ∀ i j k,edge u i j=true → edge u j k=true → edge u i k=false)
    (degree : ∀ i,(Finset.univ.filter fun j => edge u i j=true).card≤2)
    (isolates : ∀ i j,i≠j → (∃ k,edge u i k=true) ∨ (∃ k,edge u j k=true)) :
    ∃ (k : Fin 4) (f : Label → Label),Function.Bijective f ∧
      ∀ i j,edge u (f i) (f j)=edge (shape k) i j := by
  obtain ⟨a,b,c,d,e,g⟩ := u
  have h := checked a b c d e g
  have ok : allowed (a,b,c,d,e,g) := ⟨tri,degree,isolates⟩
  rw [certificate,if_pos ok] at h
  exact ⟨_,_,(Finite.injective_iff_bijective).mp h.1,h.2⟩

#print axioms classify
end Erdos23AdjacentNine.FourShapeTable15
