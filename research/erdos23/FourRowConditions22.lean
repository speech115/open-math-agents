import FourRowSlots22

open Finset
namespace Erdos23AdjacentNine.FourRowConditions22
open ThreeCommonCore22 (V)
open FourCommonEdge22 (six)
open FourCommonBudget22 (outside)
open FourRowSlots22 (base cross joined)
def side (rev : Bool) := if rev then outside else six
def mandatory (b rev : Bool) (i : V) : ℕ :=
  if rev then 0 else if i.val<4 ∨ b=true then 2 else 1
def limit (b rev : Bool) (S : Finset V) (i : V) : ℕ :=
  min (4-mandatory b rev i) (if i∈S then ((side (!rev))\S).card else (side (!rev)).card)
def enough (b rev : Bool) (S : Finset V) : Prop := 12≤(∑ i∈side rev,limit b rev S i)+b.toNat
instance (b rev : Bool) (S : Finset V) : Decidable (enough b rev S) := inferInstanceAs (Decidable (_ ≤ _))
def avoids (b : Bool) (S : Finset V) : Prop := ∀ z∈base b,z.1∈S → z.2∉S
instance (b : Bool) (S : Finset V) : Decidable (avoids b S) := by unfold avoids; infer_instance
def covers (b : Bool) (S : Finset V) : Prop := S⊆six → ∀ i∈six\S,∃ j∈S,joined (base b) i j
instance (b : Bool) (S : Finset V) : Decidable (covers b S) := by unfold covers; infer_instance
def family : Finset (Finset V) := {{0,1,2,3,4},{0,1,2,3,5},{6,7,8,9,10}}


end Erdos23AdjacentNine.FourRowConditions22
