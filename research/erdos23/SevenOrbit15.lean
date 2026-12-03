import SevenEdgeProfiles15
import SixCoreOrbit16
open Finset
namespace Erdos23AdjacentNine.SevenOrbit15
open SixTraceLabels15 (Label)
open SixOrbitData16 (Ticket)
open SixOrbitCheck16 (adjacent grow volume)
private def lastPerm : Nat → Equiv.Perm Label
  | 0 => ((Equiv.swap 0 5).trans (Equiv.refl _))
  | 1 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 4).trans ((Equiv.swap 2 5).trans ((Equiv.swap 1 5).trans ((Equiv.swap 0 5).trans (Equiv.refl _))))))
  | 2 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 4).trans ((Equiv.swap 2 3).trans ((Equiv.swap 1 2).trans ((Equiv.swap 0 5).trans (Equiv.refl _))))))
  | 3 => (Equiv.refl _)
  | 4 => ((Equiv.swap 3 4).trans (Equiv.refl _))
  | 5 => ((Equiv.swap 3 4).trans ((Equiv.swap 2 3).trans (Equiv.refl _)))
  | 6 => ((Equiv.swap 3 4).trans ((Equiv.swap 2 3).trans ((Equiv.swap 1 2).trans (Equiv.refl _))))
  | 7 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 5).trans ((Equiv.swap 2 5).trans ((Equiv.swap 0 1).trans (Equiv.refl _)))))
  | 8 => ((Equiv.swap 4 5).trans ((Equiv.swap 2 4).trans ((Equiv.swap 1 3).trans (Equiv.refl _))))
  | 9 => ((Equiv.swap 3 5).trans ((Equiv.swap 1 5).trans ((Equiv.swap 0 2).trans (Equiv.refl _))))
  | 10 => ((Equiv.swap 3 5).trans ((Equiv.swap 2 3).trans ((Equiv.swap 1 2).trans (Equiv.refl _))))
  | 11 => ((Equiv.swap 3 4).trans ((Equiv.swap 1 3).trans (Equiv.refl _)))
  | 12 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 4).trans ((Equiv.swap 2 3).trans ((Equiv.swap 1 2).trans (Equiv.refl _)))))
  | 13 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 4).trans ((Equiv.swap 2 3).trans ((Equiv.swap 1 2).trans ((Equiv.swap 0 1).trans (Equiv.refl _))))))
  | 14 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 5).trans ((Equiv.swap 1 2).trans ((Equiv.swap 0 2).trans (Equiv.refl _)))))
  | 15 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 5).trans ((Equiv.swap 2 3).trans ((Equiv.swap 1 3).trans ((Equiv.swap 0 3).trans (Equiv.refl _))))))
  | 16 => ((Equiv.swap 3 5).trans ((Equiv.swap 2 4).trans ((Equiv.swap 1 4).trans ((Equiv.swap 0 4).trans (Equiv.refl _)))))
  | 17 => ((Equiv.swap 2 5).trans ((Equiv.swap 1 4).trans (Equiv.refl _)))
  | 18 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 4).trans ((Equiv.swap 2 5).trans ((Equiv.swap 1 3).trans (Equiv.refl _)))))
  | 19 => ((Equiv.swap 4 5).trans ((Equiv.swap 2 5).trans ((Equiv.swap 1 2).trans ((Equiv.swap 0 3).trans (Equiv.refl _)))))
  | 20 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 4).trans ((Equiv.swap 2 5).trans ((Equiv.swap 0 4).trans (Equiv.refl _)))))
  | 21 => ((Equiv.swap 3 4).trans ((Equiv.swap 2 5).trans ((Equiv.swap 1 4).trans ((Equiv.swap 0 4).trans (Equiv.refl _)))))
  | _ => Equiv.refl _

private def lastTickets : Array (Array Ticket) := #[
  #[.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count],
  #[.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count],
  #[.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.tri 0 1 5],
  #[.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.tri 0 1 5,.count,.count,.count,.count,.count,.count,.count,.tri 0 1 5,.count,.count,.count,.tri 0 1 5,.count,.tri 0 2 5,.good 0 0,.count],
  #[.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.tri 0 3 5],
  #[.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.tri 0 1 5,.count,.count,.count,.count,.count,.count,.count,.tri 0 1 5,.count,.count,.count,.tri 0 1 5,.count,.tri 0 3 5,.tri 1 2 5,.count],
  #[.count,.count,.count,.count,.count,.count,.count,.tri 0 2 5,.count,.count,.count,.tri 0 3 5,.count,.tri 0 2 5,.tri 1 2 5,.count,.count,.count,.count,.good 1 1,.count,.tri 0 2 5,.tri 1 2 5,.count,.count,.tri 0 3 5,.tri 1 3 5,.count,.good 1 2,.count,.count,.count],
  #[.count,.count,.count,.count,.count,.count,.count,.tri 0 1 5,.count,.count,.count,.tri 0 1 5,.count,.tri 0 2 5,.good 0 3,.count,.count,.count,.count,.tri 0 1 5,.count,.tri 0 2 5,.good 0 4,.count,.count,.tri 0 3 5,.good 0 5,.count,.good 0 6,.count,.count,.count],
  #[.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.tri 0 3 5,.count,.count,.count,.count,.count,.count,.count,.tri 0 4 5,.count,.count,.count,.tri 0 3 5,.count,.tri 0 3 5,.tri 1 2 5,.count],
  #[.count,.count,.count,.count,.count,.count,.count,.tri 0 1 5,.count,.count,.count,.tri 0 1 5,.count,.tri 0 3 5,.tri 1 2 5,.count,.count,.count,.count,.tri 0 1 5,.count,.tri 0 4 5,.tri 1 2 5,.count,.count,.tri 0 3 5,.good 1 7,.count,.good 3 8,.count,.count,.count],
  #[.count,.count,.count,.count,.count,.count,.count,.tri 0 2 5,.count,.count,.count,.tri 1 3 5,.count,.tri 0 2 5,.tri 1 2 5,.count,.count,.count,.count,.tri 0 4 5,.count,.tri 0 2 5,.tri 1 2 5,.count,.count,.tri 0 4 5,.tri 1 3 5,.count,.good 2 9,.count,.count,.count],
  #[.count,.count,.count,.good 0 10,.count,.tri 0 2 5,.tri 1 2 5,.count,.count,.tri 0 3 5,.tri 1 3 5,.count,.good 1 6,.count,.count,.count,.count,.tri 0 4 5,.good 3 6,.count,.good 2 6,.count,.count,.count,.good 2 11,.count,.count,.count,.count,.count,.count,.count],
  #[.count,.good 0 12,.good 0 13,.count,.good 1 14,.count,.count,.count,.good 1 15,.count,.count,.count,.count,.count,.count,.count,.good 1 16,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count],
  #[.count,.count,.count,.good 3 17,.count,.good 3 18,.tri 1 2 5,.count,.count,.tri 0 3 5,.good 3 19,.count,.tri 2 3 5,.count,.count,.count,.count,.tri 0 4 5,.tri 1 4 5,.count,.good 3 20,.count,.count,.count,.good 3 21,.count,.count,.count,.count,.count,.count,.count]]
def width (n : Nat) := if n=6 then 4 else SixOrbitCheck16.width n
def word (n k : Nat) := if n=6 then (#[14411,6539,10635,24971][k]?).getD 0 else SixOrbitCheck16.word n k
def entry (n k r : Nat) := if n=5 then (((lastTickets[k]?).getD #[])[r]?).getD Ticket.count else SixOrbitCheck16.entry n k r
def perm (n a : Nat) := if n=5 then lastPerm a else SixOrbitData16.rename a
def check (n k r : Nat) : Bool :=
  let b := grow n (word n k) r
  match entry n k r with
  | .good next p =>
      decide (next<width (n+1) ∧
        (∀ i : Label,i.val<n+1 → (perm n p i).val<n+1) ∧
        (∀ i j : Label,i.val<n+1 → j.val<n+1 →
          b (perm n p i) (perm n p j)=adjacent (word (n+1) next) i j))
  | .tri i j l => decide (i.val<n+1 ∧ j.val<n+1 ∧ l.val<n+1) && b i j && b j l && b l i
  | .count => decide (n=5 ∧ volume b≠14)

set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

private theorem layer0 (k : Fin 1) : ∀ r : Fin 1,check 0 k r=true := by
  fin_cases k; as_aux_lemma => decide +kernel

private theorem layer1 (k : Fin 1) : ∀ r : Fin 2,check 1 k r=true := by
  fin_cases k; as_aux_lemma => decide +kernel

private theorem layer2 (k : Fin 2) : ∀ r : Fin 4,check 2 k r=true := by
  fin_cases k <;> as_aux_lemma => decide +kernel

private theorem layer3 (k : Fin 3) : ∀ r : Fin 8,check 3 k r=true := by
  fin_cases k <;> as_aux_lemma => decide +kernel

private theorem layer4 (k : Fin 7) : ∀ r : Fin 16,check 4 k r=true := by
  fin_cases k <;> as_aux_lemma => decide +kernel

private theorem layer5 (k : Fin 14) : ∀ r : Fin 32,check 5 k r=true := by
  fin_cases k <;> as_aux_lemma => decide +kernel

/-- Every table entry reachable in the six insertion steps is certified. -/
theorem checked (n : Fin 6) (k : Fin (width n)) (r : Fin (2^n.val)) : check n k r=true := by
  fin_cases n
  · exact layer0 k r
  · exact layer1 k r
  · exact layer2 k r
  · exact layer3 k r
  · exact layer4 k r
  · exact layer5 k r

theorem final_words (k : Fin 4) : ∀ i j : Label,
    adjacent (word 6 k) i j=SevenEdgeProfiles15.edge k i j := by fin_cases k <;> decide +kernel
#print axioms checked
end Erdos23AdjacentNine.SevenOrbit15
