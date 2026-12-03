import SixCoreShapes16

/-! Check the two remaining row patterns after numbering the low edge 01.
A doubled triple has rows 0c and 1c for the same c outside that edge. -/
open Finset
namespace Erdos23AdjacentNine.SixCoreParity16
open SixCoreShapes16 (neighbours slot Label Trace)
abbrev Low := Fin 4
abbrev Row := Trace × Finset Low

def lowPair : Fin 5 → Finset Low := ![{0,2},{1,2},{0,3},{1,3},{2,3}]
private def off (b : Bool) : Low := if b then 3 else 2

def rows (second : Bool) (a b : Fin 5) (c d : Bool) : List Row :=
  let k : Fin 7 := if second then 4 else 1
  let single : Fin 5 := if second then 1 else 2
  let double : Fin 5 := if second then 2 else 1
  [(slot k 0,lowPair a),(slot k single,lowPair b),
   (slot k double,{0,off c}),(slot k double,{1,off c}),
   (slot k 3,{0,off d}),(slot k 3,{1,off d})]

private def pairwise (rs : List Row) := rs.all fun u => rs.all fun v =>
  decide (¬Disjoint u.1 v.1 ∨ ¬Disjoint u.2 v.2)

private def parity (rs : List Row) := ([0,1,2,3] : List Low).all fun i =>
  decide (((if i<2 then 1 else 0)+(rs.filter fun r => i∈r.2).length)%2=1)

private def room (second : Bool) (rs : List Row) := ([0,1,2,3,4,5] : List Label).all fun j =>
  let k : Fin 7 := if second then 4 else 1
  let hits := (rs.filter fun r => j∈r.1).length
  let free := ([0,1,2,3] : List Low).filter fun i => rs.all fun r => decide (j∉r.1 ∨ i∉r.2)
  decide (8≤2*(neighbours k j).card+hits+free.length)

private def check (s : Bool) (a b : Fin 5) (c d : Bool) :=
  let rs := rows s a b c d
  !(pairwise rs && parity rs && room s rs)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
private theorem checked (s : Bool) (a : Fin 5) : ∀ b c d,check s a b c d=true := by
  cases s <;> fin_cases a <;> as_aux_lemma => decide +kernel

/-- No choice of the six low pairs in either pattern has intersecting
rows, the low-degree parity, and enough free low neighbours at each label. -/
theorem no_pattern (s : Bool) (a b : Fin 5) (c d : Bool)
    (meet : pairwise (rows s a b c d)=true) (odd : parity (rows s a b c d)=true)
    (enough : room s (rows s a b c d)=true) : False := by
  have h := checked s a b c d
  simp [check,meet,odd,enough] at h

#print axioms no_pattern
end Erdos23AdjacentNine.SixCoreParity16
