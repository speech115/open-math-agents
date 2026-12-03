import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

/-! A finite certificate for the normalized seven-singleton core with an isolated five.
Vertices 0 to 3 have degrees 5,7,7,7. The sole edge between them joins 1 and 2.
Each of 4,5,6 meets two of them. The high vertices induce the empty graph or 4--5--6.
Rows and traces on the seven vertices use the low seven bits of natural numbers. -/

namespace Erdos23AdjacentNine.SevenIsolatedModel85

def contacts : List Nat := [3, 5, 9, 10, 12]

def vertices : List Nat := List.range 7

private def flag (m i : Nat) := m.testBit i

private def indicator (b : Bool) : Nat := if b then 1 else 0

private def pop (m : Nat) := (vertices.filter (flag m)).length

/-- The three low-neighbour masks of the high vertices completely determine the graph. -/
def row (path : Bool) (a b c v : Nat) : Nat :=
  if v < 4 then
    (if v=1 then 4 else if v=2 then 2 else 0) +
    16 * indicator (flag a v) + 32 * indicator (flag b v) + 64 * indicator (flag c v)
  else if v=4 then a + (if path then 32 else 0)
  else if v=5 then b + (if path then 80 else 0)
  else c + (if path then 32 else 0)

private def degree (v : Nat) := if v=0 then 5 else if v<4 then 7 else 8

private def independent (rows : Nat → Nat) (m : Nat) : Bool :=
  vertices.all fun i => !flag m i || (rows i &&& m == 0)

private def tripleTrace (rows : Nat → Nat) : Nat :=
  (vertices.map fun i => if (degree i - pop (rows i)) % 2 = 1 then 2^i else 0).sum

/-- Conditions already necessary before assigning the six pair classes.
The edge identity gives |Q| = 2 mod 4 for an empty high graph and 0 mod 4 for a path. -/
def feasible (path : Bool) (rows : Nat → Nat) (q : Nat) : Bool :=
  (vertices.all fun i => independent rows (rows i)) && independent rows q &&
  (if path then (pop q == 0 || pop q == 4) else pop q == 2) &&
  (vertices.all fun i => decide (pop (rows i) + 3*indicator (flag q i) ≤ degree i))

/-- Every common neighbour joining v to a target in W must belong to a pair.
Any pair row through v meets at most one target, even allowing all independent traces
whose parity is compatible with the triple. The capacity is the number of pair rows at v. -/
def packing (rows : Nat → Nat) (q v w : Nat) : Bool :=
  decide (v < 7) && decide (w < 128) &&
  decide ((degree v - pop (rows v) - 3*indicator (flag q v))/2 < pop w) &&
  (vertices.all fun j => !flag w j ||
    (v != j && !flag (rows v) j && (rows v &&& rows j == 0) && !(flag q v && flag q j))) &&
  ((List.range 128).all fun trace =>
    !flag trace v || !independent rows trace ||
    (pop trace % 2 == 1 && trace &&& q != 0) || decide (pop (trace &&& w) ≤ 1))

/-- Each entry encodes vertex v and target mask W as 128*v+W. Values for infeasible
cores are unused. The index runs in lexicographic order on the three contact choices. -/
private def emptyWitness : List Nat := [
  12, 403, 0, 4, 8, 403, 405, 0, 8, 8, 0, 0, 224, 4, 0, 4, 8, 4, 389, 44, 8, 8, 0, 44, 44,
  403, 405, 0, 8, 8, 405, 10, 0, 8, 2, 0, 0, 352, 0, 2, 8, 8, 0, 42, 42, 8, 2, 2, 42, 387,
  0, 0, 208, 4, 0, 0, 0, 336, 0, 2, 176, 304, 0, 4, 2, 4, 0, 4, 0, 0, 0, 2, 2, 0, 0,
  4, 8, 4, 389, 28, 8, 8, 0, 26, 26, 4, 0, 4, 0, 0, 389, 26, 0, 12, 10, 28, 26, 0, 10, 12,
  8, 8, 0, 28, 28, 8, 2, 2, 26, 387, 0, 2, 2, 0, 0, 28, 26, 0, 10, 12, 28, 387, 0, 12, 10]

private def pathWitness : List Nat := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def verify (path : Bool) (i j k : Nat) : Bool :=
  let rows := row path (contacts[i]!) (contacts[j]!) (contacts[k]!)
  let q := tripleTrace rows
  let code := (if path then pathWitness else emptyWitness)[25*i + 5*j + k]!
  !feasible path rows q || packing rows q (code/128) (code%128)

private def check (path : Bool) (i : Nat) : Bool :=
  (List.range 5).all fun j => (List.range 5).all fun k => verify path i j k

private theorem cert_false_0 : check false 0 = true := by decide +kernel
private theorem cert_false_1 : check false 1 = true := by decide +kernel
private theorem cert_false_2 : check false 2 = true := by decide +kernel
private theorem cert_false_3 : check false 3 = true := by decide +kernel
private theorem cert_false_4 : check false 4 = true := by decide +kernel
private theorem cert_true_0 : check true 0 = true := by decide +kernel
private theorem cert_true_1 : check true 1 = true := by decide +kernel
private theorem cert_true_2 : check true 2 = true := by decide +kernel
private theorem cert_true_3 : check true 3 = true := by decide +kernel
private theorem cert_true_4 : check true 4 = true := by decide +kernel

/-- Every feasible normalized core has a packing obstruction. -/
theorem isolated_five_packing (path : Bool) (i j k : Fin 5) :
    let rows := row path contacts[i.val]! contacts[j.val]! contacts[k.val]!
    let q := tripleTrace rows
    feasible path rows q = true → ∃ v w, packing rows q v w = true := by
  intro rows q admissible
  have allJ : check path i.val = true := by
    cases path <;> fin_cases i
    · exact cert_false_0
    · exact cert_false_1
    · exact cert_false_2
    · exact cert_false_3
    · exact cert_false_4
    · exact cert_true_0
    · exact cert_true_1
    · exact cert_true_2
    · exact cert_true_3
    · exact cert_true_4
  have allK := List.all_eq_true.mp allJ j.val (List.mem_range.mpr j.isLt)
  have hit := List.all_eq_true.mp allK k.val (List.mem_range.mpr k.isLt)
  let code := (if path then pathWitness else emptyWitness)[25*i.val + 5*j.val + k.val]!
  change (!feasible path rows q || packing rows q (code/128) (code%128)) = true at hit
  exact ⟨_,_,by simpa [admissible] using hit⟩

#print axioms isolated_five_packing

end Erdos23AdjacentNine.SevenIsolatedModel85
