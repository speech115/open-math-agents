import ThreeCommonCore22

open Finset SimpleGraph
namespace Erdos23AdjacentNine.ThreeCommonTable22
open ThreeCommonCore22 (V options inner)
open TwoFivesEdgeCode22 (Pair fixed)

/-- An integer describes a subset of the eleven labelled vertices. -/
def subset (m : ℕ) : Finset V := univ.filter fun i => m.testBit i.val
def wing : Fin 10 → ℕ := ![30,29,27,23,15,102,101,99,71,39]
def baseRow : V → ℕ := ![1536,1536,1536,608,608,1048,1048,0,0,31,103]
def basis : Finset Pair := {(0,9),(1,9),(2,9),(3,9),(4,9),(0,10),(1,10),(2,10),(5,10),(6,10),(3,5),(3,6),(4,5),(4,6)}
def fivePool : Finset ℕ := {31,143,271,151,279,103,167,295,199,327,
  391,155,283,395,403,227,355,419,451,157,
  285,397,405,229,357,421,453,409,481,158,
  286,398,406,230,358,422,454,410,482,412,
  484,1432,992}

def rowBits (a b : ℕ) (i : V) : ℕ :=
  baseRow i ||| (if i=7 then a else 0) ||| (if a.testBit i.val then 128 else 0) |||
    (if i=8 then b else 0) ||| (if b.testBit i.val then 256 else 0)

def allows (a b m : ℕ) : Bool :=
  (!(m.testBit 7) || (m &&& a == 0)) && (!(m.testBit 8) || (m &&& b == 0))
def possible (a b : ℕ) := fivePool.filter (fun m => allows a b m=true)

set_option maxRecDepth 10000 in
theorem basis_eq : fixed 3∪inner=basis := by decide +kernel

set_option maxRecDepth 10000 in
theorem all_wings : options⊆univ.image (fun i : Fin 10 => subset (wing i)) := by decide +kernel

set_option maxRecDepth 10000 in
theorem base_table : ∀ i j : V,(baseRow i).testBit j.val=true ↔ (i,j)∈basis ∨ (j,i)∈basis := by decide +kernel

set_option maxRecDepth 20000 in
theorem pool_covers :
    ((univ : Finset V).powersetCard 5).filter (fun S => ∀ z∈basis,z.1∈S → z.2∉S) ⊆ fivePool.image subset := by decide +kernel

set_option maxRecDepth 10000 in
theorem disjoint_masks : ∀ m∈fivePool,∀ i : Fin 10,
    (m &&& wing i)=0 ↔ Disjoint (subset m) (subset (wing i)) := by decide +kernel

/-- The singleton outside vertices have disjoint incidence on the four exclusive neighbours. -/
def compatible (a b : ℕ) : Bool := a &&& b &&& 120 == 0

set_option maxRecDepth 10000 in
theorem no_double : ∀ i j : Fin 10,(∀ v : V,3 ≤ v.val → v.val<7 → v∈subset (wing i) → v∉subset (wing j)) →
    compatible (wing i) (wing j)=true := by decide +kernel

def score (i j : Fin 10) : ℕ :=
  (univ.image (rowBits (wing i) (wing j))).card + (possible (wing i) (wing j)).card

set_option maxRecDepth 10000 in
theorem eleven : ∀ i j : Fin 10,compatible (wing i) (wing j)=true → score i j≤11 := by decide +kernel

set_option maxRecDepth 10000 in
/-- Counts of the compatible labelled row pairs and the two scores in the table. -/
theorem counts :
    let pairs := (univ : Finset (Fin 10 × Fin 10)).filter fun z => compatible (wing z.1) (wing z.2)=true
    pairs.card=54 ∧ (pairs.filter fun z => score z.1 z.2=10).card=6 ∧
      (pairs.filter fun z => score z.1 z.2=11).card=48 := by decide +kernel

#print axioms pool_covers
#print axioms eleven
#print axioms counts
end Erdos23AdjacentNine.ThreeCommonTable22
