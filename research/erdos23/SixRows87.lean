import Std

/-! Finite row certificates for the two residual configurations in the six-high cut. -/

namespace Erdos23SixHigh

/-- Numbers of neighbors in the common block and in each exclusive block. -/
structure Row where
  f : Nat
  p : Nat
  q : Nat

def Row.sum (a : Row) := a.f+a.p+a.q

def attach (a : Row) (f k : Bool) : Nat :=
  (if f=k then a.f else 0)+(if k then a.q else a.p)

def same (a b : Bool) : Nat := if a=b then 1 else 0

def colors := [false,true]

def rows (m : Nat) : List Row :=
  (List.range (m+1)).flatMap fun f =>
    (List.range (10-m)).flatMap fun p =>
      (List.range (10-m)).map fun q => ⟨f,p,q⟩

def pairRows (g : Nat) := (rows 4).filter fun a =>
  decide (6≤a.sum+g ∧ a.sum+g≤8 ∧ a.p*a.q≤8)

/-- The degree deficits, switching bounds and missing rectangles for two residual vertices. -/
def pairOK (g : Nat) (a b : Row) : Prop :=
  let d := 16-(a.sum+b.sum+2*g)
  let e := 17+d+g
  let p := e+a.p+b.p
  let q := e+a.q+b.q
  18≤e+g ∧ d≤2 ∧ p≤25 ∧ q≤25 ∧ 25-p+d≤2 ∧ 25-q+d≤2 ∧
  e+a.p*a.q≤25 ∧ e+b.p*b.q≤25 ∧
  (g=1 → a.f+b.f≤4 ∧ a.p+b.p≤5 ∧ a.q+b.q≤5 ∧ e+a.p*a.q+b.p*b.q≤25)

instance (g : Nat) (a b : Row) : Decidable (pairOK g a b) := by unfold pairOK; infer_instance

def pairCheck (g : Nat) : Bool :=
  (pairRows g).all fun a => (pairRows g).all fun b =>
    !(decide (pairOK g a b)) || colors.any fun f => colors.any fun x => colors.any fun y =>
      decide (12+attach a f x+attach b f y+g*same x y≤17)

def pathRows (deg : Nat) := (rows 5).filter fun a =>
  decide (a.p*a.q=0 ∧ a.sum+deg≤8)

def pathOK (a b c : Row) : Prop :=
  a.sum+b.sum+c.sum=15 ∧ a.f+b.f+c.f≤10 ∧ a.p+b.p+c.p≤4 ∧ a.q+b.q+c.q≤4

instance (a b c : Row) : Decidable (pathOK a b c) := by unfold pathOK; infer_instance

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

theorem pair_zero : pairCheck 0=true := by decide +kernel
theorem pair_one : pairCheck 1=true := by decide +kernel

/-- Fix the number of common-block neighbors of the center, then minimize each leaf independently. -/
def pathSlice (h : Nat) : Bool :=
  ((pathRows 2).filter fun a => a.f==h).all fun a =>
    let leaves := (pathRows 1).filter (fun l => decide (a.f+l.f≤5))
    leaves.all fun b =>
      let last := leaves.filter (fun c => decide (a.sum+b.sum+c.sum=15))
      last.all fun c =>
        !(decide (pathOK a b c)) || colors.any fun f => colors.any fun x =>
          decide (12+attach a f x+
            min (attach b f false+same x false) (attach b f true+same x true)+
            min (attach c f false+same x false) (attach c f true+same x true)≤17)
theorem path_0 : pathSlice 0=true := by decide +kernel
theorem path_1 : pathSlice 1=true := by decide +kernel
theorem path_2 : pathSlice 2=true := by decide +kernel
theorem path_3 : pathSlice 3=true := by decide +kernel
theorem path_4 : pathSlice 4=true := by decide +kernel
theorem path_5 : pathSlice 5=true := by decide +kernel

#print axioms pair_zero
#print axioms pair_one
#print axioms path_0
#print axioms path_1
#print axioms path_2
#print axioms path_3
#print axioms path_4
#print axioms path_5
end Erdos23SixHigh
