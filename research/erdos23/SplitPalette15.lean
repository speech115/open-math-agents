import SevenShapeCut15
open Finset
namespace Erdos23AdjacentNine.SplitPalette15
open SixTraceLabels15 SixTraceColour15 SixTraceBound15 PositionCut15 TriangleSplit15
open NumberedTrace15 (entry)
open PentagonTraceCodes15 (side decode)

/-- Ordered pairs of distinct positions whose ends carry the same colour. -/
def monoKeys (s : ℕ) : List ℕ :=
  (List.finRange 9).flatMap fun i => ((List.finRange 9).filter fun j =>
    decide (i≠j) && (s.testBit i.val == s.testBit j.val)).map (key i)

def fixedLoss (r : Label → Trace) (b : Label) (L : List ℕ) (h s : ℕ) :=
  coreLoss r (side b h) + 2*∑ i : Pos,pay (side b h) (s.testBit i.val) (decode b (entry L i))

private theorem sum_range (f : Pos → ℕ) : ((List.finRange 9).map f).sum=∑ i,f i := by
  rw [List.finRange, ←List.ofFn_comp', List.sum_ofFn]

private theorem count_list {α : Type} (q : α → Bool) (xs : List α) :
    xs.countP q=(xs.map (fun x => if q x then (1:ℕ) else 0)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : q x <;> simp [h,ih,Nat.add_comm]

theorem cost_eq (r : Label → Trace) (b : Label) (L : List ℕ) (h s g : ℕ) :
    cost r b L h s g=fixedLoss r b L h s + ((monoKeys s).countP (g.testBit ·)) := by
  apply congrArg (fixedLoss r b L h s + ·)
  rw [monoKeys,List.countP_flatMap,sum_range]
  apply sum_congr rfl; intro i _
  simp only [Function.comp_apply]
  rw [List.countP_map,List.countP_filter,count_list,sum_range]
  apply sum_congr rfl; intro j _
  simp only [permits,Function.comp_apply,Bool.and_assoc,Bool.and_comm]

/-- A palette entry caches the loss already determined outside the singleton graph
and the ordered edge indices that can still contribute to it. -/
structure Paint where
  core : ℕ
  single : ℕ
  base : ℕ
  keys : List ℕ
deriving Inhabited

def Paint.Valid (r : Label → Trace) (b : Label) (L : List ℕ) (c : Paint) : Prop :=
  c.base=fixedLoss r b L c.core c.single ∧ c.keys=monoKeys c.single

instance (r b L c) : Decidable (Paint.Valid r b L c) := by unfold Paint.Valid; infer_instance

inductive Plan where
  | paint (i : ℕ)
  | fork (u v w : Pos) (uv uw vw : Plan)

/-- Postfix certificate. A fork stores its three positions as base-nine digits.
Every decoded tree goes through the same soundness check. -/
def unpack (words : List ℕ) : Plan :=
  let stack := words.foldl (fun stack t =>
    if t≥729 then Plan.paint (t-729) :: stack else
      match stack with
      | c::b::a::rest => Plan.fork (Fin.ofNat 9 (t/81)) (Fin.ofNat 9 (t/9)) (Fin.ofNat 9 t) a b c :: rest
      | _ => []) []
  stack.headD (.paint 0)

def check (paints : Array Paint) (g : ℕ) : Plan → Bool
  | .paint i => match paints[i]? with
    | none => false
    | some c => decide (c.base+c.keys.countP (g.testBit ·)≤34)
  | .fork u v w a b c => decide (u≠v ∧ v≠w ∧ u≠w) &&
      check paints (toggle g u v) a && check paints (toggle g u w) b && check paints (toggle g v w) c

theorem sound {r b L} (paints : Array Paint) (valid : ∀ c∈paints.toList,Paint.Valid r b L c)
    (plan : Plan) (g : ℕ) (ok : check paints g plan=true) : Certified r b L g := by
  induction plan generalizing g with
  | paint i =>
    simp only [check] at ok
    cases eq : paints[i]? with
    | none => simp [eq] at ok
    | some c =>
      rw [eq] at ok
      have mem : c∈paints.toList := by
        exact List.mem_of_getElem? (by simpa using eq : paints.toList[i]?=some c)
      have spec := valid c mem
      apply leaf c.core c.single
      rw [cost_eq,←spec.1,←spec.2]
      exact of_decide_eq_true ok
  | fork u v w a d f ha hd hf =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact split u v w ok.1.1.1 (ha _ ok.1.1.2) (hd _ ok.1.2) (hf _ ok.2)

#print axioms sound
end Erdos23AdjacentNine.SplitPalette15
