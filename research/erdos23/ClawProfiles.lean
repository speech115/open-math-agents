import IsolateWidth

/-! Finite arithmetic of a three-leaf star and two isolates.
All costs count undirected edges. -/
namespace Erdos23AdjacentNine.ClawProfiles
open Broom (Counts)
open private IsolateWidth.rows IsolateWidth.row_mem from IsolateWidth

/-- Attachments of a residual isolate, with the number shared with the hub
on the first and second root sides. -/
structure Isolate where
  row : Counts
  p : ℕ
  q : ℕ

def width (z : Isolate) := min z.row.a z.row.b

private def rowPool (D n : ℕ) := (IsolateWidth.rows D n).filter fun t => 0<t.a && 0<t.b

def overlapOK (h : Counts) (z : Isolate) : Prop :=
  z.p≤min h.a z.row.a ∧ z.q≤min h.b z.row.b ∧ 0<z.p+z.q

private def isolates (D : ℕ) (h : Counts) : List Isolate := do
  let z ← rowPool D 8
  let p ← List.range (min h.a z.a+1)
  let q ← List.range (min h.b z.b+1)
  guard (0<p+q)
  pure ⟨z,p,q⟩

private def charge (a b v p q : ℕ) := p*(b+v-q-2)+(a-p)*(b-1)

/-- Lower bound on the deficit within the hub's two root neighbourhoods. -/
def price (h : Counts) (z w : Isolate) :=
  max (charge h.a h.b z.row.b z.p z.q-w.p) (charge h.a h.b w.row.b w.p w.q-z.p) +
  max (charge h.b h.a z.row.a z.q z.p-w.q) (charge h.b h.a w.row.a w.q w.p-z.q)

/-- A leaf and the hub have disjoint attachments. The isolate's rectangle
can meet both only within its row and column budgets. -/
def fits (D : ℕ) (h : Counts) (z : Isolate) (l : Counts) : Prop :=
  h.a+l.a≤7 ∧ h.b+l.b≤7 ∧ h.a*h.b+l.a*l.b+z.row.a*z.row.b+D ≤
    23+z.p*z.q+min l.a (z.row.a-z.p)*min l.b (z.row.b-z.q)
instance (D : ℕ) (h : Counts) (z : Isolate) (l : Counts) : Decidable (fits D h z l) := by
  unfold fits; infer_instance

-- For the two directions of the switch, rearrange the bound so no
-- potentially negative improvement is truncated by natural subtraction.
def switchFails (slack costA costB : ℕ) (z : Isolate) : Prop :=
  18+2*((z.row.a-z.p)*z.row.b)≤costA+8*(z.row.a-z.p)+slack ∧
  18+2*((z.row.b-z.q)*z.row.a)≤costB+8*(z.row.b-z.q)+slack

def allFail (D : ℕ) (h : Counts) (z w : Isolate) (a b : ℕ) : Prop :=
  18≤width z+width w+min (h.a+b) (h.b+a) ∧
  let costA := h.b+z.row.a+w.row.a+a
  let costB := h.a+z.row.b+w.row.b+b
  let slack := 4-D-price h z w
  switchFails slack costA costB z ∧ switchFails slack costA costB w

private instance (D : ℕ) (h : Counts) (z w : Isolate) (a b : ℕ) : Decidable (allFail D h z w a b) := by
  unfold allFail switchFails; infer_instance

-- First test the total numbers of leaf attachments on either side. Only
-- if all cut bounds fail do we need to split these totals into three rows.
private def checkPair (D : ℕ) (h : Counts) (z w : Isolate) : Bool :=
  let used := h.d+z.row.d+w.row.d
  decide (used≤D ∧ D+10≤2*(width z+width w)+z.row.d+w.row.d ∧ D+price h z w≤4) &&
  let e := D-used
  (List.range (22-e)).any fun a =>
    let b := 21-e-a
    decide (allFail D h z w a b) &&
    let pool := (rowPool e 7).filter fun l => decide (fits D h z l ∧ fits D h w l)
    pool.any fun i => pool.any fun j => pool.any fun k =>
      decide (i.d+j.d+k.d=e ∧ i.a+j.a+k.a=a ∧ i.b+j.b+k.b=b)

private def eligible (D : ℕ) (h : Counts) (z : Isolate) : Prop :=
  D+2≤2*width z+z.row.d ∧
  D+(charge h.a h.b z.row.b z.p z.q-h.a)+(charge h.b h.a z.row.a z.q z.p-h.b)≤4
private instance (D : ℕ) (h : Counts) (z : Isolate) : Decidable (eligible D h z) := by
  unfold eligible; infer_instance

private def checkHub (D : ℕ) (h : Counts) : Bool :=
  let pool := (isolates (D-h.d) h).filter fun z => decide (eligible D h z)
  pool.any fun z => pool.any fun w => checkPair D h z w

private def checkDeficit (D : ℕ) : Bool := (rowPool D 5).any (checkHub D)

set_option maxHeartbeats 2000000 in
private theorem checked (D : ℕ) (small : D≤4) : checkDeficit D=false := by
  interval_cases D <;> decide +kernel

private theorem inPool (D n : ℕ) (r : Counts) (pos : 0<r.a ∧ 0<r.b)
    (rd : r.d≤D) (sum : r.a+r.b+r.d=n) : r∈rowPool D n := by
  exact List.mem_filter.mpr ⟨IsolateWidth.row_mem _ _ _ rd sum,by simpa using pos⟩

private theorem inIsolates (D : ℕ) (h : Counts) (z : Isolate) (pos : 0<z.row.a ∧ 0<z.row.b)
    (d : z.row.d≤D) (sum : z.row.a+z.row.b+z.row.d=8) (ok : overlapOK h z) : z∈isolates D h := by
  unfold isolates
  obtain ⟨p,q,pq⟩ := ok
  apply List.mem_flatMap.mpr ⟨z.row,inPool D 8 _ pos d sum,?_⟩
  apply List.mem_flatMap.mpr ⟨z.p,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_flatMap.mpr ⟨z.q,List.mem_range.mpr (by omega),?_⟩
  simp [pq]

set_option maxHeartbeats 1200000 in
/-- The cheaper star orientation or at least one of the four isolate
switches has an upper bound of seventeen on every admissible profile. -/
theorem no_failing_profile (D : ℕ) (h : Counts) (z w : Isolate) (i j k : Counts)
    (small : D≤4) (hub : h.a+h.b+h.d=5)
    (zs : z.row.a+z.row.b+z.row.d=8) (ws : w.row.a+w.row.b+w.row.d=8)
    (isum : i.a+i.b+i.d=7) (jsum : j.a+j.b+j.d=7) (ksum : k.a+k.b+k.d=7)
    (pos : ∀ r∈[h,z.row,w.row,i,j,k],0<r.a ∧ 0<r.b)
    (zo : overlapOK h z) (wo : overlapOK h w)
    (sum : h.d+z.row.d+w.row.d+i.d+j.d+k.d=D) (budget : D+price h z w≤4)
    (rect : ∀ l∈[i,j,k],fits D h z l ∧ fits D h w l) :
    ¬allFail D h z w (i.a+j.a+k.a) (i.b+j.b+k.b) := by
  intro bad
  let used := h.d+z.row.d+w.row.d
  let e := D-used
  let a := i.a+j.a+k.a
  let b := i.b+j.b+k.b
  have ed : i.d+j.d+k.d=e := by dsimp [e,used]; omega
  have ab : a+b+e=21 := by dsimp only [a,b]; omega
  have orig : 18≤width z+width w+min (h.a+b) (h.b+a) := bad.1
  have coarse : D+10≤2*(width z+width w)+z.row.d+w.row.d := by dsimp only [used,e] at ed; omega
  have wz : 2*width z+z.row.d≤8 := by unfold width; omega
  have ww : 2*width w+w.row.d≤8 := by unfold width; omega
  have limits (t : Isolate) (ok : overlapOK h t) : t.p≤h.a ∧ t.q≤h.b :=
    ⟨ok.1.trans (Nat.min_le_left ..),ok.2.1.trans (Nat.min_le_left ..)⟩
  have boundZ := limits z zo
  have boundW := limits w wo
  have both : eligible D h z ∧ eligible D h w := by
    have weaker (a b n m p q r s : ℕ) (pn : p≤n) (qm : q≤m) :
        (a-n)+(b-m)≤max (a-p) r+max (b-q) s :=
      Nat.add_le_add ((Nat.sub_le_sub_left pn a).trans (Nat.le_max_left ..))
        ((Nat.sub_le_sub_left qm b).trans (Nat.le_max_left ..))
    have sideZ := weaker (charge h.a h.b z.row.b z.p z.q) (charge h.b h.a z.row.a z.q z.p)
      h.a h.b w.p w.q (charge h.a h.b w.row.b w.p w.q-z.p) (charge h.b h.a w.row.a w.q w.p-z.q) boundW.1 boundW.2
    have sideW := weaker (charge h.a h.b w.row.b w.p w.q) (charge h.b h.a w.row.a w.q w.p)
      h.a h.b z.p z.q (charge h.a h.b z.row.b z.p z.q-w.p) (charge h.b h.a z.row.a z.q z.p-w.q) boundZ.1 boundZ.2
    rw [max_comm, max_comm (charge h.b h.a w.row.a w.q w.p-z.q)] at sideW
    change _≤price h z w at sideZ sideW
    unfold eligible
    clear * - coarse wz ww budget sideZ sideW
    omega
  have fail : checkDeficit D=true := by
    apply List.any_eq_true.mpr ⟨h,inPool D 5 _ (pos _ (by simp)) (by omega) hub,?_⟩
    unfold checkHub
    apply List.any_eq_true.mpr ⟨z,List.mem_filter.mpr ⟨inIsolates _ _ _ (pos _ (by simp)) (by omega) zs zo,decide_eq_true both.1⟩,?_⟩
    apply List.any_eq_true.mpr ⟨w,List.mem_filter.mpr ⟨inIsolates _ _ _ (pos _ (by simp)) (by omega) ws wo,decide_eq_true both.2⟩,?_⟩
    unfold checkPair
    change (decide (used≤D ∧ _ ∧ _) && (List.range (22-e)).any _) = true
    rw [Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨⟨by dsimp [used]; omega,coarse,budget⟩,?_⟩
    apply List.any_eq_true.mpr ⟨a,List.mem_range.mpr (by omega),?_⟩
    dsimp only
    rw [show 21-e-a=b by omega]
    rw [Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨bad,?_⟩
    have leaf (l : Counts) (mem : l∈[i,j,k]) (ls : l.a+l.b+l.d=7) (le : l.d≤e) :
        l∈(rowPool e 7).filter (fun x => decide (fits D h z x ∧ fits D h w x)) := by
      have p : l∈[h,z.row,w.row,i,j,k] := by simp only [List.mem_cons,List.not_mem_nil] at mem ⊢; tauto
      exact List.mem_filter.mpr ⟨inPool e 7 l (pos _ p) le ls,decide_eq_true (rect l mem)⟩
    apply List.any_eq_true.mpr ⟨i,leaf _ (by simp) isum (by omega),?_⟩
    apply List.any_eq_true.mpr ⟨j,leaf _ (by simp) jsum (by omega),?_⟩
    apply List.any_eq_true.mpr ⟨k,leaf _ (by simp) ksum (by omega),?_⟩
    exact decide_eq_true ⟨ed,rfl,rfl⟩
  exact Bool.noConfusion (fail.symm.trans (checked D small))

#print axioms no_failing_profile

end Erdos23AdjacentNine.ClawProfiles
