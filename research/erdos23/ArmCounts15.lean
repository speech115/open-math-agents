import ArmsLedger15
/-! Count the empty trace, the three singleton traces, and the two allowed
double traces on a three-element set containing a forbidden pair. -/
namespace Erdos23AdjacentNine.ArmCounts15

structure Counts where
  empty : Nat
  i : Nat
  j : Nat
  k : Nat
  ik : Nat
  jk : Nat
  deriving DecidableEq

def total (a : Counts) := a.empty+a.i+a.j+a.k+a.ik+a.jk
def support (a : Counts) := (if 0<a.empty then 1 else 0) + (if 0<a.i then 1 else 0) + (if 0<a.j then 1 else 0) + (if 0<a.k then 1 else 0) + (if 0<a.ik then 1 else 0) + (if 0<a.jk then 1 else 0)
def weight (a : Counts) := a.i+a.j+a.k+2*(a.ik+a.jk)
def compatible (b : Counts) : Counts :=
  ⟨total b,b.empty+b.j+b.k+b.jk,b.empty+b.i+b.k+b.ik,b.empty+b.i+b.j,b.empty+b.j,b.empty+b.i⟩
def across (a b : Counts) :=
  let q := compatible b
  a.empty*q.empty+a.i*q.i+a.j*q.j+a.k*q.k+a.ik*q.ik+a.jk*q.jk
def fits (a b : Counts) : Bool :=
  let q := compatible b
  (a.empty==0 || q.empty≤5) && (a.i==0 || q.i≤4) && (a.j==0 || q.j≤4) &&
  (a.k==0 || q.k≤4) && (a.ik==0 || q.ik≤3) && (a.jk==0 || q.jk≤3)

private def tails (e : Nat) : List Counts := do
  let i ← List.range (6-e)
  let j ← List.range (6-e-i)
  let k ← List.range (6-e-i-j)
  let ik ← List.range (6-e-i-j-k)
  pure ⟨e,i,j,k,ik,5-e-i-j-k-ik⟩

private theorem covered (a : Counts) (h : total a=5) : a∈tails a.empty := by
  obtain ⟨e,i,j,k,ik,jk⟩ := a
  change e+i+j+k+ik+jk=5 at h
  simp only [tails,List.bind_eq_flatMap,List.mem_flatMap,List.mem_range,List.pure_def,List.mem_cons,List.not_mem_nil,or_false]
  exact ⟨i,by omega,j,by omega,k,by omega,ik,by omega,by congr 1; omega⟩

private def test (a b : Counts) := !(8≤support a+support b && fits a b && fits b a) ||
  weight a+weight b+across a b≤29

set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
private theorem table (e f : Fin 6) : (tails e).all (fun a => (tails f).all (test a))=true := by
  fin_cases e <;> fin_cases f <;> as_aux_lemma => decide +kernel

/-- If each five-vertex arm has capacity five outside its endpoint triple
and the two arms use at least eight trace types in total, there are at
most 29 edges between the arms and from them to the residual vertices. -/
theorem at_most_29 (a b : Counts) (ha : total a=5) (hb : total b=5)
    (many : 8≤support a+support b) (ab : fits a b=true) (ba : fits b a=true) :
    weight a+weight b+across a b≤29 := by
  let e : Fin 6 := ⟨a.empty,by unfold total at ha; omega⟩
  let f : Fin 6 := ⟨b.empty,by unfold total at hb; omega⟩
  have chk := List.all_eq_true.mp (List.all_eq_true.mp (table e f) a (covered a ha)) b (covered b hb)
  simpa [test,many,ab,ba] using chk

#print axioms at_most_29
end Erdos23AdjacentNine.ArmCounts15
