import ThreeClasses17

/-! Four repeated classes in the seventeen-type branch. -/
open Finset
namespace Erdos23AdjacentNine.FourClasses17

private abbrev Trace := Finset (Fin 4)
private abbrev Side := Finset Trace
private def pool : Side := univ.filter fun t => t.card≤2
private def need (t : Trace) := 6-(2*t.card+if 0∈t then 1 else 0)
private def capacity (A : Side) (t : Trace) := (A.filter fun u => Disjoint t u).card
private def options (A : Side) := pool.filter fun t => need t=capacity A t
private def OnSet {α : Type*} (s : Finset α) (p : α → Prop) := ∀ x∈s,p x
private instance {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    Decidable (OnSet s p) := Finset.decidableDforallFinset

private def blocked (A B : Side) (j : Fin 4) : Prop :=
  (∃ t∈A,j∈t) ∧ (∃ t∈B,j∈t) ∧
    (∀ k : Fin 4,∃ t∈A∪B,j∈t ∧ k∈t) ∧
    2≤(A.filter fun t => j∉t).card+(B.filter fun t => j∉t).card
private instance (A B : Side) (j : Fin 4) : Decidable (blocked A B j) := by unfold blocked; infer_instance

private def valid (A B : Side) : Prop :=
  A.card≤B.card ∧ A.card+B.card≤9 ∧ OnSet A (fun t => need t=capacity B t)
private instance (A B : Side) : Decidable (valid A B) := by unfold valid; infer_instance
private def test (A : Side) : Prop :=
  (0<A.card ∧ A.card≤4) → OnSet (options A).powerset (fun B => valid A B → ∃ j : Fin 4,blocked A B j)
private instance (A : Side) : Decidable (test A) := by unfold test; infer_instance

private def checkBlock (chosen free : Side) := OnSet free.powerset fun t => test (chosen∪t)
private instance (chosen free : Side) : Decidable (checkBlock chosen free) := by unfold checkBlock; infer_instance

private theorem splitBlock (chosen free : Side) (t : Trace)
    (absent : checkBlock chosen free) (present : checkBlock (insert t chosen) free) :
    checkBlock chosen (insert t free) := by
  intro a am
  have sub := mem_powerset.mp am
  by_cases yes : t∈a
  · have tail : a.erase t⊆free := by
      intro x xm
      exact (mem_insert.mp (sub (mem_of_mem_erase xm))).resolve_left (ne_of_mem_erase xm)
    have ans := present _ (mem_powerset.mpr tail)
    change test (insert t chosen ∪ a.erase t) at ans
    rw [insert_union,←union_insert,insert_erase yes] at ans
    exact ans
  · apply absent a (mem_powerset.mpr ?_)
    intro x xm
    exact (mem_insert.mp (sub xm)).resolve_left (fun eq => yes (eq ▸ xm))

private def poolList : List Trace :=
  [∅,{0},{1},{2},{3},{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}]
private theorem pool_eq : pool=poolList.toFinset := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 65536 in
private theorem checked : OnSet pool.powerset test := by
  have block : checkBlock ∅ poolList.toFinset := by
    unfold poolList
    simp only [List.toFinset_cons,List.toFinset_nil]
    iterate 6 (all_goals apply splitBlock)
    all_goals decide +kernel
  intro a am
  rw [pool_eq] at am
  simpa using block a am

/-- In every feasible pair of active sides, one repeated class occurs on both sides,
co-occurs with every class, and is absent at least twice. -/
theorem certificate (A B : Side) (apos : 0<A.card) (bpos : 0<B.card)
    (sum : A.card+B.card≤9) (ap : A⊆pool) (bp : B⊆pool)
    (ab : ∀ t∈A,need t=capacity B t) (ba : ∀ t∈B,need t=capacity A t) :
    ∃ j : Fin 4,blocked A B j := by
  have run (X Y : Side) (pos : 0<X.card) (le : X.card≤Y.card) (sum : X.card+Y.card≤9)
      (xp : X⊆pool) (yp : Y⊆pool) (xy : ∀ t∈X,need t=capacity Y t) (yx : ∀ t∈Y,need t=capacity X t) :
      ∃ j : Fin 4,blocked X Y j := by
    have sub : Y⊆options X := fun t tm => mem_filter.mpr ⟨yp tm,yx t tm⟩
    exact checked X (mem_powerset.mpr xp) ⟨pos,by omega⟩ Y (mem_powerset.mpr sub) ⟨le,sum,xy⟩
  by_cases le : A.card≤B.card
  · exact run A B apos le sum ap bp ab ba
  · obtain ⟨j,x,y,z,n⟩ := run B A bpos (by omega) (by omega) bp ap ba ab
    exact ⟨j,y,x,union_comm B A ▸ z,by omega⟩

#print axioms certificate

end Erdos23AdjacentNine.FourClasses17
