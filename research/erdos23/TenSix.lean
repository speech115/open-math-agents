import IsolatedStar
open SimpleGraph Finset
namespace Erdos23AdjacentNine
namespace TenSix
open private IsolatedStar.Census.Count IsolatedStar.Census.weight
  IsolatedStar.cost IsolatedStar.coreWidth IsolatedStar.sideOK
  IsolatedStar.dot_eq IsolatedStar.exclude_isolated_biclique from IsolatedStar

-- A vertex on either central side is charged for opposite vertices that
-- share a marked neighbor. The six types mark a center, a leaf and the isolate.
private def fee25 (a b : IsolatedStar.Census.Count) :=
  a 1*(IsolatedStar.Census.weight b 0-1)+a 2*(IsolatedStar.Census.weight b 1-4)+a 3*(IsolatedStar.Census.weight b 2-4)+
  a 4*(IsolatedStar.Census.weight b 2+b 1-2)+a 5*(IsolatedStar.Census.weight b 2+b 2-5)
private theorem cost25 : IsolatedStar.cost (IsolatedStar.coreWidth 2 5)=fee25 := by
  funext a b
  rw [IsolatedStar.cost,←IsolatedStar.dot_eq]
  change a 0*0+a 1*(IsolatedStar.Census.weight b 0+1-2)+a 2*(IsolatedStar.Census.weight b 1+1-5)+a 3*(IsolatedStar.Census.weight b 2+1-5)+
    a 4*(IsolatedStar.Census.weight b 2+b 1+1-3)+a 5*(IsolatedStar.Census.weight b 2+b 2+1-6)=_
  have h (n k : ℕ) : n+1-(k+1)=n-k := by omega
  simp only [Nat.mul_zero,Nat.zero_add,h,fee25]

private def eligible (a : IsolatedStar.Census.Count) : Bool :=
  decide (0<IsolatedStar.Census.weight a 0 ∧ IsolatedStar.Census.weight a 0<3 ∧ 0<IsolatedStar.Census.weight a 1 ∧ IsolatedStar.Census.weight a 1<6 ∧ 0<IsolatedStar.Census.weight a 2)
private def possible25 (a b : IsolatedStar.Census.Count) : Bool := by
  let p := IsolatedStar.Census.weight a 0+IsolatedStar.Census.weight b 0
  let q := IsolatedStar.Census.weight a 1+IsolatedStar.Census.weight b 1
  let z := IsolatedStar.Census.weight a 2+IsolatedStar.Census.weight b 2
  exact decide (p≤3 ∧ q≤6 ∧ z≤8 ∧ 3-p+(6-q)+(8-z)≤2 ∧ 0<a 4+b 4 ∧ 0<a 5+b 5 ∧
    3-p+(6-q)+(8-z)+fee25 a b+fee25 b a≤2)
private def profiles := (List.Nat.antidiagonalTuple 6 6).filter eligible
private def bucket (p q : ℕ) := profiles.filter fun a => decide (IsolatedStar.Census.weight a 0=p ∧ IsolatedStar.Census.weight a 1=q)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem scan : ∀ (i : Fin 2) (j : Fin 5),
    (bucket (i.val+1) (j.val+1)).all (fun a => profiles.all (fun b => !possible25 a b))=true := by
  intro i j; fin_cases i <;> fin_cases j <;> decide +kernel

open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- An isolated vertex and a complete two-by-five core are impossible on the
eight common nonneighbors of adjacent degree-seven vertices. -/
theorem adjacent_sevens_no_isolate_two_five_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    ∀ z∈F,(G.neighborFinset z∩F)=∅ →
      ∀ P Q : Finset V,P∪Q=F.erase z → Disjoint P Q → P.card=2 → Q.card=5 →
        ¬(∀ a∈P,∀ b∈Q,G.Adj a b) := by
  apply IsolatedStar.exclude_isolated_biclique G 2 5 (by decide) (by decide) (by decide) _ sat order mass cap uv du dv
  intro a am b bm ha hb ok
  rw [cost25] at ok
  have feasible : possible25 a b=true := decide_eq_true ok
  have eA : a∈profiles := List.mem_filter.mpr ⟨am,decide_eq_true ha⟩
  have eB : b∈profiles := List.mem_filter.mpr ⟨bm,decide_eq_true hb⟩
  change IsolatedStar.sideOK 3 6 a at ha
  unfold IsolatedStar.sideOK at ha
  let i : Fin 2 := ⟨IsolatedStar.Census.weight a 0-1,by omega⟩
  let j : Fin 5 := ⟨IsolatedStar.Census.weight a 1-1,by omega⟩
  have hit : a∈bucket (i.val+1) (j.val+1) := List.mem_filter.mpr ⟨eA,decide_eq_true (by dsimp [i,j]; omega)⟩
  have no := List.all_eq_true.mp (List.all_eq_true.mp (scan i j) _ hit) _ eB
  simp [feasible] at no
#print axioms adjacent_sevens_no_isolate_two_five_86

end TenSix
end Erdos23AdjacentNine
