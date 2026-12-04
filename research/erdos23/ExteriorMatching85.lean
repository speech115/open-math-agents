import ExteriorWingMove85

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.ExteriorMatching85
open FiveTotals16 (edgesOn)
open private mask Independent neighbor_independent mask_disjoint from AdjacentNine
open private zero_edges from SixteenEvenCut85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

theorem star_of_meeting (D : Finset V) (tri : G.CliqueFree 3) (positive : 0<edgesOn G D)
    (meet : ∀ {i j k l},i∈D → j∈D → k∈D → l∈D → G.Adj i j → G.Adj k l →
      i=k ∨ i=l ∨ j=k ∨ j=l) : ∃ c∈D,Independent G (D.erase c) := by
  classical
  obtain ⟨i,im,j,jm,ij⟩ : ∃ i∈D,∃ j∈D,G.Adj i j := by
    by_contra! none
    have z := zero_edges G D (fun _ xm _ ym _ => none _ xm _ ym)
    omega
  by_cases ind : Independent G (D.erase i)
  · exact ⟨i,im,ind⟩
  · obtain ⟨k,km,l,lm,kl⟩ : ∃ k∈D.erase i,∃ l∈D.erase i,G.Adj k l := by
      by_contra! none
      exact ind none
    obtain ⟨ki,kd⟩ := mem_erase.mp km
    obtain ⟨li,ld⟩ := mem_erase.mp lm
    have incident := meet im jm kd ld ij kl
    obtain ⟨z,zd,zi,jz⟩ : ∃ z∈D,z≠i ∧ G.Adj j z := by
      rcases incident with eq|eq|rfl|rfl
      · exact (ki eq.symm).elim
      · exact (li eq.symm).elim
      · exact ⟨l,ld,li,kl⟩
      · exact ⟨k,kd,ki,kl.symm⟩
    refine ⟨j,jm,?_⟩
    intro x xm y ym xy
    obtain ⟨xj,xd⟩ := mem_erase.mp xm
    obtain ⟨yj,yd⟩ := mem_erase.mp ym
    have mi := meet xd yd im jm xy ij
    have mz := meet xd yd zd jm xy jz.symm
    have iz := neighbor_independent G tri j i z ((G.mem_neighborFinset _ _).mpr ij.symm) ((G.mem_neighborFinset _ _).mpr jz)
    have ei : x=i ∨ y=i := by tauto
    have ez : x=z ∨ y=z := by tauto
    rcases ei with xi|yi <;> rcases ez with xz|yz
    · exact zi (xz.symm.trans xi)
    · exact iz (xi ▸ yz ▸ xy)
    · exact iz (yi ▸ xz ▸ xy.symm)
    · exact zi (yz.symm.trans yi)

/-- Two disjoint edges account for at most ten wing contacts each;
the two remaining exterior rows together account for at most twice m. -/
theorem star_of_sum {m : ℕ} (D W : Finset V) (dc : D.card=6) (wc : W.card=10)
    (tri : G.CliqueFree 3) (rows : ∀ x∈D,(mask G W x).card≤m)
    (total : 20+2*m<(∑ x∈D,(mask G W x).card)) (positive : 0<edgesOn G D) :
    ∃ c∈D,Independent G (D.erase c) := by
  classical
  let h := fun x => (mask G W x).card
  have bound {x y} (xy : G.Adj x y) : h x+h y≤10 := by
    rw [←wc,←card_union_of_disjoint (mask_disjoint G tri W xy)]
    exact card_le_card (union_subset inter_subset_right inter_subset_right)
  have meet {i j k l} (im : i∈D) (jm : j∈D) (km : k∈D) (lm : l∈D)
      (ij : G.Adj i j) (kl : G.Adj k l) : i=k ∨ i=l ∨ j=k ∨ j=l := by
    by_contra! different
    let P : Finset V := {i,j}
    let Q : Finset V := {k,l}
    have pair (x y : V) (ne : x≠y) : (∑ v∈({x,y}:Finset V),h v)=h x+h y := by simp [ne]
    have dis : Disjoint P Q := by
      obtain ⟨a,b,c,d⟩ := different
      simp [P,Q,a.symm,b.symm,c.symm,d.symm]
    have sub : P∪Q⊆D := union_subset (by simpa only [P,insert_subset_iff,singleton_subset_iff] using And.intro im jm) (by simpa only [Q,insert_subset_iff,singleton_subset_iff] using And.intro km lm)
    have size : (P∪Q).card=4 := by rw [card_union_of_disjoint dis]; simp [P,Q,ij.ne,kl.ne]
    have rem := sum_le_sum (s:=D\(P∪Q)) (fun v vm => rows v (mem_sdiff.mp vm).1)
    rw [sum_const,Nat.nsmul_eq_mul,card_sdiff_of_subset sub,dc,size] at rem
    have sum := sum_sdiff (f:=h) sub
    rw [sum_union dis,pair i j ij.ne,pair k l kl.ne] at sum
    have b₁ := bound ij
    have b₂ := bound kl
    change (∑ v∈D\(P∪Q),h v)≤_ at rem
    change 20+2*m<(∑ v∈D,h v) at total
    omega
  exact star_of_meeting G D tri positive meet

theorem star (D W : Finset V) (dc : D.card=6) (wc : W.card=10)
    (tri : G.CliqueFree 3) (rows : ∀ x∈D,(mask G W x).card≤7)
    (total : (∑ x∈D,(mask G W x).card)=36) (positive : 0<edgesOn G D) :
    ∃ c∈D,Independent G (D.erase c) :=
  star_of_sum G D W dc wc tri rows (by omega) positive

#print axioms star_of_meeting
#print axioms star_of_sum
#print axioms star
end Erdos23AdjacentNine.ExteriorMatching85
