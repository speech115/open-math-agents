import Rectangle23

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.BalancedResidual23
open FiveTotals16 (edgesOn)
open TripleExteriorFrame85 (Frame exterior)
open TwinRegion85 (twins)
open TwentyThreeShores85 (Shores budget swap missing_count)
open SingleContact23 (Dominates)
open BalancedHoles85 (extra)
open private mask mask_disjoint Independent neighbor_independent from AdjacentNine
open private N from Deficit85
open private holes attachment_holes from DenseNeighborhoodCut
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem pairs {u v : ℕ} (a : 2≤u) (b : 2≤v) (area : u*v≤2+u+v) :
    (u=2 ∧ (v=2 ∨ v=3 ∨ v=4)) ∨ (v=2 ∧ (u=2 ∨ u=3 ∨ u=4)) := by
  have total : u+v≤6 := by
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le a
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le b
    subst u; subst v
    nlinarith only [area,Nat.zero_le (i*j)]
  have uh : u≤4 := by omega
  have vh : v≤4 := by omega
  interval_cases u <;> interval_cases v <;> omega

/-- Only two oriented contact patterns can survive at 23 exterior edges.
They have respectively two or one missing crossing pairs outside the
rectangle forced by triangle-freeness. -/
theorem remaining (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (a : V) (deg : G.degree a=8) (three : (twins G a).card=3)
    (ex : edgesOn G (exterior G a)=23) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let B := exterior G a
    (∃ w∈B,(mask G B w).card≤3) ∧
    ∃ s∈B,∃ t∈B,G.Adj s t ∧ ∃ z,
      let X := mask G B s
      let Y := mask G B t
      Shores G B X Y z ∧ (mask G X z).card=2 ∧
      ((mask G Y z).card=2 ∨ (mask G Y z).card=3) ∧
      (extra G X Y z).card+(mask G Y z).card=4 := by
  classical
  let A := N G a
  let B := exterior G a
  have F : Frame G A B := TripleExteriorFrame85.frame G sat.prop order mass a deg three
  have ia : Independent G A := fun x hx y hy => neighbor_independent G sat.prop a x y hx hy
  have dom : Dominates G A B := fun _ hw _ hx h => ExteriorTypes85.dominates G sat hw hx h
  have m : edgesOn G B=23 := ex
  obtain ⟨low,s,sm,t,tm,st,p,q,one⟩ := MinFourExterior23.remaining G sat.prop F cap ia m bad
  refine ⟨low,?_⟩
  let X := mask G B s
  let Y := mask G B t
  have xb : X⊆B := inter_subset_right
  have yb : Y⊆B := inter_subset_right
  have dis : Disjoint X Y := mask_disjoint G sat.prop B st
  change (B\(X∪Y)).card=1 at one
  obtain ⟨z,hz⟩ := card_eq_one.mp one
  have out := mem_sdiff.mp (show z∈B\(X∪Y) by rw [hz]; simp)
  have cov := union_sdiff_of_subset (union_subset xb yb)
  rw [hz] at cov
  have L : Shores G B X Y z := ⟨p,q,dis,out.2,cov,
    fun x hx y hy => neighbor_independent G sat.prop s x y (mem_inter.mp hx).1 (mem_inter.mp hy).1,
    fun x hx y hy => neighbor_independent G sat.prop t x y (mem_inter.mp hx).1 (mem_inter.mp hy).1⟩
  have tx : t∈X := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr st,tm⟩
  have sy : s∈Y := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr st.symm,sm⟩
  have two {I J} {w : V} (K : Shores G B I J z) (wi : w∈I) (anc : mask G B w=J) : 2≤(mask G J z).card := by
    have pos := (budget G F K ia cap m bad).1
    have ne : (mask G J z).card≠1 := fun h => bad (SingleContact23.cut G sat.prop F K ia cap m dom wi anc h)
    omega
  have count {I J} (K : Shores G B I J z) (u : (mask G I z).card=2) :
      (extra G I J z).card+(mask G J z).card=4 := by
    have forced : (mask G I z) ×ˢ (mask G J z)⊆holes G I J := attachment_holes G sat.prop I J z
    rw [extra,card_sdiff_of_subset forced,missing_count G K m,card_product,u]
    have b := card_le_card forced
    rw [card_product,missing_count G K m,u] at b
    omega
  have forced : (mask G X z) ×ˢ (mask G Y z)⊆holes G X Y := attachment_holes G sat.prop X Y z
  have h := card_le_card forced
  rw [card_product,missing_count G L m] at h
  rcases pairs (two (swap G L) sy rfl) (two L tx rfl) h with ⟨u,v⟩|⟨v,u⟩
  · have no := fun j => bad (Rectangle23.cut G sat.prop F L ia cap m dom u j)
    exact ⟨s,sm,t,tm,st,z,L,u,v.imp_right (fun j => j.resolve_right no),count L u⟩
  · have no := fun j => bad (Rectangle23.cut G sat.prop F (swap G L) ia cap m dom v j)
    exact ⟨t,tm,s,sm,st.symm,z,swap G L,v,u.imp_right (fun j => j.resolve_right no),count (swap G L) v⟩

#print axioms remaining
end Erdos23AdjacentNine.BalancedResidual23
