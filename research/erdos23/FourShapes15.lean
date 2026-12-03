import FourRepeatPair15
import FourShapeTable15

/-! Lift the four-vertex classification to the actual repeated rows of the graph. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FourShapes15
open FourShapeTable15 (Label Word edge shape)
open private N symN from Deficit85
open private neighbor_independent from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- In a counterexample with fifteen rows and four repeated types,
representatives in the original graph realize one of the four shapes. -/
theorem actual_four_shapes_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (fun x => G.neighborFinset x)).card=15) (p : V) (dp : G.degree p=5)
    (bad : ¬∃ col : V → Bool,lossOn G univ col≤34) :
    let P := (univ.filter fun x => ∀ y,G.neighborFinset y=G.neighborFinset x → y=x)ᶜ
    (P.image (fun x => G.neighborFinset x)).card=4 →
      ∃ (r : Label → V) (k : Fin 4), (∀ i,r i∈P) ∧
        Function.Injective (fun i => G.neighborFinset (r i)) ∧
        (∀ x∈P,∃ i,G.neighborFinset (r i)=G.neighborFinset x) ∧
        ∀ i j,G.Adj (r i) (r j) ↔ edge (shape k) i j=true := by
  classical
  intro P four
  let J := P.image (N G)
  let idx := J.equivFinOfCardEq four
  have pick (i : Label) : ∃ v∈P,N G v=(idx.symm i).val := mem_image.mp (idx.symm i).property
  choose r rp row using pick
  have inj : Function.Injective (fun i => N G (r i)) := by
    intro i j h
    exact idx.symm.injective (Subtype.ext ((row i).symm.trans (h.trans (row j))))
  have cover (x) (xp : x∈P) : ∃ i,N G (r i)=N G x := by
    let j : ↥J := ⟨N G x,mem_image_of_mem _ xp⟩
    exact ⟨idx j,(row _).trans (congrArg Subtype.val (idx.symm_apply_apply j))⟩
  let b := fun i j => decide (G.Adj (r i) (r j))
  let u : Word := (b 0 1,b 0 2,b 0 3,b 1 2,b 1 3,b 2 3)
  have adj (i j : Label) : G.Adj (r i) (r j) ↔ edge u i j=true := by
    fin_cases i <;> fin_cases j <;> simp [FourShapeTable15.edge,u,b,SimpleGraph.adj_comm] <;> exact G.adj_comm _ _
  have tri (i j k) (ij : edge u i j=true) (jk : edge u j k=true) : edge u i k=false := by
    have no := neighbor_independent G sat.prop (r j) (r i) (r k)
      ((G.mem_neighborFinset _ _).mpr ((adj i j).mpr ij).symm)
      ((G.mem_neighborFinset _ _).mpr ((adj j k).mpr jk))
    exact Bool.eq_false_iff.mpr fun t => no ((adj i k).mpr t)
  have degree (i) : (univ.filter fun j => edge u i j=true).card≤2 := by
    let T := univ.filter fun j => edge u i j=true
    have sub : T.image (fun j => N G (r j))⊆((N G (r i)∩P).image (N G)) := by
      intro y ym
      obtain ⟨j,jm,rfl⟩ := mem_image.mp ym
      exact mem_image_of_mem _ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((adj i j).mpr (mem_filter.mp jm).2),rp j⟩)
    have h := card_le_card sub
    rw [card_image_of_injective _ inj] at h
    change T.card≤2
    by_contra! too
    exact bad (FourRepeatGraph15.three_neighbours_cut_85 G sat order mass cap types p dp four (r i) (rp i)
      ((Nat.succ_le_of_lt too).trans h))
  have iso (i) (none : ¬∃ k,edge u i k=true) : Disjoint (N G (r i)) P := by
    apply Finset.disjoint_left.mpr
    intro y ym yp
    obtain ⟨j,jy⟩ := cover y yp
    have v : r i∈N G (r j) := jy.symm ▸ symN G ym
    exact none ⟨j,(adj i j).mp ((G.mem_neighborFinset _ _).mp (symN G v))⟩
  have few (i j) (ne : i≠j) : (∃ k,edge u i k=true) ∨ (∃ k,edge u j k=true) := by
    by_contra! neither
    exact bad (FourRepeatPair15.two_isolated_cut_85 G sat order mass cap types p dp four
      (r i) (rp i) (r j) (rp j) (fun eq => ne (inj eq))
      (iso i (fun ⟨k,t⟩ => by simp [neither.1 k] at t)) (iso j (fun ⟨k,t⟩ => by simp [neither.2 k] at t)))
  obtain ⟨k,f,bj,form⟩ := FourShapeTable15.classify u tri degree few
  refine ⟨r ∘ f,k,fun i => rp _,inj.comp bj.1,?_,?_⟩
  · intro x xp
    obtain ⟨i,ix⟩ := cover x xp
    obtain ⟨j,rfl⟩ := bj.2 i
    exact ⟨j,ix⟩
  · intro i j
    exact (adj (f i) (f j)).trans (by rw [form])

#print axioms actual_four_shapes_85
end Erdos23AdjacentNine.FourShapes15
