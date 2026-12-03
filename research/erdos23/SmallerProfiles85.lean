import SixteenCut85

/-! The multiplicity count also describes the two smaller neighbourhood
counts remaining under the H3 lower bound. The fibre sum follows the
argument of FiveFinish17.sixteen_profiles_85. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SmallerProfiles85
open private N S fiberSum from Deficit85
open private repeated_class_size from ContactBudget85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- At fifteen types there are four to seven repeated classes and seven
excess vertices. At fourteen types there are four to eight classes and
eight excess vertices. Every repeated class has size two or three. -/
theorem remaining_profiles_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (types : 14≤(univ.image (fun v => G.neighborFinset v)).card) (p : V) (dp : G.degree p=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let n := (univ.image (fun v => G.neighborFinset v)).card
    let P := (univ.filter fun x => ∀ y,G.neighborFinset y=G.neighborFinset x → y=x)ᶜ
    let J := P.image (fun v => G.neighborFinset v)
    let size := fun Y => (P.filter fun v => G.neighborFinset v=Y).card
    let triples := J.filter fun Y => size Y=3
    (∀ Y∈J,size Y=2 ∨ size Y=3) ∧
      ((n=15 ∧ 4≤J.card ∧ J.card≤7 ∧ P.card=J.card+7 ∧ J.card+triples.card=7) ∨
       (n=14 ∧ 4≤J.card ∧ J.card≤8 ∧ P.card=J.card+8 ∧ J.card+triples.card=8)) := by
  classical
  intro n P J size triples
  let B := S G
  have count := fiberSum G P
  change (∑ Y∈J,size Y)=P.card at count
  have cls (Y) (ym : Y∈J) : size Y=2 ∨ size Y=3 := by
    obtain ⟨x,xp,row⟩ := mem_image.mp ym
    have low := repeated_class_size G P rfl Y ym
    have high := RowBound85.twin_cap_85 G sat.prop order mass cap bad x (P.filter fun v => N G v=Y)
      (fun v vm => (mem_filter.mp vm).2.trans row.symm)
    change 2≤size Y at low
    change size Y≤3 at high
    omega
  have inj : Set.InjOn (N G) B := fun _ _ _ ym eq => (mem_filter.mp ym).2 _ eq
  have ds : Disjoint (B.image (N G)) J := by
    apply Finset.disjoint_left.mpr
    intro Y yb yp
    obtain ⟨x,xm,rfl⟩ := mem_image.mp yb
    obtain ⟨v,vm,eq⟩ := mem_image.mp yp
    exact mem_compl.mp vm (((mem_filter.mp xm).2 v eq).symm ▸ xm)
  have total := card_compl_add_card B
  change P.card+B.card=Fintype.card V at total
  have parts : B.card+J.card=n := by
    rw [←card_image_of_injOn inj,←card_union_of_disjoint ds,show J=P.image (N G) from rfl,
      ←image_union,show B∪P=univ from union_compl _]
  have form := sum_congr (s₁:=J) rfl (fun Y ym => show size Y=2+(if size Y=3 then 1 else 0) by
    rcases cls Y ym with h|h <;> simp [h])
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,sum_boole,Nat.cast_id,count] at form
  change P.card=J.card*2+triples.card at form
  have few : triples.card≤J.card := card_le_card (filter_subset _ _)
  have lo : 14≤n := types
  have hi : ¬16≤n := fun h => bad (SixteenCut85.sixteen_or_more_cut_85 G sat order mass cap h p dp)
  refine ⟨cls,?_⟩
  by_cases eq : n=15
  · left; exact ⟨eq,by omega,by omega,by omega,by omega⟩
  · right; exact ⟨by omega,by omega,by omega,by omega,by omega⟩

#print axioms remaining_profiles_85
end Erdos23AdjacentNine.SmallerProfiles85
