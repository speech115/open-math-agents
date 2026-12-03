import FourShapes15
import SixNeighbourUnion85

/-! Remove the four-cycle from the four possible repeated-class graphs. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FourCycleExcluded15
open FourShapeTable15 (Label edge shape)
open private N symN from Deficit85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem same_adj {a b u v : V} (au : N G a=N G u) (bv : N G b=N G v) :
    G.Adj a b ↔ G.Adj u v := by
  have lift {a b u v : V} (h : N G a=N G u) (g : N G b=N G v) (e : G.Adj a b) : G.Adj u v := by
    have ub : b∈N G u := h ▸ (G.mem_neighborFinset _ _).mpr e
    have vu : u∈N G v := g ▸ symN G ub
    exact ((G.mem_neighborFinset _ _).mp vu).symm
  exact ⟨lift au bv,lift au.symm bv.symm⟩

private def label : Bool → Bool → Label
  | false,false => 0
  | false,true => 2
  | true,false => 1
  | true,true => 3

private theorem square (t i s j : Bool) :
    edge (shape 3) (label t i) (label s j)=decide (t≠s) := by
  cases t <;> cases i <;> cases s <;> cases j <;> rfl

/-- Eleven vertices represented by a four-cycle of row types would put six
vertices in one independent side and five in the opposite side. The two
rows on the six-side then share at least five neighbours, so their union
has at most eleven vertices. -/
private theorem no_square (tri : G.CliqueFree 3) (order : Fintype.card V=22) (mass : G.edgeFinset.card=85)
    (cap : ∀ x,G.degree x≤8) (bad : ¬∃ col : V → Bool,lossOn G univ col≤34)
    (P : Finset V) (pc : P.card=11) (r : Label → V)
    (cover : ∀ x∈P,∃ i,N G (r i)=N G x)
    (adj : ∀ i j,G.Adj (r i) (r j) ↔ edge (shape 3) i j=true) : False := by
  classical
  let F := fun i => P.filter fun x => N G x=N G (r i)
  let W := fun t => F (label t false) ∪ F (label t true)
  have small (i) : (F i).card≤3 := RowBound85.twin_cap_85 G tri order mass cap bad (r i) _ (fun x xm => (mem_filter.mp xm).2)
  have upper (t) : (W t).card≤6 := (card_union_le _ _).trans (Nat.add_le_add (small _) (small _))
  have rows {x t} (xm : x∈W t) : ∃ b,N G x=N G (r (label t b)) := by
    rcases mem_union.mp xm with h|h
    · exact ⟨false,(mem_filter.mp h).2⟩
    · exact ⟨true,(mem_filter.mp h).2⟩
  have all : P⊆W false∪W true := by
    intro x xm
    obtain ⟨i,ix⟩ := cover x xm
    have m : x∈F i := mem_filter.mpr ⟨xm,ix.symm⟩
    fin_cases i
    · exact mem_union_left _ (mem_union_left _ m)
    · exact mem_union_right _ (mem_union_left _ m)
    · exact mem_union_left _ (mem_union_right _ m)
    · exact mem_union_right _ (mem_union_right _ m)
  have enough := (card_le_card all).trans (card_union_le _ _)
  obtain ⟨t,six,five⟩ : ∃ t : Bool,(W t).card=6 ∧ 5≤(W (!t)).card := by
    have h0 := upper false
    have h1 := upper true
    by_cases e : (W false).card=6
    · exact ⟨false,e,by change 5≤(W true).card; omega⟩
    · exact ⟨true,by omega,by change 5≤(W false).card; omega⟩
  have ind (x) (xm : x∈W t) (y) (ym : y∈W t) : ¬G.Adj x y := by
    obtain ⟨i,ix⟩ := rows xm
    obtain ⟨j,jy⟩ := rows ym
    intro xy
    have h := (adj _ _).mp ((same_adj G ix jy).mp xy)
    rw [square] at h; simp at h
  have many := SixNeighbourUnion85.twelve_neighbours_85 G tri order mass cap bad _ six ind
  let U := N G (r (label t false))
  let Y := N G (r (label t true))
  have sub : (W t).biUnion (N G)⊆U∪Y := by
    intro x xm
    obtain ⟨a,am,xa⟩ := mem_biUnion.mp xm
    obtain ⟨i,ai⟩ := rows am
    cases i
    · exact mem_union_left _ (ai ▸ xa : x∈N G (r (label t false)))
    · exact mem_union_right _ (ai ▸ xa : x∈N G (r (label t true)))
  have common : W (!t)⊆U∩Y := by
    intro x xm
    obtain ⟨j,jx⟩ := rows xm
    have hit (i) : x∈N G (r (label t i)) := by
      apply (G.mem_neighborFinset _ _).mpr
      apply (same_adj G rfl jx).mpr
      apply (adj _ _).mpr
      rw [square]; cases t <;> rfl
    exact mem_inter.mpr ⟨hit false,hit true⟩
  have hi (i) : (N G (r (label t i))).card≤8 := (G.card_neighborFinset_eq_degree _).le.trans (cap _)
  have u : U.card≤8 := hi false
  have y : Y.card≤8 := hi true
  have big := many.trans (card_le_card sub)
  have shared := five.trans (card_le_card common)
  have total := card_union_add_card_inter U Y
  omega

/-- The four repeated classes of a fifteen-type obstruction form a matching,
a path of length two with an isolate, or a four-vertex path. -/
theorem three_actual_shapes_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (fun x => G.neighborFinset x)).card=15) (p : V) (dp : G.degree p=5)
    (bad : ¬∃ col : V → Bool,lossOn G univ col≤34) :
    let P := (univ.filter fun x => ∀ y,G.neighborFinset y=G.neighborFinset x → y=x)ᶜ
    (P.image (fun x => G.neighborFinset x)).card=4 →
      ∃ (r : Label → V) (k : Fin 3), (∀ i,r i∈P) ∧
        Function.Injective (fun i => G.neighborFinset (r i)) ∧
        (∀ x∈P,∃ i,G.neighborFinset (r i)=G.neighborFinset x) ∧
        ∀ i j,G.Adj (r i) (r j) ↔ edge (shape (Fin.castLE (by decide) k)) i j=true := by
  classical
  intro P four
  obtain ⟨r,k,rp,inj,cov,form⟩ := FourShapes15.actual_four_shapes_85 G sat order mass cap types p dp bad four
  have ht := types.ge.trans' (by decide : 14≤15)
  obtain ⟨_,profile⟩ := SmallerProfiles85.remaining_profiles_85 G sat order mass cap ht p dp bad
  change ((_ = 15 ∧ _ ∧ _ ∧ P.card=(P.image (fun x => G.neighborFinset x)).card+7 ∧ _) ∨ (_ = 14 ∧ _)) at profile
  have pc : P.card=11 := by
    rcases profile with h|h
    · omega
    · have contra := h.1; omega
  have no : k≠3 := fun eq => no_square G sat.prop order mass cap bad P pc r cov (eq ▸ form)
  have low : k.val<3 := by have h := k.isLt; by_contra! n; exact no (Fin.ext (by change k.val=3; omega))
  exact ⟨r,⟨k.val,low⟩,rp,inj,cov,form⟩

#print axioms three_actual_shapes_85
end Erdos23AdjacentNine.FourCycleExcluded15
