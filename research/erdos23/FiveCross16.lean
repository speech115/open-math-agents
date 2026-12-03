import FiveTotals16

/-! Two occupied low-pair partitions in the five-class profile. The two
partition indices include the choice of which side is listed first. -/
open Finset SimpleGraph
namespace Erdos23AdjacentNine.FiveCross16
open FiveBlock16 (Label Trace)
open FiveLowModel16 (Labels trace seen size)
open FourSides16 (pairAt opposite)
open SixteenExchange (lows fullRows uniques)
open LowPairs16 (lowPair repeatedRow)
open private neighbor_independent mask mask_add from AdjacentNine
open private sees from FiveLowModel16

def rowPair (q r : Fin 6) : Fin 7 → Finset (Fin 4) :=
  ![pairAt q,pairAt (opposite q),pairAt (opposite q),pairAt r,pairAt r,
    pairAt (opposite r),pairAt (opposite r)]

def rowTrace : Fin 7 → Trace := ![{3,4},{0,1},{0,2},{0,1},{1,3},{0,2},{2,4}]

private def rowsAt (q r : Fin 6) (i : Fin 4) := univ.filter fun a => i∈rowPair q r a
private def possibleLow (q r : Fin 6) (j : Label) :=
  univ.filter fun i => ∀ a : Fin 7,j∈rowTrace a → i∉rowPair q r a
private def possibleEdges (q r : Fin 6) :=
  (univ : Finset (Sym2 (Fin 4))).filter fun e =>
    ¬e.IsDiag ∧ ∀ a : Fin 7,¬e.toFinset⊆rowPair q r a

private theorem layout : ∀ q r : Fin 6,r≠q → r≠opposite q →
    (possibleEdges q r).card=2 ∧ ∀ i : Fin 4,
    (∃ h : Fin 4,s(i,h)∈possibleEdges q r) ∧
    (∃ j : Label,j≠0 ∧ possibleLow q r j={i}) ∧ 3≤(rowsAt q r i).card := by
  intro q; fin_cases q <;> decide +kernel

open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- A realization of the two listed blocks. The low numbering and the
two independently oriented partitions can be chosen freely. -/
structure Crossing (M : Labels G) where
  low : Fin 4 ≃ ↥(lows G)
  row : Fin 7 ↪ V
  full : ∀ a,row a∈fullRows G
  q : Fin 6
  r : Fin 6
  distinct : r≠q
  crossing : r≠opposite q
  contacts : ∀ a i,i∈rowPair q r a ↔ (low i).val∈lowPair G (row a)
  traces : ∀ a,trace G M (row a)=rowTrace a

private theorem internal_edge (M : Labels G) (D : Crossing G M) (tri : G.CliqueFree 3)
    (two : (G.induce (lows G : Set V)).edgeFinset.card=2) (i : Fin 4) :
    1≤(lowPair G (D.low i).val).card := by
  classical
  let H := G.induce (lows G : Set V)
  let K := H.comap D.low
  have kc : K.edgeFinset.card=2 := (SimpleGraph.Iso.comap D.low H).card_edgeFinset_eq.trans two
  have sub : K.edgeFinset⊆possibleEdges D.q D.r := by
    intro e
    induction e using Sym2.ind with
    | h a b =>
      intro em
      have ab : G.Adj (D.low a).val (D.low b).val := K.mem_edgeFinset.mp em
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_,?_⟩
      · rw [Sym2.mk_isDiag_iff]
        rintro rfl; exact ab.ne rfl
      · intro v hv
        have aa := (D.contacts v a).mp (hv (by simp))
        have bb := (D.contacts v b).mp (hv (by simp))
        exact neighbor_independent G tri (D.row v) _ _ (mem_inter.mp aa).1 (mem_inter.mp bb).1 ab
  obtain ⟨ec,all⟩ := layout D.q D.r D.distinct D.crossing
  have eq := eq_of_subset_of_card_le sub (kc ▸ ec.le)
  obtain ⟨h,hm⟩ := (all i).1
  have edge : G.Adj (D.low i).val (D.low h).val := K.mem_edgeFinset.mp (eq.symm ▸ hm)
  exact card_pos.mpr ⟨(D.low h).val,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr edge,(D.low h).property⟩⟩

private theorem repeated_contacts (M : Labels G) (D : Crossing G M) (tri : G.CliqueFree 3)
    (contact : ∀ j : Label,j≠0 → (lowPair G (M.rep j)).Nonempty) (i : Fin 4) :
    2≤(repeatedRow G (D.low i).val).card := by
  classical
  obtain ⟨j,jn,only⟩ := ((layout D.q D.r D.distinct D.crossing).2 i).2.1
  obtain ⟨v,vm⟩ := contact j jn
  obtain ⟨k,hk⟩ := D.low.surjective ⟨v,(mem_inter.mp vm).2⟩
  have vk := congrArg Subtype.val hk
  have kp : k∈possibleLow D.q D.r j := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro a ja ka
    have rep := (seen G M (D.row a) j).mp ((D.traces a).symm ▸ ja)
    have low := (mem_inter.mp ((D.contacts a k).mp ka)).1
    have adj := (G.mem_neighborFinset _ _).mp (mem_inter.mp vm).1
    exact neighbor_independent G tri (D.row a) _ _ rep low (vk.symm ▸ adj)
  have ki : k=i := mem_singleton.mp (only ▸ kp)
  subst k
  have ji : j∈trace G M (D.low i).val := (seen G M _ _).mpr
    ((G.mem_neighborFinset _ _).mpr (vk.symm ▸ ((G.mem_neighborFinset _ _).mp (mem_inter.mp vm).1).symm))
  have bound := card_le_card (show ((uniques G)ᶜ.filter fun x => M.label x=j)⊆repeatedRow G (D.low i).val by
    intro x xm
    obtain ⟨xp,xj⟩ := mem_filter.mp xm
    exact mem_inter.mpr ⟨(sees G M _ x xp).mp (xj ▸ ji),xp⟩)
  rwa [M.count j,show size j=2 by simp [size,jn]] at bound

/-- With two low-low edges and a low neighbour for each pair class,
the two crossing blocks force degree at least six at every low vertex. -/
theorem crossing_low_degree (M : Labels G) (D : Crossing G M) (tri : G.CliqueFree 3)
    (sub : lows G⊆uniques G) (two : (G.induce (lows G : Set V)).edgeFinset.card=2)
    (contact : ∀ j : Label,j≠0 → (lowPair G (M.rep j)).Nonempty)
    (p : V) (pl : p∈lows G) : 6≤G.degree p := by
  classical
  obtain ⟨i,hi⟩ := D.low.surjective ⟨p,pl⟩
  have ip := congrArg Subtype.val hi
  change (D.low i).val=p at ip
  subst p
  let x := (D.low i).val
  have lower := card_le_card (show (rowsAt D.q D.r i).map D.row⊆G.neighborFinset x∩fullRows G by
    intro v vm
    obtain ⟨a,am,rfl⟩ := mem_map.mp vm
    have ax := (mem_inter.mp ((D.contacts a i).mp (mem_filter.mp am).2)).1
    exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp ax).symm,D.full a⟩)
  rw [card_map] at lower
  have rows := ((layout D.q D.r D.distinct D.crossing).2 i).2.2
  have rep := repeated_contacts G M D tri contact i
  have low := internal_edge G M D tri two i
  have a := mask_add G x (lows G) (fullRows G) (show Disjoint _ _ from disjoint_sdiff)
  rw [show lows G∪fullRows G=uniques G from union_sdiff_of_subset sub] at a
  have b := mask_add G x (uniques G) (uniques G)ᶜ disjoint_compl_right
  rw [union_compl _,show mask G univ x=G.neighborFinset x by simp [mask],G.card_neighborFinset_eq_degree] at b
  change (G.neighborFinset x∩uniques G).card=(lowPair G x).card+(G.neighborFinset x∩fullRows G).card at a
  change G.degree x=(G.neighborFinset x∩uniques G).card+(repeatedRow G x).card at b
  change 6≤G.degree x
  change 1≤(lowPair G x).card at low
  change 2≤(repeatedRow G x).card at rep
  omega

#print axioms crossing_low_degree
/-- The crossing realization yields the required cut in the degree-five
branch whenever both low edges and all four pair contacts occur. -/
theorem crossing_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (fun v => G.neighborFinset v)).card=16)
    (p : V) (dp : G.degree p=5) (M : Labels G) (D : Crossing G M)
    (two : (G.induce (lows G : Set V)).edgeFinset.card=2)
    (contact : ∀ j : Label,j≠0 → (lowPair G (M.rep j)).Nonempty) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  by_contra bad
  obtain ⟨_,sub,_,_⟩ := ContactBudget85.low_contact_budget_85 G sat order mass cap
    (show 14≤(univ.image (fun i => G.neighborFinset i)).card by omega) p dp bad
  have lower := crossing_low_degree G M D sat.prop sub two contact p
    (mem_filter.mpr ⟨mem_univ _,by omega⟩)
  omega

#print axioms crossing_cut_85
end Erdos23AdjacentNine.FiveCross16
