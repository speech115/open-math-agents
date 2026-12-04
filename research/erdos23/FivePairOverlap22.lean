import ShortfallOneCut22

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FivePairOverlap22
open FiveTotals16 (edgesOn)
open TripleExteriorFrame85 (Frame)
open private mask Independent mask_disjoint neighbor_independent from AdjacentNine
open private N symN from Deficit85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- For two nonadjacent exterior vertices of exterior degree five,
moving both leaves only eighteen errors even when both are full.
Any deficit in their global degrees improves this to seventeen. -/
theorem full {A B : Finset V} {p q} (F : Frame G A B) (cap : ∀ x,G.degree x≤8)
    (mass : edgesOn G B=22) (pb : p∈B) (qb : q∈B) (ne : p≠q) (non : ¬G.Adj p q)
    (dp : (mask G B p).card=5) (dq : (mask G B q).card=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) : G.degree p=8 ∧ G.degree q=8 := by
  classical
  let P : Finset V := {p,q}
  have sub : P⊆B := insert_subset pb (singleton_subset_iff.mpr qb)
  have ind : Independent G P := by
    intro x hx y hy e
    simp only [P,mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · exact G.loopless.irrefl _ e
    · exact non e
    · exact non e.symm
    · exact G.loopless.irrefl _ e
  have cost := TripleExteriorFrame85.shore_exact G F P sub ind
  have vol := FiveSets23.independent_volume G B P sub ind
  have no : 34<lossOn G univ (fun i => decide (i∈A∪P)) := Nat.lt_of_not_ge (fun h => bad ⟨_,h⟩)
  simp only [P,sum_pair ne,dp,dq,mass] at vol cost
  change 34<lossOn G univ (fun i => decide (i∈A∪{p,q})) at no
  have cp := cap p; have cq := cap q
  omega

/-- An overlap of at most two leaves at most three exterior vertices
outside the union of the two neighbourhoods. No A row can fit there.
The two centres therefore use six distinct neighbours on A; a common
exterior neighbour would have global degree at most five. -/
theorem three (tri : G.CliqueFree 3) {A B : Finset V} {p q}
    (F : Frame G A B) (cap : ∀ x,G.degree x≤8) (floor : ∀ x,6≤G.degree x)
    (mass : edgesOn G B=22) (pb : p∈B) (qb : q∈B) (ne : p≠q) (non : ¬G.Adj p q)
    (dp : (mask G B p).card=5) (dq : (mask G B q).card=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) : 3≤(mask G B p∩mask G B q).card := by
  classical
  let X := mask G B p
  let Y := mask G B q
  let U := X∪Y
  let W := B\U
  let I := mask G A p
  let J := mask G A q
  obtain ⟨gp,gq⟩ := full G F cap mass pb qb ne non dp dq bad
  have ub : U⊆B := union_subset inter_subset_right inter_subset_right
  have uc := card_union_add_card_inter X Y
  have wc : W.card=B.card-U.card := card_sdiff_of_subset ub
  change U.card+(X∩Y).card=X.card+Y.card at uc
  change X.card=5 at dp; change Y.card=5 at dq
  rw [F.sizeB] at wc
  have pw : p∈W := mem_sdiff.mpr ⟨pb,fun h => (mem_union.mp h).elim
    (fun k => G.loopless.irrefl p ((G.mem_neighborFinset _ _).mp (mem_inter.mp k).1))
    (fun k => non ((G.mem_neighborFinset _ _).mp (mem_inter.mp k).1).symm)⟩
  have qw : q∈W := mem_sdiff.mpr ⟨qb,fun h => (mem_union.mp h).elim
    (fun k => non ((G.mem_neighborFinset _ _).mp (mem_inter.mp k).1))
    (fun k => G.loopless.irrefl q ((G.mem_neighborFinset _ _).mp (mem_inter.mp k).1))⟩
  have count := card_le_card (insert_subset pw (singleton_subset_iff.mpr qw) : ({p,q} : Finset V)⊆W)
  rw [card_pair ne] at count
  change 3≤(X∩Y).card
  by_contra! few
  have lim : W.card≤3 := by omega
  obtain ⟨v,vm⟩ := card_pos.mp (show 0<(X∩Y).card by omega)
  have outside {w : V} (wp : w∈N G p) (wq : w∈N G q) : mask G B w⊆W := by
    intro i h
    refine mem_sdiff.mpr ⟨(mem_inter.mp h).2,?_⟩
    intro iu
    have e := (G.mem_neighborFinset _ _).mp (mem_inter.mp h).1
    exact (mem_union.mp iu).elim (fun k => neighbor_independent G tri p w i wp (mem_inter.mp k).1 e)
      (fun k => neighbor_independent G tri q w i wq (mem_inter.mp k).1 e)
  have dis : Disjoint I J := by
    apply Finset.disjoint_left.mpr
    intro w wi wj
    have h := ((ContactLedger22.rows G F cap mass).2 w (mem_inter.mp wi).2).1
    have b := card_le_card (outside (mem_inter.mp wi).1 (mem_inter.mp wj).1)
    omega
  have vp := (mem_inter.mp (mem_inter.mp vm).1).1
  have vq := (mem_inter.mp (mem_inter.mp vm).2).1
  have vb := (mem_inter.mp (mem_inter.mp vm).1).2
  have vBound := card_le_card (outside vp vq)
  have av : Disjoint (I∪J) (mask G A v) := disjoint_union_left.mpr ⟨mask_disjoint G tri A ((G.mem_neighborFinset _ _).mp vp),mask_disjoint G tri A ((G.mem_neighborFinset _ _).mp vq)⟩
  have c := card_le_card (union_subset (union_subset inter_subset_right inter_subset_right) inter_subset_right : (I∪J)∪mask G A v⊆A)
  rw [card_union_of_disjoint av,card_union_of_disjoint dis,F.sizeA] at c
  have pdeg := F.degreeB p pb; have qdeg := F.degreeB q qb; have vdeg := F.degreeB v vb
  change G.degree p=I.card+X.card at pdeg
  change G.degree q=J.card+Y.card at qdeg
  have ff := floor v; omega

#print axioms full
#print axioms three
end Erdos23AdjacentNine.FivePairOverlap22
