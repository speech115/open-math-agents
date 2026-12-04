import TwoFivesBlocks22

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.TwoFivesNormalize22
open TripleExteriorFrame85 (exterior Frame)
open TwoFivesBlocks22 (blocks)
open TwoFivesLabels22 (tag)
open TwinRegion85 (twins)
open FiveTotals16 (edgesOn)
open private mask from AdjacentNine
open private N from Deficit85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Each common neighbour sees all three twins; exactly one has a four-vertex exterior row. -/
theorem short_row {A B : Finset V} (F : Frame G A B) (cap : ∀ x,G.degree x≤8) (m : edgesOn G B=22) :
    ∃ w∈A,(mask G B w).card=4 ∧ ∀ x∈A.erase w,(mask G B x).card=5 := by
  classical
  let L := A.filter fun x => G.degree x<8
  obtain ⟨few,rows⟩ := ContactLedger22.rows G F cap m
  have pos : L.Nonempty := by
    by_contra empty
    have all : ∀ x∈A,G.degree x=8 := by
      intro x xa
      by_contra ne
      exact empty ⟨x,mem_filter.mpr ⟨xa,show G.degree x<8 by have := cap x; omega⟩⟩
    have tot := F.sumA
    rw [sum_congr rfl all,sum_const,Nat.nsmul_eq_mul,F.sizeA,m] at tot
    omega
  obtain ⟨w,hw⟩ := card_eq_one.mp (show L.card=1 by have := card_pos.mpr pos; change L.card≤1 at few; omega)
  have wm := mem_filter.mp (hw.symm ▸ mem_singleton_self w : w∈L)
  have dw := F.degreeA w wm.1
  have rw' := rows w wm.1
  refine ⟨w,wm.1,by omega,?_⟩
  intro x h
  obtain ⟨ne,xa⟩ := mem_erase.mp h
  have hi : ¬G.degree x<8 := fun l => ne (mem_singleton.mp (hw ▸ (mem_filter.mpr ⟨xa,l⟩ : x∈L)))
  have eq := F.degreeA x xa; have := cap x; omega

/-- All nine blocks are labelled simultaneously. The matrix of the original graph is
read through a bijection, so this reduction also retains nonedges and repeated rows. -/
theorem normalize (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (many : 14≤(univ.image (N G)).card) (a : V) (deg : G.degree a=8)
    (three : (twins G a).card=3) (m : edgesOn G (exterior G a)=22)
    (bad : ¬∃ f : V → Bool,lossOn G univ f≤34) :
    let A := N G a
    let B := exterior G a
    ∃ p∈B,∃ q∈B,∃ w∈A,
      let X := mask G B p
      let Y := mask G B q
      let c := (X∩Y).card
      p≠q ∧ ¬G.Adj p q ∧ X.card=5 ∧ Y.card=5 ∧ 3≤c ∧ c≤5 ∧
      G.degree p=8 ∧ G.degree q=8 ∧
      (∀ x∈B\{p,q},2≤(mask G B x).card ∧ (mask G B x).card≤4) ∧
      (mask G B w).card=4 ∧ (∀ x∈A.erase w,(mask G B x).card=5) ∧
      ∃ e : Fin 22 ≃ V,∀ k,e k∈blocks B X Y A (twins G a) p q w (tag c k) := by
  classical
  let A := N G a
  let B := exterior G a
  let T := twins G a
  have F := TripleExteriorFrame85.frame G sat.prop order mass a deg three
  obtain ⟨bounds,_,p,pb,q,qb,ne,non,only,gp,gq,lo⟩ := TwoFivesFrontier22.remaining G sat order mass cap many a deg three m bad
  obtain ⟨w,wa,short,full⟩ := short_row G F cap m
  let X := mask G B p
  let Y := mask G B q
  have xc := (mem_filter.mp (only.symm ▸ mem_insert_self p {q} : p∈B.filter fun x => (mask G B x).card=5)).2
  have yc := (mem_filter.mp (only.symm ▸ mem_insert_of_mem (mem_singleton_self q) : q∈B.filter fun x => (mask G B x).card=5)).2
  have dis : Disjoint A T := disjoint_left.mpr (fun x xa xt =>
    G.loopless.irrefl x ((G.mem_neighborFinset _ _).mp ((mem_filter.mp xt).2 ▸ xa : x∈N G x)))
  have tb : Disjoint T B := (show Disjoint (A∪T) B from disjoint_compl_right).mono_left (show T⊆A∪T from subset_union_right)
  have ps : p∈B\(X∪Y) := mem_sdiff.mpr ⟨pb,fun h => (mem_union.mp h).elim
    (fun k => G.loopless.irrefl p ((G.mem_neighborFinset _ _).mp (mem_inter.mp k).1))
    (fun k => non ((G.mem_neighborFinset _ _).mp (mem_inter.mp k).1).symm)⟩
  have qs : q∈B\(X∪Y) := mem_sdiff.mpr ⟨qb,fun h => (mem_union.mp h).elim
    (fun k => non ((G.mem_neighborFinset _ _).mp (mem_inter.mp k).1))
    (fun k => G.loopless.irrefl q ((G.mem_neighborFinset _ _).mp (mem_inter.mp k).1))⟩
  refine ⟨p,pb,q,qb,w,wa,ne,non,xc,yc,lo,(card_le_card (inter_subset_left : X∩Y⊆X)).trans xc.le,gp,gq,?_,short,full,?_⟩
  · intro x h
    obtain ⟨xb,no⟩ := mem_sdiff.mp h
    obtain ⟨lower,upper⟩ := bounds x xb
    have nf : (mask G B x).card≠5 := fun eq => no (only ▸ (mem_filter.mpr ⟨xb,eq⟩ : x∈B.filter fun u => (mask G B u).card=5))
    change (mask G B x).card≤5 at upper
    refine ⟨lower,?_⟩
    change (mask G B x).card≤4
    omega
  · exact TwoFivesBlocks22.label order F.dis dis tb inter_subset_right inter_subset_right ps qs ne wa F.sizeA F.sizeB three xc yc lo

#print axioms short_row
#print axioms normalize
end Erdos23AdjacentNine.TwoFivesNormalize22
