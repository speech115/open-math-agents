import TwoFivesEdgeCode22
import TwoFivesMatrix22
import TwoFivesTypeCount22

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.TwoFivesModel22
open FiveTotals16 (edgesOn)
open TripleExteriorFrame85 (exterior)
open TwinRegion85 (twins)
open TwoFivesDecode22 (rightSide)
open TwoFivesPullback22 (ix graph row)
open TwoFivesMatrix22 (ax matrix)
open TwoFivesEdgeCode22 (ordered free fixed Pair)
open private N from Deficit85
open private mask neighbor_independent from AdjacentNine
variable {V : Type*} [Fintype V]

/-- The unsorted labelled inputs for the finite search, including the exact
reconstruction of every adjacency in the original graph. -/
structure Model (G : SimpleGraph V) (e : Fin 22 ≃ V) (c : ℕ) : Prop where
  overlap : 3≤c ∧ c≤5
  first : ∀ i : Fin 11,(graph G e).Adj 9 i ↔ i.val<5
  second : ∀ i : Fin 11,(graph G e).Adj 10 i ↔ rightSide c i.val
  degrees : ∀ i : Fin 11,i.val<9 → 2≤(graph G e).degree i ∧ (graph G e).degree i≤4
  centres : G.degree (e 9)=8 ∧ G.degree (e 10)=8
  triangle : ∀ i j k,(graph G e).Adj i j → (graph G e).Adj i k → ¬(graph G e).Adj j k
  code : ∃! R : Finset Pair,R⊆free c ∧ R.card=12 ∧ ordered (graph G e)=fixed c∪R
  rowSize : ∀ s : Fin 8,(row G e (e (ax s))).card=if s.val=7 then 4 else 5
  rowIndependent : ∀ s i j,i∈row G e (e (ax s)) → j∈row G e (e (ax s)) → ¬(graph G e).Adj i j
  rowDominates : ∀ s i,i∉row G e (e (ax s)) → ∃ j∈row G e (e (ax s)),(graph G e).Adj i j
  typeFloor : 12≤(univ.image (fun i => (graph G e).neighborFinset i)).card+(TwoFivesTypeCount22.fives (graph G e)).card
  reconstruction : ∀ u v,G.Adj (e u) (e v) ↔ matrix (graph G e) (fun s => row G e (e (ax s))) u v

theorem complete (G : SimpleGraph V) (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (many : 14≤(univ.image (N G)).card) (a : V) (deg : G.degree a=8)
    (three : (twins G a).card=3) (m : edgesOn G (exterior G a)=22)
    (bad : ¬∃ f : V → Bool,lossOn G univ f≤34) :
    ∃ c : ℕ,∃ e : Fin 22 ≃ V,Model G e c := by
  classical
  let A := N G a
  let B := exterior G a
  obtain ⟨p,pb,q,qb,w,wa,_,_,xc,yc,lo,hi,gp,gq,bounds,short,full,e,lab⟩ :=
    TwoFivesNormalize22.normalize G sat order mass cap many a deg three m bad
  let X := mask G B p
  let Y := mask G B q
  let c := (X∩Y).card
  have F := TripleExteriorFrame85.frame G sat.prop order mass a deg three
  obtain ⟨ep,eq,ew,read⟩ := TwoFivesDecode22.read lo hi inter_subset_right inter_subset_right pb qb wa
    F.sizeB xc yc F.sizeA three e lab
  have span (k : Fin 22) : e k∈B ↔ k.val<11 := (read k).1
  have atA (k : Fin 22) : e k∈A ↔ 11≤k.val ∧ k.val<19 := by
    have erased := (read k).2.2.2.1
    have same : e k=w ↔ k=18 := by rw [←ew,e.injective.eq_iff]
    by_cases h : e k=w
    · have hk := same.mp h; subst k
      exact ⟨fun _ => by decide,fun _ => ew.symm ▸ wa⟩
    · change e k∈A.erase w ↔ 11≤k.val ∧ k.val<18 at erased
      rw [mem_erase, and_iff_right h] at erased
      have neq : k.val≠18 := fun val => h (same.mpr (Fin.ext val))
      exact erased.trans (by omega)
  have atT (k : Fin 22) := (read k).2.2.2.2
  let K := graph G e
  have hp (i : Fin 11) : K.Adj 9 i ↔ i.val<5 := by
    change G.Adj (e 9) (e (ix i)) ↔ _
    rw [ep]
    have br := (span (ix i)).mpr i.isLt
    have r : e (ix i)∈G.neighborFinset p∩B ↔ i.val<5 := (read (ix i)).2.1
    simpa only [mem_inter,and_iff_left br,G.mem_neighborFinset] using r
  have hq (i : Fin 11) : K.Adj 10 i ↔ rightSide c i.val := by
    change G.Adj (e 10) (e (ix i)) ↔ _
    rw [eq]
    have br := (span (ix i)).mpr i.isLt
    have r : e (ix i)∈G.neighborFinset q∩B ↔ rightSide c i.val := (read (ix i)).2.2.1
    simpa only [mem_inter,and_iff_left br,G.mem_neighborFinset] using r
  have tri (i j k : Fin 11) (ij : K.Adj i j) (ik : K.Adj i k) : ¬K.Adj j k :=
    neighbor_independent G sat.prop (e (ix i)) _ _ ((G.mem_neighborFinset _ _).mpr ij) ((G.mem_neighborFinset _ _).mpr ik)
  have cnt : K.edgeFinset.card=22 := (TwoFivesPullback22.mass G e span).trans m
  have am (s : Fin 8) : e (ax s)∈A := (atA _).mpr (by dsimp [ax]; omega)
  refine ⟨c,e,⟨⟨lo,hi⟩,hp,hq,?_,by rw [ep,eq]; exact ⟨gp,gq⟩,tri,
    TwoFivesEdgeCode22.encode lo hi K cnt hp hq (fun i j h k => tri 9 i j ((hp i).mpr h) ((hp j).mpr k))
      (fun i j h k => tri 10 i j ((hq i).mpr h) ((hq j).mpr k)),?_,?_,?_,
    TwoFivesTypeCount22.floor G sat many a w e span full,TwoFivesMatrix22.reconstruct G sat.prop e atA atT⟩⟩
  · intro i lt
    have notP : e (ix i)≠p := by rw [←ep,e.injective.ne_iff]; intro z; have h := congrArg (@Fin.val 22) z; change i.val=9 at h; omega
    have notQ : e (ix i)≠q := by rw [←eq,e.injective.ne_iff]; intro z; have h := congrArg (@Fin.val 22) z; change i.val=10 at h; omega
    have b := bounds (e (ix i)) (mem_sdiff.mpr ⟨(span (ix i)).mpr i.isLt,by simp only [mem_insert,mem_singleton,not_or]; exact ⟨notP,notQ⟩⟩)
    have rc := TwoFivesPullback22.row_card G e span (e (ix i))
    have same : K.neighborFinset i=row G e (e (ix i)) := by ext j; simp [row,K,graph]
    rw [←SimpleGraph.card_neighborFinset_eq_degree,same,rc]
    exact b
  · intro s
    rw [TwoFivesPullback22.row_card G e span]
    split
    · rename_i h
      have index : ax s=18 := Fin.ext (by change 11+s.val=18; omega)
      rw [index,ew]; exact short
    · rename_i h
      exact full _ ((read (ax s)).2.2.2.1.mpr (by dsimp [ax]; omega))
  · intro s i j im jm
    exact neighbor_independent G sat.prop (e (ax s)) _ _ ((G.mem_neighborFinset _ _).mpr (mem_filter.mp im).2)
      ((G.mem_neighborFinset _ _).mpr (mem_filter.mp jm).2)
  · intro s i missed
    have off : ¬G.Adj (e (ax s)) (e (ix i)) := fun h => missed (mem_filter.mpr ⟨mem_univ _,h⟩)
    obtain ⟨y,ym,adj⟩ := ExteriorTypes85.dominates G sat (am s) ((span _).mpr i.isLt) off
    let f := TwoFivesPullback22.equivalence e span
    obtain ⟨j,hj⟩ := f.surjective ⟨y,(mem_inter.mp ym).2⟩
    have h : e (ix j)=y := congrArg Subtype.val hj
    refine ⟨j,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · rw [h]; exact (G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1
    · change G.Adj (e (ix i)) (e (ix j)); rwa [h]

#print axioms complete
end Erdos23AdjacentNine.TwoFivesModel22
