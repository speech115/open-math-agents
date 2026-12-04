import FourRowCapacity22
import FourRowTable22
import FourOverlapOutside22
import FullRowDiversity22

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FourOverlapCut22
open FiveTotals16 (edgesOn)
open TwinRegion85 (twins)
open TripleExteriorFrame85 (exterior)
open TwoFivesPullback22 (ix graph row)
open TwoFivesDecode22 (rightSide)
open private N from Deficit85
open private mask neighbor_independent from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

theorem remaining (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (many : 14≤(univ.image (N G)).card) (a : V) (deg : G.degree a=8)
    (three : (twins G a).card=3) (m : edgesOn G (exterior G a)=22)
    (bad : ¬∃ f : V → Bool,lossOn G univ f≤34) :
    let B := exterior G a
    ∃ p∈B,∃ q∈B,p≠q ∧ ¬G.Adj p q ∧ (B.filter fun x => (mask G B x).card=5)={p,q} ∧
      G.degree p=8 ∧ G.degree q=8 ∧ mask G B p=mask G B q := by
  classical
  let B := exterior G a
  obtain ⟨p,pb,q,qb,w,wa,ne,non,xc,yc,lo,hi,gp,gq,bounds,_,_,e,lab⟩ :=
    TwoFivesNormalize22.normalize G sat order mass cap many a deg three m bad
  let c := (mask G B p∩mask G B q).card
  have F := TripleExteriorFrame85.frame G sat.prop order mass a deg three
  have only : (B.filter fun x => (mask G B x).card=5)={p,q} := by
    ext x
    constructor
    · intro h
      by_contra no
      have hb := bounds x (mem_sdiff.mpr ⟨(mem_filter.mp h).1,no⟩)
      have hh := (mem_filter.mp h).2
      have hb2 : (mask G B x).card≤4 := hb.2
      change (mask G B x).card=5 at hh
      omega
    · rintro h
      rcases mem_insert.mp h with rfl|h
      · exact mem_filter.mpr ⟨pb,xc⟩
      obtain rfl := mem_singleton.mp h
      exact mem_filter.mpr ⟨qb,yc⟩
  refine ⟨p,pb,q,qb,ne,non,only,gp,gq,?_⟩

  by_contra diff
  have c3 : c≠3 := fun h => bad (ThreeCommonCut22.cut G sat order mass cap many a deg three m pb qb ne xc yc h)
  have c5 : c≠5 := by
    intro h
    have xeq : mask G B p∩mask G B q=mask G B p := eq_of_subset_of_card_le inter_subset_left (xc.trans h.symm).le
    have yeq : mask G B p∩mask G B q=mask G B q := eq_of_subset_of_card_le inter_subset_right (yc.trans h.symm).le
    exact diff (xeq.symm.trans yeq)
  change 3≤c at lo
  change c≤5 at hi
  have c4 : c=4 := by omega
  obtain ⟨ep,eq,_,read⟩ := TwoFivesDecode22.read lo hi inter_subset_right inter_subset_right pb qb wa
    F.sizeB xc yc F.sizeA three e lab
  have span (k : Fin 22) : e k∈B ↔ k.val<11 := (read k).1
  let K := graph G e
  have hp (i : Fin 11) : K.Adj 9 i ↔ i.val<5 := by
    change G.Adj (e 9) (e (ix i)) ↔ _
    rw [ep]
    have r : e (ix i)∈G.neighborFinset p∩B ↔ i.val<5 := (read (ix i)).2.1
    simpa only [mem_inter,and_iff_left ((span (ix i)).mpr i.isLt),G.mem_neighborFinset] using r
  have hq (i : Fin 11) : K.Adj 10 i ↔ rightSide 4 i.val := by
    change G.Adj (e 10) (e (ix i)) ↔ _
    rw [eq,←c4]
    have r : e (ix i)∈G.neighborFinset q∩B ↔ rightSide c i.val := (read (ix i)).2.2.1
    simpa only [mem_inter,and_iff_left ((span (ix i)).mpr i.isLt),G.mem_neighborFinset] using r
  have tri (i j k : Fin 11) (ij : K.Adj i j) (ik : K.Adj i k) : ¬K.Adj j k :=
    neighbor_independent G sat.prop (e (ix i)) _ _ ((G.mem_neighborFinset _ _).mpr ij) ((G.mem_neighborFinset _ _).mpr ik)
  have cnt : K.edgeFinset.card=22 := (TwoFivesPullback22.mass G e span).trans m
  obtain ⟨R,⟨sub,n,code⟩,_⟩ := TwoFivesEdgeCode22.encode (c:=4) (by decide) (by decide) K cnt hp hq
    (fun i j h k => tri 9 i j ((hp i).mpr h) ((hp j).mpr k)) (fun i j h k => tri 10 i j ((hq i).mpr h) ((hq j).mpr k))
  have ceiling (i : Fin 11) (lt : i.val<9) : K.degree i≤4 := by
    have notP : e (ix i)≠p := by rw [←ep,e.injective.ne_iff]; intro z; have h := congrArg (@Fin.val 22) z; change i.val=9 at h; omega
    have notQ : e (ix i)≠q := by rw [←eq,e.injective.ne_iff]; intro z; have h := congrArg (@Fin.val 22) z; change i.val=10 at h; omega
    have b := bounds (e (ix i)) (mem_sdiff.mpr ⟨(span (ix i)).mpr i.isLt,by simp only [mem_insert,mem_singleton,not_or]; exact ⟨notP,notQ⟩⟩)
    have same : K.neighborFinset i=row G e (e (ix i)) := by ext j; simp [row,K,graph]
    rw [←SimpleGraph.card_neighborFinset_eq_degree,same,TwoFivesPullback22.row_card G e span]
    exact b.2

  have out := FourOverlapOutside22.independent G sat.prop order mass cap a deg three m pb qb ne non xc yc diff bad
  have outsideMem (i : Fin 11) (im : i∈FourCommonBudget22.outside) :
      e (ix i)∈B\((mask G B p∪mask G B q)∪{p,q}) := by
    have range : ∀ j∈FourCommonBudget22.outside,6≤j.val ∧ j.val<9 := by decide
    obtain ⟨lo',hi'⟩ := range i im
    refine mem_sdiff.mpr ⟨(span _).mpr i.isLt,?_⟩
    simp only [mem_union,mem_insert,mem_singleton,not_or]
    refine ⟨⟨fun z => ?_,fun z => ?_⟩,⟨?_,?_⟩⟩
    · have h := (read (ix i)).2.1.mp z
      change i.val<5 at h; omega
    · have h := (read (ix i)).2.2.1.mp z
      change i.val < c ∨ (5 ≤ i.val ∧ i.val < 10-c) at h; omega
    · rw [←ep,e.injective.eq_iff]
      intro h; have v := congrArg (@Fin.val 22) h; change i.val=9 at v; omega
    · rw [←eq,e.injective.eq_iff]
      intro h; have v := congrArg (@Fin.val 22) h; change i.val=10 at v; omega
  obtain ⟨b,T,subT,edgeT,size⟩ := FourRowSlots22.split K sub n code
    (fun i im j jm => out _ (outsideMem i im) _ (outsideMem j jm))
  obtain ⟨u,_,_,full,diverse⟩ := FullRowDiversity22.four G sat order mass cap many a deg three m bad
  let f := TwoFivesPullback22.equivalence e span
  let push := fun S : Finset (Fin 11) => S.image (fun i => e (ix i))
  have liftRow (x : V) : push (row G e x)=mask G B x := by
    ext y
    constructor
    · intro h
      obtain ⟨i,im,rfl⟩ := mem_image.mp h
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (mem_filter.mp im).2,(span _).mpr i.isLt⟩
    · intro h
      obtain ⟨i,hi⟩ := f.surjective ⟨y,(mem_inter.mp h).2⟩
      have id : e (ix i)=y := congrArg Subtype.val hi
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,id.symm ▸ (G.mem_neighborFinset _ _).mp (mem_inter.mp h).1⟩,id⟩
  have cover : ((N G a).erase u).image (mask G B)⊆FourRowConditions22.family.image push := by
    intro S h
    obtain ⟨x,xm,rfl⟩ := mem_image.mp h
    have ind (i) (im : i∈row G e x) (j) (jm : j∈row G e x) : ¬K.Adj i j := neighbor_independent G sat.prop x _ _
      ((G.mem_neighborFinset _ _).mpr (mem_filter.mp im).2) ((G.mem_neighborFinset _ _).mpr (mem_filter.mp jm).2)
    have dom (i) (im : i∉row G e x) : ∃ j∈row G e x,K.Adj i j := by
      obtain ⟨y,ym,edge⟩ := ExteriorTypes85.dominates G sat (mem_erase.mp xm).2 ((span (ix i)).mpr i.isLt)
        (fun edge => im (mem_filter.mpr ⟨mem_univ _,edge⟩))
      obtain ⟨j,hj⟩ := f.surjective ⟨y,(mem_inter.mp ym).2⟩
      have id : e (ix j)=y := congrArg Subtype.val hj
      exact ⟨j,mem_filter.mpr ⟨mem_univ _,id.symm ▸ (G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1⟩,by change G.Adj (e (ix i)) (e (ix j)); rw [id]; exact edge⟩
    obtain ⟨av,cv,l,r⟩ := FourRowCapacity22.admissible K subT edgeT size ceiling (row G e x) ind dom
    have sm := FourRowTable22.table b (row G e x) (mem_powersetCard.mpr ⟨subset_univ _,
      (TwoFivesPullback22.row_card G e span x).trans (full x xm)⟩) av cv l r
    exact mem_image.mpr ⟨_,sm,liftRow x⟩
  have small := (card_le_card cover).trans card_image_le
  rw [FourRowTable22.three] at small
  exact (by decide : ¬4≤3) (diverse.trans small)

theorem cut (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (many : 14≤(univ.image (N G)).card) (a : V) (deg : G.degree a=8)
    (three : (twins G a).card=3) (m : edgesOn G (exterior G a)=22)
    {p q : V} (pb : p∈exterior G a) (qb : q∈exterior G a) (ne : p≠q)
    (dp : (mask G (exterior G a) p).card=5) (dq : (mask G (exterior G a) q).card=5)
    (different : mask G (exterior G a) p≠mask G (exterior G a) q) :
    ∃ f : V → Bool,lossOn G univ f≤34 := by
  classical
  by_contra bad
  obtain ⟨s,_,t,_,_,_,only,_,_,h⟩ := remaining G sat order mass cap many a deg three m bad
  have pm : p∈({s,t} : Finset V) := only ▸ mem_filter.mpr ⟨pb,dp⟩
  have qm : q∈({s,t} : Finset V) := only ▸ mem_filter.mpr ⟨qb,dq⟩
  simp only [mem_insert,mem_singleton] at pm qm
  rcases pm with rfl|rfl <;> rcases qm with rfl|rfl
  · exact ne rfl
  · exact different h
  · exact different h.symm
  · exact ne rfl

#print axioms remaining
#print axioms cut
end Erdos23AdjacentNine.FourOverlapCut22
