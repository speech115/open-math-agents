import TwinLeafLedger22

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.TwinCentresCut22
open FiveTotals16 (edgesOn)
open TripleExteriorFrame85 (exterior)
open TwinRegion85 (twins)
open ExteriorRowMove85 (fiber)
open private N symN from Deficit85
open private mask Independent neighbor_independent from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Every 22-edge exterior of a full triple admits the seventeen-loss cut. -/
theorem cut (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (many : 14≤(univ.image (N G)).card) (a : V) (deg : G.degree a=8)
    (three : (twins G a).card=3) (m : edgesOn G (exterior G a)=22) :
    ∃ f : V → Bool,lossOn G univ f≤34 := by
  classical
  by_contra bad
  let A := N G a
  let B := exterior G a
  obtain ⟨p,pb,q,qb,ne,_,only,gp,_,shared⟩ := FourOverlapCut22.remaining G sat order mass cap many a deg three m bad
  have same := ExteriorTypes85.lift_twins G sat pb qb shared
  let X := mask G B p
  let D := B\X
  let J := mask G A p
  let C : Finset V := {p,q}
  have F := TripleExteriorFrame85.frame G sat.prop order mass a deg three
  have dp := (mem_filter.mp (only.symm ▸ mem_insert_self p {q} : p∈B.filter fun x => (mask G B x).card=5)).2
  have small (x) (xb : x∈B) (np : x≠p) (nq : x≠q) : (mask G B x).card≤4 := by
    have hi := (TwoFivesFrontier22.remaining G sat order mass cap many a deg three m bad).1 x xb
    have nf : (mask G B x).card≠5 := fun eq => (mem_insert.mp (only ▸ (mem_filter.mpr ⟨xb,eq⟩ : x∈B.filter fun z => (mask G B z).card=5))).elim
      np (fun z => nq (mem_singleton.mp z))
    change 2≤(mask G B x).card ∧ (mask G B x).card≤5 at hi
    omega
  obtain ⟨h,hd,ip,pm,qm,pc,copies,hx,dh,allFull,fullX,two⟩ :=
    TwinHubBudget22.force G sat order mass cap many a deg three m pb dp gp qb same small bad
  let P := D.erase h
  let L := P\C
  have ix : Independent G X := fun i hi j hj => neighbor_independent G sat.prop p i j (mem_inter.mp hi).1 (mem_inter.mp hj).1
  obtain ⟨lb,lc,total,sparse⟩ := TwinLeafLedger22.ledger G F m ne same dp ix hd pm qm pc hx dh allFull fullX
  change (∑ u∈A,(mask G L u).card)=14 at total
  have jb : J⊆A := inter_subset_right
  have t := F.degreeB p pb
  rw [gp,dp] at t
  have j3 : J.card=3 := by change 8=J.card+5 at t; omega
  have s6 : D.card=6 := by rw [show D=B\X from rfl,card_sdiff_of_subset (show X⊆B from inter_subset_right),F.sizeB,dp]
  obtain ⟨w,wa,short,full⟩ := TwoFivesNormalize22.short_row G F cap m
  have rowInd (u) : Independent G (mask G B u) := fun i im j jm =>
    neighbor_independent G sat.prop u i j (mem_inter.mp im).1 (mem_inter.mp jm).1
  have sees (u) (uj : u∈J) : C⊆mask G B u := by
    have up := (mem_inter.mp uj).1
    exact insert_subset (mem_inter.mpr ⟨symN G up,pb⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨symN G (same ▸ up : u∈N G q),qb⟩))
  have wj : w∈J := by
    by_contra no
    have sub : J⊆fiber G A B P := by
      intro u uj
      have urow := rowInd u
      have pin := sees u uj (mem_insert_self p {q})
      have inside : mask G B u⊆D := fun y ym => mem_sdiff.mpr ⟨(mem_inter.mp ym).2,fun yx =>
        urow p pin y ym ((G.mem_neighborFinset _ _).mp (mem_inter.mp yx).1)⟩
      exact mem_filter.mpr ⟨jb uj,TwinHubBudget22.full_row G hd s6 two.ge ip inside urow
        (full u (mem_erase.mpr ⟨fun eq => no (eq ▸ uj),jb uj⟩))⟩
    have n := card_le_card sub
    change (fiber G A B P).card=2 at copies
    omega
  have intersect (u) : mask G B u∩L=mask G L u := by
    ext x; simp only [mask,mem_inter]; exact ⟨fun m => ⟨m.1.1,m.2⟩,fun m => ⟨⟨m.1,lb m.2⟩,m.2⟩⟩
  have other (u) (um : u∈A\J) : (mask G L u).card≤1 := by
    obtain ⟨ua,out⟩ := mem_sdiff.mp um
    have np : p∉mask G B u := fun e => out (mem_inter.mpr ⟨symN G (mem_inter.mp e).1,ua⟩)
    have nq : q∉mask G B u := fun e => out (mem_inter.mpr ⟨(show u∈N G p from same.symm ▸ symN G (mem_inter.mp e).1),ua⟩)
    rw [←intersect]
    exact sparse _ inter_subset_right (full u (mem_erase.mpr ⟨fun e => out (e ▸ wj),ua⟩)) (rowInd u) np nq
  have shortCost : (mask G L w).card≤2 := by
    have dis : Disjoint C (mask G L w) := (show Disjoint C L from disjoint_sdiff_self_right).mono_right inter_subset_right
    have sub : C∪mask G L w⊆mask G B w := union_subset (sees w wj) (fun y ym => mem_inter.mpr ⟨(mem_inter.mp ym).1,lb (mem_inter.mp ym).2⟩)
    have n := card_le_card sub
    rw [card_union_of_disjoint dis,show C.card=2 from card_pair ne,short] at n; omega
  have high := sum_le_sum (s:=J.erase w) (fun u _ => (card_le_card (show mask G L u⊆L from inter_subset_right)).trans lc.le)
  rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem wj,j3] at high
  have rest := sum_le_sum other
  rw [sum_const,Nat.nsmul_eq_mul,card_sdiff_of_subset jb,F.sizeA,j3] at rest
  rw [←union_sdiff_of_subset jb,sum_union disjoint_sdiff_self_right,←sum_erase_add J _ wj] at total
  omega

#print axioms cut
end Erdos23AdjacentNine.TwinCentresCut22
