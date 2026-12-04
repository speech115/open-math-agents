import FourOverlapCut22

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.TwinHubBudget22
open FiveTotals16 (edgesOn)
open TripleExteriorFrame85 (exterior)
open TwinRegion85 (twins)
open ExteriorRowMove85 (fiber)
open private DenseExterior85.zero from DenseExterior85
open private N symN from Deficit85
open private mask mask_add Independent neighbor_independent from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

theorem full_row {D S : Finset V} {h : V} (hd : h∈D) (six : D.card=6)
    (two : 2≤edgesOn G D) (ip : Independent G (D.erase h))
    (sub : S⊆D) (ind : Independent G S) (five : S.card=5) : S=D.erase h := by
  classical
  obtain ⟨r,only⟩ := card_eq_one.mp (show (D\S).card=1 by rw [card_sdiff_of_subset sub,six,five])
  have rm := mem_sdiff.mp (only.symm ▸ mem_singleton_self r : r∈D\S)
  have eq : S=D.erase r := eq_of_subset_of_card_le
    (fun x hx => mem_erase.mpr ⟨fun same => rm.2 (same ▸ hx),sub hx⟩)
    (by rw [card_erase_of_mem rm.1,six,five])
  have same := ShortfallBudget22.unique_cover G hd two ip (eq ▸ ind)
  rwa [same]

/-- Two full copies let us move the five-set opposite the hub to the other
shore. Failure of this cut forces equality in both degree bounds at the hub. -/
theorem force (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (many : 14≤(univ.image (N G)).card) (a : V) (deg : G.degree a=8)
    (three : (twins G a).card=3) (m : edgesOn G (exterior G a)=22)
    {p q : V} (pb : p∈exterior G a) (dp : (mask G (exterior G a) p).card=5) (gp : G.degree p=8)
    (qb : q∈exterior G a) (same : N G p=N G q)
    (small : ∀ x∈exterior G a,x≠p → x≠q → (mask G (exterior G a) x).card≤4)
    (bad : ¬∃ f : V → Bool,lossOn G univ f≤34) :
    let B := exterior G a
    let X := mask G B p
    let D := B\X
    ∃ h∈D, let P := D.erase h
           Independent G P ∧ p∈P ∧ q∈P ∧ P.card=5 ∧
           (fiber G (N G a) B P).card=2 ∧ (mask G X h).card=2 ∧ (mask G D h).card=2 ∧
           (∀ x∈P,G.degree x=8) ∧ (∀ x∈X,(mask G B x).card=4) ∧ edgesOn G D=2 := by
  classical
  let A := N G a
  let B := exterior G a
  let X := mask G B p
  let D := B\X
  have F := TripleExteriorFrame85.frame G sat.prop order mass a deg three
  have xb : X⊆B := inter_subset_right
  have cov : X∪D=B := union_sdiff_of_subset xb
  have xd : Disjoint X D := disjoint_sdiff_self_right
  have six : D.card=6 := by rw [show D=B\X from rfl,card_sdiff_of_subset xb,F.sizeB,dp]
  have ix : Independent G X := fun i hi j hj => neighbor_independent G sat.prop p i j (mem_inter.mp hi).1 (mem_inter.mp hj).1
  have bound (x) (xm : x∈X) : (mask G B x).card≤4 := by
    refine small x (xb xm) ?_ ?_
    · rintro rfl; exact G.loopless.irrefl _ ((G.mem_neighborFinset _ _).mp (mem_inter.mp xm).1)
    · rintro rfl; exact G.loopless.irrefl _ ((G.mem_neighborFinset _ _).mp (same ▸ (mem_inter.mp xm).1 : x∈N G x))
  have total := FiveSets23.independent_volume G B X xb ix
  rw [m] at total
  change edgesOn G D + (∑ x∈X,(mask G B x).card)=22 at total
  have upper := sum_le_sum bound
  rw [sum_const,Nat.nsmul_eq_mul,dp] at upper
  have two : 2≤edgesOn G D := by omega
  obtain ⟨U,ua,cnt,rows⟩ := CentreCover22.rows G sat.prop order mass cap a deg three m pb dp gp
  obtain ⟨u,um⟩ := card_pos.mp (show 0<U.card by omega)
  obtain ⟨pin,h,hd,eq⟩ := rows u um
  let P := D.erase h
  change mask G B u=P at eq
  have ip : Independent G P := eq ▸ (show Independent G (mask G B u) from
    fun i hi j hj => neighbor_independent G sat.prop u i j (mem_inter.mp hi).1 (mem_inter.mp hj).1)
  have pm : p∈P := eq ▸ pin
  have qm : q∈P := eq ▸ mem_inter.mpr ⟨symN G (same ▸ symN G (mem_inter.mp pin).1 : u∈N G q),qb⟩
  have pc : P.card=5 := by rw [show P=D.erase h from rfl,card_erase_of_mem hd,six]
  have ur : U⊆fiber G A B P := by
    intro j jm
    obtain ⟨_,r,rd,er⟩ := rows j jm
    have ir : Independent G (D.erase r) := er ▸ (show Independent G (mask G B j) from
      fun i im k km => neighbor_independent G sat.prop j i k (mem_inter.mp im).1 (mem_inter.mp km).1)
    exact mem_filter.mpr ⟨ua jm,by rw [er,←ShortfallBudget22.unique_cover G hd two ip ir]⟩
  have low := cnt.trans (card_le_card ur)
  have high := FullRowDiversity22.copies G sat order mass cap many a deg three bad P pc
  change (fiber G A B P).card≤2 at high
  have count := Nat.le_antisymm high low
  have hb := (mem_sdiff.mp hd).1
  have singleInd : Independent G ({h} : Finset V) := fun i hi j hj => by
    obtain rfl := mem_singleton.mp hi; obtain rfl := mem_singleton.mp hj; exact G.loopless.irrefl _
  have sd : edgesOn G D=(mask G D h).card := by
    have v := FiveSets23.independent_volume G D {h} (singleton_subset_iff.mpr hd) singleInd
    have off : D\{h}=P := by ext; simp [P,and_comm]
    simpa only [off,DenseExterior85.zero G P ip,sum_singleton,zero_add] using v.symm
  have comp : B\P=X∪{h} := by
    ext z
    by_cases zx : z∈X <;> by_cases zh : z=h <;> simp_all only [P,D,mem_erase,mem_sdiff,mem_union,mem_singleton,not_true_eq_false,not_false_eq_true,and_true,true_and,or_true,or_false,false_and,and_false,ne_eq] <;> grind
  have off : edgesOn G (B\P)=(mask G X h).card := by
    rw [comp,PairTransversal15.edge_union G X {h} (disjoint_singleton_right.mpr (mem_sdiff.mp hd).2),
      DenseExterior85.zero G X ix,DenseExterior85.zero G _ singleInd,sum_singleton,zero_add,zero_add]
  have dh := small h hb (mem_erase.mp pm).1.symm (mem_erase.mp qm).1.symm
  change (mask G B h).card≤4 at dh
  rw [←cov,mask_add G h X D xd] at dh
  obtain ⟨f,cost⟩ := ExteriorRowMove85.move G F cap
    (fun i hi j hj => neighbor_independent G sat.prop a i j hi hj) P ((erase_subset _ _).trans sdiff_subset) ip pc
  change lossOn G univ f+2*edgesOn G B+4*(fiber G A B P).card≤2*(∑ x∈P,G.degree x)+4*edgesOn G (B\P) at cost
  rw [m,count,off] at cost
  have budget := sum_le_sum (s:=P) (fun x _ => cap x)
  rw [sum_const,Nat.nsmul_eq_mul,pc] at budget
  have no : 34<lossOn G univ f := Nat.lt_of_not_ge (fun h => bad ⟨_,h⟩)
  have x2 : (mask G X h).card=2 := by omega
  have d2 : (mask G D h).card=2 := by omega
  refine ⟨h,hd,ip,pm,qm,pc,count,x2,d2,?_,?_,sd.trans d2⟩

  · change ∀ x∈P,G.degree x=8
    apply (sum_eq_sum_iff_of_le (s:=P) (fun x _ => cap x)).mp
    rw [sum_const,Nat.nsmul_eq_mul,pc]; omega
  · change ∀ x∈X,(mask G B x).card=4
    apply (sum_eq_sum_iff_of_le bound).mp
    rw [sum_const,Nat.nsmul_eq_mul,dp]; omega

#print axioms full_row
#print axioms force
end Erdos23AdjacentNine.TwinHubBudget22
