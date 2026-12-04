import SevenUnique85
import FifteenEvenCut85
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.TwoTripleParity85
open ThreeSixTraces85
open TwinRegion85 (twins)
open RepeatedLayout15 (repeated)
open TripleProfileFrontier85 (tripleTypes)
open private N S from Deficit85
open private mask mask_add internal_sum from AdjacentNine
open private same_adj from FourCycleExcluded15
variable {V : Type*} [Fintype V] {G : SimpleGraph V} (K : Case G)

structure Layout (G : SimpleGraph V) (a b : V) : Prop where
  different : N G a≠N G b
  aRep : a∈repeated G
  bRep : b∈repeated G
  aThree : (twins G a).card=3
  bThree : (twins G b).card=3
  lowSingle : lows G⊆S G
  seven : (roots G).card=7
  even : ∀ x,2 ∣ (mask G (insert a (insert b (S G))) x).card

theorem Layout.swap {a b} (H : Layout G a b) : Layout G b a :=
  ⟨H.different.symm,H.bRep,H.aRep,H.bThree,H.aThree,H.lowSingle,H.seven,by rw [insert_comm]; exact H.even⟩

include K in
theorem representatives (fifteen : (univ.image (N G)).card=15) (five : ((repeated G).image (N G)).card=5) :
    ∃ a b,Layout G a b := by
  classical
  let P := repeated G
  obtain ⟨low,sizes,h|h⟩ := FifteenEvenCut85.remaining_profiles K fifteen
  case inr => have off := h.1; omega
  obtain ⟨_,two,seven⟩ := h
  obtain ⟨A,B,ne,all⟩ := card_eq_two.mp two
  have pick (Y) (ym : Y∈tripleTypes G) : ∃ x∈P,N G x=Y ∧ (twins G x).card=3 := by
    obtain ⟨jm,size⟩ := mem_filter.mp ym
    obtain ⟨x,xp,rfl⟩ := mem_image.mp jm
    exact ⟨x,xp,rfl,(congrArg card (FiveTripleClasses15.repeated_fibre G xp)).trans size⟩
  obtain ⟨a,ap,ha,ta⟩ := pick A (by rw [all]; simp)
  obtain ⟨b,bp,hb,tb⟩ := pick B (by rw [all]; simp)
  have diff : N G a≠N G b := by rwa [ha,hb]
  have ab : a≠b := fun e => diff (congrArg _ e)
  let D := (P.erase a).erase b
  let C := insert a (insert b (S G))
  have sep : Disjoint C D := disjoint_left.mpr fun v cm dm => by
    rcases mem_insert.mp cm with rfl|m
    · exact (mem_erase.mp (mem_of_mem_erase dm)).1 rfl
    rcases mem_insert.mp m with rfl|m
    · exact (mem_erase.mp dm).1 rfl
    · exact mem_compl.mp (mem_of_mem_erase (mem_of_mem_erase dm)) m
  have full : C∪D=univ := by
    ext v
    simp only [C,D,P,repeated,mem_union,mem_insert,mem_erase,mem_compl,mem_univ,iff_true]
    tauto
  have pairs (Y) (ym : Y∈D.image (N G)) : (D.filter fun x => N G x=Y).card=2 := by
    let F := P.filter fun x => N G x=Y
    have yp : Y∈P.image (N G) := image_subset_image ((erase_subset b _).trans (erase_subset a _)) ym
    have filt : (D.filter fun x => N G x=Y)=(F.erase a).erase b := by
      ext v; simp [D,F,and_assoc]
    rw [filt]
    by_cases ay : N G a=Y
    · have am : a∈F := mem_filter.mpr ⟨ap,ay⟩
      have bm : b∉F := fun m => diff (ay.trans (mem_filter.mp m).2.symm)
      have cnt : F.card=3 := by change (P.filter fun x => N G x=Y).card=3; rw [←ay,←FiveTripleClasses15.repeated_fibre G ap]; exact ta
      rw [erase_eq_of_notMem (fun m => bm (mem_of_mem_erase m)),card_erase_of_mem am,cnt]
    · have am : a∉F := fun m => ay (mem_filter.mp m).2
      rw [erase_eq_of_notMem am]
      by_cases by' : N G b=Y
      · have bm : b∈F := mem_filter.mpr ⟨bp,by'⟩
        have cnt : F.card=3 := by change (P.filter fun x => N G x=Y).card=3; rw [←by',←FiveTripleClasses15.repeated_fibre G bp]; exact tb
        rw [card_erase_of_mem bm,cnt]
      · rw [erase_eq_of_notMem (show b∉F from fun m => by' (mem_filter.mp m).2)]
        apply (sizes Y yp).resolve_right
        intro three
        have m : Y∈tripleTypes G := mem_filter.mpr ⟨yp,three⟩
        rw [all] at m
        rcases mem_insert.mp m with eq|m
        · exact ay (ha.trans eq.symm)
        · exact by' (hb.trans (mem_singleton.mp m).symm)
  obtain ⟨R,_,cov,inj⟩ := SixQuotientCycle15.transversal G D
  obtain ⟨_,twice⟩ := PairTransversal15.doubling G D R cov inj pairs
  refine ⟨a,b,diff,ap,bp,ta,tb,low,seven,?_⟩
  intro x
  have deg := mask_add G x C D sep
  rw [full,twice] at deg
  change _=(mask G C x).card+2*(mask G R x).card at deg
  simp only [mask,inter_univ,G.card_neighborFinset_eq_degree] at deg
  change 2 ∣ (G.neighborFinset x∩C).card
  rcases K.degrees x with h|h <;> omega

private theorem separate {a} (three : (twins G a).card=3) : Disjoint (S G) (twins G a) := by
  apply Finset.disjoint_left.mpr
  intro v vs vt
  have sub : twins G a⊆{v} := fun w wm => mem_singleton.mpr ((mem_filter.mp vs).2 w
    ((mem_filter.mp wm).2.trans (mem_filter.mp vt).2.symm))
  have le := card_le_card sub
  rw [three,card_singleton] at le
  omega

include K in
theorem root_neighbours {a b} (H : Layout G a b) : 2≤(mask G (roots G) a).card := by
  let U := roots G
  let W := U\N G a
  let A := twins G a
  have sep : Disjoint W A := (separate H.aThree).mono_left (sdiff_subset.trans sdiff_subset)
  have nw {x y} (xw : x∈W) (ya : y∈A) (yx : G.Adj y x) : False :=
    (mem_sdiff.mp xw).2 ((G.mem_neighborFinset _ _).mpr ((same_adj G (mem_filter.mp ya).2 rfl).mp yx))
  have ind := (SevenUnique85.independent_parts K H.seven).1
  have both : G.IsIndepSet ((W∪A : Finset V) : Set V) := by
    intro x xm y ym ne e
    rcases mem_union.mp xm with xw|xa <;> rcases mem_union.mp ym with yw|ya
    · exact ind (mem_sdiff.mp xw).1 (mem_sdiff.mp yw).1 ne e
    · exact nw xw ya e.symm
    · exact nw yw xa e
    · exact ((same_adj G (mem_filter.mp xa).2 (mem_filter.mp ya).2).mp e).ne rfl
  have cap := both.card_le_indepNum.trans (Nine85.independence_in_obstruction_85 G K.sat.prop K.order K.mass (cap K) K.bad).le
  change (W∪A).card≤8 at cap
  rw [card_union_of_disjoint sep,show A.card=3 from H.aThree] at cap
  have size := card_sdiff_add_card_inter U (N G a)
  rw [inter_comm,show U.card=7 from H.seven] at size
  change W.card+(mask G U a).card=7 at size
  change 2≤(mask G U a).card
  omega

include K in
theorem low_budget {a b} (H : Layout G a b) :
    (∑ x∈roots G,(mask G (lows G) x).card)+3*(mask G (lows G) a).card+3*(mask G (lows G) b).card≤18 := by
  classical
  let U := roots G
  let L := lows G
  let A := twins G a
  let B := twins G b
  let E := U∪(A∪B)
  let d := fun v => (mask G L v).card
  have sep : Disjoint A B := disjoint_left.mpr fun _ m n => H.different ((mem_filter.mp m).2.symm.trans (mem_filter.mp n).2)
  have cross : Disjoint U (A∪B) := disjoint_union_right.mpr
    ⟨(separate H.aThree).mono_left sdiff_subset,(separate H.bThree).mono_left sdiff_subset⟩
  have total := sum_le_sum (s:=L) fun v vm => show (mask G E v).card≤6 from
    (card_le_card (inter_subset_left : mask G E v⊆N G v)).trans_eq ((G.card_neighborFinset_eq_degree _).trans (mem_filter.mp vm).2)
  rw [internal_sum G L E,sum_const,Nat.nsmul_eq_mul,show L.card=3 from low_count K] at total
  have vol (v) (size : (twins G v).card=3) : (∑ w∈twins G v,d w)=3*d v := by
    have eq (w) (wm : w∈twins G v) : d w=d v := by
      change (N G w∩L).card=(N G v∩L).card
      rw [(mem_filter.mp wm).2]
    rw [sum_congr rfl eq,sum_const,Nat.nsmul_eq_mul,size]
  change (∑ v∈U∪(A∪B),d v)≤18 at total
  rw [sum_union cross,sum_union sep,vol a H.aThree,vol b H.bThree] at total
  change (∑ x∈U,d x)+3*d a+3*d b≤18
  omega

#print axioms representatives
#print axioms root_neighbours
#print axioms low_budget
end Erdos23AdjacentNine.TwoTripleParity85
