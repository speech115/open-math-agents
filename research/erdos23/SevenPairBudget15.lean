import SixQuotientEdges15
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SevenPairBudget15
open FiveTotals16 (edgesOn)
open RepeatedLayout15 (repeated)
open private N S from Deficit85
open private mask mask_add volume_peel FiveHighParts.induced_volume from AdjacentNine
open private full_repeat from FiveTripleClasses15
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- In the seven-pair case the eight singleton vertices span nine or thirteen
edges. A full-degree singleton has positive even degree within this block,
and each deficient singleton has odd degree within it. -/
theorem pair_budget {p : V} (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (N G)).card=15) (dp : G.degree p=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (seven : ((repeated G).image (N G)).card=7)
    (R : Finset V) (cover : R.image (N G)=(repeated G).image (N G)) (inj : Set.InjOn (N G) (↑R)) :
    (edgesOn G R=9 ∧ edgesOn G (S G)=9) ∨ (edgesOn G R=10 ∧ edgesOn G (S G)=13) := by
  classical
  let P := repeated G
  let B := S G
  let L := univ.filter fun x => G.degree x<8
  have many : 14≤(univ.image (N G)).card := by omega
  obtain ⟨sizes,big|small⟩ := SmallerProfiles85.remaining_profiles_85 G sat order mass cap many p dp bad
  case inr => have wrong : (univ.image (N G)).card=14 := small.1; omega
  have pc : P.card=14 := by
    have q := big.2.2.2.1; change P.card=((repeated G).image (N G)).card+7 at q; omega
  have bc : B.card=8 := by
    have q := card_compl_add_card B; change P.card+B.card=Fintype.card V at q; omega
  have zero : (TripleProfileFrontier85.tripleTypes G).card=0 := by
    have q := big.2.2.2.2
    change ((repeated G).image (N G)).card+(TripleProfileFrontier85.tripleTypes G).card=7 at q; omega
  have pairs (Y) (hy : Y∈P.image (N G)) : (P.filter fun v => N G v=Y).card=2 := by
    apply (sizes Y hy).resolve_right; intro t
    exact notMem_empty Y (card_eq_zero.mp zero ▸ (mem_filter.mpr ⟨hy,t⟩ : Y∈TripleProfileFrontier85.tripleTypes G))
  obtain ⟨doubles,even⟩ := PairTransversal15.doubling G P R cover inj pairs
  have vol (T : Finset V) : (∑ x∈T,(mask G T x).card)=2*edgesOn G T := FiveHighParts.induced_volume G T
  have allv : B∪P=univ := union_compl _
  have peel := volume_peel G B P disjoint_compl_right
  rw [allv,vol P,vol B] at peel
  simp only [mask,inter_univ,G.card_neighborFinset_eq_degree,G.sum_degrees_eq_twice_card_edges,mass] at peel
  rw [sum_congr (s₁:=P) rfl (fun v vm => full_repeat G sat order mass cap many p dp bad v vm),
    sum_const,Nat.nsmul_eq_mul,pc] at peel
  have lows := ContactBudget85.low_contact_budget_85 G sat order mass cap many p dp bad
  have lc : L.card=4 := lows.1
  have sub : L⊆B := lows.2.1
  have noSix := (TripleTwo85.minimum_five_remaining_85 G sat order mass cap many p dp bad).2.1
  have floor := (FourFinish85.remaining_five_six_85 G sat order mass cap many bad).1
  have lower (x) (xb : x∈B) : (if x∈L then 1 else 2)≤(mask G B x).card := by
    have total := mask_add G x B P disjoint_compl_right
    rw [allv,even] at total
    change (G.neighborFinset x∩univ).card=_ at total
    rw [inter_univ,G.card_neighborFinset_eq_degree] at total
    by_cases xl : x∈L
    · rw [if_pos xl]
      have dx : G.degree x<8 := (mem_filter.mp xl).2
      have no : G.degree x≠6 := fun h => notMem_empty x (card_eq_zero.mp noSix ▸
        (mem_filter.mpr ⟨mem_univ _,h⟩ : x∈univ.filter fun v => G.degree v=6))
      have low := floor x; omega
    · rw [if_neg xl]
      have eight : G.degree x=8 := by
        have top := cap x
        by_contra off; exact xl (mem_filter.mpr ⟨mem_univ _,by omega⟩)
      have contact := (TripleContact85.one_or_two_contacts_at_five_85 G sat order mass cap many p dp x eight (mem_filter.mp xb).2 bad).1
      have le : ((N G x).filter fun i => G.degree i<8)⊆mask G B x := by
        intro v vm
        exact mem_inter.mpr ⟨(mem_filter.mp vm).1,sub (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp vm).2⟩)⟩
      have pos := contact.trans (card_le_card le)
      omega
  have lowerSum := sum_le_sum lower
  have loFilter : B.filter (·∈L)=L := by
    ext x
    exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨sub h,h⟩⟩
  have hiFilter : B.filter (·∉L)=B\L := by ext x; simp
  rw [vol,sum_ite,loFilter,hiFilter,sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,
    card_sdiff_of_subset sub,bc,lc] at lowerSum
  have mantel := (show (G.induce (B : Set V)).CliqueFree (2+1) from
    (G.cliqueFree_induce_iff _ _).mpr sat.prop.cliqueFreeOn).card_edgeFinset_le
  rw [show Fintype.card (B : Set V)=8 from (Fintype.card_coe _).trans bc] at mantel
  change edgesOn G B≤16 at mantel
  change (_ ∧ edgesOn G B=9) ∨ (_ ∧ edgesOn G B=13)
  omega

#print axioms pair_budget
end Erdos23AdjacentNine.SevenPairBudget15
