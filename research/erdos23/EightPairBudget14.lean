import FifteenCut85
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.EightPairBudget14
open FiveTotals16 (edgesOn)
open RepeatedLayout15 (repeated)
open private N S from Deficit85
open private triangle_free from CloneCut15
open private mask mask_add volume_peel FiveHighParts.induced_volume from AdjacentNine
open private full_repeat from FiveTripleClasses15
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Mantel on a clone rules out any degree above three at equality on six vertices. -/
theorem six_regular {W : Type*} [Fintype W] (H : SimpleGraph W) (tri : H.CliqueFree 3)
    (n : Fintype.card W=6) (nine : H.edgeFinset.card=9) (v : W) : H.degree v=3 := by
  classical
  have upper (x : W) : H.degree x≤3 := by
    have h := (show (CloneCut15.clone H x).CliqueFree (2+1) from triangle_free H x tri).card_edgeFinset_le
    rw [Fintype.card_option,n,CloneCut15.clone_edges,nine] at h; change 9+H.degree x≤12 at h; omega
  have rest := sum_le_sum (s:=univ.erase v) (fun x _ => upper x)
  rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,n] at rest
  have h := sum_erase_add (univ : Finset W) (fun x => H.degree x) (mem_univ v)
  rw [H.sum_degrees_eq_twice_card_edges,nine] at h
  have := upper v; omega

/-- For eight doubled classes the quotient has twelve edges and the six singletons have five. -/
theorem pair_budget {p : V} (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (N G)).card=14) (dp : G.degree p=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (eightPairs : ((repeated G).image (N G)).card=8)
    (R : Finset V) (cover : R.image (N G)=(repeated G).image (N G)) (inj : Set.InjOn (N G) (↑R)) :
    edgesOn G R=12 ∧ edgesOn G (S G)=5 := by
  classical
  let P := repeated G
  let B := S G
  let L := univ.filter fun x => G.degree x<8
  have many : 14≤(univ.image (N G)).card := by omega
  obtain ⟨sizes,big|small⟩ := SmallerProfiles85.remaining_profiles_85 G sat order mass cap many p dp bad
  case inl => have wrong : (univ.image (N G)).card=15 := big.1; omega
  have pc : P.card=16 := by
    have q := small.2.2.2.1; change P.card=((repeated G).image (N G)).card+8 at q; omega
  have bc : B.card=6 := by
    have q := card_compl_add_card B; change P.card+B.card=Fintype.card V at q; omega
  have zero : (TripleProfileFrontier85.tripleTypes G).card=0 := by
    have q := small.2.2.2.2
    change ((repeated G).image (N G)).card+(TripleProfileFrontier85.tripleTypes G).card=8 at q; omega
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
  rw [show Fintype.card (B : Set V)=6 from (Fintype.card_coe _).trans bc] at mantel
  change edgesOn G B≤9 at mantel
  have notNine : edgesOn G B≠9 := by
    intro nine
    obtain ⟨x,xm⟩ := card_pos.mp (show 0<(B\L).card by rw [card_sdiff_of_subset sub,bc,lc]; decide)
    obtain ⟨xb,xl⟩ := mem_sdiff.mp xm
    have dx : G.degree x=8 := by
      have h := cap x; by_contra off; exact xl (mem_filter.mpr ⟨mem_univ _,by omega⟩)
    let H := G.induce (B : Set V)
    have tri : H.CliqueFree 3 := (G.cliqueFree_induce_iff _ _).mpr sat.prop.cliqueFreeOn
    have reg := six_regular H tri ((Fintype.card_coe B).trans bc) nine ⟨x,xb⟩
    have tally : (mask G B x).card=H.degree ⟨x,xb⟩ := by
      rw [←H.card_neighborFinset_eq_degree]
      let emb := Function.Embedding.subtype (fun v => v∈B)
      have eq : (H.neighborFinset ⟨x,xb⟩).map emb=mask G B x := by
        ext y; simp only [mem_map,H.mem_neighborFinset,mask,mem_inter,G.mem_neighborFinset]
        exact ⟨fun ⟨b,e,h⟩ => h ▸ ⟨e,b.property⟩,fun ⟨e,h⟩ => ⟨⟨y,h⟩,e,rfl⟩⟩
      exact eq ▸ (card_map ..)
    have total := mask_add G x B P disjoint_compl_right
    rw [allv,even] at total
    change (G.neighborFinset x∩univ).card=_ at total
    have three : (mask G B x).card=3 := tally.trans reg
    rw [inter_univ,G.card_neighborFinset_eq_degree,dx,three] at total
    omega
  change edgesOn G R=12 ∧ edgesOn G B=5
  omega

#print axioms six_regular
#print axioms pair_budget
end Erdos23AdjacentNine.EightPairBudget14
