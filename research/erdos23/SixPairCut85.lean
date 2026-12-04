import SixPairKeys85
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SixPairCut85
open ThreeSixTraces85
open RepeatedLayout15 (repeated)
open FiveTotals16 (edgesOn)
open private N S from Deficit85
open private mask mask_add internal_sum neighbor_independent FiveHighParts.induced_volume from AdjacentNine
open private hits from ThreeSixCut85
variable {V : Type*} [Fintype V] {G : SimpleGraph V} (K : Case G)
include K in
theorem low_volume : 2*(roots G).card+(copies G).card+2*edgesOn G (lows G)≤18+(singleHits G).card := by
  classical
  let U := roots G
  let L := lows G
  let C := copies G
  let d := fun v => (mask G L v).card
  let E := U∪C
  have sep : Disjoint U C := disjoint_left.mpr (fun _ u c => mem_compl.mp (mem_filter.mp c).1
    (mem_union_left _ (mem_sdiff.mp u).1))
  have out : Disjoint E L := disjoint_left.mpr (fun _ e l => (mem_union.mp e).elim
    (fun u => (mem_sdiff.mp u).2 l) (fun c => mem_compl.mp (mem_filter.mp c).1 (mem_union_right _ l)))
  have point (x) (xm : x∈U) : 2≤d x+(if d x=1 then 1 else 0) := by
    have pos : 0<d x := card_pos.mpr (hits K xm)
    split <;> omega
  have need := sum_le_sum point
  rw [sum_const,Nat.nsmul_eq_mul,sum_add_distrib,sum_boole,Nat.cast_id] at need
  change U.card*2≤(∑ x∈U,d x)+(singleHits G).card at need
  have extra := sum_le_sum (s:=C) (fun v (m : v∈C) => show 1≤d v from card_pos.mpr (mem_filter.mp m).2)
  rw [sum_const,Nat.nsmul_eq_mul,mul_one] at extra
  have limit := sum_le_sum (s:=L) (fun v (m : v∈L) => show (mask G E v).card+(mask G L v).card≤6 by
    rw [←mask_add G v E L out]
    exact (card_le_card (inter_subset_left : mask G (E∪L) v⊆N G v)).trans_eq
      ((G.card_neighborFinset_eq_degree _).trans (mem_filter.mp m).2))
  rw [sum_add_distrib,internal_sum G L E,sum_const,Nat.nsmul_eq_mul,show L.card=3 from low_count K] at limit
  have inside := FiveHighParts.induced_volume G L
  change (∑ x∈L,(mask G L x).card)=2*edgesOn G L at inside
  change (∑ x∈U∪C,d x)+_≤_ at limit
  rw [sum_union sep,inside] at limit
  change 2*U.card+C.card+2*edgesOn G L≤18+(singleHits G).card
  omega

include K in
theorem incidence_budget (used : 2*(singleHits G).card≤(copies G).card) : 2*(roots G).card+(singleHits G).card+2*edgesOn G (lows G)≤18 := by
  have := low_volume K
  omega

include K in
private theorem no_single_hits (F : SixPairKeys85.Frame G) (seven : (roots G).card=7) :
    singleHits G=∅ := by
  by_contra off
  obtain ⟨x,xm⟩ := nonempty_iff_ne_empty.mpr off
  have pos := card_pos.mpr (show (singleHits G).Nonempty from ⟨x,xm⟩)
  have two := SixPairKeys85.two_low_edges K F xm
  have h := incidence_budget K (SixPairKeys85.double_copies K F)
  omega

include K in
private theorem two_contacts (empty : singleHits G=∅) {x} (xm : x∈roots G) :
    2≤(mask G (lows G) x).card := by
  have pos := card_pos.mpr (hits K xm)
  have no : (mask G (lows G) x).card≠1 := fun h => notMem_empty x (empty ▸ (mem_filter.mpr ⟨xm,h⟩ : x∈singleHits G))
  omega

include K in
theorem independent_parts (empty : singleHits G=∅) (seven : 7≤(roots G).card) :
    G.IsIndepSet (roots G : Set V) ∧ G.IsIndepSet (lows G : Set V) := by
  let L := lows G
  let U := roots G
  constructor
  · intro a am b bm _ ab
    have bound := card_le_card (union_subset (inter_subset_right : mask G L a⊆L)
      (inter_subset_right : mask G L b⊆L))
    have dis : Disjoint (mask G L a) (mask G L b) := disjoint_left.mpr fun z h k =>
      neighbor_independent G K.sat.prop z a b ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1).symm)
        ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp k).1).symm) ab
    change (mask G L a∪mask G L b).card≤L.card at bound
    rw [card_union_of_disjoint dis,show L.card=3 from low_count K] at bound
    have t₁ : 2≤(mask G L a).card := two_contacts K empty am
    have t₂ : 2≤(mask G L b).card := two_contacts K empty bm
    omega
  · intro a al z zl ne az
    change a∈L at al
    change z∈L at zl
    let Q : Finset V := {a,z}
    have sub : Q⊆L := insert_subset al (singleton_subset_iff.mpr zl)
    have one : (L\Q).card=1 := by rw [card_sdiff_of_subset sub,show L.card=3 from low_count K,show Q.card=2 from card_pair ne]
    obtain ⟨b,only⟩ := card_eq_one.mp one
    have bl := (mem_sdiff.mp (show b∈L\Q from only ▸ mem_singleton_self b)).1
    have allU : U⊆N G b := by
      intro x xm
      by_contra outside
      have missing : b∉N G x := fun n => outside ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp n).symm)
      have incl : mask G L x⊆Q := by
        intro y ym
        by_contra n
        have eq := mem_singleton.mp (only ▸ (mem_sdiff.mpr ⟨(mem_inter.mp ym).2,n⟩ : y∈L\Q))
        exact missing (eq ▸ (mem_inter.mp ym).1)
      have eq : mask G L x=Q := eq_of_subset_of_card_le incl ((card_pair ne) ▸ (two_contacts K empty xm))
      have an : a∈mask G L x := eq ▸ mem_insert_self ..
      have zn : z∈mask G L x := eq ▸ mem_insert_of_mem (mem_singleton_self _)
      exact neighbor_independent G K.sat.prop x a z (mem_inter.mp an).1 (mem_inter.mp zn).1 az
    have bound := card_le_card allU
    rw [G.card_neighborFinset_eq_degree,show G.degree b=6 from (mem_filter.mp bl).2] at bound
    change 7≤U.card at seven
    omega

/-- The 16-neighbourhood layout with six doubled rows always has a cut
leaving at most seventeen monochromatic edges. -/
theorem six_pairs_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (degrees : ∀ v,G.degree v=6 ∨ G.degree v=8)
    (sixteen : (univ.image (N G)).card=16) (six : ((repeated G).image (N G)).card=6) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let K : Case G := ⟨sat,order,mass,degrees,bad⟩
  let B := S G
  let U := roots G
  let L := lows G
  obtain ⟨sub,_,opts⟩ := SixteenThreeSix85.layouts K sixteen
  obtain ⟨_,_,seven⟩ := opts.resolve_right fun h => by omega
  obtain ⟨R,_,cover,inj⟩ := SixQuotientCycle15.transversal G (repeated G)
  obtain ⟨even,counts⟩ := SixPairTen85.budgets G K sixteen six R cover inj
  have odd : edgesOn G B%2=1 := by
    rcases counts with h|h
    · rw [show edgesOn G B=13 from h.2]
    · rw [show edgesOn G B=17 from h.2]
  have F : SixPairKeys85.Frame G := ⟨sub,even⟩
  obtain ⟨iu,il⟩ := independent_parts K (no_single_hits K F seven) seven.ge
  have zero (T : Finset V) (ind : G.IsIndepSet (T : Set V)) : edgesOn G T=0 := by
    have vol := FiveHighParts.induced_volume G T
    have none (x) (xm : x∈T) : mask G T x=∅ := eq_empty_iff_forall_notMem.mpr fun y ym =>
      have e := (G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1
      ind xm (mem_inter.mp ym).2 e.ne e
    change (∑ x∈T,(mask G T x).card)=2*edgesOn G T at vol
    rw [sum_congr (s₁:=T) rfl (fun x xm => congrArg card (none x xm))] at vol
    simpa using vol.symm
  have sep : Disjoint U L := disjoint_left.mpr (fun _ h l => (mem_sdiff.mp h).2 l)
  have parts : U∪L=B := sdiff_union_of_subset sub
  have e := PairTransversal15.edge_union G U L sep
  rw [parts,zero U iu,zero L il,zero_add,zero_add] at e
  have parity : 2 ∣ ∑ x∈L,(mask G U x).card := by
    apply dvd_sum
    intro x xl
    have none : mask G L x=∅ := eq_empty_iff_forall_notMem.mpr fun y ym =>
      have adj := (G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1
      il xl (mem_inter.mp ym).2 adj.ne adj
    have tally := mask_add G x U L sep
    rw [parts,none,card_empty,add_zero] at tally
    exact tally ▸ even x (sub xl)
  omega

/-- At exactly sixteen open neighbourhoods the only possible obstruction
has four repeated pairs and one repeated triple. -/
theorem remaining_layout (K : Case G) (sixteen : (univ.image (N G)).card=16) :
    let P := repeated G
    let J := P.image (N G)
    let size := fun Y => (P.filter fun v => N G v=Y).card
    lows G⊆S G ∧ (∀ Y∈J,size Y=2 ∨ size Y=3) ∧ J.card=5 ∧
      (J.filter fun Y => size Y=3).card=1 ∧ (roots G).card=8 ∧ edgesOn G (lows G)≤1 := by
  obtain ⟨sub,sizes,either⟩ := SixteenThreeSix85.layouts K sixteen
  exact ⟨sub,sizes,either.resolve_left fun h => K.bad (six_pairs_cut K.sat K.order K.mass K.degrees sixteen h.1)⟩

#print axioms low_volume
#print axioms incidence_budget
#print axioms independent_parts
#print axioms six_pairs_cut
#print axioms remaining_layout
end Erdos23AdjacentNine.SixPairCut85
