import AdjacentTripleCut15
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.TripleProfileFrontier85
open TwinRegion85
open RepeatedLayout15 (repeated)
open private N fiberSum from Deficit85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

noncomputable abbrev tripleTypes :=
  ((repeated G).image (N G)).filter fun Y => ((repeated G).filter fun x => N G x=Y).card=3

/-- Two adjacent triples give a cut; three pairwise nonadjacent triples
would supply an independent nine-set. -/
theorem at_most_two (sat : Maximal (fun F : SimpleGraph V => F.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : 14≤(univ.image (N G)).card) (p : V) (dp : G.degree p=5)
    (bad : ¬∃ col : V → Bool,lossOn G univ col≤34) : (tripleTypes G).card≤2 := by
  classical
  let P := repeated G
  let T := tripleTypes G
  let A := P.filter fun x => N G x∈T
  have img : A.image (N G)=T := by
    ext Y
    refine ⟨fun m => ?_,fun m => ?_⟩
    · obtain ⟨v,vm,rfl⟩ := mem_image.mp m; exact (mem_filter.mp vm).2
    · obtain ⟨v,vp,rfl⟩ := mem_image.mp (mem_filter.mp m).1
      exact mem_image.mpr ⟨v,mem_filter.mpr ⟨vp,m⟩,rfl⟩
  have size {v} (vm : v∈A) : (twins G v).card=3 :=
    (congrArg card (FiveTripleClasses15.repeated_fibre G (mem_filter.mp vm).1)).trans (mem_filter.mp (mem_filter.mp vm).2).2
  have independent : G.IsIndepSet (A : Set V) := by
    intro x xm y ym _ xy
    exact bad (AdjacentTripleCut15.adjacent_cut_85 G sat order mass cap types p dp (size xm) (size ym) xy)
  have hi := independent.card_le_indepNum.trans (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad).le
  have count := fiberSum G A
  rw [img] at count
  have each (Y) (yt : Y∈T) : (A.filter fun x => N G x=Y).card=3 := by
    have eq : (A.filter fun x => N G x=Y)=P.filter fun x => N G x=Y := by
      ext x; simp only [A,mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ yt⟩,h.2⟩⟩
    rw [eq]; exact (mem_filter.mp yt).2
  rw [sum_congr rfl each,sum_const,Nat.nsmul_eq_mul] at count
  change T.card≤2; omega

/-- The only remaining multiplicity counts in the 85-edge, degree-five
branch have fourteen or fifteen distinct types and at least six repeats. -/
theorem remaining_counts_85 (sat : Maximal (fun F : SimpleGraph V => F.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : 14≤(univ.image (N G)).card) (p : V) (dp : G.degree p=5)
    (bad : ¬∃ col : V → Bool,lossOn G univ col≤34) :
    let n := (univ.image (N G)).card
    let k := ((repeated G).image (N G)).card
    let t := (tripleTypes G).card
    (n=15 ∧ ((k=6 ∧ t=1) ∨ (k=7 ∧ t=0))) ∨
    (n=14 ∧ ((k=6 ∧ t=2) ∨ (k=7 ∧ t=1) ∨ (k=8 ∧ t=0))) := by
  intro n k t
  have bound : t≤2 := at_most_two G sat order mass cap types p dp bad
  obtain ⟨_,big|small⟩ := SmallerProfiles85.remaining_profiles_85 G sat order mass cap types p dp bad
  · have n15 : n=15 := big.1
    have sum : k+t=7 := big.2.2.2.2
    have no : k≠5 := fun e => bad (AdjacentTripleCut15.five_type_cut_85 G sat order mass cap n15 p dp e)
    exact .inl ⟨n15,by omega⟩
  · have n14 : n=14 := small.1
    have sum : k+t=8 := small.2.2.2.2
    exact .inr ⟨n14,by omega⟩

/-- With at most five repeated types the target cut now holds throughout
the 85-edge, degree-five branch with at least fourteen neighbourhoods. -/
theorem few_types_cut_85 (sat : Maximal (fun F : SimpleGraph V => F.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : 14≤(univ.image (N G)).card) (p : V) (dp : G.degree p=5)
    (few : ((repeated G).image (N G)).card≤5) : ∃ col : V → Bool,lossOn G univ col≤34 := by
  by_contra bad
  have rest := remaining_counts_85 G sat order mass cap types p dp bad
  dsimp only at rest
  omega

#print axioms at_most_two
#print axioms remaining_counts_85
#print axioms few_types_cut_85
end Erdos23AdjacentNine.TripleProfileFrontier85
