import TwoTripleParity85
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FifteenTwoTriples85
open ThreeSixTraces85
open TwinRegion85 (twins ends around shared)
open RepeatedLayout15 (repeated)
open TwoTripleParity85 (Layout)
open private N S from Deficit85
open private mask mask_add neighbor_independent from AdjacentNine
open private two_contacts from SixPairCut85
open private separate from TwoTripleParity85
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

private noncomputable def bit (G : SimpleGraph V) (x y : V) : ℕ := if G.Adj x y then 1 else 0

private theorem bit_sum (W : Finset V) (a : V) : (∑ x∈W,bit G x a)=(mask G W a).card := by
  classical
  simp only [bit,sum_boole,Nat.cast_id]
  congr 1
  ext x
  simp [mask,G.adj_comm a x,and_comm]

private theorem retained_even {a b} (H : Layout G a b) (x : V) :
    2 ∣ (mask G (roots G) x).card+(mask G (lows G) x).card+bit G x a+bit G x b := by
  classical
  have one {v} (W : Finset V) (out : v∉W) :
      (mask G (insert v W) x).card=bit G x v+(mask G W x).card := by
    have e := mask_add G x {v} W (Finset.disjoint_singleton_left.mpr out)
    rw [singleton_union] at e
    have eq : (mask G {v} x).card=bit G x v := by
      by_cases adj : G.Adj x v <;> simp [mask,inter_singleton_of_mem,bit,adj]
    rwa [eq] at e
  have ab : a≠b := fun h => H.different (congrArg _ h)
  have aout : a∉insert b (S G) := fun m => (mem_insert.mp m).elim ab (mem_compl.mp H.aRep)
  have e := H.even x
  rw [one _ aout,one _ (mem_compl.mp H.bRep)] at e
  have parts := mask_add G x (roots G) (lows G) disjoint_sdiff_self_left
  rw [show roots G∪lows G=S G from sdiff_union_of_subset H.lowSingle] at parts
  rw [parts] at e
  omega

variable (K : Case G)
include K
private theorem root_even {a b x} (H : Layout G a b) (xu : x∈roots G) :
    2 ∣ (mask G (lows G) x).card+bit G x a+bit G x b := by
  have iu := (SevenUnique85.independent_parts K H.seven).1
  have none : mask G (roots G) x=∅ := eq_empty_iff_forall_notMem.mpr fun y m =>
    have e := (G.mem_neighborFinset _ _).mp (mem_inter.mp m).1
    iu xu (mem_inter.mp m).2 e.ne e
  have h := retained_even H x
  rwa [none,card_empty,zero_add] at h

private theorem adjacent_impossible {a b} (H : Layout G a b) (ab : G.Adj a b) : False := by
  classical
  let U := roots G
  let L := lows G
  have per (x) (xu : x∈U) : 2+bit G x a+bit G x b≤(mask G L x).card := by
    have t : 2≤(mask G L x).card := two_contacts K (SevenUnique85.no_one_hit K H.seven) xu
    have e : 2 ∣ (mask G L x).card+bit G x a+bit G x b := root_even K H xu
    have off (xa : G.Adj x a) (xb : G.Adj x b) := neighbor_independent G K.sat.prop x a b
      ((G.mem_neighborFinset _ _).mpr xa) ((G.mem_neighborFinset _ _).mpr xb) ab
    by_cases xa : G.Adj x a <;> by_cases xb : G.Adj x b <;> simp [bit,xa,xb] at e ⊢ <;> first | omega | exact (off xa xb).elim
  have s := sum_le_sum per
  rw [sum_add_distrib,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,show U.card=7 from H.seven,bit_sum,bit_sum] at s
  have ma : 2≤(mask G U a).card := TwoTripleParity85.root_neighbours K H
  have mb : 2≤(mask G U b).card := TwoTripleParity85.root_neighbours K H.swap
  have budget := TwoTripleParity85.low_budget K H
  change (∑ x∈U,(mask G L x).card)+3*(mask G L a).card+3*(mask G L b).card≤18 at budget
  have parity := retained_even H a
  change 2 ∣ (mask G U a).card+(mask G L a).card+bit G a a+bit G a b at parity
  simp [bit,ab] at parity
  omega

/-- Two nonadjacent triple classes and three independent low singletons
would give an independent nine-set unless some triple touches a low. -/
theorem nonadjacent_triples_touch {a b} (low : lows G⊆S G) (ls : G.IsIndepSet (lows G : Set V))
    (different : N G a≠N G b) (ta : (twins G a).card=3) (tb : (twins G b).card=3) (non : ¬G.Adj a b) :
    0<(mask G (lows G) a).card ∨ 0<(mask G (lows G) b).card := by
  by_cases za : 0<(mask G (lows G) a).card
  · exact Or.inl za
  by_cases zb : 0<(mask G (lows G) b).card
  · exact Or.inr zb
  exfalso
  let L := lows G
  let E := ends G a b
  change ¬0<(mask G L a).card at za
  change ¬0<(mask G L b).card at zb
  have emptyA : mask G L a=∅ := card_eq_zero.mp (by omega)
  have emptyB : mask G L b=∅ := card_eq_zero.mp (by omega)
  have reg := TwinRegion85.region G K.sat a b different non
  have dis : Disjoint L E := disjoint_union_right.mpr
    ⟨(separate ta).mono_left low,(separate tb).mono_left low⟩
  have no {x y} (xe : x∈E) (yl : y∈L) (xy : G.Adj x y) : False := by
    rcases mem_union.mp (reg.clean x xe ((G.mem_neighborFinset _ _).mpr xy)) with ya|yb
    · exact notMem_empty y (emptyA ▸ (mem_inter.mpr ⟨ya,yl⟩ : y∈mask G L a))
    · exact notMem_empty y (emptyB ▸ (mem_inter.mpr ⟨yb,yl⟩ : y∈mask G L b))
  have ind : G.IsIndepSet ((L∪E : Finset V) : Set V) := by
    intro x xm y ym ne e
    rcases mem_union.mp xm with xl|xe <;> rcases mem_union.mp ym with yl|ye
    · exact ls xl yl ne e
    · exact no ye xl e.symm
    · exact no xe yl e
    · exact Finset.disjoint_left.mp reg.separated ye (reg.clean x xe ((G.mem_neighborFinset _ _).mpr e))
  have lim := ind.card_le_indepNum.trans (Nine85.independence_in_obstruction_85 G K.sat.prop K.order K.mass (cap K) K.bad).le
  change (L∪E).card≤8 at lim
  rw [card_union_of_disjoint dis,show L.card=3 from low_count K,show E.card=_ from reg.classes,ta,tb] at lim
  omega

private theorem nonadjacent_impossible {a b} (H : Layout G a b) (non : ¬G.Adj a b)
    (touch : 0<(mask G (lows G) a).card) : False := by
  classical
  let U := roots G
  let L := lows G
  let M := mask G U a
  have two (x) (xu : x∈U) : 2≤(mask G L x).card := two_contacts K (SevenUnique85.no_one_hit K H.seven) xu
  have need := sum_le_sum two
  rw [sum_const,Nat.nsmul_eq_mul,show U.card=7 from H.seven] at need
  have budget := TwoTripleParity85.low_budget K H
  change (∑ x∈U,(mask G L x).card)+3*(mask G L a).card+3*(mask G L b).card≤18 at budget
  change 0<(mask G L a).card at touch
  have m2 : 2≤M.card := TwoTripleParity85.root_neighbours K H
  have parity := retained_even H a
  change 2 ∣ M.card+(mask G L a).card+bit G a a+bit G a b at parity
  simp [bit,non] at parity
  have m3 : 3≤M.card := by omega
  obtain ⟨z,zm⟩ := card_pos.mp touch
  have sub : M⊆shared G a b := by
    intro x xm
    obtain ⟨xa,xu⟩ := mem_inter.mp xm
    refine mem_inter.mpr ⟨xa,?_⟩
    by_contra nx
    have yes := ((G.mem_neighborFinset _ _).mp xa).symm
    have notb : ¬G.Adj x b := fun e => nx ((G.mem_neighborFinset _ _).mpr e.symm)
    have e := root_even K H xu
    change 2 ∣ (mask G L x).card+bit G x a+bit G x b at e
    simp [bit,yes,notb] at e
    have lo := two x xu
    have le := card_le_card (inter_subset_right : mask G L x⊆L)
    change (mask G L x).card≤L.card at le
    have lc : L.card=3 := low_count K
    have full : mask G L x=L := eq_of_subset_of_card_le inter_subset_right (by omega)
    have zx : z∈mask G L x := by rw [full]; exact (mem_inter.mp zm).2
    exact neighbor_independent G K.sat.prop a x z xa (mem_inter.mp zm).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp zx).1)
  have inj : Set.InjOn (N G) (↑M) := fun x _ y ym eq => (mem_filter.mp (mem_sdiff.mp (mem_inter.mp ym).2).1).2 x eq
  have lim := card_le_card (image_subset_image (f:=N G) sub)
  rw [card_image_of_injOn inj] at lim
  have da := high K (fun l => mem_compl.mp H.aRep (H.lowSingle l))
  have db := high K (fun l => mem_compl.mp H.bRep (H.lowSingle l))
  have types := (TripleCommon85.shared_types_85 G K.sat K.order K.mass (cap K) K.bad a b H.different non da db H.aThree H.bThree).2.1
  omega

omit K in
/-- With fifteen neighbourhoods, three double and two triple classes
always have a bipartition leaving at most seventeen monochromatic edges. -/
theorem two_triples_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (degrees : ∀ x,G.degree x=6 ∨ G.degree x=8)
    (fifteen : (univ.image (N G)).card=15) (five : ((repeated G).image (N G)).card=5) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  by_contra bad
  let K : Case G := ⟨sat,order,mass,degrees,bad⟩
  obtain ⟨a,b,H⟩ := TwoTripleParity85.representatives K fifteen five
  by_cases edge : G.Adj a b
  · exact adjacent_impossible K H edge
  rcases nonadjacent_triples_touch K H.lowSingle (SevenUnique85.independent_parts K H.seven).2
      H.different H.aThree H.bThree edge with h|h
  · exact nonadjacent_impossible K H edge h
  · exact nonadjacent_impossible K H.swap (fun e => edge e.symm) h

theorem remaining_profile (fifteen : (univ.image (N G)).card=15) :
    lows G⊆S G ∧ ((repeated G).image (N G)).card=6 ∧
    (TripleProfileFrontier85.tripleTypes G).card=1 ∧ (roots G).card=6 := by
  obtain ⟨low,_,h|h⟩ := FifteenEvenCut85.remaining_profiles K fifteen
  · exact (K.bad (two_triples_cut K.sat K.order K.mass K.degrees fifteen h.1)).elim
  · exact ⟨low,h⟩

/-- Above fourteen distinct neighbourhoods, the only possible obstruction
in this degree profile has exactly fifteen neighbourhoods and a single triple. -/
theorem remaining_above_fourteen (many : 15≤(univ.image (N G)).card) :
    (univ.image (N G)).card=15 ∧ lows G⊆S G ∧ ((repeated G).image (N G)).card=6 ∧
    (TripleProfileFrontier85.tripleTypes G).card=1 ∧ (roots G).card=6 := by
  have below : ¬16≤(univ.image (N G)).card := fun h =>
    K.bad (SixteenEvenCut85.sixteen_types_cut G K.sat K.order K.mass K.degrees h)
  have eq : (univ.image (N G)).card=15 := by omega
  exact ⟨eq,remaining_profile K eq⟩

#print axioms nonadjacent_triples_touch
#print axioms two_triples_cut
#print axioms remaining_profile
#print axioms remaining_above_fourteen
end Erdos23AdjacentNine.FifteenTwoTriples85
