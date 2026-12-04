import AdjacentOddWings85
import NeighborhoodCuts

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.OddTripleCut85
open TwinRegion85 (twins)
open FiveTotals16 (edgesOn)
open private N sameSize fiberSum from Deficit85
open private cross_count from SixBipartition16
open private even_loss from Singleton85
open private Independent neighbor_independent mask_disjoint mask general_cut FiveHighParts.induced_volume from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

noncomputable abbrev oddOn (c : V → Bool) :=
  (univ.filter fun v => c v=true).filter fun v => G.degree v%2=1

/-- The parity of the number of odd-degree vertices coloured true determines
the ordered monochromatic loss modulo four at 85 edges. -/
theorem cut_parity (mass : G.edgeFinset.card=85) (c : V → Bool) :
    lossOn G univ c%4+2*((oddOn G c).card%2)=2 := by
  classical
  let A := univ.filter fun v => c v=true
  have mark : (fun v => decide (v∈A))=c := by funext x; simp [A]
  have cut := general_cut G A
  rw [mark,mass] at cut
  have degrees := sum_congr (s₁:=A) rfl (fun v _ => show
      (mask G A v).card+(N G v\A).card=G.degree v by
    change (G.neighborFinset v∩A).card+(G.neighborFinset v\A).card=_
    rw [add_comm,card_sdiff_add_card_inter,G.card_neighborFinset_eq_degree])
  have halves := sum_congr (s₁:=A) rfl (fun v _ => show
      G.degree v=2*(G.degree v/2)+(if G.degree v%2=1 then 1 else 0) by split <;> omega)
  rw [sum_add_distrib,←mul_sum,sum_boole,Nat.cast_id] at halves
  rw [sum_add_distrib] at degrees
  have vol := FiveHighParts.induced_volume G A
  change (∑ v∈A,(mask G A v).card)=2*edgesOn G A at vol
  change (∑ v∈A,G.degree v)=2*(∑ v∈A,G.degree v/2)+(oddOn G c).card at halves
  change lossOn G univ c+2*(∑ v∈A,(N G v\A).card)=2*85 at cut
  omega

/-- A cut leaving exactly eighteen monochromatic edges separates the two
odd vertices whenever these are the only odd-degree vertices. -/
theorem separates_pair (mass : G.edgeFinset.card=85) {u v : V} (ne : u≠v)
    (odds : ∀ x,G.degree x%2=1 ↔ x=u ∨ x=v) (c : V → Bool) (exactly : lossOn G univ c=36) :
    c u≠c v := by
  classical
  have p := cut_parity G mass c
  intro eq
  have h : oddOn G c=if c u=true then {u,v} else ∅ := by
    ext x
    simp only [oddOn,mem_filter,mem_univ,true_and,odds]
    by_cases b : c u=true
    · simp [b]; rintro (rfl|rfl) <;> simp_all
    · simp [b]; intro hx
      exact ⟨fun e => b (e ▸ hx),fun e => b (eq.trans (e ▸ hx))⟩
  rw [h,exactly] at p
  split at p <;> simp [card_pair ne] at p

/-- For every bipartition of the exterior, at least one of its two
orientations across the root neighbourhoods separates the only odd pair. -/
theorem separating_orientation {a b u v : V} (tri : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (adj : G.Adj a b) (da : G.degree a=8) (db : G.degree b=8)
    (ta : (twins G a).card=3) (tb : (twins G b).card=3)
    (ne : u≠v) (odds : ∀ x,G.degree x%2=1 ↔ x=u ∨ x=v)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let D := TripleWing15.outer G a b
    ∀ P⊆D,Independent G P → Independent G (D\P) →
      (u∈N G a∪P ↔ v∉N G a∪P) ∨ (u∈N G a∪(D\P) ↔ v∉N G a∪(D\P)) := by
  classical
  intro D P sub ip iq
  have ab : Disjoint (N G a) (N G b) := by simpa [mask] using mask_disjoint G tri univ adj
  obtain ⟨_,s,_⟩ := AdjacentOddWings85.obstruction G tri order mass cap adj da db ta tb bad
  have allEdges := cross_count G (D\P) P D disjoint_sdiff_self_right.symm
    ((union_comm _ _).trans (union_sdiff_of_subset sub)) iq ip
  obtain ⟨c,side,score⟩ := WingCut15.flip_with_side G (N G a) (N G b) D P ab rfl sub
    (fun x hx y hy => neighbor_independent G tri a x y hx hy)
    (fun x hx y hy => neighbor_independent G tri b x y hx hy)
  rw [allEdges] at score
  change (∑ x∈D,G.degree x)=2*edgesOn G D+36 ∨ (∑ x∈D,G.degree x)=2*edgesOn G D+37 at s
  have small : lossOn G univ c=36 := by
    have := not_exists.mp bad c
    obtain ⟨k,h⟩ := even_loss G c
    omega
  have split := separates_pair G mass ne odds c small
  have opposite (T : Finset V) (h : c=(fun x => decide (x∈T))) : u∈T ↔ v∉T := by
    rw [h] at split
    by_cases hu : u∈T <;> by_cases hv : v∈T <;> simp_all
  exact side.imp (opposite _) (opposite _)

/-- Two odd vertices in the same root neighbourhood of adjacent full
triples already force the seventeen-edge cut, even if they are not twins. -/
theorem same_neighbourhood_cut {a b u v : V} (tri : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (adj : G.Adj a b) (da : G.degree a=8) (db : G.degree b=8)
    (ta : (twins G a).card=3) (tb : (twins G b).card=3)
    (ne : u≠v) (odds : ∀ x,G.degree x%2=1 ↔ x=u ∨ x=v) (au : G.Adj a u) (av : G.Adj a v) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  obtain ⟨⟨P,sub,ip,iq⟩,_,_⟩ := AdjacentOddWings85.obstruction G tri order mass cap adj da db ta tb bad
  have impossible (T : Finset V) (split : u∈N G a∪T ↔ v∉N G a∪T) : False :=
    split.mp (mem_union_left _ ((G.mem_neighborFinset _ _).mpr au))
      (mem_union_left _ ((G.mem_neighborFinset _ _).mpr av))
  exact (separating_orientation G tri order mass cap adj da db ta tb ne odds bad P sub ip iq).elim
    (impossible _) (impossible _)

/-- If each odd-degree neighbourhood class has even size, rounding a cut
on the neighbourhood quotient and then using parity saves the eighteenth edge. -/
theorem paired_odds (mass : G.edgeFinset.card=85)
    (paired : ∀ v,G.degree v%2=1 → 2 ∣ (twins G v).card)
    (bound : ∃ c : V → Bool,lossOn G univ c≤36) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  obtain ⟨d,hd⟩ := (NeighborhoodCuts.neighborhood_threshold G 36).mp bound
  let c := d ∘ NeighborhoodCuts.label G
  have same {u v : V} (eq : N G u=N G v) : c u=c v :=
    congrArg d (Subtype.ext eq : NeighborhoodCuts.label G u=NeighborhoodCuts.label G v)
  have small : lossOn G univ c≤36 :=
    (NeighborhoodCuts.lift_loss G _ _ (NeighborhoodCuts.quotient_adj G) d).le.trans hd
  let T := oddOn G c
  have div : 2 ∣ T.card := by
    rw [←fiberSum G T]
    apply dvd_sum
    intro Y ym
    obtain ⟨v,vm,rfl⟩ := mem_image.mp ym
    obtain ⟨colored,odd⟩ := mem_filter.mp vm
    have whole : (T.filter fun x => N G x=N G v)=twins G v := by
      ext x
      constructor
      · intro m; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2⟩
      · intro m
        have row := (mem_filter.mp m).2
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
          (same row).trans (mem_filter.mp colored).2⟩,(sameSize G row) ▸ odd⟩,row⟩
    rw [whole]
    exact paired v odd
  have p := cut_parity G mass c
  change lossOn G univ c%4+2*(T.card%2)=2 at p
  obtain ⟨m,hm⟩ := div
  exact ⟨c,by omega⟩

/-- In the two-full-triples case, even multiplicity of every odd-degree
neighbourhood class suffices for the seventeen-edge bound. -/
theorem full_triples_paired_odds {a b : V} (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (diff : N G a≠N G b) (da : G.degree a=8) (db : G.degree b=8)
    (ta : (twins G a).card=3) (tb : (twins G b).card=3)
    (paired : ∀ v,G.degree v%2=1 → 2 ∣ (twins G v).card) :
    ∃ c : V → Bool,lossOn G univ c≤34 :=
  paired_odds G mass paired (AdjacentOddWings85.two_triple_cut G sat order mass cap diff da db ta tb)

/-- In particular, the only two odd vertices cannot be twins in a
counterexample with two different full-degree triple classes. -/
theorem twin_pair_cut {a b u v : V} (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (diff : N G a≠N G b) (da : G.degree a=8) (db : G.degree b=8)
    (ta : (twins G a).card=3) (tb : (twins G b).card=3) (ne : u≠v)
    (odds : ∀ x,G.degree x%2=1 ↔ x=u ∨ x=v) (pair : N G u=N G v) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  apply full_triples_paired_odds G sat order mass cap diff da db ta tb
  intro x odd
  have row : N G x=N G u := ((odds x).mp odd).elim (fun e => e ▸ rfl) (fun e => e ▸ pair.symm)
  have eq : twins G x={u,v} := by
    ext y
    simp only [twins,mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    constructor
    · intro h; exact (odds y).mp ((sameSize G h) ▸ odd)
    · rintro (rfl|rfl)
      · exact row.symm
      · exact pair.symm.trans row.symm
  rw [eq,card_pair ne]

#print axioms cut_parity
#print axioms separates_pair
#print axioms separating_orientation
#print axioms same_neighbourhood_cut
#print axioms paired_odds
#print axioms full_triples_paired_odds
#print axioms twin_pair_cut
end Erdos23AdjacentNine.OddTripleCut85
