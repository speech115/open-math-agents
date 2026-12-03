import ThreeSixCut85
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SixteenThreeSix85
open RepeatedLayout15 (repeated)
open ThreeSixTraces85
open FiveTotals16 (edgesOn)
open private S N sameSize from Deficit85
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- At sixteen neighbourhoods all three degree-six vertices have unique
rows. The repeated high vertices form six pairs, or four pairs and a triple. -/
theorem layouts (K : Case G) (sixteen : (univ.image (N G)).card=16) :
    let P := repeated G
    let J := P.image (N G)
    let size := fun Y => (P.filter fun x => N G x=Y).card
    let triples := (J.filter fun Y => size Y=3).card
    lows G⊆S G ∧ (∀ Y∈J,size Y=2 ∨ size Y=3) ∧
      ((J.card=6 ∧ triples=0 ∧ (roots G).card=7) ∨
       (J.card=5 ∧ triples=1 ∧ (roots G).card=8 ∧ edgesOn G (lows G)≤1)) := by
  classical
  intro P J size triples
  obtain ⟨shapes,_,maxJ,pcount,tcount⟩ := FiveFinish17.sixteen_profiles_85 G K.sat.prop K.order K.mass (cap K) sixteen K.bad
  change ∀ Y∈J,size Y=2 ∨ size Y=3 at shapes
  change J.card≤6 at maxJ
  change P.card=J.card+6 at pcount
  change J.card+triples=6 at tcount
  have total := card_compl_add_card (S G)
  change P.card+(S G).card=Fintype.card V at total
  rw [K.order] at total
  have enough : 10≤(S G).card := by omega
  have up := ThreeSixCut85.roots_le_eight K
  have decomp := card_sdiff_add_card_inter (S G) (lows G)
  change (roots G).card+(S G∩lows G).card=(S G).card at decomp
  have allLow : lows G⊆S G := by
    intro a al
    by_contra n
    obtain ⟨b,e,ne⟩ : ∃ b,N G b=N G a ∧ b≠a := by
      by_contra! h; exact n (mem_filter.mpr ⟨mem_univ _,h⟩)
    have bl : b∈lows G := mem_filter.mpr ⟨mem_univ _,(sameSize G e).trans (mem_filter.mp al).2⟩
    have bn : b∉S G := fun m => ne ((mem_filter.mp m).2 a e.symm).symm
    have sub : ({b,a} : Finset V)⊆lows G \ S G := insert_subset (mem_sdiff.mpr ⟨bl,bn⟩)
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨al,n⟩))
    have large := card_le_card sub
    rw [card_pair ne] at large
    have count := card_sdiff_add_card_inter (lows G) (S G)
    rw [inter_comm,low_count K] at count
    omega
  rw [inter_eq_right.mpr allLow,low_count K] at decomp
  have budget := ThreeSixCut85.incidence_budget K
  refine ⟨allLow,shapes,?_⟩
  omega

#print axioms layouts
end Erdos23AdjacentNine.SixteenThreeSix85
