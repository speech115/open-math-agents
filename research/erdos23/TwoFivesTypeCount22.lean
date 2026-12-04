import TwoFivesPullback22

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.TwoFivesTypeCount22
open TwoFivesPullback22 (ix graph row)
open TripleExteriorFrame85 (exterior)
open private Independent mask neighbor_independent from AdjacentNine
open private N from Deficit85
variable {V : Type*} [Fintype V]

def fives (K : SimpleGraph (Fin 11)) [DecidableRel K.Adj] : Finset (Finset (Fin 11)) :=
  (univ.powersetCard 5).filter fun S => ∀ i∈S,∀ j∈S,¬K.Adj i j

/-- The eleven-vertex exterior alone must supply twelve types, counting its
distinct open neighbourhoods and all its independent five-sets. -/
theorem floor (G : SimpleGraph V) (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (many : 14≤(univ.image (N G)).card) (a w : V) (e : Fin 22 ≃ V)
    (span : ∀ k : Fin 22,e k∈exterior G a ↔ k.val<11)
    (full : ∀ x∈(N G a).erase w,(mask G (exterior G a) x).card=5) :
    12≤(univ.image (fun i => (graph G e).neighborFinset i)).card+(fives (graph G e)).card := by
  classical
  let A := N G a
  let B := exterior G a
  let K := graph G e
  let translate (S : Finset V) := univ.filter fun i : Fin 11 => e (ix i)∈S
  let f := TwoFivesPullback22.equivalence e span
  have br (i : Fin 11) : e (ix i)∈B := (span _).mpr i.isLt
  have inj {S T : Finset V} (sb : S⊆B) (tb : T⊆B) (eq : translate S=translate T) : S=T := by
    ext x
    by_cases xb : x∈B
    · obtain ⟨i,h⟩ := f.surjective ⟨x,xb⟩
      have id : e (ix i)=x := congrArg Subtype.val h
      have mem : i∈translate S ↔ i∈translate T := by rw [eq]
      simpa only [translate,mem_filter,mem_univ,true_and,id] using mem
    · exact ⟨fun s => False.elim (xb (sb s)),fun t => False.elim (xb (tb t))⟩
  have transRow (x : V) : translate (mask G B x)=row G e x := by
    ext j; simp [translate,row,mask,br]
  have bs : (B.image (mask G B)).card≤(univ.image (fun i => K.neighborFinset i)).card := by
    apply card_le_card_of_injOn translate
    · intro S sm; obtain ⟨x,xb,rfl⟩ := mem_image.mp sm
      obtain ⟨i,h⟩ := f.surjective ⟨x,xb⟩
      have id : e (ix i)=x := congrArg Subtype.val h
      refine mem_image.mpr ⟨i,mem_univ _,?_⟩
      rw [transRow,←id]
      ext j; simp [row,K,graph]
    · intro S sm T tm eq
      obtain ⟨x,_,rfl⟩ := mem_image.mp sm
      obtain ⟨y,_,rfl⟩ := mem_image.mp tm
      exact inj inter_subset_right inter_subset_right eq
  have as' : (A.image (mask G B)).card≤(insert (row G e w) (fives K)).card := by
    apply card_le_card_of_injOn translate
    · intro S sm; obtain ⟨x,xa,rfl⟩ := mem_image.mp sm
      rw [transRow]
      by_cases h : x=w
      · exact mem_insert.mpr (Or.inl (congrArg (row G e) h))
      apply mem_insert_of_mem
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,(TwoFivesPullback22.row_card G e span x).trans (full x (mem_erase.mpr ⟨h,xa⟩))⟩,?_⟩
      intro i im j jm
      exact neighbor_independent G sat.prop x _ _ ((G.mem_neighborFinset _ _).mpr (mem_filter.mp im).2)
        ((G.mem_neighborFinset _ _).mpr (mem_filter.mp jm).2)
    · intro S sm T tm eq
      obtain ⟨x,_,rfl⟩ := mem_image.mp sm
      obtain ⟨y,_,rfl⟩ := mem_image.mp tm
      exact inj inter_subset_right inter_subset_right eq
  have all := TwoThreeTypes23.global_types G sat a
  change (univ.image (N G)).card≤1+(B.image (mask G B)).card+(A.image (mask G B)).card at all
  have room := card_insert_le (row G e w) (fives K)
  change 12≤(univ.image (fun i => K.neighborFinset i)).card+(fives K).card
  omega

#print axioms floor
end Erdos23AdjacentNine.TwoFivesTypeCount22
