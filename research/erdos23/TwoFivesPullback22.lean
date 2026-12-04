import TwoFivesDecode22

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.TwoFivesPullback22
open private mask from AdjacentNine
variable {V : Type*} [Fintype V]
def ix (i : Fin 11) : Fin 22 := i.castLE (by decide)

noncomputable def equivalence {B : Finset V} (e : Fin 22 ≃ V) (span : ∀ k : Fin 22,e k∈B ↔ k.val<11) :
    Fin 11 ≃ ↥B := by
  let f (i : Fin 11) : ↥B := ⟨e (ix i),(span _).mpr i.isLt⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j eq
    have h := e.injective (congrArg Subtype.val eq)
    exact Fin.ext (congrArg (@Fin.val 22) h)
  · intro v
    obtain ⟨k,hk⟩ := e.surjective v.val
    have lt : k.val<11 := (span k).mp (hk.symm ▸ v.property)
    exact ⟨⟨k.val,lt⟩,Subtype.ext hk⟩

noncomputable abbrev graph (G : SimpleGraph V) (e : Fin 22 ≃ V) : SimpleGraph (Fin 11) :=
  G.comap (fun i => e (ix i))

noncomputable def row (G : SimpleGraph V) (e : Fin 22 ≃ V) (x : V) : Finset (Fin 11) :=
  univ.filter fun j => G.Adj x (e (ix j))

theorem row_card (G : SimpleGraph V) {B : Finset V} (e : Fin 22 ≃ V)
    (span : ∀ k : Fin 22,e k∈B ↔ k.val<11) (x : V) : (row G e x).card=(mask G B x).card := by
  classical
  let f := equivalence e span
  apply card_bij (fun j _ => e (ix j))
  · intro j h
    exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (mem_filter.mp h).2,(span _).mpr j.isLt⟩
  · intro i _ j _ eq
    exact Fin.ext (congrArg (@Fin.val 22) (e.injective eq))
  · intro y h
    obtain ⟨j,hj⟩ := f.surjective ⟨y,(mem_inter.mp h).2⟩
    have eq : e (ix j)=y := congrArg Subtype.val hj
    refine ⟨j,mem_filter.mpr ⟨mem_univ _,?_⟩,eq⟩
    rw [eq]
    exact (G.mem_neighborFinset _ _).mp (mem_inter.mp h).1

omit [Fintype V] in
theorem mass (G : SimpleGraph V) {B : Finset V} (e : Fin 22 ≃ V)
    (span : ∀ k : Fin 22,e k∈B ↔ k.val<11) :
    (graph G e).edgeFinset.card=(G.induce (B : Set V)).edgeFinset.card :=
  (SimpleGraph.Iso.comap (equivalence e span) (G.induce (B : Set V))).card_edgeFinset_eq

#print axioms row_card
#print axioms mass
end Erdos23AdjacentNine.TwoFivesPullback22
