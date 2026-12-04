import TwoFivesDecode22

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.TwoFivesEdgeCode22
open TwoFivesDecode22 (rightSide)

abbrev Pair := Fin 11 × Fin 11

def fixed (c : ℕ) : Finset Pair := univ.filter fun z =>
  z.1<z.2 ∧ ((z.2=9 ∧ z.1.val<5) ∨ (z.2=10 ∧ rightSide c z.1.val))

def free (c : ℕ) : Finset Pair := univ.filter fun z =>
  z.1<z.2 ∧ z.2.val<9 ∧ ¬(z.1.val<5 ∧ z.2.val<5) ∧ ¬(rightSide c z.1.val ∧ rightSide c z.2.val)

def ordered {n : ℕ} (K : SimpleGraph (Fin n)) [DecidableRel K.Adj] : Finset (Fin n × Fin n) :=
  univ.filter fun z => z.1<z.2 ∧ K.Adj z.1 z.2

theorem ordered_card {n : ℕ} (K : SimpleGraph (Fin n)) [DecidableRel K.Adj] :
    (ordered K).card=K.edgeFinset.card := by
  classical
  apply card_bij (fun z _ => s(z.1,z.2))
  · intro z h
    exact K.mem_edgeFinset.mpr (mem_filter.mp h).2.2
  · rintro ⟨x,y⟩ hx ⟨u,v⟩ hu eq
    have lt1 : x<y := (mem_filter.mp hx).2.1
    have lt2 : u<v := (mem_filter.mp hu).2.1
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · exact False.elim (lt_asymm lt1 lt2)
  · intro edge
    induction edge using Sym2.inductionOn with
    | _ x y =>
      intro h
      have adj := K.mem_edgeFinset.mp h
      rcases lt_or_gt_of_ne adj.ne with lt|gt
      · exact ⟨(x,y),mem_filter.mpr ⟨mem_univ _,lt,adj⟩,rfl⟩
      · exact ⟨(y,x),mem_filter.mpr ⟨mem_univ _,gt,adj.symm⟩,Sym2.eq_swap⟩

theorem sizes (c : ℕ) (lo : 3≤c) (hi : c≤5) :
    (fixed c).card=10 ∧ (free c).card=(if c=3 then 19 else if c=4 then 22 else 26) := by
  rcases (show c=3 ∨ c=4 ∨ c=5 by omega) with rfl|rfl|rfl <;> decide

/-- Exactly twelve unspecified pairs are present. They determine the entire edge set. -/
theorem encode {c : ℕ} (lo : 3≤c) (hi : c≤5) (K : SimpleGraph (Fin 11)) [DecidableRel K.Adj]
    (mass : K.edgeFinset.card=22) (p : ∀ i : Fin 11,K.Adj 9 i ↔ i.val<5)
    (q : ∀ i : Fin 11,K.Adj 10 i ↔ rightSide c i.val)
    (indP : ∀ i j : Fin 11,i.val<5 → j.val<5 → ¬K.Adj i j)
    (indQ : ∀ i j : Fin 11,rightSide c i.val → rightSide c j.val → ¬K.Adj i j) :
    ∃! R : Finset Pair,R⊆free c ∧ R.card=12 ∧ ordered K=fixed c∪R := by
  classical
  let E := ordered K
  have apart : Disjoint (fixed c) (free c) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨i,j⟩ h k
    have lt : j.val<9 := (mem_filter.mp k).2.2.1
    rcases (mem_filter.mp h).2.2 with ⟨hj,_⟩|⟨hj,_⟩
    · change j=9 at hj; subst j; contradiction
    · change j=10 at hj; subst j; contradiction
  have base : fixed c⊆E := by
    rintro ⟨i,j⟩ h
    obtain ⟨lt,h9|h10⟩ := (mem_filter.mp h).2
    · obtain ⟨rfl,ip⟩ := h9
      exact mem_filter.mpr ⟨mem_univ _,lt,((p i).mpr ip).symm⟩
    · obtain ⟨rfl,iq⟩ := h10
      exact mem_filter.mpr ⟨mem_univ _,lt,((q i).mpr iq).symm⟩
  have bound : E\fixed c⊆free c := by
    rintro ⟨i,j⟩ h
    obtain ⟨hm,no⟩ := mem_sdiff.mp h
    obtain ⟨lt,adj⟩ := (mem_filter.mp hm).2
    have neq9 : j≠9 := by
      rintro rfl
      exact no (mem_filter.mpr ⟨mem_univ _,lt,Or.inl ⟨rfl,(p i).mp adj.symm⟩⟩)
    have neq10 : j≠10 := by
      rintro rfl
      exact no (mem_filter.mpr ⟨mem_univ _,lt,Or.inr ⟨rfl,(q i).mp adj.symm⟩⟩)
    have small : j.val<9 := by
      have h9 : j.val≠9 := fun e => neq9 (Fin.ext e)
      have h10 : j.val≠10 := fun e => neq10 (Fin.ext e)
      omega
    exact mem_filter.mpr ⟨mem_univ _,lt,small,fun h => indP i j h.1 h.2 adj,fun h => indQ i j h.1 h.2 adj⟩
  have cc : E.card=22 := (ordered_card K).trans mass
  refine ⟨E\fixed c,⟨bound,?_,(union_sdiff_of_subset base).symm⟩,?_⟩
  · rw [card_sdiff_of_subset base,cc,(sizes c lo hi).1]
  · rintro R ⟨sub,_,eq⟩
    change E=fixed c∪R at eq
    rw [eq]
    ext x
    have dis := apart.mono_right sub
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => ⟨Or.inr h,fun k => disjoint_left.mp dis k h⟩,
      fun h => h.1.resolve_left h.2⟩

#print axioms ordered_card
#print axioms sizes
#print axioms encode
end Erdos23AdjacentNine.TwoFivesEdgeCode22
