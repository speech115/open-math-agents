import PairWords15
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.NamedPairCore15
open PairWords15
variable {W : Type*} [Fintype W] (H : SimpleGraph W)

omit [Fintype W] in
private theorem others (A : Finset W) (a : W) (ac : A.card=3) (ha : a∈A) :
    ∃ x y,x∈A ∧ y∈A ∧ x≠a ∧ y≠a ∧ ∀ z∈A,z=x ∨ z=y ∨ z=a := by
  classical
  obtain ⟨x,y,_,eq⟩ := card_eq_two.mp (show (A.erase a).card=2 by rw [card_erase_of_mem ha,ac])
  have hx := mem_erase.mp (eq ▸ mem_insert_self x {y} : x∈A.erase a)
  have hy := mem_erase.mp (eq ▸ mem_insert_of_mem (mem_singleton_self y) : y∈A.erase a)
  refine ⟨x,y,hx.2,hy.2,hx.1,hy.1,fun z hz => ?_⟩
  by_cases za : z=a
  · exact .inr (.inr za)
  · have m : z∈({x,y} : Finset W) := eq ▸ mem_erase.mpr ⟨za,hz⟩
    rcases mem_insert.mp m with e|e
    · exact .inl e
    · exact .inr (.inl (mem_singleton.mp e))

theorem label (order : Fintype.card W=7) (shape : SubdividedSeven15.Shape H) :
    ∃ e : Lab ≃ W,∀ i j,H.Adj (e i) (e j) ↔ PairWords15.edge i j=true := by
  classical
  obtain ⟨v,a,b,A,B,ac,bc,dis,parts,ha,hb,nb,ia,ib,cross⟩ := shape
  obtain ⟨x,y,hx,hy,xa,ya,coverA⟩ := others A a ac ha
  obtain ⟨z,t,hz,ht,zb,tb,coverB⟩ := others B b bc hb
  let f : Lab → W := ![x,y,a,z,t,b,v]
  have onto : Function.Surjective f := by
    intro w
    by_cases e : w=v
    · exact ⟨6,e.symm⟩
    have iw : w∈A∪B := parts.symm ▸ mem_erase.mpr ⟨e,mem_univ _⟩
    rcases mem_union.mp iw with m|m
    · rcases coverA w m with e|e|e
      · exact ⟨0,e.symm⟩
      · exact ⟨1,e.symm⟩
      · exact ⟨2,e.symm⟩
    · rcases coverB w m with e|e|e
      · exact ⟨3,e.symm⟩
      · exact ⟨4,e.symm⟩
      · exact ⟨5,e.symm⟩
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨onto,by simp [order]⟩)
  have cut (u w : W) (hu : u∈A) (hw : w∈B) : u≠w := fun eq => disjoint_left.mp dis hu (eq ▸ hw)
  have root (u : W) : H.Adj v u ↔ u=a ∨ u=b := by rw [←H.mem_neighborFinset,nb,mem_insert,mem_singleton]
  refine ⟨e,?_⟩
  intro i j
  change H.Adj (f i) (f j) ↔ PairWords15.edge i j=true
  fin_cases i <;> fin_cases j
  · exact iff_of_false (H.irrefl) (by decide)
  · exact iff_of_false (ia x hx y hy) (by decide)
  · exact iff_of_false (ia x hx a ha) (by decide)
  · exact iff_of_true (((cross x hx z hz).mpr (fun h => xa (congrArg Prod.fst h)))) (by decide)
  · exact iff_of_true (((cross x hx t ht).mpr (fun h => xa (congrArg Prod.fst h)))) (by decide)
  · exact iff_of_true (((cross x hx b hb).mpr (fun h => xa (congrArg Prod.fst h)))) (by decide)
  · exact iff_of_false (fun h => ((root x).mp h.symm).elim xa (cut x b hx hb)) (by decide)
  · exact iff_of_false (ia y hy x hx) (by decide)
  · exact iff_of_false (H.irrefl) (by decide)
  · exact iff_of_false (ia y hy a ha) (by decide)
  · exact iff_of_true (((cross y hy z hz).mpr (fun h => ya (congrArg Prod.fst h)))) (by decide)
  · exact iff_of_true (((cross y hy t ht).mpr (fun h => ya (congrArg Prod.fst h)))) (by decide)
  · exact iff_of_true (((cross y hy b hb).mpr (fun h => ya (congrArg Prod.fst h)))) (by decide)
  · exact iff_of_false (fun h => ((root y).mp h.symm).elim ya (cut y b hy hb)) (by decide)
  · exact iff_of_false (ia a ha x hx) (by decide)
  · exact iff_of_false (ia a ha y hy) (by decide)
  · exact iff_of_false (H.irrefl) (by decide)
  · exact iff_of_true (((cross a ha z hz).mpr (fun h => zb (congrArg Prod.snd h)))) (by decide)
  · exact iff_of_true (((cross a ha t ht).mpr (fun h => tb (congrArg Prod.snd h)))) (by decide)
  · exact iff_of_false (fun h => (cross a ha b hb).mp h rfl) (by decide)
  · exact iff_of_true (((root a).mpr (.inl rfl)).symm) (by decide)
  · exact iff_of_true (((cross x hx z hz).mpr (fun h => xa (congrArg Prod.fst h))).symm) (by decide)
  · exact iff_of_true (((cross y hy z hz).mpr (fun h => ya (congrArg Prod.fst h))).symm) (by decide)
  · exact iff_of_true (((cross a ha z hz).mpr (fun h => zb (congrArg Prod.snd h))).symm) (by decide)
  · exact iff_of_false (H.irrefl) (by decide)
  · exact iff_of_false (ib z hz t ht) (by decide)
  · exact iff_of_false (ib z hz b hb) (by decide)
  · exact iff_of_false (fun h => ((root z).mp h.symm).elim (cut a z ha hz).symm zb) (by decide)
  · exact iff_of_true (((cross x hx t ht).mpr (fun h => xa (congrArg Prod.fst h))).symm) (by decide)
  · exact iff_of_true (((cross y hy t ht).mpr (fun h => ya (congrArg Prod.fst h))).symm) (by decide)
  · exact iff_of_true (((cross a ha t ht).mpr (fun h => tb (congrArg Prod.snd h))).symm) (by decide)
  · exact iff_of_false (ib t ht z hz) (by decide)
  · exact iff_of_false (H.irrefl) (by decide)
  · exact iff_of_false (ib t ht b hb) (by decide)
  · exact iff_of_false (fun h => ((root t).mp h.symm).elim (cut a t ha ht).symm tb) (by decide)
  · exact iff_of_true (((cross x hx b hb).mpr (fun h => xa (congrArg Prod.fst h))).symm) (by decide)
  · exact iff_of_true (((cross y hy b hb).mpr (fun h => ya (congrArg Prod.fst h))).symm) (by decide)
  · exact iff_of_false (fun h => (cross a ha b hb).mp h.symm rfl) (by decide)
  · exact iff_of_false (ib b hb z hz) (by decide)
  · exact iff_of_false (ib b hb t ht) (by decide)
  · exact iff_of_false (H.irrefl) (by decide)
  · exact iff_of_true (((root b).mpr (.inr rfl)).symm) (by decide)
  · exact iff_of_false (fun h => ((root x).mp h).elim xa (cut x b hx hb)) (by decide)
  · exact iff_of_false (fun h => ((root y).mp h).elim ya (cut y b hy hb)) (by decide)
  · exact iff_of_true (((root a).mpr (.inl rfl))) (by decide)
  · exact iff_of_false (fun h => ((root z).mp h).elim (cut a z ha hz).symm zb) (by decide)
  · exact iff_of_false (fun h => ((root t).mp h).elim (cut a t ha ht).symm tb) (by decide)
  · exact iff_of_true (((root b).mpr (.inr rfl))) (by decide)
  · exact iff_of_false (H.irrefl) (by decide)
#print axioms label
end Erdos23AdjacentNine.NamedPairCore15
