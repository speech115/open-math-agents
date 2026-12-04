import FullRowDiversity22

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.TwinLeafRows22
open private mask Independent from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- An independent five-set supported on X and the four outer vertices
can use at most one of the three outer vertices other than the hub.
Every X-vertex has two outer neighbours, and only two can see the hub. -/
theorem sparse {X O L S : Finset V} {h : V} (dis : Disjoint X O)
    (hm : h∈O) (lc : L=O.erase h) (oc : O.card=4)
    (toO : ∀ x∈X,(mask G O x).card=2) (hx : (mask G X h).card=2)
    (hl : (mask G L h).card=2) (sub : S⊆X∪O) (five : S.card=5) (ind : Independent G S) :
    (S∩L).card≤1 := by
  classical
  by_contra! large
  let Q := S∩O
  let K := S∩X
  have lc3 : L.card=3 := by rw [lc,card_erase_of_mem hm,oc]
  have away : h∉S := by
    intro hs
    have a : S∩L⊆L\mask G L h := fun i z => mem_sdiff.mpr ⟨(mem_inter.mp z).2,fun edge =>
      ind h hs i (mem_inter.mp z).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp edge).1)⟩
    have n := card_le_card a
    rw [card_sdiff_of_subset (show mask G L h⊆L from inter_subset_right),lc3,hl] at n; omega
  have qeq : Q=S∩L := by
    ext x
    simp only [Q,lc,mem_inter,mem_erase]
    exact ⟨fun z => ⟨z.1,fun eq => away (eq ▸ z.1),z.2⟩,fun z => ⟨z.1,z.2.2⟩⟩
  have qn : 2≤Q.card := qeq ▸ large
  have hiq : Q.card≤3 := by rw [qeq]; exact (card_le_card inter_subset_right).trans lc3.le
  have all : K∪Q=S := (inter_union_distrib_left ..).symm.trans (inter_eq_left.mpr sub)
  have n := card_union_of_disjoint (show Disjoint K Q from dis.mono inter_subset_right inter_subset_right)
  rw [all,five] at n
  have slots (x) (xm : x∈K) : mask G O x⊆O\Q := fun i im => mem_sdiff.mpr ⟨(mem_inter.mp im).2,
    fun iq => ind x (mem_inter.mp xm).1 i (mem_inter.mp iq).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp im).1)⟩
  have avail : (O\Q).card=4-Q.card := by rw [card_sdiff_of_subset inter_subset_right,oc]
  obtain ⟨x,xm⟩ := card_pos.mp (show 0<K.card by omega)
  have lower := card_le_card (slots x xm)
  rw [toO x (mem_inter.mp xm).2,avail] at lower
  have q2 : Q.card=2 := by omega
  have allSee : K⊆mask G X h := by
    intro i im
    have eq := eq_of_subset_of_card_le (slots i im) (show (O\Q).card≤(mask G O i).card by
      rw [avail,q2,toO i (mem_inter.mp im).2])
    have seen : h∈mask G O i := eq.symm ▸ mem_sdiff.mpr ⟨hm,fun z => away (mem_inter.mp z).1⟩
    exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (((G.mem_neighborFinset _ _).mp (mem_inter.mp seen).1).symm),(mem_inter.mp im).2⟩
  have too := card_le_card allSee
  rw [hx] at too; omega

#print axioms sparse
end Erdos23AdjacentNine.TwinLeafRows22
