import TriplePairRange14

/-! A dense triangle-free seven-vertex set has a cut carrying eight
edges. The nine-edge case uses the previously verified eleven matrices. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SevenVertexCut14
open FiveTotals16 (edgesOn)
open NineOrbitCheck15 (word adjacent)
open NineOrbitData15 (Label)
open private mask Independent independent_zero neighbor_independent FiveHighParts.induced_volume from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem table (k : Fin 11) : ∃ q : Finset Label,
    8≤∑ i∈q,((univ\q).filter fun j => adjacent (word 7 k) i j).card := by
  fin_cases k <;> decide +kernel

private theorem nine (D : Finset V) (dc : D.card=7) (tri : G.CliqueFree 3) (m : edgesOn G D=9) :
    ∃ T⊆D,8≤∑ x∈T,(mask G (D\T) x).card := by
  classical
  obtain ⟨k,f,cover,rel⟩ := NineOrbit15.classify G D dc m tri
  obtain ⟨q,score⟩ := table k
  let T := q.map f
  have inD (i : Label) : f i∈D := cover ▸ mem_map_of_mem f (mem_univ i)
  have sub : T⊆D := fun _ m => by obtain ⟨i,_,rfl⟩ := mem_map.mp m; exact inD i
  let b := adjacent (word 7 k)
  have cardrow (i : Label) : (((univ\q).filter (fun j => b i j)).map f)=mask G (D\T) (f i) := by
    ext v
    constructor
    · intro m
      obtain ⟨j,jm,rfl⟩ := mem_map.mp m
      obtain ⟨h,bj⟩ := mem_filter.mp jm
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((rel i j).mpr bj),mem_sdiff.mpr ⟨inD j,fun m => (mem_sdiff.mp h).2 (mem_map.mp m |>.elim fun z ⟨zq,eq⟩ => f.injective eq ▸ zq)⟩⟩
    · intro m
      obtain ⟨eq,dm⟩ := mem_inter.mp m
      obtain ⟨vd,vt⟩ := mem_sdiff.mp dm
      obtain ⟨j,_,rfl⟩ := mem_map.mp (cover.symm ▸ vd)
      exact mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,fun jq => vt (mem_map_of_mem f jq)⟩,(rel i j).mp ((G.mem_neighborFinset _ _).mp eq)⟩,rfl⟩
  have cut : (∑ i∈q,((univ\q).filter fun j => b i j).card)=∑ x∈T,(mask G (D\T) x).card := by
    rw [show T=q.map f from rfl,sum_map]
    exact sum_congr rfl fun i _ => (card_map ..).symm.trans (congrArg card (cardrow i))
  exact ⟨T,sub,cut ▸ score⟩

theorem eight_crossing (D : Finset V) (dc : D.card=7) (tri : G.CliqueFree 3) (dense : 9≤edgesOn G D) :
    ∃ T⊆D,8≤∑ x∈T,(mask G (D\T) x).card := by
  classical
  by_cases eq : edgesOn G D=9
  · exact nine G D dc tri eq
  have vol (S : Finset V) : (∑ x∈S,(mask G S x).card)=2*edgesOn G S := FiveHighParts.induced_volume G S
  obtain ⟨v,vm,deg⟩ : ∃ v∈D,3≤(mask G D v).card := by
    by_contra! no
    have h := sum_le_sum (s:=D) (fun x xm => (show (mask G D x).card≤2 by have := no x xm; omega))
    rw [vol,sum_const,Nat.nsmul_eq_mul,dc] at h; omega
  let T := mask G D v
  let C := D\T
  have ts : T⊆D := inter_subset_right
  have cc : C.card≤4 := by rw [show C=D\T from rfl,card_sdiff_of_subset ts,dc]; change 3≤T.card at deg; omega
  have vc : v∈C := mem_sdiff.mpr ⟨vm,fun h => G.irrefl ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1)⟩
  let F := C.erase v
  have small : F.card≤3 := by rw [show F=C.erase v from rfl,card_erase_of_mem vc]; omega
  have mantel := (show (G.induce (F : Set V)).CliqueFree (2+1) from (G.cliqueFree_induce_iff _ _).mpr tri.cliqueFreeOn).card_edgeFinset_le
  rw [show Fintype.card (F : Set V)=F.card from Fintype.card_coe F] at mantel
  have fe : edgesOn G F≤2 := by
    rcases (show F.card=0 ∨ F.card=1 ∨ F.card=2 ∨ F.card=3 by omega) with h|h|h|h <;>
      rw [h] at mantel <;> exact mantel.trans (by decide)
  have no : mask G F v=∅ := eq_empty_iff_forall_notMem.mpr fun y ym => by
    obtain ⟨vy,yf⟩ := mem_inter.mp ym
    obtain ⟨yd,miss⟩ := mem_sdiff.mp (mem_of_mem_erase yf)
    exact miss (mem_inter.mpr ⟨vy,yd⟩)
  have one : edgesOn G {v}=0 := by
    have z := independent_zero G {v} (fun i hi j hj => by rw [mem_singleton.mp hi,mem_singleton.mp hj]; exact G.irrefl)
    rw [vol] at z; omega
  have cev := PairTransversal15.edge_union G F {v} (disjoint_singleton_right.mpr (notMem_erase _ _))
  rw [show F∪{v}=C by rw [union_singleton,show F=C.erase v from rfl,insert_erase vc],sum_singleton,no,card_empty,one] at cev
  have zero := independent_zero G T (fun x xm y ym => neighbor_independent G tri v x y (mem_inter.mp xm).1 (mem_inter.mp ym).1)
  rw [vol] at zero
  have split := PairTransversal15.edge_union G C T sdiff_disjoint
  rw [show C∪T=D from sdiff_union_of_subset ts] at split
  exact ⟨T,ts,by change 8≤∑ x∈T,(mask G C x).card; omega⟩

#print axioms eight_crossing
end Erdos23AdjacentNine.SevenVertexCut14
