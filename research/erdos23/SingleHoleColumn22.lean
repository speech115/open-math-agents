import AnchorDegrees22

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SingleHoleColumn22
open TwentyThreeShores85 (Shores)
open TripleExteriorFrame85 (Frame exterior)
open ExteriorRowMove85 (fiber)
open TwinRegion85 (twins)
open FiveTotals16 (edgesOn)
open private mask Independent neighbor_independent from AdjacentNine
open private N symN from Deficit85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- If the unmarked column b misses exactly one crossing edge, a row
through b is pure Y or consists of its unique missing endpoint p and all
Y vertices nonadjacent to p. -/
theorem two_rows {A B X Y : Finset V} {z s b p} (tri : G.CliqueFree 3)
    (L : Shores G B X Y z) (dom : SingleContact23.Dominates G A B)
    (px : p∈X) (anchor : mask G B s=X)
    (other : Y\mask G Y z={b,s}) (only : (X.filter fun i => ¬G.Adj i b)={p})
    {w} (wa : w∈A) (bw : b∈mask G B w) (large : 4≤(mask G B w).card) :
    mask G B w=Y ∨ mask G B w=insert p (Y.filter fun y => ¬G.Adj p y) := by
  classical
  let S := mask G B w
  have ind : Independent G S := fun i hi j hj => neighbor_independent G tri w i j (mem_inter.mp hi).1 (mem_inter.mp hj).1
  have max := ContactLedger22.maximal_row G dom wa
  have yb : Y⊆B := L.cover ▸ subset_trans subset_union_right subset_union_left
  have xb : X⊆B := L.cover ▸ subset_trans subset_union_left subset_union_left
  have atp {i} (hi : i∈S) (ix : i∈X) : i=p := mem_singleton.mp
    (only ▸ (mem_filter.mpr ⟨ix,ind i hi b bw⟩ : i∈X.filter fun j => ¬G.Adj j b))
  have loc {i} (hi : i∈S) : (i∈X ∨ i∈Y) ∨ i=z := by
    have ib : i∈B := (mem_inter.mp hi).2
    simpa only [←L.cover,mem_union,mem_singleton] using ib
  have ps : G.Adj s p := (G.mem_neighborFinset _ _).mp (mem_inter.mp (anchor.symm ▸ px : p∈mask G B s)).1
  have noZ : z∉S := by
    intro zs
    have loc' {i} (hi : i∈S) : i=p ∨ i=b ∨ i=s ∨ i=z := by
      rcases loc hi with ⟨ix|iy⟩|iz
      · exact Or.inl (atp hi ix)
      · have k : i∈Y\mask G Y z := mem_sdiff.mpr ⟨iy,fun m => ind z zs i hi ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)⟩
        rw [other,mem_insert,mem_singleton] at k
        tauto
      · tauto
    have small {x y v : V} (inc : S⊆{x,y,v}) : False := by
      have n := card_le_card inc
      have n1 := card_insert_le x ({y,v} : Finset V)
      have n2 := card_insert_le y ({v} : Finset V)
      rw [card_singleton] at n2
      change 4≤S.card at large
      omega
    by_cases pm : p∈S
    · have sm : s∉S := fun h => ind s h p pm ps
      apply small (x:=p) (y:=b) (v:=z)
      intro i h
      have d := loc' h
      have ne : i≠s := fun e => sm (e ▸ h)
      simp only [mem_insert,mem_singleton]; tauto
    · apply small (x:=b) (y:=s) (v:=z)
      intro i h
      have d := loc' h
      have ne : i≠p := fun e => pm (e ▸ h)
      simp only [mem_insert,mem_singleton]; tauto
  have cover {i} (hi : i∈S) : i∈X ∨ i∈Y := (loc hi).resolve_right (fun e => noZ (e ▸ hi))
  by_cases pm : p∈S
  · right
    apply max _ (insert_subset (xb px) (subset_trans (filter_subset ..) yb))
    · intro i hi j hj e
      rcases mem_insert.mp hi with rfl|h <;> rcases mem_insert.mp hj with rfl|k
      · exact G.loopless.irrefl _ e
      · exact (mem_filter.mp k).2 e
      · exact (mem_filter.mp h).2 e.symm
      · exact L.iy i (mem_filter.mp h).1 j (mem_filter.mp k).1 e
    · intro i h
      rcases cover h with ix|iy
      · exact mem_insert.mpr (Or.inl (atp h ix))
      · exact mem_insert_of_mem (mem_filter.mpr ⟨iy,ind p pm i h⟩)
  · exact Or.inl (max Y yb L.iy (fun i hi => (cover hi).resolve_left (fun ix => pm (atp hi ix ▸ hi))))

/-- Three common neighbours with the same nonpure row form a second
degree-eight twin class. Every twin also sees a and b, which prevents
this class from extending outside those three vertices. -/
theorem second_triple (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G) (a : V)
    (F : Frame G (N G a) (exterior G a)) (cap : ∀ x,G.degree x≤8) (mass : edgesOn G (exterior G a)=22)
    {Y : Finset V} {b} (by' : b∈Y)
    (four : (mask G (N G a) b).card=4) (one : (fiber G (N G a) (exterior G a) Y).card=1)
    (I : Finset V) (classify : ∀ w∈mask G (N G a) b,mask G (exterior G a) w=Y ∨ mask G (exterior G a) w=I) :
    ∃ w,N G a≠N G w ∧ G.degree w=8 ∧ (twins G w).card=3 := by
  classical
  let A := N G a
  let B := exterior G a
  let M := mask G A b
  let R := fiber G A B Y
  let E := M\R
  have inc : R⊆M := by
    intro w h
    obtain ⟨wa,row⟩ := mem_filter.mp h
    exact mem_inter.mpr ⟨symN G (mem_inter.mp (row.symm ▸ by' : b∈mask G B w)).1,wa⟩
  have ec : E.card=3 := by
    rw [show E=M\R from rfl,card_sdiff_of_subset inc]
    change (mask G (N G a) b).card-(fiber G (N G a) (exterior G a) Y).card=3
    omega
  obtain ⟨w,wm⟩ := card_pos.mp (show 0<E.card by omega)
  have wa := (mem_inter.mp (mem_sdiff.mp wm).1).2
  have erow {j} (je : j∈E) : mask G B j=I := (classify j (mem_sdiff.mp je).1).resolve_left
    (fun h => (mem_sdiff.mp je).2 (mem_filter.mpr ⟨(mem_inter.mp (mem_sdiff.mp je).1).2,h⟩))
  have eq : twins G w=E := by
    ext j
    constructor
    · intro h
      have same := (mem_filter.mp h).2
      have ja : j∈A := symN G (same.symm ▸ symN G wa : a∈N G j)
      have jb : j∈N G b := symN G (same.symm ▸ symN G (mem_inter.mp (mem_sdiff.mp wm).1).1 : b∈N G j)
      have jr : mask G B j=mask G B w := congrArg (fun T : Finset V => T∩B) same
      exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨jb,ja⟩,fun m => (mem_sdiff.mp wm).2 (mem_filter.mpr ⟨wa,jr.symm.trans (mem_filter.mp m).2⟩)⟩
    · intro h
      have ja := (mem_inter.mp (mem_sdiff.mp h).1).2
      apply mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [ExteriorTypes85.common_row G sat.prop ja,ExteriorTypes85.common_row G sat.prop wa]
      exact congrArg _ ((erow h).trans (erow wm).symm)
  have full : G.degree w=8 := by
    by_contra ne
    have low : E⊆A.filter fun x => G.degree x<8 := by
      intro j h
      have ja := (mem_inter.mp (mem_sdiff.mp h).1).2
      have same := (mem_filter.mp (eq.symm ▸ h : j∈twins G w)).2
      have n := congrArg Finset.card same
      simp only [N,card_neighborFinset_eq_degree] at n
      exact mem_filter.mpr ⟨ja,by have := cap w; omega⟩
    have bound := (card_le_card low).trans (ContactLedger22.rows G F cap mass).1
    omega
  have diff : N G a≠N G w := fun same => G.loopless.irrefl w ((G.mem_neighborFinset _ _).mp (same ▸ wa : w∈N G w))
  exact ⟨w,diff,full,eq ▸ ec⟩

#print axioms two_rows
#print axioms second_triple
end Erdos23AdjacentNine.SingleHoleColumn22
