import ThinFour22

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FourColumnCut22
open FiveTotals16 (edgesOn)
open TripleExteriorFrame85 (Frame)
open TwentyThreeShores85 (Shores swap)
open private mask Independent neighbor_independent from AdjacentNine
open private N symN from Deficit85
open private holes from DenseNeighborhoodCut
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- If x misses four Y vertices, the cut moving X without x costs at
most seventeen edges. A marked x needs one unit of degree deficit among
the four moved vertices. The two missing pairs off x force that deficit. -/
theorem cut {A B X Y : Finset V} {z t x} (tri : G.CliqueFree 3)
    (F : Frame G A B) (L : Shores G B X Y z) (cap : ∀ x,G.degree x≤8)
    (dom : SingleContact23.Dominates G A B) (mass : edgesOn G B=22)
    (tx : t∈X) (anchor : mask G B t=Y) (u : (mask G X z).card=1) (v : (mask G Y z).card=2)
    (low : ∀ w∈A,G.degree w<8 → mask G B w=ContactLedger22.withZ G Y z)
    (six : (holes G X Y).card=6) (xx : x∈X)
    (thin : (Y.filter fun j => G.Adj j x).card≤1) : ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  obtain ⟨c,cost⟩ := ThinFour22.erase_cost G F L xx mass
  have row := AnchorDegrees22.row G (swap G L) xx
  have hi := sum_le_sum (s:=X.erase x) (fun j _ => cap j)
  rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem xx,L.xs] at hi
  rw [v,row] at cost
  by_cases marked : G.Adj x z
  swap
  · rw [if_neg marked,union_empty] at cost
    exact ⟨c,by omega⟩
  rw [if_pos marked] at cost
  have n := card_union_le (Y.filter fun j => G.Adj j x) ({z} : Finset V)
  rw [card_singleton] at n
  have xb : X⊆B := L.cover ▸ subset_trans subset_union_left subset_union_left
  have only : mask G X z={x} := by
    symm
    apply eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr marked.symm,xx⟩))
    rw [card_singleton]; exact u.le
  let D := (holes G X Y).filter fun e => e.1≠x
  let H := (holes G X Y).filter fun e => e.1=x
  let Q := Y.filter fun j => ¬G.Adj j x
  have col : H={x} ×ˢ Q := by
    ext ⟨i,j⟩
    simp only [H,Q,holes,mem_filter,mem_product,mem_singleton]
    constructor
    · rintro ⟨⟨⟨_,jy⟩,ne⟩,rfl⟩
      exact ⟨rfl,jy,fun e => ne e.symm⟩
    · rintro ⟨rfl,jy,no⟩
      exact ⟨⟨⟨xx,jy⟩,fun e => no e.symm⟩,rfl⟩
  have parts := card_filter_add_card_filter_not (s:=holes G X Y) (p:=fun e => e.1=x)
  change H.card+D.card=_ at parts
  rw [col,card_product,card_singleton,one_mul,six] at parts
  have qsize := card_filter_add_card_filter_not (s:=Y) (p:=fun j => G.Adj j x)
  change _+Q.card=Y.card at qsize
  rw [L.ys] at qsize
  have few : D.card≤2 := by omega
  obtain ⟨⟨r,y⟩,rm⟩ := card_pos.mp (show 0<D.card by omega)
  obtain ⟨hm,rx⟩ := mem_filter.mp rm
  obtain ⟨both,rny⟩ := mem_filter.mp hm
  obtain ⟨ri,yy⟩ := mem_product.mp both
  have rr : r∈X.erase x := mem_erase.mpr ⟨rx,ri⟩
  have rz : ¬G.Adj r z := fun e => rx (mem_singleton.mp (only ▸ (mem_inter.mpr
    ⟨(G.mem_neighborFinset _ _).mpr e.symm,ri⟩ : r∈mask G X z)))
  have dy := AnchorDegrees22.row G (swap G L) ri
  rw [if_neg rz,union_empty] at dy
  have nc := card_le_card (show (Y.filter fun j => G.Adj j r)⊆Y.erase y by
    intro j h
    exact mem_erase.mpr ⟨fun e => rny ((e ▸ (mem_filter.mp h).2 : G.Adj y r).symm),(mem_filter.mp h).1⟩)
  rw [card_erase_of_mem yy,L.ys] at nc
  have sub : mask G A r⊆mask G A t := by
    intro w wm
    have wa := (mem_inter.mp wm).2
    let S := mask G B w
    have rs : r∈S := mem_inter.mpr ⟨symN G (mem_inter.mp wm).1,xb ri⟩
    have dw : G.degree w=8 := by
      by_contra no
      have eq := low w wa (by have := cap w; omega)
      have a : r=z ∨ r∈Y\mask G Y z := mem_insert.mp (eq ▸ rs : r∈ContactLedger22.withZ G Y z)
      rcases a with rfl|ry
      · exact L.out (mem_union_left _ ri)
      · exact Finset.disjoint_left.mp L.sep ri (mem_sdiff.mp ry).1
    have d := F.degreeA w wa
    have sc : S.card=5 := by change (mask G B w).card=5; omega
    have dis := ThinFour22.no_mixed G L marked.symm few inter_subset_right
      (fun i im j jm => neighbor_independent G tri w i j (mem_inter.mp im).1 (mem_inter.mp jm).1) sc
      (show (S∩X.erase x).Nonempty from ⟨r,mem_inter.mpr ⟨rs,rr⟩⟩)
    refine mem_inter.mpr ⟨?_,wa⟩
    by_contra k
    obtain ⟨j,js,tj⟩ := dom w wa t (xb tx) (fun e => k ((G.mem_neighborFinset _ _).mpr e.symm))
    have jy : j∈Y := anchor ▸ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr tj,(mem_inter.mp js).2⟩ : j∈mask G B t)
    exact Finset.disjoint_left.mp dis js jy
  have da := F.degreeB t (xb tx)
  rw [anchor,L.ys] at da
  have dr := F.degreeB r (xb ri)
  rw [dy] at dr
  change G.degree r=(mask G A r).card+(Y.filter fun j => G.Adj j r).card at dr
  have cmp := card_le_card sub
  have ct := cap t
  have below : G.degree r≤7 := by omega
  have rest := sum_erase_add (X.erase x) (fun j => G.degree j) rr
  have h := sum_le_sum (s:=(X.erase x).erase r) (fun j _ => cap j)
  rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem rr,card_erase_of_mem xx,L.xs] at h
  exact ⟨c,by omega⟩

#print axioms cut
end Erdos23AdjacentNine.FourColumnCut22
