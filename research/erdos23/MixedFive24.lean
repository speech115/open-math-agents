import OneContactGate85

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.MixedFive24
open BalancedHoles85 (Layout extra)
open TripleExteriorFrame85 (Frame)
open FiveTotals16 (edgesOn)
open private mask Independent from AdjacentNine
open private holes attachment_holes from DenseNeighborhoodCut
open private DenseExterior85.zero from DenseExterior85
open private crosses from SixBipartition16
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- A five-set meeting both shores needs all four absent crossing pairs.
If z has two contacts on X and one on Y, the four pairs share the Y endpoint. -/
theorem column (tri : G.CliqueFree 3) {B X Y : Finset V} {z : V} (L : Layout G B X Y z)
    (u : (mask G X z).card=2) (v : (mask G Y z).card=1)
    (S : Finset V) (sb : S⊆B) (ind : Independent G S) (five : S.card=5)
    (px : (S∩X).Nonempty) (qy : (S∩Y).Nonempty) :
    ∀ y∈Y\mask G Y z,∀ x∈X,G.Adj x y := by
  classical
  let P := S∩X
  let Q := S∩Y
  let U := mask G X z
  let W := mask G Y z
  let H := holes G X Y
  let D := extra G X Y z
  have a : 0<P.card := card_pos.mpr px
  have b : 0<Q.card := card_pos.mpr qy
  have totals := L.count
  rw [u,v] at totals
  have dc : D.card=2 := by change D.card+2*1=1+2+1 at totals; omega
  have rect : U ×ˢ W⊆H := attachment_holes G tri X Y z
  have hcard := card_sdiff_of_subset rect
  change D.card=H.card-(U ×ˢ W).card at hcard
  rw [card_product,show U.card=2 from u,show W.card=1 from v] at hcard
  have hc : H.card=4 := by omega
  have cross : P ×ˢ Q⊆H := by
    rintro ⟨x,y⟩ m
    obtain ⟨p,q⟩ := mem_product.mp m
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_inter.mp p).2,(mem_inter.mp q).2⟩,
      ind x (mem_inter.mp p).1 y (mem_inter.mp q).1⟩
  have loc := congrArg (fun R : Finset V => S∩R) L.cover
  simp only [inter_union_distrib_left,inter_eq_left.mpr sb] at loc
  change (P∪Q)∪(S∩{z})=S at loc
  have size := card_union_le (P∪Q) (S∩{z})
  rw [loc,five,card_union_of_disjoint (show Disjoint P Q from L.dis.mono inter_subset_right inter_subset_right)] at size
  have minProd (p q : ℕ) (pp : 0<p) (qq : 0<q) : p+q≤p*q+1 := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pp)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt qq)
    nlinarith
  have prod := minProd _ _ a b
  by_cases zs : z∈S
  · have z1 : S∩{z}={z} := inter_eq_right.mpr (singleton_subset_iff.mpr zs)
    rw [z1,card_singleton] at size
    have sub : P ×ˢ Q⊆D := by
      rintro ⟨x,y⟩ m
      have p := (mem_product.mp m).1
      exact mem_sdiff.mpr ⟨cross m,fun j => ind z zs x (mem_inter.mp p).1
        ((G.mem_neighborFinset _ _).mp (mem_inter.mp (mem_product.mp j).1).1)⟩
    have c := card_le_card sub
    rw [card_product,dc] at c; omega
  · have z0 : S∩{z}=∅ := by ext x; simp only [mem_inter,mem_singleton,notMem_empty,iff_false]; rintro ⟨xs,rfl⟩; exact zs xs
    rw [z0,card_empty] at size
    have eq : P ×ˢ Q=H := eq_of_subset_of_card_le cross (by rw [card_product,hc]; omega)
    have inside : U ×ˢ W⊆P ×ˢ Q := eq.symm ▸ rect
    have up : U⊆P := by
      obtain ⟨y,ym⟩ := card_pos.mp (show 0<W.card by change 0<(mask G Y z).card; omega)
      exact fun x xm => (mem_product.mp (inside (mem_product.mpr ⟨xm,ym⟩ : (x,y)∈U ×ˢ W))).1
    have wq : W⊆Q := by
      obtain ⟨x,xm⟩ := card_pos.mp (show 0<U.card by change 0<(mask G X z).card; omega)
      exact fun y ym => (mem_product.mp (inside (mem_product.mpr ⟨xm,ym⟩ : (x,y)∈U ×ˢ W))).2
    have cp := card_le_card up
    have n := congrArg Finset.card eq
    rw [card_product,hc] at n
    have p2 : 2≤P.card := u ▸ cp
    have sum : P.card+Q.card≤5 := by
      rw [z0,union_empty] at loc
      rw [←card_union_of_disjoint (show Disjoint P Q from L.dis.mono inter_subset_right inter_subset_right),loc,five]
    have small : Q.card=1 := by
      by_contra! no
      have qa : 2≤Q.card := by omega
      have p' := Nat.mul_le_mul_left P.card qa
      have q' := Nat.mul_le_mul_right Q.card p2
      omega
    have same : W=Q := eq_of_subset_of_card_le wq (by rw [small]; exact v.ge)
    intro y hy x hx
    by_contra no
    have h : (x,y)∈H := mem_filter.mpr ⟨mem_product.mpr ⟨hx,(mem_sdiff.mp hy).1⟩,no⟩
    have wy : y∈W := same.symm ▸ (mem_product.mp (eq.symm ▸ h : (x,y)∈P ×ˢ Q)).2
    exact (mem_sdiff.mp hy).2 wy

/-- Four independent exterior vertices each seeing at least five exterior
vertices yield a sixteen-edge cut at m=24. -/
theorem four_high {A B : Finset V} (F : Frame G A B) (cap : ∀ x,G.degree x≤8)
    (mass : edgesOn G B=24) (P : Finset V) (sub : P⊆B) (pc : P.card=4)
    (ind : Independent G P) (high : ∀ x∈P,5≤(mask G B x).card) :
    ∃ c : V → Bool,lossOn G univ c≤32 := by
  classical
  let Q := B\P
  have cov : P∪Q=B := union_sdiff_of_subset sub
  have dis : Disjoint P Q := disjoint_sdiff_self_right
  have e := PairTransversal15.edge_union G Q P dis.symm
  rw [union_comm Q P,cov,mass,DenseExterior85.zero G P ind] at e
  have deg (x) (hx : x∈P) : 5≤(mask G Q x).card := (cov ▸ crosses G P Q ind x hx) ▸ high x hx
  have lo := sum_le_sum deg
  rw [sum_const,Nat.nsmul_eq_mul,pc] at lo
  have cost := TripleExteriorFrame85.shore G F cap P sub ind
  rw [mass,pc] at cost
  change _≤16*4+4*edgesOn G Q at cost
  exact ⟨fun x => decide (x∈A∪P),by omega⟩

#print axioms column
#print axioms four_high
end Erdos23AdjacentNine.MixedFive24
