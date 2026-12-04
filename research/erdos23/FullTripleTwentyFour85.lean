import MixedFive24

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FullTripleTwentyFour85
open TripleExteriorFrame85 (Frame exterior)
open BalancedHoles85 (Layout extra)
open TwinRegion85 (twins)
open FiveTotals16 (edgesOn)
open private mask Independent neighbor_independent from AdjacentNine
open private holes from DenseNeighborhoodCut
open private N from Deficit85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem swap {B X Y : Finset V} {z : V} (L : Layout G B X Y z) : Layout G B Y X z := by
  classical
  have eq : (extra G X Y z).image Prod.swap=extra G Y X z := by
    ext ⟨x,y⟩
    have sw : (x,y)∈(extra G X Y z).image Prod.swap ↔ (y,x)∈extra G X Y z := by
      constructor
      · intro h; obtain ⟨⟨p,q⟩,m,e⟩ := mem_image.mp h; cases e; exact m
      · intro h; exact mem_image.mpr ⟨(y,x),h,rfl⟩
    rw [sw]
    simp only [extra,holes,mem_sdiff,mem_filter,mem_product,G.adj_comm y x]
    tauto
  have c := congrArg Finset.card eq
  rw [card_image_of_injective _ Prod.swap_injective] at c
  refine ⟨L.right_size,L.left_size,L.dis.symm,by rw [union_comm]; exact L.out,
    by rw [union_comm Y X]; exact L.cover,L.iy,L.ix,L.vy,L.ux,L.vylt,L.uxlt,?_⟩
  rw [←c,Nat.mul_comm]; have := L.count; omega

/-- The one-contact case. When both sides have one contact the omitted
vertex has degree five. Otherwise a mixed independent five-set forces a
column of missing pairs, giving four independent high exterior vertices. -/
private theorem one_side (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (many : 14≤(univ.image (N G)).card) (a : V) (F : Frame G (N G a) (exterior G a))
    (ex : edgesOn G (exterior G a)=24) {s t z : V} (st : G.Adj s t) (sm : s∈exterior G a) (tm : t∈exterior G a)
    (L : Layout G (exterior G a) (mask G (exterior G a) s) (mask G (exterior G a) t) z)
    (one : (mask G (mask G (exterior G a) t) z).card=1)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) : False := by
  classical
  let A := N G a
  let B := exterior G a
  let X := mask G B s
  let Y := mask G B t
  let U := mask G X z
  let W := mask G Y z
  have L' : Layout G B X Y z := L
  have col : W.card=1 := one
  have tx : t∈X := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr st,tm⟩
  have gate := OneContactGate85.gate G sat a cap F ex L tx rfl one bad
  obtain ⟨_,rows,upper⟩ := gate
  change U.card≤2 at upper
  by_cases u1 : U.card=1
  · have hx := (BalancedObstruction85.full_shore G F L cap ex one bad).1
    have hy := (BalancedObstruction85.full_shore G F (swap G L) cap ex u1 bad).1
    have bound := F.sumB
    change (∑ x∈B,G.degree x)=61+edgesOn G (exterior G a) at bound
    rw [ex,←L'.cover,sum_union (disjoint_singleton_right.mpr L'.out),sum_singleton,sum_union L'.dis,
      sum_congr (s₁:=X) rfl hx,sum_congr (s₁:=Y) rfl hy,sum_const,sum_const,Nat.nsmul_eq_mul,
      Nat.nsmul_eq_mul,L'.left_size,L'.right_size] at bound
    exact bad (FourteenCut85.degree_five_cut_85 G sat order mass cap many (p:=z) (by omega))
  have up : U.card=2 := by have p : 1≤U.card := L.ux; omega
  have sA : (mask G A s).card≤3 := by
    have h := F.degreeB s sm
    change G.degree s=(mask G A s).card+X.card at h
    have p := L'.left_size; have := cap s; omega
  have full : ∃ w∈A,G.degree w=8 ∧ ¬G.Adj s w := by
    by_contra! no
    have b := sum_le_sum (s:=A) (fun w hw =>
      show G.degree w≤7+(if G.Adj s w then 1 else 0) by
        have cw := cap w
        by_cases sw : G.Adj s w
        · simpa only [if_pos sw] using cw
        · have ne : G.degree w≠8 := fun e => sw (no w hw e)
          rw [if_neg sw]; omega)
    rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,sum_boole] at b
    have eq : A.filter (G.Adj s)=mask G A s := by ext; simp [mask,and_comm]
    rw [eq,show A.card=8 from F.sizeA] at b
    change (∑ w∈A,G.degree w)≤8*7+(mask G A s).card at b
    have tot := F.sumA
    change (∑ w∈A,G.degree w)+edgesOn G (exterior G a)=85 at tot
    omega
  obtain ⟨w,wa,deg,sw⟩ := full
  let S := mask G B w
  have d := F.degreeA w wa
  change G.degree w=3+S.card at d
  have sc : S.card=5 := by omega
  have tw : ¬G.Adj t w := by
    intro e
    have wh : w∈mask G A t := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,wa⟩
    have row : S=(X\U)∪{z} := rows w wh
    have bound := card_union_le (X\U) {z}
    rw [←row,sc,card_sdiff_of_subset (show U⊆X from inter_subset_right),up,L'.left_size,card_singleton] at bound
    omega
  have meets {p : V} (pb : p∈B) (off : ¬G.Adj p w) : (S∩mask G B p).Nonempty := by
    obtain ⟨y,h,py⟩ := ExteriorTypes85.dominates G sat wa pb (fun e => off e.symm)
    exact ⟨y,mem_inter.mpr ⟨h,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr py,(mem_inter.mp h).2⟩⟩⟩
  have si : Independent G S := fun x hx y hy => neighbor_independent G sat.prop w x y (mem_inter.mp hx).1 (mem_inter.mp hy).1
  have cross := MixedFive24.column G sat.prop L' up col S inter_subset_right si sc (meets sm sw) (meets tm tw)
  have pc : (Y\W).card=4 := by rw [card_sdiff_of_subset (show W⊆Y from inter_subset_right),L'.right_size,col]
  have yb : Y⊆B := inter_subset_right
  have xb : X⊆B := inter_subset_right
  have out := MixedFive24.four_high G F cap ex (Y\W) (subset_trans sdiff_subset yb) pc
    (fun x hx y hy => L'.iy x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1) (by
      intro y hy
      have inc : X⊆mask G B y := fun x hx => mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (cross y hy x hx).symm,xb hx⟩
      exact L'.left_size ▸ card_le_card inc)
  obtain ⟨c,h⟩ := out
  exact bad ⟨c,by omega⟩

/-- For a full triple with exactly 24 exterior edges, H3's seventeen-edge
cut exists under the saturated 85-edge, maximum-degree-eight hypotheses. -/
theorem cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (many : 14≤(univ.image (N G)).card) (a : V) (deg : G.degree a=8) (three : (twins G a).card=3)
    (ex : edgesOn G (exterior G a)=24) : ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  have F := TripleExteriorFrame85.frame G sat.prop order mass a deg three
  have bad16 : ¬∃ c : V → Bool,lossOn G univ c≤32 := by
    rintro ⟨c,h⟩; exact bad ⟨c,by omega⟩
  obtain ⟨s,sm,t,tm,st,z,L⟩ := BalancedHoles85.layout G sat.prop cap F ex bad16
  by_cases v : (mask G (mask G (exterior G a) t) z).card=1
  · exact one_side G sat order mass cap many a F ex st sm tm L v bad
  by_cases u : (mask G (mask G (exterior G a) s) z).card=1
  · exact one_side G sat order mass cap many a F ex st.symm tm sm (swap G L) u bad
  have h := BalancedObstruction85.few_types G sat a cap F ex L (by have := L.ux; omega) (by have := L.vy; omega)
  omega

/-- Together with the denser cases, this closes every exterior with at
least 24 edges. The edge accounting bounds the remaining interval by 21..23. -/
theorem remaining (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (many : 14≤(univ.image (N G)).card) (a : V) (deg : G.degree a=8) (three : (twins G a).card=3)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    21≤edgesOn G (exterior G a) ∧ edgesOn G (exterior G a)≤23 := by
  have ⟨range,dense,_,_⟩ := SingleTripleDense85.bounds G sat.prop order mass cap a deg three
  have small : ¬25≤edgesOn G (exterior G a) := fun h => bad (dense h)
  have not24 : edgesOn G (exterior G a)≠24 := fun h => bad (cut G sat order mass cap many a deg three h)
  exact ⟨range.1,by omega⟩

#print axioms cut
#print axioms remaining
end Erdos23AdjacentNine.FullTripleTwentyFour85
