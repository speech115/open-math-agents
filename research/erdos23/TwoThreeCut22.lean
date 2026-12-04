import MarkedColumnTwins22
import TwoFullTriples85

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.TwoThreeCut22
open FiveTotals16 (edgesOn)
open TripleExteriorFrame85 (exterior)
open TwinRegion85 (twins)
open TwentyThreeShores85 (Shores)
open BalancedHoles85 (extra)
open private mask Independent neighbor_independent from AdjacentNine
open private N symN from Deficit85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- In the (2,3) layout, compare the universal Y endpoint with the
other unmarked Y vertex b. Zero missing pairs at b would make it a
twin of the endpoint of different degree. One missing pair forces three
identical full rows on A. Two missing pairs at b leave the three marked
Y vertices as a full twin class. Either second triple gives a cut. -/
theorem cut (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (many : 14≤(univ.image (N G)).card) (a : V) (deg : G.degree a=8)
    (three : (twins G a).card=3) (m : edgesOn G (exterior G a)=22)
    {X Y : Finset V} {z s t} (L : Shores G (exterior G a) X Y z)
    (sy : s∈Y) (atX : mask G (exterior G a) s=X) (atY : mask G (exterior G a) t=Y)
    (u : (mask G X z).card=2) (v : (mask G Y z).card=3) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let A := N G a
  let B := exterior G a
  let W := mask G Y z
  have F := TripleExteriorFrame85.frame G sat.prop order mass a deg three
  have ia : Independent G A := fun x hx y hy => neighbor_independent G sat.prop a x y hx hy
  have dom : SingleContact23.Dominates G A B := fun _ h _ k o => ExteriorTypes85.dominates G sat h k o
  have floor := (FourteenCut85.remaining_degrees_85 G sat order mass cap many bad).1
  obtain ⟨one,ds,full⟩ := AnchorDegrees22.full_shore G sat.prop F L ia cap floor dom m bad sy atX u v
  have zb : z∈exterior G a := L.cover ▸ mem_union_right _ (mem_singleton_self _)
  have yb : Y⊆exterior G a := L.cover ▸ subset_trans subset_union_right subset_union_left
  have sw : s∉W := fun h => L.out (mem_union_left _ (atX ▸ (mem_inter.mpr
    ⟨symN G (mem_inter.mp h).1,zb⟩ : z∈mask G B s)))
  have count : (Y\W).card=2 := by
    rw [card_sdiff_of_subset (show W⊆Y from inter_subset_right),L.ys]
    change 5-(mask G Y z).card=2; omega
  have sm : s∈Y\W := mem_sdiff.mpr ⟨sy,sw⟩
  obtain ⟨b,hb⟩ := card_eq_one.mp (show ((Y\W).erase s).card=1 by rw [card_erase_of_mem sm,count])
  have inErase : b∈(Y\W).erase s := hb.symm ▸ mem_singleton_self _
  have bs := (mem_erase.mp inErase).1
  obtain ⟨by',bw⟩ := mem_sdiff.mp (mem_erase.mp inErase).2
  have bb := yb by'
  have db := full b (mem_erase.mpr ⟨bs,by'⟩)
  have pair : Y\W={b,s} := by
    have eq := insert_erase sm
    rw [hb] at eq; rw [←eq]; ext; simp [or_comm]
  have bz : ¬G.Adj b z := fun e => bw (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e.symm,by'⟩)
  let P := X.filter fun x => ¬G.Adj x b
  have row : mask G B b=X\P := by
    rw [AnchorDegrees22.row G L by',if_neg bz,union_empty]
    ext i; simp [P]; tauto
  have extDegree := F.degreeB b bb
  change G.degree b=(mask G A b).card+(mask G B b).card at extDegree
  rw [row,card_sdiff_of_subset (show P⊆X from filter_subset ..),L.xs] at extDegree
  have area := ContactLedger22.area G sat.prop L m
  rw [u,v] at area
  have two : (extra G X Y z).card=2 := by omega
  have sub : P ×ˢ {b} ⊆ extra G X Y z := by
    rintro ⟨x,y⟩ xy
    obtain ⟨xp,h⟩ := mem_product.mp xy
    obtain rfl := mem_singleton.mp h
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp xp).1,by'⟩,(mem_filter.mp xp).2⟩,fun k => bw (mem_product.mp k).2⟩
  have lim := card_le_card sub
  rw [card_product,card_singleton,mul_one,two] at lim
  rcases (show P.card=0 ∨ P.card=1 ∨ P.card=2 by omega) with k|k|k
  · have same := ExteriorTypes85.lift_twins G sat bb (yb sy) (row.trans (by rw [card_eq_zero.mp k,sdiff_empty,atX]))
    have n := congrArg Finset.card same
    simp only [N,card_neighborFinset_eq_degree] at n
    omega
  · obtain ⟨p,pp⟩ := card_eq_one.mp k
    have px := (mem_filter.mp (pp.symm ▸ mem_singleton_self _ : p∈P)).1
    have four : (mask G A b).card=4 := by omega
    obtain ⟨w,diff,dw,tw⟩ := SingleHoleColumn22.second_triple G sat a F cap m by' four one
      (insert p (Y.filter fun y => ¬G.Adj p y)) (by
        intro w wm
        have wa := (mem_inter.mp wm).2
        have bw' : b∈mask G B w := mem_inter.mpr ⟨symN G (mem_inter.mp wm).1,bb⟩
        exact SingleHoleColumn22.two_rows G sat.prop L dom px atX pair pp wa bw' ((ContactLedger22.rows G F cap m).2 w wa).1)
    exact bad (TwoFullTriples85.cut G sat order mass cap many diff deg dw three tw)
  · have eq := eq_of_subset_of_card_le sub (show (extra G X Y z).card≤(P ×ˢ {b}).card by rw [card_product,card_singleton,k,two])
    have col (e) (em : e∈extra G X Y z) : e.2=b := mem_singleton.mp (mem_product.mp (eq.symm ▸ em : e∈P ×ˢ {b})).2
    obtain ⟨j,jm⟩ := card_pos.mp (show 0<W.card by change 0<(mask G Y z).card; omega)
    have exactClass := MarkedColumnTwins22.exact_class G sat a L atY bw col jm
    have jy := (mem_inter.mp jm).2
    have dj := full j (mem_erase.mpr ⟨fun e => sw (e ▸ jm),jy⟩)
    have diff : N G a≠N G j := fun h => mem_compl.mp zb (mem_union_left _ (h.symm ▸ symN G (mem_inter.mp jm).1))
    exact bad (TwoFullTriples85.cut G sat order mass cap many diff deg dj three (exactClass ▸ v))

#print axioms cut
end Erdos23AdjacentNine.TwoThreeCut22
