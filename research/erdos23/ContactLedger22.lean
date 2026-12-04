import ExteriorBalance22

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.ContactLedger22
open FiveTotals16 (edgesOn)
open TripleExteriorFrame85 (Frame)
open ExteriorRowMove85 (fiber)
open TwentyThreeShores85 (Shores swap)
open SingleContact23 (Dominates)
open BalancedHoles85 (extra)
open private mask mask_add Independent neighbor_independent from AdjacentNine
open private rect rect_partition rect_independent induced_rect count_holes holes attachment_holes from DenseNeighborhoodCut
open private DenseExterior85.add_one from DenseExterior85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

theorem area (tri : G.CliqueFree 3) {B X Y : Finset V} {z} (L : Shores G B X Y z) (mass : edgesOn G B=22) :
    (extra G X Y z).card+(mask G X z).card*(mask G Y z).card=3+(mask G X z).card+(mask G Y z).card := by
  have eq : rect G X Y=edgesOn G (X∪Y) := by
    have h := rect_partition G X Y L.sep (rect_independent G X L.ix) (rect_independent G Y L.iy)
    have w : rect G (X∪Y) (X∪Y)=2*edgesOn G (X∪Y) := induced_rect G _
    omega
  have tot := DenseExterior85.add_one G (X∪Y) z L.out
  rw [L.cover,mass,mask_add G z X Y L.sep,←eq] at tot
  have all := count_holes G X Y
  rw [L.xs,L.ys] at all
  have sub : (mask G X z) ×ˢ (mask G Y z) ⊆ holes G X Y := attachment_holes G tri X Y z
  have n := card_le_card sub; rw [card_product] at n
  rw [extra,card_sdiff_of_subset sub,card_product]; omega

theorem rows {A B : Finset V} (F : Frame G A B) (cap : ∀ x,G.degree x≤8) (mass : edgesOn G B=22) :
    (A.filter fun x => G.degree x<8).card≤1 ∧ ∀ w∈A,4≤(mask G B w).card ∧ (mask G B w).card≤5 := by
  have total := F.sumA; rw [mass] at total
  have totalCap := sum_le_sum (s:=A) (fun x _ => show G.degree x+(if G.degree x<8 then 1 else 0)≤8 by
    have := cap x; split <;> omega)
  rw [sum_add_distrib,sum_boole,sum_const,Nat.nsmul_eq_mul,F.sizeA] at totalCap
  change (∑ x∈A,G.degree x)+(A.filter fun x => G.degree x<8).card≤8*8 at totalCap
  refine ⟨by omega,?_⟩
  intro w wa
  have eq := sum_erase_add A (fun x => G.degree x) wa
  have hi := sum_le_sum (s:=A.erase w) (fun x _ => cap x)
  rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem wa,F.sizeA] at hi
  have dw := F.degreeA w wa; have lim := cap w
  constructor <;> omega

theorem maximal_row {A B : Finset V} (dom : Dominates G A B) {w : V} (wa : w∈A)
    (I : Finset V) (ib : I⊆B) (ii : Independent G I) (sub : mask G B w⊆I) : mask G B w=I := by
  apply Subset.antisymm sub; intro i hi; by_contra no
  obtain ⟨j,jm,ij⟩ := dom w wa i (ib hi) (fun e => no (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,ib hi⟩))
  exact ii i hi j (sub jm) ij

noncomputable abbrev withZ (X : Finset V) (z : V) := insert z (X\mask G X z)

/-- At an endpoint t on X adjacent to the whole of Y, every A-neighbour
has row X or the set obtained by replacing z's X-neighbours with z. -/
theorem anchor_rows (tri : G.CliqueFree 3) {A B X Y : Finset V} {z t}
    (L : Shores G B X Y z) (dom : Dominates G A B) (anchor : mask G B t=Y) :
    mask G A t⊆fiber G A B X∪fiber G A B (withZ G X z) := by
  classical
  have xb : X⊆B := L.cover ▸ subset_trans subset_union_left subset_union_left
  have zb : z∈B := L.cover ▸ mem_union_right _ (mem_singleton_self z)
  intro w hw
  have wa := (mem_inter.mp hw).2
  let S := mask G B w
  have ind : Independent G S := fun i hi j hj => neighbor_independent G tri w i j (mem_inter.mp hi).1 (mem_inter.mp hj).1
  have loc {x} (xm : x∈S) : x∈X ∨ x=z := by
    have h : x∈B := (mem_inter.mp xm).2
    rw [←L.cover,mem_union,mem_union,mem_singleton] at h
    have no : x∉Y := fun yy => neighbor_independent G tri t w x (mem_inter.mp hw).1
      (mem_inter.mp (anchor.symm ▸ yy : x∈mask G B t)).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp xm).1)
    tauto
  by_cases zs : z∈S
  · apply mem_union_right
    apply mem_filter.mpr ⟨wa,?_⟩
    have ii : Independent G (withZ G X z) := by
      intro i hi j hj e
      have off {x} (h : x∈X\mask G X z) : ¬G.Adj z x := fun a =>
        (mem_sdiff.mp h).2 (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr a,(mem_sdiff.mp h).1⟩)
      rcases mem_insert.mp hi with rfl|i' <;> rcases mem_insert.mp hj with rfl|j'
      · exact G.loopless.irrefl _ e
      · exact off j' e
      · exact off i' e.symm
      · exact L.ix i (mem_sdiff.mp i').1 j (mem_sdiff.mp j').1 e
    apply maximal_row G dom wa _ (insert_subset zb (subset_trans sdiff_subset xb)) ii
    intro i h
    rcases loc h with ix|rfl
    · exact mem_insert_of_mem (mem_sdiff.mpr ⟨ix,fun m => ind z zs i h ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)⟩)
    · exact mem_insert_self ..
  · exact mem_union_left _ (mem_filter.mpr ⟨wa,maximal_row G dom wa X xb L.ix
      (fun i h => (loc h).resolve_right (fun eq => zs (eq ▸ h)))⟩)

theorem budget {A B X Y : Finset V} {z} (F : Frame G A B) (L : Shores G B X Y z)
    (ia : Independent G A) (cap : ∀ x,G.degree x≤8) (mass : edgesOn G B=22)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    (fiber G A B X).card≤(mask G Y z).card ∧
    40+2*(fiber G A B X).card≤(∑ x∈X,G.degree x)+2*(mask G Y z).card := by
  have sub : X⊆B := L.cover ▸ subset_trans subset_union_left subset_union_left
  obtain ⟨c,h⟩ := ExteriorRowMove85.move G F cap ia X sub L.ix L.xs
  rw [TwentyThreeShores85.off G L,mass] at h
  have no : 34<lossOn G univ c := Nat.lt_of_not_ge (fun j => bad ⟨c,j⟩)
  have hi := sum_le_sum (s:=X) (fun x _ => cap x)
  rw [sum_const,Nat.nsmul_eq_mul,L.xs] at hi
  constructor <;> omega

/-- If z has at most one neighbour on Y, its number of X contacts is
one or two. With no Y contact it must be exactly one. -/
theorem few (tri : G.CliqueFree 3) {A B X Y : Finset V} {z t} (F : Frame G A B)
    (L : Shores G B X Y z) (ia : Independent G A) (cap : ∀ x,G.degree x≤8)
    (dom : Dominates G A B) (mass : edgesOn G B=22) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    (tx : t∈X) (anchor : mask G B t=Y) (small : (mask G Y z).card≤1) :
    ((mask G X z).card=1 ∨ (mask G X z).card=2) ∧ ((mask G Y z).card=0 → (mask G X z).card=1) := by
  classical
  let E := fiber G A B (withZ G X z)
  have data := rows G F cap mass
  have n := (card_le_card (anchor_rows G tri L dom anchor)).trans (card_union_le _ _)
  have hi := sum_le_sum (s:=X.erase t) (fun x _ => cap x)
  rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem tx,L.xs] at hi
  have eq := sum_erase_add X (fun x => G.degree x) tx
  have xb : X⊆B := L.cover ▸ subset_trans subset_union_left subset_union_left
  have dt := F.degreeB t (xb tx); rw [anchor,L.ys] at dt
  have lower := (budget G F L ia cap mass bad).2
  change (mask G A t).card≤(fiber G A B X).card+E.card at n
  have bound : 3+(fiber G A B X).card≤2*(mask G Y z).card+E.card := by omega
  obtain ⟨w,wm⟩ := card_pos.mp (show 0<E.card by omega)
  have wa := (mem_filter.mp wm).1
  have row := (mem_filter.mp wm).2
  have pc := data.2 w wa
  have sz : (withZ G X z).card+(mask G X z).card=6 := by
    have zx : z∉X\mask G X z := fun h => L.out (mem_union_left _ (mem_sdiff.mp h).1)
    have le := card_le_card (show mask G X z⊆X from inter_subset_right)
    rw [L.xs] at le
    rw [withZ,card_insert_of_notMem zx,card_sdiff_of_subset (show mask G X z⊆X from inter_subset_right),L.xs]; omega
  rw [row] at pc
  refine ⟨by omega,?_⟩
  intro zero
  by_contra no
  have eSub : E⊆A.filter fun i => G.degree i<8 := by
    intro i h
    obtain ⟨im,eqi⟩ := mem_filter.mp h
    have d := F.degreeA i im
    rw [eqi] at d
    exact mem_filter.mpr ⟨im,by omega⟩
  have h := (card_le_card eSub).trans data.1; omega

#print axioms area
#print axioms rows
#print axioms anchor_rows
#print axioms budget
#print axioms few
end Erdos23AdjacentNine.ContactLedger22
