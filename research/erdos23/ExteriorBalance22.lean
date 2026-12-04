import MinFourExterior22

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.ExteriorBalance22
open FiveTotals16 (edgesOn)
open TripleExteriorFrame85 (Frame)
open ExteriorRowMove85 (fiber)
open SingleContact23 (Dominates)
open TwentyThreeShores85 (Shores)
open private mask mask_disjoint Independent neighbor_independent FiveHighParts.induced_volume from AdjacentNine
open private DenseExterior85.zero from DenseExterior85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

noncomputable abbrev high (B : Finset V) := B.filter fun x => 5≤(mask G B x).card
noncomputable abbrev shortfall (B : Finset V) := ∑ x∈B,(4-(mask G B x).card)

/-- Placing the independent high-degree vertices on the common neighbours'
side saves at least two undirected edges per unit of shortfall below four. -/
theorem independent_high {A B : Finset V} (F : Frame G A B) (cap : ∀ x,G.degree x≤8)
    (mass : edgesOn G B=22) (ind : Independent G (high G B)) :
    ∃ c : V → Bool,lossOn G univ c+4*shortfall G B≤44 := by
  classical
  let H := high G B
  let Q := B\H
  have hb : H⊆B := filter_subset ..
  have ds : Disjoint H Q := disjoint_sdiff_self_right
  have cov : H∪Q=B := union_sdiff_of_subset hb
  have sumH := FiveSets23.independent_volume G B H hb ind
  have bound := TripleExteriorFrame85.shore G F cap H hb ind
  have vol : (∑ x∈B,(mask G B x).card)=44 := (FiveHighParts.induced_volume G B).trans (by change 2*edgesOn G B=44; rw [mass])
  have hq {x} (xm : x∈Q) : (mask G B x).card≤4 := by
    by_contra! no
    exact (mem_sdiff.mp xm).2 (mem_filter.mpr ⟨(mem_sdiff.mp xm).1,no⟩)
  have eq := sum_congr (s₁:=Q) rfl (fun x hx => show (mask G B x).card+(4-(mask G B x).card)=4 by have := hq hx; omega)
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at eq
  have sf : shortfall G B=∑ x∈Q,(4-(mask G B x).card) := by
    change (∑ x∈B,(4-(mask G B x).card))=_
    have parts := sum_union (f:=fun x => 4-(mask G B x).card) ds
    rw [cov,sum_eq_zero (s:=H) (fun x hx => by have := (mem_filter.mp hx).2; omega),zero_add] at parts
    exact parts
  have add := sum_union (f:=fun x => (mask G B x).card) ds
  rw [cov,vol] at add
  have n := card_union_of_disjoint ds; rw [cov,F.sizeB] at n
  exact ⟨fun x => decide (x∈A∪H),by rw [sf]; omega⟩

/-- If the two endpoint neighbourhoods exhaust the exterior, the smaller
shore has a universal endpoint. A common neighbour there has the entire
smaller shore as its row, or the endpoint itself has degree only six. -/
theorem covered {A B X Y : Finset V} {t : V} (F : Frame G A B)
    (cap : ∀ x,G.degree x≤8) (ia : Independent G A) (dom : Dominates G A B)
    (tri : G.CliqueFree 3) (mass : edgesOn G B=22)
    (cov : X∪Y=B) (ds : Disjoint X Y) (ix : Independent G X) (iy : Independent G Y)
    (five : X.card=5) (six : Y.card=6) (tx : t∈X) (anchor : mask G B t=Y) :
    ∃ c : V → Bool,lossOn G univ c≤32 := by
  classical
  have xb : X⊆B := cov ▸ subset_union_left
  have off : edgesOn G (B\X)=0 := by rw [←cov,union_sdiff_cancel_left ds,DenseExterior85.zero G _ iy]
  by_cases pos : (mask G A t).Nonempty
  · obtain ⟨w,hw⟩ := pos
    have wa := (mem_inter.mp hw).2
    let S := mask G B w
    have sub : S⊆X := by
      intro y hy
      have yb : y∈B := (mem_inter.mp hy).2
      apply (mem_union.mp (cov.symm ▸ yb)).resolve_right
      intro yy
      exact neighbor_independent G tri t w y (mem_inter.mp hw).1
        (mem_inter.mp (anchor.symm ▸ yy : y∈mask G B t)).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1)
    have eq : S=X := by
      apply Subset.antisymm sub
      intro x hx; by_contra no
      obtain ⟨y,hy,xy⟩ := dom w wa x (xb hx) (fun e => no (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,xb hx⟩))
      exact ix x hx y (sub hy) xy
    have cp : 0<(fiber G A B X).card := card_pos.mpr ⟨w,mem_filter.mpr ⟨wa,eq⟩⟩
    obtain ⟨c,h⟩ := ExteriorRowMove85.move G F cap ia X xb ix five
    have hi := sum_le_sum (s:=X) (fun x _ => cap x)
    rw [sum_const,Nat.nsmul_eq_mul,five] at hi
    exact ⟨c,by omega⟩
  · have no := not_nonempty_iff_eq_empty.mp pos
    have dt := F.degreeB t (xb tx); rw [no,card_empty,zero_add,anchor,six] at dt
    have parts := sum_erase_add X (fun x => G.degree x) tx
    have hi := sum_le_sum (s:=X.erase t) (fun x _ => cap x)
    rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem tx,five] at hi
    have cost := TripleExteriorFrame85.shore_exact G F X xb ix
    exact ⟨fun x => decide (x∈A∪X),by omega⟩

theorem remaining (tri : G.CliqueFree 3) {A B : Finset V} (F : Frame G A B)
    (cap : ∀ x,G.degree x≤8) (ia : Independent G A) (dom : Dominates G A B)
    (mass : edgesOn G B=22) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    (Independent G (high G B) ∧ 1≤shortfall G B ∧ shortfall G B≤2) ∨
    ∃ s∈B,∃ t∈B,G.Adj s t ∧ ∃ z,Shores G B (mask G B s) (mask G B t) z := by
  classical
  by_cases ind : Independent G (high G B)
  · have ⟨c,h⟩ := independent_high G F cap mass ind
    have more : 34<lossOn G univ c := Nat.lt_of_not_ge (fun k => bad ⟨c,k⟩)
    have pos : 1≤shortfall G B := by
      by_contra! zero
      have n : shortfall G B=0 := by omega
      have per := (sum_eq_zero_iff_of_nonneg (fun x (_ : x∈B) => Nat.zero_le (4-(mask G B x).card))).mp n
      obtain ⟨f,j⟩ := MinFourExterior22.cut G tri F cap ia mass (fun x hx => by have := per x hx; omega)
      exact bad ⟨f,by omega⟩
    exact Or.inl ⟨ind,pos,by omega⟩
  · change ¬∀ s∈high G B,∀ t∈high G B,¬G.Adj s t at ind
    push Not at ind
    obtain ⟨s,sh,t,th,st⟩ := ind
    let X := mask G B s
    let Y := mask G B t
    have sb := (mem_filter.mp sh).1; have tb := (mem_filter.mp th).1
    have xl : 5≤X.card := (mem_filter.mp sh).2; have yl : 5≤Y.card := (mem_filter.mp th).2
    have ds : Disjoint X Y := mask_disjoint G tri B st
    have inc : X∪Y⊆B := union_subset inter_subset_right inter_subset_right
    have size := card_union_of_disjoint ds
    have ix : Independent G X := fun x hx y hy => neighbor_independent G tri s x y (mem_inter.mp hx).1 (mem_inter.mp hy).1
    have iy : Independent G Y := fun x hx y hy => neighbor_independent G tri t x y (mem_inter.mp hx).1 (mem_inter.mp hy).1
    have tx : t∈X := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr st,tb⟩
    have sy : s∈Y := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr st.symm,sb⟩
    have nb := F.sizeB
    by_cases cov : X∪Y=B
    · rw [cov,nb] at size
      obtain ⟨c,j⟩ : ∃ c : V → Bool,lossOn G univ c≤32 := by
        by_cases x : X.card=5
        · exact covered G F cap ia dom tri mass cov ds ix iy x (by omega) tx rfl
        · exact covered G F cap ia dom tri mass (by rwa [union_comm Y X]) ds.symm iy ix (by omega) (by omega) sy rfl
      exact (bad ⟨c,by omega⟩).elim
    · have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inc,cov⟩)
      have one : (B\(X∪Y)).card=1 := by rw [card_sdiff_of_subset inc]; omega
      obtain ⟨z,hz⟩ := card_eq_one.mp one
      have out := mem_sdiff.mp (show z∈B\(X∪Y) by rw [hz]; simp)
      have cover := union_sdiff_of_subset inc; rw [hz] at cover
      exact Or.inr ⟨s,sb,t,tb,st,z,by exact ⟨show X.card=5 by omega,show Y.card=5 by omega,ds,out.2,cover,ix,iy⟩⟩

#print axioms independent_high
#print axioms covered
#print axioms remaining
end Erdos23AdjacentNine.ExteriorBalance22
