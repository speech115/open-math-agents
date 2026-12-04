import FiveSets23

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.ExteriorRowMove85
open TripleExteriorFrame85 (Frame)
open FiveTotals16 (edgesOn)
open private mask Independent shift_into from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

noncomputable abbrev fiber (A B P : Finset V) := A.filter fun w => mask G B w=P

/-- Put an independent exterior five-set on the common-neighbour side,
then move every common neighbour with precisely that exterior row. Each
of these vertices saves at least two further undirected edges. -/
theorem move {A B : Finset V} (F : Frame G A B) (cap : ∀ x,G.degree x≤8)
    (ia : Independent G A) (P : Finset V) (sub : P⊆B) (ind : Independent G P) (pc : P.card=5) :
    ∃ c : V → Bool,lossOn G univ c+2*edgesOn G B+4*(fiber G A B P).card≤
      2*(∑ x∈P,G.degree x)+4*edgesOn G (B\P) := by
  classical
  let R := fiber G A B P
  let W := A∪P
  let S := W\R
  have ra : R⊆A := filter_subset _ _
  have rw' : R⊆W := subset_trans ra subset_union_left
  have rp : Disjoint R P := F.dis.mono ra sub
  have rs : Disjoint S R := disjoint_sdiff_self_left
  have cov : S∪R=W := by rw [union_comm]; exact union_sdiff_of_subset rw'
  have low (x) (xr : x∈R) : 5≤(mask G S x).card := by
    have row : mask G B x=P := (mem_filter.mp xr).2
    have incl : P⊆mask G S x := by
      intro y yp
      have m : y∈mask G B x := row.symm ▸ yp
      exact mem_inter.mpr ⟨(mem_inter.mp m).1,mem_sdiff.mpr ⟨mem_union_right _ yp,fun yr => disjoint_left.mp rp yr yp⟩⟩
    exact pc ▸ card_le_card incl
  have high := sum_le_sum (s:=R) (fun x _ => cap x)
  have same := sum_le_sum low
  rw [sum_const,Nat.nsmul_eq_mul] at high same
  have flip := shift_into G S R rs (fun x hx y hy => ia x (ra hx) y (ra hy))
  rw [cov] at flip
  have cost := TripleExteriorFrame85.shore_exact G F P sub ind
  change lossOn G univ (fun x => decide (x∈W))+2*edgesOn G B=_ at cost
  refine ⟨fun x => decide (x∈S),?_⟩
  change _+2*edgesOn G B+4*R.card≤_
  omega

/-- With 23 exterior edges, one more copy of a full row than there are
edges off it in the exterior suffices for a fifteen-edge cut. -/
theorem fifteen {A B : Finset V} (F : Frame G A B) (cap : ∀ x,G.degree x≤8)
    (ia : Independent G A) (P : Finset V) (sub : P⊆B) (ind : Independent G P)
    (pc : P.card=5) (mass : edgesOn G B=23) (more : edgesOn G (B\P)<(fiber G A B P).card) :
    ∃ c : V → Bool,lossOn G univ c≤30 := by
  obtain ⟨c,h⟩ := move G F cap ia P sub ind pc
  have sum := sum_le_sum (s:=P) (fun x _ => cap x)
  rw [sum_const,Nat.nsmul_eq_mul,pc] at sum
  exact ⟨c,by omega⟩

#print axioms move
#print axioms fifteen
end Erdos23AdjacentNine.ExteriorRowMove85
