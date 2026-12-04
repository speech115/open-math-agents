import PentagonExterior85
import BipartiteExterior85

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SingleTripleDense85
open TripleExteriorFrame85 (Frame exterior)
open TwinRegion85 (twins)
open FiveTotals16 (edgesOn)
open private N from Deficit85
open private mask Independent neighbor_independent shift_into from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- If w has five neighbours on its own side and degree at most eight,
moving w to the other side saves at least two undirected edges. -/
private theorem improve (W : Finset V) (w : V) (wm : w∈W) (cap : G.degree w≤8)
    (same : 5≤(mask G W w).card) :
    lossOn G univ (fun x => decide (x∈W.erase w))+4≤lossOn G univ (fun x => decide (x∈W)) := by
  classical
  have ind : Independent G {w} := fun x hx y hy => by
    rw [mem_singleton.mp hx,mem_singleton.mp hy]; exact G.loopless.irrefl _
  have move := shift_into G (W.erase w) {w} (disjoint_singleton_right.mpr (notMem_erase _ _)) ind
  have cov : W.erase w∪{w}=W := by rw [union_comm,singleton_union,insert_erase wm]
  have masks : mask G (W.erase w) w=mask G W w := by
    ext x; by_cases e : x=w
    · subst x; simp [mask]
    · simp [mask,e]
  rw [cov,sum_singleton,sum_singleton,masks] at move
  omega

/-- Using all exterior neighbours of a common neighbour w and then moving w
saves two edges when w has degree eight. This bound also applies below m=25. -/
theorem five_contacts (tri : G.CliqueFree 3) (cap : ∀ x,G.degree x≤8) {A B : Finset V}
    (F : Frame G A B) (w : V) (wm : w∈A) (full : G.degree w=8) :
    let P := mask G B w
    ∃ c : V → Bool,lossOn G univ c+2*edgesOn G B+4≤
      2*(∑ x∈P,G.degree x)+4*edgesOn G (B\P) := by
  classical
  intro P
  have h := F.degreeA w wm
  change G.degree w=3+P.card at h
  have size : P.card=5 := by omega
  have sub : P⊆B := inter_subset_right
  have ind : Independent G P := fun x hx y hy => neighbor_independent G tri w x y
    (mem_inter.mp hx).1 (mem_inter.mp hy).1
  have cost := TripleExteriorFrame85.shore_exact G F P sub ind
  have same : P⊆mask G (A∪P) w := fun _ hx => mem_inter.mpr ⟨(mem_inter.mp hx).1,mem_union_right _ hx⟩
  have gain := improve G (A∪P) w (mem_union_left _ wm) (cap w) (size ▸ card_le_card same)
  exact ⟨fun x => decide (x∈(A∪P).erase w),by omega⟩

/-- For each of the top three exterior edge counts m, there is a cut
losing at most 42-m undirected edges. One full triple suffices. -/
theorem cut (tri : G.CliqueFree 3) (order : Fintype.card V=22) (mass : G.edgeFinset.card=85)
    (cap : ∀ x,G.degree x≤8) (a : V) (deg : G.degree a=8) (three : (twins G a).card=3)
    (dense : 25≤edgesOn G (exterior G a)) :
    ∃ c : V → Bool,lossOn G univ c+2*edgesOn G (exterior G a)≤84 := by
  classical
  let A := N G a
  let B := exterior G a
  change 25≤edgesOn G B at dense
  change ∃ c : V → Bool,lossOn G univ c+2*edgesOn G B≤84
  have F : Frame G A B := TripleExteriorFrame85.frame G tri order mass a deg three
  rcases DenseExterior85.classify G tri B F.sizeB dense with good|⟨m,layout⟩
  · obtain ⟨P,sub,ind,weight⟩ := good
    have cost := TripleExteriorFrame85.shore G F cap P sub ind
    exact ⟨fun x => decide (x∈A∪P),by omega⟩
  have full : ∃ w∈A,G.degree w=8 := by
    by_contra! all
    have b := sum_le_sum (s:=A) (fun x hx => show G.degree x≤7 by have := cap x; have := all x hx; omega)
    rw [sum_const,Nat.nsmul_eq_mul,F.sizeA] at b
    have := F.sumA; omega
  obtain ⟨w,wm,dw⟩ := full
  let P := mask G B w
  have size : P.card=5 := by have h := F.degreeA w wm; change G.degree w=3+P.card at h; omega
  have sub : P⊆B := inter_subset_right
  have ind : Independent G P := fun x hx y hy => neighbor_independent G tri w x y
    (mem_inter.mp hx).1 (mem_inter.mp hy).1
  have rest := PentagonExterior85.five_set G B P layout sub ind size
  obtain ⟨c,cost⟩ := five_contacts G tri cap F w wm dw
  change lossOn G univ c+2*edgesOn G B+4≤2*(∑ x∈P,G.degree x)+4*edgesOn G (B\P) at cost
  have b := sum_le_sum (s:=P) (fun x _ => cap x)
  rw [sum_const,Nat.nsmul_eq_mul,size] at b
  rw [rest] at cost
  exact ⟨c,by omega⟩

/-- Let m count edges outside a full triple and its common neighbours.
The bounds in the conclusion count each monochromatic edge twice. -/
theorem bounds (tri : G.CliqueFree 3) (order : Fintype.card V=22) (mass : G.edgeFinset.card=85)
    (cap : ∀ x,G.degree x≤8) (a : V) (deg : G.degree a=8) (three : (twins G a).card=3) :
    let m := edgesOn G (exterior G a)
    let cutAt (k : ℕ) := ∃ c : V → Bool,lossOn G univ c≤2*k
    (21≤m ∧ m≤27) ∧ (25≤m → cutAt 17) ∧ (26≤m → cutAt 16) ∧ (27≤m → cutAt 13) := by
  intro m cutAt
  have F := TripleExteriorFrame85.frame G tri order mass a deg three
  have close (k : ℕ) (dense : 25≤m) (budget : 42≤k+m) : cutAt k := by
    obtain ⟨c,loss⟩ := cut G tri order mass cap a deg three dense
    change lossOn G univ c+2*m≤84 at loss
    exact ⟨c,by omega⟩
  exact ⟨TripleExteriorFrame85.range G F cap,fun h => close _ h (by omega),
    fun h => close _ (by omega) (by omega),fun h => BipartiteExterior85.thirteen G tri cap F h⟩

#print axioms five_contacts
#print axioms cut
#print axioms bounds
end Erdos23AdjacentNine.SingleTripleDense85
