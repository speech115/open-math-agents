import TripleWing15
open SimpleGraph Finset
open scoped Classical
namespace Erdos23AdjacentNine.WingMatching15
open TripleWing15
open private N from Deficit85
open private mask mask_add Independent internal_sum from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Deleting one vertex of two independent five-sets leaves nine vertices,
so in independence number at most eight their crossing graph has a
matching of size at least two. -/
theorem matching (alpha : G.indepNum≤8) (L R : Finset V) (ls : L.card=5) (rs : R.card=5)
    (sep : Disjoint L R) (il : Independent G L) (ir : Independent G R) :
    ∃ x∈L,∃ y∈R,∃ u∈L,∃ v∈R,G.Adj x y ∧ G.Adj u v ∧ x≠u ∧ y≠v := by
  classical
  have ten : (L∪R).card=10 := by rw [card_union_of_disjoint sep,ls,rs]
  have avoid (w : V) : ∃ x∈L,∃ y∈R,G.Adj x y ∧ x≠w ∧ y≠w := by
    by_contra! no
    let T := (L∪R).erase w
    have ind : G.IsIndepSet (T : Set V) := by
      intro x xm y ym _ adj
      obtain ⟨xw,xx⟩ := mem_erase.mp xm
      obtain ⟨yw,yy⟩ := mem_erase.mp ym
      rcases mem_union.mp xx with xl|xr <;> rcases mem_union.mp yy with yl|yr
      · exact il x xl y yl adj
      · exact yw (no x xl y yr adj xw)
      · exact xw (no y yl x xr adj.symm yw)
      · exact ir x xr y yr adj
    have bound := ind.card_le_indepNum.trans alpha
    by_cases wm : w∈L∪R
    · simp [T,card_erase_of_mem wm,ten] at bound
    · simp [T,erase_eq_of_notMem wm,ten] at bound
  obtain ⟨w,_⟩ := card_pos.mp (show 0<L.card by omega)
  obtain ⟨x,xl,y,yr,xy,_,_⟩ := avoid w
  obtain ⟨u,ul,v,vr,uv,ux,_⟩ := avoid x
  by_cases vy : v=y
  · subst v
    obtain ⟨i,il',j,jr,ij,_,jy⟩ := avoid y
    by_cases ix : i=x
    · subst i; exact ⟨u,ul,y,yr,x,xl,j,jr,uv,ij,ux,jy.symm⟩
    · exact ⟨x,xl,y,yr,i,il',j,jr,xy,ij,(Ne.symm ix),jy.symm⟩
  · exact ⟨x,xl,y,yr,u,ul,v,vr,xy,uv,ux.symm,(Ne.symm vy)⟩

/-- A second disjoint edge compensates for the double counting of xy
when bounding its two endpoint degrees by the total crossing edges. -/
theorem endpoint_sum (L R : Finset V) {x y u v : V} (xl : x∈L) (yr : y∈R) (ul : u∈L) (vr : v∈R)
    (xy : G.Adj x y) (uv : G.Adj u v) (xu : x≠u) (yv : y≠v) :
    2≤(mask G R x).card+(mask G L y).card ∧ (mask G R x).card+(mask G L y).card≤cross G L R := by
  classical
  have xm : x∈mask G L y := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy.symm,xl⟩
  have ym : y∈mask G R x := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy,yr⟩
  have lpos := card_pos.mpr ⟨x,xm⟩
  have rpos := card_pos.mpr ⟨y,ym⟩
  have dec₁ := sum_erase_add L (fun i => (mask G R i).card) xl
  rw [internal_sum G (L.erase x) R] at dec₁
  have dec₂ := sum_erase_add R (fun i => (mask G (L.erase x) i).card) yr
  have drop : mask G (L.erase x) y=(mask G L y).erase x := by ext z; simp [mask]; tauto
  rw [drop,card_erase_of_mem xm] at dec₂
  have um : u∈mask G (L.erase x) v := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr uv.symm,mem_erase.mpr ⟨xu.symm,ul⟩⟩
  have vm : v∈R.erase y := mem_erase.mpr ⟨yv.symm,vr⟩
  have pos := card_pos.mpr ⟨u,um⟩
  have le := single_le_sum (f:=fun i => (mask G (L.erase x) i).card) (fun _ _ => Nat.zero_le _) vm
  unfold cross
  omega

#print axioms matching
#print axioms endpoint_sum
end Erdos23AdjacentNine.WingMatching15
