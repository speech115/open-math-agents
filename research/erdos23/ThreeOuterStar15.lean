import ThreeOuterCut15
open SimpleGraph Finset
open scoped Classical
namespace Erdos23AdjacentNine.ThreeOuterStar15
open TripleWing15 OuterRows15
open FiveTotals16 (edgesOn)
open private N symN from Deficit85
open private mask neighbor_independent Independent volume_union independent_zero FiveHighParts.induced_volume from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V) {a b p : V} (K : Config G a b p)
include K

/-- If p has three residual neighbours, all residual edges meet p. -/
theorem star (count : (mask G (outer G a b) p).card=3) {x y}
    (xd : x∈outer G a b) (yd : y∈outer G a b) (xy : G.Adj x y) : x=p ∨ y=p := by
  classical
  let D := outer G a b
  let T := mask G D p
  have pd := remote G K
  have ind : Independent G T := fun i hi j hj => neighbor_independent G K.sat.prop p i j (mem_inter.mp hi).1 (mem_inter.mp hj).1
  have rule {u v} (ud : u∈D) (vd : v∈D) (up : u≠p) (vp : v≠p) (uv : G.Adj u v) (ut : u∉T) : False := by
    have vu : v∈mask G D u := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr uv,vd⟩
    have gu := degrees G K up
    have gv := degrees G K vp
    have du : G.degree u=7 := gu.resolve_right (by
      intro full
      apply notMem_empty v
      have quiet := WingContact15.isolated G K.sat.prop K.cap K.adj (left G K) (right G K) (six G K) K.bad ud full (by
        intro t tm
        have tp : t≠p := by
          intro eq; subst t; exact ut (mem_inter.mpr ⟨symN G (mem_inter.mp tm).1,ud⟩)
        rcases degrees G K tp with h|h <;> omega)
      exact quiet ▸ vu)
    have small (z) (zd : z∈D) (zp : z≠p) (zt : z∉T) : (mask G D z).card≤1 := by
      have non : ¬G.Adj p z := fun h => zt (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h,zd⟩)
      have hi := ThreeOuterCut15.four G K u ud du {p,z} (insert_subset pd (singleton_subset_iff.mpr zd)) (by
        intro i im j jm; simp only [mem_insert,mem_singleton] at im jm
        rcases im with rfl|rfl <;> rcases jm with rfl|rfl <;> first | exact G.loopless.irrefl _ | exact non | exact fun h => non h.symm)
      rw [sum_pair zp.symm,count] at hi
      change 3+(mask G D z).card≤4 at hi; omega
    have su := small u ud up ut
    have joint := ThreeOuterCut15.adjacent_sum G K ud vd uv
    change G.degree u+G.degree v≤10+(mask G D u).card+(mask G D v).card at joint
    have many : 3≤(mask G D v).card := by omega
    by_cases vt : v∈T
    · have hi := ThreeOuterCut15.four G K u ud du T inter_subset_right ind
      have sum := sum_erase_add T (fun z => (mask G D z).card) vt
      have pos (z) (zm : z∈T.erase v) : 1≤(mask G D z).card := card_pos.mpr ⟨p,
        mem_inter.mpr ⟨symN G (mem_inter.mp (mem_of_mem_erase zm)).1,pd⟩⟩
      have lo := sum_le_sum pos
      rw [sum_const,Nat.nsmul_eq_mul,mul_one,card_erase_of_mem vt,show T.card=3 from count] at lo
      change (∑ z∈T,(mask G D z).card)≤4 at hi; omega
    · have := small v vd vp vt; omega
  by_contra! h
  by_cases xt : x∈T
  · exact rule yd xd h.2 h.1 xy.symm (fun yt => ind x xt y yt xy)
  · exact rule xd yd h.1 h.2 xy xt

theorem edge_count (count : (mask G (outer G a b) p).card=3) : edgesOn G (outer G a b)=3 := by
  classical
  let D := outer G a b
  let B := D.erase p
  have pd := remote G K
  have ind : Independent G B := fun i im j jm h =>
    (star G K count (mem_of_mem_erase im) (mem_of_mem_erase jm) h).elim (ne_of_mem_erase im) (ne_of_mem_erase jm)
  have vol := volume_union G B {p} (disjoint_singleton_right.mpr (notMem_erase p D))
  have eq : B∪{p}=D := by rw [union_singleton]; exact insert_erase pd
  have near : mask G B p=mask G D p := by
    ext z; simp only [mask,B,mem_inter,mem_erase]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,((G.mem_neighborFinset _ _).mp h.1).ne.symm,h.2⟩⟩
  rw [eq,independent_zero G B ind,independent_zero G {p} (by
    intro i hi j hj; simp only [mem_singleton] at hi hj; subst i; subst j; exact G.loopless.irrefl _),sum_singleton,near,
    show (mask G D p).card=3 from count,show (∑ v∈D,(mask G D v).card)=2*edgesOn G D from FiveHighParts.induced_volume G D] at vol
  change edgesOn G D=3; omega

#print axioms star
#print axioms edge_count
end Erdos23AdjacentNine.ThreeOuterStar15
