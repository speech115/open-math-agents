import ThreeSevenCut15
open SimpleGraph Finset
open scoped Classical
namespace Erdos23AdjacentNine.TwoOuterLeaf15
open TripleWing15 OuterRows15
open private N symN from Deficit85
open private mask Independent neighbor_independent from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V) {a b p : V} (K : Config G a b p)
include K

theorem pair_bound {s u v} (sd : s∈outer G a b) (ds : G.degree s=7)
    (ud : u∈outer G a b) (vd : v∈outer G a b) (ne : u≠v) (off : ¬G.Adj u v) :
    (mask G (outer G a b) u).card+(mask G (outer G a b) v).card≤4 := by
  have bound := ThreeOuterCut15.four G K s sd ds {u,v} (insert_subset ud (singleton_subset_iff.mpr vd)) (by
    intro i mi j mj; simp only [mem_insert,mem_singleton] at mi mj
    rcases mi with rfl|rfl <;> rcases mj with rfl|rfl <;> first | exact G.loopless.irrefl _ | exact off | exact fun h => off h.symm)
  rwa [sum_pair ne] at bound

/-- A residual vertex outside the closed neighbourhood of p can have
at most one residual neighbour. If it had two, both neighbours would
also have internal degree two, and all three vertices would be sevens.
The stronger cut bound then excludes their independent pair. -/
theorem leaf (two : (mask G (outer G a b) p).card=2) {x t}
    (xd : x∈outer G a b) (xp : x≠p) (non : ¬G.Adj p x) (td : t∈outer G a b) (xt : G.Adj x t) :
    G.degree x=7 ∧ (mask G (outer G a b) x).card=1 := by
  classical
  let D := outer G a b
  let T := mask G D x
  have tm : t∈T := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xt,td⟩
  have dx := (degrees G K xp).resolve_right (by
    intro full
    have iso := WingContact15.isolated G K.sat.prop K.cap K.adj (left G K) (right G K) (six G K) K.bad xd full (by
      intro w m
      have wp : w≠p := fun e => non (e ▸ ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1).symm)
      rcases degrees G K wp with d|d <;> omega)
    exact notMem_empty t (iso ▸ (show t∈mask G (outer G a b) x from tm)))
  have bound := pair_bound G K xd dx (remote G K) xd xp.symm non
  rw [two] at bound; change 2+T.card≤4 at bound
  have pos := card_pos.mpr (show T.Nonempty from ⟨t,tm⟩)
  refine ⟨dx,?_⟩
  change T.card=1
  by_contra wrong
  have tc : T.card=2 := by omega
  obtain ⟨y,z,yz,eq⟩ := card_eq_two.mp tc
  have ym : y∈T := eq.symm ▸ mem_insert_self _ _
  have zm : z∈T := eq.symm ▸ mem_insert_of_mem (mem_singleton_self z)
  have info {v} (vm : v∈T) : G.Adj x v ∧ v∈D ∧ 7≤G.degree v ∧ G.degree v≤5+(mask G D v).card := by
    obtain ⟨vn,vd⟩ := mem_inter.mp vm
    have xv := (G.mem_neighborFinset _ _).mp vn
    have vp : v≠p := fun e => non (e ▸ xv.symm)
    have high := degrees G K vp
    have h := ThreeOuterCut15.adjacent_sum G K xd vd xv
    change G.degree x+G.degree v≤10+T.card+(mask G D v).card at h
    exact ⟨xv,vd,by omega,by omega⟩
  obtain ⟨xy,yd,hy,ly⟩ := info ym
  obtain ⟨xz,zd,hz,lz⟩ := info zm
  have ind : Independent G T := fun i hi j hj => neighbor_independent G K.sat.prop x i j (mem_inter.mp hi).1 (mem_inter.mp hj).1
  have lim := pair_bound G K xd dx yd zd yz (ind y ym z zm)
  change (mask G D y).card+(mask G D z).card≤4 at lim
  have dy : G.degree y=7 := by omega
  have dz : G.degree z=7 := by omega
  have sharper := ThreeSevenCut15.three G K xd yd zd xy.ne xz.ne yz dx dy dz T inter_subset_right ind
  change (∑ v∈T,(mask G D v).card)≤3 at sharper
  rw [eq,sum_pair yz] at sharper; omega

#print axioms pair_bound
#print axioms leaf
end Erdos23AdjacentNine.TwoOuterLeaf15
