import TwoResidual15
open SimpleGraph Finset
open scoped Classical
namespace Erdos23AdjacentNine.ThreeSevenCut15
open TripleWing15 OuterRows15
open private N from Deficit85
open private mask mask_disjoint neighbor_independent Independent from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V) {a b p : V} (K : Config G a b p)
include K

/-- With three residual sevens and the five, the six degrees sum to at
most 42. Four edges cut by an independent set therefore suffice. -/
theorem three {x y z : V} (xd : x∈outer G a b) (yd : y∈outer G a b) (zd : z∈outer G a b)
    (xy : x≠y) (xz : x≠z) (yz : y≠z) (dx : G.degree x=7) (dy : G.degree y=7) (dz : G.degree z=7)
    (I : Finset V) (sub : I⊆outer G a b) (ind : Independent G I) :
    (∑ v∈I,(mask G (outer G a b) v).card)≤3 := by
  classical
  let D := outer G a b
  let T : Finset V := {p,x,y,z}
  have diff {t} (d : G.degree t=7) : p≠t := by intro e; have h := K.dp; rw [e,d] at h; omega
  have pOff : p∉({x,y,z} : Finset V) := by simp [diff dx,diff dy,diff dz]
  have xOff : x∉({y,z} : Finset V) := by simp [xy,xz]
  have td : T⊆D := insert_subset (remote G K) (insert_subset xd (insert_subset yd (singleton_subset_iff.mpr zd)))
  have ts : T.card=4 := by simp only [T,card_insert_of_notMem pOff,card_insert_of_notMem xOff,card_pair yz]
  have hsum := sum_sdiff (f:=fun v => G.degree v) td
  have hi := sum_le_sum (s:=D\T) (fun v _ => K.cap v)
  rw [sum_const,Nat.nsmul_eq_mul,card_sdiff_of_subset td,show D.card=6 from six G K,ts] at hi
  rw [show T={p,x,y,z} from rfl,sum_insert pOff,sum_insert xOff,sum_pair yz,K.dp,dx,dy,dz] at hsum
  change (∑ v∈D\T,G.degree v)+(5+(7+(7+7)))=(∑ v∈D,G.degree v) at hsum
  have ab : Disjoint (N G a) (N G b) := by simpa [mask] using mask_disjoint G K.sat.prop univ K.adj
  obtain ⟨c,h⟩ := WingCut15.flip G (N G a) (N G b) D I ab rfl sub
    (fun i mi j mj => neighbor_independent G K.sat.prop a i j mi mj)
    (fun i mi j mj => neighbor_independent G K.sat.prop b i j mi mj)
  have row (v) (vi : v∈I) : mask G (D\I) v=mask G D v := by
    ext t; exact ⟨fun m => mem_inter.mpr ⟨(mem_inter.mp m).1,(mem_sdiff.mp (mem_inter.mp m).2).1⟩,
      fun m => mem_inter.mpr ⟨(mem_inter.mp m).1,mem_sdiff.mpr ⟨(mem_inter.mp m).2,
        fun ti => ind v vi t ti ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)⟩⟩⟩
  rw [sum_congr rfl (fun v m => congrArg card (row v m))] at h
  have no : ¬lossOn G univ c≤34 := fun hc => K.bad ⟨c,hc⟩
  change (∑ v∈I,(mask G D v).card)≤3; omega

#print axioms three
end Erdos23AdjacentNine.ThreeSevenCut15
