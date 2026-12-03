import TwoOuterLeaf15
open SimpleGraph Finset
open scoped Classical
namespace Erdos23AdjacentNine.TwoOuterExcluded15
open TripleWing15 OuterRows15
open FiveTotals16 (edgesOn)
open private N symN from Deficit85
open private mask Independent neighbor_independent volume_union independent_zero FiveHighParts.induced_volume from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem edge_count (D : Finset V) {p} (pd : p∈D) (ind : Independent G (D.erase p)) :
    edgesOn G D=(mask G D p).card := by
  classical
  let B := D.erase p
  have vol := volume_union G B {p} (disjoint_singleton_right.mpr (notMem_erase p D))
  have eq : B∪{p}=D := by rw [union_singleton]; exact insert_erase pd
  have near : mask G B p=mask G D p := by
    ext z; simp only [mask,B,mem_inter,mem_erase]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,((G.mem_neighborFinset _ _).mp h.1).ne.symm,h.2⟩⟩
  rw [eq,independent_zero G B ind,independent_zero G {p} (by
    intro i hi j hj; simp only [mem_singleton] at hi hj; subst i; subst j; exact G.loopless.irrefl _),sum_singleton,near,
    show (∑ v∈D,(mask G D v).card)=2*edgesOn G D from FiveHighParts.induced_volume G D] at vol
  omega

variable {a b p : V} (K : Config G a b p)
include K

/-- An edge avoiding p would join an internal leaf x to a neighbour y
of p of internal degree three. The other leaf z of y then supplies
three sevens x,y,z and four edges cut by the independent set {p,x,z}. -/
theorem not_two (two : (mask G (outer G a b) p).card=2) : False := by
  classical
  let D := outer G a b
  let row := mask G D
  let P := row p
  have pd := remote G K
  have pc : P.card=2 := two
  have pind : Independent G P := fun i hi j hj => neighbor_independent G K.sat.prop p i j (mem_inter.mp hi).1 (mem_inter.mp hj).1
  have no {x y} (xd : x∈D) (yd : y∈D) (xp : x≠p) (yp : y≠p) (xy : G.Adj x y) (non : ¬G.Adj p x) : False := by
    obtain ⟨dx,rx⟩ := TwoOuterLeaf15.leaf G K two xd xp non yd xy
    change (row x).card=1 at rx
    have joint := ThreeOuterCut15.adjacent_sum G K xd yd xy
    change G.degree x+G.degree y≤10+(row x).card+(row y).card at joint
    have high := degrees G K yp
    have minY : 3≤(row y).card := by omega
    have py : G.Adj p y := by
      by_contra non'
      have h := (TwoOuterLeaf15.leaf G K two yd yp non' xd xy.symm).2
      change (row y).card=1 at h; omega
    have ym : y∈P := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr py,yd⟩
    have sum := sum_erase_add P (fun v => (row v).card) ym
    have bound := ThreeOuterCut15.four G K x xd dx P inter_subset_right pind
    change (∑ v∈P,(row v).card)≤4 at bound
    have pos (v) (vm : v∈P.erase y) : 1≤(row v).card := card_pos.mpr ⟨p,mem_inter.mpr ⟨symN G (mem_inter.mp (mem_of_mem_erase vm)).1,pd⟩⟩
    have lo := sum_le_sum pos
    rw [sum_const,Nat.nsmul_eq_mul,mul_one,card_erase_of_mem ym,pc] at lo
    have dy : G.degree y=7 := by omega
    have extra : ¬row y⊆{p,x} := fun sub => by have h := (card_le_card sub).trans_eq (card_pair xp.symm); omega
    obtain ⟨z,zm,off⟩ := not_subset.mp extra
    obtain ⟨zn,zd⟩ := mem_inter.mp zm
    have yz := (G.mem_neighborFinset _ _).mp zn
    have zp : z≠p := fun e => off (mem_insert.mpr (.inl e))
    have zx : z≠x := fun e => off (mem_insert.mpr (.inr (mem_singleton.mpr e)))
    have pz : ¬G.Adj p z := neighbor_independent G K.sat.prop y p z ((G.mem_neighborFinset _ _).mpr py.symm) zn
    obtain ⟨dz,rz⟩ := TwoOuterLeaf15.leaf G K two zd zp pz yd yz.symm
    change (row z).card=1 at rz
    let I : Finset V := {p,x,z}
    have iy : I⊆N G y := insert_subset ((G.mem_neighborFinset _ _).mpr py.symm)
      (insert_subset ((G.mem_neighborFinset _ _).mpr xy.symm) (singleton_subset_iff.mpr zn))
    have cut := ThreeSevenCut15.three G K xd yd zd xy.ne zx.symm yz.ne dx dy dz I
      (insert_subset pd (insert_subset xd (singleton_subset_iff.mpr zd)))
      (fun i hi j hj => neighbor_independent G K.sat.prop y i j (iy hi) (iy hj))
    change (∑ v∈I,(row v).card)≤3 at cut
    rw [show I={p,x,z} from rfl,sum_insert (show p∉({x,z} : Finset V) by simp [xp.symm,zp.symm]),
      sum_pair zx.symm,show (row p).card=2 from two,rx,rz] at cut
    omega
  have ind : Independent G (D.erase p) := by
    intro x xm y ym xy
    by_cases px : G.Adj p x
    · have py := neighbor_independent G K.sat.prop x p y ((G.mem_neighborFinset _ _).mpr px.symm) ((G.mem_neighborFinset _ _).mpr xy)
      exact no (mem_of_mem_erase ym) (mem_of_mem_erase xm) (ne_of_mem_erase ym) (ne_of_mem_erase xm) xy.symm py
    · exact no (mem_of_mem_erase xm) (mem_of_mem_erase ym) (ne_of_mem_erase xm) (ne_of_mem_erase ym) xy px
  have eq := edge_count G D pd ind
  have low := WingsTogether15.three_edges G K
  change 3≤edgesOn G D at low
  change (mask G D p).card=2 at two
  omega

#print axioms not_two
end Erdos23AdjacentNine.TwoOuterExcluded15
