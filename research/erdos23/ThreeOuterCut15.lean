import TwoOrThree15
open SimpleGraph Finset
open scoped Classical
namespace Erdos23AdjacentNine.ThreeOuterCut15
open TripleWing15 OuterRows15
open private N from Deficit85
open private mask mask_add mask_disjoint neighbor_independent Independent from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V) {a b p : V} (K : Config G a b p)
include K

/-- Once a residual seven is present, any independent subset of the
residual six-set cuts at most four residual edges in an obstruction. -/
theorem four (x : V) (xd : x∈outer G a b) (dx : G.degree x=7) (I : Finset V)
    (sub : I⊆outer G a b) (ind : Independent G I) : (∑ v∈I,(mask G (outer G a b) v).card)≤4 := by
  classical
  let D := outer G a b
  let T : Finset V := {p,x}
  have ne : p≠x := by intro e; have d := K.dp; rw [e,dx] at d; omega
  have td : T⊆D := insert_subset (remote G K) (singleton_subset_iff.mpr xd)
  have hsum := sum_sdiff (f:=fun v => G.degree v) td
  have bound := sum_le_sum (s:=D\T) (fun v _ => K.cap v)
  rw [sum_const,Nat.nsmul_eq_mul,card_sdiff_of_subset td,show D.card=6 from six G K,show T.card=2 from card_pair ne] at bound
  rw [show T={p,x} from rfl,sum_pair ne,K.dp,dx] at hsum
  change (∑ v∈D\T,G.degree v)+(5+7)=(∑ v∈D,G.degree v) at hsum
  have ab : Disjoint (N G a) (N G b) := by simpa [mask] using mask_disjoint G K.sat.prop univ K.adj
  obtain ⟨c,h⟩ := WingCut15.flip G (N G a) (N G b) D I ab rfl sub
    (fun i hi j hj => neighbor_independent G K.sat.prop a i j hi hj)
    (fun i hi j hj => neighbor_independent G K.sat.prop b i j hi hj)
  have drop (v) (vi : v∈I) : mask G (D\I) v=mask G D v := by
    ext z; exact ⟨fun m => mem_inter.mpr ⟨(mem_inter.mp m).1,(mem_sdiff.mp (mem_inter.mp m).2).1⟩,
      fun m => mem_inter.mpr ⟨(mem_inter.mp m).1,mem_sdiff.mpr ⟨(mem_inter.mp m).2,
        fun zi => ind v vi z zi ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)⟩⟩⟩
  rw [sum_congr rfl (fun v vm => congrArg card (drop v vm))] at h
  have no : ¬lossOn G univ c≤34 := fun hc => K.bad ⟨c,hc⟩
  change (∑ v∈I,(mask G D v).card)≤4; omega

/-- Along any residual edge, the two wing neighbourhoods are disjoint
subsets of the same ten-set. -/
theorem adjacent_sum {x y} (xd : x∈outer G a b) (yd : y∈outer G a b) (xy : G.Adj x y) :
    G.degree x+G.degree y≤10+(mask G (outer G a b) x).card+(mask G (outer G a b) y).card := by
  let D := outer G a b
  let W := wings G a b
  have part (v) (vd : v∈D) : G.degree v=(mask G W v).card+(mask G D v).card := by
    have h := (left G K).outerDegree v vd
    rw [←mask_add G v _ _ (separated G K)] at h; exact h
  have sum := card_le_card (show mask G W x∪mask G W y⊆W from union_subset inter_subset_right inter_subset_right)
  rw [card_union_of_disjoint (mask_disjoint G K.sat.prop W xy),ten G K] at sum
  rw [part x xd,part y yd]; change _≤10+(mask G D x).card+(mask G D y).card; omega

#print axioms four
#print axioms adjacent_sum
end Erdos23AdjacentNine.ThreeOuterCut15
