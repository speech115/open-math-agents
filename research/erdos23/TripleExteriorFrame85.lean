import DenseExterior85
import TwinRegion85

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.TripleExteriorFrame85
open FiveTotals16 (edgesOn)
open TwinRegion85 (twins)
open private N symN from Deficit85
open private mask mask_add Independent neighbor_independent independent_zero shift_into
  loss_by_sides FiveHighParts.induced_volume from AdjacentNine
open private crosses from SixBipartition16
open private DenseExterior85.zero from DenseExterior85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

noncomputable abbrev exterior (a : V) := (N G a∪twins G a)ᶜ

structure Frame (A B : Finset V) : Prop where
  dis : Disjoint A B
  sizeA : A.card=8
  sizeB : B.card=11
  initial : lossOn G univ (fun x => decide (x∈A))=2*edgesOn G B
  degreeB : ∀ x∈B,G.degree x=(mask G A x).card+(mask G B x).card
  degreeA : ∀ x∈A,G.degree x=3+(mask G B x).card
  sumA : (∑ x∈A,G.degree x)+edgesOn G B=85
  sumB : (∑ x∈B,G.degree x)=61+edgesOn G B

/-- Edge accounting for the triple, its common neighbours and the exterior. -/
theorem frame (tri : G.CliqueFree 3) (order : Fintype.card V=22) (mass : G.edgeFinset.card=85)
    (a : V) (deg : G.degree a=8) (three : (twins G a).card=3) : Frame G (N G a) (exterior G a) := by
  classical
  let A := N G a
  let T := twins G a
  let B := exterior G a
  have ac : A.card=8 := (G.card_neighborFinset_eq_degree _).trans deg
  have tc : T.card=3 := three
  have row {t} (h : t∈T) : N G t=A := (mem_filter.mp h).2
  have atd : Disjoint A T := disjoint_left.mpr fun x h t =>
    G.loopless.irrefl x ((G.mem_neighborFinset x x).mp ((row t).symm ▸ h : x∈N G x))
  have sep : Disjoint (A∪T) B := disjoint_compl_right
  have ab := sep.mono_left (show A⊆A∪T from subset_union_left)
  have tb := sep.mono_left (show T⊆A∪T from subset_union_right)
  have all : (A∪T)∪B=univ := union_compl _
  have rest : T∪B=Aᶜ := by
    ext x
    by_cases ax : x∈A <;> by_cases tx : x∈T
    · exact False.elim (disjoint_left.mp atd ax tx)
    all_goals (simp [B,A,T] at ax tx ⊢; tauto)
  have ia : Independent G A := fun x hx y hy => neighbor_independent G tri a x y hx hy
  have it : Independent G T := fun x hx y hy e => disjoint_left.mp atd
    (row hx ▸ (G.mem_neighborFinset x y).mpr e : y∈A) hy
  have noT (x) (xb : x∈B) : mask G T x=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro t h
    have mem := mem_inter.mp h
    exact disjoint_left.mp ab (row mem.2 ▸ symN G mem.1 : x∈A) xb
  have isT (x) (xa : x∈A) : mask G T x=T := by
    apply Subset.antisymm inter_subset_right
    intro t ht
    exact mem_inter.mpr ⟨symN G ((row ht).symm ▸ xa : x∈N G t),ht⟩
  have degrees (x) : G.degree x=(mask G A x).card+(mask G T x).card+(mask G B x).card := by
    rw [←mask_add G x A T atd,←mask_add G x (A∪T) B sep,all]; simp [mask]
  have da (x) (xa : x∈A) : G.degree x=3+(mask G B x).card := by
    have na : mask G A x=∅ := eq_empty_iff_forall_notMem.mpr fun y h =>
      ia x xa y (mem_inter.mp h).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1)
    simpa only [na,isT x xa,card_empty,zero_add,tc] using degrees x
  have inRest : edgesOn G Aᶜ=edgesOn G B := by
    rw [←rest,PairTransversal15.edge_union G T B tb,DenseExterior85.zero G T it]
    rw [sum_eq_zero (fun x hx => by rw [noT x hx,card_empty])]; omega
  have vol (S : Finset V) : (∑ x∈S,(mask G S x).card)=2*edgesOn G S := FiveHighParts.induced_volume G S
  have init := loss_by_sides G A
  rw [independent_zero G A ia,vol,inRest,zero_add] at init
  have tot := vol univ
  simp only [mask,inter_univ,G.card_neighborFinset_eq_degree,G.sum_degrees_eq_twice_card_edges,mass] at tot
  have edge := PairTransversal15.edge_union G Aᶜ A disjoint_compl_left
  have aall : Aᶜ∪A=univ := by rw [union_comm,union_compl]
  have na (x) (xa : x∈A) : mask G Aᶜ x=N G x := by
    apply Subset.antisymm inter_subset_left
    intro y hy; exact mem_inter.mpr ⟨hy,mem_compl.mpr (fun ya => ia x xa y ya ((G.mem_neighborFinset _ _).mp hy))⟩
  rw [aall,inRest,DenseExterior85.zero G A ia,sum_congr rfl (fun x hx =>
    show (mask G Aᶜ x).card=G.degree x by rw [na x hx]; exact G.card_neighborFinset_eq_degree x)] at edge
  have sumA : (∑ x∈A,G.degree x)+edgesOn G B=85 := by omega
  have dt (x) (xt : x∈T) : G.degree x=8 := by rw [←G.card_neighborFinset_eq_degree]; exact (congrArg Finset.card (row xt)).trans ac
  have total := G.sum_degrees_eq_twice_card_edges
  rw [←all,sum_union sep,sum_union atd,sum_congr rfl dt,sum_const,Nat.nsmul_eq_mul,tc,mass] at total
  have size := card_union_of_disjoint sep
  rw [all,card_univ,order,card_union_of_disjoint atd,ac,tc] at size
  change Frame G A B
  refine ⟨ab,ac,by omega,init,?_,da,sumA,by omega⟩
  intro x hx; simpa only [noT x hx,card_empty,add_zero] using degrees x

/-- The exterior has between 21 and 27 edges under the global degree cap. -/
theorem range {A B : Finset V} (F : Frame G A B) (cap : ∀ x,G.degree x≤8) :
    21≤edgesOn G B ∧ edgesOn G B≤27 := by
  have bound (S : Finset V) : (∑ x∈S,G.degree x)≤S.card*8 := by
    simpa only [sum_const,Nat.nsmul_eq_mul] using sum_le_sum (s:=S) (fun x _ => cap x)
  have ha := bound A; have hb := bound B
  rw [F.sizeA] at ha; rw [F.sizeB] at hb
  have := F.sumA; have := F.sumB; omega

/-- Exact cost of moving an independent exterior set onto the common-neighbour side. -/
theorem shore_exact {A B : Finset V} (F : Frame G A B)
    (P : Finset V) (sub : P⊆B) (ind : Independent G P) :
    lossOn G univ (fun x => decide (x∈A∪P))+2*edgesOn G B=2*(∑ x∈P,G.degree x)+4*edgesOn G (B\P) := by
  classical
  let Q := B\P
  have cov : P∪Q=B := union_sdiff_of_subset sub
  have sep : Disjoint P Q := disjoint_sdiff_self_right
  have pq := PairTransversal15.edge_union G Q P sep.symm
  rw [union_comm Q P,cov,DenseExterior85.zero G P ind] at pq
  have mb (x) (hx : x∈P) : mask G B x=mask G Q x := cov ▸ crosses G P Q ind x hx
  have degrees := sum_congr (s₁:=P) rfl fun x hx => (F.degreeB x (sub hx)).trans (by rw [mb x hx])
  rw [sum_add_distrib] at degrees
  have move := shift_into G A P (F.dis.mono_right sub) ind
  rw [F.initial] at move
  change _=2*(∑ x∈P,G.degree x)+4*edgesOn G Q
  omega

/-- The degree cap gives a bound depending only on the size of the
independent set and the edges of its complement inside the exterior. -/
theorem shore {A B : Finset V} (F : Frame G A B) (cap : ∀ x,G.degree x≤8)
    (P : Finset V) (sub : P⊆B) (ind : Independent G P) :
    lossOn G univ (fun x => decide (x∈A∪P))+2*edgesOn G B≤16*P.card+4*edgesOn G (B\P) := by
  rw [shore_exact G F P sub ind]
  have bound := sum_le_sum (s:=P) (fun x _ => cap x)
  rw [sum_const,Nat.nsmul_eq_mul] at bound
  omega

#print axioms frame
#print axioms range
#print axioms shore_exact
#print axioms shore
end Erdos23AdjacentNine.TripleExteriorFrame85
