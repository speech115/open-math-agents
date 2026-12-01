import PentagonBridge
import Mathlib.Algebra.BigOperators.Fin

/-! A thirteen-edge residual between adjacent degree-seven roots is bipartite.

In a putative pentagon blow-up, write a(i) and b(i) for the numbers of
neighbors of residual vertex i in the two six-vertex sides. Every central
vertex has degree eight. If its residual neighborhood is S, it misses
exactly |S|-1 vertices on the other side, including all the neighbors
on that side of each i in S. Thus S is independent and b(i)<|S| for
every i in S. When a(i)+a(j)<6 some such S avoids both i and j.

For each of the two possible blow-ups, the finite lemmas below enumerate
these independent sets and extract necessary inequalities. The total
of the sixteen counts is at least 36, contradicting those inequalities.
-/
open Finset SimpleGraph
set_option synthInstance.maxSize 8000
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
namespace Erdos23AdjacentNine
open private neighbor_independent residual_edge_frame mask_disjoint from AdjacentNine
open private root_sides from BicliqueRoot
open FullCycle
namespace ResidualSupports

def labels (which : Bool) : Fin 8 → Fin 5 :=
  if which then ![0,1,2,2,3,3,4,4] else ![0,1,2,2,2,3,3,4]

private def Free (lab : Fin 8 → Fin 5) (S : Finset (Fin 8)) : Bool :=
  decide (∀ i∈S,∀ j∈S,step (lab i) (lab j)=false)

private def Allowed (lab : Fin 8 → Fin 5) (b : Fin 8 → ℕ) (S : Finset (Fin 8)) : Prop :=
  S.Nonempty ∧ Free lab S=true ∧ ∀ i∈S,b i<S.card

private def demand (lab : Fin 8 → Fin 5) (a b : Fin 8 → ℕ) : Prop :=
  (∀ i,∃ S : Finset (Fin 8),i∈S ∧ Allowed lab b S) ∧
  ∀ i j,a i+a j<6 → ∃ S : Finset (Fin 8),i∉S ∧ j∉S ∧ Allowed lab b S

private def residualDegree (lab : Fin 8 → Fin 5) (i : Fin 8) :=
  (univ.filter (fun j => step (lab i) (lab j)=true)).card

private def ceiling (which : Bool) : Fin 8 → ℕ :=
  if which then ![2,2,3,3,2,2,3,3] else ![3,2,3,3,3,2,2,3]

private theorem maxSupport : ∀ w (S : Finset (Fin 8)),Free (labels w) S=true →
    ∀ i∈S,S.card≤ceiling w i+1 := by decide

private theorem bounds (w : Bool) (a b : Fin 8 → ℕ) (d : demand (labels w) a b) (i : Fin 8) : b i≤ceiling w i := by
  obtain ⟨S,im,_,f,h⟩ := d.1 i
  have := h i im
  have := maxSupport w S f i im
  omega

-- If fewer than six rows meet the selected pair, a row disjoint from it
-- must have one of these small opposite-side column counts.
private theorem first_pair_46 (a b : Fin 8 → ℕ) (pos : ∀ i,1≤b i)
    (d : demand (labels false) a b) :
    6≤a 4+a 6 ∨ (b 0≤1 ∧ b 2≤1) ∨ (b 0≤1 ∧ b 3≤1) ∨ (b 0≤1 ∧ b 5≤1) ∨ (b 0≤2 ∧ b 2≤2 ∧ b 3≤2) ∨ (b 1≤1 ∧ b 5≤1) ∨ (b 1≤1 ∧ b 7≤1) ∨ (b 2≤1 ∧ b 3≤1) ∨ (b 2≤1 ∧ b 7≤1) ∨ (b 2≤2 ∧ b 3≤2 ∧ b 7≤2) ∨ (b 3≤1 ∧ b 7≤1) := by
  by_cases high : 6≤a 4+a 6
  · exact Or.inl high
  right
  obtain ⟨S,sx,sy,ne,free,limit⟩ := d.2 4 6 (by omega)
  obtain ⟨i,im⟩ := ne
  have large : 2≤S.card := by have := pos i; have := limit i im; omega
  have cover : ∀ R : Finset (Fin 8), 4∉R → 6∉R → Free (labels false) R=true → 2≤R.card →
      (0∈R ∧ R.card≤2 ∧ 2∈R ∧ R.card≤2) ∨ (0∈R ∧ R.card≤2 ∧ 3∈R ∧ R.card≤2) ∨ (0∈R ∧ R.card≤2 ∧ 5∈R ∧ R.card≤2) ∨ (0∈R ∧ R.card≤3 ∧ 2∈R ∧ R.card≤3 ∧ 3∈R ∧ R.card≤3) ∨ (1∈R ∧ R.card≤2 ∧ 5∈R ∧ R.card≤2) ∨ (1∈R ∧ R.card≤2 ∧ 7∈R ∧ R.card≤2) ∨ (2∈R ∧ R.card≤2 ∧ 3∈R ∧ R.card≤2) ∨ (2∈R ∧ R.card≤2 ∧ 7∈R ∧ R.card≤2) ∨ (2∈R ∧ R.card≤3 ∧ 3∈R ∧ R.card≤3 ∧ 7∈R ∧ R.card≤3) ∨ (3∈R ∧ R.card≤2 ∧ 7∈R ∧ R.card≤2) := by decide
  have h := cover S sx sy free large
  rcases h with ⟨hm0,hc0,hm1,hc1⟩|⟨hm0,hc0,hm1,hc1⟩|⟨hm0,hc0,hm1,hc1⟩|⟨hm0,hc0,hm1,hc1,hm2,hc2⟩|⟨hm0,hc0,hm1,hc1⟩|⟨hm0,hc0,hm1,hc1⟩|⟨hm0,hc0,hm1,hc1⟩|⟨hm0,hc0,hm1,hc1⟩|⟨hm0,hc0,hm1,hc1,hm2,hc2⟩|⟨hm0,hc0,hm1,hc1⟩
  · left; refine ⟨?_ ,?_ ⟩
    · have := limit 0 hm0; omega
    · have := limit 2 hm1; omega
  · right; left; refine ⟨?_ ,?_ ⟩
    · have := limit 0 hm0; omega
    · have := limit 3 hm1; omega
  · right; right; left; refine ⟨?_ ,?_ ⟩
    · have := limit 0 hm0; omega
    · have := limit 5 hm1; omega
  · right; right; right; left; refine ⟨?_ ,?_ ,?_ ⟩
    · have := limit 0 hm0; omega
    · have := limit 2 hm1; omega
    · have := limit 3 hm2; omega
  · right; right; right; right; left; refine ⟨?_ ,?_ ⟩
    · have := limit 1 hm0; omega
    · have := limit 5 hm1; omega
  · right; right; right; right; right; left; refine ⟨?_ ,?_ ⟩
    · have := limit 1 hm0; omega
    · have := limit 7 hm1; omega
  · right; right; right; right; right; right; left; refine ⟨?_ ,?_ ⟩
    · have := limit 2 hm0; omega
    · have := limit 3 hm1; omega
  · right; right; right; right; right; right; right; left; refine ⟨?_ ,?_ ⟩
    · have := limit 2 hm0; omega
    · have := limit 7 hm1; omega
  · right; right; right; right; right; right; right; right; left; refine ⟨?_ ,?_ ,?_ ⟩
    · have := limit 2 hm0; omega
    · have := limit 3 hm1; omega
    · have := limit 7 hm2; omega
  · right; right; right; right; right; right; right; right; right; refine ⟨?_ ,?_ ⟩
    · have := limit 3 hm0; omega
    · have := limit 7 hm1; omega

-- If fewer than six rows meet the selected pair, a row disjoint from it
-- must have one of these small opposite-side column counts.
private theorem first_pair_12 (a b : Fin 8 → ℕ) (pos : ∀ i,1≤b i)
    (d : demand (labels false) a b) :
    6≤a 1+a 2 ∨ (b 0≤2) ∨ (b 3≤1 ∧ b 4≤1) ∨ (b 3≤1 ∧ b 7≤1) ∨ (b 3≤2 ∧ b 4≤2 ∧ b 7≤2) ∨ (b 4≤1 ∧ b 7≤1) ∨ (b 5≤1 ∧ b 6≤1) := by
  by_cases high : 6≤a 1+a 2
  · exact Or.inl high
  right
  obtain ⟨S,sx,sy,ne,free,limit⟩ := d.2 1 2 (by omega)
  obtain ⟨i,im⟩ := ne
  have large : 2≤S.card := by have := pos i; have := limit i im; omega
  have cover : ∀ R : Finset (Fin 8), 1∉R → 2∉R → Free (labels false) R=true → 2≤R.card →
      (0∈R ∧ R.card≤3) ∨ (3∈R ∧ R.card≤2 ∧ 4∈R ∧ R.card≤2) ∨ (3∈R ∧ R.card≤2 ∧ 7∈R ∧ R.card≤2) ∨ (3∈R ∧ R.card≤3 ∧ 4∈R ∧ R.card≤3 ∧ 7∈R ∧ R.card≤3) ∨ (4∈R ∧ R.card≤2 ∧ 7∈R ∧ R.card≤2) ∨ (5∈R ∧ R.card≤2 ∧ 6∈R ∧ R.card≤2) := by decide
  have h := cover S sx sy free large
  rcases h with ⟨hm0,hc0⟩|⟨hm0,hc0,hm1,hc1⟩|⟨hm0,hc0,hm1,hc1⟩|⟨hm0,hc0,hm1,hc1,hm2,hc2⟩|⟨hm0,hc0,hm1,hc1⟩|⟨hm0,hc0,hm1,hc1⟩
  · left; have := limit 0 hm0; omega
  · right; left; refine ⟨?_ ,?_ ⟩
    · have := limit 3 hm0; omega
    · have := limit 4 hm1; omega
  · right; right; left; refine ⟨?_ ,?_ ⟩
    · have := limit 3 hm0; omega
    · have := limit 7 hm1; omega
  · right; right; right; left; refine ⟨?_ ,?_ ,?_ ⟩
    · have := limit 3 hm0; omega
    · have := limit 4 hm1; omega
    · have := limit 7 hm2; omega
  · right; right; right; right; left; refine ⟨?_ ,?_ ⟩
    · have := limit 4 hm0; omega
    · have := limit 7 hm1; omega
  · right; right; right; right; right; refine ⟨?_ ,?_ ⟩
    · have := limit 5 hm0; omega
    · have := limit 6 hm1; omega

private theorem first_impossible (a b : Fin 8 → ℕ)
    (posA : ∀ i,1≤a i) (posB : ∀ i,1≤b i)
    (da : demand (labels false) a b) (db : demand (labels false) b a)
    (cap : ∀ i,a i+b i+residualDegree (labels false) i≤8)
    (total : 36≤∑ i,(a i+b i)) : False := by
  have u0 : a 0≤3 := bounds false b a db 0
  have v0 : b 0≤3 := bounds false a b da 0
  have c0 := cap 0
  have val0 : residualDegree (labels false) 0=2 := by decide
  rw [val0] at c0
  have u1 : a 1≤2 := bounds false b a db 1
  have v1 : b 1≤2 := bounds false a b da 1
  have c1 := cap 1
  have val1 : residualDegree (labels false) 1=4 := by decide
  rw [val1] at c1
  have u2 : a 2≤3 := bounds false b a db 2
  have v2 : b 2≤3 := bounds false a b da 2
  have c2 := cap 2
  have val2 : residualDegree (labels false) 2=3 := by decide
  rw [val2] at c2
  have u3 : a 3≤3 := bounds false b a db 3
  have v3 : b 3≤3 := bounds false a b da 3
  have c3 := cap 3
  have val3 : residualDegree (labels false) 3=3 := by decide
  rw [val3] at c3
  have u4 : a 4≤3 := bounds false b a db 4
  have v4 : b 4≤3 := bounds false a b da 4
  have c4 := cap 4
  have val4 : residualDegree (labels false) 4=3 := by decide
  rw [val4] at c4
  have u5 : a 5≤2 := bounds false b a db 5
  have v5 : b 5≤2 := bounds false a b da 5
  have c5 := cap 5
  have val5 : residualDegree (labels false) 5=4 := by decide
  rw [val5] at c5
  have u6 : a 6≤2 := bounds false b a db 6
  have v6 : b 6≤2 := bounds false a b da 6
  have c6 := cap 6
  have val6 : residualDegree (labels false) 6=4 := by decide
  rw [val6] at c6
  have u7 : a 7≤3 := bounds false b a db 7
  have v7 : b 7≤3 := bounds false a b da 7
  have c7 := cap 7
  have val7 : residualDegree (labels false) 7=3 := by decide
  rw [val7] at c7
  have sum : ∀ g : Fin 8 → ℕ,(∑ i,g i)=g 0+g 1+g 2+g 3+g 4+g 5+g 6+g 7 := by
    intro g
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,←add_assoc]
    rfl
  rw [sum] at total
  have h46 := first_pair_46 a b posB da
  have g46 := first_pair_46 b a posA db
  have h12 := first_pair_12 a b posB da
  have g12 := first_pair_12 b a posA db
  omega

-- If fewer than six rows meet the selected pair, a row disjoint from it
-- must have one of these small opposite-side column counts.
private theorem second_pair_24 (a b : Fin 8 → ℕ) (pos : ∀ i,1≤b i)
    (d : demand (labels true) a b) :
    6≤a 2+a 4 ∨ (b 0≤1 ∧ b 3≤1) ∨ (b 0≤1 ∧ b 5≤1) ∨ (b 1≤1 ∧ b 5≤1) ∨ (b 1≤1 ∧ b 6≤1) ∨ (b 1≤1 ∧ b 7≤1) ∨ (b 3≤1 ∧ b 6≤1) ∨ (b 3≤1 ∧ b 7≤1) ∨ (b 6≤2 ∧ b 7≤2) := by
  by_cases high : 6≤a 2+a 4
  · exact Or.inl high
  right
  obtain ⟨S,sx,sy,ne,free,limit⟩ := d.2 2 4 (by omega)
  obtain ⟨i,im⟩ := ne
  have large : 2≤S.card := by have := pos i; have := limit i im; omega
  have cover : ∀ R : Finset (Fin 8), 2∉R → 4∉R → Free (labels true) R=true → 2≤R.card →
      (0∈R ∧ R.card≤2 ∧ 3∈R ∧ R.card≤2) ∨ (0∈R ∧ R.card≤2 ∧ 5∈R ∧ R.card≤2) ∨ (1∈R ∧ R.card≤2 ∧ 5∈R ∧ R.card≤2) ∨ (1∈R ∧ R.card≤2 ∧ 6∈R ∧ R.card≤2) ∨ (1∈R ∧ R.card≤2 ∧ 7∈R ∧ R.card≤2) ∨ (3∈R ∧ R.card≤2 ∧ 6∈R ∧ R.card≤2) ∨ (3∈R ∧ R.card≤2 ∧ 7∈R ∧ R.card≤2) ∨ (6∈R ∧ R.card≤3 ∧ 7∈R ∧ R.card≤3) := by decide
  have h := cover S sx sy free large
  rcases h with ⟨hm0,hc0,hm1,hc1⟩|⟨hm0,hc0,hm1,hc1⟩|⟨hm0,hc0,hm1,hc1⟩|⟨hm0,hc0,hm1,hc1⟩|⟨hm0,hc0,hm1,hc1⟩|⟨hm0,hc0,hm1,hc1⟩|⟨hm0,hc0,hm1,hc1⟩|⟨hm0,hc0,hm1,hc1⟩
  · left; refine ⟨?_ ,?_ ⟩
    · have := limit 0 hm0; omega
    · have := limit 3 hm1; omega
  · right; left; refine ⟨?_ ,?_ ⟩
    · have := limit 0 hm0; omega
    · have := limit 5 hm1; omega
  · right; right; left; refine ⟨?_ ,?_ ⟩
    · have := limit 1 hm0; omega
    · have := limit 5 hm1; omega
  · right; right; right; left; refine ⟨?_ ,?_ ⟩
    · have := limit 1 hm0; omega
    · have := limit 6 hm1; omega
  · right; right; right; right; left; refine ⟨?_ ,?_ ⟩
    · have := limit 1 hm0; omega
    · have := limit 7 hm1; omega
  · right; right; right; right; right; left; refine ⟨?_ ,?_ ⟩
    · have := limit 3 hm0; omega
    · have := limit 6 hm1; omega
  · right; right; right; right; right; right; left; refine ⟨?_ ,?_ ⟩
    · have := limit 3 hm0; omega
    · have := limit 7 hm1; omega
  · right; right; right; right; right; right; right; refine ⟨?_ ,?_ ⟩
    · have := limit 6 hm0; omega
    · have := limit 7 hm1; omega

private theorem second_impossible (a b : Fin 8 → ℕ)
    (posA : ∀ i,1≤a i) (posB : ∀ i,1≤b i)
    (da : demand (labels true) a b) (db : demand (labels true) b a)
    (cap : ∀ i,a i+b i+residualDegree (labels true) i≤8)
    (total : 36≤∑ i,(a i+b i)) : False := by
  have u0 : a 0≤2 := bounds true b a db 0
  have v0 : b 0≤2 := bounds true a b da 0
  have c0 := cap 0
  have val0 : residualDegree (labels true) 0=3 := by decide
  rw [val0] at c0
  have u1 : a 1≤2 := bounds true b a db 1
  have v1 : b 1≤2 := bounds true a b da 1
  have c1 := cap 1
  have val1 : residualDegree (labels true) 1=3 := by decide
  rw [val1] at c1
  have u2 : a 2≤3 := bounds true b a db 2
  have v2 : b 2≤3 := bounds true a b da 2
  have c2 := cap 2
  have val2 : residualDegree (labels true) 2=3 := by decide
  rw [val2] at c2
  have u3 : a 3≤3 := bounds true b a db 3
  have v3 : b 3≤3 := bounds true a b da 3
  have c3 := cap 3
  have val3 : residualDegree (labels true) 3=3 := by decide
  rw [val3] at c3
  have u4 : a 4≤2 := bounds true b a db 4
  have v4 : b 4≤2 := bounds true a b da 4
  have c4 := cap 4
  have val4 : residualDegree (labels true) 4=4 := by decide
  rw [val4] at c4
  have u5 : a 5≤2 := bounds true b a db 5
  have v5 : b 5≤2 := bounds true a b da 5
  have c5 := cap 5
  have val5 : residualDegree (labels true) 5=4 := by decide
  rw [val5] at c5
  have u6 : a 6≤3 := bounds true b a db 6
  have v6 : b 6≤3 := bounds true a b da 6
  have c6 := cap 6
  have val6 : residualDegree (labels true) 6=3 := by decide
  rw [val6] at c6
  have u7 : a 7≤3 := bounds true b a db 7
  have v7 : b 7≤3 := bounds true a b da 7
  have c7 := cap 7
  have val7 : residualDegree (labels true) 7=3 := by decide
  rw [val7] at c7
  have sum : ∀ g : Fin 8 → ℕ,(∑ i,g i)=g 0+g 1+g 2+g 3+g 4+g 5+g 6+g 7 := by
    intro g
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,←add_assoc]
    rfl
  rw [sum] at total
  have h24 := second_pair_24 a b posB da
  have g24 := second_pair_24 b a posA db
  omega

private def oldIndex (r : Fin 5) (rev : Bool) (i : Fin 5) := if rev then r-i else i-r

private theorem class_counts : ∀ (w : Bool) (r : Fin 5) (rev : Bool) (i : Fin 5),
    (univ.filter (fun k : Fin 8 => oldIndex r rev (labels w k)=i)).card=
    (if w then (![1,1,2,2,2] : Fin 5 → ℕ) else ![1,1,3,2,1]) (if rev then r-i else r+i) := by decide

private theorem cycle_invariant : ∀ r rev i j,step (oldIndex r rev i) (oldIndex r rev j)=step i j := by decide

private theorem degree_sum : ∀ w,(∑ i,residualDegree (labels w) i)=26 := by decide

open scoped Classical
open private mask mask_add from AdjacentNine
open private nonroot_budget from FullCycle
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem number_residual (F : Finset V) (ht : G.CliqueFree 3) (fc : F.card=8)
    (size : (G.induce (F:Set V)).edgeFinset.card=13)
    (no : ¬∃ r∈F,∃ s∈F,G.Adj r s ∧ (G.neighborFinset r∩F)∪(G.neighborFinset s∩F)=F) :
    ∃ w : Bool,∃ e : Fin 8 ≃ ↥F,∀ i j,G.Adj (e i).1 (e j).1 ↔ step (labels w i) (labels w j)=true := by
  classical
  obtain ⟨lab,shape,w,r,rev,ww⟩ := thirteen_two_pentagons G ht F fc size no
  let f (i : Fin 8) := oldIndex r rev (labels w i)
  let g (x : ↥F) := lab x.1
  have cardinal (i : Fin 5) : Fintype.card {k // f k=i}=Fintype.card {x // g x=i} := by
    let peel : {x // g x=i} ≃ ↥(F.filter (fun z => lab z=i)) :=
      { toFun := fun x => ⟨x.1.1,mem_filter.mpr ⟨x.1.2,x.2⟩⟩
        invFun := fun x => ⟨⟨x.1,(mem_filter.mp x.2).1⟩,(mem_filter.mp x.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr peel,Fintype.card_coe,ww,Fintype.card_subtype]
    exact class_counts w r rev i
  let fibers := fun i => Fintype.equivOfCardEq (cardinal i)
  let e := Equiv.ofFiberEquiv fibers
  have tag (i) : lab (e i).1=f i := Equiv.ofFiberEquiv_map fibers i
  refine ⟨w,e,?_⟩
  intro i j
  have h : G.Adj (e i).1 (e j).1 ↔ step (lab (e i).1) (lab (e j).1)=true := by
    simpa [step] using shape _ (e i).2 _ (e j).2
  simpa only [tag,f,cycle_invariant] using h

omit [Fintype V] in
private theorem common_neighbor (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    {x y : V} (ne : x≠y) (gap : ¬G.Adj x y) : ∃ z,G.Adj x z ∧ G.Adj y z := by
  obtain ⟨s,hi,hj,ci,cj⟩ := exists_of_maximal_cliqueFree_not_adj (n:=2) sat ne gap
  have one : s.card=1 := by have h := ci.2; rw [card_insert_of_notMem hi] at h; omega
  obtain ⟨z,rfl⟩ := card_eq_one.mp one
  exact ⟨z,ci.1 (by simp) (by simp) (by simpa using hi),cj.1 (by simp) (by simp) (by simpa using hj)⟩

private theorem row_card {F : Finset V} (e : Fin 8 ≃ ↥F) (z : V) :
    (univ.filter (fun i => G.Adj z (e i).1)).card=(G.neighborFinset z∩F).card := by
  classical
  let h : Fin 8 ↪ V := e.toEmbedding.trans (Function.Embedding.subtype _)
  have same : (univ.filter (fun i => G.Adj z (e i).1)).map h=G.neighborFinset z∩F := by
    ext x
    constructor
    · intro m
      obtain ⟨i,im,rfl⟩ := mem_map.mp m
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (mem_filter.mp im).2,(e i).2⟩
    · intro m
      obtain ⟨adj,xf⟩ := mem_inter.mp m
      let y : ↥F := ⟨x,xf⟩
      have hy : e (e.symm y)=y := e.apply_symm_apply y
      exact mem_map.mpr ⟨e.symm y,mem_filter.mpr ⟨mem_univ _,by rw [hy]; exact (G.mem_neighborFinset _ _).mp adj⟩,
        congrArg Subtype.val hy⟩
  rw [←same,card_map]

private theorem side_demand (ht : G.CliqueFree 3) {F : Finset V} (e : Fin 8 ≃ ↥F) (w : Bool)
    (adj : ∀ i j,G.Adj (e i).1 (e j).1 ↔ step (labels w i) (labels w j)=true)
    (P Q : Finset V) (six : P.card=6)
    (hit : ∀ i,(G.neighborFinset (e i).1∩P).Nonempty)
    (row : ∀ z∈P,(Q\G.neighborFinset z).card+1=(G.neighborFinset z∩F).card) :
    demand (labels w) (fun i => (G.neighborFinset (e i).1∩P).card)
      (fun i => (G.neighborFinset (e i).1∩Q).card) := by
  classical
  let S (z : V) := univ.filter fun i => G.Adj z (e i).1
  have allowed (z) (zm : z∈P) : Allowed (labels w) (fun i => (G.neighborFinset (e i).1∩Q).card) (S z) := by
    have rc := row z zm
    have sc : (S z).card=(G.neighborFinset z∩F).card := row_card G e z
    refine ⟨card_pos.mp (by omega),?_,?_⟩
    · apply decide_eq_true
      intro i im j jm
      have iz := (mem_filter.mp im).2
      have jz := (mem_filter.mp jm).2
      cases val : step (labels w i) (labels w j) with
      | false => rfl
      | true => exact False.elim (neighbor_independent G ht z _ _ ((G.mem_neighborFinset _ _).mpr iz)
          ((G.mem_neighborFinset _ _).mpr jz) ((adj i j).mpr val))
    · intro i im
      have iz := (mem_filter.mp im).2
      have sub : G.neighborFinset (e i).1∩Q ⊆ Q\G.neighborFinset z := by
        intro y ym
        obtain ⟨iy,yq⟩ := mem_inter.mp ym
        exact mem_sdiff.mpr ⟨yq,fun yz => neighbor_independent G ht z _ _ ((G.mem_neighborFinset _ _).mpr iz) yz
          ((G.mem_neighborFinset _ _).mp iy)⟩
      have := card_le_card sub
      change (G.neighborFinset (e i).1∩Q).card<(S z).card
      omega
  constructor
  · intro i
    obtain ⟨z,zm⟩ := hit i
    obtain ⟨iz,zp⟩ := mem_inter.mp zm
    exact ⟨S z,mem_filter.mpr ⟨mem_univ _,((G.mem_neighborFinset _ _).mp iz).symm⟩,allowed z zp⟩
  · intro i j small
    let A := G.neighborFinset (e i).1∩P
    let B := G.neighborFinset (e j).1∩P
    have ub := card_union_le A B
    change A.card+B.card<6 at small
    have miss : ¬P⊆A∪B := fun sub => by have := card_le_card sub; omega
    obtain ⟨z,zp,zm⟩ := Finset.not_subset.mp miss
    have notIn (k) (no : z∉G.neighborFinset (e k).1∩P) : k∉S z := fun m =>
      no (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (mem_filter.mp m).2.symm,zp⟩)
    exact ⟨S z,notIn i (fun m => zm (mem_union_left B m)),
      notIn j (fun m => zm (mem_union_right A m)),allowed z zp⟩

/-- With adjacent degree-seven roots at mass 86, a thirteen-edge residual
has an edge whose endpoints together see every residual vertex. Their two
residual neighborhoods give a bipartition. -/
theorem adjacent_sevens_thirteen_dominating_edge_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=13 →
    ∃ r∈F,∃ s∈F,G.Adj r s ∧ (G.neighborFinset r∩F)∪(G.neighborFinset s∩F)=F := by
  classical
  intro F size
  by_contra no
  let U := (G.neighborFinset u).erase v
  let D := (G.neighborFinset v).erase u
  let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
  obtain ⟨split,apart,uc,dc,_,_⟩ := root_sides G sat.prop uv du dv
  change U∪D=C at split
  change Disjoint U D at apart
  obtain ⟨fc,_,_,width,_⟩ := residual_edge_frame G sat.prop order cap uv du dv
  obtain ⟨w,e,shape⟩ := number_residual G F sat.prop fc size no
  let a (i : Fin 8) := (G.neighborFinset (e i).1∩U).card
  let b (i : Fin 8) := (G.neighborFinset (e i).1∩D).card
  let d (i : Fin 8) := 8-G.degree (e i).1
  have away (i : Fin 8) : ¬G.Adj u (e i).1 ∧ ¬G.Adj v (e i).1 := by simpa [F] using (e i).2
  have touch (p q : V) (pq : G.Adj p q) (i : Fin 8) (pn : ¬G.Adj p (e i).1) (qn : ¬G.Adj q (e i).1) :
      (G.neighborFinset (e i).1∩(G.neighborFinset p).erase q).Nonempty := by
    have ne : p≠(e i).1 := fun eq => qn (eq ▸ pq.symm)
    obtain ⟨z,pz,iz⟩ := common_neighbor G sat ne pn
    exact ⟨z,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr iz,mem_erase.mpr
      ⟨fun eq => qn (eq ▸ iz.symm),(G.mem_neighborFinset _ _).mpr pz⟩⟩⟩
  have hitA (i) := touch u v uv i (away i).1 (away i).2
  have hitB (i) := touch v u uv.symm i (away i).2 (away i).1
  have posA (i) : 1≤a i := card_pos.mpr (hitA i)
  have posB (i) : 1≤b i := card_pos.mpr (hitB i)
  obtain ⟨_,_,full,_,_⟩ := thirteen_deficient_singletons G sat order mass cap uv du dv size no
  have middle (z) (zc : z∈C) : G.degree z=8 := by
    obtain ⟨zm,zr⟩ := mem_sdiff.mp zc
    exact full z (fun h => zr (mem_insert.mpr (Or.inl h)))
      (fun h => zr (mem_insert.mpr (Or.inr (mem_singleton.mpr h)))) (fun h => (mem_compl.mp h) zm)
  obtain ⟨_,rowA,rowB,_⟩ := adjacent_sevens_thirteen_central_pairs_86 G sat order mass cap uv du dv size
  have da : demand (labels w) a b := by
    apply side_demand G sat.prop e w shape U D uc hitA
    intro z zm
    have h := rowA z zm
    simpa only [middle z (split ▸ mem_union_left D zm),Nat.sub_self,add_zero] using h
  have db : demand (labels w) b a := by
    apply side_demand G sat.prop e w shape D U dc hitB
    intro z zm
    have h := rowB z zm
    simpa only [middle z (split ▸ mem_union_right U zm),Nat.sub_self,add_zero] using h
  have counts (i) : residualDegree (labels w) i=(G.neighborFinset (e i).1∩F).card := by
    rw [←row_card G e]
    exact congrArg Finset.card (filter_congr (fun j _ => (shape i j).symm))
  have balance (i) : a i+b i+residualDegree (labels w) i+d i=8 := by
    have h := width (e i).1 (e i).2
    have h' := mask_add G (e i).1 U D apart
    rw [split] at h'
    change (G.neighborFinset (e i).1∩C).card=a i+b i at h'
    change (G.neighborFinset (e i).1∩C).card+((G.neighborFinset (e i).1∩F).card+d i)=8 at h
    rw [h',←counts] at h
    omega
  have cap' (i) : a i+b i+residualDegree (labels w) i≤8 := by have := balance i; omega
  have dis : Disjoint ({u,v}:Finset V) F := Finset.disjoint_left.mpr (by
    intro x rm xf
    have n : ¬G.Adj u x ∧ ¬G.Adj v x := by simpa [F] using xf
    simp only [mem_insert,mem_singleton] at rm
    rcases rm with rfl|rfl
    · exact n.2 uv.symm
    · exact n.1 uv)
  have budget := nonroot_budget G order mass cap uv du dv F dis
  have sumD : (∑ i,d i)=(∑ x∈F,(8-G.degree x)) := by
    rw [←F.sum_coe_sort]
    exact e.sum_comp (fun x : ↥F => 8-G.degree x.1)
  have tally := sum_congr (s₁:=univ) rfl (fun i _ => balance i)
  rw [sum_add_distrib,sum_add_distrib,degree_sum,sumD] at tally
  have constant : (∑ _i : Fin 8, (8:ℕ))=64 := by decide
  rw [constant] at tally
  have total : 36≤∑ i,(a i+b i) := by omega
  cases w with
  | false => exact first_impossible a b posA posB da db cap' total
  | true => exact second_impossible a b posA posB da db cap' total

#print axioms adjacent_sevens_thirteen_dominating_edge_86

open private volume_union independent_zero internal_sum FiveHighParts.induced_volume Independent from AdjacentNine
open private DenseThirteen.count_holes DenseThirteen.holes from Thirteen

/-- The residual is either a 3-by-5 complete bipartite graph missing two
edges, or a 4-by-4 complete bipartite graph missing three edges. -/
theorem adjacent_sevens_thirteen_bipartition_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=13 →
    ∃ P Q : Finset V,P∪Q=F ∧ Disjoint P Q ∧
      (∀ i∈P,∀ j∈P,¬G.Adj i j) ∧ (∀ i∈Q,∀ j∈Q,¬G.Adj i j) ∧
      let missing := ((P ×ˢ Q).filter (fun ij => ¬G.Adj ij.1 ij.2)).card
      (P.card=3 ∧ Q.card=5 ∧ missing=2) ∨ (P.card=4 ∧ Q.card=4 ∧ missing=3) := by
  classical
  intro F size
  obtain ⟨r,_,s,_,rs,join⟩ := adjacent_sevens_thirteen_dominating_edge_86 G sat order mass cap uv du dv size
  have ordered : ∃ x y : V,G.Adj x y ∧ mask G F x∪mask G F y=F ∧ (mask G F x).card≤(mask G F y).card := by
    rcases le_total (mask G F r).card (mask G F s).card with small|small
    · exact ⟨r,s,rs,join,small⟩
    · exact ⟨s,r,rs.symm,(union_comm ..).trans join,small⟩
  obtain ⟨x,y,xy,cover,small⟩ := ordered
  let P := mask G F x
  let Q := mask G F y
  have independent (z) : Independent G (mask G F z) := fun i im j jm =>
    neighbor_independent G sat.prop z _ _ (mem_inter.mp im).1 (mem_inter.mp jm).1
  have sep : Disjoint P Q := mask_disjoint G sat.prop F xy
  refine ⟨P,Q,cover,sep,independent x,independent y,?_⟩
  change P∪Q=F at cover
  change P.card≤Q.card at small
  have fc := (residual_edge_frame G sat.prop order cap uv du dv).1
  have count := congrArg card cover
  rw [card_union_of_disjoint sep,fc] at count
  have volume := FiveHighParts.induced_volume G F
  change (∑ i∈F,(mask G F i).card)=2*(G.induce (F:Set V)).edgeFinset.card at volume
  have split := volume_union G P Q sep
  rw [cover,volume,size,independent_zero G P (independent x),independent_zero G Q (independent y),internal_sum G Q P] at split
  have cross := DenseThirteen.count_holes G P Q
  have balance : 13+(DenseThirteen.holes G P Q).card=P.card*Q.card := by omega
  change (P.card=3 ∧ Q.card=5 ∧ (DenseThirteen.holes G P Q).card=2) ∨
    (P.card=4 ∧ Q.card=4 ∧ (DenseThirteen.holes G P Q).card=3)
  have bound : P.card≤4 := by omega
  generalize P.card=p at count balance bound small ⊢
  interval_cases p <;> omega

#print axioms adjacent_sevens_thirteen_bipartition_86

end ResidualSupports
end Erdos23AdjacentNine
