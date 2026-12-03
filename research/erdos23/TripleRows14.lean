import ResidualSplit14

/-! Finite residual cut certificates on three and four vertices. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.TripleRows14
open SmallPathRows15 (rows edge volume Word)
open private model from SmallPathRows15
open private mask neighbor_independent FiveHighParts.induced_volume from AdjacentNine
open FiveTotals16 (edgesOn)

private def cert (n : Nat) (w : Word) : Bool :=
  let b := fun i j : Fin n => edge w (false,false,false,false) i j
  decide ((∀ i j k,b i j=true → b j k=true → b i k=false) → (n=4 → volume b=8) →
    ∃ q : Finset (Fin n),∃ t : Fin 4,
      (∀ r∈rows b,r.card≤2 → t.val≤r.card ∧ (r⊆q ∨ Disjoint r q)) ∧
      6*n+volume b≤16+2*(∑ i∈q,((univ\q).filter (fun j => b i j)).card)+n*t.val)

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
private theorem small : ∀ w,cert 3 w=true := by decide +kernel
private theorem square : ∀ w,cert 4 w=true := by decide +kernel

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- One split of the residual graph makes every admissible row
monochromatic and supplies the required lower bound on its cut. -/
theorem split (tri : G.CliqueFree 3) (D X : Finset V) (n : Nat)
    (dc : D.card=n) (xc : X.card=n) (num : n=3 ∨ n=4) (four : n=4 → edgesOn G D=4)
    (leRow : ∀ x∈X,(mask G D x).card≤2)
    (maximal : ∀ x∈X,∀ y∈D\mask G D x,∃ z∈mask G D x,G.Adj y z) :
    ∃ T⊆D,(∀ x∈X,mask G D x⊆T ∨ Disjoint (mask G D x) T) ∧
      6*n+2*edgesOn G D≤16+2*(∑ x∈T,(mask G (D\T) x).card)+∑ x∈X,(mask G D x).card := by
  classical
  let e := D.equivFinOfCardEq dc
  let f := e.symm.toEmbedding.trans (Function.Embedding.subtype (·∈D))
  have cover : univ.map f=D := by
    ext v
    exact ⟨fun m => by obtain ⟨i,_,rfl⟩ := mem_map.mp m; exact (e.symm i).property,
      fun m => mem_map.mpr ⟨e ⟨v,m⟩,mem_univ _,by simp [f]⟩⟩
  have inD (i : Fin n) : f i∈D := (e.symm i).property
  obtain ⟨w,r,ok,rel⟩ := model G f (num.imp_right Or.inl)
  let b := fun i j : Fin n => edge w r i j
  change ∀ i j,G.Adj (f i) (f j) ↔ b i j=true at rel
  let row := fun (x : V) => univ.filter fun j => G.Adj x (f j)
  have actual (x) : (row x).map f=mask G D x := by
    ext v; constructor
    · intro m
      obtain ⟨i,im,rfl⟩ := mem_map.mp m
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (mem_filter.mp im).2,inD i⟩
    · intro m
      obtain ⟨xv,vd⟩ := mem_inter.mp m
      obtain ⟨i,_,rfl⟩ := mem_map.mp (cover.symm ▸ vd)
      exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(G.mem_neighborFinset _ _).mp xv⟩,rfl⟩
  have eqsize (x) : (row x).card=(mask G D x).card := (card_map ..).symm.trans (congrArg card (actual x))
  have valid (x) (xm : x∈X) : row x∈rows b := by
    refine mem_filter.mpr ⟨mem_univ _,by have := leRow x xm; rw [eqsize]; omega,?_,?_⟩
    · intro i im j jm
      exact Bool.eq_false_iff.mpr fun ij => neighbor_independent G tri x _ _
        ((G.mem_neighborFinset _ _).mpr (mem_filter.mp im).2)
        ((G.mem_neighborFinset _ _).mpr (mem_filter.mp jm).2) ((rel i j).mpr ij)
    · intro i off
      have outside : f i∉mask G D x := fun m => off (mem_filter.mpr ⟨mem_univ _,(G.mem_neighborFinset _ _).mp (mem_inter.mp m).1⟩)
      obtain ⟨v,vm,iv⟩ := maximal x xm (f i) (mem_sdiff.mpr ⟨inD i,outside⟩)
      obtain ⟨j,jm,rfl⟩ := mem_map.mp ((actual x).symm ▸ vm)
      exact ⟨j,jm,(rel i j).mp iv⟩
  have tf (i j h) (ij : b i j=true) (jh : b j h=true) : b i h=false :=
    Bool.eq_false_iff.mpr fun ih => neighbor_independent G tri (f j) _ _
      ((G.mem_neighborFinset _ _).mpr ((rel i j).mpr ij).symm)
      ((G.mem_neighborFinset _ _).mpr ((rel j h).mpr jh)) ((rel i h).mpr ih)
  have vol : volume b=2*edgesOn G D := by
    have eq (i : Fin n) : (univ.filter fun j => b i j).card=(mask G D (f i)).card := by
      rw [←eqsize]; apply congrArg card; exact filter_congr fun j _ => (rel i j).symm
    unfold volume; simp_rw [eq]
    have swap := sum_map univ f (fun x => (mask G D x).card)
    rw [cover] at swap
    exact swap.symm.trans (FiveHighParts.induced_volume G D)
  have matrix : b=fun i j : Fin n => edge w (false,false,false,false) i j := by
    rcases num with rfl|rfl <;> funext i j <;> fin_cases i <;> fin_cases j <;> rfl
  have chk : cert n w=true := num.elim (fun e => e ▸ small w) (fun e => e ▸ square w)
  have lemma' := of_decide_eq_true chk
  change ((∀ i j k : Fin n,_ → _ → _) → _ → _) at lemma'
  rw [←matrix] at lemma'
  obtain ⟨q,t,allowed,score⟩ := lemma' tf (fun h => by rw [vol,four h])
  let T := q.map f
  have sub : T⊆D := fun _ m => by obtain ⟨i,_,rfl⟩ := mem_map.mp m; exact inD i
  have good (x) (h : x∈X) := allowed _ (valid x h) ((eqsize x).trans_le (leRow x h))
  have side (x) (h : x∈X) : mask G D x⊆T ∨ Disjoint (mask G D x) T := by
    rw [←actual]; exact (good x h).2.imp (fun m => Finset.map_subset_map.mpr m) (fun m => by simpa only [T,Finset.disjoint_map] using m)
  have lo := sum_le_sum (s:=X) (fun x xm => (good x xm).1.trans_eq (eqsize x))
  rw [sum_const,Nat.nsmul_eq_mul,xc] at lo
  have cardrow (i : Fin n) : (((univ\q).filter (fun j => b i j)).map f)=mask G (D\T) (f i) := by
    ext v
    constructor
    · intro m
      obtain ⟨j,jm,rfl⟩ := mem_map.mp m
      obtain ⟨h,bj⟩ := mem_filter.mp jm
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((rel i j).mpr bj),mem_sdiff.mpr ⟨inD j,fun m => (mem_sdiff.mp h).2 (mem_map.mp m |>.elim fun z ⟨zq,eq⟩ => f.injective eq ▸ zq)⟩⟩
    · intro m
      obtain ⟨eq,dm⟩ := mem_inter.mp m
      obtain ⟨vd,vt⟩ := mem_sdiff.mp dm
      obtain ⟨j,_,rfl⟩ := mem_map.mp (cover.symm ▸ vd)
      exact mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,fun jq => vt (mem_map_of_mem f jq)⟩,(rel i j).mp ((G.mem_neighborFinset _ _).mp eq)⟩,rfl⟩
  have cut : (∑ i∈q,((univ\q).filter fun j => b i j).card)=∑ x∈T,(mask G (D\T) x).card := by
    rw [show T=q.map f from rfl,sum_map]
    exact sum_congr rfl fun i _ => (card_map ..).symm.trans (congrArg card (cardrow i))
  rw [cut,vol] at score
  exact ⟨T,sub,side,by omega⟩

#print axioms split
end Erdos23AdjacentNine.TripleRows14
