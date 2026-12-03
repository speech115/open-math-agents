import FiveCommonPath15

/-! Bounds on distinct maximal independent sets for the residual graph
on three, four or five vertices. -/
open Finset
namespace Erdos23AdjacentNine.SmallPathRows15
abbrev Word := FourShapeTable15.Word
abbrev Tail := Bool × Bool × Bool × Bool

def edge (w : Word) (r : Tail) (i j : Nat) : Bool :=
  match i,j with
  | 0,1 | 1,0 => w.1
  | 0,2 | 2,0 => w.2.1
  | 0,3 | 3,0 => w.2.2.1
  | 1,2 | 2,1 => w.2.2.2.1
  | 1,3 | 3,1 => w.2.2.2.2.1
  | 2,3 | 3,2 => w.2.2.2.2.2
  | 0,4 | 4,0 => r.1
  | 1,4 | 4,1 => r.2.1
  | 2,4 | 4,2 => r.2.2.1
  | 3,4 | 4,3 => r.2.2.2
  | _,_ => false

def rows {n} (b : Fin n → Fin n → Bool) : Finset (Finset (Fin n)) :=
  univ.filter fun s => s.card≤3 ∧ (∀ i∈s,∀ j∈s,b i j=false) ∧
    (∀ i,i∉s → ∃ j∈s,b i j=true)

def volume {n} (b : Fin n → Fin n → Bool) := ∑ i,(univ.filter fun j => b i j).card

def test (n : Nat) (w : Word) (r : Tail) : Bool :=
  let b := fun i j : Fin n => edge w r i j
  let A := rows b
  decide ((∀ i j k,b i j=true → b j k=true → b i k=false) →
    (n=3 → A.card<3) ∧
    (n=4 → 3≤A.card → ∀ s∈A,s.card=2) ∧
    (n=4 → 4≤A.card → volume b≤4) ∧
    (n=5 → 4≤A.card → volume b+8+min 4 (A.filter fun s => s.card=3).card≤18))

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
private theorem table5 (w : Word) : ∀ r,test 5 w r=true := by
  obtain ⟨a,b,c,d,e,f⟩ := w
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> as_aux_lemma => decide +kernel

private theorem table4 : ∀ w,test 4 w (false,false,false,false)=true := by decide +kernel
private theorem table3 : ∀ w,test 3 w (false,false,false,false)=true := by decide +kernel

open SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

omit [Fintype V] in
private theorem model {n : Nat} (f : Fin n ↪ V) (num : n=3 ∨ n=4 ∨ n=5) :
    ∃ w r,test n w r=true ∧ ∀ i j : Fin n,G.Adj (f i) (f j) ↔ edge w r i j=true := by
  let a (i j : Fin n) := decide (G.Adj (f i) (f j))
  rcases num with rfl|rfl|rfl
  · let w : Word := (a 0 1,a 0 2,false,a 1 2,false,false)
    refine ⟨w,_,table3 w,?_⟩
    intro i j; fin_cases i <;> fin_cases j <;> simp [w,edge,a] <;> exact G.adj_comm ..
  · let w : Word := (a 0 1,a 0 2,a 0 3,a 1 2,a 1 3,a 2 3)
    refine ⟨w,_,table4 w,?_⟩
    intro i j; fin_cases i <;> fin_cases j <;> simp [w,edge,a] <;> exact G.adj_comm ..
  · let w : Word := (a 0 1,a 0 2,a 0 3,a 1 2,a 1 3,a 2 3)
    let r : Tail := (a 0 4,a 1 4,a 2 4,a 3 4)
    refine ⟨w,r,table5 w r,?_⟩
    intro i j; fin_cases i <;> fin_cases j <;> simp [w,r,edge,a] <;> exact G.adj_comm ..

open FiveTotals16 (edgesOn)
open private mask neighbor_independent FiveHighParts.induced_volume from AdjacentNine

/-- The graph bound for any family of distinct maximal independent rows of
size at most three on a residual set of size three, four or five. -/
theorem small_rows (tri : G.CliqueFree 3) (D X : Finset V) (n : Nat) (dc : D.card=n)
    (num : n=3 ∨ n=4 ∨ n=5) (small : ∀ x∈X,(mask G D x).card≤3)
    (maximal : ∀ x∈X,∀ y∈D\(mask G D x),∃ z∈mask G D x,G.Adj y z)
    (inj : Set.InjOn (mask G D) X) :
    (n=3 → X.card<3) ∧
    (n=4 → 3≤X.card → ∀ x∈X,(mask G D x).card=2) ∧
    (n=4 → X.card=4 → 2*edgesOn G D+(∑ x∈X,(mask G D x).card)≤12) ∧
    (n=5 → X.card=4 → 2*edgesOn G D+(∑ x∈X,(mask G D x).card)≤18) := by
  classical
  let e := D.equivFinOfCardEq dc
  let f := e.symm.toEmbedding.trans (Function.Embedding.subtype (·∈D))
  have cover : univ.map f=D := by
    ext v
    exact ⟨fun m => by obtain ⟨i,_,rfl⟩ := mem_map.mp m; exact (e.symm i).property,
      fun m => mem_map.mpr ⟨e ⟨v,m⟩,mem_univ _,by simp [f]⟩⟩
  have inD (i : Fin n) : f i∈D := (e.symm i).property
  obtain ⟨w,r,ok,rel⟩ := model G f num
  let b := fun i j : Fin n => edge w r i j
  change ∀ i j,G.Adj (f i) (f j) ↔ b i j=true at rel
  let row := fun x => univ.filter fun j => G.Adj x (f j)
  have actual (x) : (row x).map f=mask G D x := by
    ext v; constructor
    · intro h
      obtain ⟨i,im,rfl⟩ := mem_map.mp h
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (mem_filter.mp im).2,inD i⟩
    · intro h
      obtain ⟨xv,vd⟩ := mem_inter.mp h
      obtain ⟨i,_,rfl⟩ := mem_map.mp (cover.symm ▸ vd)
      exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(G.mem_neighborFinset _ _).mp xv⟩,rfl⟩
  have eqsize (x) : (row x).card=(mask G D x).card := (card_map ..).symm.trans (congrArg card (actual x))
  have rr : Set.InjOn row X := fun x xm y ym e => inj xm ym ((actual x).symm.trans ((congrArg (Finset.map f) e).trans (actual y)))
  have valid : X.image row⊆rows b := by
    intro s sm
    obtain ⟨x,xm,rfl⟩ := mem_image.mp sm
    refine mem_filter.mpr ⟨mem_univ _,(eqsize x).le.trans (small x xm),?_,?_⟩
    · intro i im j jm
      exact Bool.eq_false_iff.mpr fun ij => neighbor_independent G tri x _ _
        ((G.mem_neighborFinset _ _).mpr (mem_filter.mp im).2)
        ((G.mem_neighborFinset _ _).mpr (mem_filter.mp jm).2) ((rel i j).mpr ij)
    · intro i off
      have outside : f i∉mask G D x := by
        intro hit
        have m : f i∈(row x).map f := (actual x).symm ▸ hit
        obtain ⟨j,jm,e⟩ := mem_map.mp m
        exact off (f.injective e ▸ jm)
      obtain ⟨v,vm,iv⟩ := maximal x xm (f i) (mem_sdiff.mpr ⟨inD i,outside⟩)
      obtain ⟨j,jm,rfl⟩ := mem_map.mp ((actual x).symm ▸ vm)
      exact ⟨j,jm,(rel i j).mp iv⟩
  have tf (i j h) (ij : b i j=true) (jh : b j h=true) : b i h=false :=
    Bool.eq_false_iff.mpr fun ih => neighbor_independent G tri (f j) _ _
      ((G.mem_neighborFinset _ _).mpr ((rel i j).mpr ij).symm)
      ((G.mem_neighborFinset _ _).mpr ((rel j h).mpr jh)) ((rel i h).mpr ih)

  let F := X.image row
  have fc : F.card=X.card := card_image_of_injOn rr
  have many : X.card≤(rows b).card := fc ▸ card_le_card valid
  have h := of_decide_eq_true ok
  obtain ⟨three,sizes,four,five⟩ := h tf
  have actualVol : volume b=2*edgesOn G D := by
    have eq (i : Fin n) : (univ.filter fun j => b i j).card=(mask G D (f i)).card := by
      rw [←eqsize]
      apply congrArg card
      exact filter_congr fun j _ => (rel i j).symm
    unfold volume; simp_rw [eq]
    have swap := sum_map univ f (fun x => (mask G D x).card)
    rw [cover] at swap
    exact swap.symm.trans (FiveHighParts.induced_volume G D)
  have two (n4 : n=4) (xc : 3≤X.card) (x) (xm : x∈X) : (mask G D x).card=2 :=
    (eqsize x).symm.trans (sizes n4 (xc.trans many) _ (valid (mem_image_of_mem _ xm)))
  refine ⟨fun n3 => lt_of_le_of_lt many (three n3),two,?_,?_⟩
  · intro n4 xc
    have lim := four n4 (xc ▸ many)
    change volume b≤4 at lim
    rw [actualVol] at lim
    rw [sum_congr rfl (two n4 (by omega)),sum_const,Nat.nsmul_eq_mul,xc]
    omega
  · intro n5 xc
    have lim := five n5 (xc ▸ many)
    change volume b+8+min 4 ((rows b).filter fun s => s.card=3).card≤18 at lim
    have sz (s : Finset (Fin n)) (m : s∈F) : s.card≤2+(if s.card=3 then 1 else 0) := by
      have le := (mem_filter.mp (valid m)).2.1
      split_ifs <;> omega
    have sum := sum_le_sum sz
    rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,fc,xc,sum_boole,Nat.cast_id] at sum
    have t := card_le_card (filter_subset_filter (fun s : Finset (Fin n) => s.card=3) valid)
    have c := card_le_card (filter_subset (fun s : Finset (Fin n) => s.card=3) F)
    change (F.filter _).card≤((rows b).filter _).card at t
    rw [fc,xc] at c
    change (∑ s∈X.image row,s.card)≤_ at sum
    rw [sum_image rr,sum_congr rfl (fun x _ => eqsize x)] at sum
    omega

#print axioms small_rows
end Erdos23AdjacentNine.SmallPathRows15
