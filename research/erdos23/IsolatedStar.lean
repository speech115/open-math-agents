import PairCharge
/-! An isolated vertex next to a complete three-by-four residual core. -/
open Finset SimpleGraph
namespace Erdos23AdjacentNine
namespace IsolatedStar.Census

-- The six classes record adjacency to p, q, z, where p and q are adjacent.
-- The order is empty, p only, q only, z only, p and z, q and z.
private abbrev Count := Fin 6 → ℕ
private def kind (p q z : Bool) : Fin 6 :=
  if z then (if p then 4 else if q then 5 else 3) else (if p then 1 else if q then 2 else 0)
private def bits (i : Fin 6) : Fin 3 → Bool :=
  ![decide (i=1 ∨ i=4),decide (i=2 ∨ i=5),decide (i=3 ∨ i=4 ∨ i=5)]
private def width : Fin 6 → ℕ := ![3,3,4,4,4,5]
private def coll (i j : Fin 6) : Bool := decide (∃ t : Fin 3,bits i t=true ∧ bits j t=true)
private def weight (a : Count) (t : Fin 3) :=
  if t=0 then a 1+a 4 else if t=1 then a 2+a 5 else a 3+a 4+a 5
private def holes (a : Count) : Count :=
  ![0,weight a 0,weight a 1,weight a 2,weight a 2+a 1,weight a 2+a 2]
private def fee (a b : Count) :=
  a 1*(weight b 0-2)+a 2*(weight b 1-3)+a 3*(weight b 2-3)+
  a 4*(weight b 2+b 1-3)+a 5*(weight b 2+b 2-4)
private def goodSide (a : Count) : Bool := decide (
  0<weight a 0 ∧ weight a 0<4 ∧ 0<weight a 1 ∧ weight a 1<5 ∧ 0<weight a 2)
private def possible (a b : Count) : Bool :=
  let p := weight a 0+weight b 0
  let q := weight a 1+weight b 1
  let z := weight a 2+weight b 2
  decide (p≤4 ∧ q≤5 ∧ z≤8 ∧ 4-p+(5-q)+(8-z)≤2 ∧
    0<a 4+b 4 ∧ 0<a 5+b 5 ∧ 4-p+(5-q)+(8-z)+fee a b+fee b a≤2)

private def profiles := (List.Nat.antidiagonalTuple 6 6).filter goodSide

-- Split the enumeration by the two positive column counts on the first side.
private def bucket (a b : ℕ) := profiles.filter fun r => decide (weight r 0=a ∧ weight r 1=b)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem scan : ∀ (i : Fin 3) (j : Fin 4),
    (bucket (i.val+1) (j.val+1)).all (fun a => profiles.all (fun b => !possible a b))=true := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel
end IsolatedStar.Census
end Erdos23AdjacentNine

namespace Erdos23AdjacentNine.IsolatedStar
open Census
set_option maxHeartbeats 2000000
private def dot (a b : Count) := a 0*b 0+a 1*b 1+a 2*b 2+a 3*b 3+a 4*b 4+a 5*b 5
private theorem dot_eq (a b : Count) : dot a b=∑ i,a i*b i := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,←add_assoc]
  rfl
private theorem weight_sum (a : Count) (t : Fin 3) :
    weight a t=∑ i,a i*(if bits i t then 1 else 0) := by
  rw [←dot_eq]
  fin_cases t
  · change a 1+a 4=a 0*0+a 1*1+a 2*0+a 3*0+a 4*1+a 5*0
    omega
  · change a 2+a 5=a 0*0+a 1*0+a 2*1+a 3*0+a 4*0+a 5*1
    omega
  · change a 3+a 4+a 5=a 0*0+a 1*0+a 2*0+a 3*1+a 4*1+a 5*1
    omega
private theorem holes_sum (a : Count) (i : Fin 6) :
    holes a i=∑ j,a j*(if coll i j then 1 else 0) := by
  rw [←dot_eq]
  fin_cases i
  · change 0=a 0*0+a 1*0+a 2*0+a 3*0+a 4*0+a 5*0
    omega
  · change a 1+a 4=a 0*0+a 1*1+a 2*0+a 3*0+a 4*1+a 5*0
    omega
  · change a 2+a 5=a 0*0+a 1*0+a 2*1+a 3*0+a 4*0+a 5*1
    omega
  · change a 3+a 4+a 5=a 0*0+a 1*0+a 2*0+a 3*1+a 4*1+a 5*1
    omega
  · change a 3+a 4+a 5+a 1=a 0*0+a 1*1+a 2*0+a 3*1+a 4*1+a 5*1
    omega
  · change a 3+a 4+a 5+a 2=a 0*0+a 1*0+a 2*1+a 3*1+a 4*1+a 5*1
    omega
private theorem fee_sum (a b : Count) :
    fee a b=∑ i,a i*(holes b i+1-width i) := by
  rw [←dot_eq]
  change _=a 0*0+a 1*(weight b 0+1-3)+a 2*(weight b 1+1-4)+a 3*(weight b 2+1-4)+
    a 4*(weight b 2+b 1+1-4)+a 5*(weight b 2+b 2+1-5)
  have s (x n : ℕ) : x+1-(n+1)=x-n := by omega
  rw [Nat.mul_zero,Nat.zero_add,s (weight b 0) 2,s (weight b 1) 3,s (weight b 2) 3,
    s (weight b 2+b 1) 3,s (weight b 2+b 2) 4]
  rfl

open scoped Classical
open private mask mask_add neighbor_independent residual_edge_frame from AdjacentNine
open private root_sides from BicliqueRoot
open private TwelveResidual.central_pairs from CubicResidual
open private FullCycle.nonroot_budget from FullCycle
open private ResidualSupports.common_neighbor from Support13
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private noncomputable def counts (tag : V → Fin 6) (S : Finset V) (i : Fin 6) :=
  (S.filter (fun x => tag x=i)).card

omit [Fintype V] in
private theorem sum_types (tag : V → Fin 6) (S : Finset V) (w : Fin 6 → ℕ) :
    (∑ i,counts tag S i*w i)=∑ x∈S,w (tag x) := by
  classical
  calc
    _ = ∑ i : Fin 6,∑ x∈S.filter (fun z => tag z=i), w (tag x) := by
      apply sum_congr rfl
      intro i _
      rw [show (∑ x∈S.filter (fun z => tag z=i),w (tag x))=∑ _x∈S.filter (fun z => tag z=i),w i from
        sum_congr rfl (fun x xm => congrArg w (mem_filter.mp xm).2)]
      simp [counts]
    _ = _ := sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _

-- A saturated common neighbor is forced for each of the missing pairs
-- (z,p), (z,q). The six incidence types exhaust the two-unit degree deficit.
private def cost (W a b : Count) := ∑ i,a i*(holes b i+1-W i)

private def sideOK (r s : ℕ) (a : Count) :=
  0<weight a 0 ∧ weight a 0<r ∧ 0<weight a 1 ∧ weight a 1<s ∧ 0<weight a 2

private def fits (r s : ℕ) (charge : Count → Count → ℕ) (a b : Count) :=
  let p := weight a 0+weight b 0
  let q := weight a 1+weight b 1
  let z := weight a 2+weight b 2
  p≤r ∧ q≤s ∧ z≤8 ∧ r-p+(s-q)+(8-z)≤2 ∧
    0<a 4+b 4 ∧ 0<a 5+b 5 ∧ r-p+(s-q)+(8-z)+charge a b+charge b a≤2

private theorem marker_profile (r s : ℕ) (W : Count) (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    ∀ z∈F,(G.neighborFinset z∩F)=∅ → ∀ p∈F,∀ q∈F,p≠z → q≠z → G.Adj p q →
      (mask G F p).card+r=8 → (mask G F q).card+s=8 →
      (∀ x,(mask G F x).card≤W (kind (decide (G.Adj x p)) (decide (G.Adj x q))
        (decide (G.Adj x z)))) → ∃ a∈List.Nat.antidiagonalTuple 6 6, ∃ b∈List.Nat.antidiagonalTuple 6 6,
        sideOK r s a ∧ sideOK r s b ∧ fits r s (cost W) a b := by
  classical
  intro F z zf isolated p pf q qf pz qz pq dp dq bound
  let U := (G.neighborFinset u).erase v
  let D := (G.neighborFinset v).erase u
  let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
  let K := ({u,v}:Finset V)ᶜ
  let d (x : V) := 8-G.degree x
  let J := mask G F
  have tri {a b c : V} (ab : G.Adj a b) (ac : G.Adj a c) : ¬G.Adj b c :=
    neighbor_independent G sat.prop a b c ((G.mem_neighborFinset _ _).mpr ab) ((G.mem_neighborFinset _ _).mpr ac)
  have iz (x) (xf : x∈F) : ¬G.Adj z x := fun h => by
    have m : x∈G.neighborFinset z∩F := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h,xf⟩
    rw [isolated] at m; exact Finset.notMem_empty _ m
  let pin : Fin 3 → V := ![p,q,z]
  let tag (x : V) := kind (decide (G.Adj x p)) (decide (G.Adj x q)) (decide (G.Adj x z))
  have marks (x) (i : Fin 3) : bits (tag x) i=true ↔ G.Adj x (pin i) := by
    have non := fun (hp : G.Adj x p) (hq : G.Adj x q) => tri hp hq pq
    fin_cases i <;> by_cases hp : G.Adj x p <;> by_cases hq : G.Adj x q <;> by_cases hz : G.Adj x z <;>
      first | exact False.elim (non hp hq) | simp [tag,kind,bits,pin,hp,hq,hz]
  obtain ⟨join,sep,uc,dc,_,_⟩ := root_sides G sat.prop uv du dv
  change U∪D=C at join
  change Disjoint U D at sep
  have inF (i : Fin 3) : pin i∈F := by fin_cases i <;> first | exact pf | exact qf | exact zf
  let f (X : Finset V) := counts tag X
  have wt (X : Finset V) (i : Fin 3) : weight (f X) i=(mask G X (pin i)).card := by
    rw [weight_sum,sum_types]
    rw [show mask G X (pin i)=X.filter (fun x => G.Adj x (pin i)) by ext x; simp [mask,G.adj_comm,and_comm],card_filter]
    exact sum_congr rfl (fun x _ => if_congr (marks x i) rfl rfl)
  let room : Fin 3 → ℕ := ![r,s,8]
  have vol (i : Fin 3) : weight (f U) i+weight (f D) i+d (pin i)=room i := by
    rw [wt,wt]
    have h := (residual_edge_frame G sat.prop order cap uv du dv).2.2.2.1 _ (inF i)
    change (mask G C (pin i)).card+((J (pin i)).card+d (pin i))=8 at h
    rw [←join,mask_add G _ U D sep] at h
    fin_cases i
    · change (mask G U p).card+(mask G D p).card+((J p).card+d p)=8 at h
      change (J p).card+r=8 at dp
      change (mask G U p).card+(mask G D p).card+d p=r
      omega
    · change (mask G U q).card+(mask G D q).card+((J q).card+d q)=8 at h
      change (J q).card+s=8 at dq
      change (mask G U q).card+(mask G D q).card+d q=s
      omega
    · change (mask G U z).card+(mask G D z).card+((G.neighborFinset z∩F).card+d z)=8 at h
      change (mask G U z).card+(mask G D z).card+d z=8
      simpa [isolated] using h
  have touch (s t : V) (st : G.Adj s t) (x : V) (sx : ¬G.Adj s x) (tx : ¬G.Adj t x) :
      0<(mask G ((G.neighborFinset s).erase t) x).card := by
    obtain ⟨w,sw,xw⟩ := ResidualSupports.common_neighbor G sat (show s≠x from fun eq => tx (eq ▸ st.symm)) sx
    exact card_pos.mpr ⟨w,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xw,
      mem_erase.mpr ⟨fun eq => tx (eq ▸ xw.symm),(G.mem_neighborFinset _ _).mpr sw⟩⟩⟩
  have hit (i : Fin 3) : 0<weight (f U) i ∧ 0<weight (f D) i := by
    have n : ¬G.Adj u (pin i) ∧ ¬G.Adj v (pin i) := by simpa [F] using inF i
    rw [wt,wt]; exact ⟨touch u v uv _ n.1 n.2,touch v u uv.symm _ n.2 n.1⟩
  have hp := vol 0
  have hq := vol 1
  have hz := vol 2
  change weight (f U) 0+weight (f D) 0+d p=r at hp
  change weight (f U) 1+weight (f D) 1+d q=s at hq
  change weight (f U) 2+weight (f D) 2+d z=8 at hz
  have posP := hit 0
  have posQ := hit 1
  have posZ := hit 2
  have member (X : Finset V) (six : X.card=6) : f X∈List.Nat.antidiagonalTuple 6 6 := by
    apply List.Nat.mem_antidiagonalTuple.mpr
    simpa [f,six] using sum_types tag X (fun _ => 1)
  have fees (L R : Finset V) (row : ∀ x∈L,(R\G.neighborFinset x).card+1=(J x).card+d x) :
      cost W (f L) (f R)≤∑ x∈L,d x := by
    rw [cost,sum_types]
    apply sum_le_sum
    intro x xm
    have same : holes (f R) (tag x)=(R.filter (fun y => coll (tag x) (tag y))).card := by
      rw [holes_sum,sum_types,card_filter]
    have subset : R.filter (fun y => coll (tag x) (tag y))⊆R\G.neighborFinset x := by
      intro y ym
      obtain ⟨yr,shared⟩ := mem_filter.mp ym
      obtain ⟨i,xi,yi⟩ := of_decide_eq_true shared
      exact mem_sdiff.mpr ⟨yr,fun xy => tri ((marks x i).mp xi).symm ((marks y i).mp yi).symm ((G.mem_neighborFinset _ _).mp xy)⟩
    have small := card_le_card subset
    have h := row x xm
    have w := bound x
    change (J x).card≤W (tag x) at w
    rw [same]
    omega
  obtain ⟨ur,dr⟩ := TwelveResidual.central_pairs G sat cap uv du dv
  have fU := fees U D ur
  have fD := fees D U dr
  have joint (x) (xf : x∈F) (xz : x≠z) :
      ∃ w∈C,G.Adj w z ∧ G.Adj w x := by
    obtain ⟨w,xw,zw⟩ := ResidualSupports.common_neighbor G sat xz (fun h => iz x xf h.symm)
    have wc : w∈G.neighborFinset u∪G.neighborFinset v := by
      by_contra outside
      exact iz w (mem_compl.mpr outside) zw
    have roots : ¬G.Adj u z ∧ ¬G.Adj v z := by simpa [F] using zf
    refine ⟨w,mem_sdiff.mpr ⟨wc,?_⟩,zw.symm,xw.symm⟩
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · exact roots.1 zw.symm
    · exact roots.2 zw.symm
  have htag (i : Fin 6) (x) (xc : x∈C) (k : tag x=i) : 0<f U i+f D i := by
    have h (X : Finset V) (xm : x∈X) : 0<f X i := card_pos.mpr ⟨x,mem_filter.mpr ⟨xm,k⟩⟩
    rcases mem_union.mp (join.symm ▸ xc) with m|m
    · have := h U m; omega
    · have := h D m; omega
  obtain ⟨wp,wpc,wpz,wpp⟩ := joint p pf pz
  obtain ⟨wq,wqc,wqz,wqq⟩ := joint q qf qz
  have pBoth := htag 4 wp wpc (by simp [tag,kind,wpz,wpp])
  have qBoth := htag 5 wq wqc (by simp [tag,kind,wqz,wqq,show ¬G.Adj wq p from fun h => tri h wqq pq])
  have inside (x) (xf : x∈F) : x∈K := by
    have roots : ¬G.Adj u x ∧ ¬G.Adj v x := by simpa [F] using xf
    apply mem_compl.mpr
    simp only [mem_insert,mem_singleton]; rintro (rfl|rfl)
    · exact roots.2 uv.symm
    · exact roots.1 uv
  let T : Finset V := {p,q,z}
  have separate : Disjoint C T := Finset.disjoint_left.mpr (by
    intro x xc xt
    have n : x∉F := fun xf => (mem_compl.mp xf) (mem_sdiff.mp xc).1
    simp only [T,mem_insert,mem_singleton] at xt
    rcases xt with rfl|rfl|rfl
    · exact n pf
    · exact n qf
    · exact n zf)
  have sub : C∪T⊆K := union_subset (fun x m => mem_compl.mpr (mem_sdiff.mp m).2)
    (insert_subset (inside p pf) (insert_subset (inside q qf) (singleton_subset_iff.mpr (inside z zf))))
  have total := sum_le_sum_of_subset (f:=d) sub
  rw [sum_union separate,←join,sum_union sep,show T=insert p ({q,z}:Finset V) from rfl,
    sum_insert (by simp [pq.ne,pz]),sum_pair qz] at total
  have budget := FullCycle.nonroot_budget G order mass cap uv du dv K disjoint_compl_right
  change (∑ x∈K,d x)≤2 at budget
  refine ⟨f U,member U uc,f D,member D dc,⟨posP.1,by omega,posQ.1,by omega,posZ.1⟩,
    ⟨posP.2,by omega,posQ.2,by omega,posZ.2⟩,?_⟩
  exact ⟨by omega,by omega,by omega,by omega,pBoth,qBoth,by omega⟩

private theorem no_three_four (a : Count) (am : a∈List.Nat.antidiagonalTuple 6 6)
    (b : Count) (bm : b∈List.Nat.antidiagonalTuple 6 6)
    (ha : sideOK 4 5 a) (hb : sideOK 4 5 b) (ok : fits 4 5 (cost width) a b) : False := by
  have eq : cost width=fee := by funext x y; exact (fee_sum x y).symm
  rw [eq] at ok
  have feasible : possible a b=true := decide_eq_true ok
  have eA : a∈profiles := List.mem_filter.mpr ⟨am,decide_eq_true ha⟩
  have eB : b∈profiles := List.mem_filter.mpr ⟨bm,decide_eq_true hb⟩
  unfold sideOK at ha
  let i : Fin 3 := ⟨weight a 0-1,by omega⟩
  let j : Fin 4 := ⟨weight a 1-1,by omega⟩
  have hit : a∈bucket (i.val+1) (j.val+1) := List.mem_filter.mpr ⟨eA,decide_eq_true (by dsimp [i,j]; omega)⟩
  have no := List.all_eq_true.mp (List.all_eq_true.mp (scan i j) _ hit) _ eB
  simp [feasible] at no

private theorem exclude_markers (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    ∀ z∈F,(G.neighborFinset z∩F)=∅ → ∀ p∈F,∀ q∈F,p≠z → q≠z → G.Adj p q →
      (mask G F p).card=4 → (mask G F q).card=3 →
      (∀ x,(mask G F x).card≤width (kind (decide (G.Adj x p)) (decide (G.Adj x q))
        (decide (G.Adj x z)))) → False := by
  intro F z zf iz p pf q qf pz qz pq dp dq bound
  obtain ⟨a,am,b,bm,ha,hb,ok⟩ := marker_profile G 4 5 width sat order mass cap uv du dv
    z zf iz p pf q qf pz qz pq (by change (mask G F p).card+4=8; omega) (by change (mask G F q).card+5=8; omega) bound
  exact no_three_four a am b bm ha hb ok

private def coreWidth (m n : ℕ) : Count := ![n-1,m,n,n,m+1,n+1]

private theorem exclude_isolated_biclique (m n : ℕ) (hm : 0<m) (hn : 0<n) (le : m≤n)
    (reject : ∀ a∈List.Nat.antidiagonalTuple 6 6, ∀ b∈List.Nat.antidiagonalTuple 6 6,
      sideOK (8-n) (8-m) a → sideOK (8-n) (8-m) b → ¬fits (8-n) (8-m) (cost (coreWidth m n)) a b) (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    ∀ z∈F,(G.neighborFinset z∩F)=∅ →
      ∀ P Q : Finset V,P∪Q=F.erase z → Disjoint P Q → P.card=m → Q.card=n →
        ¬(∀ a∈P,∀ b∈Q,G.Adj a b) := by
  classical
  intro F z zf isolated P Q cover dis pc qc cross
  let J := mask G F
  obtain ⟨p,pm⟩ := card_pos.mp (show 0<P.card by omega)
  obtain ⟨q,qm⟩ := card_pos.mp (show 0<Q.card by omega)
  have pf' : p∈F.erase z := cover ▸ mem_union_left Q pm
  have qf' : q∈F.erase z := cover ▸ mem_union_right P qm
  have pf := (mem_erase.mp pf').2
  have qf := (mem_erase.mp qf').2
  have pz := (mem_erase.mp pf').1
  have qz := (mem_erase.mp qf').1
  have pq := cross p pm q qm
  have tri {a b c : V} (ab : G.Adj a b) (ac : G.Adj a c) : ¬G.Adj b c :=
    neighbor_independent G sat.prop a b c ((G.mem_neighborFinset _ _).mpr ab) ((G.mem_neighborFinset _ _).mpr ac)
  have iz (x) (xf : x∈F) : ¬G.Adj z x := fun h => by
    have m : x∈G.neighborFinset z∩F := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h,xf⟩
    rw [isolated] at m; exact Finset.notMem_empty _ m
  have cores (x) (xf : x∈F) (xz : x≠z) : x∈P ∨ x∈Q := mem_union.mp (cover.symm ▸ mem_erase.mpr ⟨xz,xf⟩)
  have exactP : J p=Q := by
    ext x
    constructor
    · intro xm
      have px := (G.mem_neighborFinset _ _).mp (mem_inter.mp xm).1
      have xz : x≠z := fun e => iz p pf (e ▸ px.symm)
      exact (cores x (mem_inter.mp xm).2 xz).resolve_left (fun h => tri pq.symm (cross x h q qm).symm px)
    · intro h
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (cross p pm x h),
        (mem_erase.mp (cover ▸ mem_union_right P h)).2⟩
  have exactQ : J q=P := by
    ext x
    constructor
    · intro xm
      have qx := (G.mem_neighborFinset _ _).mp (mem_inter.mp xm).1
      have xz : x≠z := fun e => iz q qf (e ▸ qx.symm)
      exact (cores x (mem_inter.mp xm).2 xz).resolve_right (fun h => tri pq (cross p pm x h) qx)
    · intro h
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (cross x h q qm).symm,
        (mem_erase.mp (cover ▸ mem_union_left Q h)).2⟩
  let tag (x : V) := kind (decide (G.Adj x p)) (decide (G.Adj x q)) (decide (G.Adj x z))
  have bound (x : V) : (J x).card≤coreWidth m n (tag x) := by
    let P' := P.erase p
    let Q' := Q.erase q
    have pc' : P'.card=m-1 := by rw [card_erase_of_mem pm,pc]
    have qc' : Q'.card=n-1 := by rw [card_erase_of_mem qm,qc]
    let T := (J x).erase z
    have sides : T⊆P ∨ T⊆Q := by
      by_cases s : T⊆P
      · exact Or.inl s
      · obtain ⟨b,bt,bn⟩ := not_subset.mp s
        have mb := mem_erase.mp bt
        have bq := (cores b (mem_inter.mp mb.2).2 mb.1).resolve_left bn
        right
        intro a at'
        have ma := mem_erase.mp at'
        exact (cores a (mem_inter.mp ma.2).2 ma.1).resolve_left (fun ap =>
          tri ((G.mem_neighborFinset _ _).mp (mem_inter.mp ma.2).1)
            ((G.mem_neighborFinset _ _).mp (mem_inter.mp mb.2).1) (cross a ap b bq))
    have ex (t : V) (tF : t∈F) : t∈J x ↔ G.Adj x t := by simp [J,mask,tF]
    have erase {a : V} (aF : a∈F) (az : a≠z) : a∈T ↔ G.Adj x a := by simp [T,az,ex a aF]
    have countP (xp : G.Adj x p) : T.card≤m := by
      have s := sides.resolve_right (fun h => Finset.disjoint_left.mp dis pm (h ((erase pf pz).mpr xp)))
      exact (card_le_card s).trans_eq pc
    have countQ (xq : G.Adj x q) : T.card≤n := by
      have s := sides.resolve_left (fun h => Finset.disjoint_left.mp dis (h ((erase qf qz).mpr xq)) qm)
      exact (card_le_card s).trans_eq qc
    have neither (xp : ¬G.Adj x p) (xq : ¬G.Adj x q) : T.card≤n-1 := by
      rcases sides with s|s
      · have h : T⊆P' := fun i im => mem_erase.mpr ⟨fun e => xp ((erase pf pz).mp (e ▸ im)),s im⟩
        have := card_le_card h; omega
      · have h : T⊆Q' := fun i im => mem_erase.mpr ⟨fun e => xq ((erase qf qz).mp (e ▸ im)),s im⟩
        exact (card_le_card h).trans_eq qc'
    have diff : (J x).card=T.card+(if G.Adj x z then 1 else 0) := by
      by_cases h : G.Adj x z
      · have m := (ex z zf).mpr h
        simpa [T,h] using (card_erase_add_one m).symm
      · simp [T,h,erase_eq_of_notMem (fun m => h ((ex z zf).mp m))]
    by_cases hp : G.Adj x p
    · have lim := countP hp
      by_cases hz : G.Adj x z <;> simp [tag,kind,coreWidth,hp,hz,diff] <;> omega
    · by_cases hq : G.Adj x q
      · have lim := countQ hq
        by_cases hz : G.Adj x z <;> simp [tag,kind,coreWidth,hp,hq,hz,diff] <;> omega
      · have lim := neither hp hq
        by_cases hz : G.Adj x z <;> simp [tag,kind,coreWidth,hp,hq,hz,diff] <;> omega
  have dp := (congrArg card exactP).trans qc
  have dq := (congrArg card exactQ).trans pc
  have bounded (x : V) : (J x).card≤8 := (card_le_card inter_subset_left).trans ((G.card_neighborFinset_eq_degree x) ▸ cap x)
  have lp := bounded p
  have lq := bounded q
  obtain ⟨a,am,b,bm,ha,hb,ok⟩ := marker_profile G (8-n) (8-m) (coreWidth m n) sat order mass cap uv du dv
    z zf isolated p pf q qf pz qz pq (by change (J p).card+(8-n)=8; omega) (by change (J q).card+(8-m)=8; omega) bound
  exact reject a am b bm ha hb ok

/-- A residual on eight vertices cannot contain an isolated vertex and a
complete three-by-four cross graph on the other seven. -/
theorem adjacent_sevens_no_isolate_three_four_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    ∀ z∈F,(G.neighborFinset z∩F)=∅ →
      ∀ P Q : Finset V,P∪Q=F.erase z → Disjoint P Q → P.card=3 → Q.card=4 →
        ¬(∀ a∈P,∀ b∈Q,G.Adj a b) := by
  apply exclude_isolated_biclique G 3 4 (by decide) (by decide) (by decide) _ sat order mass cap uv du dv
  intro a am b bm ha hb ok
  exact no_three_four a am b bm ha hb ok

#print axioms adjacent_sevens_no_isolate_three_four_86

open private volume_union independent_zero FiveHighParts.induced_volume internal_sum Independent from AdjacentNine

-- All cross edges outside a single exceptional vertex are present.
private theorem remaining (F A B : Finset V) (cover : A∪B=F) (dis : Disjoint A B)
    (ia : Independent G A) (ib : Independent G B) (size : (G.induce (F:Set V)).edgeFinset.card=12)
    {x : V} (xm : x∈A) (all : ∀ y∈A,y≠x → ∀ t∈B,G.Adj y t) :
    (mask G F x).card+(A.card-1)*B.card=12 := by
  classical
  have vol := FiveHighParts.induced_volume G F
  change (∑ y∈F,(mask G F y).card)=2*(G.induce (F:Set V)).edgeFinset.card at vol
  have split := volume_union G A B dis
  rw [cover,vol,size,independent_zero G A ia,independent_zero G B ib,internal_sum G B A] at split
  have inner : mask G A x=∅ := eq_empty_iff_forall_notMem.mpr (fun y ym =>
    ia x xm y (mem_inter.mp ym).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1))
  have atX := mask_add G x A B dis
  rw [cover,inner,card_empty,zero_add] at atX
  have sum := sum_erase_add A (fun y => (mask G B y).card) xm
  have rows : (∑ y∈A.erase x,(mask G B y).card)=∑ _y∈A.erase x,B.card := by
    apply sum_congr rfl
    intro y ym
    apply congrArg card
    exact subset_antisymm inter_subset_right (fun t tm => mem_inter.mpr
      ⟨(G.mem_neighborFinset _ _).mpr (all y (mem_erase.mp ym).2 (mem_erase.mp ym).1 t tm),tm⟩)
  rw [rows,sum_const,card_erase_of_mem xm,Nat.nsmul_eq_mul] at sum
  omega

/-- Unless the whole graph has a cut losing at most sixteen edges, an
independent five-set in a twelve-edge residual leaves two vertices complete
to the five and a third with exactly two neighbors there. -/
theorem adjacent_sevens_twelve_five_set_unique_shape_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=12 →
    ∀ I⊆F,I.card=5 → (∀ x∈I,∀ y∈I,¬G.Adj x y) →
      (∃ c : V → Bool,lossOn G univ c≤32) ∨
      ((∀ x∈F\I,∀ y∈F\I,¬G.Adj x y) ∧ ∃ p∈F\I,
        (G.neighborFinset p∩I).card=2 ∧ ∀ y∈F\I,y≠p → ∀ t∈I,G.Adj y t) := by
  classical
  intro F size I sub five ind
  rcases AttachmentCut.adjacent_sevens_twelve_five_set_86 G sat order mass cap uv du dv size I sub five ind with free|cut
  · right
    refine ⟨free,?_⟩
    let P := F\I
    have eight : F.card=8 := (residual_edge_frame G sat.prop order cap uv du dv).1
    have three : P.card=3 := by rw [card_sdiff_of_subset sub,eight,five]
    have sep : Disjoint P I := disjoint_sdiff.symm
    have join : P∪I=F := sdiff_union_of_subset sub
    have star := PairCharge.adjacent_sevens_twelve_three_five_star_86 G sat order mass cap uv du dv size P I join sep three five free ind
    rcases star with ⟨p,pm,all⟩|⟨z,zm,all⟩
    · have eq := remaining G F P I join sep free ind size pm all
      rw [three,five] at eq
      have inner : mask G P p=∅ := eq_empty_iff_forall_notMem.mpr (fun t tm =>
        free p pm t (mem_inter.mp tm).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp tm).1))
      have h := mask_add G p P I sep
      rw [join,inner,card_empty,zero_add] at h
      refine ⟨p,pm,?_,all⟩
      change (mask G I p).card=2
      omega
    · have eq := remaining G F I P ((union_comm ..).trans join) sep.symm ind free size zm
        (fun y ym yz x xm => (all y ym yz x xm).symm)
      rw [five,three] at eq
      have empty : G.neighborFinset z∩F=∅ := card_eq_zero.mp (show (mask G F z).card=0 by omega)
      have cov : P∪I.erase z=F.erase z := by
        rw [←join,erase_union_distrib,erase_eq_of_notMem (fun h => Finset.disjoint_left.mp sep h zm)]
      have four : (I.erase z).card=4 := by rw [card_erase_of_mem zm,five]
      exact False.elim (adjacent_sevens_no_isolate_three_four_86 G sat order mass cap uv du dv z (sub zm) empty
        P (I.erase z) cov (sep.mono_right (erase_subset ..)) three four
        (fun x xm y ym => all y (mem_erase.mp ym).2 (mem_erase.mp ym).1 x xm))
  · exact Or.inl cut

#print axioms adjacent_sevens_twelve_five_set_unique_shape_86
end Erdos23AdjacentNine.IsolatedStar
