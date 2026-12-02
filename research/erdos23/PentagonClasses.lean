import CorePentagons

/-! Reconstruction from the attachment classes of a full-degree pentagon. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.PentagonClasses
open private neighbor_independent from AdjacentNine
open private SixCycleCut.nonedge_common from SixCycleCut

def tips (i : Fin 5) : Finset (Fin 5) := {i-1,i+1}
variable {V : Type*} [Fintype V] (G : SimpleGraph V)
noncomputable def trace (f : Fin 5 → V) (x : V) := univ.filter fun i => G.Adj (f i) x
noncomputable def pairClass (f : Fin 5 → V) (i : Fin 5) := univ.filter fun x => trace G f x=tips i
noncomputable def singleClass (f : Fin 5 → V) (i : Fin 5) := univ.filter fun x => trace G f x={i}
noncomputable def exceptions (f : Fin 5 → V) := univ.filter fun x => (trace G f x).card<2

private theorem patterns : ∀ P : Finset (Fin 5), (∀ i∈P,i+1∉P) →
    P.card≤2 ∧ (P.card=2 → ∃ j,P=tips j) ∧
    ∀ i,(i∈P ↔ P=tips (i-1) ∨ P=tips (i+1) ∨ P={i}) := by decide
private theorem distinct : ∀ i : Fin 5,
    tips (i-1)≠tips (i+1) ∧ tips (i-1)≠{i} ∧ tips (i+1)≠{i} := by decide
private theorem tips_size : ∀ i,(tips i).card=2 := by decide
private theorem compat : ∀ i j, Disjoint (tips i) (tips j) ↔ FullCycle.step i j=true := by decide
private theorem no_triangle : ∀ i j k,FullCycle.step i j=true → FullCycle.step i k=true →
    FullCycle.step j k=false := by decide

private theorem indep (ht : G.CliqueFree 3) {f : Fin 5 → V} (edges : ∀ k,G.Adj (f k) (f (k+1)))
    (x : V) (i : Fin 5) (h : i∈trace G f x) : i+1∉trace G f x := fun n =>
  neighbor_independent G ht x (f i) (f (i+1)) ((G.mem_neighborFinset _ _).mpr (mem_filter.mp h).2.symm)
    ((G.mem_neighborFinset _ _).mpr (mem_filter.mp n).2.symm) (edges i)

private theorem shape (ht : G.CliqueFree 3) {f : Fin 5 → V} (edges : ∀ k,G.Adj (f k) (f (k+1))) (x : V) :
    (trace G f x).card≤2 ∧ ((trace G f x).card=2 → ∃ j,trace G f x=tips j) ∧
    ∀ i,(i∈trace G f x ↔ trace G f x=tips (i-1) ∨ trace G f x=tips (i+1) ∨ trace G f x={i}) :=
  patterns (trace G f x) (indep G ht edges x)

private theorem rep (ht : G.CliqueFree 3) {f : Fin 5 → V} (edges : ∀ k,G.Adj (f k) (f (k+1))) (i : Fin 5) :
    trace G f (f i)=tips i := by
  apply Eq.symm
  apply eq_of_subset_of_card_le _ ((shape G ht edges _).1.trans_eq (tips_size i).symm)
  intro j jm
  have before : (i-1)+1=i := by omega
  rcases (show j=i-1 ∨ j=i+1 by simpa [tips] using jm) with rfl|rfl
  · exact mem_filter.mpr ⟨mem_univ _,by simpa only [before] using edges (i-1)⟩
  · exact mem_filter.mpr ⟨mem_univ _,(edges i).symm⟩

/-- Triangle-freeness allows at most two attachments per vertex.
The five degree sums give exactly four missing incidences relative to two
neighbours per vertex. -/
theorem four_missing_incidences (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (f : Fin 5 → V) (edges : ∀ k,G.Adj (f k) (f (k+1))) (full : ∀ k,G.degree (f k)=8) :
    let Z := univ.filter fun x => (trace G f x).card=0
    let S := univ.filter fun x => (trace G f x).card=1
    2*Z.card+S.card=4 ∧ (exceptions G f).card≤4 := by
  classical
  intro Z S
  have count : (∑ x,(trace G f x).card)=40 := calc
    _ = ∑ x,∑ i : Fin 5,if G.Adj (f i) x then 1 else 0 := by simp [trace]
    _ = ∑ i : Fin 5,G.degree (f i) := by rw [sum_comm]; simp [←G.card_neighborFinset_eq_degree,neighborFinset_eq_filter]
    _ = 40 := by simp [full]
  let n (x : V) := (trace G f x).card
  have each (x : V) : 2*(if n x=0 then 1 else 0)+(if n x=1 then 1 else 0)+n x=2 := by
    have lim : n x≤2 := (shape G ht edges x).1
    split <;> split <;> omega
  have all := sum_congr (s₁:=(univ : Finset V)) rfl fun x _ => each x
  simp only [sum_add_distrib,←mul_sum,sum_boole,Nat.cast_id,sum_const,card_univ,order,Nat.nsmul_eq_mul] at all
  change 2*Z.card+S.card+(∑ x,(trace G f x).card)=22*2 at all
  have eq : exceptions G f=Z∪S := by ext x; simp only [exceptions,Z,S,mem_filter,mem_union,mem_univ,true_and]; omega
  have bound := card_union_le Z S
  rw [eq]
  omega

/-- The five individual class widths are determined by the single
attachments at the five representatives. -/
theorem class_widths (ht : G.CliqueFree 3) (f : Fin 5 → V) (edges : ∀ k,G.Adj (f k) (f (k+1)))
    (full : ∀ k,G.degree (f k)=8) :
    let n (i) := (pairClass G f i).card
    let s (i) := (singleClass G f i).card
    ∀ i,n (i-1)+n (i+1)+s i=8 ∧ 2*n i+s i+s (i-1)+s (i+1)=8+s (i-2)+s (i+2) := by
  classical
  intro n s
  have row (i : Fin 5) : n (i-1)+n (i+1)+s i=8 := by
    have eq : pairClass G f (i-1)∪pairClass G f (i+1)∪singleClass G f i=G.neighborFinset (f i) := by
      ext x
      have h := (shape G ht edges x).2.2 i
      simp only [mem_union,pairClass,singleClass,mem_filter,mem_univ,true_and,G.mem_neighborFinset,or_assoc]
      simpa only [trace,mem_filter,mem_univ,true_and] using h.symm
    obtain ⟨p,q,r⟩ := distinct i
    have sep (P Q : Finset (Fin 5)) (ne : P≠Q) : Disjoint (univ.filter fun x => trace G f x=P)
          (univ.filter fun x => trace G f x=Q) := disjoint_left.mpr fun x xm ym =>
      ne ((mem_filter.mp xm).2.symm.trans (mem_filter.mp ym).2)
    have counts := congrArg card eq
    simp only [pairClass,singleClass] at counts
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨sep _ _ q,sep _ _ r⟩),card_union_of_disjoint (sep _ _ p),
      G.card_neighborFinset_eq_degree,full] at counts
    exact counts
  intro i
  refine ⟨row i,?_⟩
  have h0 := row i
  have h1 := row (i-1)
  have h2 := row (i+1)
  have h3 := row (i-2)
  have h4 := row (i+2)
  have rotate : ∀ i : Fin 5,
      (i-1-1=i-2 ∧ i-1+1=i ∧ i+1-1=i ∧ i+1+1=i+2 ∧
       i-2-1=i+2 ∧ i-2+1=i-1 ∧ i+2-1=i+1 ∧ i+2+1=i-2) := by decide
  obtain ⟨a,b,c,d,e,g,h,k⟩ := rotate i
  rw [a,b] at h1
  rw [c,d] at h2
  rw [e,g] at h3
  rw [h,k] at h4
  omega

private theorem compatible (ht : G.CliqueFree 3) {f : Fin 5 → V} {x y : V} {i j : Fin 5}
    (xm : trace G f x=tips i) (ym : trace G f y=tips j) (xy : G.Adj x y) : FullCycle.step i j=true := by
  apply (compat i j).mp
  rw [←xm,←ym]
  exact disjoint_left.mpr fun k xk yk => neighbor_independent G ht (f k) x y
    ((G.mem_neighborFinset _ _).mpr (mem_filter.mp xk).2) ((G.mem_neighborFinset _ _).mpr (mem_filter.mp yk).2) xy

/-- All regular-to-regular edges are determined by the two class labels
and the common neighbours amongst the exceptional vertices. -/
theorem reconstruct_pairs (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (f : Fin 5 → V) (edges : ∀ k,G.Adj (f k) (f (k+1))) :
    ∀ i j,∀ x∈pairClass G f i,∀ y∈pairClass G f j,
    G.Adj x y ↔ FullCycle.step i j=true ∧ ¬∃ z∈exceptions G f,G.Adj z x ∧ G.Adj z y := by
  classical
  intro i j x xm y ym
  have tx := (mem_filter.mp xm).2
  have ty := (mem_filter.mp ym).2
  constructor
  · intro xy
    exact ⟨compatible G sat.prop tx ty xy, fun ⟨z,_,zx,zy⟩ => neighbor_independent G sat.prop z x y
      ((G.mem_neighborFinset _ _).mpr zx) ((G.mem_neighborFinset _ _).mpr zy) xy⟩
  · rintro ⟨st,no⟩
    by_contra miss
    have ne : x≠y := by rintro rfl; have k := (compat i j).mpr st; rw [←tx,←ty,disjoint_self] at k; have := tips_size i; rw [←tx,k] at this; contradiction
    obtain ⟨z,xz,yz⟩ := SixCycleCut.nonedge_common G sat ne miss
    have reg : 2≤(trace G f z).card := by
      by_contra! small
      exact no ⟨z,mem_filter.mpr ⟨mem_univ _,small⟩,xz.symm,yz.symm⟩
    obtain ⟨k,tk⟩ := (shape G sat.prop edges z).2.1 (le_antisymm (shape G sat.prop edges z).1 reg)
    have ik := compatible G sat.prop tx tk xz
    have jk := compatible G sat.prop ty tk yz
    simpa [jk] using no_triangle i j k st ik

-- Pick one representative adjacent to the first type and another
-- adjacent to the second. They miss each other and the opposite type.
private theorem witnesses : ∀ i j,FullCycle.step i j=true →
    ∃ k∈tips i,∃ l∈tips j,k∉tips j ∧ l∉tips i ∧ k∉tips l := by decide

/-- Between consecutive regular classes the missing pairs of full-degree
vertices form a matching, even when exceptional vertices are present. -/
theorem missing_full_pairs_match (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ w,G.degree w≤8)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (f : Fin 5 → V)
    (edges : ∀ k,G.Adj (f k) (f (k+1))) (full : ∀ k,G.degree (f k)=8) :
    ∀ i j,FullCycle.step i j=true → ∀ x∈pairClass G f i,G.degree x=8 →
      ((pairClass G f j).filter fun y => G.degree y=8 ∧ ¬G.Adj x y).card≤1 := by
  classical
  intro i j st x xm dx
  obtain ⟨k,ki,l,lj,kj,li,kl⟩ := witnesses i j st
  have adj {w : V} {t : Fin 5} (wm : w∈pairClass G f t) (n : Fin 5) : G.Adj (f n) w ↔ n∈tips t := by
    have eq : trace G f w=tips t := (mem_filter.mp wm).2
    simp only [←eq,trace,mem_filter,mem_univ,true_and]
  have root := (adj xm k).mpr ki
  have lx : ¬G.Adj x (f l) := fun e => li ((adj xm l).mp e.symm)
  have no : ¬G.Adj (f k) (f l) := fun e => kl (rep G sat.prop edges l ▸
    (mem_filter.mpr ⟨mem_univ _,e⟩ : k∈trace G f (f l)))
  let R := (G.neighborFinset (f k)∪G.neighborFinset x)ᶜ
  have lr : f l∈R := by simpa [R] using And.intro no lx
  have inside {w : V} (wm : w∈pairClass G f j) (off : ¬G.Adj x w) : w∈R := by
    simpa [R] using And.intro (fun e => kj ((adj wm k).mp e)) off
  apply card_le_one.mpr
  intro y ym z zm
  obtain ⟨yc,dy,xy⟩ := mem_filter.mp ym
  obtain ⟨zc,dz,xz⟩ := mem_filter.mp zm
  have ly := (adj yc l).mpr lj
  have lz := (adj zc l).mpr lj
  have match' := TwinPathCut.unique_full_partner G sat order mass cap root (full k) dx bad
    (f l) lr y (inside yc xy) (f l) lr z (inside zc xz) ly lz (full l) dy (full l) dz
  exact (match'.resolve_right fun e => lz.ne e.1).2

/-- An exceptional vertex cannot have two full neighbours on one side of
a consecutive pair of classes and one full neighbour on the other. -/
theorem witness_rectangle (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ w,G.degree w≤8)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (f : Fin 5 → V)
    (edges : ∀ k,G.Adj (f k) (f (k+1))) (full : ∀ k,G.degree (f k)=8) :
    ∀ i j,FullCycle.step i j=true → ∀ z : V,
    let row (t : Fin 5) := (pairClass G f t).filter fun w => G.degree w=8 ∧ G.Adj z w
    (row i).Nonempty → (row j).card≤1 := by
  classical
  intro i j st z row ⟨x,xm⟩
  obtain ⟨xc,dx,zx⟩ := mem_filter.mp xm
  refine (card_le_card ?_).trans (missing_full_pairs_match G sat order mass cap bad f edges full i j st x xc dx)
  intro y ym
  obtain ⟨yc,dy,zy⟩ := mem_filter.mp ym
  exact mem_filter.mpr ⟨yc,dy,neighbor_independent G sat.prop z x y
    ((G.mem_neighborFinset _ _).mpr zx) ((G.mem_neighborFinset _ _).mpr zy)⟩

#print axioms four_missing_incidences
#print axioms class_widths
#print axioms reconstruct_pairs
#print axioms missing_full_pairs_match
#print axioms witness_rectangle


open private CorePentagons.few_low from CorePentagons

omit [Fintype V] in
private theorem missed_iff {f : Fin 5 → V} {z : V} :
    (trace G f z).card=0 ↔ ∀ k,¬G.Adj (f k) z := by
  simp [card_eq_zero,trace,filter_eq_empty_iff]

-- Replacing one cycle vertex by a full vertex of its class preserves
-- both incident cycle edges. It can only lose a vertex with a single
-- old attachment, and there are none when two vertices were missed.
private theorem improve (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ w,G.degree w≤8)
    (q : V) (f : Fin 5 → V) (inj : Function.Injective f) (away : ∀ k,f k≠q)
    (edges : ∀ k,G.Adj (f k) (f (k+1))) (full : ∀ k,G.degree (f k)=8) :
    ∃ g : Fin 5 → V,Function.Injective g ∧ (∀ k,g k≠q) ∧ (∀ k,G.Adj (g k) (g (k+1))) ∧
      (∀ k,G.degree (g k)=8) ∧ (univ.filter fun x => (trace G g x).card=0).card≤1 := by
  classical
  let Z := univ.filter fun x => (trace G f x).card=0
  let S := univ.filter fun x => (trace G f x).card=1
  have eq := (four_missing_incidences G sat.prop order f edges full).1
  change 2*Z.card+S.card=4 at eq
  by_cases good : Z.card≤1
  · exact ⟨f,inj,away,edges,full,good⟩
  have two : Z.card=2 := by omega
  have empty : S=∅ := card_eq_zero.mp (by omega)
  obtain ⟨a,b,ab,pair⟩ := card_eq_two.mp two
  have total := sum_congr (s₁:=(univ : Finset V)) rfl fun w _ => Nat.sub_add_cancel (cap w)
  rw [sum_add_distrib,G.sum_degrees_eq_twice_card_edges,mass,sum_const,card_univ,order,Nat.nsmul_eq_mul] at total
  have df := sum_le_sum_of_subset (f:=fun x => 8-G.degree x) (subset_univ ({a,b}:Finset V))
  rw [sum_pair ab] at df
  obtain ⟨z,zm,dz⟩ : ∃ z∈Z,6≤G.degree z := by
    by_cases ha : 6≤G.degree a
    · exact ⟨a,pair ▸ mem_insert_self ..,ha⟩
    · exact ⟨b,pair ▸ mem_insert_of_mem (mem_singleton_self _),by omega⟩
  have miss {x : V} (m : x∈Z) : ∀ k,¬G.Adj (f k) x := (missed_iff G).mp (mem_filter.mp m).2
  let L := univ.filter fun w => G.degree w<8
  have small : L.card≤4 := CorePentagons.few_low G order mass cap
  obtain ⟨w,zw,dw,wq⟩ : ∃ w,G.Adj z w ∧ G.degree w=8 ∧ w≠q := by
    by_contra! none
    have sub : G.neighborFinset z⊆insert q L := by
      intro w wm
      by_cases wq : w=q
      · exact mem_insert.mpr (.inl wq)
      · have ne : G.degree w≠8 := fun h => wq (none w ((G.mem_neighborFinset _ _).mp wm) h)
        have cw := cap w
        exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,by omega⟩)
    have h := (card_le_card sub).trans (card_insert_le ..)
    rw [G.card_neighborFinset_eq_degree] at h
    omega
  have reg : (trace G f w).card=2 := by
    have max := (shape G sat.prop edges w).1
    have notOne : (trace G f w).card≠1 := fun h => notMem_empty w
      (empty ▸ (mem_filter.mpr ⟨mem_univ _,h⟩ : w∈S))
    have notZero : (trace G f w).card≠0 := by
      intro h
      have avoid (k) : ¬G.Adj z (f k) ∧ ¬G.Adj w (f k) := And.intro (fun e => miss zm k e.symm)
        (fun e => (missed_iff G).mp h k e.symm)
      have cyc (k l : Fin 5) (next : FullCycle.step k l=true) : G.Adj (f k) (f l) := by
        rcases of_decide_eq_true next with kl|lk
        · exact kl ▸ edges k
        · exact lk ▸ (edges l).symm
      have h83 := SixSeven.full_pentagon_at_most_83 G sat order cap zw f avoid full cyc
      omega
    omega
  obtain ⟨i,ti⟩ := (shape G sat.prop edges w).2.1 reg
  let g := Function.update f i w
  have atI : g i=w := Function.update_self ..
  have other {k : Fin 5} (ki : k≠i) : g k=f k := Function.update_of_ne ki ..
  have distinctW (k : Fin 5) : w≠f k := fun h => miss zm k (h ▸ zw.symm)
  have gi : Function.Injective g := by
    intro k l h
    by_cases ki : k=i <;> by_cases li : l=i
    · exact ki.trans li.symm
    · exact (distinctW l (by simpa only [ki,atI,other li] using h)).elim
    · exact (distinctW k (by simpa only [li,atI,other ki] using h.symm)).elim
    · exact inj (by simpa only [other ki,other li] using h)
  have adjacent (k : Fin 5) (km : k∈tips i) : G.Adj (f k) w := (mem_filter.mp (ti.symm ▸ km : k∈trace G f w)).2
  have ge (k : Fin 5) : G.Adj (g k) (g (k+1)) := by
    by_cases ki : k=i
    · subst k
      rw [atI,other (show i+1≠i by omega)]
      exact (adjacent _ (mem_insert_of_mem (mem_singleton_self _))).symm
    by_cases li : k+1=i
    · rw [li,atI,other ki]
      exact adjacent k (mem_insert.mpr (.inl (by omega)))
    · rw [other ki,other li]
      exact edges k
  let W := univ.filter fun x => (trace G g x).card=0
  have sub : W⊆Z.erase z := by
    intro x xm
    have nx := (missed_iff G).mp (mem_filter.mp xm).2
    have xz : x≠z := fun h => nx i (by simpa only [atI,h] using zw.symm)
    have rows : trace G f x⊆{i} := by
      intro k km
      by_contra off
      have ki : k≠i := fun e => off (e ▸ mem_singleton_self _)
      exact nx k (by simpa only [other ki] using (show G.Adj (f k) x from (mem_filter.mp km).2))
    have size := card_le_card rows
    rw [card_singleton] at size
    have ne : (trace G f x).card≠1 := fun h => notMem_empty x (empty ▸ (mem_filter.mpr ⟨mem_univ _,h⟩ : x∈S))
    exact mem_erase.mpr ⟨xz,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩
  have sz := card_le_card sub
  rw [card_erase_of_mem zm,two] at sz
  refine ⟨g,gi,?_,ge,?_,sz⟩
  · intro k
    by_cases h : k=i
    · simpa only [h,atI] using wq
    · simpa only [other h] using away k
  · intro k
    by_cases h : k=i
    · exact (congrArg (fun x => G.degree x) ((congrArg g h).trans atI)).trans dw
    · exact (congrArg (fun x => G.degree x) (other h)).trans (full k)

/-- An arbitrary vertex can be excluded from a full-degree pentagon
which dominates at least 21 of the graph's 22 vertices. -/
theorem almost_dominating_cycle_avoiding_vertex (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ w,G.degree w≤8)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (q : V) :
    ∃ g : Fin 5 → V,Function.Injective g ∧ (∀ k,g k≠q) ∧ (∀ k,G.Adj (g k) (g (k+1))) ∧
      (∀ k,G.degree (g k)=8) ∧ (univ.filter fun x => (trace G g x).card=0).card≤1 := by
  classical
  obtain ⟨a,am,b,bm,c,cm,d,dm,e,em,nd,ab,bc,cd,de,ea⟩ := CorePentagons.pentagon_avoiding_vertex G sat order mass cap bad q
  let f : Fin 5 → V := ![a,b,c,d,e]
  have fi : Function.Injective f := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [f]
  have all (k : Fin 5) : f k≠q ∧ G.degree (f k)=8 := by
    fin_cases k <;> first | exact ⟨(mem_erase.mp am).1,(mem_filter.mp (mem_erase.mp am).2).2⟩ |
      exact ⟨(mem_erase.mp bm).1,(mem_filter.mp (mem_erase.mp bm).2).2⟩ |
      exact ⟨(mem_erase.mp cm).1,(mem_filter.mp (mem_erase.mp cm).2).2⟩ |
      exact ⟨(mem_erase.mp dm).1,(mem_filter.mp (mem_erase.mp dm).2).2⟩ |
      exact ⟨(mem_erase.mp em).1,(mem_filter.mp (mem_erase.mp em).2).2⟩
  have ge (k : Fin 5) : G.Adj (f k) (f (k+1)) := by fin_cases k <;> first | exact ab | exact bc | exact cd | exact de | exact ea
  exact improve G sat order mass cap q f fi (fun k => (all k).1) ge (fun k => (all k).2)

#print axioms almost_dominating_cycle_avoiding_vertex
end Erdos23AdjacentNine.PentagonClasses
