import SingleEdgeModel

/-! Graph realization of the four-singleton degree-deficit certificate. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SingleEdgeCut
open PentagonClasses SingleEdgeModel
open private PentagonClasses.rep PentagonClasses.tips_size from PentagonClasses
open private DominatingPentagon.opposite DominatingPentagon.in_residual from DominatingPentagon
open private PathExchange.six_of_full from PathExchange
open private PentagonCuts.Tag PentagonCuts.block PentagonCuts.partition PentagonCuts.allowed PentagonCuts.edge_allowed from PentagonCuts
open private PentagonDeficit.low PentagonDeficit.low_charge from PentagonDeficit
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem list_card : ∀ b i,(univ.filter fun v => pos b v=i).card=singles b i := by decide

private theorem enumerate {f : Fin 5 → V} {b : Bool} (h : ∀ i,(singleClass G f i).card=singles b i) :
    ∃ z : Fin 4 → V,Function.Injective z ∧ (∀ v,trace G f (z v)={pos b v}) ∧
      ∀ i,(univ.filter fun v => pos b v=i).image z=singleClass G f i := by
  classical
  let E (i : Fin 5) : {v : Fin 4 // pos b v=i} ≃ ↥(singleClass G f i) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype,Fintype.card_coe,list_card,h])
  let z (v : Fin 4) : V := (E (pos b v) ⟨v,rfl⟩).val
  have valAt (i : Fin 5) (v : Fin 4) (hv : pos b v=i) : z v=(E i ⟨v,hv⟩).val := by subst i; rfl
  have tz (v : Fin 4) : trace G f (z v)={pos b v} := (mem_filter.mp (E _ ⟨v,rfl⟩).property).2
  refine ⟨z,?_,tz,?_⟩
  · intro v w eq
    have same : pos b v=pos b w := singleton_inj.mp ((tz v).symm.trans (by simpa only [eq] using tz w))
    have e := (valAt _ v same).symm.trans eq
    exact congrArg Subtype.val ((E _).injective (Subtype.ext e))
  · intro i
    ext x
    constructor
    · rintro hx
      obtain ⟨v,vm,rfl⟩ := mem_image.mp hx
      exact mem_filter.mpr ⟨mem_univ _,(tz v).trans (congrArg singleton (mem_filter.mp vm).2)⟩
    · intro hx
      let v := (E i).symm ⟨x,hx⟩
      exact mem_image.mpr ⟨v.val,mem_filter.mpr ⟨mem_univ _,v.property⟩,
        (valAt i v.val v.property).trans (congrArg Subtype.val ((E i).apply_symm_apply ⟨x,hx⟩))⟩

private noncomputable def edgeSet (z : Fin 4 → V) := univ.filter fun e => G.Adj (z (fstEnd e)) (z (sndEnd e))

omit [Fintype V] in
private theorem sym_eq {a b c d : V} : s(a,b)=s(c,d) ↔ (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by simp
private theorem uniqueEnds : ∀ e d,(fstEnd e=fstEnd d ∧ sndEnd e=sndEnd d) ∨
    (fstEnd e=sndEnd d ∧ sndEnd e=fstEnd d) → e=d := by decide

/-- Three disjoint families use the two-edge budget opposite an occupied
position: edges from its representative to singles, edges between interior
singles, and edges from the chosen single to the other vertices of its class. -/
theorem residual_budget (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ w,G.degree w≤8)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (f : Fin 5 → V)
    (edges : ∀ k,G.Adj (f k) (f (k+1))) (full : ∀ k,G.degree (f k)=8)
    (b : Bool) (z : Fin 4 → V) (inj : Function.Injective z) (tz : ∀ v,trace G f (z v)={pos b v}) (v : Fin 4) :
    let i := pos b v
    let M := univ.filter fun e => G.Adj (z (fstEnd e)) (z (sndEnd e))
    singles b i+(interior b M i).card+(((pairClass G f i).erase (f i)).filter (G.Adj (z v))).card≤2 := by
  classical
  intro i M
  obtain ⟨l,r,li,ri,eq⟩ := DominatingPentagon.opposite i
  have root := edges (i+2)
  rw [eq] at root
  let R := (G.neighborFinset (f (i+2))∪G.neighborFinset (f (i+3)))ᶜ
  let T := G.edgeFinset.filter fun e => e.toFinset⊆R
  have small : T.card≤2 := by
    rw [show T.card=(G.induce (R:Set V)).edgeFinset.card from G.card_filter_edgeFinset_toFinset_subset R]
    exact ClawCut.at_most_two_residual_edges G sat order mass cap root
      (PathExchange.six_of_full G sat.prop order root (full _) (full _)) bad
  have put {x y : V} (xr : x∈R) (yr : y∈R) (xy : G.Adj x y) : s(x,y)∈T :=
    mem_filter.mpr ⟨G.mem_edgeFinset.mpr xy,by simpa only [Sym2.toFinset_mk_eq,insert_subset_iff,singleton_subset_iff] using And.intro xr yr⟩
  have rr {x : V} (tx : trace G f x=tips i) : x∈R := DominatingPentagon.in_residual G (tx ▸ l) (tx ▸ r)
  have sr (w : Fin 4) (ins : inside i (pos b w)) : z w∈R :=
    DominatingPentagon.in_residual G (by simpa only [tz,mem_singleton] using ins.1.symm)
      (by simpa only [tz,mem_singleton] using ins.2.symm)
  have centre : inside i i := ⟨li.symm,ri.symm⟩
  have diff {x : V} (tx : trace G f x=tips i) (w : Fin 4) : x≠z w := by
    intro h
    have eqt := tx.symm.trans (h ▸ tz w)
    have c := congrArg card eqt
    simp only [PentagonClasses.tips_size,card_singleton] at c
    omega
  have tf := PentagonClasses.rep G sat.prop edges i
  let U := univ.filter fun w => pos b w=i
  let P := ((pairClass G f i).erase (f i)).filter (G.Adj (z v))
  let A := U.image fun w => s(f i,z w)
  let B := (interior b M i).image fun e => s(z (fstEnd e),z (sndEnd e))
  let C := P.image fun x => s(z v,x)
  have disAB : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    rintro e ea eb
    obtain ⟨w,_,rfl⟩ := mem_image.mp ea
    obtain ⟨d,_,h⟩ := mem_image.mp eb
    rcases sym_eq.mp h.symm with h|h
    · exact diff tf _ h.1
    · exact diff tf _ h.1
  have disAC : Disjoint A C := by
    apply Finset.disjoint_left.mpr
    intro e ea ec
    obtain ⟨w,_,rfl⟩ := mem_image.mp ea
    obtain ⟨x,xm,h⟩ := mem_image.mp ec
    rcases sym_eq.mp h.symm with h|h
    · exact diff tf _ h.1
    · exact (mem_erase.mp (mem_filter.mp xm).1).1 h.1.symm
  have disBC : Disjoint B C := by
    apply Finset.disjoint_left.mpr
    intro e eb ec
    obtain ⟨d,_,rfl⟩ := mem_image.mp eb
    obtain ⟨x,xm,h⟩ := mem_image.mp ec
    have tx : trace G f x=tips i := (mem_filter.mp (mem_erase.mp (mem_filter.mp xm).1).2).2
    rcases sym_eq.mp h with h|h
    · exact diff tx _ h.2
    · exact diff tx _ h.2
  have sub : A∪B∪C⊆T := by
    apply union_subset (union_subset ?_ ?_) ?_
    · intro e em
      obtain ⟨w,wm,rfl⟩ := mem_image.mp em
      have wi := (mem_filter.mp wm).2
      have h : i∈trace G f (z w) := by rw [tz,wi]; exact mem_singleton_self _
      exact put (rr tf) (sr w (wi ▸ centre)) (mem_filter.mp h).2
    · intro e em
      obtain ⟨d,dm,rfl⟩ := mem_image.mp em
      obtain ⟨md,dx,dy⟩ := mem_filter.mp dm
      exact put (sr _ dx) (sr _ dy) (mem_filter.mp md).2
    · intro e em
      obtain ⟨x,xm,rfl⟩ := mem_image.mp em
      obtain ⟨xp,zx⟩ := mem_filter.mp xm
      exact put (sr v centre) (rr (mem_filter.mp (mem_erase.mp xp).2).2) zx
  have ca : A.card=singles b i := by
    apply Eq.trans (card_image_of_injective _ ?_) (list_card b i)
    intro x y h
    rcases sym_eq.mp h with h|h
    · exact inj h.2
    · exact inj (h.2.trans h.1)
  have cb : B.card=(interior b M i).card := by
    apply card_image_of_injective
    intro x y h
    exact uniqueEnds x y ((sym_eq.mp h).imp (fun e => ⟨inj e.1,inj e.2⟩) (fun e => ⟨inj e.1,inj e.2⟩))
  have cc : C.card=P.card := by
    apply card_image_of_injective
    intro x y h
    rcases sym_eq.mp h with h|h
    · exact h.2
    · exact h.2.trans h.1
  have bound := (card_le_card sub).trans small
  rwa [card_union_of_disjoint (disjoint_union_left.mpr ⟨disAC,disBC⟩),card_union_of_disjoint disAB,ca,cb,cc] at bound

private def relation (M : Finset (Fin 6)) (v w : Fin 4) : Bool := decide
  (∃ e∈M,(fstEnd e=v ∧ sndEnd e=w) ∨ (fstEnd e=w ∧ sndEnd e=v))
private theorem degree_table : ∀ M v,(univ.filter (fun w => relation M v w=true)).card=singleDeg M v := by decide
private theorem all_pairs : ∀ v w : Fin 4,v≠w →
    ∃ e,(fstEnd e=v ∧ sndEnd e=w) ∨ (fstEnd e=w ∧ sndEnd e=v) := by decide
omit [Fintype V] in
private theorem rel_iff {z : Fin 4 → V} (v w : Fin 4) :
    relation (edgeSet G z) v w=true ↔ G.Adj (z v) (z w) := by
  classical
  change decide _=true ↔ _
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨e,em,h⟩
    have a : G.Adj (z (fstEnd e)) (z (sndEnd e)) := (mem_filter.mp em).2
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact a
    · exact a.symm
  · intro h
    obtain ⟨e,he⟩ := all_pairs v w (fun eq => h.ne (congrArg z eq))
    refine ⟨e,mem_filter.mpr ⟨mem_univ _,?_⟩,he⟩
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h
    · exact h.symm

private theorem regular_options : ∀ b i (a : PentagonCuts.Tag),
    PentagonCuts.allowed (singles b) (i,2) a=true →
    a.2=2 ∨ a=(i,0) ∨ a=(i,1) ∨ a=(i+2,1) ∨ a=(i-2,1) := by decide

/-- The 86-edge, maximum-degree-eight case of the seventeen-edge cut bound. -/
theorem cut_at_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ w,G.degree w≤8) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  have nn : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨f,_,_,edges,full,dom,profiles⟩ := PentagonDeficit.two_profiles_avoiding_vertex G sat order mass cap bad (Classical.choice nn)
  obtain ⟨b,prof⟩ : ∃ b : Bool,(fun i => (singleClass G f i).card)=singles b := by
    rcases profiles with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  have hs (i : Fin 5) := congrFun prof i
  obtain ⟨z,inj,tz,groups⟩ := enumerate G hs
  let M := edgeSet G z
  have budget (v : Fin 4) := residual_budget G sat order mass cap bad f edges full b z inj tz v
  have validM : valid b M := fun v => by
    have h := budget v
    dsimp only at h
    change singles b (pos b v)+(interior b M (pos b v)).card≤2
    exact (Nat.le_add_right _ _).trans h
  have n (i : Fin 5) : (pairClass G f i).card=widths b i := by
    have eq := (class_widths G sat.prop f edges full i).2
    change 2*(pairClass G f i).card + _ + _ + _ = _ at eq
    simp only [hs] at eq
    have check : ∀ (p : Bool) (k : Fin 5),2*widths p k+singles p k+singles p (k-1)+singles p (k+1)
        =8+singles p (k-2)+singles p (k+2) := by decide
    have := check b i
    omega
  let B := PentagonCuts.block G f
  let P (i : Fin 5) := (pairClass G f i).erase (f i)
  let l (i : Fin 5) := (PentagonDeficit.low G (P i)).card
  let D (i : Fin 5) := ∑ x∈singleClass G f i,(8-G.degree x)
  have bP (i : Fin 5) : B (i,1)=P i := by simp [B,P,PentagonCuts.block]
  have bS (i : Fin 5) : B (i,2)=singleClass G f i := by simp [B,PentagonCuts.block]
  have psize (i : Fin 5) : (P i).card=widths b i-1 := by
    have mem : f i∈pairClass G f i := mem_filter.mpr ⟨mem_univ _,PentagonClasses.rep G sat.prop edges i⟩
    simp only [P,card_erase_of_mem mem,n]
  obtain ⟨label,fib⟩ := PentagonCuts.partition G sat.prop edges dom
  have own (x : V) : x∈B (label x) := by
    change x∈PentagonCuts.block G f (label x)
    rw [←fib]; exact mem_filter.mpr ⟨mem_univ _,rfl⟩
  have total : (∑ i,(l i+D i))≤4 := by
    have grouped := sum_fiberwise univ label (fun x => 8-G.degree x)
    simp_rw [fib] at grouped
    rw [Fintype.sum_prod_type] at grouped
    have tot := sum_congr (s₁:=(univ : Finset V)) rfl fun x _ => Nat.sub_add_cancel (cap x)
    rw [sum_add_distrib,G.sum_degrees_eq_twice_card_edges,mass,sum_const,card_univ,order,Nat.nsmul_eq_mul] at tot
    have eq : (∑ x,(8-G.degree x))=4 := by omega
    rw [←eq,←grouped]
    apply sum_le_sum
    intro i _
    have lc := PentagonDeficit.low_charge G (P i)
    rw [Fin.sum_univ_three]
    change l i+D i≤(∑ x∈B (i,0),(8-G.degree x))+(∑ x∈B (i,1),(8-G.degree x))+(∑ x∈B (i,2),(8-G.degree x))
    rw [bP,bS]
    dsimp only [D,l]
    omega
  have boundZ (v : Fin 4) : G.degree (z v)≤bound b M l v := by
    let i := pos b v
    let j := i+2
    let k := i-2
    let H (t : Fin 5) := (P t).filter (G.Adj (z v))
    let S := (univ.filter fun w => relation M v w=true).image z
    have sc : S.card=singleDeg M v := (card_image_of_injective _ inj).trans (degree_table M v)
    have zv : z v∈B (i,2) := by rw [bS]; exact mem_filter.mpr ⟨mem_univ _,tz v⟩
    have sub : G.neighborFinset (z v)⊆insert (f i) (H i ∪ S ∪ (H j ∪ H k)) := by
      intro x xm
      have zx := (G.mem_neighborFinset _ _).mp xm
      have xc := own x
      have al := PentagonCuts.edge_allowed G sat order mass cap bad f edges full zv xc zx
      rw [prof] at al
      rcases regular_options b i (label x) al with two|c|h|p|q
      · have eq : label x=((label x).1,2) := Prod.ext rfl two
        have xs : x∈singleClass G f (label x).1 := by
          exact (bS _ ▸ (show x∈B ((label x).1,2) from eq ▸ xc))
        obtain ⟨w,_,rfl⟩ := mem_image.mp ((groups _).symm ▸ xs)
        exact mem_insert_of_mem (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,(rel_iff G v w).mpr zx⟩,rfl⟩)))
      · rw [c] at xc
        have eq : x=f i := by simpa [B,PentagonCuts.block] using xc
        exact mem_insert.mpr (.inl eq)
      · rw [h,bP] at xc
        exact mem_insert_of_mem (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨xc,zx⟩)))
      · rw [p,bP] at xc
        exact mem_insert_of_mem (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨xc,zx⟩)))
      · rw [q,bP] at xc
        exact mem_insert_of_mem (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨xc,zx⟩)))
    have h0 := (card_le_card sub).trans (card_insert_le ..)
    rw [G.card_neighborFinset_eq_degree] at h0
    have h1 := card_union_le (H i∪S) (H j∪H k)
    have h2 := card_union_le (H i) S
    rw [sc] at h2
    have h3 := card_union_le (H j) (H k)
    have st : ∀ m : Fin 5,FullCycle.step (m+2) (m-2)=true := by decide
    have fl := PentagonDeficit.flank_bound G sat order mass cap bad f edges full (z v) j k (st i)
    change (H j).card+(H k).card≤max ((P j).card+l k) (max ((P k).card+l j) (2+l j+l k)) at fl
    rw [psize,psize] at fl
    have hb := budget v
    change singles b i+(interior b M i).card+(H i).card≤2 at hb
    change G.degree (z v)≤3-singles b i-(interior b M i).card+singleDeg M v+
      max (widths b j-1+l k) (max (widths b k-1+l j) (2+l j+l k))
    omega
  let d (v : Fin 4) := 8-G.degree (z v)
  have sumD : (∑ i,D i)=∑ v,d v := by
    have fiber (i : Fin 5) : D i=∑ v∈univ.filter (fun w => pos b w=i),d v := by
      dsimp only [D]
      rw [←groups,sum_image (fun _ _ _ _ eq => inj eq)]
    simp_rw [fiber]
    exact sum_fiberwise univ (pos b) d
  have lowPair : (if b then 0 else 1)≤d 2+d 3 := by
    cases b
    · have m (v : Fin 4) : z v∈singleClass G f (pos false v) := mem_filter.mpr ⟨mem_univ _,tz v⟩
      have alt := (DominatingPentagon.single_attachment_bounds G sat order mass cap bad f edges full 4).2
        (z 2) (m 2) (z 3) (m 3) (fun eq => (by decide : (2:Fin 4)≠3) (inj eq))
      dsimp only [d]; simp only [Bool.false_eq_true,if_false]; omega
    · exact Nat.zero_le _
  have charges (v : Fin 4) : 8-bound b M l v≤d v := Nat.sub_le_sub_left (boundZ v) 8
  have needed : required b M l≤∑ v,d v := by
    rw [Fin.sum_univ_four]
    have a := charges 0
    have c := charges 1
    have e := charges 2
    have h := charges 3
    dsimp only [required]
    omega
  rw [sum_add_distrib,sumD] at total
  have cert := certificate b M l validM (by omega)
  omega

open private neighbor_independent from AdjacentNine

/-- At 86 edges, a putative counterexample of maximum degree at most nine
has one to seven independent vertices of degree nine. Each of their
neighbourhoods needs four deficit units, and two such neighbourhoods
must share at least four minus the number of degree-nine vertices. -/
theorem degree_nine_frontier (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ w,G.degree w≤9)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let A := univ.filter fun x => G.degree x=9
    let δ (x : V) := 8-G.degree x
    1≤A.card ∧ A.card≤7 ∧ (∀ x∈A,∀ y∈A,¬G.Adj x y) ∧ (∑ x,δ x)=A.card+4 ∧
    (∀ x∈A,4≤∑ w∈G.neighborFinset x,δ w) ∧
    (∀ x∈A,∀ y∈A,4≤A.card+∑ w∈G.neighborFinset x∩G.neighborFinset y,δ w) := by
  classical
  intro A δ
  have memA (x : V) : x∈A ↔ G.degree x=9 := by simp [A]
  have first : 1≤A.card := by
    by_contra! h
    have empty : A=∅ := card_eq_zero.mp (by omega)
    apply bad (cut_at_86 G sat order mass ?_)
    intro x
    have ne : G.degree x≠9 := fun eq => notMem_empty x (empty ▸ (memA x).mpr eq)
    have := cap x
    omega
  have independent := (obstruction_profile G sat.prop order cap bad).1
  have fail (S : Finset V) (hS : ∀ x∈S,∀ y∈S,¬G.Adj x y) : (∑ x∈S,G.degree x)≤68 := by
    have eq := independent_identity G S hS
    have no : 34<lossOn G univ (fun x => decide (x∈S)) := by
      by_contra! h; exact bad ⟨_,h⟩
    omega
  have hi := fail A independent
  have sumHi := sum_congr (s₁:=A) rfl fun x xm => (memA x).mp xm
  rw [sum_const,Nat.nsmul_eq_mul] at sumHi
  have per (x : V) : G.degree x+δ x=8+(if G.degree x=9 then 1 else 0) := by
    dsimp only [δ]
    have := cap x
    split <;> omega
  have total := sum_congr (s₁:=(univ : Finset V)) rfl fun x _ => per x
  rw [sum_add_distrib,sum_add_distrib,G.sum_degrees_eq_twice_card_edges,mass,sum_const,card_univ,order,Nat.nsmul_eq_mul] at total
  simp only [sum_boole,Nat.cast_id] at total
  change 2*86+(∑ x,δ x)=22*8+A.card at total
  have insideN (x : V) (xm : x∈A) : 4≤∑ w∈G.neighborFinset x,δ w := by
    have deg := (memA x).mp xm
    have upper := fail (G.neighborFinset x) (fun u um v vm => neighbor_independent G sat.prop x u v um vm)
    have own (y : V) (ym : y∈G.neighborFinset x) : G.degree y+δ y=8 := by
      have ne : G.degree y≠9 := fun h => independent x xm y ((memA y).mpr h) ((G.mem_neighborFinset _ _).mp ym)
      simpa [ne] using per y
    have sumN := sum_congr (s₁:=G.neighborFinset x) rfl own
    rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,G.card_neighborFinset_eq_degree,deg] at sumN
    omega
  refine ⟨first,by omega,independent,by omega,insideN,?_⟩
  intro x xm y ym
  have a := insideN x xm
  have b := insideN y ym
  have union := sum_le_sum_of_subset (f:=δ) (subset_univ (G.neighborFinset x∪G.neighborFinset y))
  have combine := sum_union_inter (s₁:=G.neighborFinset x) (s₂:=G.neighborFinset y) (f:=δ)
  omega

#print axioms residual_budget
#print axioms cut_at_86
#print axioms degree_nine_frontier
end Erdos23AdjacentNine.SingleEdgeCut
