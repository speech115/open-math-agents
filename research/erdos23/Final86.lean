import Partners86
import EdgeFrontier22

/-! A cut with at most seventeen monochromatic edges in the maximal 86-edge stratum. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.Final86
open private mask mask_add mask_disjoint internal_sum FiveHighParts.induced_volume from AdjacentNine
open private CloseRows86.not_seven CloseRows86.rows_disjoint from CloseRows86
open private Repeated86.Obs Repeated86.Obs.mk Repeated86.ns Repeated86.lows from Repeated86
variable {V : Type*}

private theorem split_sum (T D : Finset V) (sub : D⊆T) (f : V → ℕ) :
    (∑ x∈T,f x)=(∑ x∈T\D,f x)+(∑ x∈D,f x) := by
  rw [←sum_union sdiff_disjoint,sdiff_union_of_subset sub]

private theorem bound_sum (T : Finset V) (f : V → ℕ) (n : ℕ) (bound : ∀ x∈T,f x≤n) :
    (∑ x∈T,f x)≤T.card*n := by
  simpa using sum_le_sum bound

private theorem floor_sum (T : Finset V) (f : V → ℕ) (n : ℕ) (bound : ∀ x∈T,n≤f x) :
    T.card*n≤∑ x∈T,f x := by
  simpa using sum_le_sum bound

private theorem two_floors (T D : Finset V) (sub : D⊆T) (f : V → ℕ)
    (base : ∀ x∈T,3≤f x) (extra : ∀ x∈D,4≤f x) :
    3*T.card+D.card≤∑ x∈T,f x := by
  have h := floor_sum (T\D) f 3 (fun x hx => base x (mem_sdiff.mp hx).1)
  have j := floor_sum D f 4 extra
  have k := card_sdiff_of_subset sub
  have l := card_le_card sub
  rw [split_sum T D sub f]
  omega

variable [Fintype V] (G : SimpleGraph V)

set_option maxHeartbeats 1200000 in
/-- For every maximal triangle-free graph of order 22 and size 86 with maximum
degree at most nine, some two-colouring has doubled monochromatic loss at most 34. -/
theorem cut_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9) :
    ∃ color : V → Bool,lossOn G univ color≤34 := by
  classical
  by_contra bad
  let N (i : V) := G.neighborFinset i
  let A := univ.filter fun i => G.degree i=9
  obtain ⟨six,matching⟩ := Partners86.high_partner_matching G sat order mass cap bad
  change A.card=6 at six
  let o : Repeated86.Obs G := Repeated86.Obs.mk sat.prop order mass cap six bad
  obtain ⟨a,b,da,db,ab⟩ := Unique86.eight_overlap_necessary G sat order mass cap bad
  have ne : a≠b := by intro eq; subst b; rw [inter_self,G.card_neighborFinset_eq_degree,da] at ab; omega
  let W := N a∪N b
  let K := Aᶜ\W
  let B := A\{a,b}
  let r (i : V) := (N i∩K).card
  let w (i : V) := (N i∩W).card
  let t (k : V) := (N k∩A).card
  let f (k : V) := t k+r k
  let F := B.filter fun i => r i=4
  let E := B\F
  let U := K.filter fun k => t k=4
  let D := K\U
  have ha : a∈A := mem_filter.mpr ⟨mem_univ _,da⟩
  have hb : b∈A := mem_filter.mpr ⟨mem_univ _,db⟩
  have bsub : B⊆A := sdiff_subset
  have fsub : F⊆B := filter_subset _ _
  have usub : U⊆K := filter_subset _ _
  have b4 : B.card=4 := by
    dsimp only [B]; rw [card_sdiff_of_subset (insert_subset ha (singleton_subset_iff.mpr hb)),card_pair ne,six]
  have ecard : E.card+F.card=4 := by
    dsimp only [E]; rw [card_sdiff_of_subset fsub,Nat.sub_add_cancel (card_le_card fsub),b4]
  have ws : W.card=10 := by
    have h := card_union_add_card_inter (N a) (N b)
    change W.card+(G.neighborFinset a∩G.neighborFinset b).card=(G.neighborFinset a).card+(G.neighborFinset b).card at h
    rw [ab,Repeated86.ns G da,Repeated86.ns G db] at h; omega
  have counts := SixBlocks86.residual_counts G sat.prop order mass cap six bad a b da db (.inr ab)
  have ks : K.card=6 := by
    have h := counts.1; change K.card+2=(G.neighborFinset a∩G.neighborFinset b).card at h; rw [ab] at h; omega
  have dc : D.card+U.card=6 := by
    dsimp only [D]; rw [card_sdiff_of_subset usub,Nat.sub_add_cancel (card_le_card usub),ks]
  have low (k) (hk : k∈K) : G.degree k=8 ∧ 4≤w k := counts.2.2.2.1 k hk
  obtain ⟨sa,sb⟩ := Partners86.eight_pair_singletons G sat order mass cap bad a b da db ab
  have opts (i) (hi : i∈B) : r i=3 ∨ r i=4 := by
    obtain ⟨ih,no⟩ := mem_sdiff.mp hi
    have da' : N i≠N a := by
      intro e
      have h : i∈A.filter (fun j => N j=N a) := mem_filter.mpr ⟨ih,e⟩
      rw [show A.filter (fun j => N j=N a)={a} from sa] at h
      exact no (mem_insert.mpr (.inl (mem_singleton.mp h)))
    have db' : N i≠N b := by
      intro e
      have h : i∈A.filter (fun j => N j=N b) := mem_filter.mpr ⟨ih,e⟩
      rw [show A.filter (fun j => N j=N b)={b} from sb] at h
      exact no (mem_insert_of_mem h)
    exact (Partners86.eight_partner_bound G sat.prop order mass cap six bad a b i da db (mem_filter.mp ih).2 ab da' db').1
  have small (i) (hi : i∈E) : r i=3 := by
    obtain ⟨ib,no⟩ := mem_sdiff.mp hi
    exact (opts i ib).resolve_right (fun h => no (mem_filter.mpr ⟨ib,h⟩))
  have rTop (i) (hi : i∈B) : r i≤4 := (opts i hi).elim (fun e => by omega) (fun e => by omega)
  have highRow (i) (hi : i∈B) : w i+r i=9 :=
    (CloseRows86.residual_high_rows G sat.prop order mass cap six bad a b da db (.inr ab) i (bsub hi)).1
  have rootZero (i) (hi : i∈A) (out : i∉B) : r i=0 := by
    have root : i∈({a,b} : Finset V) := by by_contra no; exact out (mem_sdiff.mpr ⟨hi,no⟩)
    have inc : N i⊆W := by
      rcases mem_insert.mp root with e|h
      · subst i; exact subset_union_left
      · obtain rfl := mem_singleton.mp h; exact subset_union_right
    exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun j hj => (mem_sdiff.mp (mem_inter.mp hj).2).2 (inc (mem_inter.mp hj).1))
  have totalR : (∑ i∈A,r i)=12+F.card := by
    rw [←sum_subset bsub rootZero,split_sum B F fsub r]
    have p := sum_congr (s₁:=E) (M:=ℕ) rfl small
    have q := sum_congr (s₁:=F) (M:=ℕ) rfl (fun i (hi : i∈F) => (mem_filter.mp hi).2)
    change (∑ i∈E,r i)+(∑ i∈F,r i)=_
    rw [p,q]; simp only [sum_const,Nat.nsmul_eq_mul]; omega
  have totalT : (∑ k∈K,t k)=12+F.card := (internal_sum G K A).trans totalR
  have total : (∑ k∈K,f k)+F.card=22 := by
    let g := (G.induce (K : Set V)).edgeFinset.card
    have h := counts.2.1
    change (∑ i∈A,r i)+g+7=4*K.card at h
    rw [totalR,ks] at h
    have z : (∑ k∈K,r k)=2*g := FiveHighParts.induced_volume G K
    dsimp only [f]; rw [sum_add_distrib,totalT,z]; omega
  have symmN {i k : V} (h : i∈N k) : k∈N i :=
    (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp h).symm
  have onlyB (k) (hk : k∈K) : N k∩A⊆B := by
    intro i hi
    refine mem_sdiff.mpr ⟨(mem_inter.mp hi).2,?_⟩
    intro root
    have ki := symmN (mem_inter.mp hi).1
    apply (mem_sdiff.mp hk).2
    rcases mem_insert.mp root with e|h
    · subst i; exact mem_union_left _ ki
    · obtain rfl := mem_singleton.mp h; exact mem_union_right _ ki
  have allFour (k) (hk : k∈U) (i) (ib : i∈B) : k∈N i := by
    obtain ⟨hK,h4⟩ := mem_filter.mp hk
    have eq := eq_of_subset_of_card_le (onlyB k hK) (show B.card≤(N k∩A).card by change B.card≤t k; omega)
    exact symmN (mem_inter.mp (eq ▸ ib)).1
  have tCap (k) (hk : k∈D) : t k≤2 := by
    obtain ⟨hK,no⟩ := mem_sdiff.mp hk
    have four : t k≠4 := fun e => no (mem_filter.mpr ⟨hK,e⟩)
    have three : t k≠3 := Partners86.no_three_high_neighbours G sat order mass cap bad k (low k hK).1
    have b : t k≤B.card := card_le_card (onlyB k hK)
    omega
  have force (pos : U.Nonempty) (i j) (hi : i∈B) (hj : j∈B)
      (sum : r i+r j≤5+U.card) : 8≤(N i∩N j).card := by
    obtain ⟨k,hk⟩ := pos
    have inside (v) (hv : v∈B) : N v∩W⊆W\(N k∩W) := by
      have d := mask_disjoint G sat.prop W ((G.mem_neighborFinset _ _).mp (allFour k hk v hv))
      exact fun _ h => mem_sdiff.mpr ⟨(mem_inter.mp h).2,disjoint_left.mp d h⟩
    have limit := card_le_card (union_subset (inside i hi) (inside j hj))
    rw [card_sdiff_of_subset (show N k∩W⊆W from inter_subset_right),ws] at limit
    change _≤10-w k at limit
    have w4 := (low k (usub hk)).2
    let C := (N i∩W)∩(N j∩W)
    have top := card_union_add_card_inter (N i∩W) (N j∩W)
    change _+C.card=w i+w j at top
    have d : Disjoint C U := disjoint_left.mpr fun _ hc hu =>
      (mem_sdiff.mp (usub hu)).2 (mem_inter.mp (mem_inter.mp hc).1).2
    have incl : C∪U⊆N i∩N j := union_subset
      (fun _ h => mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp h).1).1,(mem_inter.mp (mem_inter.mp h).2).1⟩)
      (fun u hu => mem_inter.mpr ⟨allFour u hu i hi,allFour u hu j hj⟩)
    have c := card_le_card incl
    rw [card_union_of_disjoint d] at c
    have wi := highRow i hi; have wj := highRow j hj
    have n7 : (N i∩N j).card≠7 := CloseRows86.not_seven G sat.prop order mass cap six bad j i
      (mem_filter.mp (bsub hj)).2 (mem_filter.mp (bsub hi)).2
    clear * - limit w4 top c wi wj n7 sum
    omega
  have starLimit (T : Finset V) (incl : T⊆B) (i) (hi : i∈B)
      (edges : ∀ j∈T,i≠j → 8≤(N i∩N j).card) : T.card≤2 := by
    obtain ⟨p,_,only⟩ := matching i (bsub hi)
    have sub : T⊆{i,p} := by
      intro j hj
      by_cases e : i=j
      · exact mem_insert.mpr (.inl e.symm)
      · exact mem_insert_of_mem (mem_singleton.mpr (only j ⟨bsub (incl hj),e,edges j hj e⟩))
    have l := card_le_card sub
    have m := card_insert_le i ({p} : Finset V)
    rw [card_singleton] at m; omega
  have u2 : U.card≤2 := by
    by_contra! many
    obtain ⟨i,hi⟩ := card_pos.mp (show 0<B.card by omega)
    have pos := card_pos.mp (show 0<U.card by omega)
    have h := starLimit B (fun _ h => h) i hi (fun j hj _ => force pos i j hi hj
      (by have := rTop i hi; have := rTop j hj; omega))
    omega
  have v2 (hu : 1≤U.card) : 2≤F.card := by
    by_contra! few
    obtain ⟨i,hi⟩ := card_pos.mp (show 0<E.card by omega)
    have pos := card_pos.mp hu
    have eb : E⊆B := sdiff_subset
    have h := starLimit E eb i (eb hi) (fun j hj _ => force pos i j (eb hi) (eb hj)
      (by rw [small i hi,small j hj]; omega))
    omega
  have v4 (hu : U.card=2) : F.card=4 := by
    by_contra few
    obtain ⟨i,hi⟩ := card_pos.mp (show 0<E.card by omega)
    have ib : i∈B := (mem_sdiff.mp hi).1
    have pos := card_pos.mp (show 0<U.card by omega)
    have h := starLimit B (fun _ h => h) i ib (fun j hj _ => force pos i j ib hj
      (by rw [small i hi]; have := rTop j hj; omega))
    omega
  have det : (∑ k∈D,t k)+U.card*4=12+F.card := by
    rw [split_sum K U usub t] at totalT
    have eq := sum_congr (s₁:=U) (M:=ℕ) rfl (fun k (hk : k∈U) => (mem_filter.mp hk).2)
    rw [eq,sum_const,Nat.nsmul_eq_mul] at totalT
    exact totalT
  have upper := bound_sum D t 2 tCap
  have propVF : F.card=2*U.card := by
    have if1 : U.card=1 → 2≤F.card := fun h => v2 h.ge
    clear * - u2 if1 v4 det upper dc
    omega
  have exactT (k) (hk : k∈D) : t k=2 := by
    have q := bound_sum (D.erase k) t 2 (fun y hy => tCap y (mem_of_mem_erase hy))
    rw [card_erase_of_mem hk] at q
    have eq := sum_erase_add (f:=t) D hk
    have top := tCap k hk
    have pos := card_pos.mpr (show D.Nonempty from ⟨k,hk⟩)
    clear * - q eq top pos propVF det dc
    omega
  have attached (k) (hk : k∈K) : ∃ i∈B,k∈N i := by
    have pos : 0<t k := by
      by_cases hu : k∈U
      · have e : t k=4 := (mem_filter.mp hu).2; omega
      · rw [exactT k (mem_sdiff.mpr ⟨hk,hu⟩)]; decide
    obtain ⟨i,hi⟩ := card_pos.mp pos
    exact ⟨i,onlyB k hk hi,symmN (mem_inter.mp hi).1⟩
  have wl : W⊆Aᶜ := union_subset (Repeated86.lows G o da) (Repeated86.lows G o db)
  have parts : Wᶜ=A∪K := by
    ext x
    have off (ax : x∈A) : x∉W := fun hw => mem_compl.mp (wl hw) ax
    by_cases ax : x∈A
    · simp [K,ax,off ax]
    · simp [K,ax]
  have dis : Disjoint A K := disjoint_left.mpr fun _ hi hk => mem_compl.mp (mem_sdiff.mp hk).1 hi
  have neighborFloor (k) (hk : k∈K) (i) (hi : i∈B) (ki : k∈N i) : 7≤f k+r i := by
    have half := CloseRows86.rows_disjoint G sat.prop W ((G.mem_neighborFinset _ _).mp ki)
    change w i+w k≤W.card at half
    rw [ws] at half
    have split := mask_add G k W Wᶜ disjoint_compl_right
    rw [union_compl,show (mask G univ k).card=G.degree k by simp [mask],parts,mask_add G k A K dis,(low k hk).1] at split
    change 8=w k+f k at split
    have nine := highRow i hi
    clear * - half split nine
    omega
  have base (k) (hk : k∈K) : 3≤f k := by
    obtain ⟨i,hi,ki⟩ := attached k hk
    have h := neighborFloor k hk i hi ki
    have b := rTop i hi
    clear * - h b
    omega
  by_cases zero : U.card=0
  · have noF : F=∅ := card_eq_zero.mp (by rw [propVF,zero])
    have extra (k) (hk : k∈K) : 4≤f k := by
      obtain ⟨i,hi,ki⟩ := attached k hk
      have e : i∈E := mem_sdiff.mpr ⟨hi,by simp [noF]⟩
      have h := neighborFloor k hk i hi ki; rw [small i e] at h; clear * - h; omega
    have h := floor_sum K f 4 extra
    clear * - total ks h
    omega
  by_cases two : U.card=2
  · have extra (k) (hk : k∈U) : 4≤f k := by
      have four : t k=4 := (mem_filter.mp hk).2
      dsimp only [f]; rw [four]; omega
    have h := two_floors K U usub f base extra
    clear * - total ks propVF two h
    omega
  · obtain ⟨i,hi⟩ := card_pos.mp (show 0<E.card by clear * - ecard propVF zero two u2; omega)
    have ib : i∈B := (mem_sdiff.mp hi).1
    have dec := small i hi
    have extra (k) (hk : k∈N i∩K) : 4≤f k := by
      have h := neighborFloor k (mem_inter.mp hk).2 i ib (mem_inter.mp hk).1
      rw [dec] at h; omega
    have h := two_floors K (N i∩K) inter_subset_right f base extra
    change 3*K.card+r i≤_ at h
    clear * - total ks propVF zero two u2 dec h
    omega

/-- At exactly 86 edges the cut bound holds for every maximal triangle-free
graph on 22 vertices, with no degree or neighbourhood restriction. -/
theorem maximal_exact_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) :
    ∃ color : V → Bool,lossOn G univ color≤34 := by
  classical
  by_cases cap : ∀ x,G.degree x≤9
  · exact cut_86 G sat order mass cap
  · push Not at cap
    obtain ⟨x,hx⟩ := cap
    exact Erdos23EdgeFrontier.degree_at_least_ten G sat.prop order x (by omega)

/-- The density range at and above 86 edges suffices for the neighbourhood
hypothesis of the H3 desk target. -/
theorem maximal_from_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : 86≤G.edgeFinset.card)
    (types : 14≤(univ.image (fun i => G.neighborFinset i)).card) :
    ∃ color : V → Bool,lossOn G univ color≤34 := by
  by_cases above : 87≤G.edgeFinset.card
  · exact Erdos23EdgeFrontier.maximal_from_87 G sat order above types
  · exact maximal_exact_86 G sat order (by omega)

#print axioms cut_86
#print axioms maximal_exact_86
#print axioms maximal_from_86
end Erdos23AdjacentNine.Final86
