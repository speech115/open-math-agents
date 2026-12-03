import OneTriple85

/-! From an actual two-root graph to its finite weighted core. -/
open Finset SimpleGraph
open Erdos23AdjacentNine.OneTriple85
namespace Erdos23AdjacentNine.CoreLift85

private theorem six_pack (f : Fin 6 → Bool) : ∃ a : Fin 64, ∀ i,a.val.testBit i.val=f i := by
  let n := (f 0).toNat+2*(f 1).toNat+4*(f 2).toNat+8*(f 3).toNat+16*(f 4).toNat+32*(f 5).toNat
  have small (b : Bool) : b.toNat≤1 := by cases b <;> decide
  have h : n<64 := by
    dsimp [n]; have := small (f 0); have := small (f 1); have := small (f 2)
    have := small (f 3); have := small (f 4); have := small (f 5); omega
  refine ⟨⟨n,h⟩,?_⟩
  have tab : ∀ a b c d e z : Bool,∀ i : Fin 6,
      (a.toNat+2*b.toNat+4*c.toNat+8*d.toNat+16*e.toNat+32*z.toNat).testBit i.val=
        (![a,b,c,d,e,z] : Fin 6 → Bool) i := by decide +kernel
  intro i; have eq : (![f 0,f 1,f 2,f 3,f 4,f 5] : Fin 6 → Bool)=f := by funext j; fin_cases j <;> rfl
  simpa only [eq] using tab (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) i

private theorem pack_small : ∀ a : Fin 64,(∀ i : Fin 6,i≠0 → a.val.testBit i.val=false) → a≤1 := by decide +kernel
private theorem star_zero : ∀ s : Fin 32,(∀ i : Fin 6,Core.lowEdge s 0 i=false) → s=0 := by decide +kernel
private theorem star_small : ∀ s : Fin 32,(∀ i : Fin 6,i≠1 → Core.lowEdge s 0 i=false) → s≤1 := by decide +kernel

open scoped Classical
open private mask mask_add volume_union independent_zero Independent neighbor_independent
  FiveHighParts.induced_volume from AdjacentNine
open private one_class_degree from OneTriple85
open private six_sevens from LargeRows85

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

omit [Fintype V] in
private theorem order_two (L : Finset V) (lc : L.card=6) (z w : L) (ne : z≠w) :
    ∃ e : Fin 6 ≃ L,e 0=z ∧ e 1=w := by
  classical
  let f : Fin 6 ≃ L := (Fintype.equivFinOfCardEq (by simpa using lc)).symm
  let g := (Equiv.swap 0 (f.symm z)).trans f
  have g0 : g 0=z := by simp [g]
  have n : g.symm w≠0 := fun h => ne (g0.symm.trans ((congrArg g h).symm.trans (g.apply_symm_apply w)))
  refine ⟨(Equiv.swap 1 (g.symm w)).trans g,?_,by simp⟩
  simpa [Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 6)≠1) n.symm] using g0

omit [Fintype V] in
/-- Number six vertices so that two sets of at most one omission have one of
    the four forms in the finite table. The larger omission set comes first. -/
theorem number_low (L S T : Finset V) (lc : L.card=6) (sl : S⊆L) (tl : T⊆L)
    (sc : S.card≤1) (tc : T.card≤S.card) :
    ∃ mode : Fin 4,∃ e : Fin 6 ≃ L,
      (∀ i,Core.meetsX mode i=true ↔ (e i).val∉S) ∧
      (∀ i,Core.meetsY mode i=true ↔ (e i).val∉T) := by
  classical
  by_cases zero : S.card=0
  · have tz : T.card=0 := by omega
    rw [card_eq_zero.mp zero,card_eq_zero.mp tz]
    refine ⟨0,(Fintype.equivFinOfCardEq (by simpa using lc)).symm,?_,?_⟩ <;> simp [Core.meetsX,Core.meetsY]
  obtain ⟨z,sz⟩ := card_eq_one.mp (show S.card=1 by omega)
  let z' : L := ⟨z,sl (sz.symm ▸ mem_singleton_self z)⟩
  have any : ∃ w : L,z'≠w := by
    obtain ⟨w,wm,ne⟩ := exists_mem_ne (s:=L) (by omega) z
    exact ⟨⟨w,wm⟩,fun h => ne (congrArg Subtype.val h).symm⟩
  have char0 (e : Fin 6 ≃ L) (h : e 0=z') (i : Fin 6) : (e i).val=z ↔ i=0 := by
    change (e i).val=z'.val ↔ _
    rw [←h,Subtype.val_inj,e.injective.eq_iff]
  by_cases tz : T.card=0
  · obtain ⟨w,ne⟩ := any
    obtain ⟨e,h,_⟩ := order_two L lc z' w ne
    rw [sz,card_eq_zero.mp tz]
    exact ⟨1,e,fun i => by simp [Core.meetsX,char0 e h i],fun i => by simp [Core.meetsY]⟩
  obtain ⟨w,tw⟩ := card_eq_one.mp (show T.card=1 by omega)
  by_cases same : z=w
  · subst w; obtain ⟨u,ne⟩ := any
    obtain ⟨e,h,_⟩ := order_two L lc z' u ne
    rw [sz,tw]
    exact ⟨2,e,fun i => by simp [Core.meetsX,char0 e h i],fun i => by simp [Core.meetsY,char0 e h i]⟩
  let w' : L := ⟨w,tl (tw.symm ▸ mem_singleton_self w)⟩
  obtain ⟨e,h,j⟩ := order_two L lc z' w' (fun eq => same (congrArg Subtype.val eq))
  have char1 (i : Fin 6) : (e i).val=w ↔ i=1 := by
    change (e i).val=w'.val ↔ _; rw [←j,Subtype.val_inj,e.injective.eq_iff]
  rw [sz,tw]
  exact ⟨3,e,fun i => by simp [Core.meetsX,char0 e h i],fun i => by simp [Core.meetsY,char1 i]⟩

#print axioms number_low

private noncomputable def bit (v w : V) : Bool := decide (G.Adj v w)

omit [Fintype V] in
private theorem bit_true (v w : V) : bit G v w=true ↔ G.Adj v w := by simp [bit]
omit [Fintype V] in
private theorem bit_symm (v w : V) : bit G v w=bit G w v := by simp [bit,G.adj_comm v w]
omit [Fintype V] in
private theorem bit_self (v : V) : bit G v v=false := by simp [bit]

private theorem neighbours_enum (L : Finset V) (e : Fin 6 ≃ L) (v : V) :
    (mask G L v).card=Core.countL (fun i => bit G v (e i)) := by
  classical
  have eq : mask G L v=L.filter (G.Adj v) := by ext w; simp [mask,and_comm]
  rw [eq,card_eq_sum_ones,sum_filter,←sum_coe_sort]
  change (∑ w : L,if G.Adj v w then 1 else 0)=_
  rw [←Equiv.sum_comp e]; apply sum_congr rfl; intro i _
  by_cases h : G.Adj v (e i) <;> simp [bit,h]

private theorem low_star (tri : G.CliqueFree 3) (L : Finset V) (e : Fin 6 ≃ L)
    (mode : Fin 4) (x y : V)
    (hx : ∀ i,bit G x (e i)=Core.meetsX mode i)
    (hy : ∀ i,bit G y (e i)=Core.meetsY mode i) :
    ∃ s : Fin 32,(∀ i j,bit G (e i) (e j)=Core.lowEdge s i j) ∧
      (mode<2 → s=0) ∧ (mode=3 → s≤1) := by
  classical
  let f (i : Fin 5) := bit G (e 0) (e i.succ)
  -- Use the five low bits directly for the five possible leaves.
  let n := (f 0).toNat+2*(f 1).toNat+4*(f 2).toNat+8*(f 3).toNat+16*(f 4).toNat
  have small (b : Bool) : b.toNat≤1 := by cases b <;> decide
  have bn : n<32 := by
    dsimp [n]; have := small (f 0); have := small (f 1); have := small (f 2)
    have := small (f 3); have := small (f 4); omega
  let s : Fin 32 := ⟨n,bn⟩
  have tab : ∀ a b c d z : Bool,∀ i : Fin 5,
      (a.toNat+2*b.toNat+4*c.toNat+8*d.toNat+16*z.toNat).testBit i.val=
        (![a,b,c,d,z] : Fin 5 → Bool) i := by decide +kernel
  have bits (i : Fin 5) : s.val.testBit i.val=f i := by
    have eq : (![f 0,f 1,f 2,f 3,f 4] : Fin 5 → Bool)=f := by funext j; fin_cases j <;> rfl
    simpa only [eq] using tab (f 0) (f 1) (f 2) (f 3) (f 4) i
  have off (v i j) (vi : bit G v (e i)=true) (vj : bit G v (e j)=true) : bit G (e i) (e j)=false := by
    simp only [bit,decide_eq_true_eq] at vi vj
    simpa only [bit,decide_eq_false_iff_not] using neighbor_independent G tri v (e i) (e j)
      ((G.mem_neighborFinset _ _).mpr vi) ((G.mem_neighborFinset _ _).mpr vj)
  have base (j : Fin 6) : bit G (e 0) (e j)=Core.lowEdge s 0 j := by
    cases j using Fin.cases with
    | zero => simp [Core.lowEdge,bit_self]
    | succ j => have nz : (j.succ != (0 : Fin 6))=true := by simp [Fin.succ_ne_zero, bne_iff_ne]
                simpa [Core.lowEdge,nz,f] using (bits j).symm
  have repr (i j : Fin 6) : bit G (e i) (e j)=Core.lowEdge s i j := by
    by_cases iz : i=0
    · simpa only [iz] using base j
    by_cases jz : j=0
    · subst j; rw [bit_symm,base]; simp [Core.lowEdge,Bool.or_comm]
    have xi (k : Fin 6) (kn : k≠0) : bit G x (e k)=true := by rw [hx]; simp [Core.meetsX,kn]
    rw [off x i j (xi i iz) (xi j jz)]; simp [Core.lowEdge,iz,jz]
  refine ⟨s,repr,?_,?_⟩
  · intro m; apply star_zero; intro i; rw [←repr]
    apply off y <;> rw [hy] <;> simp [Core.meetsY,m]
  · intro m; apply star_small; intro i ine; rw [←repr]
    apply off y <;> rw [hy,m] <;> simp [Core.meetsY,ine]

private theorem star_volume (G : SimpleGraph V) (L : Finset V) (e : Fin 6 ≃ L) (s : Fin 32)
    (h : ∀ i j,bit G (e i) (e j)=Core.lowEdge s i j) :
    (G.induce (L : Set V)).edgeFinset.card=Core.countL (Core.lowEdge s 0) := by
  classical
  have val : ∀ z : Fin 32,(∑ i,Core.lowDegree z i)=2*Core.countL (Core.lowEdge z 0) := by decide +kernel
  have vol := FiveHighParts.induced_volume G L
  change (∑ v∈L,(mask G L v).card)=2*_ at vol
  rw [←sum_coe_sort,←Equiv.sum_comp e] at vol
  have deg (i : Fin 6) : (mask G L (e i)).card=Core.lowDegree s i := by rw [neighbours_enum G L e]; simp only [h]; rfl
  rw [sum_congr rfl (fun i _ => deg i),val] at vol
  omega

private noncomputable def coreDegree (L : Finset V) (x y a b v : V) :=
  (mask G L v).card+(bit G x v).toNat+(bit G y v).toNat+
    3*((bit G a v).toNat+(bit G b v).toNat)

private theorem no_triangle (tri : G.CliqueFree 3) (x y z : V) :
    (bit G x y && bit G x z && bit G y z)=false := by
  by_cases h : G.Adj x y <;> by_cases j : G.Adj x z <;> simp [bit,h,j]
  exact neighbor_independent G tri x y z ((G.mem_neighborFinset _ _).mpr h) ((G.mem_neighborFinset _ _).mpr j)

private theorem normalized_count (tri : G.CliqueFree 3) (L : Finset V) (e : Fin 6 ≃ L)
    (x y a b : V) (mode : Fin 4) (other : Bool)
    (hx : ∀ i,bit G x (e i)=Core.meetsX mode i) (hy : ∀ i,bit G y (e i)=Core.meetsY mode i)
    (xa : bit G x a=(mode != 0)) (xb : bit G x b=false)
    (ya : bit G y a=(decide (2≤mode) && !other)) (yb : bit G y b=(decide (2≤mode) && other))
    (distinct : mode=2 → other=true)
    (low : ∀ l∈L,∃ k,7=coreDegree G L x y a b l+2*k)
    (da : ∃ k,8=coreDegree G L x y a b a+2*k) (db : ∃ k,8=coreDegree G L x y a b b+2*k) :
    (G.induce (L : Set V)).edgeFinset.card+(mask G L x).card+(mask G L y).card+
      3*((mask G L a).card+(bit G x a).toNat+(bit G y a).toNat)+
      3*((mask G L b).card+(bit G x b).toNat+(bit G y b).toNat+3*(bit G a b).toNat)
        ∈ ({28,30,35,38,39} : Finset ℕ) := by
  classical
  obtain ⟨s,edges,zs,ss⟩ := low_star G tri L e mode x y hx hy
  obtain ⟨v,A⟩ := six_pack (fun i => bit G a (e i))
  let link := bit G a b
  have row (i : Fin 6) : (mask G L (e i)).card=Core.lowDegree s i := by
    rw [neighbours_enum G L e]; simp only [edges]; rfl
  have B (i : Fin 6) : Core.meetsB mode s v i=bit G b (e i) := by
    obtain ⟨k,h⟩ := low (e i) (e i).prop
    simp only [coreDegree,row,hx,hy,←A] at h
    unfold Core.meetsB
    cases eq : bit G b (e i) <;> rw [eq] at h <;> simp only [Bool.toNat_false,Bool.toNat_true] at h <;> simp <;> omega
  have av : mode≠0 → v≤1 := by
    intro m; apply pack_small; intro i ne; rw [A]
    have h := no_triangle G tri x a (e i)
    simpa [xa,hx,Core.meetsX,ne,m] using h
  have lowCount (w : V) := neighbours_enum G L e w
  have ca : (mask G L a).card=Core.countL (fun i : Fin 6 => v.val.testBit i.val) :=
    (lowCount a).trans (congrArg Core.countL (funext (fun i => (A i).symm)))
  have cb : (mask G L b).card=Core.countL (Core.meetsB mode s v) :=
    (lowCount b).trans (congrArg Core.countL (funext (fun i => (B i).symm)))
  have cx := (lowCount x).trans (congrArg Core.countL (funext hx))
  have cy := (lowCount y).trans (congrArg Core.countL (funext hy))
  obtain ⟨ka,ha⟩ := da
  obtain ⟨kb,hb⟩ := db
  simp only [coreDegree,ca,cb,bit_self,bit_symm G b a,xa,xb,ya,yb] at ha hb
  have vs : Core.admissible mode s v other link := by
    refine ⟨zs,ss,av,distinct,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro i
      have h := no_triangle G tri y a (e i)
      have j := no_triangle G tri y b (e i)
      rw [ya,hy,←A] at h; rw [yb,hy,←B] at j
      exact (show ∀ p q r z w : Bool,(q && p && z)=false → (r && p && w)=false →
        (p && ((q && z) || (r && w)))=false by decide) _ _ _ _ _ h j
    · intro i; simpa only [link,←A,←B] using no_triangle G tri a b (e i)
    · intro i j
      have h := no_triangle G tri a (e i) (e j); rw [←A,←A,edges] at h
      have k := no_triangle G tri b (e i) (e j); rw [←B,←B,edges] at k
      exact (show ∀ p q r z w : Bool,(q && r && p)=false → (z && w && p)=false →
        (p && ((q && r) || (z && w)))=false by decide) _ _ _ _ _ h k
    · intro i; obtain ⟨k,h⟩ := low (e i) (e i).prop
      simp only [coreDegree,row,hx,hy,←A] at h; rw [←B i] at h; dsimp only; omega
    all_goals dsimp only [link]; simp only [Bool.toNat_false,zero_add,add_zero] at ha hb ⊢; omega
  have checked := two_root_count_table mode s v other link vs
  have totals : ∀ m : Fin 4,Core.countL (Core.meetsX m)+Core.countL (Core.meetsY m)=
    12-((m != 0).toNat+(decide (2≤m)).toNat) := by decide +kernel
  have split : ∀ m : Fin 4,∀ o : Bool,((decide (2≤m) && !o).toNat+(decide (2≤m) && o).toNat)=(decide (2≤m)).toNat := by decide
  rw [star_volume G L e s edges,cx,cy,ca,cb,xa,xb,ya,yb]
  simp only [Bool.toNat_false,add_zero]
  convert checked using 1
  unfold Core.edgeCount; dsimp only [link]
  have := totals mode; have := split mode other; omega


private noncomputable def inducedEdges (S : Finset V) := (G.induce (S : Set V)).edgeFinset.card

private theorem add_class_edges (S T : Finset V) (dis : Disjoint S T) (q : V)
    (same : ∀ v∈T,G.neighborFinset v=G.neighborFinset q) :
    inducedEdges G (S∪T)=inducedEdges G S+T.card*(mask G S q).card := by
  classical
  have ind : Independent G T := fun v vm w wm vw => G.loopless.irrefl w
    ((G.mem_neighborFinset w w).mp ((same v vm).trans (same w wm).symm ▸ (G.mem_neighborFinset v w).mpr vw))
  have h := volume_union G S T dis
  have e (Z : Finset V) : (∑ v∈Z,(mask G Z v).card)=2*inducedEdges G Z := FiveHighParts.induced_volume G Z
  have constant (v) (m : v∈T) : (mask G S v).card=(mask G S q).card := congrArg (fun Y : Finset V => (Y∩S).card) (same v m)
  rw [e,e,independent_zero G T ind,sum_congr (s₁:=T) rfl constant,
    sum_const,Nat.nsmul_eq_mul] at h
  omega

private theorem class_neighbours (T : Finset V) (q : V) (same : ∀ v∈T,G.neighborFinset v=G.neighborFinset q) (w : V) :
    (mask G T w).card=T.card*(bit G q w).toNat := by
  rw [one_class_degree G T q same,bit_symm G q w]; by_cases adj : G.Adj w q <;> simp [bit,adj]

private noncomputable def cost (L : Finset V) (x y a b : V) :=
  inducedEdges G L+(mask G L x).card+(mask G L y).card+
    3*((mask G L a).card+(bit G x a).toNat+(bit G y a).toNat)+
    3*((mask G L b).card+(bit G x b).toNat+(bit G y b).toNat+3*(bit G a b).toNat)

private theorem block_account (L A B : Finset V) (x y a b : V)
    (dx : Disjoint L {x}) (dy : Disjoint (L∪{x}) {y}) (dA : Disjoint ((L∪{x})∪{y}) A)
    (dB : Disjoint (((L∪{x})∪{y})∪A) B) (xy : ¬G.Adj x y)
    (ac : A.card=3) (bc : B.card=3)
    (ra : ∀ t∈A,G.neighborFinset t=G.neighborFinset a) (rb : ∀ t∈B,G.neighborFinset t=G.neighborFinset b) :
    let C := (((L∪{x})∪{y})∪A)∪B
    inducedEdges G C=cost G L x y a b ∧ ∀ v,(mask G C v).card=coreDegree G L x y a b v := by
  classical
  have single (u v : V) (m : v∈({u} : Finset V)) : G.neighborFinset v=G.neighborFinset u := congrArg (fun z => G.neighborFinset z) (mem_singleton.mp m)
  have d1 (v) : (mask G (L∪{x}) v).card=(mask G L v).card+(bit G x v).toNat := by
    rw [mask_add G _ _ _ dx,class_neighbours G _ x (single x),card_singleton,one_mul]
  have d2 (v) : (mask G ((L∪{x})∪{y}) v).card=(mask G L v).card+(bit G x v).toNat+(bit G y v).toNat := by
    rw [mask_add G _ _ _ dy,d1,class_neighbours G _ y (single y),card_singleton,one_mul]
  have d3 (v) : (mask G (((L∪{x})∪{y})∪A) v).card=(mask G L v).card+(bit G x v).toNat+(bit G y v).toNat+3*(bit G a v).toNat := by
    rw [mask_add G _ _ _ dA,d2,class_neighbours G _ a ra,ac]
  dsimp only
  constructor
  · rw [add_class_edges G _ _ dB b rb,add_class_edges G _ _ dA a ra,
      add_class_edges G _ _ dy y (single y),add_class_edges G _ _ dx x (single x),ac,bc,d1,d2,d3]
    simp [cost,bit,xy]
  · intro v; rw [mask_add G _ _ _ dB,d3,class_neighbours G _ b rb,bc]; unfold coreDegree; omega


private theorem core_swap (L : Finset V) (x y a b v : V) :
    coreDegree G L x y a b v=coreDegree G L x y b a v := by
  unfold coreDegree; rw [Nat.add_comm (bit G a v).toNat (bit G b v).toNat]

private theorem cost_swap (L : Finset V) (x y a b : V) :
    cost G L x y a b=cost G L x y b a := by
  unfold cost; rw [bit_symm G b a]; omega

private theorem oriented_count (tri : G.CliqueFree 3) (L : Finset V) (e : Fin 6 ≃ L)
    (x y a b : V) (mode : Fin 4)
    (hx : ∀ i,bit G x (e i)=Core.meetsX mode i) (hy : ∀ i,bit G y (e i)=Core.meetsY mode i)
    (nx : (bit G x a).toNat+(bit G x b).toNat=(mode != 0).toNat)
    (ny : (bit G y a).toNat+(bit G y b).toNat=(decide (2≤mode)).toNat)
    (first : mode≠0 → bit G x a=true)
    (apart : mode=2 → bit G x a=true → bit G y a=false)
    (low : ∀ l∈L,∃ k,7=coreDegree G L x y a b l+2*k)
    (da : ∃ k,8=coreDegree G L x y a b a+2*k) (db : ∃ k,8=coreDegree G L x y a b b+2*k) :
    cost G L x y a b ∈ ({28,30,35,38,39} : Finset ℕ) := by
  classical
  let o := bit G y b
  have xs : bit G x a=(mode != 0) ∧ bit G x b=false := by
    by_cases m : mode=0
    · subst mode; cases h : bit G x a <;> cases j : bit G x b <;> simp_all
    · have hv : (mode != 0)=true := bne_iff_ne.mpr m
      have h := first m; rw [hv,h] at nx ⊢; cases j : bit G x b <;> simp_all
  have ys : bit G y a=(decide (2≤mode) && !o) ∧ o=(decide (2≤mode) && o) := by
    unfold o; by_cases h : 2≤mode <;> cases j : bit G y a <;> cases k : bit G y b <;> simp_all
  have ne (m : mode=2) : o=true := by
    have xx := first (show mode≠0 by omega)
    have yy := apart m xx
    rw [yy,m] at ny; cases h : bit G y b <;> simp_all [o]
  exact normalized_count G tri L e x y a b mode o hx hy xs.1 xs.2 ys.1 ys.2 ne low da db

/-- The two-root incidence data obtained from the graph force one of the
    five edge counts, without assuming a numbering of the low vertices. -/
private theorem unlabelled_count (tri : G.CliqueFree 3) (L : Finset V) (x y a b : V) (lc : L.card=6)
    (missX : (L\G.neighborFinset x).card≤1)
    (ordered : (L\G.neighborFinset y).card≤(L\G.neighborFinset x).card)
    (xy : ¬G.Adj x y)
    (apart : (∀ l∈L,G.Adj x l ↔ G.Adj y l) → ∀ z∈({a,b} : Finset V),G.Adj x z → ¬G.Adj y z)
    (low : ∀ l∈L,∃ k,7=coreDegree G L x y a b l+2*k)
    (high : ∀ z∈({x,y,a,b} : Finset V),∃ k,8=coreDegree G L x y a b z+2*k) :
    cost G L x y a b ∈ ({28,30,35,38,39} : Finset ℕ) := by
  classical
  obtain ⟨m,e,fx,fy⟩ := number_low L _ _ lc sdiff_subset sdiff_subset missX ordered
  have fromMiss (v : V) (p : Fin 6 → Bool) (h : ∀ i,p i=true ↔ (e i).val∉L\G.neighborFinset v) (i) :
      bit G v (e i)=p i := by
    have iff : p i=true ↔ G.Adj v (e i) := by simpa [mem_sdiff,(e i).prop] using h i
    cases eq : p i <;> simp_all [bit]
  have hx := fromMiss x _ fx
  have hy := fromMiss y _ fy
  have counts : ∀ j : Fin 4,Core.countL (Core.meetsX j)=6-(j != 0).toNat ∧
    Core.countL (Core.meetsY j)=6-(decide (2≤j)).toNat := by decide +kernel
  have cx := (neighbours_enum G L e x).trans ((congrArg Core.countL (funext hx)).trans (counts m).1)
  have cy := (neighbours_enum G L e y).trans ((congrArg Core.countL (funext hy)).trans (counts m).2)
  obtain ⟨kx,dx⟩ := high x (by simp)
  obtain ⟨ky,dy⟩ := high y (by simp)
  have xyb : bit G x y=false := by simp [bit,xy]
  have yxb : bit G y x=false := (bit_symm G _ _).trans xyb
  simp only [coreDegree,cx,cy,bit_self,xyb,yxb,Bool.toNat_false,add_zero,
    bit_symm G a x,bit_symm G b x,bit_symm G a y,bit_symm G b y] at dx dy
  have arithmetic (u v n : Bool) (k : ℕ) (h : 8=6-n.toNat+3*(u.toNat+v.toNat)+2*k) :
      u.toNat+v.toNat=n.toNat := by cases u <;> cases v <;> cases n <;> simp only [Bool.toNat_false,Bool.toNat_true] at h ⊢ <;> omega
  have nx := arithmetic _ _ _ _ dx; have ny := arithmetic _ _ _ _ dy
  have separate (mm : m=2) (z) (zm : z∈({a,b} : Finset V)) (xz : bit G x z=true) : bit G y z=false := by
    have eq (l) (lm : l∈L) : G.Adj x l ↔ G.Adj y l := by
      obtain ⟨i,h⟩ := e.surjective (⟨l,lm⟩ : L)
      have v : (e i).val=l := congrArg Subtype.val h
      rw [←v,←bit_true,←bit_true,hx,hy,mm]; simp [Core.meetsX,Core.meetsY]
    simpa only [bit,decide_eq_false_iff_not] using apart eq z zm ((bit_true _ _ _).mp xz)
  by_cases f : m≠0 → bit G x a=true
  · exact oriented_count G tri L e x y a b m hx hy nx ny f (fun mm => separate mm a (by simp))
      low (high a (by simp)) (high b (by simp))
  · have sb : m≠0 → bit G x b=true := by
      intro mm; have an : bit G x a=false := by cases h : bit G x a <;> simp_all
      have hv : (m != 0)=true := bne_iff_ne.mpr mm
      rw [an,hv] at nx; cases h : bit G x b
      · rw [h] at nx; contradiction
      · rfl
    rw [cost_swap G L x y a b]
    apply oriented_count G tri L e x y b a m hx hy ((Nat.add_comm _ _).trans nx) ((Nat.add_comm _ _).trans ny) sb
      (fun mm => separate mm b (by simp))
    · intro l lm; simpa only [←core_swap G L x y a b] using low l lm
    · simpa only [←core_swap G L x y a b] using high b (by simp)
    · simpa only [←core_swap G L x y a b] using high a (by simp)


private theorem same_high_rows (L : Finset V) (x y : V) (ne : x≠y)
    (low : ∀ v,v∈L ↔ G.degree v=7) (range : ∀ v,G.degree v=7 ∨ G.degree v=8)
    (unique : ∀ v,G.neighborFinset v=G.neighborFinset x → v=x)
    (row : ∀ u∈({x,y} : Finset V),∃ t,
      ((G.neighborFinset u).filter fun v => G.degree v=8)=(univ.filter fun v => G.neighborFinset v=G.neighborFinset t))
    (same : ∀ l∈L,G.Adj x l ↔ G.Adj y l) (z : V) (dz : G.degree z=8) (xz : G.Adj x z) (yz : G.Adj y z) : False := by
  classical
  let N := fun v => G.neighborFinset v
  let H (v : V) := (N v).filter fun t => G.degree t=8
  obtain ⟨r,hr⟩ := row x (by simp)
  obtain ⟨s,hs⟩ := row y (by simp)
  change H x = _ at hr
  change H y = _ at hs
  have zx : z∈H x := mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr xz,dz⟩
  have zy : z∈H y := mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr yz,dz⟩
  rw [hr] at zx; rw [hs] at zy
  have rz := (mem_filter.mp zx).2
  have sz := (mem_filter.mp zy).2
  have eq : H x=H y := by rw [show H x=_ from hr,show H y=_ from hs,rz.symm.trans sz]
  have all : N y=N x := by
    ext v; rcases range v with m|m
    · simpa only [N,mem_neighborFinset] using (same v ((low v).mpr m)).symm
    · have iff := Finset.ext_iff.mp eq v
      simpa [H,N,m] using iff.symm
  exact ne (unique y all).symm

/-- Under the hypotheses of the minimum-seven, 85-edge branch, the actual
    fourteen-vertex induced core has one of the five table counts. -/
theorem actual_core_counts_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (floor : ∀ v,7≤G.degree v) (types : 14≤(univ.image (fun v => G.neighborFinset v)).card)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let N := fun v => G.neighborFinset v
    let L := univ.filter fun v => G.degree v=7
    let U := univ.filter fun a => G.degree a=8 ∧ ∀ v,N v=N a → v=a
    let R := (L∪U)ᶜ
    let K := (R.image N).filter fun Y => (R.filter fun v => N v=Y).card=3
    let T := R.filter fun v => N v∈K
    let P := R\T
    (G.induce (Pᶜ : Finset V)).edgeFinset.card ∈ ({28,30,35,38,39} : Finset ℕ) := by
  classical
  intro N L U R K T P
  obtain ⟨uc,kc,_,_,D,_,_,degrees⟩ := two_root_core_85 G sat order mass cap floor types bad
  change U.card=2 at uc; change K.card=2 at kc
  change ∀ v,G.degree v=(mask G Pᶜ v).card+2*(mask G D v).card at degrees
  have frontier := LargeRows85.singleton_frontier_85 G sat order mass cap floor types bad
  have lc : L.card=6 := frontier.1
  have full (u) (um : u∈U) : G.degree u=8 := (mem_filter.mp um).2.1
  have low (v) : v∈L ↔ G.degree v=7 := by simp [L]
  have range (v) : G.degree v=7 ∨ G.degree v=8 := by have := floor v; have := cap v; omega
  have highR (v) (vr : v∈R) : G.degree v=8 := (range v).resolve_left fun dv =>
    mem_compl.mp vr (mem_union_left U ((low v).mpr dv))
  have pick : ∃ x y,x≠y ∧ U={x,y} ∧ (L\N y).card≤(L\N x).card := by
    obtain ⟨r,s,rs,eq⟩ := card_eq_two.mp uc
    rcases le_total (L\N s).card (L\N r).card with h|h
    · exact ⟨r,s,rs,eq,h⟩
    · exact ⟨s,r,rs.symm,eq.trans (pair_comm _ _),h⟩
  obtain ⟨x,y,ne,roots,ordered⟩ := pick
  have xm : x∈U := roots.symm ▸ mem_insert_self _ _
  have ym : y∈U := roots.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨Y,Z,yz,classes⟩ := card_eq_two.mp kc
  have yc : Y∈K := classes.symm ▸ mem_insert_self _ _
  have zc : Z∈K := classes.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨a,ar,na⟩ := mem_image.mp (show Y∈R.image N from (mem_filter.mp yc).1)
  obtain ⟨b,br,nb⟩ := mem_image.mp (show Z∈R.image N from (mem_filter.mp zc).1)
  let A := R.filter fun v => N v=Y
  let B := R.filter fun v => N v=Z
  have ac : A.card=3 := (mem_filter.mp yc).2
  have bc : B.card=3 := (mem_filter.mp zc).2
  have ra (v) (vm : v∈A) : N v=N a := (mem_filter.mp vm).2.trans na.symm
  have rb (v) (vm : v∈B) : N v=N b := (mem_filter.mp vm).2.trans nb.symm
  let S := (L∪{x})∪{y}
  have su : S=L∪U := by rw [roots]; ext v; simp [S]
  have dx : Disjoint L {x} := disjoint_singleton_right.mpr fun m => by have := (low x).mp m; have := full x xm; omega
  have dy : Disjoint (L∪{x}) {y} := disjoint_singleton_right.mpr fun m =>
    (mem_union.mp m).elim (fun l => by have := (low y).mp l; have := full y ym; omega) (fun h => ne (mem_singleton.mp h).symm)
  have dA : Disjoint S A := disjoint_left.mpr fun v vs m => mem_compl.mp (mem_filter.mp m).1 (su ▸ vs)
  have dB : Disjoint (S∪A) B := disjoint_left.mpr fun v vs m => (mem_union.mp vs).elim
    (fun w => mem_compl.mp (mem_filter.mp m).1 (su ▸ w)) (fun w => yz ((mem_filter.mp w).2.symm.trans (mem_filter.mp m).2))
  have cover : (S∪A)∪B=Pᶜ := by
    ext v
    by_cases vr : v∈R
    · have vs : v∉S := fun h => mem_compl.mp vr (su ▸ h)
      by_cases vy : N v=Y <;> simp [P,T,A,B,vs,vr,classes,vy]
    · have vs : v∈S := by rw [su]; exact mem_compl.not.mp vr |> of_not_not
      simp [P,vs,vr]
  have xy := (PairHigh85.singleton_low_overlap_85 G sat order mass cap floor x y
    (full x xm) (full y ym) (mem_filter.mp xm).2.2 (mem_filter.mp ym).2.2 bad).2
  obtain ⟨ec,mc⟩ := block_account G L A B x y a b dx dy dA dB xy ac bc ra rb
  change inducedEdges G ((S∪A)∪B)=cost G L x y a b at ec
  change ∀ v,(mask G ((S∪A)∪B) v).card=coreDegree G L x y a b v at mc
  rw [cover] at ec mc
  have parity (v) : ∃ k,G.degree v=coreDegree G L x y a b v+2*k :=
    ⟨_,(degrees v).trans (congrArg (·+_) (mc v))⟩
  have all := frontier.2.2.2.2
  have miss : (L\N x).card≤1 := by
    obtain ⟨_,_,_,h⟩ := all x xm
    have cnt := card_sdiff_add_card_inter L (N x)
    rw [inter_comm L (N x),lc] at cnt
    rcases h with h|h
    · have q : (N x∩L).card=5 := h.1; omega
    · have q : (N x∩L).card=6 := h.1; omega
  have common (v) (vm : v∈({x,y} : Finset V)) : ∃ t,
      ((N v).filter fun w => G.degree w=8)=(univ.filter fun w => N w=N t) := by
    have vu : v∈U := roots.symm ▸ vm
    obtain ⟨q,_,n,_⟩ := all v vu; exact ⟨q,n⟩
  change inducedEdges G Pᶜ∈_
  rw [ec]
  apply unlabelled_count G sat.prop L x y a b lc miss ordered xy
  · intro eql z zm zx zy
    have dz : G.degree z=8 := by
      simp only [mem_insert,mem_singleton] at zm; rcases zm with rfl|rfl
      · exact highR _ ar
      · exact highR _ br
    exact same_high_rows G L x y ne low range (mem_filter.mp xm).2.2 common eql z dz zx zy
  · intro l lm; simpa only [(low l).mp lm] using parity l
  · intro z zm
    have dz : G.degree z=8 := by
      simp only [mem_insert,mem_singleton] at zm
      rcases zm with rfl|rfl|rfl|rfl
      · exact full _ xm
      · exact full _ ym
      · exact highR _ ar
      · exact highR _ br
    simpa only [dz] using parity z

#print axioms actual_core_counts_85

/-- The minimum-seven branch with 85 edges and at least fourteen distinct
    open neighbourhoods always has a cut losing at most seventeen edges. -/
theorem minimum_seven_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (floor : ∀ v,7≤G.degree v) (types : 14≤(univ.image (fun v => G.neighborFinset v)).card) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  obtain ⟨_,_,_,_,D,_,eq,_⟩ := two_root_core_85 G sat order mass cap floor types bad
  have values := actual_core_counts_85 G sat order mass cap floor types bad
  dsimp only at eq values
  rw [eq] at values
  simp only [mem_insert,mem_singleton] at values
  omega

#print axioms minimum_seven_cut_85
/-- A failed cut in the 85-edge branch of maximum degree eight would
    require a vertex of degree at most six, and every degree is at least four. -/
theorem remaining_low_degrees_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (types : 14≤(univ.image (fun v => G.neighborFinset v)).card)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    (∀ v,4≤G.degree v) ∧ ∃ v,G.degree v≤6 := by
  classical
  refine ⟨(Deficit85.low_degree_frontier_85 G sat order mass cap types bad).1,?_⟩
  by_contra! h
  exact bad (minimum_seven_cut_85 G sat order mass cap (fun v => h v) types)

#print axioms remaining_low_degrees_85
end Erdos23AdjacentNine.CoreLift85
