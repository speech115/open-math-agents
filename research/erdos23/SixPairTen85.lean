import SixteenThreeSix85

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SixPairTen85
open RepeatedLayout15 (repeated)
open ThreeSixTraces85
open FiveTotals16 (edgesOn)
open private S N from Deficit85
open private hits from ThreeSixCut85
open private mask mask_add volume_peel internal_sum neighbor_independent FiveHighParts.induced_volume from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem volume (T : Finset V) : (∑ x∈T,(mask G T x).card)=2*edgesOn G T :=
  FiveHighParts.induced_volume G T

/-- In an even-degree induced subgraph with odd edge count, a vertex
missing at most four vertices (including itself) bounds the edge count. -/
theorem near_full (tri : G.CliqueFree 3) (B : Finset V)
    (even : ∀ x∈B,2 ∣ (mask G B x).card) (odd : edgesOn G B%2=1)
    (v : V) (vb : v∈B) (near : B.card≤(mask G B v).card+4) :
    (mask G B v).card+3≤B.card ∧ edgesOn G B≤2*(mask G B v).card+1 := by
  classical
  let A := mask G B v
  let T := B\A
  let R := T.erase v
  have ab : A⊆B := inter_subset_right
  have va : v∉A := fun h => G.loopless.irrefl _ ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1)
  have vt : v∈T := mem_sdiff.mpr ⟨vb,va⟩
  have tc := card_sdiff_of_subset ab
  change T.card=B.card-A.card at tc
  change B.card≤A.card+4 at near
  have ac := card_le_card ab
  have rc : R.card=T.card-1 := card_erase_of_mem vt
  have no (x) (xa : x∈A) : mask G A x=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y ym
    exact neighbor_independent G tri v x y (mem_inter.mp xa).1 (mem_inter.mp (mem_inter.mp ym).2).1
      ((G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1)
  have dis : Disjoint A T := disjoint_sdiff
  have join : A∪T=B := union_sdiff_of_subset ab
  have across := PairTransversal15.edge_union G A T dis
  have za : edgesOn G A=0 := by
    have h := volume G A
    rw [sum_congr (s₁:=A) rfl (fun x m => congrArg card (no x m))] at h
    simpa using h.symm
  rw [join,za,zero_add] at across
  have crossEven : 2 ∣ ∑ x∈T,(mask G A x).card := by
    rw [internal_sum G T A]
    apply dvd_sum
    intro x xm
    have h := mask_add G x A T dis
    rw [join,no x xm,card_empty,zero_add] at h
    exact h ▸ even x (ab xm)
  have pos : 0<edgesOn G T := by omega
  let H := G.induce (T : Set V)
  obtain ⟨e,em⟩ := card_pos.mp pos
  obtain ⟨⟨y,z⟩,rfl⟩ := e.exists_rep
  have adj : G.Adj y.val z.val := H.mem_edgeFinset.mp em
  have yz : y.val≠z.val := adj.ne
  have vzero : mask G T v=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i im
    obtain ⟨n,t⟩ := mem_inter.mp im
    exact (mem_sdiff.mp t).2 (mem_inter.mpr ⟨n,(mem_sdiff.mp t).1⟩)
  have disR : Disjoint R ({v} : Finset V) := disjoint_singleton_right.mpr (notMem_erase v T)
  have merged : R∪{v}=T := by simp [R,vt]
  have zeroOne : edgesOn G {v}=0 := by
    have h := volume G {v}
    simpa [mask,N] using h.symm
  have smallEdges : edgesOn G T≤2 := by
    have decomp := PairTransversal15.edge_union G R {v} disR
    have cut : mask G R v=∅ := eq_empty_iff_forall_notMem.mpr fun i hi => notMem_empty i (vzero ▸ (mem_inter.mpr ⟨(mem_inter.mp hi).1,mem_of_mem_erase (mem_inter.mp hi).2⟩ : i∈mask G T v))
    rw [merged,zeroOne,sum_singleton,cut,card_empty] at decomp
    have m := (show (G.induce (R : Set V)).CliqueFree (2+1) from (G.cliqueFree_induce_iff _ _).mpr tri.cliqueFreeOn).card_edgeFinset_le
    rw [show Fintype.card (R : Set V)=R.card from Fintype.card_coe R] at m
    change edgesOn G R≤(R.card^2-(R.card%2)^2)*(2-1)/(2*2)+(R.card%2).choose 2 at m
    have bound : R.card≤3 := by omega
    have small (j : ℕ) (hj : j≤3) : (j^2-(j%2)^2)*(2-1)/(2*2)+(j%2).choose 2≤2 := by
      interval_cases j <;> decide
    rw [decomp,add_zero,add_zero]
    exact m.trans (small R.card bound)
  have outside (w : (T : Set V)) (vw : G.Adj v w.val) : False :=
    (mem_sdiff.mp w.property).2 (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr vw,(mem_sdiff.mp w.property).1⟩)
  have vy : v≠y.val := fun h => outside z (h ▸ adj)
  have vz : v≠z.val := fun h => outside y (h ▸ adj.symm)
  have three := card_le_card (insert_subset vt (insert_subset y.property (singleton_subset_iff.mpr z.property)))
  rw [card_insert_of_notMem (by simp [vy,vz]),card_pair yz] at three
  have four : T.card≤4 := by omega
  have two (x) (xm : x∈A) : (mask G T x).card≤2 := by
    have eq := mask_add G x A T dis
    rw [join,no x xm,card_empty,zero_add] at eq
    have parity := eq ▸ even x (ab xm)
    have proper : mask G T x≠T := by
      intro all
      exact neighbor_independent G tri x y.val z.val
        (mem_inter.mp (Eq.mpr (congrArg (fun F : Finset V => y.val∈F) all) y.property : y.val∈mask G T x)).1
        (mem_inter.mp (Eq.mpr (congrArg (fun F : Finset V => z.val∈F) all) z.property : z.val∈mask G T x)).1 adj
    have less := card_lt_card (ssubset_of_subset_of_ne (inter_subset_right : mask G T x⊆T) proper)
    change (mask G T x).card<T.card at less
    change 2 ∣ (mask G T x).card at parity
    omega
  have cross := sum_le_sum two
  rw [sum_const,Nat.nsmul_eq_mul,internal_sum G A T] at cross
  change A.card+3≤B.card ∧ _≤2*A.card+1
  omega

/-- In a triangle-free ten-set with even internal degrees and an odd number of
edges, a vertex of degree at least six forces at most thirteen edges. -/
theorem ten_large_degree (tri : G.CliqueFree 3) (B : Finset V) (bc : B.card=10)
    (even : ∀ x∈B,2 ∣ (mask G B x).card) (odd : edgesOn G B%2=1)
    (v : V) (vb : v∈B) (large : 6≤(mask G B v).card) : edgesOn G B≤13 := by
  have p := even v vb
  obtain ⟨lo,hi⟩ := near_full G tri B even odd v vb (by omega)
  omega

/-- Eight vertices with even internal degrees, odd size and no triangle
span at most nine edges. -/
theorem eight_even_odd (tri : G.CliqueFree 3) (B : Finset V) (bc : B.card=8)
    (even : ∀ x∈B,2 ∣ (mask G B x).card) (odd : edgesOn G B%2=1) : edgesOn G B≤9 := by
  by_cases big : ∃ v∈B,4≤(mask G B v).card
  · obtain ⟨v,vb,lo⟩ := big
    have p := even v vb
    obtain ⟨bound,count⟩ := near_full G tri B even odd v vb (by omega)
    omega
  push Not at big
  have sum := sum_le_sum fun x (xm : x∈B) => show (mask G B x).card≤2 by
    have := big x xm; have := even x xm; omega
  rw [volume,sum_const,Nat.nsmul_eq_mul,bc] at sum
  omega

/-- A triangle-free ten-set with even internal degrees and odd edge count has
at most nineteen edges. A vertex of degree six leaves at most three vertices
outside its closed neighbourhood, and an edge there limits the cross edges. -/
theorem ten_even_odd (tri : G.CliqueFree 3) (B : Finset V) (bc : B.card=10)
    (even : ∀ x∈B,2 ∣ (mask G B x).card) (odd : edgesOn G B%2=1) : edgesOn G B≤19 := by
  classical
  by_contra! dense
  have ⟨v,vb,large⟩ : ∃ v∈B,6≤(mask G B v).card := by
    by_contra! small
    have h := sum_le_sum (s:=B) (fun x xm => show (mask G B x).card≤4 by have := even x xm; have := small x xm; omega)
    rw [volume,sum_const,Nat.nsmul_eq_mul,bc] at h
    omega
  have h := ten_large_degree G tri B bc even odd v vb large
  omega

/-- The only remaining six-pair edge budgets (quotient edges, singleton edges)
are (6,13) and (7,17). The singleton subgraph has even degree at each vertex. -/
theorem budgets (K : Case G) (sixteen : (univ.image (N G)).card=16)
    (six : ((repeated G).image (N G)).card=6)
    (R : Finset V) (cover : R.image (N G)=(repeated G).image (N G))
    (inj : Set.InjOn (N G) (↑R)) :
    (∀ x∈S G,2 ∣ (mask G (S G) x).card) ∧
    ((edgesOn G R=6 ∧ edgesOn G (S G)=13) ∨ (edgesOn G R=7 ∧ edgesOn G (S G)=17)) := by
  classical
  let B := S G
  let P := repeated G
  let L := lows G
  let U := roots G
  obtain ⟨sub,sizes,opts⟩ := SixteenThreeSix85.layouts K sixteen
  obtain ⟨_,zero,uc⟩ := opts.resolve_right (fun h => by omega)
  have pairs (Y) (ym : Y∈P.image (N G)) : (P.filter fun x => N G x=Y).card=2 := by
    apply (sizes Y ym).resolve_right
    intro large
    exact notMem_empty Y (card_eq_zero.mp zero ▸ mem_filter.mpr ⟨ym,large⟩)
  obtain ⟨doubles,twice⟩ := PairTransversal15.doubling G P R cover inj pairs
  have parts : U∪L=B := sdiff_union_of_subset sub
  have separate : Disjoint U L := disjoint_left.mpr (fun _ m l => (mem_sdiff.mp m).2 l)
  have bc : B.card=10 := by rw [←parts,card_union_of_disjoint separate,show U.card=7 from uc,show L.card=3 from low_count K]
  have pc : P.card=12 := by
    have q := card_compl_add_card B
    change P.card+B.card=Fintype.card V at q; rw [K.order,bc] at q; omega
  have full (x) (m : x∈P) : G.degree x=8 := high K (fun l => mem_compl.mp m (sub l))
  have join : B∪P=univ := union_compl _
  have deg (x) : G.degree x=(mask G B x).card+2*(mask G R x).card := by
    have h := mask_add G x B P disjoint_compl_right
    rw [join,twice] at h
    simpa [mask,N] using h
  have even (x) : 2 ∣ (mask G B x).card := by have := deg x; rcases K.degrees x with h|h <;> omega
  have balance : edgesOn G B+11=4*edgesOn G R := by
    have peel := volume_peel G B P disjoint_compl_right
    rw [join,volume G P,volume G B] at peel
    simp only [mask,inter_univ,G.card_neighborFinset_eq_degree,G.sum_degrees_eq_twice_card_edges,K.mass] at peel
    rw [sum_congr (s₁:=P) rfl full,sum_const,Nat.nsmul_eq_mul,pc,doubles] at peel
    omega
  have contact (x) (xm : x∈U) : 1≤(mask G L x).card := card_pos.mpr (hits K xm)
  have mon (X Y : Finset V) (xy : X⊆Y) (x) : (mask G X x).card≤(mask G Y x).card :=
    card_le_card fun _ h => mem_inter.mpr ⟨(mem_inter.mp h).1,xy (mem_inter.mp h).2⟩
  have two := sum_le_sum (s:=U) (fun x xm => show 2≤(mask G B x).card by
    have pos := (contact x xm).trans (mon L B sub x); have := even x; omega)
  have touch := sum_le_sum contact
  rw [sum_const,Nat.nsmul_eq_mul,show U.card=7 from uc] at two touch
  rw [internal_sum G U L] at touch
  have lowsum := sum_le_sum (s:=L) fun x _ => mon U B sdiff_subset x
  have total := volume G B
  rw [←parts,sum_union separate] at total
  change (∑ x∈U,(mask G (U∪L) x).card)+(∑ x∈L,(mask G (U∪L) x).card)=2*edgesOn G (U∪L) at total
  rw [parts] at total
  have upper := ten_even_odd G K.sat.prop B bc (fun x _ => even x) (by omega)
  change _ ∧ ((edgesOn G R=6 ∧ edgesOn G B=13) ∨ (edgesOn G R=7 ∧ edgesOn G B=17))
  exact ⟨fun x _ => even x,by omega⟩

/-- At seventeen edges the ten internal degrees are seven 4s and three 2s,
or eight 4s, one 2 and one 0. -/
theorem seventeen_degrees (tri : G.CliqueFree 3) (B : Finset V) (bc : B.card=10)
    (even : ∀ x∈B,2 ∣ (mask G B x).card) (mass : edgesOn G B=17) :
    let d := fun x => (mask G B x).card
    let z := (B.filter fun x => d x=0).card
    let t := (B.filter fun x => d x=2).card
    (∀ x∈B,d x=0 ∨ d x=2 ∨ d x=4) ∧ ((z=0 ∧ t=3) ∨ (z=1 ∧ t=1)) := by
  classical
  intro d z t
  have small (v) (vb : v∈B) : d v≤4 := by
    by_contra! h
    have parity := even v vb
    change 2 ∣ d v at parity
    have bound := ten_large_degree G tri B bc even (by rw [mass]) v vb (show 6≤d v by omega)
    omega
  have allowed (v) (vb : v∈B) : d v=0 ∨ d v=2 ∨ d v=4 := by
    have := small v vb
    have p := even v vb
    change 2 ∣ d v at p
    omega
  have eq := sum_congr (s₁:=B) rfl (fun v vb => show
    d v+2*(if d v=0 then 1 else 0)+2*(if d v=0 then 1 else 0)+2*(if d v=2 then 1 else 0)=4 by
      rcases allowed v vb with h|h|h <;> simp [h])
  simp only [sum_add_distrib,←mul_sum,sum_boole,Nat.cast_id,sum_const,Nat.nsmul_eq_mul,bc] at eq
  change (∑ v∈B,(mask G B v).card)+2*z+2*z+2*t=10*4 at eq
  rw [volume,mass] at eq
  exact ⟨allowed,by omega⟩

/-- At thirteen singleton edges, at least four of the seven high singletons
meet exactly one low. Each edge within the low triple costs two more hits. -/
theorem thirteen_contacts (K : Case G) (sixteen : (univ.image (N G)).card=16)
    (six : ((repeated G).image (N G)).card=6) (thirteen : edgesOn G (S G)=13) :
    1≤edgesOn G (lows G) ∧
      2+2*edgesOn G (lows G)≤(singleHits G).card ∧ 4≤(singleHits G).card := by
  classical
  let U := roots G
  let L := lows G
  let B := S G
  obtain ⟨sub,_,opts⟩ := SixteenThreeSix85.layouts K sixteen
  obtain ⟨_,_,uc⟩ := opts.resolve_right (fun h => by omega)
  obtain ⟨R,_,cover,inj⟩ := SixQuotientCycle15.transversal G (repeated G)
  have par := (budgets G K sixteen six R cover inj).1
  have parts : U∪L=B := sdiff_union_of_subset sub
  have sep : Disjoint U L := disjoint_left.mpr (fun _ h l => (mem_sdiff.mp h).2 l)
  let d := fun x => (mask G L x).card
  have contact (x) (xm : x∈U) : 0<d x := card_pos.mpr (hits K xm)
  have need := sum_le_sum (s:=U) fun x xm => show 2≤d x+(if d x=1 then 1 else 0) by
    have h := contact x xm; split <;> omega
  rw [sum_const,Nat.nsmul_eq_mul,sum_add_distrib,sum_boole,Nat.cast_id,show U.card=7 from uc] at need
  change 7*2≤(∑ x∈U,(mask G L x).card)+(singleHits G).card at need
  have low := sum_congr (s₁:=L) rfl (fun x (_ : x∈L) => mask_add G x U L sep)
  rw [sum_add_distrib,parts,volume,internal_sum G L U] at low
  have highsum := sum_le_sum (s:=U) fun x xm => show 2≤(mask G B x).card by
    have touch := (contact x xm).trans_le (card_le_card (show mask G L x⊆mask G B x from fun _ m =>
      mem_inter.mpr ⟨(mem_inter.mp m).1,sub (mem_inter.mp m).2⟩))
    have p := par x (mem_sdiff.mp xm).1
    change 2 ∣ (mask G B x).card at p
    omega
  rw [sum_const,Nat.nsmul_eq_mul,show U.card=7 from uc] at highsum
  have combined : (∑ x∈U,(mask G B x).card)+(∑ x∈L,(mask G B x).card)=2*13 := by
    rw [←sum_union sep,parts,volume]; exact congrArg (2*·) thirteen
  have floor : 2+2*edgesOn G L≤(singleHits G).card := by omega
  obtain ⟨x,xm⟩ := card_pos.mp (show 0<(singleHits G).card by omega)
  obtain ⟨a,al,z,zl,az⟩ := adjacent_lows_of_single_hit K xm
  let H := G.induce (L : Set V)
  have edge : H.Adj ⟨a,al⟩ ⟨z,zl⟩ := az
  have pos : 0<edgesOn G L := card_pos.mpr ⟨s(⟨a,al⟩,⟨z,zl⟩),H.mem_edgeFinset.mpr edge⟩
  exact ⟨pos,floor,by omega⟩

/-- Outside the two singleton edge counts the original seventeen-edge cut exists. -/
theorem except_thirteen_seventeen_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85)
    (degrees : ∀ v,G.degree v=6 ∨ G.degree v=8) (sixteen : (univ.image (N G)).card=16)
    (six : ((repeated G).image (N G)).card=6)
    (other : edgesOn G (S G)≠13 ∧ edgesOn G (S G)≠17) : ∃ c : V → Bool,lossOn G univ c≤34 := by
  by_contra bad
  obtain ⟨R,_,cover,inj⟩ := SixQuotientCycle15.transversal G (repeated G)
  rcases (budgets G ⟨sat,order,mass,degrees,bad⟩ sixteen six R cover inj).2 with h|h
  · exact other.1 h.2
  · exact other.2 h.2

#print axioms near_full
#print axioms eight_even_odd
#print axioms ten_large_degree
#print axioms ten_even_odd
#print axioms budgets
#print axioms seventeen_degrees
#print axioms thirteen_contacts
#print axioms except_thirteen_seventeen_cut

end Erdos23AdjacentNine.SixPairTen85
