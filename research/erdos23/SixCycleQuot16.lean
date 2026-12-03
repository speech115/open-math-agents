import SixCycleSupport16
import SixCycleBounds16

/-! Choose one vertex from each double neighbourhood class and express
the graph's degree constraints on six representatives. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SixCycleQuot16
open SixteenExchange (lows uniques fullRows)
open FiveTotals16 (edgesOn)
open private mask mask_add neighbor_independent internal_sum volume_union independent_zero Independent FiveHighParts.induced_volume from AdjacentNine
open private outside_degree from SixEdgeCounts16
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

structure Representatives (P : Finset V) where
  vertices : Finset V
  count : vertices.card=6
  subset : vertices⊆P
  covers : ∀ v∈P,∃ d∈vertices,G.neighborFinset d=G.neighborFinset v
  edges : edgesOn G P=4*edgesOn G vertices
  neighbours : ∀ x,(G.neighborFinset x∩P).card=2*(G.neighborFinset x∩vertices).card

/-- Choose a transversal of the six pairs, retaining the row of each vertex.
The fibrewise count follows OneTriple85.pair_representatives. -/
theorem choose_representatives (P : Finset V) (jc : (P.image (fun v => G.neighborFinset v)).card=6)
    (pairs : ∀ Y∈P.image (fun v => G.neighborFinset v),(P.filter fun v => G.neighborFinset v=Y).card=2) :
    Nonempty (Representatives G P) := by
  classical
  have pos : P.Nonempty := by
    by_contra! em; rw [em,image_empty,card_empty] at jc; omega
  obtain ⟨v₀,h₀⟩ := pos
  let N := fun v => G.neighborFinset v
  let J := P.image N
  let rep (Y : Finset V) : V := if m : Y∈J then (mem_image.mp m).choose else v₀
  have repr (Y) (m : Y∈J) : rep Y∈P ∧ N (rep Y)=Y := by
    simpa only [rep,dif_pos m] using (mem_image.mp m).choose_spec
  let D := J.image rep
  have inj : Set.InjOn rep (↑J) := fun y hy z hz eq =>
    (repr y hy).2.symm.trans ((congrArg N eq).trans (repr z hz).2)
  have double (f : Finset V → ℕ) : (∑ v∈P,f (N v))=2*∑ d∈D,f (N d) := by
    have h := sum_fiberwise_of_maps_to (s:=P) (t:=J) (g:=N) (fun x m => mem_image_of_mem _ m) (fun x => f (N x))
    rw [←h,show D=J.image rep from rfl,sum_image inj,mul_sum]
    apply sum_congr rfl; intro Y m
    rw [sum_congr rfl (fun v vm => congrArg f (show N v=Y from (mem_filter.mp vm).2)),sum_const,
      Nat.nsmul_eq_mul,show (P.filter fun v => N v=Y).card=2 from pairs Y m,(repr _ m).2]
  have count (x : V) (T : Finset V) : (mask G T x).card=∑ v∈T,if x∈N v then 1 else 0 := by
    have eq : mask G T x=T.filter fun v => x∈N v := by ext v; simp [mask,N,and_comm,G.adj_comm x v]
    rw [eq,card_eq_sum_ones,sum_filter]
  have twice (x : V) : (mask G P x).card=2*(mask G D x).card := by
    rw [count,count]; exact double (fun Y => if x∈Y then 1 else 0)
  have pvol := FiveHighParts.induced_volume G P
  have dvol := FiveHighParts.induced_volume G D
  change (∑ x∈P,(mask G P x).card)=2*edgesOn G P at pvol
  change (∑ x∈D,(mask G D x).card)=2*edgesOn G D at dvol
  have h := double (fun Y => (Y∩P).card)
  change (∑ x∈P,(mask G P x).card)=2*∑ x∈D,(mask G P x).card at h
  rw [sum_congr (s₁:=D) rfl (fun x _ => twice x),←mul_sum] at h
  have ds : D.card=6 := (card_image_of_injOn inj).trans jc
  have covers (v) (vp : v∈P) : ∃ d∈D,N d=N v := by
    have m : N v∈J := mem_image_of_mem _ vp
    exact ⟨rep (N v),mem_image_of_mem _ m,(repr _ m).2⟩
  exact ⟨⟨D,ds,fun w m => by obtain ⟨y,ym,rfl⟩ := mem_image.mp m; exact (repr _ ym).1,covers,by omega,twice⟩⟩

#print axioms choose_representatives

noncomputable def pull {n : ℕ} (f : Fin n ↪ V) (x : V) := univ.filter fun j => G.Adj x (f j)

theorem pull_map {n : ℕ} (f : Fin n ↪ V) (S : Finset V) (cover : univ.map f=S) (x : V) :
    (pull G f x).map f=G.neighborFinset x∩S := by
  ext v; constructor
  · intro m; obtain ⟨j,jm,rfl⟩ := mem_map.mp m
    exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (mem_filter.mp jm).2,cover ▸ mem_map_of_mem _ (mem_univ j)⟩
  · intro m; obtain ⟨xv,vs⟩ := mem_inter.mp m
    obtain ⟨j,_,rfl⟩ := mem_map.mp (cover.symm ▸ vs)
    exact mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,(G.mem_neighborFinset _ _).mp xv⟩,rfl⟩

omit [Fintype V] in
theorem indexed {n : ℕ} (f : Fin n → V) (S : Finset V) (size : S.card=n)
    (all : univ.image f=S) : ∃ g : Fin n ↪ V,(∀ i,g i=f i) ∧ univ.map g=S := by
  have eq : (univ.image f).card=(univ : Finset (Fin n)).card := by rw [all,size,card_univ,Fintype.card_fin]
  have inj := card_image_iff.mp eq
  let g : Fin n ↪ V := ⟨f,fun a b e => inj (mem_univ a) (mem_univ b) e⟩
  exact ⟨g,fun _ => rfl,(map_eq_image ..).trans all⟩

private theorem independent_degree (D W : Finset V) (sub : W⊆D) (ind : Independent G W) :
    (∑ x∈W,(mask G D x).card)≤edgesOn G D := by
  let B := D\W
  have dis : Disjoint W B := disjoint_sdiff
  have cover : B∪W=D := (union_comm ..).trans (union_sdiff_of_subset sub)
  have vol : (∑ x∈D,(mask G D x).card)=2*edgesOn G D := FiveHighParts.induced_volume G D
  have c := volume_union G B W dis.symm
  rw [cover,vol,independent_zero G W ind] at c
  have sum := sum_congr (s₁:=W) rfl (fun x (_ : x∈W) => mask_add G x B W dis.symm)
  rw [cover,sum_add_distrib,independent_zero G W ind] at sum; omega

open SixCycleBounds16 (Label Trace rows hits freeLows allowed)

/-- A labelled realization of the cycle and low rows contradicts the
representative degree budget in the original graph. -/
theorem exclude_indexed_cycle (tri : G.CliqueFree 3) (cap : ∀ x,G.degree x≤8)
    (sub : lows G⊆uniques G) (R : Representatives G (uniques G)ᶜ) (edges : edgesOn G R.vertices=7)
    (row rep : Fin 6 ↪ V) (low : Fin 4 ↪ V) (rc : univ.map row=fullRows G)
    (dc : univ.map rep=R.vertices) (lc : univ.map low=lows G) (u v : Trace) (uc : u.card=3) (vc : v.card=3)
    (trace : ∀ a,pull G rep (row a)=rows u v a) (placement : ∀ a,pull G low (row a)=SixCycleBounds16.lows a)
    (first : ¬Disjoint u {3,4}) (second : ¬Disjoint u {3,5}) : False := by
  classical
  let D := R.vertices
  let U := fullRows G
  let L := lows G
  let degree := fun j => (pull G rep (rep j)).card
  let nlow := fun j => (pull G low (rep j)).card
  have counts {n} (f : Fin n ↪ V) (S : Finset V) (c : univ.map f=S) (x) :
      (pull G f x).card=(mask G S x).card :=
    (card_map ..).symm.trans (congrArg card (pull_map G f S c x))
  have get (a j) : j∈rows u v a ↔ G.Adj (row a) (rep j) := by rw [←trace]; simp [pull]
  have small (a i) : i∈SixCycleBounds16.lows a ↔ G.Adj (row a) (low i) := by rw [←placement]; simp [pull]
  have hit (j) : hits u v j=(mask G U (rep j)).card := by
    rw [←counts row U rc]; unfold hits pull
    apply congrArg card; apply filter_congr; intro a _; exact (get a j).trans (G.adj_comm ..)
  have sep (x y z : V) (xy : G.Adj x y) (xz : G.Adj x z) : ¬G.Adj y z :=
    neighbor_independent G tri x y z ((G.mem_neighborFinset _ _).mpr xy) ((G.mem_neighborFinset _ _).mpr xz)
  apply SixCycleBounds16.impossible_layout u v uc vc first second degree nlow
  · intro i; constructor
    · apply card_le_card; intro j jm
      have ij : G.Adj (rep i) (rep j) := (mem_filter.mp jm).2
      exact mem_filter.mpr ⟨mem_univ _,fun eq => ij.ne (congrArg rep eq),fun a ai aj => sep _ _ _
        ((get a i).mp ai) ((get a j).mp aj) ij⟩
    · apply card_le_card; intro l lm
      have il : G.Adj (rep i) (low l) := (mem_filter.mp lm).2
      exact mem_filter.mpr ⟨mem_univ _,fun a ai al => sep _ _ _ ((get a i).mp ai) ((small a l).mp al) il⟩
  · intro j
    have rp : rep j∈(uniques G)ᶜ := R.subset (dc ▸ mem_map_of_mem _ (mem_univ j))
    have high := outside_degree G cap _ (fun h => mem_compl.mp rp (sub h))
    have d := mask_add G (rep j) (uniques G) (uniques G)ᶜ disjoint_compl_right
    have k := mask_add G (rep j) L U (show Disjoint L U from disjoint_sdiff)
    rw [show L∪U=uniques G from union_sdiff_of_subset sub] at k
    rw [union_compl _,show mask G univ (rep j)=G.neighborFinset (rep j) by simp [mask],G.card_neighborFinset_eq_degree,
      high,k] at d
    have twice : (mask G (uniques G)ᶜ (rep j)).card=2*(mask G D (rep j)).card := R.neighbours _
    rw [twice] at d
    unfold degree nlow; rw [counts rep D dc,counts low L lc,hit]; omega
  · let W := v.map rep
    have wd : W⊆D := by
      change v.map rep⊆R.vertices; rw [←dc]; exact map_subset_map.mpr (subset_univ _)
    have va : rows u v 5=v := rfl
    have neigh (x) (xm : x∈W) : G.Adj (row 5) x := by
      obtain ⟨j,jm,rfl⟩ := mem_map.mp xm; exact (get 5 j).mp (va ▸ jm)
    have b := independent_degree G D W wd (fun x xm y ym => sep _ _ _ (neigh x xm) (neigh y ym))
    change (∑ x∈v.map rep,(mask G D x).card)≤_ at b
    rw [sum_map,edges] at b
    simpa only [degree,counts rep D dc] using b

#print axioms exclude_indexed_cycle
end Erdos23AdjacentNine.SixCycleQuot16
