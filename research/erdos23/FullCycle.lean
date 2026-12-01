import Thirteen
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! Full-degree pentagons outside the neighborhoods of two adjacent roots. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine
open private neighbor_independent residual_edge_frame mask FiveHighParts.induced_volume from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

namespace FullCycle

/-- Adjacency in a cyclically indexed pentagon. -/
def step (i j : Fin 5) : Bool := decide (i+1=j ∨ j+1=i)

private def around (i : Fin 5) := univ.filter fun j => step i j=true

private theorem shapes : ∀ S : Finset (Fin 5),
    (∀ i∈S,∀ j∈S,step i j=false) → S.card≤2 ∧
    (S.card=2 → ∃ t, S=around t) := by decide

private theorem apart : ∀ i j, Disjoint (around i) (around j) ↔ step i j=true := by decide
private theorem flip : ∀ i j, step i j=step j i := by decide
private theorem diag : ∀ i, step i i=false := by decide

private theorem incidence (ht : G.CliqueFree 3) {u v : V} (f : Fin 5 → V)
    (away : ∀ i, ¬G.Adj u (f i) ∧ ¬G.Adj v (f i))
    (cycle : ∀ i j,step i j=true → G.Adj (f i) (f j)) :
    let K := ({u,v} : Finset V)ᶜ
    let T (x : V) := univ.filter fun i => G.Adj (f i) x
    (∀ x, (T x).card≤2 ∧ ((T x).card=2 → ∃ t,T x=around t)) ∧
    (∑ x∈K,(T x).card)=∑ i,G.degree (f i) := by
  classical
  intro K T
  have shape (x : V) := shapes (T x) (by
    intro i im j jm
    apply Bool.eq_false_iff.mpr
    intro ij
    have ix := (mem_filter.mp im).2
    have jx := (mem_filter.mp jm).2
    exact neighbor_independent G ht x (f i) (f j)
      ((G.mem_neighborFinset _ _).mpr ix.symm) ((G.mem_neighborFinset _ _).mpr jx.symm) (cycle i j ij))
  have row (i) : K.filter (G.Adj (f i)) = G.neighborFinset (f i) := by
    ext x
    simp only [mem_filter,G.mem_neighborFinset,and_iff_right_iff_imp]
    intro hx
    exact mem_compl.mpr (by
      simp only [mem_insert,mem_singleton]
      rintro (rfl|rfl)
      · exact (away i).1 hx.symm
      · exact (away i).2 hx.symm)
  refine ⟨shape,?_⟩
  calc
    (∑ x∈K,(T x).card) = ∑ x∈K,∑ i : Fin 5, if G.Adj (f i) x then (1:ℕ) else 0 := by simp [T]
    _ = ∑ i : Fin 5,(K.filter (G.Adj (f i))).card := by rw [sum_comm]; simp
    _ = _ := by simp [row]

/-- Outside the roots, the neighbors of the five representatives determine each
vertex type. Saturation then determines every edge from the types and the two
root neighborhoods. -/
theorem full_pentagon_reconstruction (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) {u v : V} (uv : G.Adj u v) (f : Fin 5 → V)
    (away : ∀ i, ¬G.Adj u (f i) ∧ ¬G.Adj v (f i)) (full : ∀ i,G.degree (f i)=8)
    (cycle : ∀ i j,step i j=true → G.Adj (f i) (f j)) :
    let K := ({u,v} : Finset V)ᶜ
    ∃ tag : V → Fin 5,
      (∀ i,∀ x∈K,G.Adj (f i) x ↔ step i (tag x)=true) ∧
      (∀ x∈K,∀ y∈K,G.Adj x y ↔ step (tag x) (tag y)=true ∧
        ¬(G.Adj u x ∧ G.Adj u y) ∧ ¬(G.Adj v x ∧ G.Adj v y)) := by
  classical
  intro K
  let T (x : V) := univ.filter fun i => G.Adj (f i) x
  have kc : K.card=20 := by simp [K,card_compl,order,uv.ne]
  obtain ⟨shape,count⟩ := incidence G sat.prop (u:=u) (v:=v) f away cycle
  have total : (∑ x∈K,(T x).card)=40 := count.trans (by simp [full])
  have two : ∀ x∈K,(T x).card=2 := (sum_eq_sum_iff_of_le (fun x (_ : x∈K) => (shape x).1)).mp (by simpa [kc] using total)
  have typed (x : V) : ∃ t, x∈K → T x=around t := by
    by_cases h : x∈K
    · obtain ⟨t,e⟩ := (shape x).2 (two x h)
      exact ⟨t,fun _ => e⟩
    · exact ⟨0,fun k => (h k).elim⟩
  choose tag types using typed
  have rep (i) (x) (hx : x∈K) : G.Adj (f i) x ↔ step i (tag x)=true := calc
    _ ↔ i∈T x := by simp [T]
    _ ↔ i∈around (tag x) := by rw [types x hx]
    _ ↔ _ := by simp [around,flip (tag x) i]
  have compatible (x) (hx : x∈K) (y) (hy : y∈K) (xy : G.Adj x y) : step (tag x) (tag y)=true := by
    apply (apart ..).mp
    rw [←types x hx,←types y hy]
    exact Finset.disjoint_left.mpr fun i im jm => neighbor_independent G sat.prop (f i) x y
      ((G.mem_neighborFinset _ _).mpr (mem_filter.mp im).2)
      ((G.mem_neighborFinset _ _).mpr (mem_filter.mp jm).2) xy
  refine ⟨tag,rep,?_⟩
  intro x hx y hy
  constructor
  · intro xy
    exact ⟨compatible x hx y hy xy, fun h => neighbor_independent G sat.prop u x y
      ((G.mem_neighborFinset _ _).mpr h.1) ((G.mem_neighborFinset _ _).mpr h.2) xy,
      fun h => neighbor_independent G sat.prop v x y
      ((G.mem_neighborFinset _ _).mpr h.1) ((G.mem_neighborFinset _ _).mpr h.2) xy⟩
  · rintro ⟨xy,hu,hv⟩
    by_contra gap
    have ne : x≠y := by rintro rfl; simp [diag] at xy
    obtain ⟨s,hi,hj,ci,cj⟩ := exists_of_maximal_cliqueFree_not_adj (n:=2) sat ne gap
    have one : s.card=1 := by have h := ci.2; rw [card_insert_of_notMem hi] at h; omega
    obtain ⟨w,rfl⟩ := card_eq_one.mp one
    have xw : G.Adj x w := ci.1 (by simp) (by simp) (by simpa using hi)
    have yw : G.Adj y w := cj.1 (by simp) (by simp) (by simpa using hj)
    by_cases hw : w∈K
    · exact Finset.disjoint_left.mp ((apart ..).mpr xy)
        (mem_filter.mpr ⟨mem_univ _,compatible x hx w hw xw⟩)
        (mem_filter.mpr ⟨mem_univ _,compatible y hy w hw yw⟩)
    · simp only [K,mem_compl,mem_insert,mem_singleton,not_not] at hw
      rcases hw with rfl | rfl
      · exact hu ⟨xw.symm,yw.symm⟩
      · exact hv ⟨xw.symm,yw.symm⟩

#print axioms full_pentagon_reconstruction

-- Every two edges of the pentagon have adjacent endpoints.
private theorem cross : ∀ a b c d, step a b=true → step c d=true →
    step a c=true ∨ step a d=true ∨ step b c=true ∨ step b d=true := by decide

/-- One degree-seven root is enough. A degree-eight pentagon in the common
nonneighbors of an edge forces the entire graph to have at most 85 edges. -/
theorem full_pentagon_mass_bound (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (cap : ∀ x,G.degree x≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (f : Fin 5 → V)
    (away : ∀ i, ¬G.Adj u (f i) ∧ ¬G.Adj v (f i)) (full : ∀ i,G.degree (f i)=8)
    (cycle : ∀ i j,step i j=true → G.Adj (f i) (f j)) :
    G.edgeFinset.card≤85 := by
  classical
  let K := ({u,v}:Finset V)ᶜ
  let S := (G.neighborFinset u).erase v
  have sc : S.card=6 := by
    rw [show S=(G.neighborFinset u).erase v from rfl,card_erase_of_mem ((G.mem_neighborFinset _ _).mpr uv),
      G.card_neighborFinset_eq_degree,du]
  have us : u∉S := fun h => G.loopless.irrefl u ((G.mem_neighborFinset _ _).mp (mem_erase.mp h).2)
  have sk : S⊆K := by
    intro x xs
    simp only [K,mem_compl,mem_insert,mem_singleton,not_or]
    exact ⟨fun e => us (e ▸ xs),(mem_erase.mp xs).1⟩
  obtain ⟨tag,rep,rel⟩ := full_pentagon_reconstruction G sat order uv f away full cycle
  let A (x : V) := G.neighborFinset (f (tag x))
  let L : SimpleGraph V := ⟨fun x y => step (tag x) (tag y)=true,
    ⟨fun x y h => (flip (tag x) (tag y)) ▸ h⟩,⟨fun x => by simp [diag]⟩⟩
  let _ : DecidableRel L.Adj := fun a b => Classical.propDecidable (L.Adj a b)
  let J (x : V) := L.neighborFinset x∩S
  have same (x : V) : A x∩S=J x := by
    ext y
    by_cases ys : y∈S
    · simpa [A,J,ys,L] using rep (tag x) y (sk ys)
    · simp [J,ys]
  have row (x) (xs : x∈S) : G.degree x+(J x).card=9 := by
    have ux : G.Adj u x := (G.mem_neighborFinset _ _).mp (mem_erase.mp xs).2
    have vx : ¬G.Adj v x := neighbor_independent G sat.prop u v x
      ((G.mem_neighborFinset _ _).mpr uv) ((G.mem_neighborFinset _ _).mpr ux)
    have ua : u∉A x := fun h => (away (tag x)).1 ((G.mem_neighborFinset _ _).mp h).symm
    have va : v∉A x := fun h => (away (tag x)).2 ((G.mem_neighborFinset _ _).mp h).symm
    have neigh : G.neighborFinset x=insert u (A x\S) := by
      ext y
      by_cases yu : y=u
      · subst y; simp [ux.symm]
      by_cases yv : y=v
      · subst y; simp [uv.ne.symm,va,show ¬G.Adj x v from fun h => vx h.symm]
      have yk : y∈K := by simp [K,yu,yv]
      have sy : y∈S ↔ G.Adj u y := by simp [S,yv]
      have ay : y∈A x ↔ step (tag x) (tag y)=true := (G.mem_neighborFinset _ _).trans (rep (tag x) y yk)
      simpa [yu,ay,sy,ux,vx] using rel x (sk xs) y yk
    have cnt := congrArg card neigh
    rw [G.card_neighborFinset_eq_degree,card_insert_of_notMem (fun h => ua (mem_sdiff.mp h).1)] at cnt
    have partition := card_sdiff_add_card_inter (A x) S
    rw [same,show (A x).card=8 by simpa [A] using full (tag x)] at partition
    omega
  let H := L.induce (S:Set V)
  have noIso (a : S) : ∃ b : S,H.Adj a b := by
    have h := row a a.prop
    have := cap a
    obtain ⟨b,bm⟩ := card_pos.mp (show 0<(J a).card by omega)
    exact ⟨⟨b,(mem_inter.mp bm).2⟩,(L.mem_neighborFinset _ _).mp (mem_inter.mp bm).1⟩
  have conn : H.Connected := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0<S.card by omega)
    let _ : Nonempty (↥(S : Set V)) := ⟨⟨x,hx⟩⟩
    constructor
    intro a c
    obtain ⟨b,ab⟩ := noIso a
    obtain ⟨d,cd⟩ := noIso c
    rcases cross _ _ _ _ ab cd with ac|ad|bc|bd
    · exact (show H.Adj a c from ac).reachable
    · exact (show H.Adj a d from ad).reachable.trans cd.symm.reachable
    · exact ab.reachable.trans (show H.Adj b c from bc).reachable
    · exact (ab.reachable.trans (show H.Adj b d from bd).reachable).trans cd.symm.reachable
  have edges := conn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,H.card_edgeSet] at edges
  change Fintype.card S ≤ H.edgeFinset.card+1 at edges
  rw [Fintype.card_coe,sc] at edges
  have volume : (∑ x∈S,(J x).card)=2*H.edgeFinset.card := by
    simpa only [J,H,FiveHighParts.attachments] using FiveHighParts.induced_volume L S
  have tally := sum_congr (s₁:=S) rfl fun x hx => row x hx
  rw [sum_add_distrib,sum_const,sc,Nat.nsmul_eq_mul,volume] at tally
  let P := insert u S
  have pc : P.card=7 := by simp [P,us,sc]
  have rest := sum_le_sum (s:=Pᶜ) (fun x _ => cap x)
  rw [sum_const,card_compl,order,pc,Nat.nsmul_eq_mul] at rest
  have all := G.sum_degrees_eq_twice_card_edges
  rw [←sum_add_sum_compl P,show (∑ x∈P,G.degree x)=G.degree u+∑ x∈S,G.degree x by exact sum_insert us,du] at all
  omega

#print axioms full_pentagon_mass_bound

private theorem nonroot_budget (order : Fintype.card V=22) (mass : G.edgeFinset.card=86)
    (cap : ∀ x,G.degree x≤8) {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (B : Finset V) (sep : Disjoint ({u,v}:Finset V) B) : (∑ x∈B,(8-G.degree x))≤2 := by
  classical
  let d (x : V) := 8-G.degree x
  have total := sum_congr (s₁:=(univ : Finset V)) rfl
    fun x _ => show d x+G.degree x=8 from Nat.sub_add_cancel (cap x)
  rw [sum_add_distrib,sum_const,card_univ,order,Nat.nsmul_eq_mul,G.sum_degrees_eq_twice_card_edges,mass] at total
  let R : Finset V := {u,v}
  have roots : (∑ x∈R,d x)=2 := by simp [R,d,uv.ne,du,dv]
  have budget := sum_le_sum_of_subset (f:=d) (subset_univ (R∪B))
  rw [sum_union sep,roots] at budget
  change (∑ x∈B,d x)≤2
  omega

private theorem delete_type : ∀ t : Fin 5, ∃ c : Fin 5 → Bool,
    ∀ i j, i≠t → j≠t → step i j=true → c i≠c j := by decide

private theorem width_pos : ∀ (t : Bool) (i : Fin 5),
    0 < (if t then (![1,1,2,2,2] : Fin 5 → ℕ) else ![1,1,3,2,1]) i := by decide

/-- In either nonbipartite thirteen-edge residual there is an entire cyclic
class of one or two deficient vertices. Removing that class makes the residual
bipartite. The coloring and the deleted class are obtained simultaneously. -/
theorem thirteen_deficient_fiber (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=13 →
    (¬∃ r∈F,∃ s∈F,G.Adj r s ∧ (G.neighborFinset r∩F)∪(G.neighborFinset s∩F)=F) →
    ∃ tag : V → Fin 5, ∃ t : Fin 5, ∃ c : V → Bool,
      let B := F.filter fun x => tag x=t
      (∀ x∈F,∀ y∈F,G.Adj x y ↔ step (tag x) (tag y)=true) ∧
      0<B.card ∧ B.card≤2 ∧ (∀ x∈B,G.degree x≤7) ∧
      (∀ x∈F\B,∀ y∈F\B,G.Adj x y → c x≠c y) := by
  classical
  intro F size no
  have fc := (residual_edge_frame G sat.prop order cap uv du dv).1
  obtain ⟨tag,rel,b,r,rev,width⟩ := thirteen_two_pentagons G sat.prop F fc size no
  have adj (x) (hx : x∈F) (y) (hy : y∈F) : G.Adj x y ↔ step (tag x) (tag y)=true := by
    simpa [step] using rel x hx y hy
  have poor : ∃ t : Fin 5, ∀ x∈F,tag x=t → G.degree x≠8 := by
    by_contra! rich
    choose f mem labels full using rich
    have away (i) : ¬G.Adj u (f i) ∧ ¬G.Adj v (f i) := by
      simpa [F] using mem i
    have cycle (i j) (h : step i j=true) : G.Adj (f i) (f j) := by
      apply (adj _ (mem i) _ (mem j)).mpr
      simpa only [labels] using h
    have := full_pentagon_mass_bound G sat order cap uv du f away full cycle
    omega
  obtain ⟨t,poor⟩ := poor
  let B := F.filter fun x => tag x=t
  have pos : 0<B.card := (width t) ▸ width_pos b _
  have low (x) (h : x∈B) : G.degree x≤7 := by
    have := poor x (mem_filter.mp h).1 (mem_filter.mp h).2
    have := cap x
    omega
  let d (x : V) := 8-G.degree x
  let R : Finset V := {u,v}
  have sep : Disjoint R B := by
    refine Finset.disjoint_left.mpr fun x xm xb => ?_
    have xf := (mem_filter.mp xb).1
    simp only [R,mem_insert,mem_singleton] at xm
    rcases xm with rfl|rfl
    · exact (mem_compl.mp xf) (mem_union_right _ ((G.mem_neighborFinset _ _).mpr uv.symm))
    · exact (mem_compl.mp xf) (mem_union_left _ ((G.mem_neighborFinset _ _).mpr uv))
  have budget := nonroot_budget G order mass cap uv du dv B sep
  change (∑ x∈B,d x)≤2 at budget
  have charge := sum_le_sum (s:=B) (f:=fun _ => 1) (g:=d) (fun x h => by have := low x h; dsimp [d]; omega)
  simp only [sum_const,Nat.nsmul_eq_mul,mul_one] at charge
  obtain ⟨paint,hpaint⟩ := delete_type t
  refine ⟨tag,t,fun x => paint (tag x),adj,pos,show B.card≤2 by omega,low,?_⟩
  intro x xm y ym e
  have diff (z) (h : z∈F\B) : tag z≠t := fun eq => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_sdiff.mp h).1,eq⟩)
  exact hpaint _ _ (diff x xm) (diff y ym) ((adj _ (mem_sdiff.mp xm).1 _ (mem_sdiff.mp ym).1).mp e)

#print axioms thirteen_deficient_fiber

/-- For any actual pentagon in the common nonneighbors of two sevens at mass
86, at most two of the twenty nonroot vertices lack their full two incidences.
The total shortfall is also positive and equals the pentagon's degree deficit. -/
theorem near_full_pentagon (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (f : Fin 5 → V) (inj : Function.Injective f)
    (away : ∀ i, ¬G.Adj u (f i) ∧ ¬G.Adj v (f i))
    (cycle : ∀ i j,step i j=true → G.Adj (f i) (f j)) :
    let K := ({u,v} : Finset V)ᶜ
    let T (x : V) := univ.filter fun i => G.Adj (f i) x
    let d := ∑ i, (8-G.degree (f i))
    (∑ x∈K,(2-(T x).card))=d ∧ 1≤d ∧ d≤2 ∧ (K.filter (fun x => (T x).card<2)).card≤d := by
  classical
  intro K T d
  obtain ⟨shape,count⟩ := incidence G sat.prop (u:=u) (v:=v) f away cycle
  have kc : K.card=20 := by simp [K,card_compl,order,uv.ne]
  have tally := sum_congr (s₁:=K) rfl (fun x _ => Nat.sub_add_cancel (shape x).1)
  change (∑ x∈K, (2-(T x).card+(T x).card))=(∑ _x∈K,2) at tally
  rw [sum_add_distrib,sum_const,kc,Nat.nsmul_eq_mul] at tally
  change (∑ x∈K,(T x).card)=_ at count
  rw [count] at tally
  have pent := sum_congr (s₁:=(univ : Finset (Fin 5))) rfl (fun i _ => Nat.sub_add_cancel (cap (f i)))
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at pent
  change d+(∑ i,G.degree (f i))=5*8 at pent
  have id' : (∑ x∈K,(2-(T x).card))=d := by omega
  have pos : 1≤d := by
    by_contra! h
    have hz : (∑ i, (8-G.degree (f i)))=0 := show d=0 by omega
    have full (i) : G.degree (f i)=8 := by
      have z := (sum_eq_zero_iff.mp hz) i (mem_univ _)
      have := cap (f i)
      omega
    have := full_pentagon_mass_bound G sat order cap uv du f away full cycle
    omega
  let B := univ.image f
  have sep : Disjoint ({u,v}:Finset V) B := by
    refine Finset.disjoint_left.mpr fun x xm xb => ?_
    obtain ⟨i,_,rfl⟩ := mem_image.mp xb
    simp only [mem_insert,mem_singleton] at xm
    rcases xm with e|e
    · exact (away i).2 (e ▸ uv.symm)
    · exact (away i).1 (e ▸ uv)
  have budget := nonroot_budget G order mass cap uv du dv B sep
  rw [show B=univ.image f from rfl,sum_image (fun _ _ _ _ h => inj h)] at budget
  refine ⟨id',pos,budget,?_⟩
  rw [←id']
  calc
    _ = ∑ x∈K,if (T x).card<2 then (1:ℕ) else 0 := by simp
    _ ≤ _ := sum_le_sum (fun x _ => by split <;> omega)

#print axioms near_full_pentagon

end FullCycle
end Erdos23AdjacentNine
