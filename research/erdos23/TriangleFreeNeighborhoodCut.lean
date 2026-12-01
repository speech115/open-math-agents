import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.FiveWheelLike
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
Families of cuts on the vertices outside a closed neighborhood. The
extension lemmas are the ones used in DenseNeighborhoodCut.lean. This
module exposes their finite certificate independently of the larger census.
-/
namespace TriangleFreeNeighborhoodCut
open Finset
open scoped Classical
set_option Elab.async false
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private noncomputable def arc (x y : V) : ℕ := if G.Adj x y then 1 else 0

noncomputable def loss (c : V → Bool) : ℕ :=
  ∑ x, ∑ y, if G.Adj x y ∧ c x = c y then 1 else 0

omit [Fintype V] in
private theorem arc_symm (x y : V) : arc G x y = arc G y x := by
  unfold arc
  rw [G.adj_comm x y]

private theorem arc_sum (x : V) : ∑ y, arc G x y = G.degree x := by
  classical
  have e : (univ.filter (fun y => G.Adj x y)) = G.neighborFinset x := by ext; simp
  simp only [arc, sum_boole, Nat.cast_id, e, SimpleGraph.card_neighborFinset_eq_degree]

private theorem arc_on (x : V) (S : Finset V) :
    ∑ y ∈ S, arc G x y = (G.neighborFinset x ∩ S).card := by
  classical
  have e : S.filter (fun y => G.Adj x y) = G.neighborFinset x ∩ S := by ext; simp [and_comm]
  simp only [arc,sum_boole,Nat.cast_id,e]

private noncomputable def rect (A B : Finset V) : ℕ := ∑ x ∈ A, ∑ y ∈ B, arc G x y

omit [Fintype V] in
private theorem rect_symm (A B : Finset V) : rect G A B = rect G B A := by
  unfold rect
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => arc_symm G y x

omit [Fintype V] in
private theorem rect_independent (A : Finset V) (h : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) :
    rect G A A = 0 := by
  apply sum_eq_zero; intro x hx
  apply sum_eq_zero; intro y hy
  simp [arc,h x hx y hy]

omit [Fintype V] in
private theorem rect_union_square (A B : Finset V) (dis : Disjoint A B) :
    rect G (A ∪ B) (A ∪ B) = rect G A A + rect G B B + 2*rect G A B := by
  have h := rect_symm G B A
  unfold rect at *
  simp_rw [sum_union dis]
  rw [sum_add_distrib,sum_add_distrib]
  omega

private def monoGraph (c : V → Bool) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ c x = c y
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

private theorem loss_twice (c : V → Bool) :
    loss G c = 2 * (monoGraph G c).edgeFinset.card := by
  classical
  calc
    _ = ∑ x, ∑ y, arc (monoGraph G c) x y := by
      apply sum_congr rfl; intro x _
      apply sum_congr rfl; intro y _
      by_cases h : G.Adj x y ∧ c x = c y <;> simp [arc,monoGraph,h]
    _ = ∑ x, (monoGraph G c).degree x := sum_congr rfl fun x _ => arc_sum _ x
    _ = _ := (monoGraph G c).sum_degrees_eq_twice_card_edges

private theorem root_loss (ht : G.CliqueFree 3) (v : V) (c : V → Bool) :
    let U := G.neighborFinset v
    let R := Uᶜ.erase v
    loss G c = rect (monoGraph G c) R R + 2*rect (monoGraph G c) U Uᶜ := by
  classical
  intro U R
  let M := monoGraph G c
  have vr : v ∉ R := notMem_erase _ _
  have uv : v ∈ Uᶜ := by simp [U]
  have er : insert v R = Uᶜ := insert_erase uv
  have uind : rect M U U = 0 := rect_independent M U (by
    intro x hx y hy h
    exact ht _ (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨(G.mem_neighborFinset v x).mp hx,(G.mem_neighborFinset v y).mp hy,h.1⟩))
  have cell : rect M {v} R = 0 := by
    unfold rect
    rw [sum_singleton]
    apply sum_eq_zero; intro x hx
    have n : ¬ G.Adj v x := fun a => (mem_compl.mp (mem_erase.mp hx).2) ((G.mem_neighborFinset v x).mpr a)
    simp [arc,M,monoGraph,n]
  have solo : rect M {v} {v} = 0 := by simp [rect,arc]
  have close := rect_union_square M {v} R (disjoint_singleton_left.mpr vr)
  rw [singleton_union,er,solo,cell] at close
  have total := rect_union_square M U Uᶜ disjoint_compl_right
  rw [union_compl,uind] at total
  have orig : loss G c = rect M univ univ := by
    apply sum_congr rfl; intro x _
    apply sum_congr rfl; intro y _
    by_cases h : G.Adj x y ∧ c x = c y <;> simp [arc,monoGraph,M,h]
  change loss G c = rect M R R + 2 * rect M U Uᶜ
  omega

noncomputable def sideCost (v : V) (d : V → Bool) (x : V) (b : Bool) : ℕ :=
  ((G.neighborFinset v)ᶜ.filter (fun y => G.Adj x y ∧ b = d y)).card

noncomputable def extensionCost (v : V) (d : V → Bool) : ℕ :=
  let U := G.neighborFinset v
  let R := Uᶜ.erase v
  rect (monoGraph G d) R R + 2*∑ x ∈ U, min (sideCost G v d x false) (sideCost G v d x true)

private theorem extension_identity (ht : G.CliqueFree 3) (v : V) (c d : V → Bool)
    (agree : ∀ x ∈ (G.neighborFinset v)ᶜ, c x = d x) :
    let U := G.neighborFinset v
    let R := Uᶜ.erase v
    loss G c = rect (monoGraph G d) R R + 2*∑ x ∈ U, sideCost G v d x (c x) := by
  classical
  intro U R
  have residual : rect (monoGraph G c) R R = rect (monoGraph G d) R R := by
    apply sum_congr rfl; intro x hx; apply sum_congr rfl; intro y hy
    by_cases h : G.Adj x y ∧ d x = d y <;>
      simp [arc,monoGraph,agree x (mem_erase.mp hx).2,agree y (mem_erase.mp hy).2,h]
  have across : rect (monoGraph G c) U Uᶜ = ∑ x ∈ U, sideCost G v d x (c x) := by
    apply sum_congr rfl; intro x _
    calc
      _ = ∑ y ∈ Uᶜ, if G.Adj x y ∧ c x = d y then 1 else 0 := by
        apply sum_congr rfl; intro y hy; simp only [arc,monoGraph,agree y hy]
      _ = _ := by simp only [sideCost,sum_boole,Nat.cast_id,U]
  have e := root_loss G ht v c
  change loss G c = rect (monoGraph G c) R R + 2*rect (monoGraph G c) U Uᶜ at e
  rwa [residual,across] at e

theorem best_extension (ht : G.CliqueFree 3) (v : V) (d : V → Bool) :
    (∃ c, (∀ x ∈ (G.neighborFinset v)ᶜ, c x = d x) ∧ loss G c = extensionCost G v d) ∧
    (∀ c, (∀ x ∈ (G.neighborFinset v)ᶜ, c x = d x) → extensionCost G v d ≤ loss G c) := by
  classical
  let U := G.neighborFinset v
  constructor
  · let c := fun x => if x ∈ U then decide (sideCost G v d x true ≤ sideCost G v d x false) else d x
    have agree (x) (hx : x ∈ Uᶜ) : c x = d x := by simp [c,mem_compl.mp hx]
    refine ⟨c,agree,?_⟩
    rw [extension_identity G ht v c d agree]
    unfold extensionCost
    congr 2
    apply sum_congr rfl; intro x hx
    change x ∈ U at hx
    by_cases h : sideCost G v d x true ≤ sideCost G v d x false
    · simp [c,hx,h]
    · simp [c,hx,h,min_eq_left (le_of_not_ge h)]
  · intro c agree
    rw [extension_identity G ht v c d agree]
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul_left
    apply sum_le_sum; intro x _
    cases c x <;> simp

private noncomputable def splitTerm (P Q : Finset V) (b : Bool) (x : V) :=
  min ((if b then 0 else 1) + (G.neighborFinset x ∩ P).card)
      ((if b then 1 else 0) + (G.neighborFinset x ∩ Q).card)

private theorem split_extension (ht : G.CliqueFree 3) (v : V) (P Q : Finset V)
    (parts : P ∪ Q = (G.neighborFinset v)ᶜ.erase v) (dis : Disjoint P Q) (b : Bool) :
    ∃ c, loss G c = rect G P P + rect G Q Q +
      2 * ∑ x ∈ G.neighborFinset v, splitTerm G P Q b x := by
  classical
  let U := G.neighborFinset v
  let R := Uᶜ.erase v
  change P ∪ Q = R at parts
  let d (b : Bool) (y : V) := if y=v then b else decide (y ∈ Q)
  have cp (b) (y) (hy : y ∈ P) : d b y = false := by
    have hr : y ∈ R := parts ▸ mem_union_left Q hy
    simp [d,(mem_erase.mp hr).1,disjoint_left.mp dis hy]
  have cq (b) (y) (hy : y ∈ Q) : d b y = true := by
    have hr : y ∈ R := parts ▸ mem_union_right P hy
    simp [d,(mem_erase.mp hr).1,hy]
  have residual : rect (monoGraph G (d b)) R R = rect G P P + rect G Q Q := by
    let M := monoGraph G (d b)
    have same (S : Finset V) (t : Bool) (coloring : ∀ y ∈ S, d b y = t) :
        rect M S S = rect G S S := by
      apply sum_congr rfl; intro x hx
      apply sum_congr rfl; intro y hy
      simp [arc,M,monoGraph,coloring x hx,coloring y hy]
    have cross : rect M P Q = 0 := by
      apply sum_eq_zero; intro x hx
      apply sum_eq_zero; intro y hy
      simp [arc,M,monoGraph,cp b x hx,cq b y hy]
    change rect M R R = _
    rw [← parts,rect_union_square M P Q dis,same P false (cp b),same Q true (cq b),cross]
    omega
  let n (S : Finset V) (x : V) := (G.neighborFinset x ∩ S).card
  have row (x) (hx : x ∈ U) (b t : Bool) : sideCost G v (d b) x t =
      (if t=b then 1 else 0) + (if t then n Q x else n P x) := by
    let f (y : V) : ℕ := if G.Adj x y ∧ t = d b y then 1 else 0
    have grouped (S : Finset V) (k : Bool) (h : ∀ y ∈ S, d b y = k) :
        ∑ y ∈ S, f y = if t=k then n S x else 0 := by
      by_cases eq : t=k
      · rw [if_pos eq,show n S x = ∑ y ∈ S, arc G x y from (arc_on G x S).symm]
        apply sum_congr rfl; intro y hy; simp [f,arc,h y hy,eq]
      · rw [if_neg eq]; apply sum_eq_zero; intro y hy; simp [f,h y hy,eq]
    have sumP := grouped P false (cp b)
    have sumQ := grouped Q true (cq b)
    have xv := ((G.mem_neighborFinset v x).mp hx).symm
    have vr : v ∉ R := notMem_erase _ _
    have eq : insert v R = Uᶜ := insert_erase (by simp [U])
    calc
      _ = ∑ y ∈ Uᶜ, f y := by simp only [sideCost,U,f,sum_boole,Nat.cast_id]
      _ = _ := by
        rw [← eq,sum_insert vr,← parts,sum_union dis,sumP,sumQ]
        cases t <;> cases b <;> simp [f,d,xv]
  obtain ⟨c,_,eq⟩ := (best_extension G ht v (d b)).1
  refine ⟨c,eq.trans ?_⟩
  change rect (monoGraph G (d b)) R R + 2 * ∑ x ∈ U, min (sideCost G v (d b) x false) (sideCost G v (d b) x true) = _
  rw [residual]
  congr 2
  apply sum_congr rfl; intro x hx
  rw [row x hx b false,row x hx b true]
  cases b <;> rfl

def modelLoss {n : ℕ} (adj : Fin n → Fin n → Bool) (P : Finset (Fin n)) : ℕ :=
  let square (S : Finset (Fin n)) := ∑ i ∈ S, ∑ j ∈ S, (adj i j).toNat
  square P + square Pᶜ

def attachmentCost {n : ℕ} (A P : Finset (Fin n)) : ℕ :=
  min (A ∩ P).card (1 + (A ∩ Pᶜ).card)

theorem cut_family_certificate (ht : G.CliqueFree 3) (v : V) {n t : ℕ} (e : Fin n ↪ V)
    (range_eq : univ.map e = (G.neighborFinset v)ᶜ.erase v)
    (adj : Fin n → Fin n → Bool)
    (model : ∀ i j, adj i j = true ↔ G.Adj (e i) (e j))
    (cuts : Fin t → Finset (Fin n)) (k b : ℕ)
    (bound : ∀ A : Finset (Fin n), (∀ i ∈ A, ∀ j ∈ A, adj i j = false) →
      (∑ j, attachmentCost A (cuts j)) ≤ k)
    (combined : (∑ j, modelLoss adj (cuts j)) + 2*(G.degree v*k) < t*(2*(b+1))) :
    ∃ c, loss G c ≤ 2*b := by
  classical
  let U := G.neighborFinset v
  let A (x : V) := univ.filter (fun i => G.Adj x (e i))
  have attach (x : V) (S : Finset (Fin n)) :
      G.neighborFinset x ∩ S.map e = ((A x) ∩ S).map e := by
    ext y
    constructor
    · rintro h
      obtain ⟨i,hi,rfl⟩ := mem_map.mp (mem_inter.mp h).2
      exact mem_map.mpr ⟨i,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(G.mem_neighborFinset x _).mp
        (mem_inter.mp h).1⟩,hi⟩,rfl⟩
    · rintro h
      obtain ⟨i,hi,rfl⟩ := mem_map.mp h
      exact mem_inter.mpr ⟨(G.mem_neighborFinset x _).mpr (mem_filter.mp (mem_inter.mp hi).1).2,
        mem_map.mpr ⟨_,(mem_inter.mp hi).2,rfl⟩⟩
  have unit (i j : Fin n) : arc G (e i) (e j) = (adj i j).toNat := by
    cases h : adj i j
    · simp [arc,show ¬ G.Adj (e i) (e j) from fun a => by simpa [h] using (model i j).mpr a]
    · simp [arc,(model i j).mp h]
  have square (S : Finset (Fin n)) :
      rect G (S.map e) (S.map e) = ∑ i ∈ S, ∑ j ∈ S, (adj i j).toNat := by
    unfold rect; simp_rw [sum_map,unit]
  have extend (S : Finset (Fin n)) :
      ∃ c, loss G c = modelLoss adj S + 2 * ∑ x ∈ U, attachmentCost (A x) S := by
    have parts : S.map e ∪ Sᶜ.map e = (G.neighborFinset v)ᶜ.erase v := by
      rw [← map_union,union_compl,range_eq]
    have dis : Disjoint (S.map e) (Sᶜ.map e) := by
      exact (disjoint_map e).mpr disjoint_compl_right
    obtain ⟨c,hc⟩ := split_extension G ht v _ _ parts dis true
    refine ⟨c,?_⟩
    simp only [square,splitTerm,if_true,zero_add,attach,card_map] at hc
    exact hc
  have ind (x : V) (i : Fin n) (hi : i ∈ A x) (j : Fin n) (hj : j ∈ A x) :
      adj i j = false := by
    cases h : adj i j
    · rfl
    · exact False.elim (ht _ (SimpleGraph.is3Clique_triple_iff.mpr
        ⟨(mem_filter.mp hi).2,(mem_filter.mp hj).2,(model i j).mp h⟩))
  choose c hc using fun j => extend (cuts j)
  have cap := sum_le_sum (s := U) fun x _ => bound (A x) (ind x)
  rw [sum_comm] at cap
  simp only [sum_const,Nat.nsmul_eq_mul,U,G.card_neighborFinset_eq_degree] at cap
  by_contra! bad
  have lower (j : Fin t) : 2*(b+1) ≤ loss G (c j) := by
    have := bad (c j)
    have := loss_twice G (c j)
    omega
  have total := sum_le_sum (s := (univ : Finset (Fin t))) fun j _ => lower j
  simp only [hc,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,sum_add_distrib,← mul_sum] at total
  dsimp only [U] at total
  omega

private def checkCharge {n : ℕ} (cost : Finset (Fin n) → ℕ) (k : ℕ) (S : Finset (Fin n)) :
    List (Fin n × Fin n) → Bool
  | [] => decide (cost S ≤ k)
  | e :: es =>
    if cost S ≤ k then true
    else if e.1 ∈ S ∧ e.2 ∈ S then
      checkCharge cost k (S.erase e.1) es && checkCharge cost k (S.erase e.2) es
    else checkCharge cost k S es

private theorem checked_charge {n : ℕ} (cost : Finset (Fin n) → ℕ) (k : ℕ)
    (mono : ∀ {A S}, A ⊆ S → cost A ≤ cost S) (A S : Finset (Fin n))
    (es : List (Fin n × Fin n)) (sub : A ⊆ S)
    (ind : ∀ e ∈ es, e.1 ∈ A → e.2 ∉ A) (ok : checkCharge cost k S es = true) :
    cost A ≤ k := by
  induction es generalizing S with
  | nil =>
    exact (mono sub).trans (of_decide_eq_true ok)
  | cons e es ih =>
    have rest : ∀ z ∈ es, z.1 ∈ A → z.2 ∉ A := fun z hz => ind z (List.mem_cons_of_mem _ hz)
    by_cases cap : cost S ≤ k
    · exact (mono sub).trans cap
    by_cases present : e.1 ∈ S ∧ e.2 ∈ S
    · simp only [checkCharge,if_neg cap,if_pos present,Bool.and_eq_true] at ok
      by_cases used : e.1 ∈ A
      · exact ih _ (subset_erase.mpr ⟨sub,ind _ (List.mem_cons_self) used⟩) rest ok.2
      · exact ih _ (subset_erase.mpr ⟨sub,used⟩) rest ok.1
    · simp only [checkCharge,if_neg cap,if_neg present] at ok
      exact ih S sub rest ok

private def presentPairs {n : ℕ} (adj : Fin n → Fin n → Bool) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter fun j => decide (i < j) && adj i j).map fun j => (i,j)

private def familyCharge {n t : ℕ} (cuts : Fin t → Finset (Fin n)) (S : Finset (Fin n)) :=
  ∑ j, attachmentCost S (cuts j)

private theorem familyCharge_mono {n t : ℕ} (cuts : Fin t → Finset (Fin n)) {A S : Finset (Fin n)}
    (sub : A ⊆ S) : familyCharge cuts A ≤ familyCharge cuts S := by
  apply sum_le_sum
  intro i _
  apply min_le_min
  · exact card_le_card (inter_subset_inter_right sub)
  · exact Nat.add_le_add_left (card_le_card (inter_subset_inter_right sub)) _

/-- Internal losses count both orientations. The charge is the worst
total cost, over all cuts, of attaching one neighbor of the root. -/
def CutCertificate {n t : ℕ} (adj : Fin n → Fin n → Bool)
    (cuts : Fin t → Finset (Fin n)) (charge degree budget : ℕ) : Prop :=
  checkCharge (familyCharge cuts) charge univ (presentPairs adj) = true ∧
    (∑ j, modelLoss adj (cuts j)) + 2*(degree*charge) < t*(2*(budget+1))

instance {n t : ℕ} (adj : Fin n → Fin n → Bool)
    (cuts : Fin t → Finset (Fin n)) (charge degree budget : ℕ) :
    Decidable (CutCertificate adj cuts charge degree budget) := by
  unfold CutCertificate
  infer_instance

/-- A cut family checked on a spanning subgraph also bounds attachments in
the larger graph. Only its internal losses must be recalculated. -/
theorem cut_of_subcertificate (ht : G.CliqueFree 3) (v : V) {n t : ℕ}
    (base adj : Fin n → Fin n → Bool) (cuts : Fin t → Finset (Fin n)) (charge degree baseBudget budget : ℕ)
    (dv : G.degree v = degree) (ok : CutCertificate base cuts charge degree baseBudget)
    (sub : ∀ i j, base i j = true → adj i j = true)
    (cost : (∑ j, modelLoss adj (cuts j)) + 2*(degree*charge) < t*(2*(budget+1))) :
    let R := (G.neighborFinset v)ᶜ.erase v
    ∀ f : Fin n ≃ R, (∀ i j, adj i j = true ↔ G.Adj (f i).val (f j).val) →
      ∃ c, loss G c ≤ 2*budget := by
  classical
  intro R f model
  let e := f.toEmbedding.trans (Function.Embedding.subtype (· ∈ R))
  have cover : univ.map e = R := by
    ext y
    constructor
    · intro hy
      obtain ⟨i,_,rfl⟩ := mem_map.mp hy
      exact (f i).property
    · intro hy
      obtain ⟨i,hi⟩ := f.surjective ⟨y,hy⟩
      exact mem_map.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩
  apply cut_family_certificate G ht v e cover adj model cuts charge budget
  · intro A ind
    apply checked_charge _ _ (fun sub => familyCharge_mono cuts sub) A univ
      (presentPairs base) (subset_univ _) _ ok.1
    intro pair member hi hj
    obtain ⟨i,_,row⟩ := List.mem_flatMap.mp member
    obtain ⟨j,incl,rfl⟩ := List.mem_map.mp row
    have yes := (List.mem_filter.mp incl).2
    simp only [Bool.and_eq_true] at yes
    exact Bool.noConfusion ((sub i j yes.2).symm.trans (ind i hi j hj))
  · rw [dv]
    exact cost

theorem cut_of_certificate (ht : G.CliqueFree 3) (v : V) {n t : ℕ}
    (adj : Fin n → Fin n → Bool) (cuts : Fin t → Finset (Fin n)) (charge degree budget : ℕ)
    (dv : G.degree v = degree) (ok : CutCertificate adj cuts charge degree budget) :
    let R := (G.neighborFinset v)ᶜ.erase v
    ∀ f : Fin n ≃ R, (∀ i j, adj i j = true ↔ G.Adj (f i).val (f j).val) →
      ∃ c, loss G c ≤ 2*budget :=
  cut_of_subcertificate G ht v adj adj cuts charge degree budget budget dv ok
    (fun _ _ h => h) ok.2

#print axioms cut_of_subcertificate
#print axioms cut_of_certificate
end TriangleFreeNeighborhoodCut
