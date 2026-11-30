import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset
open scoped Classical

namespace NeighborhoodCuts

variable {V I : Type*} [Fintype V] [Fintype I]

/-- Number of ordered monochromatic adjacent pairs, as in the 22-vertex target. -/
noncomputable def loss (G : SimpleGraph V) (c : V → Bool) : ℕ :=
  ∑ x, ∑ y, if G.Adj x y ∧ c x = c y then 1 else 0

private abbrev Counts := ℕ × ℕ

private noncomputable def entry (H : SimpleGraph I) (i j : I) (a b : Counts) : ℕ :=
  if H.Adj i j then a.1*b.1 + a.2*b.2 else 0

private noncomputable def cost (H : SimpleGraph I) (p : I → Counts) : ℕ :=
  ∑ i, ∑ j, entry H i j (p i) (p j)

private def paint (w : ℕ) (b : Bool) : Counts := if b then (w,0) else (0,w)

private noncomputable def grouped (f : V → I) (v : V → Counts) (i : I) : Counts :=
  ∑ x ∈ univ.filter (fun x => f x = i), v x

private theorem group_sum (f : V → I) (v : V → Counts) (F : I → Counts → ℕ)
    (hz : ∀ i, F i 0 = 0) (ha : ∀ i a b, F i (a+b) = F i a + F i b) :
    ∑ i, F i (grouped f v i) = ∑ x, F (f x) (v x) := by
  classical
  rw [← sum_fiberwise univ f (fun x => F (f x) (v x))]
  apply sum_congr rfl
  intro i _
  let g : Counts →+ ℕ := ⟨⟨F i,hz i⟩,ha i⟩
  change g (∑ x ∈ _, v x) = _
  rw [map_sum]
  apply sum_congr rfl
  intro x hx
  rw [(mem_filter.mp hx).2]
  rfl

private theorem grouped_cost (G : SimpleGraph V) (H : SimpleGraph I) (f : V → I)
    (h : ∀ x y, G.Adj x y ↔ H.Adj (f x) (f y)) (c : V → Bool) :
    cost H (grouped f (fun x => paint 1 (c x))) = loss G c := by
  classical
  let v := fun x => paint 1 (c x)
  have right (i : I) (a : Counts) :
      (∑ j, entry H i j a (grouped f v j)) = ∑ y, entry H i (f y) a (v y) := by
    apply group_sum
    · intro j; simp [entry]
    · intro j b e; by_cases hij : H.Adj i j <;> simp [entry,hij,Nat.mul_add]; omega
  have left (j : I) (b : Counts) :
      (∑ i, entry H i j (grouped f v i) b) = ∑ x, entry H (f x) j (v x) b := by
    apply group_sum f v (fun i a => entry H i j a b)
    · intro i; simp [entry]
    · intro i a e; by_cases hij : H.Adj i j <;> simp [entry,hij,Nat.add_mul]; omega
  change (∑ i, ∑ j, entry H i j (grouped f v i) (grouped f v j)) = _
  simp_rw [right]
  rw [sum_comm]
  simp_rw [left]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  by_cases adj : G.Adj x y <;> cases hx : c x <;> cases hy : c y <;>
    simp [entry,v,paint,hx,hy,adj,← h]

private def mass (v : Counts) : ℕ := v.1+v.2

private noncomputable def mergeClass (p : I → Counts) (k : I) (b : Bool) : I → Counts :=
  Function.update p k (paint (mass (p k)) b)

/-- The cost before consolidation is the weighted average of the two
possible monochromatic costs. Irreflexivity removes the quadratic term. -/
private theorem balance (H : SimpleGraph I) (p : I → Counts) (k : I) :
    mass (p k) * cost H p =
      (p k).1 * cost H (mergeClass p k true) + (p k).2 * cost H (mergeClass p k false) := by
  classical
  unfold cost
  simp only [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases adj : H.Adj i j
  · by_cases hi : i = k <;> by_cases hj : j = k
    · subst i; subst j; exact (H.loopless.irrefl _ adj).elim
    all_goals (try subst i); (try subst j)
    all_goals simp_all [entry,mergeClass,paint,mass,Function.update_of_ne]; ring
  · simp [entry,adj]

private theorem choose_merge (H : SimpleGraph I) (p : I → Counts) (k : I) :
    ∃ b, cost H (mergeClass p k b) ≤ cost H p := by
  classical
  by_cases hz : mass (p k) = 0
  · have h1 : (p k).1 = 0 := by unfold mass at hz; omega
    have h2 : (p k).2 = 0 := by unfold mass at hz; omega
    have he : mergeClass p k false = p := by
      funext i
      by_cases hi : i = k
      · subst i; simp [mergeClass,paint,hz,Prod.ext_iff,h1,h2]
      · simp [mergeClass,Function.update_of_ne hi]
    exact ⟨false,by rw [he]⟩
  by_contra! worse
  have h1 := Nat.mul_le_mul_left (p k).1 (Nat.succ_le_of_lt (worse true))
  have h2 := Nat.mul_le_mul_left (p k).2 (Nat.succ_le_of_lt (worse false))
  have he := balance H p k
  simp only [mass,Nat.add_mul,Nat.mul_succ] at h1 h2 he hz
  omega

private theorem round_set (H : SimpleGraph I) (p : I → Counts) (S : Finset I) :
    ∃ c : I → Bool, cost H (fun i => if i ∈ S then paint (mass (p i)) (c i) else p i) ≤
      cost H p := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => false,by simp⟩
  | @insert k S hk ih =>
    obtain ⟨c,hc⟩ := ih
    let q := fun i => if i ∈ S then paint (mass (p i)) (c i) else p i
    obtain ⟨b,hb⟩ := choose_merge H q k
    refine ⟨Function.update c k b,?_⟩
    have eq : (fun i => if i ∈ insert k S then paint (mass (p i)) (Function.update c k b i)
        else p i) = mergeClass q k b := by
      funext i
      by_cases hi : i = k
      · subst i; simp [mergeClass,q,hk]
      · simp [mergeClass,q,hi]
    rw [eq]
    exact hb.trans hc

/-- Number of vertices represented by a quotient vertex. -/
noncomputable def weight (f : V → I) (i : I) : ℕ := (univ.filter (fun x => f x = i)).card

/-- Doubled monochromatic edge weight; each undirected edge occurs twice. -/
noncomputable def weightedLoss (H : SimpleGraph I) (w : I → ℕ) (c : I → Bool) : ℕ :=
  ∑ i, ∑ j, if H.Adj i j ∧ c i = c j then w i * w j else 0

private theorem paint_cost (H : SimpleGraph I) (w : I → ℕ) (c : I → Bool) :
    cost H (fun i => paint (w i) (c i)) = weightedLoss H w c := by
  classical
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  by_cases h : H.Adj i j <;> cases hi : c i <;> cases hj : c j <;> simp [entry,paint,h,hi,hj]

omit [Fintype I] in
private theorem mass_grouped (f : V → I) (c : V → Bool) (i : I) :
    mass (grouped f (fun x => paint 1 (c x)) i) = weight f i := by
  classical
  let m : Counts →+ ℕ := ⟨⟨mass,rfl⟩,by rintro ⟨r,b⟩ ⟨s,t⟩; change r + s + (b + t) = r + b + (s + t); omega⟩
  change m (∑ x ∈ _, paint 1 (c x)) = _
  rw [map_sum]
  have one (x : V) : m (paint 1 (c x)) = 1 := by cases h : c x <;> rfl
  simp [one,weight]

/-- A coloring pulled back from the quotient has exactly its weighted cost. -/
theorem lift_loss (G : SimpleGraph V) (H : SimpleGraph I) (f : V → I)
    (h : ∀ x y, G.Adj x y ↔ H.Adj (f x) (f y)) (c : I → Bool) :
    loss G (c ∘ f) = weightedLoss H (weight f) c := by
  classical
  rw [← grouped_cost G H f h,← paint_cost]
  congr 1
  funext i
  unfold grouped
  have he := sum_congr (s₁ := univ.filter (fun x => f x = i)) rfl
    (fun x hx => congrArg (fun j => paint 1 (c j)) (mem_filter.mp hx).2)
  change (∑ x ∈ _, paint 1 (c (f x))) = _
  rw [he]
  cases b : c i <;> simp [paint,weight]

/-- Every coloring, including one that splits a neighborhood class, can
be replaced by a quotient coloring of no greater loss. -/
theorem round_loss (G : SimpleGraph V) (H : SimpleGraph I) (f : V → I)
    (h : ∀ x y, G.Adj x y ↔ H.Adj (f x) (f y)) (c : V → Bool) :
    ∃ d : I → Bool, weightedLoss H (weight f) d ≤ loss G c := by
  classical
  obtain ⟨d,hd⟩ := round_set H (grouped f (fun x => paint 1 (c x))) univ
  refine ⟨d,?_⟩
  simpa only [mem_univ,if_true,mass_grouped,paint_cost,grouped_cost G H f h] using hd

/-- The distinct open neighborhoods, represented as finite sets of vertices. -/
noncomputable abbrev Class (G : SimpleGraph V) :=
  ↥(univ.image (fun x : V => G.neighborFinset x))

noncomputable def label (G : SimpleGraph V) (x : V) : Class G :=
  ⟨G.neighborFinset x, mem_image.mpr ⟨x,mem_univ _,rfl⟩⟩

theorem label_surjective (G : SimpleGraph V) : Function.Surjective (label G) := by
  rintro ⟨S,hS⟩
  obtain ⟨x,_,hx⟩ := mem_image.mp hS
  exact ⟨x,Subtype.ext hx⟩

private noncomputable def rep (G : SimpleGraph V) (i : Class G) : V :=
  (label_surjective G i).choose

noncomputable def quotient (G : SimpleGraph V) : SimpleGraph (Class G) :=
  G.comap (rep G)

theorem quotient_adj (G : SimpleGraph V) (x y : V) :
    G.Adj x y ↔ (quotient G).Adj (label G x) (label G y) := by
  classical
  have eqN (a : V) : G.neighborFinset (rep G (label G a)) = G.neighborFinset a :=
    congrArg Subtype.val (label_surjective G (label G a)).choose_spec
  have first (a b : V) : G.Adj (rep G (label G a)) b ↔ G.Adj a b := by
    simp only [← SimpleGraph.mem_neighborFinset,eqN]
  change G.Adj x y ↔ G.Adj (rep G (label G x)) (rep G (label G y))
  calc
    G.Adj x y ↔ G.Adj y x := G.adj_comm ..
    _ ↔ G.Adj (rep G (label G y)) x := (first y x).symm
    _ ↔ G.Adj x (rep G (label G y)) := G.adj_comm ..
    _ ↔ _ := (first x _).symm

/-- Exact transfer of every monochromatic-edge budget to the neighborhood quotient. -/
theorem neighborhood_threshold (G : SimpleGraph V) (L : ℕ) :
    (∃ c, loss G c ≤ L) ↔ ∃ d, weightedLoss (quotient G) (weight (label G)) d ≤ L := by
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨d,hd⟩ := round_loss G _ (label G) (quotient_adj G) c
    exact ⟨d,hd.trans hc⟩
  · rintro ⟨d,hd⟩
    exact ⟨d ∘ label G,(lift_loss G _ (label G) (quotient_adj G) d).le.trans hd⟩

theorem excess_eq (f : V → I) (hf : Function.Surjective f) :
    (∑ i, (weight f i - 1)) + Fintype.card I = Fintype.card V := by
  classical
  have pos (i : I) : 1 ≤ weight f i := by
    obtain ⟨x,hx⟩ := hf i
    exact Finset.card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  calc
    _ = ∑ i, ((weight f i - 1) + 1) := by simp [sum_add_distrib]
    _ = ∑ i, weight f i := sum_congr rfl fun i _ => Nat.sub_add_cancel (pos i)
    _ = Fintype.card V := by
      simpa [weight] using (sum_fiberwise univ f (fun _ => (1 : ℕ)))

theorem singleton_count (f : V → I) (hf : Function.Surjective f) :
    2 * Fintype.card I ≤ Fintype.card V + (univ.filter (fun i => weight f i = 1)).card := by
  classical
  have hex := excess_eq f hf
  have split := univ.card_filter_add_card_filter_not (fun i => weight f i = 1)
  rw [card_univ] at split
  have multi : (univ.filter (fun i => ¬ weight f i = 1)).card ≤ ∑ i, (weight f i - 1) := by
    have he : (∑ i, if ¬ weight f i = 1 then (1 : ℕ) else 0) =
        (univ.filter (fun i => ¬ weight f i = 1)).card := by
      simpa only [Nat.cast_id] using (sum_boole (R := ℕ) (fun i => ¬ weight f i = 1) univ)
    rw [← he]
    apply sum_le_sum
    intro i _
    obtain ⟨x,hx⟩ := hf i
    have pos : 0 < weight f i := Finset.card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
    split <;> omega
  omega

private theorem class_card (G : SimpleGraph V) :
    Fintype.card (Class G) = (univ.image (fun x : V => G.neighborFinset x)).card :=
  Fintype.card_coe _

/-- At order 22, fourteen distinct neighborhoods force at least six
singleton classes. The budget of seventeen deleted edges is thirty-four ordered pairs. -/
theorem order22 (G : SimpleGraph V) (hn : Fintype.card V = 22)
    (h : 14 ≤ (univ.image (fun x : V => G.neighborFinset x)).card) :
    ((∃ c, loss G c ≤ 34) ↔ ∃ d, weightedLoss (quotient G) (weight (label G)) d ≤ 34) ∧
      (∑ i : Class G, (weight (label G) i - 1)) ≤ 8 ∧
      6 ≤ (univ.filter (fun i : Class G => weight (label G) i = 1)).card := by
  refine ⟨neighborhood_threshold G 34,?_⟩
  have ex := excess_eq (label G) (label_surjective G)
  have sg := singleton_count (label G) (label_surjective G)
  have hk := (class_card G).ge.trans' h
  omega

end NeighborhoodCuts

#print axioms NeighborhoodCuts.lift_loss
#print axioms NeighborhoodCuts.round_loss
#print axioms NeighborhoodCuts.neighborhood_threshold
#print axioms NeighborhoodCuts.order22
