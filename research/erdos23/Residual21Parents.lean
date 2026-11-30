import Residual21DeletionData

/-! The 10-vertex parents of a minimum-degree deletion at 21 edges. A parent
has 18 to 21 edges. The larger family up to 22 edges is also certified. -/
namespace Erdos23Puncture21
open Finset Erdos23Residual22 Erdos23Residual22Census SimpleGraph
open scoped Classical

def parentAdj (t : Fin 424) (i j : Fin 10) : Bool :=
  bitAdj (packedGraphValue parentGraphBits t / 32) i j

private theorem label_eq (u : Fin 11) (i : Fin 10) :
    (u.succAbove i).val = skipLabel u i := by
  by_cases h : i.castSucc < u
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    exact (if_pos (show i.val < u.val from h)).symm
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)]
    exact (if_neg (show ¬ i.val < u.val from h)).symm

/-- A dense deletion comes with a permutation preserving adjacency in both directions. -/
theorem deletion_relabel (k : Fin 698) (u : Fin 11)
    (dense : 36 ≤ arcCount (packedGraphValue childGraphBits k / 32) u) :
    ∃ (t : Fin 424) (p : Fin 10 ≃ Fin 10), ∀ i j,
      childAdj k (u.succAbove i) (u.succAbove j) = parentAdj t (p i) (p j) := by
  let r := record k u
  have ok := checked_hole k u
  have ne : r ≠ 0 := by
    intro eq
    have e : record k u = 0 := eq
    simp [checkHole,e] at ok
    omega
  have table : rowMatches (packedGraphValue childGraphBits k / 32) u r = true := by
    change (if r=0 then _ else _) = true at ok
    rwa [if_neg ne] at ok
  obtain ⟨tBound,rows⟩ := Bool.and_eq_true_iff.mp table
  let t : Fin 424 := ⟨r%512-1,of_decide_eq_true tBound⟩
  have row (i : Fin 10) := Bool.and_eq_true_iff.mp (run_get rows i.isLt)
  let v (i : Fin 10) : Fin 10 := ⟨vertex r i,of_decide_eq_true (row i).1⟩
  have below (i j : Fin 10) (lt : j.val < i.val) :
      vertex r i ≠ vertex r j ∧ childAdj k (u.succAbove i) (u.succAbove j) = parentAdj t (v i) (v j) := by
    have pair := of_decide_eq_true (run_get (row i).2 lt)
    simpa only [childAdj,parentAdj,label_eq,v,t] using pair
  have both (i j : Fin 10) : (v i = v j → i=j) ∧
      childAdj k (u.succAbove i) (u.succAbove j) = parentAdj t (v i) (v j) := by
    rcases lt_trichotomy i.val j.val with lt | eq | gt
    · obtain ⟨different,rel⟩ := below j i lt
      exact ⟨fun h => (different (congrArg Fin.val h.symm)).elim,
        (bitAdj_swap _ _ _).trans (rel.trans (bitAdj_swap _ _ _))⟩
    · obtain rfl := Fin.ext eq
      exact ⟨fun _ => rfl,by simp [childAdj,parentAdj,bitAdj]⟩
    · obtain ⟨different,rel⟩ := below i j gt
      exact ⟨fun h => (different (congrArg Fin.val h)).elim,rel⟩
  have inj : Function.Injective v := fun i j h => (both i j).1 h
  exact ⟨t,Equiv.ofBijective v ⟨inj,Finite.surjective_of_injective inj⟩,fun i j => (both i j).2⟩

private theorem count_arcs {V : Type*} [Fintype V] {n : Nat} (G : SimpleGraph V)
    (e : Fin n ≃ V) (a : Fin n → Fin n → Bool)
    (rel : ∀ i j, a i j = true ↔ G.Adj (e i) (e j)) :
    (∑ i, ∑ j, (a i j).toNat) = 2 * G.edgeFinset.card := by
  classical
  have pt (i j) : (a i j).toNat = if G.Adj (e i) (e j) then 1 else 0 := by
    cases h : a i j
    · simp [show ¬ G.Adj (e i) (e j) by simpa [h] using rel i j]
    · simp [(rel i j).mp h]
  have row (i : Fin n) : (∑ j : Fin n, (a i j).toNat) = G.degree (e i) := by
    simp_rw [pt]
    rw [e.sum_comp (fun y => if G.Adj (e i) y then (1:Nat) else 0),sum_boole]
    have neighbors : (univ.filter (fun y => G.Adj (e i) y)) = G.neighborFinset (e i) := by ext y; simp
    simp only [neighbors,G.card_neighborFinset_eq_degree,Nat.cast_id]
  simp_rw [row]
  exact (e.sum_comp (fun x => G.degree x)).trans G.sum_degrees_eq_twice_card_edges

/-- The six unused labels of the original parent table have more than 22 edges. -/
def parentIndex (i : Fin 418) : Fin 424 :=
  ⟨if i.val<407 then i.val else i.val+3,by split <;> omega⟩

private theorem compact {t : Fin 424} (small : (∑ i, ∑ j, (parentAdj t i j).toNat) ≤ 44) :
    ∃ i : Fin 418, parentIndex i = t := by
  by_cases early : t.val<407
  · exact ⟨⟨t.val,by omega⟩,Fin.ext (if_pos early)⟩
  by_cases mid : 410 ≤ t.val ∧ t.val ≤ 420
  · refine ⟨⟨t.val-3,by omega⟩,Fin.ext ?_⟩
    change (if t.val-3<407 then t.val-3 else (t.val-3)+3) = t.val
    split <;> omega
  have omitted : t=407 ∨ t=408 ∨ t=409 ∨ t=421 ∨ t=422 ∨ t=423 := by
    simp only [Fin.ext_iff]
    omega
  rcases omitted with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exfalso; revert small; decide +kernel

/-- Every ten-vertex triangle-free graph with 18 to 22 edges is isomorphic to one
of the 418 parent labels. The index and equivalence are available for reinsertion. -/
theorem parent_classification {V : Type*} [Fintype V] (G : SimpleGraph V)
    (order : Fintype.card V = 10) (tri : G.CliqueFree 3)
    (lo : 18 ≤ G.edgeFinset.card) (hi : G.edgeFinset.card ≤ 22) :
    ∃ (i : Fin 418) (e : Fin 10 ≃ V), ∀ x y,
      parentAdj (parentIndex i) x y = true ↔ G.Adj (e x) (e y) := by
  classical
  obtain ⟨k,f,adj⟩ := Erdos23ResidualCompletion.parent_embedding G order tri lo hi
  let used := (univ : Finset V).map f
  have ten : used.card = 10 := by simp [used,order]
  have missing : usedᶜ.card = 1 := by rw [card_compl,ten]; decide
  obtain ⟨u,hu⟩ := card_eq_one.mp missing
  have image (a : Fin 11) : a ≠ u ↔ ∃ x, f x = a := by
    have h := Finset.ext_iff.mp hu a
    simp only [mem_compl,mem_singleton] at h
    have h' : a ∈ used ↔ a ≠ u := by simpa only [not_not] using not_congr h
    rw [← h']
    simp only [used,mem_map,mem_univ,true_and]
  choose g hg using fun i : Fin 10 => (image _).mp (Fin.succAbove_ne u i)
  have inj : Function.Injective g := by
    intro a b eq
    exact u.succAbove_right_injective ((hg a).symm.trans ((congrArg f eq).trans (hg b)))
  have onto : Function.Surjective g := by
    intro x
    have ne : f x ≠ u := (image _).mpr ⟨x,rfl⟩
    obtain ⟨i,hi⟩ := Fin.exists_succAbove_eq ne
    exact ⟨i,f.injective ((hg i).trans hi)⟩
  let e := Equiv.ofBijective g ⟨inj,onto⟩
  have model (i j : Fin 10) :
      childAdj k (u.succAbove i) (u.succAbove j) = true ↔ G.Adj (e i) (e j) := by
    change _ ↔ G.Adj (g i) (g j)
    simpa only [hg] using adj (g i) (g j)
  have cnt := count_arcs G e _ model
  have dense : 36 ≤ arcCount (packedGraphValue childGraphBits k / 32) u := by
    simp only [childAdj,label_eq] at cnt
    unfold arcCount
    omega
  obtain ⟨t,p,perm⟩ := deletion_relabel k u dense
  let q := p.symm.trans e
  have rel (i j : Fin 10) : parentAdj t i j = true ↔ G.Adj (q i) (q j) := by
    have eq := perm (p.symm i) (p.symm j)
    rw [p.apply_symm_apply,p.apply_symm_apply] at eq
    rw [← eq]
    exact model _ _
  have small := count_arcs G q _ rel
  obtain ⟨r,eq⟩ := compact (t := t) (by omega)
  exact ⟨r,q,eq ▸ rel⟩


/-- The table stores the undirected edge count in the low five bits. -/
def parentMass (t : Fin 418) := packedGraphValue parentGraphBits (parentIndex t) % 32

private def massBlock (b : Nat) : Bool :=
  run (fun i => let t := Fin.ofNat 418 (4*b+i)
                decide ((∑ x, ∑ y, (parentAdj (parentIndex t) x y).toNat) = 2*parentMass t)) 4

private theorem m0 : massBlock 0 = true := by decide +kernel
private theorem m1 : massBlock 1 = true := by decide +kernel
private theorem m2 : massBlock 2 = true := by decide +kernel
private theorem m3 : massBlock 3 = true := by decide +kernel
private theorem m4 : massBlock 4 = true := by decide +kernel
private theorem m5 : massBlock 5 = true := by decide +kernel
private theorem m6 : massBlock 6 = true := by decide +kernel
private theorem m7 : massBlock 7 = true := by decide +kernel
private theorem m8 : massBlock 8 = true := by decide +kernel
private theorem m9 : massBlock 9 = true := by decide +kernel
private theorem m10 : massBlock 10 = true := by decide +kernel
private theorem m11 : massBlock 11 = true := by decide +kernel
private theorem m12 : massBlock 12 = true := by decide +kernel
private theorem m13 : massBlock 13 = true := by decide +kernel
private theorem m14 : massBlock 14 = true := by decide +kernel
private theorem m15 : massBlock 15 = true := by decide +kernel
private theorem m16 : massBlock 16 = true := by decide +kernel
private theorem m17 : massBlock 17 = true := by decide +kernel
private theorem m18 : massBlock 18 = true := by decide +kernel
private theorem m19 : massBlock 19 = true := by decide +kernel
private theorem m20 : massBlock 20 = true := by decide +kernel
private theorem m21 : massBlock 21 = true := by decide +kernel
private theorem m22 : massBlock 22 = true := by decide +kernel
private theorem m23 : massBlock 23 = true := by decide +kernel
private theorem m24 : massBlock 24 = true := by decide +kernel
private theorem m25 : massBlock 25 = true := by decide +kernel
private theorem m26 : massBlock 26 = true := by decide +kernel
private theorem m27 : massBlock 27 = true := by decide +kernel
private theorem m28 : massBlock 28 = true := by decide +kernel
private theorem m29 : massBlock 29 = true := by decide +kernel
private theorem m30 : massBlock 30 = true := by decide +kernel
private theorem m31 : massBlock 31 = true := by decide +kernel
private theorem m32 : massBlock 32 = true := by decide +kernel
private theorem m33 : massBlock 33 = true := by decide +kernel
private theorem m34 : massBlock 34 = true := by decide +kernel
private theorem m35 : massBlock 35 = true := by decide +kernel
private theorem m36 : massBlock 36 = true := by decide +kernel
private theorem m37 : massBlock 37 = true := by decide +kernel
private theorem m38 : massBlock 38 = true := by decide +kernel
private theorem m39 : massBlock 39 = true := by decide +kernel
private theorem m40 : massBlock 40 = true := by decide +kernel
private theorem m41 : massBlock 41 = true := by decide +kernel
private theorem m42 : massBlock 42 = true := by decide +kernel
private theorem m43 : massBlock 43 = true := by decide +kernel
private theorem m44 : massBlock 44 = true := by decide +kernel
private theorem m45 : massBlock 45 = true := by decide +kernel
private theorem m46 : massBlock 46 = true := by decide +kernel
private theorem m47 : massBlock 47 = true := by decide +kernel
private theorem m48 : massBlock 48 = true := by decide +kernel
private theorem m49 : massBlock 49 = true := by decide +kernel
private theorem m50 : massBlock 50 = true := by decide +kernel
private theorem m51 : massBlock 51 = true := by decide +kernel
private theorem m52 : massBlock 52 = true := by decide +kernel
private theorem m53 : massBlock 53 = true := by decide +kernel
private theorem m54 : massBlock 54 = true := by decide +kernel
private theorem m55 : massBlock 55 = true := by decide +kernel
private theorem m56 : massBlock 56 = true := by decide +kernel
private theorem m57 : massBlock 57 = true := by decide +kernel
private theorem m58 : massBlock 58 = true := by decide +kernel
private theorem m59 : massBlock 59 = true := by decide +kernel
private theorem m60 : massBlock 60 = true := by decide +kernel
private theorem m61 : massBlock 61 = true := by decide +kernel
private theorem m62 : massBlock 62 = true := by decide +kernel
private theorem m63 : massBlock 63 = true := by decide +kernel
private theorem m64 : massBlock 64 = true := by decide +kernel
private theorem m65 : massBlock 65 = true := by decide +kernel
private theorem m66 : massBlock 66 = true := by decide +kernel
private theorem m67 : massBlock 67 = true := by decide +kernel
private theorem m68 : massBlock 68 = true := by decide +kernel
private theorem m69 : massBlock 69 = true := by decide +kernel
private theorem m70 : massBlock 70 = true := by decide +kernel
private theorem m71 : massBlock 71 = true := by decide +kernel
private theorem m72 : massBlock 72 = true := by decide +kernel
private theorem m73 : massBlock 73 = true := by decide +kernel
private theorem m74 : massBlock 74 = true := by decide +kernel
private theorem m75 : massBlock 75 = true := by decide +kernel
private theorem m76 : massBlock 76 = true := by decide +kernel
private theorem m77 : massBlock 77 = true := by decide +kernel
private theorem m78 : massBlock 78 = true := by decide +kernel
private theorem m79 : massBlock 79 = true := by decide +kernel
private theorem m80 : massBlock 80 = true := by decide +kernel
private theorem m81 : massBlock 81 = true := by decide +kernel
private theorem m82 : massBlock 82 = true := by decide +kernel
private theorem m83 : massBlock 83 = true := by decide +kernel
private theorem m84 : massBlock 84 = true := by decide +kernel
private theorem m85 : massBlock 85 = true := by decide +kernel
private theorem m86 : massBlock 86 = true := by decide +kernel
private theorem m87 : massBlock 87 = true := by decide +kernel
private theorem m88 : massBlock 88 = true := by decide +kernel
private theorem m89 : massBlock 89 = true := by decide +kernel
private theorem m90 : massBlock 90 = true := by decide +kernel
private theorem m91 : massBlock 91 = true := by decide +kernel
private theorem m92 : massBlock 92 = true := by decide +kernel
private theorem m93 : massBlock 93 = true := by decide +kernel
private theorem m94 : massBlock 94 = true := by decide +kernel
private theorem m95 : massBlock 95 = true := by decide +kernel
private theorem m96 : massBlock 96 = true := by decide +kernel
private theorem m97 : massBlock 97 = true := by decide +kernel
private theorem m98 : massBlock 98 = true := by decide +kernel
private theorem m99 : massBlock 99 = true := by decide +kernel
private theorem m100 : massBlock 100 = true := by decide +kernel
private theorem m101 : massBlock 101 = true := by decide +kernel
private theorem m102 : massBlock 102 = true := by decide +kernel
private theorem m103 : massBlock 103 = true := by decide +kernel
private theorem m104 : massBlock 104 = true := by decide +kernel
private theorem allMass : run massBlock 105 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨m104,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m103,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m102,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m101,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m100,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m99,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m98,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m97,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m96,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m95,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m94,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m93,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m92,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m91,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m90,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m89,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m88,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m87,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m86,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m85,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m84,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m83,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m82,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m81,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m80,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m79,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m78,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m77,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m76,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m75,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m74,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m73,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m72,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m71,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m70,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m69,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m68,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m67,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m66,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m65,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m64,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m63,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m62,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m61,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m60,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m59,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m58,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m57,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m56,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m55,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m54,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m53,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m52,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m51,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m50,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m49,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m48,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m47,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m46,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m45,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m44,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m43,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m42,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m41,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m40,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m39,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m38,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m37,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m36,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m35,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m34,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m33,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m32,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m31,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m30,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m29,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m28,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m27,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m26,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m25,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m24,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m23,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m22,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m21,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m20,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m19,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m18,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m17,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m16,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m15,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m14,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m13,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m12,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m11,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m10,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m9,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m8,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m7,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m6,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m5,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m4,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m3,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m2,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m1,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨m0,?_⟩
  rfl

set_option maxHeartbeats 1500000 in
theorem parent_mass (t : Fin 418) : (∑ i, ∑ j, (parentAdj (parentIndex t) i j).toNat) = 2 * parentMass t := by
  have block := run_get (i := t.val/4) allMass (by omega)
  have row := run_get (i := t.val%4) block (by omega)
  have eq : 4*(t.val/4)+t.val%4 = t.val := by omega
  change decide ((∑ i, ∑ j, (parentAdj (parentIndex (Fin.ofNat 418 (4*(t.val/4)+t.val%4))) i j).toNat) =
    2 * parentMass (Fin.ofNat 418 (4*(t.val/4)+t.val%4))) = true at row
  rw [eq] at row
  have same : Fin.ofNat 418 t.val = t := Fin.ext (Nat.mod_eq_of_lt t.isLt)
  rw [same] at row
  exact of_decide_eq_true row

noncomputable local instance (priority := 2000) {W : Type*} (K : SimpleGraph W) :
    DecidableRel K.Adj := fun _ _ => Classical.propDecidable _

/-- A minimum-degree deletion from a 21-edge residual keeps an actual parent
model and an equivalence of vertex sets. The stored mass determines the exact
number of neighbors that the deleted vertex must have on reinsertion. -/
theorem minimum_parent {V : Type*} [Fintype V] (G : SimpleGraph V)
    (order : Fintype.card V = 11) (tri : G.CliqueFree 3) (edges : G.edgeFinset.card = 21) :
    ∃ (z : V) (t : Fin 418) (e : Fin 10 ≃ ↥(({z} : Set V)ᶜ : Set V)),
      (∀ x, G.degree z ≤ G.degree x) ∧ G.degree z ≤ 3 ∧ parentMass t + G.degree z = 21 ∧
      ∀ i j, parentAdj (parentIndex t) i j = true ↔ G.Adj (e i).val (e j).val := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨z,least⟩ := G.exists_minimal_degree_vertex
  have small (x : V) : G.degree z ≤ G.degree x := least ▸ G.minDegree_le_degree x
  have avg := sum_le_sum (s := (univ : Finset V)) (fun x _ => small x)
  simp [G.sum_degrees_eq_twice_card_edges,order,edges] at avg
  have deg : G.degree z ≤ 3 := by omega
  let S := ({z} : Set V)ᶜ
  let H := G.induce S
  have orderH : Fintype.card S = 10 := by
    dsimp only [S]
    rw [Fintype.card_compl_set,order,Fintype.card_unique]
  have triH : H.CliqueFree 3 := by
    intro t h
    obtain ⟨a,b,c,ab,ac,bc,_⟩ := is3Clique_iff.mp h
    exact tri _ (is3Clique_triple_iff.mpr
      (show G.Adj a.val b.val ∧ G.Adj a.val c.val ∧ G.Adj b.val c.val from ⟨ab,ac,bc⟩))
  have mass : H.edgeFinset.card = G.edgeFinset.card - G.degree z :=
    (G.card_edgeFinset_induce_compl_singleton z).trans (G.card_edgeFinset_deleteIncidenceSet z)
  obtain ⟨t,e,model⟩ := parent_classification H orderH triH (by omega) (by omega)
  have equal := (parent_mass t).symm.trans (count_arcs H e _ model)
  exact ⟨z,t,e,small,deg,by omega,model⟩

#print axioms parent_mass
#print axioms minimum_parent

#print axioms deletion_relabel
#print axioms parent_classification
end Erdos23Puncture21
