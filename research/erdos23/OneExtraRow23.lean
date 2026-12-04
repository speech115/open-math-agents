import BalancedResidual23

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.OneExtraRow23
open TwentyThreeShores85 (Shores)
open BalancedHoles85 (extra)
open private mask Independent neighbor_independent from AdjacentNine
open private holes from DenseNeighborhoodCut
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Rows through both endpoints of the exceptional missing pair lie in
the union of their opposite-shore non-neighbours. -/
noncomputable abbrev exceptional (X Y : Finset V) (p q : V) :=
  (X.filter fun x => ¬G.Adj x q)∪(Y.filter fun y => ¬G.Adj p y)

/-- Every maximal independent exterior set of size at least four is one
of four sets avoiding z, or z together with the unmarked vertices
of X. This statement does not require the full graph to have fourteen types. -/
theorem classify_sparse (tri : G.CliqueFree 3) {B X Y : Finset V} {z p q : V}
    (L : Shores G B X Y z) (u : 2≤(mask G X z).card) (v : 3≤(mask G Y z).card)
    (px0 : p∈X) (qy0 : q∈Y) (only : extra G X Y z⊆{(p,q)}) (S : Finset V) (sb : S⊆B) (ind : Independent G S)
    (maximal : ∀ I : Finset V,I⊆B → Independent G I → S⊆I → S=I) (size : 4≤S.card) :
    S=X ∨ S=Y ∨ S=mask G X z∪mask G Y z ∨ S=exceptional G X Y p q ∨
    (S=insert z (X\mask G X z) ∧ S.card=4) := by
  classical
  let U := mask G X z
  let W := mask G Y z
  have xb : X⊆B := L.cover ▸ subset_trans subset_union_left subset_union_left
  have yb : Y⊆B := L.cover ▸ subset_trans subset_union_right subset_union_left
  have zb : z∈B := L.cover ▸ mem_union_right _ (mem_singleton_self _)
  have loc {x} (h : x∈S) : (x∈X ∨ x∈Y) ∨ x=z := by
    have m := sb h
    rw [←L.cover,mem_union,mem_union,mem_singleton] at m
    exact m
  have rule {x y} (hx : x∈X) (hy : y∈Y) (ne : ¬G.Adj x y) :
      (x∈U ∧ y∈W) ∨ (x=p ∧ y=q) := by
    rcases BalancedRows85.missing G (z:=z) hx hy ne with h|h
    · exact Or.inl h
    · exact Or.inr (Prod.mk.inj (mem_singleton.mp (only h)))
  have forced {x y} (hx : x∈U) (hy : y∈W) : ¬G.Adj x y :=
    neighbor_independent G tri z x y (mem_inter.mp hx).1 (mem_inter.mp hy).1
  have joinInd {I J : Finset V} (ix : Independent G I) (iy : Independent G J)
      (cross : ∀ x∈I,∀ y∈J,¬G.Adj x y) : Independent G (I∪J) := by
    intro x hx y hy e
    rcases mem_union.mp hx with a|a <;> rcases mem_union.mp hy with b|b
    · exact ix x a y b e
    · exact cross x a y b e
    · exact cross y b x a e.symm
    · exact iy x a y b e
  by_cases zs : z∈S
  · have outside {I : Finset V} {x} (hx : x∈S) : x∉mask G I z :=
      fun h => ind z zs x hx ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1)
    have single (I : Finset V) (ib : I⊆B) (ii : Independent G I)
        (incl : S⊆insert z (I\mask G I z)) : S=insert z (I\mask G I z) := by
      apply maximal _ (insert_subset zb (subset_trans sdiff_subset ib)) _ incl
      intro x hx y hy e
      have off {j} (h : j∈I\mask G I z) : ¬G.Adj z j := fun a =>
        (mem_sdiff.mp h).2 (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr a,(mem_sdiff.mp h).1⟩)
      rcases mem_insert.mp hx with rfl|x' <;> rcases mem_insert.mp hy with rfl|y'
      · exact G.loopless.irrefl _ e
      · exact off y' e
      · exact off x' e.symm
      · exact ii x (mem_sdiff.mp x').1 y (mem_sdiff.mp y').1 e
    by_cases px : (S∩X).Nonempty
    · by_cases qy : (S∩Y).Nonempty
      · obtain ⟨a,ha⟩ := px; obtain ⟨b,hb⟩ := qy
        have endpoints {i j} (i' : i∈S∩X) (j' : j∈S∩Y) : i=p ∧ j=q :=
          (rule (mem_inter.mp i').2 (mem_inter.mp j').2 (ind i (mem_inter.mp i').1 j (mem_inter.mp j').1)).resolve_left
            (fun k => outside (mem_inter.mp i').1 k.1)
        have incl : S⊆{z,p,q} := by
          intro i h
          rcases loc h with ⟨ix|iy⟩|rfl
          · simp [(endpoints (mem_inter.mpr ⟨h,ix⟩) hb).1]
          · simp [(endpoints ha (mem_inter.mpr ⟨h,iy⟩)).2]
          · simp
        have n := card_le_card incl
        have k := card_insert_le z ({p,q} : Finset V)
        have j := card_insert_le p ({q} : Finset V)
        rw [card_singleton] at j
        omega
      · have incl : S⊆insert z (X\U) := by
          intro i h
          rcases loc h with ⟨ix|iy⟩|rfl
          · exact mem_insert_of_mem (mem_sdiff.mpr ⟨ix,outside h⟩)
          · exact (qy ⟨i,mem_inter.mpr ⟨h,iy⟩⟩).elim
          · exact mem_insert_self ..
        have eq := single X xb L.ix incl
        right; right; right; right
        refine ⟨eq,?_⟩
        have zx : z∉X\U := fun h => L.out (mem_union_left _ (mem_sdiff.mp h).1)
        have n := congrArg Finset.card eq
        change 2≤U.card at u
        rw [card_insert_of_notMem zx,card_sdiff_of_subset (show U⊆X from inter_subset_right),L.xs] at n
        omega
    · have incl : S⊆insert z (Y\W) := by
        intro i h
        rcases loc h with ⟨ix|iy⟩|rfl
        · exact (px ⟨i,mem_inter.mpr ⟨h,ix⟩⟩).elim
        · exact mem_insert_of_mem (mem_sdiff.mpr ⟨iy,outside h⟩)
        · exact mem_insert_self ..
      have n := (card_le_card incl).trans (card_insert_le _ _)
      rw [card_sdiff_of_subset (show W⊆Y from inter_subset_right),L.ys] at n
      change S.card≤5-(mask G Y z).card+1 at n
      omega
  · have loc' {x} (h : x∈S) : x∈X ∨ x∈Y := (loc h).resolve_right (fun e => zs (e ▸ h))
    by_cases px : (S∩X).Nonempty
    · by_cases qy : (S∩Y).Nonempty
      · obtain ⟨a,ha⟩ := px; obtain ⟨b,hb⟩ := qy
        by_cases pair : p∈S ∧ q∈S
        · let I := X.filter fun x => ¬G.Adj x q
          let J := Y.filter fun y => ¬G.Adj p y
          have cross {x y} (hx : x∈I) (hy : y∈J) : ¬G.Adj x y := by
            by_cases xp : x=p
            · exact xp ▸ (mem_filter.mp hy).2
            by_cases yq : y=q
            · exact yq ▸ (mem_filter.mp hx).2
            have hu := (rule (mem_filter.mp hx).1 qy0 (mem_filter.mp hx).2).resolve_right (fun h => xp h.1)
            have hw := (rule px0 (mem_filter.mp hy).1 (mem_filter.mp hy).2).resolve_right (fun h => yq h.2)
            exact forced hu.1 hw.2
          right; right; right; left
          apply maximal (I∪J) (union_subset (subset_trans (filter_subset ..) xb) (subset_trans (filter_subset ..) yb))
            (joinInd (fun x hx y hy => L.ix x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
              (fun x hx y hy => L.iy x (mem_filter.mp hx).1 y (mem_filter.mp hy).1) (fun _ hx _ hy => cross hx hy))
          intro x hx
          rcases loc' hx with h|h
          · exact mem_union_left _ (mem_filter.mpr ⟨h,ind x hx q pair.2⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨h,ind p pair.1 x hx⟩)
        · have rect {i j} (im : i∈S∩X) (jm : j∈S∩Y) : i∈U ∧ j∈W :=
            (rule (mem_inter.mp im).2 (mem_inter.mp jm).2 (ind i (mem_inter.mp im).1 j (mem_inter.mp jm).1)).resolve_right
              (fun ⟨h,k⟩ => pair ⟨h ▸ (mem_inter.mp im).1,k ▸ (mem_inter.mp jm).1⟩)
          right; right; left
          apply maximal (U∪W) (union_subset (subset_trans inter_subset_right xb) (subset_trans inter_subset_right yb))
            (fun x hx y hy => neighbor_independent G tri z x y
              ((mem_union.mp hx).elim (fun h => (mem_inter.mp h).1) (fun h => (mem_inter.mp h).1))
              ((mem_union.mp hy).elim (fun h => (mem_inter.mp h).1) (fun h => (mem_inter.mp h).1)))
          intro x hx
          rcases loc' hx with h|h
          · exact mem_union_left _ (rect (mem_inter.mpr ⟨hx,h⟩) hb).1
          · exact mem_union_right _ (rect ha (mem_inter.mpr ⟨hx,h⟩)).2
      · exact Or.inl (maximal X xb L.ix (fun x h => (loc' h).resolve_right (fun j => qy ⟨x,mem_inter.mpr ⟨h,j⟩⟩)))
    · exact Or.inr (Or.inl (maximal Y yb L.iy (fun x h => (loc' h).resolve_left (fun j => px ⟨x,mem_inter.mpr ⟨h,j⟩⟩))))

theorem classify (tri : G.CliqueFree 3) {B X Y : Finset V} {z p q : V}
    (L : Shores G B X Y z) (u : (mask G X z).card=2) (v : (mask G Y z).card=3)
    (only : extra G X Y z={(p,q)}) (S : Finset V) (sb : S⊆B) (ind : Independent G S)
    (maximal : ∀ I : Finset V,I⊆B → Independent G I → S⊆I → S=I) (size : 4≤S.card) :
    S=X ∨ S=Y ∨ S=mask G X z∪mask G Y z ∨ S=exceptional G X Y p q ∨
    (S=insert z (X\mask G X z) ∧ S.card=4) := by
  have em : (p,q)∈extra G X Y z := only ▸ mem_singleton_self _
  have xy := mem_product.mp (mem_filter.mp (mem_sdiff.mp em).1).1
  exact classify_sparse G tri L u.ge v.ge xy.1 xy.2 only.subset S sb ind maximal size

#print axioms classify_sparse
#print axioms classify
end Erdos23AdjacentNine.OneExtraRow23
