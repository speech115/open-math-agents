import FiveAssignedCert16

/-! Read singleton traces and the compatible representative rows directly
from the graph with five repeated neighbourhoods and one original. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FiveAssigned16
open SixteenExchange FiveAssignedCert16
open FourCatalog16 (allOn)
open private allOn_iff from FourCatalog16
open private mask mask_disjoint neighbor_independent from AdjacentNine
open private complementary from NineteenPairs85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Six weight-six traces, at most one incident to the assigned label. Every
representative must have a legal row compatible with all the other rows. -/
theorem representative_rows (D : Model G 5) (tri : G.CliqueFree 3) (cap : ∀ x,G.degree x≤8)
    (lc : (lows G).card=4) (sub : lows G⊆uniques G)
    (ind : ∀ x∈others G,∀ y∈others G,¬G.Adj x y)
    (x : V) (xm : x∈originals G) (a b : Fin 5) (ax : a=D.original x)
    (ae : D.assigned={a}) (te : D.triples={b}) (one : (G.neighborFinset x∩others G).card≤1) :
    ∃ s : Bag,s.card=6 ∧ (∀ t∈s,weight {b} {a} t=6) ∧ (hits s a).card≤1 ∧ viable a b s=true := by
  classical
  let O := others G
  let L := lows G
  let R := fun j : Fin 5 => if j=a then x else D.rep j
  let Q := D.trace
  let s := O.val.map Q
  let H := fun j : Fin 5 => O.filter fun v => j∈Q v
  have oc : O.card=6 := by have u := D.unique_count; have o := D.other_count; rw [ae,card_singleton] at o; change (others G).card=6; omega
  have xl : x∉L := (mem_sdiff.mp (mem_filter.mp xm).1).2
  have ol {v} (vo : v∈O) : v∉L := (mem_sdiff.mp (mem_sdiff.mp vo).1).2
  have rl (j) : R j∉L := by
    by_cases h : j=a
    · simpa [R,h] using xl
    · intro m; exact (mem_compl.mp (D.representative j).1) (sub (show D.rep j∈L by simpa [R,h] using m))
  have link (j) (v) (vl : v∉L) : j∈Q v ↔ G.Adj (R j) v := by
    have h : j∈Q v ↔ R j∈G.neighborFinset v := by
      by_cases ja : j=a
      · subst j; simpa only [R,if_pos rfl,ax,Q] using D.original_sees x xm v vl
      · simpa [R,ja,Q] using (D.representative j).2 v
    simpa [adj_comm] using h
  have degree (v) (vl : v∉L) : G.degree v=8 := by
    have h := cap v; by_contra off
    exact vl (mem_filter.mpr ⟨mem_univ _,by omega⟩)
  have equivalent (j) : H j=G.neighborFinset (R j)∩O := by
    ext v; constructor
    · intro h; obtain ⟨vo,jv⟩ := mem_filter.mp h
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((link j v (ol vo)).mp jv),vo⟩
    · intro h; obtain ⟨rv,vo⟩ := mem_inter.mp h
      exact mem_filter.mpr ⟨vo,(link j v (ol vo)).mpr ((G.mem_neighborFinset _ _).mp rv)⟩
  have eqHits (j) : hits s j=(H j).val.map Q := by
    rw [hits,Multiset.filter_map]; rfl
  have hc (j) : (hits s j).card=(H j).card := by rw [eqHits,Multiset.card_map]; rfl
  have hs (j) : (hits s j).toFinset=(H j).image Q := by
    ext t; simp [eqHits]
  have ha : (hits s a).card≤1 := by rw [hc,equivalent,show R a=x by exact if_pos rfl]; exact one
  have allowed (j) : Q (R j)∈options a b j s := by
    let low := mask G L (R j)
    have d := D.degree_eq (R j) (rl j)
    rw [degree _ (rl j),←equivalent,te,ae] at d
    change low.card+(H j).card+weight {b} {a} (Q (R j))=8 at d
    have maxL : low.card≤4 := by rw [←lc]; exact card_le_card (inter_subset_right : low⊆lows G)
    have adj (v) (vm : v∈H j) : G.Adj (R j) v :=
      (link j v (ol (mem_filter.mp vm).1)).mp (mem_filter.mp vm).2
    have bound (v) (vm : v∈H j) : low.card≤2 := by
      have dis := mask_disjoint G tri L (adj v vm)
      have m := card_le_card (union_subset (inter_subset_right : low⊆L) (inter_subset_right : mask G L v⊆L))
      change ((mask G L (R j))∪mask G L v).card≤L.card at m
      rw [card_union_of_disjoint dis,show (mask G L v).card=2 from D.two v (mem_filter.mp vm).1] at m
      change low.card+2≤(lows G).card at m; omega
    have uniq (l : 2≤low.card) : (hits s j).toFinset.card=(hits s j).card := by
      rw [hs,hc]; apply card_image_of_injOn
      intro u um v vm eq
      have lc' : low.card=2 := le_antisymm (bound u um) l
      exact D.same_row u (mem_filter.mp um).1 v (mem_filter.mp vm).1
        ((complementary G tri L lc (adj u um) lc' (D.two u (mem_filter.mp um).1)).trans
          (complementary G tri L lc (adj v vm) lc' (D.two v (mem_filter.mp vm).1)).symm) eq
    have sep : allOn (hits s j).toFinset (fun t => decide (Disjoint (Q (R j)) t))=true := by
      apply allOn_iff.mpr; intro t tm
      obtain ⟨v,vm,rfl⟩ := mem_image.mp (hs j ▸ tm)
      apply decide_eq_true; apply Finset.disjoint_left.mpr; intro i ir iv
      exact neighbor_independent G tri (R j) v (R i) ((G.mem_neighborFinset _ _).mpr (adj v vm))
        ((G.mem_neighborFinset _ _).mpr ((link i _ (rl j)).mp ir).symm)
        ((link i _ (ol (mem_filter.mp vm).1)).mp iv).symm
    apply mem_filter.mpr
    refine ⟨mem_univ _,fun m => (link j _ (rl j)).mp m |> fun h => h.ne rfl,?_,?_,?_,?_,?_,sep⟩
    · rw [hc]; omega
    · rw [hc]; omega
    · rintro rfl; have e : low.card=1 := by change (G.neighborFinset (R j)∩lows G).card=1; rw [show R j=x by exact if_pos rfl]; exact (show (G.neighborFinset x∩lows G).card=1 from (mem_filter.mp xm).2)
      rw [hc]; omega
    · rw [hc]; intro pos; obtain ⟨v,vm⟩ := card_pos.mp pos
      have h := bound v vm; omega
    · intro le; rw [hc] at le; exact uniq (by omega)
  refine ⟨s,by simpa [s] using oc,?_,ha,?_⟩
  · intro t tm; obtain ⟨v,vo,rfl⟩ := Multiset.mem_map.mp tm
    have z : G.neighborFinset v∩O=∅ := eq_empty_iff_forall_notMem.mpr (by
      intro y ym; obtain ⟨vy,yo⟩ := mem_inter.mp ym
      exact ind v vo y yo ((G.mem_neighborFinset _ _).mp vy))
    have d := D.degree_eq v (ol vo)
    rw [D.two v vo,z,card_empty,degree v (ol vo),te,ae] at d
    change 2+0+weight {b} {a} (Q v)=8 at d; omega
  · apply allOn_iff.mpr; intro j _
    apply decide_eq_true; refine ⟨Q (R j),mem_filter.mpr ⟨allowed j,?_⟩⟩
    apply allOn_iff.mpr; intro i _
    apply decide_eq_true; refine ⟨Q (R i),mem_filter.mpr ⟨allowed i,?_⟩⟩
    have iff : i∈Q (R j) ↔ j∈Q (R i) := (link i _ (rl j)).trans ((show G.Adj (R i) (R j) ↔ G.Adj (R j) (R i) from ⟨Adj.symm,Adj.symm⟩).trans (link j _ (rl i)).symm)
    simp [iff]
#print axioms representative_rows
/-- With one triple and four pairs of twins, every full singleton of a
hypothetical obstruction has exactly two low neighbours. -/
theorem five_classes_two_contacts_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (fun v => G.neighborFinset v)).card=16) (p : V) (dp : G.degree p=5)
    (jc : (((uniques G)ᶜ).image (fun v => G.neighborFinset v)).card=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    originals G=∅ ∧ (fullRows G).card=7 ∧ ∀ y∈fullRows G,(G.neighborFinset y∩lows G).card=2 := by
  classical
  obtain ⟨D⟩ := exchange_model_85 G sat order mass cap types p dp bad 5 jc
  have tc : D.triples.card=1 := by have t := D.triple_count; omega
  have none : originals G=∅ := by
    by_contra off
    have non := nonempty_iff_ne_empty.mpr off
    obtain ⟨x,xm⟩ := non
    have non : (originals G).Nonempty := ⟨x,xm⟩
    have lim := AssignedRows16.remaining_original_counts_85 G sat order mass cap types p dp bad
    have mc : (originals G).card=1 := by
      have pos := card_pos.mpr non
      rcases lim with h|h
      · omega
      · have eq := h.1; omega
    obtain ⟨b,te⟩ := card_eq_one.mp tc
    obtain ⟨a,ae⟩ := card_eq_one.mp (D.assigned_count ▸ mc)
    have ax : a=D.original x := (mem_singleton.mp (ae ▸ (D.assigned_eq ▸ mem_image_of_mem _ xm))).symm
    obtain ⟨lc,sub,_,_⟩ := ContactBudget85.low_contact_budget_85 G sat order mass cap
      (show 14≤(univ.image (fun i => G.neighborFinset i)).card by omega) p dp bad
    have ind := AssignedSides16.independent_others_85 G sat order mass cap types p dp bad non
    have one := AssignedRows16.at_most_one_double_neighbour_85 G sat order mass cap types p dp bad x xm
    obtain ⟨s,sc,rows,h,yes⟩ := representative_rows G D sat.prop cap lc sub ind x xm a b ax ae te one
    rw [no_five_assigned_rows a b s sc rows h] at yes
    contradiction
  have allO : others G=fullRows G := by change fullRows G\originals G=_; rw [none,sdiff_empty]
  exact ⟨none,by have c := D.unique_count; omega,fun y hy => D.two y (allO ▸ hy)⟩

#print axioms five_classes_two_contacts_85

/-- A degree-eight singleton with a single low neighbour forces the
six-pair profile and exactly two such singletons. -/
theorem single_contact_forces_six_pairs_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (fun v => G.neighborFinset v)).card=16) (p : V) (dp : G.degree p=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (orig : (originals G).Nonempty) :
    (((uniques G)ᶜ).image (fun v => G.neighborFinset v)).card=6 ∧ (originals G).card=2 := by
  rcases AssignedRows16.remaining_original_counts_85 G sat order mass cap types p dp bad with h|h
  · have eq := (five_classes_two_contacts_85 G sat order mass cap types p dp h.1 bad).1
    exact (orig.ne_empty eq).elim
  · exact ⟨h.1,h.2.resolve_left (Nat.ne_of_gt (card_pos.mpr orig))⟩

#print axioms single_contact_forces_six_pairs_85

end Erdos23AdjacentNine.FiveAssigned16
