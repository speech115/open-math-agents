import FivePentagon16

/-! Recover the low-pair placement from the seven traces. The two copies
of either repeated trace can be exchanged independently. -/
open Finset SimpleGraph
namespace Erdos23AdjacentNine.FiveTraceLayout16
open FiveBlock16 (demand)
open FiveLowModel16 (Labels trace seen inside full_degree separate recover sector)
open FiveCross16 (Crossing rowTrace rowPair)
open FourSides16 (pairAt opposite)
open SixteenExchange (lows uniques fullRows)
open LowPairs16 (lowPair)
open FourCatalog16 (allOn)
open private allOn_iff from FourCatalog16
open private complementaryPairs distinctPairs from FourSides16
open private inject_side from FiveSectors16
open private mask_disjoint neighbor_independent from AdjacentNine

private abbrev I := Fin 7
private def candidates : Finset (Sym2 I) :=
  {s(0,1),s(0,2),s(0,3),s(0,5),s(1,6),s(2,4),s(3,6),s(4,5),s(4,6)}
private theorem possible : ∀ a b : I,a≠b → Disjoint (rowTrace a) (rowTrace b) →
    s(a,b)∈candidates := by decide +kernel
private def perm (b d : Bool) : I ≃ I :=
  (if b then Equiv.swap 1 3 else Equiv.refl I).trans (if d then Equiv.swap 2 5 else Equiv.refl I)
private theorem preserved : ∀ b d a,rowTrace (perm b d a)=rowTrace a := by decide +kernel
private def deg (E : Finset (Sym2 I)) (a : I) := (univ.filter fun h => s(a,h)∈E).card
private def links (E : Finset (Sym2 I)) (f : I ≃ I) : Prop :=
  s(f 0,f 1)∈E ∧ s(f 0,f 2)∈E ∧ s(f 6,f 3)∈E ∧ s(f 4,f 5)∈E ∧ s(f 4,f 6)∈E
private instance (E : Finset (Sym2 I)) (f : I ≃ I) : Decidable (links E f) := by unfold links; infer_instance

set_option maxHeartbeats 3000000 in
private theorem normalize (E : Finset (Sym2 I)) (sub : E⊆candidates)
    (ds : ∀ a,deg E a=demand (rowTrace a)) : ∃ b d : Bool,links E (perm b d) := by
  have ok : allOn candidates.powerset (fun S => decide ((∀ a,deg S a=demand (rowTrace a)) →
      ∃ b d : Bool,links S (perm b d)))=true := by decide +kernel
  exact of_decide_eq_true (allOn_iff.mp ok E (mem_powerset.mpr sub)) ds

private theorem flip : ∀ a b : Fin 6,Disjoint (pairAt a) (pairAt b) → b=opposite a := by decide +kernel
private theorem invol : ∀ a : Fin 6,opposite (opposite a)=a := by decide +kernel

open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem sorted_rows (M : Labels G) (row : I ↪ V) (tr : ∀ a,trace G M (row a)=rowTrace a)
    (full : ∀ a,row a∈fullRows G) (count : (fullRows G).card=7) (tri : G.CliqueFree 3)
    (cap : ∀ x,G.degree x≤8) (sub : lows G⊆uniques G) (two : ∀ x∈fullRows G,(lowPair G x).card=2) :
    ∃ f : I ↪ V,(∀ a,f a∈fullRows G) ∧ (∀ a,trace G M (f a)=rowTrace a) ∧
      G.Adj (f 0) (f 1) ∧ G.Adj (f 0) (f 2) ∧ G.Adj (f 6) (f 3) ∧ G.Adj (f 4) (f 5) ∧ G.Adj (f 4) (f 6) := by
  classical
  let K := G.comap row
  have cover : univ.map row=fullRows G := eq_of_subset_of_card_le
    (fun _ m => by obtain ⟨a,_,rfl⟩ := mem_map.mp m; exact full a)
    (by rw [count,card_map,card_univ,Fintype.card_fin])
  have edges : K.edgeFinset⊆candidates := by
    intro e; induction e using Sym2.ind with
    | h a b =>
      intro em
      have h : G.Adj (row a) (row b) := K.mem_edgeFinset.mp em
      apply possible a b (fun eq => h.ne (congrArg row eq))
      apply Finset.disjoint_left.mpr
      intro j ja jb
      have ra := (seen G M _ j).mp ((tr a).symm ▸ ja)
      have rb := (seen G M _ j).mp ((tr b).symm ▸ jb)
      exact neighbor_independent G tri (row a) _ _ ((G.mem_neighborFinset _ _).mpr h) ra
        ((G.mem_neighborFinset _ _).mp rb)
  have degree (a) : deg K.edgeFinset a=demand (rowTrace a) := by
    have eq : (univ.filter fun h => s(a,h)∈K.edgeFinset).map row=G.neighborFinset (row a)∩fullRows G := by
      ext v; constructor
      · intro vm; obtain ⟨b,bm,rfl⟩ := mem_map.mp vm
        exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (K.mem_edgeFinset.mp (mem_filter.mp bm).2),full b⟩
      · intro vm; obtain ⟨av,vu⟩ := mem_inter.mp vm
        obtain ⟨b,_,rfl⟩ := mem_map.mp (cover.symm ▸ vu)
        exact mem_map.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,K.mem_edgeFinset.mpr ((G.mem_neighborFinset _ _).mp av)⟩,rfl⟩
    have card := congrArg card eq
    rw [card_map] at card
    have split := full_degree G M cap sub two _ (full a)
    rw [tr a] at split
    change deg K.edgeFinset a=inside G (row a) at card
    unfold demand; omega
  obtain ⟨b,d,h⟩ := normalize _ edges degree
  obtain ⟨ab,ac,gd,ef,eg⟩ := h
  exact ⟨(perm b d).toEmbedding.trans row,fun i => full _,fun i => (tr _).trans (preserved b d i),
    K.mem_edgeFinset.mp ab,K.mem_edgeFinset.mp ac,K.mem_edgeFinset.mp gd,K.mem_edgeFinset.mp ef,K.mem_edgeFinset.mp eg⟩

private theorem locate (M : Labels G) (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (lc : (lows G).card=4) (two : ∀ x∈fullRows G,(lowPair G x).card=2)
    (f : I ↪ V) (full : ∀ a,f a∈fullRows G) (tr : ∀ a,trace G M (f a)=rowTrace a)
    (ab : G.Adj (f 0) (f 1)) (ac : G.Adj (f 0) (f 2)) (gd : G.Adj (f 6) (f 3))
    (ef : G.Adj (f 4) (f 5)) (eg : G.Adj (f 4) (f 6)) : Nonempty (Crossing G M) := by
  classical
  let L := lows G
  let low := (Fintype.equivFinOfCardEq (α:=↥L) (show Fintype.card ↥L=4 by simpa using lc)).symm
  let emb : Fin 4 ↪ V := low.toEmbedding.trans (Function.Embedding.subtype _)
  let pair (j : Fin 6) := (pairAt j).map emb
  have mapSub (j) : pair j⊆L := by
    intro v m; obtain ⟨i,_,rfl⟩ := mem_map.mp m; exact (low i).property
  have mapCard (j) : (pair j).card=2 := (card_map _).trans (complementaryPairs j).1
  have inj : Function.Injective pair := fun i j h => distinctPairs i j (map_inj.mp h)
  have range : univ.image pair=L.powersetCard 2 := by
    apply eq_of_subset_of_card_le
    · intro t m; obtain ⟨j,_,rfl⟩ := mem_image.mp m; exact mem_powersetCard.mpr ⟨mapSub _,mapCard _⟩
    · rw [card_powersetCard,show L.card=4 from lc,card_image_of_injective _ inj,card_univ,Fintype.card_fin]; decide
  have member (a) : lowPair G (f a)∈univ.image pair := range ▸ mem_powersetCard.mpr ⟨inter_subset_right,two _ (full a)⟩
  choose key _ identify using fun a => mem_image.mp (member a)
  have edge {a b : I} (adj : G.Adj (f a) (f b)) : key b=opposite (key a) := by
    apply flip _ _; apply Finset.disjoint_left.mpr; intro i ia ib
    have va : emb i∈lowPair G (f a) := identify a ▸ mem_map_of_mem emb ia
    have vb : emb i∈lowPair G (f b) := identify b ▸ mem_map_of_mem emb ib
    exact Finset.disjoint_left.mp (mask_disjoint G sat.prop L adj) va vb
  have unique {a b : I} (ne : a≠b) (same : rowTrace a=rowTrace b)
      (adj : ∃ c,G.Adj (f a) (f c)) (adj' : ∃ c,G.Adj (f b) (f c)) : key a≠key b := by
    intro eq
    have active {j : I} (h : ∃ c,G.Adj (f j) (f c)) : 0 < inside G (f j) := by
      obtain ⟨c,jc⟩ := h
      exact card_pos.mpr ⟨f c,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr jc,full c⟩⟩
    have pa := identify a
    have pb := identify b
    rw [←eq] at pb
    exact ne (f.injective (inject_side G M sat lc two (pair (key a))
      (mem_filter.mpr ⟨full a,pa.symm,active adj⟩) (mem_filter.mpr ⟨full b,pb.symm,active adj'⟩)
      ((tr a).trans (same.trans (tr b).symm))))
  have e1 := edge ab
  have e2 := edge ac
  have e3 := edge gd
  have e5 := edge ef
  have e6 := edge eg
  rw [e6,invol] at e3
  have sep25 := unique (a:=2) (b:=5) (by decide) (by decide) ⟨0,ac.symm⟩ ⟨4,ef.symm⟩
  have sep13 := unique (a:=1) (b:=3) (by decide) (by decide) ⟨0,ab.symm⟩ ⟨6,gd.symm⟩
  have distinct : key 4≠key 0 := by intro h; exact sep25 (e2.trans ((congrArg opposite h.symm).trans e5.symm))
  have crossing : key 4≠opposite (key 0) := by intro h; exact sep13 (e1.trans (h.symm.trans e3.symm))
  refine ⟨⟨low,f,full,key 0,key 4,distinct,crossing,?_,tr⟩⟩
  intro a i
  have mapped : rowPair (key 0) (key 4) a=pairAt (key a) := by
    fin_cases a <;> simp [rowPair,e1,e2,e3,e5,e6]
  rw [mapped,←identify a]
  exact (mem_map' (f:=emb)).symm

/-- The unordered seven traces in rowTrace already rule out an obstruction.
Their low pairs and the internal graph on the seven rows are unrestricted
in the hypotheses. The injection orders equal traces arbitrarily. -/
theorem seven_trace_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (fun v => G.neighborFinset v)).card=16)
    (p : V) (dp : G.degree p=5)
    (jc : (((uniques G)ᶜ).image (fun v => G.neighborFinset v)).card=5)
    (M : Labels G) (row : Fin 7 ↪ V) (full : ∀ a,row a∈fullRows G)
    (tr : ∀ a,trace G M (row a)=rowTrace a) : ∃ c : V → Bool,lossOn G univ c≤34 := by
  by_contra bad
  obtain ⟨lc,sub,_,_⟩ := ContactBudget85.low_contact_budget_85 G sat order mass cap
    (show 14≤(univ.image (fun i => G.neighborFinset i)).card by omega) p dp bad
  obtain ⟨_,uc,two⟩ := FiveAssigned16.five_classes_two_contacts_85 G sat order mass cap types p dp jc bad
  obtain ⟨f,fs,ft,e1,e2,e3,e5,e6⟩ := sorted_rows G M row tr full uc sat.prop cap sub two
  obtain ⟨D⟩ := locate G M sat lc two f fs ft e1 e2 e3 e5 e6
  exact bad (FivePentagon16.crossing_layout_cut_85 G sat order mass cap types p dp jc M D)

#print axioms seven_trace_cut_85
end Erdos23AdjacentNine.FiveTraceLayout16
