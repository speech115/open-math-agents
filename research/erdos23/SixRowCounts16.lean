import SixCoreOrbit16

/-! Transfer actual neighbourhood rows and degree counts into the five
slots of the independent-triple catalogue. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SixRowCounts16
open SixCoreShapes16 (Label Trace slot neighbours feasible)
open SixSkeleton16 (candidates)
open FiveTotals16 (edgesOn)
open private mask from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem slot_unique : ∀ (k : Fin 7) (i j : Fin 5),
    slot k i≠∅ → slot k i=slot k j → i=j := by decide +kernel

private theorem list_sum (f : Fin 5 → Nat) : ([0,1,2,3,4].map f).sum=∑ i,f i := by
  rw [show (univ : Finset (Fin 5))={0,1,2,3,4} by decide]
  simp [add_comm]

/-- Multiplicity of an independent triple in the actual family of rows. -/
noncomputable def mult (k : Fin 7) (f : Label ↪ V) (D : Finset V) (A : Finset (Finset V)) (a : Fin 5) :=
  (A.filter fun s => s∩D=(slot k a).map f).card

private theorem slot_of_row (L D : Finset V) (k : Fin 7) (f : Label ↪ V) (cover : univ.map f=D)
    (edge : ∀ i j,G.Adj (f i) (f j) ↔ j∈neighbours k i) (s : Finset V) (sm : s∈candidates G L D) :
    ∃ a,s∩D=(slot k a).map f := by
  classical
  let t := univ.filter fun i => f i∈s
  have eq : t.map f=s∩D := by
    ext v; constructor
    · intro h; obtain ⟨i,im,rfl⟩ := mem_map.mp h
      exact mem_inter.mpr ⟨(mem_filter.mp im).2,cover ▸ mem_map_of_mem _ (mem_univ _)⟩
    · intro h; obtain ⟨vs,vd⟩ := mem_inter.mp h
      obtain ⟨i,_,rfl⟩ := mem_map.mp (cover.symm ▸ vd)
      exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,vs⟩,rfl⟩
  obtain ⟨_,_,tc,ind,_⟩ := mem_filter.mp sm
  have size : t.card=3 := (card_map ..).symm.trans ((congrArg card eq).trans tc)
  obtain ⟨a,ha⟩ := (SixCoreShapes16.lists_exact k t size).mp (by
    intro i im; apply Finset.disjoint_left.mpr; intro j jm e
    exact ind _ (mem_filter.mp im).2 _ (mem_filter.mp jm).2 ((edge i j).mpr e))
  exact ⟨a,eq.symm.trans (congrArg (Finset.map f) ha)⟩

/-- Six graph rows satisfy every entry condition of the multiplicity table. -/
theorem feasible_rows (L D : Finset V) (lc : L.card=4) (one : edgesOn G L=1) (tri : G.CliqueFree 3)
    (A : Finset (Finset V)) (sub : A⊆candidates G L D) (six : A.card=6)
    (balance : ∀ j∈D,(A.filter fun s => j∈s).card+(mask G L j).card+2*(mask G D j).card=8)
    (k : Fin 7) (f : Label ↪ V) (cover : univ.map f=D) (edge : ∀ i j,G.Adj (f i) (f j) ↔ j∈neighbours k i) :
    (∀ a,mult k f D A a≤2) ∧ feasible k (mult k f D A)=true := by
  classical
  let T := fun a => (slot k a).map f
  let key := fun s => if m : s∈A then (slot_of_row G L D k f cover edge s (sub m)).choose else 0
  have defkey (s) (sm : s∈A) : s∩D=T (key s) := by
    simpa only [key,dif_pos sm,T] using (slot_of_row G L D k f cover edge s (sub sm)).choose_spec
  have matchKey {s a} (sm : s∈A) : key s=a ↔ s∩D=T a := by
    refine ⟨fun e => e ▸ defkey s sm,fun e => ?_⟩
    have eq : slot k (key s)=slot k a := map_inj.mp ((defkey s sm).symm.trans e)
    have sz := (mem_filter.mp (sub sm)).2.2.1
    have ne : slot k (key s)≠∅ := by
      intro no
      rw [defkey s sm,show T (key s)=∅ by simp [T,no],card_empty] at sz; omega
    exact slot_unique k _ _ ne eq
  have count (a : Fin 5) : (A.filter fun s => key s=a).card=mult k f D A a :=
    congrArg card (filter_congr fun s sm => matchKey sm)
  have all := card_eq_sum_card_fiberwise (s:=A) (t:=(univ : Finset (Fin 5))) (f:=key) (fun _ _ => mem_univ _)
  rw [sum_congr rfl (fun a _ => count a),six] at all
  have limits (a) : mult k f D A a≤2 := SixTripleBound16.at_most_two G L D one A sub (T a)
  refine ⟨limits,?_⟩
  unfold feasible
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [list_sum]; exact all.symm
  · intro a _; by_cases empty : slot k a=∅
    · right
      apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr
      intro s sm
      obtain ⟨sa,st⟩ := mem_filter.mp sm
      have tc := (mem_filter.mp (sub sa)).2.2.1
      rw [st,empty,map_empty,card_empty] at tc; omega
    · exact Or.inl empty
  · intro j _
    have jd : f j∈D := cover ▸ mem_map_of_mem _ (mem_univ _)
    let B := A.filter fun s => f j∈s
    have hit := card_eq_sum_card_fiberwise (s:=B) (t:=(univ : Finset (Fin 5))) (f:=key) (fun _ _ => mem_univ _)
    have member {s a} (sm : s∈A) (sa : key s=a) : f j∈s ↔ j∈slot k a := by
      have eq := (matchKey sm).mp sa
      have h : f j∈s∩D ↔ f j∈T a := eq ▸ Iff.rfl
      simpa only [T,mem_map',mem_inter,jd,and_true] using h
    have split (a : Fin 5) : (B.filter fun s => key s=a).card=if j∈slot k a then mult k f D A a else 0 := by
      by_cases ja : j∈slot k a
      · rw [if_pos ja,←count]
        apply congrArg card; ext s; simp only [B,mem_filter]
        exact ⟨fun ⟨⟨sa,_⟩,sk⟩ => ⟨sa,sk⟩,fun ⟨sa,sk⟩ => ⟨⟨sa,(member sa sk).mpr ja⟩,sk⟩⟩
      · rw [if_neg ja]; apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr; intro s h
        obtain ⟨sb,sk⟩ := mem_filter.mp h; obtain ⟨sa,js⟩ := mem_filter.mp sb
        exact ja ((member sa sk).mp js)
    rw [sum_congr rfl (fun a _ => split a)] at hit
    have deg : (neighbours k j).map f=mask G D (f j) := by
      ext v; constructor
      · intro m; obtain ⟨i,im,rfl⟩ := mem_map.mp m
        exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((edge j i).mpr im),cover ▸ mem_map_of_mem _ (mem_univ _)⟩
      · intro m; obtain ⟨jv,vd⟩ := mem_inter.mp m; obtain ⟨i,_,rfl⟩ := mem_map.mp (cover.symm ▸ vd)
        exact mem_map.mpr ⟨i,(edge j i).mp ((G.mem_neighborFinset _ _).mp jv),rfl⟩
    have dc : (neighbours k j).card=(mask G D (f j)).card := (card_map ..).symm.trans (congrArg card deg)
    have bal := balance (f j) jd
    change B.card+(mask G L (f j)).card+2*(mask G D (f j)).card=8 at bal
    have top := SixTripleBound16.low_room G L D lc one tri A sub {f j} (f j) (mem_singleton_self _)
    rw [list_sum,←hit,dc]
    refine ⟨⟨by omega,by omega⟩,?_⟩
    intro a _; by_cases ja : j∈slot k a
    · have room := SixTripleBound16.low_room G L D lc one tri A sub (T a) (f j) (mem_map_of_mem _ ja)
      change _+mult k f D A a≤3 at room
      exact Or.inr (by omega)
    · exact Or.inl ja

#print axioms feasible_rows
end Erdos23AdjacentNine.SixRowCounts16
