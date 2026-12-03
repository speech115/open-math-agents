import SixActualShapes16
import SixCoreParity16

/-! Label the unique low edge and recover the two low pairs over any
doubled representative triple. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SixLowLabels16
open SixSkeleton16 (candidates)
open SixCoreParity16 (Low lowPair)
open FiveTotals16 (edgesOn)
open private image4 from SixCycleNames16
open private off from SixCoreParity16
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

structure Naming (L : Finset V) where
  f : Low ↪ V
  cover : univ.map f=L
  edges : ∀ i j,G.Adj (f i) (f j) ↔ (i=0 ∧ j=1) ∨ (i=1 ∧ j=0)

omit [Fintype V] in
theorem name_edge (L : Finset V) (lc : L.card=4) (one : edgesOn G L=1) : Nonempty (Naming G L) := by
  classical
  let H := G.induce (L : Set V)
  obtain ⟨e,he⟩ := card_eq_one.mp (show H.edgeFinset.card=1 from one)
  induction e using Sym2.inductionOn with
  | _ a b =>
    have edge : G.Adj a.val b.val := H.mem_edgeSet.mp (mem_edgeFinset.mp (he ▸ mem_singleton_self _))
    have ne := edge.ne
    have subset : {a.val,b.val}⊆L := by simp [insert_subset_iff]
    have minus := card_sdiff_of_subset subset
    rw [lc,card_pair ne] at minus
    obtain ⟨c,d,_,cd⟩ := card_eq_two.mp (show (L\{a.val,b.val}).card=2 by omega)
    have all : univ.image ![a.val,b.val,c,d]=L := by
      have all := union_sdiff_of_subset subset
      rw [cd] at all
      rw [image4]; exact (by ext x; simp only [mem_union,mem_insert,mem_singleton]; tauto : {a.val,b.val,c,d}={a.val,b.val}∪{c,d}).trans all
    obtain ⟨f,hf,fc⟩ := SixCycleQuot16.indexed _ L lc all
    have fa : f 0=a.val := by simp [hf]
    have fb : f 1=b.val := by simp [hf]
    refine ⟨⟨f,fc,?_⟩⟩
    intro i j
    constructor
    · intro ij
      let u : (L : Set V) := ⟨f i,fc ▸ mem_map_of_mem _ (mem_univ i)⟩
      let v : (L : Set V) := ⟨f j,fc ▸ mem_map_of_mem _ (mem_univ j)⟩
      have q : s(u,v)∈H.edgeFinset := mem_edgeFinset.mpr (H.mem_edgeSet.mpr ij)
      rw [he,mem_singleton] at q
      rcases Sym2.eq_iff.mp q with q|q
      · exact Or.inl ⟨f.injective ((congrArg Subtype.val q.1).trans fa.symm),f.injective ((congrArg Subtype.val q.2).trans fb.symm)⟩
      · exact Or.inr ⟨f.injective ((congrArg Subtype.val q.1).trans fb.symm),f.injective ((congrArg Subtype.val q.2).trans fa.symm)⟩
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · rwa [fa,fb]
      · rw [fa,fb]; exact edge.symm

variable {G} {L D : Finset V}
noncomputable def trace (g : Naming G L) (s : Finset V) := univ.filter fun i => g.f i∈s

omit [Fintype V] in
theorem trace_map (g : Naming G L) (s : Finset V) : (trace g s).map g.f=s∩L := by
  ext v
  constructor
  · intro vmem; obtain ⟨i,im,rfl⟩ := mem_map.mp vmem
    exact mem_inter.mpr ⟨(mem_filter.mp im).2,(congrArg (fun S : Finset V => g.f i∈S) g.cover).mp (mem_map_of_mem _ (mem_univ i))⟩
  · intro vm; obtain ⟨vs,vl⟩ := mem_inter.mp vm
    obtain ⟨i,_,rfl⟩ := mem_map.mp (g.cover.symm ▸ vl)
    exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,vs⟩,rfl⟩

private theorem listed : ∀ p : Finset Low,p.card=2 → ¬(0∈p ∧ 1∈p) → ∃ a,p=lowPair a := by decide +kernel

theorem single (g : Naming G L) {s : Finset V} (sm : s∈candidates G L D) : ∃ a,trace g s=lowPair a := by
  obtain ⟨_,size,_,ind,_⟩ := mem_filter.mp sm
  have count : (trace g s).card=2 := (card_map ..).symm.trans ((congrArg card (trace_map g s)).trans size)
  exact listed _ count (fun ⟨a,b⟩ => ind _ (mem_filter.mp a).2 _ (mem_filter.mp b).2 ((g.edges 0 1).mpr (Or.inl ⟨rfl,rfl⟩)))

private def mates (u v : Finset Low) (b : Bool) := u={0,off b} ∧ v={1,off b}
private instance (u v : Finset Low) (b : Bool) : Decidable (mates u v b) := by unfold mates; infer_instance
private theorem options : ∀ a b : Fin 5,lowPair a≠lowPair b →
    (2∈lowPair a ↔ 2∈lowPair b) → (3∈lowPair a ↔ 3∈lowPair b) →
    ∃ h,mates (lowPair a) (lowPair b) h ∨ mates (lowPair b) (lowPair a) h := by decide +kernel

/-- Distinct rows over the same triple agree at both off-edge lows and
exchange the two endpoints of the unique low edge. -/
theorem doubled (g : Naming G L) {s r : Finset V} (sm : s∈candidates G L D) (rm : r∈candidates G L D)
    (ne : s≠r) (eq : s∩D=r∩D) : ∃ b,
    ((trace g s={0,off b} ∧ trace g r={1,off b}) ∨ (trace g r={0,off b} ∧ trace g s={1,off b})) := by
  classical
  have incl {s r : Finset V} (sm : s∈candidates G L D) (rm : r∈candidates G L D) (eq : s∩D=r∩D)
      (i : Low) (i0 : i≠0) (i1 : i≠1) (si : i∈trace g s) : i∈trace g r := by
    by_contra absent
    have im : g.f i∈L := (congrArg (fun S : Finset V => g.f i∈S) g.cover).mp (mem_map_of_mem _ (mem_univ i))
    have ir : g.f i∉r := fun h => absent (mem_filter.mpr ⟨mem_univ _,h⟩)
    obtain ⟨_,_,_,ind,_⟩ := mem_filter.mp sm
    obtain ⟨rSub,_,_,_,maxi⟩ := mem_filter.mp rm
    obtain ⟨z,zr,iz⟩ := maxi (g.f i) (mem_sdiff.mpr ⟨mem_union_left _ im,ir⟩)
    rcases mem_union.mp (mem_powerset.mp rSub zr) with zl|zd
    · obtain ⟨j,_,rfl⟩ := mem_map.mp (g.cover.symm ▸ zl)
      exact ((g.edges i j).mp iz).elim (fun h => i0 h.1) (fun h => i1 h.1)
    · have zs := (mem_inter.mp (eq.symm ▸ mem_inter.mpr ⟨zr,zd⟩ : z∈s∩D)).1
      exact ind _ (mem_filter.mp si).2 _ zs iz
  have diff : trace g s≠trace g r := by
    intro same
    have low := (trace_map g s).symm.trans ((congrArg (Finset.map g.f) same).trans (trace_map g r))
    have union (t : Finset V) (tm : t∈candidates G L D) : t∩L∪t∩D=t := by
      rw [←inter_union_distrib_left,inter_eq_left.mpr (mem_powerset.mp (mem_filter.mp tm).1)]
    exact ne ((union s sm).symm.trans (by rw [low,eq,union r rm]))
  have same (i : Low) (i0 : i≠0) (i1 : i≠1) : i∈trace g s ↔ i∈trace g r :=
    ⟨incl sm rm eq i i0 i1,incl rm sm eq.symm i i0 i1⟩
  obtain ⟨a,ha⟩ := single g sm
  obtain ⟨b,hb⟩ := single g rm
  rw [ha,hb] at diff ⊢
  apply options a b diff
  · simpa only [←ha,←hb] using same 2 (by decide) (by decide)
  · simpa only [←ha,←hb] using same 3 (by decide) (by decide)

#print axioms name_edge
#print axioms doubled
end Erdos23AdjacentNine.SixLowLabels16
