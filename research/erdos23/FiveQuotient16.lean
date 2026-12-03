import FiveTotals16

/-! Degrees and internal edge counts of the five repeated classes.
An edge between two representatives stands for the complete bipartite
graph between their fibres. -/
open Finset SimpleGraph
namespace Erdos23AdjacentNine.FiveQuotient16
open FiveBlock16 (Label Trace Side weight)
open FiveLowModel16 (Labels size trace seen trace_weight inside)
open SixteenExchange (lows uniques fullRows)
open LowPairs16 (lowPair repeatedRow)
open private sees from FiveLowModel16
open private mask mask_add neighbor_independent FiveHighParts.induced_volume from AdjacentNine

def classRow (C : Side) (j : Label) : Trace := univ.filter fun i => ({i,j} : Trace)∈C
def volume (C : Side) := ∑ j : Label,size j*weight (classRow C j)

open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)
noncomputable def core (M : Labels G) : Side := (G.comap M.rep).edgeFinset.image Sym2.toFinset

theorem core_pair (M : Labels G) (i j : Label) : ({i,j} : Trace)∈core G M ↔ G.Adj (M.rep i) (M.rep j) := by
  let K := G.comap M.rep
  have inj : Function.Injective (Sym2.toFinset : Sym2 Label → Trace) :=
    fun _ _ eq => Sym2.ext (fun j => by rw [←Sym2.mem_toFinset,←Sym2.mem_toFinset,eq])
  rw [←Sym2.toFinset_mk_eq]
  constructor
  · intro m; obtain ⟨e,em,eq⟩ := mem_image.mp m
    exact K.mem_edgeFinset.mp (inj eq ▸ em)
  · exact fun adj => mem_image_of_mem _ (K.mem_edgeFinset.mpr adj)

private theorem class_trace (M : Labels G) (v : V) (vp : v∈(uniques G)ᶜ) :
    trace G M v=classRow (core G M) (M.label v) := by
  ext i
  rw [seen,classRow,mem_filter,core_pair,M.same_row v vp]
  simp only [mem_univ,true_and,mem_neighborFinset]
  exact G.adj_comm _ _

/-- Weighted degrees in the five-label graph sum to twice the actual
number of edges in the repeated vertices. -/
theorem core_volume (M : Labels G) :
    volume (core G M)=2*(G.induce (((uniques G)ᶜ : Finset V) : Set V)).edgeFinset.card := by
  classical
  let P := (uniques G)ᶜ
  let f (j : Label) := weight (classRow (core G M) j)
  have vol := FiveHighParts.induced_volume G P
  change (∑ v∈P,(repeatedRow G v).card)=2*(G.induce (P : Set V)).edgeFinset.card at vol
  have term (j) : (∑ v∈P.filter (fun v => M.label v=j),f (M.label v))=size j*f j := by
    rw [sum_congr rfl (fun v vm => congrArg f (mem_filter.mp vm).2),sum_const,Nat.nsmul_eq_mul,M.count]
  have split := sum_fiberwise P M.label (fun v => f (M.label v))
  rw [sum_congr rfl (fun j _ => term j)] at split
  have counts (v) (vp : v∈P) : (repeatedRow G v).card=f (M.label v) := by
    rw [trace_weight G M v,class_trace G M v vp]
  rw [sum_congr rfl counts,←split] at vol
  exact vol

/-- Each representative sees low vertices, full singleton vertices whose
trace contains its label, and the weighted neighbours in the label graph. -/
theorem representative_degree (M : Labels G) (sub : lows G⊆uniques G) (j : Label) :
    (lowPair G (M.rep j)).card+((fullRows G).filter fun v => j∈trace G M v).card+
      weight (classRow (core G M) j)=G.degree (M.rep j) := by
  classical
  let x := M.rep j
  have eq : (fullRows G).filter (fun v => j∈trace G M v)=G.neighborFinset x∩fullRows G := by
    ext v; rw [mem_filter,mem_inter,seen]
    simp only [mem_neighborFinset]; change (_ ∧ G.Adj v x) ↔ (G.Adj x v ∧ _)
    rw [G.adj_comm v x,and_comm]
  have h := mask_add G x (uniques G) (uniques G)ᶜ disjoint_compl_right
  have k := mask_add G x (lows G) (fullRows G) (show Disjoint _ _ from disjoint_sdiff)
  rw [show lows G∪fullRows G=uniques G from union_sdiff_of_subset sub] at k
  rw [union_compl _,show mask G univ x=G.neighborFinset x by simp [mask],G.card_neighborFinset_eq_degree,k] at h
  change G.degree x=(lowPair G x).card+inside G x+(repeatedRow G x).card at h
  rw [trace_weight G M x,class_trace G M x (M.repeated j),show M.label x=j from M.section_eq j] at h
  rw [eq]; exact h.symm

/-- Each singleton contributes its demand to the sum of internal degrees. -/
theorem singleton_volume (M : Labels G) (row : Fin 7 ↪ V) (full : ∀ a,row a∈fullRows G)
    (count : (fullRows G).card=7) (cap : ∀ x,G.degree x≤8) (sub : lows G⊆uniques G)
    (two : ∀ x∈fullRows G,(lowPair G x).card=2) :
    (∑ a : Fin 7,FiveBlock16.demand (trace G M (row a)))=2*(G.induce (fullRows G : Set V)).edgeFinset.card := by
  classical
  have cover : univ.map row=fullRows G := eq_of_subset_of_card_le
    (fun _ m => by obtain ⟨a,_,rfl⟩ := mem_map.mp m; exact full a)
    (by rw [count,card_map,card_univ,Fintype.card_fin])
  have rowdeg (a) : FiveBlock16.demand (trace G M (row a))=inside G (row a) := by
    have h := FiveLowModel16.full_degree G M cap sub two _ (full a)
    unfold FiveBlock16.demand; omega
  have inner := FiveHighParts.induced_volume G (fullRows G)
  change (∑ x∈fullRows G,inside G x)=_ at inner
  calc
    _ = ∑ a : Fin 7,inside G (row a) := sum_congr rfl (fun a _ => rowdeg a)
    _ = ∑ x∈univ.map row,inside G x := (sum_map _ _ _).symm
    _ = ∑ x∈fullRows G,inside G x := congrArg (fun S => ∑ x∈S,inside G x) cover
    _ = _ := inner

/-- Every representative edge is a pair of distinct labels that never
occur together in the trace of a vertex. -/
theorem core_restrict (M : Labels G) (tri : G.CliqueFree 3) (row : Fin 7 → V) (T : Fin 7 → Trace)
    (tr : ∀ a,trace G M (row a)=T a) (C : Side)
    (allowed : ∀ i j : Label,i≠j → (∀ a,¬(i∈T a ∧ j∈T a)) → ({i,j} : Trace)∈C) : core G M⊆C := by
  intro F fm
  obtain ⟨e,em,rfl⟩ := mem_image.mp fm
  induction e using Sym2.ind with
  | h i j =>
    have adj : G.Adj (M.rep i) (M.rep j) := (G.comap M.rep).mem_edgeFinset.mp em
    rw [Sym2.toFinset_mk_eq]
    apply allowed i j (fun eq => adj.ne (congrArg M.rep eq))
    rintro a ⟨ia,ja⟩
    exact neighbor_independent G tri (row a) _ _
      ((seen G M _ i).mp ((tr a).symm ▸ ia))
      ((seen G M _ j).mp ((tr a).symm ▸ ja)) adj

#print axioms core_volume
#print axioms representative_degree
end Erdos23AdjacentNine.FiveQuotient16
