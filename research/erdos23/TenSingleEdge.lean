import TenBalancedOnly

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.TenFinish
open private mask mask_disjoint neighbor_independent residual_edge_frame internal_sum FiveHighParts.induced_volume from AdjacentNine
open private FullCycle.nonroot_budget from FullCycle
open private root_sides from BicliqueRoot
open private ResidualSupports.common_neighbor from Support13
open private TwelveResidual.central_pairs from CubicResidual
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- A residual component consisting of one edge forces a central vertex
with at least five residual neighbours whenever the residual has at least eight edges. -/
theorem adjacent_sevens_single_edge_wide_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
    8≤(G.induce (F:Set V)).edgeFinset.card →
    ∀ p∈F,∀ q∈F,G.Adj p q → (G.neighborFinset p∩F).card=1 → (G.neighborFinset q∩F).card=1 →
    ∃ x∈C,5≤(G.neighborFinset x∩F).card := by
  classical
  intro F C size p pf q qf pq dp dq
  by_contra! narrow
  let K := ({u,v}:Finset V)ᶜ
  let d (x : V) := 8-G.degree x
  let U := (G.neighborFinset u).erase v
  let D := (G.neighborFinset v).erase u
  obtain ⟨fc,cc,_,vol,edge⟩ := residual_edge_frame G sat.prop order cap uv du dv
  change F.card=8 at fc
  change C.card=12 at cc
  change (mask G F p).card=1 at dp
  change (mask G F q).card=1 at dq
  have base := edge p pf q qf pq
  change 4≤((mask G F p).card+d p)+((mask G F q).card+d q) at base
  rw [dp,dq] at base
  have vp := vol p pf
  have vq := vol q qf
  change (mask G C p).card+((mask G F p).card+d p)=8 at vp
  change (mask G C q).card+((mask G F q).card+d q)=8 at vq
  rw [dp] at vp
  rw [dq] at vq
  have budget := FullCycle.nonroot_budget G order mass cap uv du dv K disjoint_compl_right
  change (∑ x∈K,d x)≤2 at budget
  have fk : F⊆K := by
    intro i im
    have no : ¬G.Adj u i ∧ ¬G.Adj v i := by simpa [F] using im
    apply mem_compl.mpr
    simp only [mem_insert,mem_singleton]; rintro (rfl|rfl)
    · exact no.2 uv.symm
    · exact no.1 uv
  have pairK : ({p,q}:Finset V)⊆K := insert_subset (fk pf) (singleton_subset_iff.mpr (fk qf))
  have two := (sum_le_sum_of_subset (f:=d) pairK).trans budget
  rw [sum_pair pq.ne] at two
  have regular (x) (xm : x∈C) : d x=0 := by
    have out : x∉F := fun h => mem_compl.mp h (mem_sdiff.mp xm).1
    have fresh : x∉({p,q}:Finset V) := by simp only [mem_insert,mem_singleton]; rintro (rfl|rfl) <;> contradiction
    have bound := (sum_le_sum_of_subset (f:=d) (insert_subset (mem_compl.mpr (mem_sdiff.mp xm).2 : x∈K) pairK)).trans budget
    rw [sum_insert fresh,sum_pair pq.ne] at bound
    omega
  have full : mask G C p∪mask G C q=C := by
    apply eq_of_subset_of_card_le (union_subset inter_subset_right inter_subset_right)
    change C.card≤(mask G C p∪mask G C q).card
    rw [card_union_of_disjoint (mask_disjoint G sat.prop C pq)]
    omega
  have split (S : Finset V) (sc : S⊆C) : mask G S p∪mask G S q=S := by
    apply subset_antisymm (union_subset inter_subset_right inter_subset_right)
    intro x xm
    have h : x∈mask G C p∪mask G C q := full.symm ▸ sc xm
    rcases mem_union.mp h with h|h
    · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp h).1,xm⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp h).1,xm⟩)
  have touch (s t : V) (st : G.Adj s t) (x : V) (sx : ¬G.Adj s x) (tx : ¬G.Adj t x) :
      (mask G ((G.neighborFinset s).erase t) x).Nonempty := by
    obtain ⟨w,sw,xw⟩ := ResidualSupports.common_neighbor G sat (show s≠x from fun eq => tx (eq ▸ st.symm)) sx
    exact ⟨w,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xw,
      mem_erase.mpr ⟨fun eq => tx (eq ▸ xw.symm),(G.mem_neighborFinset _ _).mpr sw⟩⟩⟩
  have hit (r) (rf : r∈F) : (mask G U r).Nonempty ∧ (mask G D r).Nonempty := by
    have n : ¬G.Adj u r ∧ ¬G.Adj v r := by simpa [F] using rf
    exact ⟨touch u v uv _ n.1 n.2,touch v u uv.symm _ n.2 n.1⟩
  obtain ⟨join,_,uc,dc,_,_⟩ := root_sides G sat.prop uv du dv
  change U∪D=C at join
  have us : U⊆C := join ▸ subset_union_left
  have ds : D⊆C := join ▸ subset_union_right
  obtain ⟨rowU,rowD⟩ := TwelveResidual.central_pairs G sat cap uv du dv
  have missing (T : Finset V) {r x : V} (rx : x∈G.neighborFinset r) :
      mask G T r⊆T\G.neighborFinset x := by
    intro y ym
    obtain ⟨ry,yt⟩ := mem_inter.mp ym
    exact mem_sdiff.mpr ⟨yt,fun xy => neighbor_independent G sat.prop r x y rx ry ((G.mem_neighborFinset _ _).mp xy)⟩
  have sizes (S T : Finset V) (sc : S⊆C) (tc : T⊆C) (six : T.card=6)
      (row : ∀ x∈S,(T\G.neighborFinset x).card+1=(mask G F x).card+d x)
      (hp : (mask G S p).Nonempty) (hq : (mask G S q).Nonempty) :
      (mask G T p).card=3 ∧ (mask G T q).card=3 := by
    have le (r) (hm : (mask G S r).Nonempty) : (mask G T r).card≤3 := by
      obtain ⟨x,xm⟩ := hm
      obtain ⟨rx,xs⟩ := mem_inter.mp xm
      have h := row x xs
      rw [regular x (sc xs)] at h
      have lo := card_le_card (missing T rx)
      have hi : (mask G F x).card<5 := narrow x (sc xs)
      omega
    have tot := congrArg card (split T tc)
    rw [card_union_of_disjoint (mask_disjoint G sat.prop T pq),six] at tot
    have := le p hp
    have := le q hq
    omega
  have DD := sizes U D us ds dc rowU (hit p pf).1 (hit q qf).1
  have UU := sizes D U ds us uc rowD (hit p pf).2 (hit q qf).2
  have wide (S T : Finset V) (sc : S⊆C)
      (row : ∀ x∈S,(T\G.neighborFinset x).card+1=(mask G F x).card+d x)
      (three : (mask G T p).card=3 ∧ (mask G T q).card=3) (x) (xm : x∈S) :
      4≤(mask G F x).card := by
    have h := row x xm
    rw [regular x (sc xm)] at h
    have splitx : x∈mask G S p∪mask G S q := (split S sc).symm ▸ xm
    rcases mem_union.mp splitx with xp|xq
    · have := card_le_card (missing T (mem_inter.mp xp).1); omega
    · have := card_le_card (missing T (mem_inter.mp xq).1); omega
  have allwide (x) (xm : x∈C) : 4≤(mask G F x).card := by
    rcases mem_union.mp (join.symm ▸ xm) with xu|xd
    · exact wide U D us rowU DD x xu
    · exact wide D U ds rowD UU x xd
  have lo := sum_le_sum (s:=C) allwide
  rw [sum_const,cc,Nat.nsmul_eq_mul] at lo
  have sums := sum_congr (s₁:=F) rfl (fun i im => vol i im)
  change (∑ i∈F,((mask G C i).card+((mask G F i).card+d i)))=(∑ _i∈F,8) at sums
  have inside : (∑ i∈F,(mask G F i).card)=2*(G.induce (F:Set V)).edgeFinset.card := FiveHighParts.induced_volume G F
  rw [sum_add_distrib,sum_add_distrib,inside,sum_const,fc,Nat.nsmul_eq_mul,internal_sum G F C] at sums
  have pairF : ({p,q}:Finset V)⊆F := insert_subset pf (singleton_subset_iff.mpr qf)
  have paid := sum_le_sum_of_subset (f:=d) pairF
  rw [sum_pair pq.ne] at paid
  omega
#print axioms adjacent_sevens_single_edge_wide_86

/-- A residual component consisting of one edge forces a central vertex
with at least five residual neighbours whenever the residual has ten edges. -/
theorem adjacent_sevens_ten_single_edge_wide_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
    (G.induce (F:Set V)).edgeFinset.card=10 →
    ∀ p∈F,∀ q∈F,G.Adj p q → (G.neighborFinset p∩F).card=1 → (G.neighborFinset q∩F).card=1 →
    ∃ x∈C,5≤(G.neighborFinset x∩F).card := by
  intro F C ten
  exact adjacent_sevens_single_edge_wide_86 G sat order mass cap uv du dv
    (show 8≤(G.induce (F:Set V)).edgeFinset.card by omega)
#print axioms adjacent_sevens_ten_single_edge_wide_86
end Erdos23AdjacentNine.TenFinish
