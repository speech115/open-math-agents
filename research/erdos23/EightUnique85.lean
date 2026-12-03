import SixPairCut85
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.EightUnique85
open ThreeSixTraces85
open RepeatedLayout15 (repeated)
open FiveTotals16 (edgesOn)
open private N S from Deficit85
open private mask mask_add internal_sum from AdjacentNine
open private partner restore from ThreeSixTraces85
open private two_contacts from SixPairCut85
variable {V : Type*} [Fintype V] {G : SimpleGraph V} (K : Case G)
include K

private theorem unique_edge_key (one : edgesOn G (lows G)=1) :
    Set.InjOn (highPart G) (singleHits G : Set V) := by
  classical
  intro x xm y ym key
  obtain ⟨a,z,al,zl,az,seen,many⟩ := partner K xm
  obtain ⟨b,u,bl,ul,bu,seen',_⟩ := partner K ym
  have row := restore (G:=G) x seen
  have other := restore (G:=G) y seen'
  rw [←key] at other
  let H := G.induce (lows G : Set V)
  let av : (lows G : Set V) := ⟨a,al⟩
  let zv : (lows G : Set V) := ⟨z,zl⟩
  let bv : (lows G : Set V) := ⟨b,bl⟩
  let uv : (lows G : Set V) := ⟨u,ul⟩
  have e : s(av,zv)∈H.edgeFinset := H.mem_edgeFinset.mpr az
  have f : s(bv,uv)∈H.edgeFinset := H.mem_edgeFinset.mpr bu
  obtain ⟨i,only⟩ := card_eq_one.mp (show H.edgeFinset.card=1 from one)
  have eq := (mem_singleton.mp (only ▸ f)).trans (mem_singleton.mp (only ▸ e)).symm
  have bm : bv∈s(av,zv) := eq ▸ Sym2.mem_mk_left bv uv
  rcases Sym2.mem_iff.mp bm with h|h
  · have same : b=a := congrArg Subtype.val h
    rw [same] at other
    exact (mem_filter.mp (mem_sdiff.mp (mem_filter.mp ym).1).1).2 x (row.trans other.symm)
  · have same : b=z := congrArg Subtype.val h
    rw [same] at other
    let T := univ.filter fun t => N G t=insert z (highPart G x)
    have sub : T⊆{y} := fun t tm => mem_singleton.mpr ((mem_filter.mp (mem_sdiff.mp (mem_filter.mp ym).1).1).2 t
      ((mem_filter.mp tm).2.trans other.symm))
    have le := card_le_card sub; rw [card_singleton] at le
    change 2≤T.card at many; omega

/-- With eight high singletons each hits two or more of the three low vertices. -/
theorem no_one_hit (eight : (roots G).card=8) : singleHits G=∅ := by
  by_contra off
  obtain ⟨x,xm⟩ := nonempty_iff_ne_empty.mpr off
  have pos := card_pos.mpr (show (singleHits G).Nonempty from ⟨x,xm⟩)
  obtain ⟨a,al,z,zl,az⟩ := adjacent_lows_of_single_hit K xm
  let H := G.induce (lows G : Set V)
  have adj : H.Adj ⟨a,al⟩ ⟨z,zl⟩ := az
  have lo : 0<edgesOn G (lows G) := card_pos.mpr ⟨s(⟨a,al⟩,⟨z,zl⟩),H.mem_edgeFinset.mpr adj⟩
  have budget := ThreeSixCut85.incidence_budget K
  have one : edgesOn G (lows G)=1 := by omega
  have bound := SixPairCut85.incidence_budget K (SixPairKeys85.double_copies_of_inj K (unique_edge_key K one))
  omega

/-- At most two of the eighteen low incidences can meet vertices outside the
eight high singletons. In particular no entire triple can meet a low vertex. -/
theorem triple_avoids_lows (eight : (roots G).card=8) {a : V}
    (triple : (univ.filter fun x => N G x=N G a).card=3) (z : V) (zl : z∈lows G) : ¬G.Adj a z := by
  classical
  intro az
  let U := roots G
  let L := lows G
  let T := univ.filter fun x => N G x=N G a
  have need := sum_le_sum (s:=U) fun x xm => two_contacts K (no_one_hit K eight) xm
  change (∑ _x∈U,2)≤∑ x∈U,(mask G L x).card at need
  rw [sum_const,Nat.nsmul_eq_mul,show U.card=8 from eight,internal_sum G U L] at need
  have dis : Disjoint T U := disjoint_left.mpr fun x xt xu => by
    have single := (mem_filter.mp (mem_sdiff.mp xu).1).2
    have sub : T⊆{x} := fun y ym => mem_singleton.mpr (single y ((mem_filter.mp ym).2.trans (mem_filter.mp xt).2.symm))
    have le := card_le_card sub; rw [card_singleton] at le; change T.card=3 at triple; omega
  have three := sum_le_sum (s:=T) fun x xm => show 1≤(mask G L x).card from
    card_pos.mpr ⟨z,mem_inter.mpr ⟨(show z∈N G x from ((mem_filter.mp xm).2 : N G x=N G a) ▸ (G.mem_neighborFinset _ _).mpr az),zl⟩⟩
  rw [sum_const,Nat.nsmul_eq_mul,show T.card=3 from triple,internal_sum G T L] at three
  have total := sum_le_sum (s:=L) fun z zm => show (mask G T z).card+(mask G U z).card≤6 by
    rw [←mask_add G z T U dis]
    exact (card_le_card (inter_subset_left : mask G (T∪U) z⊆N G z)).trans_eq
      ((G.card_neighborFinset_eq_degree _).trans (mem_filter.mp zm).2)
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,show L.card=3 from low_count K] at total
  omega

#print axioms no_one_hit
#print axioms triple_avoids_lows
end Erdos23AdjacentNine.EightUnique85
