import SoleCover15
open SimpleGraph Finset
open scoped Classical
namespace Erdos23AdjacentNine.SoleEdge15
open TripleWing15 OuterRows15
open FiveTotals16 (edgesOn)
open private N symN from Deficit85
open private mask mask_add mask_disjoint neighbor_independent equal_of_neighbor_subset
  volume_union independent_zero internal_sum FiveHighParts.induced_volume from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V) {a b p s : V} (K : Config G a b p)
include K

/-- A five-set of independent residual vertices puts every residual edge
through s. A second leaf would contain the neighbourhood of p, since it
has at least six wing neighbours and s has at least four. -/
theorem single_edge (one : mask G (outer G a b) p={s}) : edgesOn G (outer G a b)=1 := by
  classical
  let D := outer G a b
  let W := wings G a b
  let row := mask G W
  let tail := mask G D
  have pd := remote G K
  have ep : tail p={s} := one
  have sm : s∈tail p := ep.symm ▸ mem_singleton_self s
  have sd := (mem_inter.mp sm).2
  have ps := (G.mem_neighborFinset _ _).mp (mem_inter.mp sm).1
  have seven := SoleOuter15.sole_seven G K one
  have pick {v} (vd : v∈D) (pv : G.Adj p v) : v=s :=
    mem_singleton.mp (one ▸ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr pv,vd⟩ : v∈tail p))
  obtain ⟨w,_,_,cw⟩ := SoleCover15.five_independent G K one
  let I := tail w
  have ci : (D\I).card=1 := by rw [card_sdiff_of_subset (show I⊆D from inter_subset_right),show D.card=6 from six G K,show I.card=5 from cw]
  obtain ⟨z,ze⟩ := card_eq_one.mp ci
  have hit {u v} (ud : u∈D) (vd : v∈D) (uv : G.Adj u v) : u=z ∨ v=z := by
    by_contra! h
    have inside {x} (xd : x∈D) (nz : x≠z) : x∈I := by
      by_contra no
      exact nz (mem_singleton.mp (ze ▸ (mem_sdiff.mpr ⟨xd,no⟩ : x∈D\I)))
    exact neighbor_independent G K.sat.prop w u v (mem_inter.mp (inside ud h.1)).1 (mem_inter.mp (inside vd h.2)).1 uv
  have center {u v} (ud : u∈D) (vd : v∈D) (uv : G.Adj u v) : u=s ∨ v=s := by
    rcases hit pd sd ps with pz|sz
    · rcases hit ud vd uv with uz|vz
      · exact .inr (pick vd ((uz.trans pz.symm) ▸ uv))
      · exact .inl (pick ud ((vz.trans pz.symm) ▸ uv.symm))
    · simpa only [←sz] using (hit ud vd uv)
  have leaf {t} (td : t∈D) (ts : G.Adj t s) : tail t={s} :=
    Subset.antisymm (fun v m => mem_singleton.mpr ((center td (mem_inter.mp m).2
      ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)).resolve_left ts.ne))
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ts,sd⟩))
  have part (v) (vd : v∈D) : G.degree v=(row v).card+(tail v).card := by
    have h := (left G K).outerDegree v vd
    rw [←mask_add G v _ _ (separated G K)] at h; exact h
  have sumRow (v) (vd : v∈D) : N G v=row v∪tail v := by
    have sep : Disjoint (row v) (tail v) := (wings_disjoint (a:=a) (b:=b) G).mono inter_subset_right inter_subset_right
    symm; apply eq_of_subset_of_card_le (union_subset inter_subset_left inter_subset_left)
    change (N G v).card≤(row v∪tail v).card
    rw [card_union_of_disjoint sep,G.card_neighborFinset_eq_degree,part v vd]
  have only {t} (td : t∈D) (ts : G.Adj t s) : t=p := by
    by_contra ne
    have high : 7≤G.degree t := by rcases degrees G K ne with h|h <;> omega
    have tcnt := part t td
    rw [leaf td ts,card_singleton] at tcnt
    have low₁ := (left G K).overlap s sd
    have low₂ := (right G K).overlap s (show s∈outer G b a by simpa only [outer,union_comm (N G b) (N G a)] using sd)
    have both : (row s).card=(mask G (wing G a b) s).card+(mask G (wing G b a) s).card := mask_add G s _ _ (separated G K)
    let M := W\row s
    have mc : M.card=10-(row s).card := by rw [show M=W\row s from rfl,card_sdiff_of_subset (show row s⊆W from inter_subset_right),ten G K]
    have sub {v} (vs : G.Adj v s) : row v⊆M := fun i m =>
      mem_sdiff.mpr ⟨(mem_inter.mp m).2,Finset.disjoint_left.mp (mask_disjoint G K.sat.prop W vs) m⟩
    have eq := eq_of_subset_of_card_le (sub ts) (by omega)
    have contain : N G p⊆N G t := by
      rw [sumRow p pd,sumRow t td,show tail p={s} from one,leaf td ts,eq]
      exact union_subset_union (sub ps) (Subset.rfl)
    have same := congrArg card (equal_of_neighbor_subset G K.sat contain)
    rw [G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree,K.dp] at same; omega
  have ns : tail s={p} := Subset.antisymm (fun x m => mem_singleton.mpr (only (mem_inter.mp m).2
    ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1).symm)) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ps.symm,pd⟩))
  let P : Finset V := {p,s}
  have Psub : P⊆D := insert_subset pd (singleton_subset_iff.mpr sd)
  have quiet (v) (vm : v∈D\P) : tail v=∅ := eq_empty_iff_forall_notMem.mpr (by
    intro x xm
    have vx := (G.mem_neighborFinset _ _).mp (mem_inter.mp xm).1
    have vs := (center (mem_sdiff.mp vm).1 (mem_inter.mp xm).2 vx).resolve_left (fun e => (mem_sdiff.mp vm).2 (mem_insert_of_mem (mem_singleton.mpr e)))
    exact (mem_sdiff.mp vm).2 (mem_insert.mpr (.inl (only (mem_sdiff.mp vm).1 (vs ▸ vx)))))
  have vol := sum_sdiff (f:=fun x => (tail x).card) Psub
  rw [sum_congr (s₁:=D\P) rfl (fun x m => card_eq_zero.mpr (quiet x m)),sum_const_zero,show P={p,s} from rfl,sum_pair ps.ne,
    show tail p={s} from one,ns,card_singleton,card_singleton] at vol
  have calcVol : (∑ x∈D,(tail x).card)=2*edgesOn G D := FiveHighParts.induced_volume G D
  change edgesOn G D=1; omega

#print axioms single_edge
end Erdos23AdjacentNine.SoleEdge15
