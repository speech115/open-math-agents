import OuterRows15
open SimpleGraph Finset
open scoped Classical
namespace Erdos23AdjacentNine.TwoOmissions15
open private N symN from Deficit85
open private mask neighbor_independent Independent from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem same_side {x u v : V} (eq : N G v=N G u) (m : u∈N G x) : v∈N G x := by
  have q := symN G m
  rw [←eq] at q
  exact symN G q

/-- In a bipartite graph on two five-sets, compare two maximal independent
rows of sizes eight and five. If a singleton omitted from the first row
has three neighbours in the wings, these rows cannot coexist. -/
theorem incompatible (tri : G.CliqueFree 3) (L R : Finset V) (il : Independent G L) (ir : Independent G R)
    (lr : Disjoint L R) (lc : L.card=5) (rc : R.card=5) (h p : V)
    (hw : N G h⊆L∪R) (pw : N G p⊆L∪R) (dh : G.degree h=8) (dp : G.degree p=5)
    (dom : ∀ y∈(L∪R)\N G p,∃ z∈N G p,G.Adj y z)
    (lh : 0<(mask G L p).card) (rh : 0<(mask G R p).card)
    (stableL : ∀ x∈L,∀ v,N G v=N G x → v∈L) (stableR : ∀ x∈R,∀ v,N G v=N G x → v∈R)
    (degree : ∀ x∈(L∪R)\N G h,(∀ v,N G v=N G x → v=x) → (mask G (L∪R) x).card=3) : False := by
  classical
  let W := L∪R
  let Z := W\N G p
  let M := W\N G h
  have wc : W.card=10 := by rw [show W=L∪R from rfl,card_union_of_disjoint lr,lc,rc]
  have zc : Z.card=5 := by rw [show Z=W\N G p from rfl,card_sdiff_of_subset pw,wc,G.card_neighborFinset_eq_degree,dp]
  have mc : M.card=2 := by rw [show M=W\N G h from rfl,card_sdiff_of_subset hw,wc,G.card_neighborFinset_eq_degree,dh]
  obtain ⟨u,v,ne,pair⟩ := card_eq_two.mp mc
  have um : u∈M := pair.symm ▸ mem_insert_self u _
  have vm : v∈M := pair.symm ▸ mem_insert_of_mem (mem_singleton_self v)
  have fixed {x y} (xm : x∈M) (eq : N G y=N G x) : y∈M := by
    obtain ⟨xw,xh⟩ := mem_sdiff.mp xm
    refine mem_sdiff.mpr ⟨?_,fun yh => xh (same_side G eq.symm yh)⟩
    rcases mem_union.mp xw with xl|xr
    · exact mem_union_left _ (stableL x xl y eq)
    · exact mem_union_right _ (stableR x xr y eq)
  have distinct {i j} (m : M={i,j}) (different : N G i≠N G j) : ∀ y,N G y=N G i → y=i := by
    intro y eq
    have iy : y∈M := fixed (m.symm ▸ mem_insert_self i _) eq
    rcases mem_insert.mp (m ▸ iy : y∈{i,j}) with e|e
    · exact e
    · exact (different ((mem_singleton.mp e ▸ eq : N G j=N G i).symm)).elim
  have witness (x) (xz : x∈Z) (xm : x∉M) : ∃ y∈M,y∈N G p ∧ G.Adj x y := by
    obtain ⟨y,yp,xy⟩ := dom x xz
    have hx : x∈N G h := by by_contra no; exact xm (mem_sdiff.mpr ⟨(mem_sdiff.mp xz).1,no⟩)
    exact ⟨y,mem_sdiff.mpr ⟨pw yp,fun hy => neighbor_independent G tri h x y hx hy xy⟩,yp,xy⟩
  have both {i j} (m : M={i,j}) (off : j∉N G p) : False := by
    have im : i∈M := m.symm ▸ mem_insert_self i _
    have outside : ¬Z⊆M := fun sub => by have l := card_le_card sub; omega
    obtain ⟨x,xz,xm⟩ := not_subset.mp outside
    obtain ⟨y,ym,yp,_⟩ := witness x xz xm
    have pick {t} (tm : t∈M) (tp : t∈N G p) : t=i :=
      (mem_insert.mp (m ▸ tm : t∈{i,j})).resolve_right (fun h => off ((show t=j from mem_singleton.mp h) ▸ tp))
    have ip : i∈N G p := pick ym yp ▸ yp
    have diff : N G i≠N G j := fun eq => off (same_side G eq.symm ip)
    have cnt := degree i im (distinct m diff)
    have cover : Z⊆insert j (mask G W i) := by
      intro z zm
      by_cases hit : z∈M
      · rcases mem_insert.mp (m ▸ hit : z∈{i,j}) with e|e
        · exact ((mem_sdiff.mp zm).2 (e.symm ▸ ip)).elim
        · exact mem_insert.mpr (.inl (mem_singleton.mp e))
      · obtain ⟨t,tm,tp,zt⟩ := witness z zm hit
        have zi : G.Adj z i := pick tm tp ▸ zt
        exact mem_insert_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr zi.symm,(mem_sdiff.mp zm).1⟩)
    have lim := (card_le_card cover).trans (card_insert_le ..)
    change (mask G W i).card=3 at cnt
    omega
  have rev : M={v,u} := pair.trans (pair_comm u v)
  have up : u∈N G p := by by_contra off; exact both rev off
  have vp : v∈N G p := by by_contra off; exact both pair off
  have cover : Z=mask G W u∪mask G W v := by
    ext x
    constructor
    · intro xz
      have off : x∉M := by
        intro xm
        rcases mem_insert.mp (pair ▸ xm : x∈{u,v}) with e|e
        · exact (mem_sdiff.mp xz).2 (e.symm ▸ up)
        · exact (mem_sdiff.mp xz).2 ((mem_singleton.mp e).symm ▸ vp)
      obtain ⟨y,ym,_,xy⟩ := witness x xz off
      have q := (G.mem_neighborFinset _ _).mpr xy.symm
      rcases mem_insert.mp (pair ▸ ym : y∈{u,v}) with e|e
      · exact mem_union_left _ (mem_inter.mpr ⟨e ▸ q,(mem_sdiff.mp xz).1⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨mem_singleton.mp e ▸ q,(mem_sdiff.mp xz).1⟩)
    · intro m
      have blocked {y} (yp : y∈N G p) (xy : x∈mask G W y) : x∈Z :=
        mem_sdiff.mpr ⟨(mem_inter.mp xy).2,fun xp => neighbor_independent G tri p y x yp xp ((G.mem_neighborFinset _ _).mp (mem_inter.mp xy).1)⟩
      exact (mem_union.mp m).elim (blocked up) (blocked vp)
  have acrossL {x} (xl : x∈L) : mask G W x⊆R := fun y ym =>
    (mem_union.mp (mem_inter.mp ym).2).resolve_left (fun yl => il x xl y yl ((G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1))
  have acrossR {x} (xr : x∈R) : mask G W x⊆L := fun y ym =>
    (mem_union.mp (mem_inter.mp ym).2).resolve_right (fun yr => ir x xr y yr ((G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1))
  have notSide (T : Finset V) (tc : T.card=5) (hit : 0<(mask G T p).card) (sub : Z⊆T) : False := by
    have eq := eq_of_subset_of_card_le sub (tc.trans zc.symm).le
    obtain ⟨w,wm⟩ := card_pos.mp hit
    exact (mem_sdiff.mp (eq.symm ▸ (mem_inter.mp wm).2 : w∈Z)).2 (mem_inter.mp wm).1
  have off (di : N G u≠N G v) (sep : Disjoint (mask G W u) (mask G W v)) : False := by
    have du := degree u um (distinct pair di)
    have dv := degree v vm (distinct rev di.symm)
    rw [cover,card_union_of_disjoint sep,du,dv] at zc
    omega
  rcases mem_union.mp (mem_sdiff.mp um).1 with ul|ur <;> rcases mem_union.mp (mem_sdiff.mp vm).1 with vl|vr
  · exact notSide R rc rh (cover.symm ▸ union_subset (acrossL ul) (acrossL vl))
  · exact off (fun eq => Finset.disjoint_left.mp lr (stableL u ul v eq.symm) vr) (lr.symm.mono (acrossL ul) (acrossR vr))
  · exact off (fun eq => Finset.disjoint_left.mp lr vl (stableR u ur v eq.symm)) (lr.mono (acrossR ur) (acrossL vl))
  · exact notSide L lc lh (cover.symm ▸ union_subset (acrossR ur) (acrossR vr))

#print axioms incompatible
end Erdos23AdjacentNine.TwoOmissions15
