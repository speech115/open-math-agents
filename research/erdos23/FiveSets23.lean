import TwentyThreeExterior85

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FiveSets23
open FiveTotals16 (edgesOn)
open private mask Independent mask_disjoint neighbor_independent FiveHighParts.induced_volume from AdjacentNine
open private DenseExterior85.zero from DenseExterior85
open private crosses from SixBipartition16
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Edges incident to an independent set count its exterior degrees once. -/
theorem independent_volume (B P : Finset V) (sub : P⊆B) (ind : Independent G P) :
    edgesOn G (B\P)+(∑ x∈P,(mask G B x).card)=edgesOn G B := by
  classical
  let Q := B\P
  have cov : P∪Q=B := union_sdiff_of_subset sub
  have sep : Disjoint P Q := disjoint_sdiff_self_right
  have eq := PairTransversal15.edge_union G Q P sep.symm
  rw [union_comm Q P,cov,DenseExterior85.zero G _ ind,add_zero] at eq
  exact (sum_congr rfl (fun x hx => congrArg Finset.card (cov ▸ crosses G P Q ind x hx))) ▸ eq.symm

/-- In an exterior with at most 23 edges of minimum degree four, independent sets have
at most five vertices. In particular every exterior neighbourhood has at most five. -/
theorem small_of_le {B : Finset V} (mass : edgesOn G B≤23) (floor : ∀ x∈B,4≤(mask G B x).card)
    (P : Finset V) (sub : P⊆B) (ind : Independent G P) : P.card≤5 := by
  have eq := independent_volume G B P sub ind
  have b := sum_le_sum (s:=P) (fun x hx => floor x (sub hx))
  rw [sum_const,Nat.nsmul_eq_mul] at b
  omega

theorem small {B : Finset V} (mass : edgesOn G B=23) (floor : ∀ x∈B,4≤(mask G B x).card)
    (P : Finset V) (sub : P⊆B) (ind : Independent G P) : P.card≤5 :=
  small_of_le G mass.le floor P sub ind

/-- Distinct independent five-sets in an eleven-vertex triangle-free
exterior with at most 23 edges and minimum degree four are disjoint. -/
theorem disjoint_five_of_le (tri : G.CliqueFree 3) {B P Q : Finset V} (size : B.card=11)
    (mass : edgesOn G B≤23) (floor : ∀ x∈B,4≤(mask G B x).card) (pb : P⊆B) (qb : Q⊆B)
    (ip : Independent G P) (iq : Independent G Q) (pc : P.card=5) (qc : Q.card=5)
    (ne : P≠Q) : Disjoint P Q := by
  classical
  let C := P∩Q
  let W := P∪Q
  let Z := B\W
  have wb : W⊆B := union_subset pb qb
  have sep : Disjoint W Z := disjoint_sdiff_self_right
  have cov : W∪Z=B := union_sdiff_of_subset wb
  have n : W.card+C.card=P.card+Q.card := card_union_add_card_inter P Q
  have nz : Z.card=B.card-W.card := card_sdiff_of_subset wb
  have proper : P.card<W.card := by
    apply card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left,?_⟩)
    intro eq; apply ne.symm
    exact eq_of_subset_of_card_le (show Q⊆P from eq.symm ▸ (subset_union_right : Q⊆W)) (by omega)
  have avoid {x y} (xw : x∈W) (yc : y∈C) : ¬G.Adj x y := by
    rcases mem_union.mp xw with xp|xq
    · exact ip x xp y (mem_inter.mp yc).1
    · exact iq x xq y (mem_inter.mp yc).2
  have edge : ∃ x∈W,∃ y∈W,G.Adj x y := by
    by_contra! ind
    have bound := small_of_le G mass floor W wb ind
    omega
  obtain ⟨x,xw,y,yw,xy⟩ := edge
  have cb : C⊆B := subset_trans inter_subset_left pb
  have incl {v} (vw : v∈W) : mask G B v⊆B\C := fun _ h => mem_sdiff.mpr ⟨(mem_inter.mp h).2,
    fun tc => avoid vw tc ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1)⟩
  have count := card_le_card (union_subset (incl xw) (incl yw))
  rw [card_union_of_disjoint (mask_disjoint G tri B xy),card_sdiff_of_subset cb] at count
  have dx := floor x (wb xw); have dy := floor y (wb yw)
  by_contra no
  obtain ⟨v,vp,vq⟩ := not_disjoint_iff.mp no
  have vc : v∈C := mem_inter.mpr ⟨vp,vq⟩
  have only : mask G B v⊆Z := fun _ h => mem_sdiff.mpr ⟨(mem_inter.mp h).2,fun zw =>
    avoid zw vc ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1).symm⟩
  have dv := floor v (pb vp); have zv := card_le_card only
  have c3 : C.card=3 := by omega
  have z4 : Z.card=4 := by omega
  have eq : mask G B v=Z := eq_of_subset_of_card_le only (by omega)
  have iz : Independent G Z := fun i hi j hj => neighbor_independent G tri v i j
    (mem_inter.mp (eq.symm ▸ hi : i∈mask G B v)).1 (mem_inter.mp (eq.symm ▸ hj : j∈mask G B v)).1
  let R := Q\P
  have pr : Disjoint P R := disjoint_sdiff_self_right
  have cover : P∪R=W := by ext i; simp only [W,R,mem_union,mem_sdiff]; tauto
  have ir : Independent G R := fun i hi j hj => iq i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).1
  have rc := card_union_of_disjoint pr
  rw [cover] at rc
  have p2 := card_sdiff_add_card_inter P Q
  change (P\Q).card+C.card=P.card at p2
  have bnd (w) (wr : w∈R) : (mask G P w).card≤(P\Q).card := by
    apply card_le_card; intro j h
    exact mem_sdiff.mpr ⟨(mem_inter.mp h).2,fun jq => iq w (mem_sdiff.mp wr).1 j jq
      ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1)⟩
  have upper := sum_le_sum bnd
  rw [sum_const,Nat.nsmul_eq_mul,show R.card=2 by omega,show (P\Q).card=2 by omega] at upper
  have e := PairTransversal15.edge_union G P R pr
  rw [cover,DenseExterior85.zero G P ip,DenseExterior85.zero G R ir] at e
  have volW := sum_le_sum (s:=W) (fun t ht => floor t (wb ht))
  rw [sum_const,Nat.nsmul_eq_mul] at volW
  have vol : (∑ t∈B,(mask G B t).card)=2*edgesOn G B := FiveHighParts.induced_volume G B
  have sums := sum_union (f:=fun t => (mask G B t).card) sep
  rw [cov,vol] at sums
  have dz : B\Z=W := by rw [←cov,union_comm W Z]; exact union_sdiff_cancel_left sep.symm
  have all := independent_volume G B Z sdiff_subset iz
  rw [dz] at all
  omega

theorem disjoint_five (tri : G.CliqueFree 3) {B P Q : Finset V} (size : B.card=11)
    (mass : edgesOn G B=23) (floor : ∀ x∈B,4≤(mask G B x).card) (pb : P⊆B) (qb : Q⊆B)
    (ip : Independent G P) (iq : Independent G Q) (pc : P.card=5) (qc : Q.card=5)
    (ne : P≠Q) : Disjoint P Q :=
  disjoint_five_of_le G tri size mass.le floor pb qb ip iq pc qc ne

#print axioms small_of_le
#print axioms disjoint_five_of_le
#print axioms independent_volume
#print axioms small
#print axioms disjoint_five
end Erdos23AdjacentNine.FiveSets23
