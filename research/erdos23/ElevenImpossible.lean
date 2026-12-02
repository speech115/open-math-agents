import ElevenFinish
open SimpleGraph Finset
namespace Erdos23AdjacentNine
namespace ElevenBalanced

open private ElevenBalanced.no_isolated_model from ElevenFinish
open private ElevenUnbalanced.balance_model from ElevenUnbalanced
open private mask residual_edge_frame Independent independent_zero volume_union internal_sum
  FiveHighParts.induced_volume neighbor_independent from AdjacentNine
open private DenseThirteen.holes DenseThirteen.count_holes from Thirteen
open private SquareHoles.neighbor_size SquareHoles.gaps from SquareHoles
open private PairCharge.profile PairCharge.possible from PairCharge

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem twoSix : ∀ (dp dq : Fin 3) (a c k l : Fin 7),
    PairCharge.possible dp.val dq.val 3 7 2 6 2 a.val c.val k.val l.val=false := by
  intro dp dq; fin_cases dp <;> fin_cases dq <;> decide +kernel

open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The unique missing edge of K(2,6) minus an edge cannot have the required
common neighbor. A residual neighborhood meeting both parts lies in that pair. -/
private theorem exclude_two_six (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    ∀ P Q : Finset V,P∪Q=F → Disjoint P Q → P.card=2 → Q.card=6 →
      Independent G P → Independent G Q → (DenseThirteen.holes G P Q).card≠1 := by
  classical
  intro F P Q join sep pc qc ip iq one
  obtain ⟨⟨p,q⟩,unique⟩ := card_eq_one.mp one
  have member : (p,q)∈DenseThirteen.holes G P Q := unique ▸ mem_singleton_self _
  obtain ⟨pair,gap⟩ := mem_filter.mp member
  obtain ⟨pm,qm⟩ := mem_product.mp pair
  have only (i j) (hi : i∈P) (hj : j∈Q) (off : ¬G.Adj i j) : i=p ∧ j=q := by
    have h : (i,j)∈DenseThirteen.holes G P Q := mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,off⟩
    rw [unique,mem_singleton] at h
    exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
  have gp : SquareHoles.gaps G Q p={q} := by
    ext j; constructor
    · intro h
      obtain ⟨hj,off⟩ := mem_sdiff.mp h
      exact mem_singleton.mpr (only p j pm hj (fun e => off ((G.mem_neighborFinset _ _).mpr e))).2
    · intro h
      have eq := mem_singleton.mp h
      exact eq ▸ mem_sdiff.mpr ⟨qm,fun e => gap ((G.mem_neighborFinset _ _).mp e)⟩
  have gq : SquareHoles.gaps G P q={p} := by
    ext i; constructor
    · intro h
      obtain ⟨hi,off⟩ := mem_sdiff.mp h
      exact mem_singleton.mpr (only i q hi qm (fun e => off ((G.mem_neighborFinset _ _).mpr e.symm))).1
    · intro h
      have eq := mem_singleton.mp h
      exact eq ▸ mem_sdiff.mpr ⟨pm,fun e => gap ((G.mem_neighborFinset _ _).mp e).symm⟩
  have pd := SquareHoles.neighbor_size G P Q F join sep ip pm
  have qd := SquareHoles.neighbor_size G Q P F ((union_comm ..).trans join) sep.symm iq qm
  rw [gp,card_singleton,qc] at pd
  rw [gq,card_singleton,pc] at qd
  have degP : (mask G F p).card=5 := Nat.add_right_cancel (show (mask G F p).card+1=5+1 from pd)
  have degQ : (mask G F q).card=1 := Nat.add_right_cancel (show (mask G F q).card+1=1+1 from qd)
  let J := mask G F
  have decomposition (x) : J x⊆P ∨ J x⊆Q ∨ J x⊆{p,q} := by
    by_cases hP : J x⊆P
    · exact Or.inl hP
    by_cases hQ : J x⊆Q
    · exact Or.inr (Or.inl hQ)
    obtain ⟨a,ax,an⟩ := not_subset.mp hQ
    obtain ⟨b,bx,bn⟩ := not_subset.mp hP
    have sides (y) (h : y∈J x) : y∈P ∨ y∈Q := mem_union.mp (join.symm ▸ (mem_inter.mp h).2)
    have ap := (sides a ax).resolve_right an
    have bq := (sides b bx).resolve_left bn
    have free (i j) (im : i∈J x) (jm : j∈J x) :=
      neighbor_independent G sat.prop x i j (mem_inter.mp im).1 (mem_inter.mp jm).1
    right; right; intro y ym
    rcases sides y ym with yp|yq
    · exact mem_insert.mpr (Or.inl (only y b yp bq (free y b ym bx)).1)
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (only a y ap yq (free a y ax ym)).2))
  have narrow (x) (h : J x⊆({p,q}:Finset V)) : (J x).card≤2 :=
    (card_le_card h).trans (by simp [card_pair (show p≠q from fun e => Finset.disjoint_left.mp sep pm (e.symm ▸ qm))])
  have inRow (x y) (ym : y∈F) (xy : G.Adj x y) : y∈J x := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy,ym⟩
  have pF : p∈F := join ▸ mem_union_left _ pm
  have qF : q∈F := join ▸ mem_union_right _ qm
  have pN : p∉Q := fun h => Finset.disjoint_left.mp sep pm h
  have wp (x) (xp : G.Adj x p) : (J x).card≤2 := by
    rcases decomposition x with s|s|s
    · exact (card_le_card s).trans_eq pc
    · exact (pN (s (inRow x p pF xp))).elim
    · exact narrow x s
  have wq (x) (_ : G.Adj x q) : (J x).card≤6 := by
    rcases decomposition x with s|s|s
    · exact (card_le_card s).trans (by omega)
    · exact (card_le_card s).trans_eq qc
    · exact (narrow x s).trans (by decide)
  obtain ⟨dp,dq,a,c,k,l,ok⟩ := PairCharge.profile G sat order mass cap uv du dv F rfl P Q join sep ip iq pm qm gap
    2 6 2 wp wq (fun x h _ => wp x h)
  rw [degP,degQ,twoSix dp dq a c k l] at ok
  contradiction

/-- The eight common nonneighbors of adjacent degree-seven vertices in a
maximal triangle-free 22-vertex graph of size 86 and maximum degree eight
cannot span exactly eleven edges. -/
theorem adjacent_sevens_eleven_impossible_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card≠11 := by
  classical
  intro F size
  have fc : F.card=8 := (residual_edge_frame G sat.prop order cap uv du dv).1
  have noFour (P : Finset V) (sub : P⊆F) (four : P.card=4) (ip : Independent G P) (iq : Independent G (F\P)) : False :=
    ElevenBalanced.no_isolated_model G sat order mass cap uv du dv
      (adjacent_sevens_eleven_balanced_shape_86 G sat order mass cap uv du dv size P sub four ip iq)
  have small (P Q : Finset V) (join : P∪Q=F) (sep : Disjoint P Q) (ip : Independent G P) (iq : Independent G Q)
      (le : P.card≤Q.card) : False := by
    have sub : P⊆F := join ▸ subset_union_left
    have Qeq : F\P=Q := by
      ext x
      rw [←join,mem_sdiff,mem_union]
      exact ⟨fun h => h.1.resolve_left h.2,fun h => ⟨Or.inr h,fun m => Finset.disjoint_left.mp sep m h⟩⟩
    have count := card_union_of_disjoint sep
    rw [join,fc] at count
    have c4 : P.card≠4 := fun e => noFour P sub e ip (Qeq.symm ▸ iq)
    have c3 : P.card≠3 := by
      intro three
      obtain ⟨e,adj⟩ := ElevenUnbalanced.adjacent_sevens_eleven_three_five_86 G sat order mass cap uv du dv size P sub three ip (Qeq.symm ▸ iq)
      obtain ⟨T,tf,four,pf,qf⟩ := ElevenUnbalanced.balance_model G F e adj
      exact noFour T tf four pf qf
    have inside := volume_union G P Q sep
    have vol := FiveHighParts.induced_volume G F
    change (∑ x∈F,(mask G F x).card)=2*(G.induce (F:Set V)).edgeFinset.card at vol
    rw [join,vol,size,independent_zero G P ip,independent_zero G Q iq] at inside
    have holes := DenseThirteen.count_holes G P Q
    rw [internal_sum G P Q] at holes
    have upper : P.card≤2 := by omega
    interval_cases k : P.card
    · omega
    · omega
    · have six : Q.card=6 := by omega
      rw [six] at holes
      apply exclude_two_six G sat order mass cap uv du dv P Q join sep k six ip iq
      omega
  obtain ⟨color,proper⟩ := ElevenBipartite.adjacent_sevens_eleven_bipartite_86 G sat order mass cap uv du dv size
  let side (b : Bool) := F.filter (fun x => color x=b)
  have join : side true∪side false=F := by ext x; cases h : color x <;> simp [side,h]
  have sep : Disjoint (side true) (side false) := Finset.disjoint_left.mpr (by
    intro x xt xf; exact Bool.noConfusion ((mem_filter.mp xt).2.symm.trans (mem_filter.mp xf).2))
  have ind (b) : Independent G (side b) := fun i im j jm ij =>
    proper i (mem_filter.mp im).1 j (mem_filter.mp jm).1 ij ((mem_filter.mp im).2.trans (mem_filter.mp jm).2.symm)
  by_cases h : (side true).card≤(side false).card
  · exact small _ _ join sep (ind true) (ind false) h
  · exact small _ _ ((union_comm ..).trans join) sep.symm (ind false) (ind true) (le_of_not_ge h)
#print axioms adjacent_sevens_eleven_impossible_86
end ElevenBalanced
end Erdos23AdjacentNine
