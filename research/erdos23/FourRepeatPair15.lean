import FourRepeatGraph15

/-! Two isolated repeated classes would cover all singleton vertices by
their neighbourhoods, leaving too many singletons with only full neighbours. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FourRepeatPair15
open private N S symN clean_repeats from Deficit85
open private Independent neighbor_independent from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem distinct_rows {a b : V} (ab : G.Adj a b) : N G a≠N G b := by
  intro e
  have loop : b∈N G b := e ▸ (G.mem_neighborFinset _ _).mpr ab
  exact G.loopless.irrefl b ((G.mem_neighborFinset _ _).mp loop)

/-- In the four-class profile there cannot be two distinct isolated
classes in a counterexample. In particular this resolves every quotient
with at most one edge. -/
theorem two_isolated_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (fun x => G.neighborFinset x)).card=15) (p : V) (dp : G.degree p=5) :
    let P := (univ.filter fun x => ∀ y,G.neighborFinset y=G.neighborFinset x → y=x)ᶜ
    (P.image (fun x => G.neighborFinset x)).card=4 → ∀ d∈P,∀ e∈P,
    G.neighborFinset d≠G.neighborFinset e → Disjoint (G.neighborFinset d) P →
    Disjoint (G.neighborFinset e) P → ∃ col : V → Bool,lossOn G univ col≤34 := by
  classical
  intro P four d dp' e ep de di ei
  by_contra bad
  let J := P.image (N G)
  let R := Pᶜ
  let L := univ.filter (fun v => G.degree v<8)
  change J.card=4 at four
  have ht := types.ge.trans' (by decide : 14≤15)
  obtain ⟨_,profile⟩ := SmallerProfiles85.remaining_profiles_85 G sat order mass cap ht p dp bad
  change ((_ = 15 ∧ _ ∧ _ ∧ P.card=J.card+7 ∧ _) ∨ (_ = 14 ∧ _)) at profile
  have pc : P.card=11 := by
    rcases profile with h|h
    · omega
    · have contra := h.1; omega
  have rc : R.card=11 := by change Pᶜ.card=11; rw [card_compl,order,pc]
  obtain ⟨lc,low,_,_⟩ := ContactBudget85.low_contact_budget_85 G sat order mass cap ht p dp bad
  change L.card=4 at lc
  change L⊆S G at low
  have full (x) (xp : x∈P) : G.degree x=8 := by
    have lim := cap x
    by_contra ne
    exact mem_compl.mp xp (low (mem_filter.mpr ⟨mem_univ _,by omega⟩))
  have alpha := (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad).le
  have bound (I : Finset V) (ind : Independent G I) : I.card≤8 :=
    (show G.IsIndepSet I from fun _ a _ b _ => ind _ a _ b).card_le_indepNum.trans alpha
  obtain ⟨a,ap,b,bp,ab⟩ : ∃ a∈P,∃ b∈P,G.Adj a b := by
    by_contra! none
    have h := bound P none
    omega
  let K := (J.erase (N G d)).erase (N G e)
  have dj : N G d∈J := mem_image_of_mem _ dp'
  have ej : N G e∈J.erase (N G d) := mem_erase.mpr ⟨de.symm,mem_image_of_mem _ ep⟩
  have kc : K.card=2 := by change ((J.erase _).erase _).card=2; rw [card_erase_of_mem ej,card_erase_of_mem dj,four]
  have inK (u) (up : u∈P) (ud : N G u≠N G d) (ue : N G u≠N G e) : N G u∈K :=
    mem_erase.mpr ⟨ue,mem_erase.mpr ⟨ud,mem_image_of_mem _ up⟩⟩
  have edgeK {u v} (up : u∈P) (vp : v∈P) (uv : G.Adj u v) : N G u∈K := by
    have vm : v∈N G u := (G.mem_neighborFinset _ _).mpr uv
    exact inK u up (fun eq => disjoint_left.mp di (eq ▸ vm : v∈N G d) vp)
      (fun eq => disjoint_left.mp ei (eq ▸ vm : v∈N G e) vp)
  have other : {N G a,N G b}=K := eq_of_subset_of_card_le
    (insert_subset (edgeK ap bp ab) (singleton_subset_iff.mpr (edgeK bp ap ab.symm)))
    (by rw [card_pair (distinct_rows G ab),kc])
  have labels {j} (jm : j∈K) : j=N G a ∨ j=N G b := by
    have h : j∈insert (N G a) {N G b} := other.symm ▸ jm
    exact (mem_insert.mp h).imp_right mem_singleton.mp
  let Q := fun j : Finset V => P.filter fun u => N G u≠j
  have large (t : V) : 8≤(Q (N G t)).card := by
    have lim := RowBound85.twin_cap_85 G sat.prop order mass cap bad t
      (P.filter fun u => N G u=N G t) (fun u um => (mem_filter.mp um).2)
    have part := card_filter_add_card_filter_not (s:=P) (fun u => N G u=N G t)
    change _+(Q (N G t)).card=P.card at part
    omega
  have ind (t s : V) (opts : ∀ j∈K,j=N G t ∨ j=N G s) : Independent G (Q (N G t)) := by
    intro u um v vm uv
    obtain ⟨up,ut⟩ := mem_filter.mp um
    obtain ⟨vp,vt⟩ := mem_filter.mp vm
    exact distinct_rows G uv (((opts _ (edgeK up vp uv)).resolve_left ut).trans
      ((opts _ (edgeK vp up uv.symm)).resolve_left vt).symm)
  have cover (x) (xr : x∈R) : x∈N G d ∨ x∈N G e := by
    by_contra! neither
    have touch (t s : V) (opts : ∀ j∈K,j=N G t ∨ j=N G s) : x∈N G s := by
      by_contra ns
      have missed (u) (um : u∈Q (N G t)) : ¬G.Adj u x := by
        intro ux
        have xu : x∈N G u := (G.mem_neighborFinset _ _).mpr ux
        have k := inK u (mem_filter.mp um).1 (fun eq => neither.1 (eq ▸ xu)) (fun eq => neither.2 (eq ▸ xu))
        exact ns (((opts _ k).resolve_left (mem_filter.mp um).2) ▸ xu)
      have ii : Independent G (insert x (Q (N G t))) := by
        intro u um v vm uv
        rcases mem_insert.mp um with rfl|uq <;> rcases mem_insert.mp vm with rfl|vq
        · exact uv.ne rfl
        · exact missed _ vq uv.symm
        · exact missed _ uq uv
        · exact ind t s opts _ uq _ vq uv
      have h := bound _ ii
      have fresh : x∉Q (N G t) := fun m => mem_compl.mp xr (mem_filter.mp m).1
      rw [card_insert_of_notMem fresh] at h
      have enough := large t
      omega
    have xb := touch a b (fun _ jm => labels jm)
    have xa := touch b a (fun _ jm => (labels jm).symm)
    exact neighbor_independent G sat.prop x a b (symN G xa) (symN G xb) ab
  let Z := N G d∩N G e
  have dr : N G d⊆R := fun _ m => mem_compl.mpr fun mp => disjoint_left.mp di m mp
  have er : N G e⊆R := fun _ m => mem_compl.mpr fun mp => disjoint_left.mp ei m mp
  have unionSize := card_le_card (Finset.union_subset dr er)
  have counts := card_union_add_card_inter (N G d) (N G e)
  change _+Z.card=_ at counts
  rw [G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree,full d dp',full e ep] at counts
  have zl : Z⊆L := by
    intro z zm
    obtain ⟨zd,ze⟩ := mem_inter.mp zm
    have clean (y) (ym : y∈N G z) : G.degree y=8 := by
      by_cases yp : y∈P
      · exact full y yp
      rcases cover y (mem_compl.mpr yp) with yd|ye
      · exact (neighbor_independent G sat.prop d z y zd yd ((G.mem_neighborFinset _ _).mp ym)).elim
      · exact (neighbor_independent G sat.prop e z y ze ye ((G.mem_neighborFinset _ _).mp ym)).elim
    have zs : z∈S G := by simpa only [R,P,compl_compl] using dr zd
    have nz : G.degree z≠8 := fun dz => clean_repeats G sat.prop order cap alpha z dz clean zs
    have lim := cap z
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  have h := card_le_card zl
  omega

#print axioms two_isolated_cut_85
end Erdos23AdjacentNine.FourRepeatPair15
