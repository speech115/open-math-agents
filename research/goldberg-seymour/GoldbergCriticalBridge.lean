import ChallengeDeps
import OMAReductions.R_opg_goldbergs_conjecture_R1

/-!
# From the Trellis Goldberg–Seymour bound to the critical-edge witness

`ChallengeDeps` is the comparator interface from wpegden/goldberg_seymour,
tag `comparator-checked-cycle-921` (a95df0909d0b64b5d5a5cf207ee7ceef7cc683fa).
The only external theorem needed by
`from_trellis_bound` is its published `ThmGS` on the graph with edge type
`↥F`. The remaining counting argument works directly on the desk's edge type.
With Trellis's checked `Solution` module imported, the proof term for the
desk is `GoldbergCriticalBridge.from_trellis_bound (fun G => ThmGS G)`.
-/
namespace GoldbergCriticalBridge
open Finset
open scoped Classical
noncomputable section

variable {V E : Type} [DecidableEq V] [DecidableEq E]
variable (ends : E → Sym2 V)

def ProperOn {k : ℕ} (A : Finset E) (c : E → Fin k) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (∃ v, v ∈ ends a ∧ v ∈ ends b) → c a ≠ c b

def inside (A : Finset E) (S : Finset V) := A.filter fun a => ∀ v ∈ ends a, v ∈ S

omit [DecidableEq E] in
private lemma matching_bound {k : ℕ} {A : Finset E} {S : Finset V} {c : E → Fin k}
    (loopless : ∀ e, ¬ (ends e).IsDiag) (proper : ProperOn ends A c)
    {M : Finset E} (sub : M ⊆ A) (internal : ∀ a ∈ M, ∀ v ∈ ends a, v ∈ S)
    (i : Fin k) (color : ∀ a ∈ M, c a=i) : 2*M.card≤S.card := by
  let covered := M.biUnion fun a => (ends a).toFinset
  have eq : covered.card = 2*M.card := by
    dsimp [covered]
    rw [card_biUnion]
    · simp only [show ∀ a, (ends a).toFinset.card=2 from fun a => Sym2.card_toFinset_of_not_isDiag _ (loopless a), sum_const, smul_eq_mul]
      ring
    · intro a ha b hb hab
      rw [Function.onFun,disjoint_left]
      intro v hva hvb
      exact proper a (sub ha) b (sub hb) hab ⟨v,Sym2.mem_toFinset.mp hva,Sym2.mem_toFinset.mp hvb⟩
        ((color a ha).trans (color b hb).symm)
  have within : covered ⊆ S := by
    intro v hv
    obtain ⟨a,ha,hv⟩ := mem_biUnion.mp hv
    exact internal a ha v (Sym2.mem_toFinset.mp hv)
  exact eq ▸ card_le_card within

omit [DecidableEq E] in
lemma density_bound_of_coloring {k : ℕ} {A : Finset E} {S : Finset V} {c : E → Fin k}
    (loopless : ∀ e, ¬ (ends e).IsDiag) (proper : ProperOn ends A c)
    (internal : ∀ a ∈ A, ∀ v ∈ ends a, v ∈ S) : A.card ≤ k*(S.card/2) := by
  rw [card_eq_sum_card_fiberwise (f:=c) (t:=univ) (fun _ _ => mem_univ _)]
  calc
    _ ≤ ∑ _i : Fin k, S.card/2 := by
      apply sum_le_sum
      intro i _
      have := matching_bound ends loopless proper (filter_subset _ A)
        (fun a ha => internal a (mem_filter.mp ha).1) i (fun a ha => (mem_filter.mp ha).2)
      omega
    _ = _ := by simp

/-- A strictly overfull set in an edge-critical graph contains both ends
of EVERY critical edge. An edge outside it could otherwise be deleted. -/
theorem contains_critical_edges {k : ℕ} {F : Finset E} {S : Finset V}
    (loopless : ∀ e, ¬ (ends e).IsDiag)
    (critical : ∀ d ∈ F, ∃ c : E → Fin k, ProperOn ends (F.erase d) c)
    (overfull : k*(S.card/2)<(inside ends F S).card) :
    ∀ a ∈ F, ∀ v ∈ ends a, v ∈ S := by
  intro d hd v hv
  by_contra outside
  obtain ⟨c,hc⟩ := critical d hd
  have sub : inside ends F S ⊆ F.erase d := by
    intro a ha
    obtain ⟨hF,hS⟩ := mem_filter.mp ha
    refine mem_erase.mpr ⟨?_,hF⟩
    rintro rfl; exact outside (hS v hv)
  have proper : ProperOn ends (inside ends F S) c :=
    fun a ha b hb => hc a (sub ha) b (sub hb)
  exact (not_lt_of_ge (density_bound_of_coloring ends loopless proper
    (fun a ha => (mem_filter.mp ha).2))) overfull

/-- In every colouring after an internal edge is deleted, all k classes
attain the matching bound. Each colour consequently misses at most one vertex. -/
theorem saturation {k : ℕ} {F : Finset E} {S : Finset V} {e : E} {c : E → Fin k}
    (loopless : ∀ e, ¬ (ends e).IsDiag) (he : e∈F) (proper : ProperOn ends (F.erase e) c)
    (internal : ∀ a ∈ F, ∀ v ∈ ends a, v ∈ S) (overfull : k*(S.card/2)<F.card) :
    ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ∀ i : Fin k,
      (∃ a ∈ F.erase e, u ∈ ends a ∧ c a=i) ∨ (∃ a ∈ F.erase e, v ∈ ends a ∧ c a=i) := by
  let A := F.erase e
  let M (i : Fin k) := A.filter fun a => c a=i
  have match_bound (i : Fin k) : 2*(M i).card ≤ S.card :=
    matching_bound ends loopless proper (filter_subset _ A)
      (fun a ha => internal a (mem_erase.mp (mem_filter.mp ha).1).2) i
      (fun a ha => (mem_filter.mp ha).2)
  have sum_eq : A.card=∑ i, (M i).card :=
    card_eq_sum_card_fiberwise (f:=c) (t:=univ) (fun _ _ => mem_univ _)
  have total : k*(S.card/2)≤A.card := by
    have := card_erase_of_mem he
    dsimp [A]; omega
  have sat (i : Fin k) : (M i).card=S.card/2 := by
    have upper := match_bound i
    by_contra ne
    have strict : (∑ j, (M j).card) < ∑ _j : Fin k, S.card/2 := by
      apply sum_lt_sum (fun j _ => by have := match_bound j; omega)
      exact ⟨i,mem_univ _,by omega⟩
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at strict
    omega
  intro u hu v hv huv i
  by_contra! absent
  have covers : ∀ a ∈ M i, ∀ w ∈ ends a, w ∈ (S.erase u).erase v := by
    intro a ha w hw
    obtain ⟨hA,hi⟩ := mem_filter.mp ha
    have hF := (mem_erase.mp hA).2
    apply mem_erase.mpr
    refine ⟨?_,mem_erase.mpr ⟨?_,internal a hF w hw⟩⟩
    · rintro rfl; exact absent.2 a hA hw hi
    · rintro rfl; exact absent.1 a hA hw hi
  have two := matching_bound ends loopless proper (filter_subset _ A) covers i
    (fun a ha => (mem_filter.mp ha).2)
  have vmem := mem_erase.mpr ⟨huv.symm,hv⟩
  rw [sat,card_erase_of_mem vmem,card_erase_of_mem hu] at two
  have two_le := one_lt_card.mpr ⟨u,hu,v,hv,huv⟩
  omega

variable [Fintype V]

omit [DecidableEq V] in
/-- A colouring of the critical edge subtype can be extended arbitrarily
outside that subtype. This also allows the graph to have isolated vertices. -/
private lemma extract_coloring {k : ℕ} {F : Finset E}
    (G : LooplessMultigraph V F) (hends : ∀ a : F, G.ends a = ends a)
    (hk : 0<k) (bound : ChromaticIndex G ≤ k) : ∃ c : E → Fin k, ProperOn ends F c := by
  classical
  obtain ⟨φ,hφ,full⟩ : HasKEdgeColoring G (ChromaticIndex G) := Nat.find_spec (ColoringExists G)
  choose f hf using full
  let c (e : E) : Fin k := if h : e∈F then Fin.castLE bound (f ⟨e,h⟩) else ⟨0,hk⟩
  refine ⟨c,?_⟩
  intro a ha b hb hab adj eq
  have same : f ⟨a,ha⟩ = f ⟨b,hb⟩ := by
    apply Fin.ext
    simpa [c,ha,hb] using congrArg Fin.val eq
  have adjacent : AdjacentEdges G ⟨a,ha⟩ ⟨b,hb⟩ := by
    simpa only [AdjacentEdges,Incident,hends] using adj
  exact hφ (fun eq => hab (congrArg Subtype.val eq)) adjacent (hf ⟨a,ha⟩)
    ((hf ⟨b,hb⟩).trans (congrArg some same.symm))

omit [DecidableEq E] in
private lemma subtype_count {F : Finset E} {T : Finset F} {A : Finset E}
    (sub : A ⊆ F) (mem : ∀ a : F, a ∈ T ↔ a.val ∈ A) : T.card=A.card := by
  apply card_bij (fun a _ => a.val)
  · exact fun a h => (mem a).mp h
  · exact fun a _ b _ h => Subtype.ext h
  · intro a ha
    exact ⟨⟨a,sub ha⟩,(mem _).mpr ha,rfl⟩

omit [DecidableEq E] in
private lemma filtered_subtype_count (F : Finset E) (p : E → Prop)
    (dp : DecidablePred p) (df : DecidablePred (fun a : F => p a.val)) :
    (@Finset.filter F (fun a => p a.val) df univ).card=(@Finset.filter E p dp F).card := by
  apply subtype_count (@Finset.filter_subset E p dp F)
  intro a
  rw [@Finset.mem_filter _ _ df, @Finset.mem_filter _ _ dp]
  simp [a.property]

/-- If every eligible odd set respects integer matching capacity, the
rational odd-set density and its natural ceiling are at most k. -/
private lemma density_cap {V' E' : Type} [Fintype V'] [Fintype E']
    (G : LooplessMultigraph V' E') (k : ℕ)
    (cap : ∀ U : Finset V', EligibleOddSet U →
      (InternalEdges G U).card ≤ k*(U.card/2)) : DensityCeil G ≤ k := by
  classical
  apply Nat.ceil_le.mpr
  unfold Density
  apply Finset.max'_le
  intro val hval
  rcases mem_insert.mp hval with rfl | hv
  · positivity
  obtain ⟨U,hU,rfl⟩ := mem_image.mp hv
  have elig := (mem_filter.mp hU).2
  have ⟨hthree,par⟩ := elig
  have half : U.card = 2*(U.card/2)+1 := by rcases par with ⟨i,hi⟩; omega
  have positive : 0<(U.card : ℚ)-1 := by
    apply sub_pos.mpr
    exact_mod_cast (show (1:ℕ)<U.card by omega)
  apply (div_le_iff₀ positive).mpr
  have cn : (2:ℚ)*(InternalEdges G U).card ≤ (k:ℚ)*(2*(U.card/2 : ℕ)) := by
    exact_mod_cast (show 2*(InternalEdges G U).card ≤ k*(2*(U.card/2)) by
      nlinarith only [cap U elig])
  have ch : (U.card:ℚ)=2*((U.card/2:ℕ):ℚ)+1 := by exact_mod_cast half
  nlinarith only [cn,congrArg (fun x : ℚ => (k:ℚ)*x) ch]

variable [Fintype E]

set_option maxHeartbeats 600000 in
/-- The published inequality on the restricted graph forces an overfull
odd vertex set. No full-graph declaration from the catalogue is used. -/
theorem exists_overfull {k : ℕ} {F : Finset E}
    (loopless : ∀ a, ¬ (ends a).IsDiag)
    (hdeg : ∀ v : V, (univ.filter fun e => v∈ends e).card+1≤k)
    (hk : 0<k) (no : ¬ ∃ c : E → Fin k, ProperOn ends F c)
    (bound : ∀ G : LooplessMultigraph V F,
      ChromaticIndex G ≤ max (MaximumDegree G+1) (DensityCeil G)) :
    ∃ U : Finset V, EligibleOddSet U ∧ k*(U.card/2)<(inside ends F U).card := by
  classical
  let G : LooplessMultigraph V F := ⟨fun e => ends e,fun e v eq =>
    loopless e (eq ▸ Sym2.mk_isDiag_iff.mpr (rfl : v=v))⟩
  by_contra! none
  have degree (v : V) : Degree G v+1 ≤ k := by
    have eq : Degree G v = (F.filter fun a => v ∈ ends a).card := by
      exact filtered_subtype_count F (fun a => v ∈ ends a) _ _
    rw [eq]
    exact (Nat.add_le_add_right (card_le_card (filter_subset_filter (fun a => v ∈ ends a)
      (subset_univ F))) 1).trans (hdeg v)
  have degmax : MaximumDegree G+1≤k := by
    obtain hm := Finset.max'_mem (insert 0 (univ.image fun v => Degree G v)) (by simp)
    rcases mem_insert.mp hm with eq|hh
    · unfold MaximumDegree; omega
    · obtain ⟨v,_,hv⟩ := mem_image.mp hh
      simpa only [MaximumDegree,←hv] using degree v
  have density : DensityCeil G≤k := by
    apply density_cap
    intro U hU
    have eq : (InternalEdges G U).card = (inside ends F U).card := by
      exact filtered_subtype_count F (fun a => ∀ v ∈ ends a, v∈U) _ _
    rw [eq]
    exact none U hU
  exact no (extract_coloring ends G (fun _ => rfl) hk ((bound G).trans (max_le degmax density)))

/-- The domain is the exact type of Trellis's comparator-checked ThmGS,
specialized to small types as in the Left to Solve statement. -/
theorem from_trellis_bound
    (gs : ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : LooplessMultigraph V E),
      ChromaticIndex G ≤ max (MaximumDegree G+1) (DensityCeil G)) :
    OMA.R_opg_goldbergs_conjecture_R1.H1 := by
  classical
  intro V E _ _ _ ends loopless k degree F e he hno hcrit
  have critical : ∀ d ∈ F, ∃ c : E → Fin k, ProperOn ends (F.erase d) c := by
    intro d hd
    obtain ⟨c,hc⟩ := hcrit d hd
    exact ⟨c,fun a ha b hb => hc a (mem_erase.mp ha).2 b (mem_erase.mp hb).2
      (mem_erase.mp ha).1 (mem_erase.mp hb).1⟩
  have hk : 0<k := by have := degree (ends e).out.1; omega
  obtain ⟨S,_,dense⟩ := exists_overfull ends loopless degree hk hno (fun G => gs G)
  have allin := contains_critical_edges ends loopless critical dense
  have full : inside ends F S = F := by
    ext a
    simp only [inside,mem_filter,and_iff_left_iff_imp]
    exact allin a
  rw [full] at dense
  obtain ⟨c,hc⟩ := critical e he
  have el := saturation ends loopless he hc allin dense
  refine ⟨S,c,?_,allin e he,?_,?_,?_⟩
  · intro a ha b hb hae hbe
    exact hc a (mem_erase.mpr ⟨hae,ha⟩) b (mem_erase.mpr ⟨hbe,hb⟩)
  · intro u hu v hv huv i
    simpa only [mem_erase,exists_prop,and_assoc,and_left_comm,and_comm] using el u hu v hv huv i
  · rintro a ha _ _ ⟨w,hw,hae⟩
    exact (hw (allin a ha w hae)).elim
  · rintro a ha b hb _ _ _ _ ⟨w,hw,hae⟩
    exact (hw (allin a ha w hae)).elim

#print axioms contains_critical_edges
#print axioms saturation
#print axioms exists_overfull
#print axioms from_trellis_bound

end
end GoldbergCriticalBridge
