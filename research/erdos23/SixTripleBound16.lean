import SixSkeleton16

/-! After choosing one endpoint of the unique low edge, membership of that
endpoint and the three representatives determines an entire maximal row. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SixTripleBound16
open SixteenExchange (lows uniques fullRows)
open FiveTotals16 (edgesOn)
open SixSkeleton16 (candidates)
open private mask Independent independent_zero FiveHighParts.induced_volume neighbor_independent from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

noncomputable def triples (D : Finset V) := (D.powersetCard 3).filter fun t => ∀ x∈t,∀ y∈t,¬G.Adj x y

omit [Fintype V] in
private theorem endpoint (L : Finset V) (one : edgesOn G L=1) :
    ∃ a∈L,∀ x∈L,∀ y∈L,G.Adj x y → x=a ∨ y=a := by
  classical
  let H := G.induce (L : Set V)
  obtain ⟨e,he⟩ := card_eq_one.mp (show H.edgeFinset.card=1 from one)
  induction e using Sym2.inductionOn with
  | _ a b =>
    refine ⟨a.val,a.property,?_⟩
    intro x xm y ym xy
    let u : (L : Set V) := ⟨x,xm⟩
    let v : (L : Set V) := ⟨y,ym⟩
    have e : s(u,v)∈H.edgeFinset := mem_edgeFinset.mpr (H.mem_edgeSet.mpr xy)
    rw [he,mem_singleton] at e
    rcases Sym2.eq_iff.mp e with h|h
    · exact Or.inl (congrArg Subtype.val h.1)
    · exact Or.inr (congrArg Subtype.val h.2)

/-- Fixing a triple of representatives leaves two possibilities at most,
one for each value of membership of the chosen low endpoint. -/
theorem at_most_two (L D : Finset V) (one : edgesOn G L=1)
    (A : Finset (Finset V)) (sub : A⊆candidates G L D) (t : Finset V) :
    (A.filter fun s => s∩D=t).card≤2 := by
  classical
  obtain ⟨a,_,anchor⟩ := endpoint G L one
  let F := A.filter fun s => s∩D=t
  let bit := fun s : Finset V => decide (a∈s)
  have incl {s r : Finset V} (sm : s∈F) (rm : r∈F) (matchBit : a∈s ↔ a∈r) : s⊆r := by
    obtain ⟨sA,st⟩ := mem_filter.mp sm
    obtain ⟨rA,rt⟩ := mem_filter.mp rm
    obtain ⟨sM,_,_,si,_⟩ := mem_filter.mp (sub sA)
    obtain ⟨_,_,_,_,rd⟩ := mem_filter.mp (sub rA)
    have common {j : V} (jd : j∈D) : j∈s ↔ j∈r := by
      have h : j∈s∩D ↔ j∈r∩D := st.trans rt.symm ▸ Iff.rfl
      simpa [jd] using h
    intro x xs
    by_contra xr
    have xm := mem_powerset.mp sM xs
    obtain ⟨z,zr,xz⟩ := rd x (mem_sdiff.mpr ⟨xm,xr⟩)
    have zm := mem_powerset.mp (mem_filter.mp (sub rA)).1 zr
    have xd : x∉D := fun h => xr ((common h).mp xs)
    have zd : z∉D := fun h => si x xs z ((common h).mpr zr) xz
    rcases anchor x ((mem_union.mp xm).resolve_right xd) z ((mem_union.mp zm).resolve_right zd) xz with xa|za
    · exact xr (xa ▸ matchBit.mp (xa ▸ xs))
    · exact si x xs z (za ▸ matchBit.mpr (za ▸ zr)) xz
  have inj : Set.InjOn bit (↑F) := by
    intro s sm r rm eq
    have iff : a∈s ↔ a∈r := by simpa only [bit,decide_eq_decide] using eq
    exact Subset.antisymm (incl sm rm iff) (incl rm sm iff.symm)
  have b := card_le_card_of_injOn (t:=univ) bit (fun _ _ => mem_univ _) inj
  exact b.trans (by decide)

/-- Six actual rows require at least three independent triples in the core. -/
theorem three_triples (L D : Finset V) (one : edgesOn G L=1)
    (A : Finset (Finset V)) (sub : A⊆candidates G L D) (six : A.card=6) : 3≤(triples G D).card := by
  classical
  let f := fun s : Finset V => s∩D
  have keep : A.image f⊆triples G D := by
    intro t h
    obtain ⟨s,sm,rfl⟩ := mem_image.mp h
    obtain ⟨_,_,tc,ind,_⟩ := mem_filter.mp (sub sm)
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,tc⟩,
      fun x xm y ym => ind x (mem_inter.mp xm).1 y (mem_inter.mp ym).1⟩
  have b := card_le_mul_card_image (f:=f) A 2 (fun t _ => at_most_two G L D one A sub t)
  have c := card_le_card keep
  omega

#print axioms at_most_two
#print axioms three_triples

/-- A representative in a realized triple loses at least one available low
neighbour per row using that triple, on top of the universal bound of three. -/
theorem low_room (L D : Finset V) (lc : L.card=4) (one : edgesOn G L=1) (tri : G.CliqueFree 3)
    (A : Finset (Finset V)) (sub : A⊆candidates G L D) (t : Finset V) (j : V) (jt : j∈t) :
    (mask G L j).card+(A.filter fun s => s∩D=t).card≤3 := by
  classical
  let F := A.filter fun s => s∩D=t
  let K := mask G L j
  let B := L\K
  have kl : K⊆L := inter_subset_right
  have avail : B.card=L.card-K.card := card_sdiff_of_subset kl
  have all := card_le_card kl
  have top : K.card≤3 := by
    by_contra! hi
    have eq := eq_of_subset_of_card_le kl (show L.card≤K.card by omega)
    have ind : Independent G L := by
      intro x xm y ym
      exact neighbor_independent G tri j x y (mem_inter.mp (eq.symm ▸ xm : x∈K)).1
        (mem_inter.mp (eq.symm ▸ ym : y∈K)).1
    have z := independent_zero G L ind
    have e : (∑ x∈L,(mask G L x).card)=2*edgesOn G L := FiveHighParts.induced_volume G L
    omega
  have few : F.card≤2 := at_most_two G L D one A sub t
  have low {s : Finset V} (sm : s∈F) : s∩L⊆B ∧ (s∩L).card=2 := by
    obtain ⟨sa,st⟩ := mem_filter.mp sm
    obtain ⟨_,size,_,ind,_⟩ := mem_filter.mp (sub sa)
    have js : j∈s := (mem_inter.mp (st.symm ▸ jt : j∈s∩D)).1
    refine ⟨?_,size⟩
    intro i im
    exact mem_sdiff.mpr ⟨(mem_inter.mp im).2,fun h => ind j js i (mem_inter.mp im).1
      ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1)⟩
  change K.card+F.card≤3
  by_cases many : 1<F.card
  · obtain ⟨s,sm,r,rm,ne⟩ := one_lt_card.mp many
    have n : 3≤B.card := by
      by_contra! small
      have eq {u : Finset V} (um : u∈F) : u∩L=B := eq_of_subset_of_card_le (low um).1 (by have h := (low um).2; omega)
      have full {u : Finset V} (um : u∈F) : u=B∪t := by
        obtain ⟨ua,ut⟩ := mem_filter.mp um
        have us := mem_powerset.mp (mem_filter.mp (sub ua)).1
        rw [←eq um,←ut,←inter_union_distrib_left,inter_eq_left.mpr us]
      exact ne ((full sm).trans (full rm).symm)
    omega
  · by_cases pos : 0<F.card
    · obtain ⟨s,sm⟩ := card_pos.mp pos
      have b := card_le_card (low sm).1; have z := (low sm).2; omega
    · omega

#print axioms low_room
end Erdos23AdjacentNine.SixTripleBound16
