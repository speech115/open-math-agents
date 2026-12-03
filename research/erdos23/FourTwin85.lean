import FourSevens85

/-! Coincident degree-seven rows in the degree-four branch at 85 edges. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FourTwin85
open private N S symN clean_repeats singleton_profile sameSize from Deficit85
open private Independent mask neighbor_independent maximum_family complete_to_independent equal_of_neighbor_subset from AdjacentNine
open private two_exterior from Singleton85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Equal open neighbourhoods at the two sevens force a cut losing at most
seventeen edges when the only other deficient vertex has degree four. -/
theorem twin_sevens_four_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (types : 14≤(univ.image (fun v => G.neighborFinset v)).card) (l a b : V) (ne : a≠b)
    (dl : G.degree l=4) (da : G.degree a=7) (db : G.degree b=7)
    (twins : G.neighborFinset a=G.neighborFinset b)
    (full : ∀ v,v≠l → v≠a → v≠b → G.degree v=8) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  have six := (singleton_profile G order types).1
  have na : a∉S G := fun m => ne ((mem_filter.mp m).2 b twins.symm).symm
  have nb : b∉S G := fun m => ne ((mem_filter.mp m).2 a twins)
  have out : ∃ x∈S G,x∉insert l (N G l) := by
    by_contra! h
    have le := card_le_card (show S G⊆insert l (N G l) from h)
    have add := card_insert_le l (N G l); rw [G.card_neighborFinset_eq_degree,dl] at add; omega
  obtain ⟨x,sx,xoff⟩ := out
  have xl : x≠l := fun e => xoff (mem_insert.mpr (.inl e))
  have dx := full x xl (fun e => na (e ▸ sx)) (fun e => nb (e ▸ sx))
  have lx : l∉N G x := fun m => xoff (mem_insert_of_mem (symN G m))
  change N G a=N G b at twins
  have equal (v) : a∈N G v ↔ b∈N G v := by
    constructor
    · intro m; have h := symN G m; rw [twins] at h; exact symN G h
    · intro m; have h := symN G m; rw [←twins] at h; exact symN G h
  have alpha := (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad).le
  have ax : a∈N G x := by
    by_contra no
    exact clean_repeats G sat.prop order cap alpha x dx
      (fun v m => full v (fun e => lx (e ▸ m)) (fun e => no (e ▸ m))
        (fun e => no ((equal x).mpr (e ▸ m)))) sx
  let A := N G x
  let P : Finset V := {a,b}
  let Q := A\P
  let B := Q.biUnion (N G)
  let F := univ.filter fun v => ∀ q∈Q,v∈N G q
  let E := Aᶜ.filter fun z => Disjoint (N G z) Q
  have bx := (equal x).mp ax
  have aa : A.card=8 := (G.card_neighborFinset_eq_degree _).trans dx
  have pp : P.card=2 := card_pair ne
  have inc : P⊆A := insert_subset ax (singleton_subset_iff.mpr bx)
  have qq : Q.card=6 := by rw [show Q=A\P from rfl,card_sdiff_of_subset inc,aa,pp]
  have fq (q) (qm : q∈Q) : G.degree q=8 := by
    obtain ⟨inA,no⟩ := mem_sdiff.mp qm
    simp only [P,mem_insert,mem_singleton,not_or] at no
    exact full q (fun e => lx (e ▸ inA)) no.1 no.2
  have bound (I : Finset V) (ind : Independent G I) : I.card≤8 :=
    (show G.IsIndepSet I from fun _ ha _ hb _ => ind _ ha _ hb).card_le_indepNum.trans alpha
  have qpos : Q.Nonempty := card_pos.mp (by omega)
  have haj := maximum_family G (N G) Q 8 (fun q m => (G.card_neighborFinset_eq_degree _).trans (fq q m))
    (fun j _ u hu v hv => neighbor_independent G sat.prop j u v hu hv) bound qpos
  change 16≤B.card+F.card at haj
  have ia : Independent G A := fun v vm w wm => neighbor_independent G sat.prop x v w vm wm
  have bsub : B⊆Aᶜ := by
    intro v vm; obtain ⟨q,qm,hit⟩ := mem_biUnion.mp vm
    exact mem_compl.mpr fun m => ia q (mem_sdiff.mp qm).1 v m ((G.mem_neighborFinset _ _).mp hit)
  have comp : E=Aᶜ\B := by
    ext v; simp only [E,mem_filter,mem_sdiff,B,mem_biUnion]
    constructor
    · rintro ⟨va,h⟩; exact ⟨va,fun ⟨q,qm,hit⟩ => Finset.disjoint_left.mp h (symN G hit) qm⟩
    · rintro ⟨va,h⟩; exact ⟨va,Finset.disjoint_left.mpr fun q qv qm => h ⟨q,qm,symN G qv⟩⟩
  have bal := card_sdiff_add_card_inter Aᶜ B
  rw [←comp,inter_eq_right.mpr bsub,card_compl,aa,order] at bal
  have fbig : 2+E.card≤F.card := by omega
  have extOff (z) (zm : z∈E) : z∉A := mem_compl.mp (mem_filter.mp zm).1
  have hit (z) (zm : z∈E) : a∈N G z ∧ b∈N G z := by
    suffices h : a∈N G z from ⟨h,(equal z).mp h⟩
    by_contra no
    have none (v) (vm : v∈A) : ¬G.Adj z v := by
      intro e; have h := (G.mem_neighborFinset _ _).mpr e
      by_cases vp : v∈P
      · simp only [P,mem_insert,mem_singleton] at vp
        rcases vp with rfl|rfl; exact no h; exact no ((equal z).mpr h)
      · exact Finset.disjoint_left.mp (mem_filter.mp zm).2 h (mem_sdiff.mpr ⟨vm,vp⟩)
    have ind : Independent G (insert z A) := by
      intro v vm w wm; rcases mem_insert.mp vm with rfl|vA <;> rcases mem_insert.mp wm with rfl|wA
      · exact G.loopless.irrefl _
      · exact none _ wA
      · exact fun e => none _ vA e.symm
      · exact ia _ vA _ wA
    have max := bound _ ind; rw [card_insert_of_notMem (extOff _ zm),aa] at max; omega
  have dis : Disjoint Q E := Finset.disjoint_left.mpr fun z zq ze => extOff _ ze (mem_sdiff.mp zq).1
  have ind : Independent G (Q∪E) := by
    intro v vm w wm; rcases mem_union.mp vm with vq|ve <;> rcases mem_union.mp wm with wq|we
    · exact ia _ (mem_sdiff.mp vq).1 _ (mem_sdiff.mp wq).1
    · exact fun h => Finset.disjoint_left.mp (mem_filter.mp we).2 ((G.mem_neighborFinset _ _).mpr h.symm) vq
    · exact fun h => Finset.disjoint_left.mp (mem_filter.mp ve).2 ((G.mem_neighborFinset _ _).mpr h) wq
    · exact neighbor_independent G sat.prop a v w (symN G (hit v ve).1) (symN G (hit w we).1)
  have im (y) (ym : y∈F) (q) (qm : q∈Q) : q∈N G y := symN G ((mem_filter.mp ym).2 q qm)
  have outside (y) (ym : y∈F) : y∉A := by
    obtain ⟨q,qm⟩ := qpos; exact fun m => ia y m q (mem_sdiff.mp qm).1 ((G.mem_neighborFinset _ _).mp (im y ym q qm))
  have forced (y) (ym : y∈F) (yn : y≠x) : N G y=Q∪E := by
    have ex (z) (zy : z∈N G y) (za : z∉A) : z∈E := mem_filter.mpr ⟨mem_compl.mpr za,
      Finset.disjoint_left.mpr fun q qz qm => neighbor_independent G sat.prop y z q zy (im y ym q qm) ((G.mem_neighborFinset _ _).mp qz)⟩
    obtain ⟨z,zy,za⟩ := not_subset.mp (show ¬N G y⊆A from fun h => yn ((mem_filter.mp sx).2 y (equal_of_neighbor_subset G sat h)))
    have ze := ex z zy za
    apply complete_to_independent G sat ind
    · obtain ⟨q,qm⟩ := qpos
      exact fun m => ind y m q (mem_union_left _ qm) ((G.mem_neighborFinset _ _).mp (im y ym q qm))
    · intro w wy; by_cases wa : w∈A
      · apply mem_union_left; apply mem_sdiff.mpr; refine ⟨wa,?_⟩
        intro wp; simp only [P,mem_insert,mem_singleton] at wp; rcases wp with rfl|rfl
        · exact neighbor_independent G sat.prop y z _ zy wy ((G.mem_neighborFinset _ _).mp (hit _ ze).1)
        · exact neighbor_independent G sat.prop y z _ zy wy ((G.mem_neighborFinset _ _).mp (hit _ ze).2)
      · exact mem_union_right _ (ex w wy wa)
  obtain ⟨y,ym,yn⟩ := Finset.exists_mem_ne (s:=F) (by omega) x
  have count := congrArg card (forced y ym yn)
  rw [G.card_neighborFinset_eq_degree,card_union_of_disjoint dis,qq] at count
  have yl : y≠l := by intro h; subst y; omega
  have ya : y≠a := fun e => outside y ym (e.symm ▸ ax)
  have yb : y≠b := fun e => outside y ym (e.symm ▸ bx)
  have dy := full y yl ya yb
  have ec : E.card=2 := by omega
  obtain ⟨z,w,zw,pair⟩ := card_eq_two.mp ec
  have zm : z∈E := pair.symm ▸ mem_insert_self _ _
  have wm : w∈E := pair.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have le : l∈E := by
    by_contra no
    have highE (u) (um : u∈E) : G.degree u=8 :=
      full u (fun e => no (e ▸ um)) (fun e => extOff _ um (e.symm ▸ ax)) (fun e => extOff _ um (e.symm ▸ bx))
    have degs := sum_sdiff inc (f:=fun v => G.degree v)
    have sp : (∑ v∈P,G.degree v)=14 := by simp [P,ne,da,db]
    rw [sum_congr rfl fq,sum_const,Nat.nsmul_eq_mul,qq,sp] at degs
    have sub (u) (um : u∈E) : N G u∩A⊆P := by
      intro v m; by_contra vp; exact Finset.disjoint_left.mp (mem_filter.mp um).2 (mem_inter.mp m).1 (mem_sdiff.mpr ⟨(mem_inter.mp m).2,vp⟩)
    exact bad (two_exterior G sat.prop mass A P ia (by omega) pp.le zw (extOff _ zm) (extOff _ wm)
      (by rw [highE _ zm]; decide) (by rw [highE _ wm]; decide) (sub _ zm) (sub _ wm))
  have pl : P⊆N G l := insert_subset (hit _ le).1 (singleton_subset_iff.mpr (hit _ le).2)
  have slots : F.erase x⊆N G l\P := by
    intro v vm
    obtain ⟨vx,vf⟩ := mem_erase.mp vm
    have vl : l∈N G v := (forced v vf vx).symm ▸ mem_union_right _ le
    exact mem_sdiff.mpr ⟨symN G vl,fun vp => outside v vf (inc vp)⟩
  have lim := card_le_card slots
  rw [card_sdiff_of_subset pl,G.card_neighborFinset_eq_degree,dl,pp] at lim
  by_cases xf : x∈F
  · rw [card_erase_of_mem xf] at lim; omega
  · rw [erase_eq_of_notMem xf] at lim; omega

#print axioms twin_sevens_four_cut_85

/-- At minimum degree four, a remaining obstruction has two nonadjacent
degree-seven vertices with distinct open neighbourhoods. -/
theorem distinct_sevens_at_four_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (types : 14≤(univ.image (fun v => G.neighborFinset v)).card) (l : V) (dl : G.degree l=4)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    ∃ a b,a≠b ∧ G.degree a=7 ∧ G.degree b=7 ∧ ¬G.Adj a b ∧
      G.neighborFinset a≠G.neighborFinset b ∧ ∀ v,v≠l → v≠a → v≠b → G.degree v=8 := by
  obtain ⟨a,b,ne,da,db,apart,full⟩ := FourSevens85.nonadjacent_sevens_at_four_85 G sat order mass cap types l dl bad
  exact ⟨a,b,ne,da,db,apart,fun h => bad (twin_sevens_four_cut_85 G sat order mass cap types l a b ne dl da db h full),full⟩

#print axioms distinct_sevens_at_four_85
end Erdos23AdjacentNine.FourTwin85
