import SixHub

/-! Degree deficits at the centers of six-edge residual graphs. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine
open private mask mask_disjoint Independent neighbor_independent independent_zero volume_peel shift_into residual_edge_frame residual_clean_twin from AdjacentNine
open private central_edge_count from FiveResidual
open private remove_vertex_volume from SixHub
open private FiveHighParts.induced_volume from AdjacentNine
open private exchange_at_leaf central_row from FiveCenters
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

-- At total deficit two, there are at most two exceptional vertices.
-- Two distinct exceptions each have degree seven.
private theorem two_exceptions (F : Finset V)
    (df : (∑ x∈F,(8-G.degree x))=2) :
    let L := F.filter (fun x => G.degree x<8)
    L.card≤2 ∧ (∀ x∈L,∀ y∈L,x≠y → G.degree x=7 ∧ G.degree y=7) := by
  classical
  intro L
  let D (x : V) := 8-G.degree x
  have hr (x) (xm : x∈L) : 1≤D x := by
    have h := (mem_filter.mp xm).2; dsimp [D]; omega
  have sub : L⊆F := filter_subset ..
  have h := sum_le_sum (s:=L) hr
  have budget := sum_le_sum_of_subset (f:=D) sub
  rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at h
  change (∑ x∈F,D x)=2 at df
  refine ⟨by omega,?_⟩
  intro x xm y ym ne
  have pair := sum_le_sum_of_subset (f:=D) (insert_subset (sub xm) (singleton_subset_iff.mpr (sub ym)))
  rw [sum_pair ne] at pair
  have hx := hr x xm; have hy := hr y ym
  dsimp [D] at *; omega

-- A full center with two neighbors other than the other covering vertex
-- must see both available deficits. Exchanging one exceptional neighbor
-- otherwise gives two distinct vertices with the same new neighborhood.
private theorem center_needs_two (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let J := fun x => G.neighborFinset x∩F
    let L := F.filter (fun x => G.degree x<8)
    (∑ x∈F,(8-G.degree x))=2 →
    ∀ s∈F,∀ t∈F,J s≠J t → 2≤((J s).erase t).card →
      (∀ i∈F,∀ j∈F,G.Adj i j → i=s ∨ i=t ∨ j=s ∨ j=t) →
      G.degree s=8 → L.card=2 ∧ L⊆J s := by
  classical
  intro F J L deficit s sf t _ diff many cover hs
  let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
  have regular (x) (xc : x∈C) : G.degree x=8 := by
    have r := (central_edge_count G sat.prop order mass cap uv du dv bad deficit).2.2.1 x xc
    have k := central_row G sat.prop uv x xc
    omega
  let A := (J s).erase t
  change 2≤A.card at many
  obtain ⟨a,am⟩ : ∃ a,a∈A := card_pos.mp (show 0<A.card by omega)
  have adjacent (x) (xm : x∈J s) : G.Adj s x := (G.mem_neighborFinset _ _).mp (mem_inter.mp xm).1
  have unique (x) (xf : x∈F) (eq : mask G F x=mask G F s) : x=s := by
    change J x=J s at eq
    have an := (mem_erase.mp am).2
    have ax : a∈J x := eq.symm ▸ an
    have h := cover x xf a (mem_inter.mp an).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp ax).1)
    rcases h with h|h|h|h
    · exact h
    · exact False.elim (diff (h ▸ eq).symm)
    · exact False.elim ((adjacent a an).ne h.symm)
    · exact False.elim ((mem_erase.mp am).1 h)
  let E := J s∩L
  have need : 2≤E.card := by
    by_contra! small
    obtain ⟨z,zm,only⟩ : ∃ z∈J s,E⊆{z} := by
      by_cases empty : E=∅
      · exact ⟨a,(mem_erase.mp am).2,empty ▸ empty_subset _⟩
      · have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
        obtain ⟨z,eq⟩ := card_eq_one.mp (show E.card=1 by omega)
        have ez : z∈E := eq.symm ▸ mem_singleton_self _
        exact ⟨z,(mem_inter.mp ez).1,eq.le⟩
    obtain ⟨q,qm,qz⟩ := Finset.exists_mem_ne (s:=A) (by omega) z
    have qn := (mem_erase.mp qm).2
    have clean (x) (xm : x∈(G.neighborFinset s).erase z) : G.degree x=8 := by
      obtain ⟨xz,xn⟩ := mem_erase.mp xm
      obtain cx|fx := mem_union.mp ((residual_edge_frame G sat.prop order cap uv du dv).2.2.1 s sf ▸ xn)
      · exact regular x (mem_inter.mp cx).2
      · by_contra d
        have low : G.degree x<8 := lt_of_le_of_ne (cap x) d
        exact xz (mem_singleton.mp (only (mem_inter.mpr ⟨fx,mem_filter.mpr ⟨(mem_inter.mp fx).2,low⟩⟩)))
    exact bad (exchange_at_leaf G sat order mass cap (u:=u) (v:=v) s sf t z (mem_inter.mp zm).2 q
      (mem_inter.mp qn).2 (adjacent z zm) (adjacent q qn) qz (adjacent q qn).ne.symm (mem_erase.mp qm).1 cover unique hs clean)
  have lim := (two_exceptions G F deficit).1
  change L.card≤2 at lim
  have eq : E=L := eq_of_subset_of_card_le inter_subset_right (by omega)
  exact ⟨by rw [eq] at need; omega,eq ▸ (show E⊆J s from inter_subset_left)⟩

-- A unique residual isolate cannot have full degree when all central
-- vertices do: the local twin bound would produce a second isolate.
private theorem lone_isolate_low (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (∑ x∈F,(8-G.degree x))=2 → ∀ a∈F,G.neighborFinset a∩F=∅ →
    (∀ b∈F,G.neighborFinset b∩F=∅ → b=a) → G.degree a<8 := by
  classical
  intro F df a af zero lone
  by_contra! high
  have clean (x) (xm : x∈G.neighborFinset a) : G.degree x=8 := by
    obtain c|f := mem_union.mp ((residual_edge_frame G ht order cap uv du dv).2.2.1 a af ▸ xm)
    · have xc := (mem_inter.mp c).2
      have r := (central_edge_count G ht order mass cap uv du dv bad df).2.2.1 x xc
      have k := central_row G ht uv x xc
      omega
    · exact False.elim (notMem_empty x (zero ▸ f))
  obtain ⟨b,bf,ne,eq⟩ := residual_clean_twin G ht order mass cap (u:=u) (v:=v) bad a af
    (le_antisymm (cap a) high) clean
  exact ne (lone b bf (by rw [eq,zero]))

/-- A double star with center degrees four and three, together with its
one residual isolate, gives a cut when the residual degree deficit is two. -/
theorem adjacent_sevens_six_double_star_cut_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let J := fun x => G.neighborFinset x∩F
    (∑ x∈F,(8-G.degree x))=2 → ∀ s∈F,∀ t∈F,G.Adj s t → (J s).card=4 → (J t).card=3 →
    (∀ i∈F,∀ j∈F,G.Adj i j → i=s ∨ i=t ∨ j=s ∨ j=t) →
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro F J df s sf t tf st ds dt cover
  by_contra bad
  let L := F.filter fun x => G.degree x<8
  have dis : Disjoint (J s) (J t) := mask_disjoint G sat.prop F st
  let X := F\(J s∪J t)
  have fc := (residual_edge_frame G sat.prop order cap uv du dv).1
  change F.card=8 at fc
  have single : X.card=1 := by
    change (F\(J s∪J t)).card=1
    rw [card_sdiff_of_subset (union_subset inter_subset_right inter_subset_right),card_union_of_disjoint dis,ds,dt,fc]
  obtain ⟨a,eq⟩ := card_eq_one.mp single
  have ax : a∈X := eq.symm ▸ mem_singleton_self _
  obtain ⟨af,away⟩ := mem_sdiff.mp ax
  have tsJ : t∈J s := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr st,tf⟩
  have stJ : s∈J t := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr st.symm,sf⟩
  have as' : a≠s := fun h => away (mem_union_right _ (h ▸ stJ))
  have at' : a≠t := fun h => away (mem_union_left _ (h ▸ tsJ))
  have isolated : J a=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro b bm
    have ab := (G.mem_neighborFinset _ _).mp (mem_inter.mp bm).1
    rcases ((cover a af b (mem_inter.mp bm).2 ab).resolve_left as').resolve_left at' with h|h
    · subst b; exact away (mem_union_left _ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ab.symm,af⟩))
    · subst b; exact away (mem_union_right _ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ab.symm,af⟩))
  have lone (b) (bf : b∈F) (zero : J b=∅) : b=a := by
    have off (x) (xf : x∈F) : b∉J x := by
      intro bm
      have e := (G.mem_neighborFinset _ _).mp (mem_inter.mp bm).1
      have m : x∈J b := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e.symm,xf⟩
      exact notMem_empty x (zero ▸ m)
    have bx : b∈X := mem_sdiff.mpr ⟨bf,fun h => (mem_union.mp h).elim (off s sf) (off t tf)⟩
    exact mem_singleton.mp (eq ▸ bx)
  have al : a∈L := mem_filter.mpr ⟨af,lone_isolate_low G sat.prop order mass cap uv du dv bad df a af isolated lone⟩
  have diff : J s≠J t := fun h => by rw [h,dt] at ds; contradiction
  have needs := center_needs_two G sat order mass cap uv du dv bad df
  have sl : s∈L := by
    refine mem_filter.mpr ⟨sf,?_⟩; by_contra! high
    have h := needs s sf t tf diff (by rw [card_erase_of_mem tsJ,ds]; decide) cover (le_antisymm (cap s) high)
    exact away (mem_union_left _ (h.2 al))
  have tl : t∈L := by
    refine mem_filter.mpr ⟨tf,?_⟩; by_contra! high
    have rev := fun i hi j hj e => (show i=t ∨ i=s ∨ j=t ∨ j=s from by rcases cover i hi j hj e with h|h|h|h <;> tauto)
    have h := needs t tf s sf (Ne.symm diff) (by rw [card_erase_of_mem stJ,dt]) rev (le_antisymm (cap t) high)
    exact away (mem_union_right _ (h.2 al))
  have sub : ({a,s,t}:Finset V)⊆L := insert_subset al (insert_subset sl (singleton_subset_iff.mpr tl))
  have n := card_le_card sub
  rw [card_insert_of_notMem (by simp [as',at']),card_pair st.ne] at n
  have lim := (two_exceptions G F df).1
  change L.card≤2 at lim
  omega

#print axioms adjacent_sevens_six_double_star_cut_86

set_option maxHeartbeats 1800000 in
/-- At residual deficit two the only degree-four six-edge obstruction is a
square with two leaves at s. The degree-seven residual vertices are either
the opposite centers s,t or their two common neighbors. -/
theorem adjacent_sevens_six_square_deficits_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let J := fun x => G.neighborFinset x∩F
    let L := F.filter (fun x => G.degree x<8)
    (G.induce (F : Set V)).edgeFinset.card=6 → (∑ x∈F,(8-G.degree x))=2 →
    ∀ s∈F,(J s).card=4 → ∃ t∈F,s≠t ∧ ¬G.Adj s t ∧ (J t).card=2 ∧ J t⊆J s ∧
      (∀ i∈F,∀ j∈F,G.Adj i j → i=s ∨ i=t ∨ j=s ∨ j=t) ∧
      (L={s,t} ∨ L=J t) ∧ L.card=2 ∧ ∀ x∈L,G.degree x=7 := by
  classical
  intro F J L size df s sf ds
  obtain ⟨t,tk,_,kCover,alt⟩ := adjacent_sevens_six_hub_shapes_86 G sat order mass cap uv du dv bad size s sf ds
  obtain ⟨ts,tf⟩ := mem_erase.mp tk
  have cover (i) (if' : i∈F) (j) (jf : j∈F) (ij : G.Adj i j) : i=s ∨ i=t ∨ j=s ∨ j=t := by
    by_cases e : i=s
    · exact Or.inl e
    by_cases f : j=s
    · exact Or.inr (Or.inr (Or.inl f))
    rcases kCover i (mem_erase.mpr ⟨e,if'⟩) j (mem_erase.mpr ⟨f,jf⟩) ij with h|h <;> tauto
  rcases alt with ⟨st,dt,_⟩|⟨st,dt,both⟩
  · exact False.elim (bad (adjacent_sevens_six_double_star_cut_86 G sat order mass cap uv du dv df s sf t tf st ds dt cover))
  have tOut : t∉J s := fun m => st ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)
  have sOut : s∉J t := fun m => st ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1).symm
  have sub : J t⊆J s := by
    intro j m
    have js : j≠s := fun e => sOut (e ▸ m)
    have jm := mem_inter.mp m
    exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (both j (mem_inter.mpr ⟨jm.1,mem_erase.mpr ⟨js,jm.2⟩⟩)),jm.2⟩
  change (J t).card=2 at dt
  have diff : J s≠J t := fun e => by rw [e,dt] at ds; contradiction
  have needs := center_needs_two G sat order mass cap uv du dv bad df
  have lim := (two_exceptions G F df).1
  have charge := (two_exceptions G F df).2
  change L.card≤2 at lim
  have rev := fun i hi j hj e => (show i=t ∨ i=s ∨ j=t ∨ j=s from by rcases cover i hi j hj e with h|h|h|h <;> tauto)
  have tNeeds := needs t tf s sf (Ne.symm diff) (by rw [erase_eq_of_notMem sOut,dt]) rev
  have pair : (L={s,t} ∨ L=J t) ∧ L.card=2 := by
    by_cases full : G.degree t=8
    · obtain ⟨cnt,incl⟩ := tNeeds full
      change L.card=2 at cnt
      exact ⟨Or.inr (eq_of_subset_of_card_le incl (by omega)),cnt⟩
    · have tl : t∈L := mem_filter.mpr ⟨tf,lt_of_le_of_ne (cap _) full⟩
      have sl : s∈L := by
        refine mem_filter.mpr ⟨sf,?_⟩; by_contra! hs
        have h := needs s sf t tf diff (by rw [erase_eq_of_notMem tOut,ds]; decide) cover (le_antisymm (cap s) hs)
        exact tOut (h.2 tl)
      have incl : ({s,t}:Finset V)⊆L := insert_subset sl (singleton_subset_iff.mpr tl)
      have cnt := card_pair ts.symm
      have eq := eq_of_subset_of_card_le incl (by rw [cnt]; exact lim)
      exact ⟨Or.inl eq.symm,eq ▸ cnt⟩
  refine ⟨t,tf,ts.symm,st,dt,sub,cover,pair.1,pair.2,?_⟩
  intro x xl
  obtain ⟨y,yl,yx⟩ := Finset.exists_mem_ne (s:=L) (by omega) x
  exact (charge x xl y yl yx.symm).1

#print axioms adjacent_sevens_six_square_deficits_86

set_option maxHeartbeats 1000000 in
/-- The remaining square has two residual isolates with identical open
neighborhoods in the full graph. -/
theorem adjacent_sevens_six_isolate_twins_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let J := fun x => G.neighborFinset x∩F
    (G.induce (F : Set V)).edgeFinset.card=6 → (∑ x∈F,(8-G.degree x))=2 →
    ∀ s∈F,(J s).card=4 → ∃ a∈F,∃ b∈F,a≠b ∧ G.degree a=8 ∧ G.degree b=8 ∧
      G.neighborFinset a=G.neighborFinset b ∧ ∀ x∈F,J x=∅ ↔ x=a ∨ x=b := by
  classical
  intro F J size df s sf ds
  let L := F.filter fun x => G.degree x<8
  obtain ⟨t,tf,ne,st,dt,sub,cover,low,_,_⟩ := adjacent_sevens_six_square_deficits_86 G sat order mass cap uv du dv bad size df s sf ds
  change (J t).card=2 at dt
  change J t⊆J s at sub
  let Z := F\insert s (insert t (J s))
  have ts : t∉J s := fun m => st ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)
  have fc := (residual_edge_frame G sat.prop order cap uv du dv).1
  change F.card=8 at fc
  have sizeZ : Z.card=2 := by
    change (F\insert s (insert t (J s))).card=2
    rw [card_sdiff_of_subset (insert_subset sf (insert_subset tf inter_subset_right)),
      card_insert_of_notMem (by simp [ne]),card_insert_of_notMem ts,ds,fc]
  have iso (x) (xf : x∈F) : J x=∅ ↔ x∈Z := by
    constructor
    · intro empty
      have miss (y) (yf : y∈F) : x∉J y := by
        intro m
        have yx := (G.mem_neighborFinset _ _).mp (mem_inter.mp m).1
        exact notMem_empty y (empty ▸ (show y∈J x from mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr yx.symm,yf⟩))
      have xs : x≠s := fun e => by subst x; rw [empty,card_empty] at ds; contradiction
      have xt : x≠t := fun e => by subst x; rw [empty,card_empty] at dt; contradiction
      exact mem_sdiff.mpr ⟨xf,by simpa only [mem_insert,not_or] using And.intro xs (And.intro xt (miss s sf))⟩
    · intro zm
      obtain ⟨xs,xt,xj⟩ : x≠s ∧ x≠t ∧ x∉J s := by simpa only [mem_insert,not_or] using (mem_sdiff.mp zm).2
      apply eq_empty_iff_forall_notMem.mpr
      intro y ym
      have xy := (G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1
      have flip (e : G.Adj x y) : x∈J y := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e.symm,xf⟩
      rcases ((cover x xf y (mem_inter.mp ym).2 xy).resolve_left xs).resolve_left xt with e|e
      · exact xj (e ▸ flip xy)
      · exact xj (sub (e ▸ flip xy))
  obtain ⟨a,az⟩ := card_pos.mp (show 0<Z.card by omega)
  have af := (mem_sdiff.mp az).1
  have empty := (iso a af).2 az
  have full : G.degree a=8 := by
    apply le_antisymm (cap _); by_contra! h
    have al : a∈L := mem_filter.mpr ⟨af,h⟩
    have no := (mem_sdiff.mp az).2
    change a∉insert s (insert t (J s)) at no
    rcases low with e|e
    · change L={s,t} at e
      rcases mem_insert.mp (e ▸ al) with as'|at'
      · exact no (mem_insert.mpr (Or.inl as'))
      · exact no (mem_insert_of_mem (mem_insert.mpr (Or.inl (mem_singleton.mp at'))))
    · change L=J t at e
      exact no (mem_insert_of_mem (mem_insert_of_mem (sub (e ▸ al))))
  have clean (x) (xm : x∈G.neighborFinset a) : G.degree x=8 := by
    obtain cx|fx := mem_union.mp ((residual_edge_frame G sat.prop order cap uv du dv).2.2.1 a af ▸ xm)
    · have xc := (mem_inter.mp cx).2
      have r := (central_edge_count G sat.prop order mass cap uv du dv bad df).2.2.1 x xc
      have k := central_row G sat.prop uv x xc
      omega
    · exact False.elim (notMem_empty x (empty ▸ fx))
  obtain ⟨b,bf,ba,tw⟩ := residual_clean_twin G sat.prop order mass cap (u:=u) (v:=v) bad a af full clean
  have bj : J b=∅ := by change G.neighborFinset b∩F=∅; rw [tw]; exact empty
  have bz := (iso b bf).1 bj
  have zeq : ({a,b}:Finset V)=Z := eq_of_subset_of_card_le (insert_subset az (singleton_subset_iff.mpr bz))
    (by rw [sizeZ,card_pair ba.symm])
  have db := congrArg Finset.card tw
  rw [G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree,full] at db
  refine ⟨a,af,b,bf,ba.symm,full,db,tw.symm,?_⟩
  intro x xf
  rw [iso x xf,←zeq,mem_insert,mem_singleton]

#print axioms adjacent_sevens_six_isolate_twins_86

set_option maxHeartbeats 1200000 in
/-- The two residual leaves at the degree-four center are also full twins
in the ambient graph. A unique leaf would yield a cut by exchanging s. -/
theorem adjacent_sevens_six_leaf_twins_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let J := fun x => G.neighborFinset x∩F
    (G.induce (F : Set V)).edgeFinset.card=6 → (∑ x∈F,(8-G.degree x))=2 →
    ∀ s∈F,(J s).card=4 → ∃ a∈F,∃ b∈F,a≠b ∧ G.degree a=8 ∧ G.degree b=8 ∧
      G.neighborFinset a=G.neighborFinset b ∧ ∀ x∈F,J x={s} ↔ x=a ∨ x=b := by
  classical
  intro F J size df s sf ds
  let L := F.filter fun x => G.degree x<8
  obtain ⟨t,tf,ne,st,dt,sub,cover,low,_,seven⟩ :=
    adjacent_sevens_six_square_deficits_86 G sat order mass cap uv du dv bad size df s sf ds
  change (J t).card=2 at dt
  change J t⊆J s at sub
  change L={s,t} ∨ L=J t at low
  change ∀ x∈L,G.degree x=7 at seven
  let Z := J s\J t
  have two : Z.card=2 := by change (J s\J t).card=2; rw [card_sdiff_of_subset sub,ds,dt]
  have regular (x) (xc : x∈(G.neighborFinset u∪G.neighborFinset v)\{u,v}) : G.degree x=8 := by
    have r := (central_edge_count G sat.prop order mass cap uv du dv bad df).2.2.1 x xc
    have k := central_row G sat.prop uv x xc
    omega
  have leaf (x) (xf : x∈F) : J x={s} ↔ x∈Z := by
    constructor
    · intro eq
      have sx : s∈J x := eq.symm ▸ mem_singleton_self _
      have xs := (G.mem_neighborFinset _ _).mp (mem_inter.mp sx).1
      refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xs.symm,xf⟩,?_⟩
      intro xm
      have tx := (G.mem_neighborFinset _ _).mp (mem_inter.mp xm).1
      have tm : t∈J x := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr tx.symm,tf⟩
      exact ne (mem_singleton.mp (eq ▸ tm)).symm
    · intro xm
      obtain ⟨xs,xt⟩ := mem_sdiff.mp xm
      have sx := (G.mem_neighborFinset _ _).mp (mem_inter.mp xs).1
      have tx : ¬G.Adj t x := fun e => xt (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,xf⟩)
      have xne : x≠t := fun e => st (e ▸ sx)
      apply Subset.antisymm _ (singleton_subset_iff.mpr (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr sx.symm,sf⟩))
      intro i im
      have xi := (G.mem_neighborFinset _ _).mp (mem_inter.mp im).1
      rcases ((cover x xf i (mem_inter.mp im).2 xi).resolve_left sx.ne.symm).resolve_left xne with e|e
      · exact mem_singleton.mpr e
      · exact False.elim (tx (e ▸ xi.symm))
  obtain ⟨a,az⟩ := card_pos.mp (show 0<Z.card by omega)
  obtain ⟨asJ,atJ⟩ := mem_sdiff.mp az
  have af := (mem_inter.mp asJ).2
  have sa := (G.mem_neighborFinset _ _).mp (mem_inter.mp asJ).1
  have aj := (leaf a af).2 az
  have full : G.degree a=8 := by
    apply le_antisymm (cap _); by_contra! h
    have al : a∈L := mem_filter.mpr ⟨af,h⟩
    rcases low with e|e
    · rcases mem_insert.mp (e ▸ al) with h|h
      · exact sa.ne h.symm
      · exact st ((mem_singleton.mp h) ▸ sa)
    · exact atJ (e ▸ al)
  have clean (x) (xm : x∈(G.neighborFinset a).erase s) : G.degree x=8 := by
    obtain ⟨xs,xm⟩ := mem_erase.mp xm
    obtain cx|fx := mem_union.mp ((residual_edge_frame G sat.prop order cap uv du dv).2.2.1 a af ▸ xm)
    · exact regular x (mem_inter.mp cx).2
    · exact False.elim (xs (mem_singleton.mp (aj ▸ fx)))
  have sn := (G.mem_neighborFinset _ _).mpr sa.symm
  obtain ⟨b,bf,ba,tw⟩ : ∃ b∈F,b≠a ∧ G.neighborFinset b=G.neighborFinset a := by
    by_cases hs : G.degree s=8
    · exact residual_clean_twin G sat.prop order mass cap (u:=u) (v:=v) bad a af full (fun x xm => by
        by_cases e : x=s
        · exact e ▸ hs
        · exact clean x (mem_erase.mpr ⟨e,xm⟩))
    have sl : s∈L := mem_filter.mpr ⟨sf,lt_of_le_of_ne (cap s) hs⟩
    have el : L={s,t} := low.resolve_right fun e => st ((G.mem_neighborFinset _ _).mp (mem_inter.mp (e ▸ sl)).1).symm
    have around (x) (xm : x∈G.neighborFinset s) : G.degree x=8 := by
      obtain cx|fx := mem_union.mp ((residual_edge_frame G sat.prop order cap uv du dv).2.2.1 s sf ▸ xm)
      · exact regular x (mem_inter.mp cx).2
      · apply le_antisymm (cap _); by_contra! h
        have xl : x∈L := mem_filter.mpr ⟨(mem_inter.mp fx).2,h⟩
        have sx := (G.mem_neighborFinset _ _).mp xm
        rcases mem_insert.mp (el ▸ xl) with e|e
        · exact sx.ne e.symm
        · exact st ((mem_singleton.mp e) ▸ sx)
    by_contra! no
    apply bad (singleton_seven_cut_86 G sat order mass cap full sn (seven s sl) clean around ?_)
    intro b eq
    by_contra ba
    have bf : b∈F := by
      apply mem_compl.mpr; intro m
      have transfer (x) (bm : b∈G.neighborFinset x) : a∈G.neighborFinset x := by
        have xb : x∈G.neighborFinset b := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp bm).symm
        exact (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (eq ▸ xb)).symm
      exact mem_compl.mp af ((mem_union.mp m).elim (fun h => mem_union_left _ (transfer u h)) (fun h => mem_union_right _ (transfer v h)))
    exact no b bf ba eq
  have bj : J b={s} := by change G.neighborFinset b∩F={s}; rw [tw]; exact aj
  have bz := (leaf b bf).1 bj
  have zeq : ({a,b}:Finset V)=Z := eq_of_subset_of_card_le (insert_subset az (singleton_subset_iff.mpr bz))
    (by rw [two,card_pair ba.symm])
  have db := congrArg Finset.card tw
  rw [G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree,full] at db
  refine ⟨a,af,b,bf,ba.symm,full,db,tw.symm,?_⟩
  intro x xf
  rw [leaf x xf,←zeq,mem_insert,mem_singleton]

#print axioms adjacent_sevens_six_leaf_twins_86

private structure SideProfile where
  both : ℕ
  first : ℕ
  second : ℕ
  outside : ℕ
deriving DecidableEq

-- Counts on a side of the central bipartite graph, classified by
-- membership in the two independent neighborhoods.
private noncomputable def profile (S T P : Finset V) : SideProfile :=
  ⟨((S∩T)∩P).card,((S∩T)\P).card,((S\T)∩P).card,((S\T)\P).card⟩

private def sideCapacity (a b : SideProfile) : ℕ :=
  a.both * min 5 b.outside + a.first * min 5 (b.second+b.outside) +
  a.second * min 5 (b.first+b.outside) + a.outside * 5

private def sixProfiles : List SideProfile :=
  (List.range 7).flatMap fun i => (List.range (7-i)).flatMap fun j =>
    (List.range (7-i-j)).map fun k => ⟨i,j,k,6-i-j-k⟩

private theorem profile_list (p : SideProfile) (size : p.both+p.first+p.second+p.outside=6) :
    p∈sixProfiles := by
  rcases p with ⟨i,j,k,l⟩
  change i+j+k+l=6 at size
  simp only [sixProfiles,List.mem_flatMap,List.mem_map,List.mem_range]
  exact ⟨i,by omega,j,by omega,k,by omega,by congr 1; omega⟩

private def compatible (a b : SideProfile) : Prop :=
  a.both+a.first+b.both+b.first=8 ∧ a.both+a.second+b.both+b.second=7 ∧
  (a.both=0 ∨ 0<b.outside) ∧ (b.both=0 ∨ 0<a.outside) ∧
  17≤sideCapacity a b ∧ 17≤sideCapacity b a
private instance (a b : SideProfile) : Decidable (compatible a b) := by unfold compatible; infer_instance

-- Only 84 compositions per side. Membership in this list is proved above.
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem profile_overlap (a b : SideProfile) (as' : a∈sixProfiles) (bs : b∈sixProfiles)
    (h : compatible a b) : a.both+b.both=7 := by
  have check : sixProfiles.all (fun i => sixProfiles.all fun j =>
      decide (compatible i j → i.both+j.both=7))=true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp check a as') b bs) h

omit [Fintype V] in
private theorem profile_sizes (S T P : Finset V) :
    let a := profile S T P
    a.both+a.first+a.second+a.outside=S.card ∧ a.both+a.first=(S∩T).card ∧
      a.both+a.second=(S∩P).card ∧ a.second+a.outside=(S\T).card ∧ a.first+a.outside=(S\P).card := by
  classical
  dsimp only [profile]
  have h1 := card_sdiff_add_card_inter (S∩T) P
  have h2 := card_sdiff_add_card_inter (S\T) P
  have h3 := card_sdiff_add_card_inter S T
  have h4 := card_sdiff_add_card_inter (S∩P) T
  have h5 := card_sdiff_add_card_inter S P
  rw [show (S∩P)\T=(S\T)∩P by ext; simp only [mem_sdiff,mem_inter]; tauto,
      show (S∩P)∩T=(S∩T)∩P by ext; simp only [mem_inter]; tauto] at h4
  omega

private theorem side_profile_bound (C U B T P : Finset V) (total : (∑ x∈U,(mask G C x).card)=17)
    (across : ∀ x∈U,mask G C x⊆B)
    (deg : ∀ x∈U,1≤(mask G C x).card ∧ (mask G C x).card≤5)
    (it : Independent G T) (ip : Independent G P) :
    let a := profile U T P
    let b := profile B T P
    (a.both=0 ∨ 0<b.outside) ∧ 17≤sideCapacity a b := by
  classical
  intro a b
  let d (x : V) := (mask G C x).card
  have avoid (S : Finset V) (ind : Independent G S) (x) (sx : x∈S) (y) (ym : y∈mask G C x) : y∉S :=
    fun sy => ind x sx y sy ((G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1)
  have both (x) (xm : x∈(U∩T)∩P) : mask G C x⊆(B\T)\P := by
    obtain ⟨ut,px⟩ := mem_inter.mp xm
    obtain ⟨ux,tx⟩ := mem_inter.mp ut
    exact fun y ym => mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨across x ux ym,avoid T it x tx y ym⟩,avoid P ip x px y ym⟩
  have shared : a.both=0 ∨ 0<b.outside := by
    by_cases empty : a.both=0
    · exact Or.inl empty
    · obtain ⟨x,xm⟩ := card_pos.mp (show 0<((U∩T)∩P).card from Nat.pos_of_ne_zero empty)
      have dmin := (deg x (mem_inter.mp (mem_inter.mp xm).1).1).1
      exact Or.inr (lt_of_lt_of_le dmin (card_le_card (both x xm)))
  have sizes := profile_sizes B T P
  change b.both+b.first+b.second+b.outside=B.card ∧ _ at sizes
  have bound (S : Finset V) (m : ℕ) (sub : ∀ x∈S, d x≤m) : (∑ x∈S,d x)≤S.card*m := by
    simpa only [sum_const,Nat.nsmul_eq_mul] using sum_le_sum (s:=S) sub
  have k := bound ((U∩T)∩P) (min 5 b.outside) (fun x xm => le_min
    (deg x (mem_inter.mp (mem_inter.mp xm).1).1).2 (card_le_card (both x xm)))
  have l := bound ((U∩T)\P) (min 5 (b.second+b.outside)) (fun x xm => by
    obtain ⟨ux,tx⟩ := mem_inter.mp (mem_sdiff.mp xm).1
    apply le_min (deg x ux).2
    have sub : mask G C x⊆B\T := fun y ym => mem_sdiff.mpr ⟨across x ux ym,avoid T it x tx y ym⟩
    exact (card_le_card sub).trans_eq sizes.2.2.2.1.symm)
  have r := bound ((U\T)∩P) (min 5 (b.first+b.outside)) (fun x xm => by
    obtain ⟨ut,px⟩ := mem_inter.mp xm
    have ux := (mem_sdiff.mp ut).1
    apply le_min (deg x ux).2
    have sub : mask G C x⊆B\P := fun y ym => mem_sdiff.mpr ⟨across x ux ym,avoid P ip x px y ym⟩
    exact (card_le_card sub).trans_eq sizes.2.2.2.2.symm)
  have z := bound ((U\T)\P) 5 (fun x xm => (deg x (mem_sdiff.mp (mem_sdiff.mp xm).1).1).2)
  have partition (S K : Finset V) : (∑ x∈S\K,d x)+(∑ x∈S∩K,d x)=∑ x∈S,d x := by
    have eq : S\K∪(S∩K)=S := by ext; simp only [mem_union,mem_sdiff,mem_inter]; tauto
    rw [←sum_union (show Disjoint (S\K) (S∩K) from disjoint_left.mpr fun _ l r => (mem_sdiff.mp l).2 (mem_inter.mp r).2),eq]
  have whole := partition U T
  have tpart := partition (U∩T) P
  have fpart := partition (U\T) P
  change (∑ x∈U,d x)=17 at total
  change (∑ x∈(U∩T)∩P,d x)≤a.both*_ at k
  change (∑ x∈(U∩T)\P,d x)≤a.first*_ at l
  change (∑ x∈(U\T)∩P,d x)≤a.second*_ at r
  change (∑ x∈(U\T)\P,d x)≤a.outside*_ at z
  exact ⟨shared,by unfold sideCapacity; omega⟩

-- In a 6-by-6 bipartite graph with 17 edges and all degrees between
-- one and five, every independent seven-set lies in every independent
-- eight-set. The side profiles account for all possible overlaps.
private theorem central_alignment (C U B T P : Finset V)
    (split : U∪B=C) (dis : Disjoint U B) (uc : U.card=6) (bc : B.card=6)
    (iu : Independent G U) (ib : Independent G B)
    (vol : (∑ x∈C,(mask G C x).card)=34)
    (deg : ∀ x∈C,1≤(mask G C x).card ∧ (mask G C x).card≤5)
    (ts : T⊆C) (ps : P⊆C) (tc : T.card=8) (pc : P.card=7)
    (it : Independent G T) (ip : Independent G P) : P⊆T := by
  classical
  have rev := (union_comm B U).trans split
  have totals (X Y : Finset V) (sum : X∪Y=C) (sep : Disjoint X Y)
      (ix : Independent G X) (iy : Independent G Y) : (∑ i∈Y,(mask G C i).card)=17 := by
    have h := volume_peel G X Y sep
    rw [sum,independent_zero G X ix,independent_zero G Y iy,vol] at h; omega
  have opp (X Y : Finset V) (sum : X∪Y=C) (ind : Independent G X) :
      ∀ x∈X,mask G C x⊆Y := fun x xm y ym => (mem_union.mp (sum.symm ▸ (mem_inter.mp ym).2)).resolve_left
        (fun yx => ind x xm y yx ((G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1))
  let a := profile U T P
  let b := profile B T P
  have au := side_profile_bound G C U B T P (totals B U rev dis.symm ib iu) (opp U B split iu)
    (fun x xm => deg x (split ▸ mem_union_left B xm)) it ip
  have ab := side_profile_bound G C B U T P (totals U B split dis iu ib) (opp B U rev ib)
    (fun x xm => deg x (split ▸ mem_union_right U xm)) it ip
  have splitCard (S : Finset V) (sub : S⊆C) : (U∩S).card+(B∩S).card=S.card := by
    rw [←card_union_of_disjoint (dis.mono inter_subset_left inter_subset_left),
      show U∩S∪(B∩S)=(U∪B)∩S by ext; simp only [mem_union,mem_inter]; tauto,
      split,inter_eq_right.mpr sub]
  have szA := profile_sizes U T P
  have szB := profile_sizes B T P
  obtain ⟨atot,a1,a2,_⟩ := szA
  obtain ⟨btot,b1,b2,_⟩ := szB
  change a.both+a.first+a.second+a.outside=U.card at atot
  change b.both+b.first+b.second+b.outside=B.card at btot
  change a.both+a.first=(U∩T).card at a1
  change b.both+b.first=(B∩T).card at b1
  change a.both+a.second=(U∩P).card at a2
  change b.both+b.second=(B∩P).card at b2
  have p1 := splitCard T ts; have p2 := splitCard P ps
  have h := profile_overlap a b (profile_list _ (atot.trans uc)) (profile_list _ (btot.trans bc))
    ⟨by omega,by omega,au.1,ab.1,au.2,ab.2⟩
  have common := splitCard (T∩P) (inter_subset_left.trans ts)
  change ((U∩T)∩P).card+((B∩T)∩P).card=7 at h
  rw [inter_assoc,inter_assoc] at h
  have eq : T∩P=P := eq_of_subset_of_card_le inter_subset_right (by omega)
  exact eq ▸ (show T∩P⊆T from inter_subset_left)

set_option maxHeartbeats 1400000 in
/-- With six residual edges and residual deficit two, an eight-element
independent set in the central graph contains every independent seven-set. -/
theorem adjacent_sevens_six_central_alignment_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
    (G.induce (F : Set V)).edgeFinset.card=6 → (∑ x∈F,(8-G.degree x))=2 →
    ∀ T⊆C,∀ P⊆C,T.card=8 → P.card=7 →
      (∀ x∈T,∀ y∈T,¬G.Adj x y) → (∀ x∈P,∀ y∈P,¬G.Adj x y) → P⊆T := by
  classical
  intro F C size df T ts P ps tc pc it ip
  let N := G.neighborFinset
  let U := (N u).erase v
  let B := (N v).erase u
  have split : U∪B=C := by
    ext x
    by_cases xu : x=u
    · subst x; simp [U,B,C,N]
    by_cases xv : x=v
    · subst x; simp [U,B,C,N]
    simp [U,B,C,N,xu,xv]
  have ub : Disjoint (N u) (N v) := by simpa [mask,N] using mask_disjoint G sat.prop univ uv
  have uc : U.card=6 := by change ((N u).erase v).card=6; rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr uv),G.card_neighborFinset_eq_degree,du]
  have bc : B.card=6 := by change ((N v).erase u).card=6; rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr uv.symm),G.card_neighborFinset_eq_degree,dv]
  have ind (z r : V) : Independent G ((N z).erase r) := fun x xm y ym =>
    neighbor_independent G sat.prop z x y (mem_erase.mp xm).2 (mem_erase.mp ym).2
  obtain ⟨fc,_,rows,vol⟩ := central_edge_count G sat.prop order mass cap uv du dv bad df
  change F.card=8 at fc
  change (∑ x∈C,(mask G C x).card)=2*(G.induce (F:Set V)).edgeFinset.card+22 at vol
  rw [size] at vol
  refine central_alignment G C U B T P split (ub.mono (erase_subset ..) (erase_subset ..)) uc bc (ind u v) (ind v u) vol ?_ ts ps tc pc it ip
  intro x xc
  let J := mask G F x
  have row := rows x xc
  change (mask G C x).card+J.card=7 at row
  have two := adjacent_sevens_central_pair_86 G sat order mass cap uv du dv bad df x xc
  change 2≤J.card at two
  refine ⟨?_,by omega⟩
  by_contra! zero
  have sj : J⊆F := inter_subset_right
  have only : (F\J).card=1 := by rw [card_sdiff_of_subset sj,fc,show J.card=7 by omega]
  obtain ⟨z,eq⟩ := card_eq_one.mp only
  have zf := (mem_sdiff.mp (show z∈F\J from eq.symm ▸ mem_singleton_self _)).1
  have erase : F.erase z=J := by
    have join := sdiff_union_of_subset sj
    rw [eq,singleton_union] at join
    have nz := (mem_sdiff.mp (show z∈F\J from eq.symm ▸ mem_singleton_self _)).2
    exact join ▸ erase_insert nz
  have ij : Independent G J := fun a am b bm => neighbor_independent G sat.prop x a b (mem_inter.mp am).1 (mem_inter.mp bm).1
  have h := remove_vertex_volume G F zf
  have vF : (∑ i∈F,(mask G F i).card)=2*(G.induce (F:Set V)).edgeFinset.card := FiveHighParts.induced_volume G F
  rw [vF,size,erase,independent_zero G J ij] at h
  exact bad (adjacent_sevens_large_residual_hub_86 G sat order mass cap uv du dv z zf
    (Or.inl ⟨by change 5≤(mask G F z).card; omega,size.le⟩))

#print axioms adjacent_sevens_six_central_alignment_86

set_option maxHeartbeats 1400000 in
/-- A full residual isolate and a full residual leaf with parent of degree
at least seven already force a seventeen-deletion cut. -/
theorem adjacent_sevens_six_isolate_leaf_cut_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F : Set V)).edgeFinset.card=6 → (∑ x∈F,(8-G.degree x))=2 →
    ∀ a∈F,G.degree a=8 → G.neighborFinset a∩F=∅ →
    ∀ l∈F,∀ s∈F,G.degree l=8 → G.neighborFinset l∩F={s} → 7≤G.degree s →
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro F size df a af da ja l lf s sf dl jl ds
  by_contra bad
  let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
  let T := mask G C a
  let P := mask G C l
  have frame := residual_edge_frame G sat.prop order cap uv du dv
  have cardT := frame.2.2.2.1 a af
  have cardP := frame.2.2.2.1 l lf
  change T.card+((G.neighborFinset a∩F).card+(8-G.degree a))=8 at cardT
  change P.card+((G.neighborFinset l∩F).card+(8-G.degree l))=8 at cardP
  rw [da,ja,card_empty] at cardT
  rw [dl,jl,card_singleton] at cardP
  have tc : T.card=8 := by omega
  have pc : P.card=7 := by omega
  have ind (i : V) : Independent G (mask G C i) := fun x xm y ym =>
    neighbor_independent G sat.prop i x y (mem_inter.mp xm).1 (mem_inter.mp ym).1
  have incl := adjacent_sevens_six_central_alignment_86 G sat order mass cap uv du dv bad size df T
    inter_subset_right P inter_subset_right tc pc (ind a) (ind l)
  have sl := (G.mem_neighborFinset _ _).mp (mem_inter.mp (show s∈G.neighborFinset l∩F from jl.symm ▸ mem_singleton_self _)).1
  have n := card_le_card (show mask G T s⊆T\P from fun x xm => mem_sdiff.mpr ⟨(mem_inter.mp xm).2,fun px =>
    neighbor_independent G sat.prop l s x ((G.mem_neighborFinset _ _).mpr sl) (mem_inter.mp px).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp xm).1)⟩)
  rw [card_sdiff_of_subset incl,tc,pc] at n
  have tot := independent_identity G T (ind a)
  have sum : (∑ x∈T,G.degree x)=64 := by
    have h : ∀ x∈T,G.degree x=8 := by
      intro x xm
      have xc := (mem_inter.mp xm).2
      have r := (central_edge_count G sat.prop order mass cap uv du dv bad df).2.2.1 x xc
      have k := central_row G sat.prop uv x xc
      omega
    rw [sum_congr rfl h,sum_const,tc,Nat.nsmul_eq_mul]
  rw [sum,mass] at tot
  have off : s∉T := fun sm => mem_compl.mp sf (mem_sdiff.mp (mem_inter.mp sm).2).1
  have one := shift_into G T {s} (disjoint_singleton_right.mpr off) (fun i im j jm =>
    by rw [mem_singleton.mp im,mem_singleton.mp jm]; exact G.loopless.irrefl _)
  rw [sum_singleton,sum_singleton] at one
  exact bad ⟨fun x => decide (x∈T∪{s}),by omega⟩

#print axioms adjacent_sevens_six_isolate_leaf_cut_86

/-- At residual deficit two, a vertex meeting four or more of six residual
edges suffices for the original cut on all 22 vertices. -/
theorem adjacent_sevens_six_hub_cut_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F : Set V)).edgeFinset.card=6 → (∑ x∈F,(8-G.degree x))=2 →
    ∀ s∈F,4≤(G.neighborFinset s∩F).card → ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro F size df s sf high
  by_cases five : 5≤(G.neighborFinset s∩F).card
  · exact adjacent_sevens_large_residual_hub_86 G sat order mass cap uv du dv s sf (Or.inl ⟨five,size.le⟩)
  have four : (G.neighborFinset s∩F).card=4 := by omega
  by_contra bad
  obtain ⟨_,_,_,_,_,_,_,_,_,seven⟩ := adjacent_sevens_six_square_deficits_86 G sat order mass cap uv du dv bad size df s sf four
  have ds : 7≤G.degree s := by
    by_contra! low
    have hs := seven s (mem_filter.mpr ⟨sf,by omega⟩)
    omega
  obtain ⟨a,af,b,_,_,da,_,_,iso⟩ := adjacent_sevens_six_isolate_twins_86 G sat order mass cap uv du dv bad size df s sf four
  obtain ⟨l,lf,r,_,_,dl,_,_,leaf⟩ := adjacent_sevens_six_leaf_twins_86 G sat order mass cap uv du dv bad size df s sf four
  exact bad (adjacent_sevens_six_isolate_leaf_cut_86 G sat order mass cap uv du dv size df a af da
    ((iso a af).2 (Or.inl rfl)) l lf s sf dl ((leaf l lf).2 (Or.inl rfl)) ds)

#print axioms adjacent_sevens_six_hub_cut_86
end Erdos23AdjacentNine
