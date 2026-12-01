import IsolatedHole

/-! The cubic residual at two adjacent degree-seven vertices. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine
namespace TwelveResidual
open private mask mask_add mask_disjoint neighbor_independent residual_edge_frame Independent
  internal_sum independent_zero volume_union FiveHighParts.induced_volume from AdjacentNine
open private DenseThirteen.holes DenseThirteen.count_holes from Thirteen
open private central_row from FiveCenters
open private root_sides from BicliqueRoot
open private FullCycle.nonroot_budget from FullCycle
open private IsolatedHole.Row IsolatedHole.witness_low IsolatedHole.pair_budget from IsolatedHole
open private ResidualSupports.common_neighbor from Support13
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem central_pairs (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (cap : ∀ i,G.degree i≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let U := (G.neighborFinset u).erase v
    let D := (G.neighborFinset v).erase u
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let J (x : V) := G.neighborFinset x∩F
    (∀ i∈U,(D\G.neighborFinset i).card+1=(J i).card+(8-G.degree i)) ∧
    (∀ j∈D,(U\G.neighborFinset j).card+1=(J j).card+(8-G.degree j)) := by
  classical
  intro U D F J
  let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
  obtain ⟨cover,sep,uc,dc,iu,id'⟩ := root_sides G sat.prop uv du dv
  change U∪D=C at cover
  change Disjoint U D at sep
  have row (P Q : Finset V) (join : P∪Q=C) (pq : Disjoint P Q) (ip : Independent G P)
      (six : Q.card=6) (x) (xm : x∈P) : (Q\G.neighborFinset x).card+1=(J x).card+(8-G.degree x) := by
    have no : mask G P x=∅ := eq_empty_iff_forall_notMem.mpr fun i im =>
      ip x xm i (mem_inter.mp im).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp im).1)
    have parts := mask_add G x P Q pq
    rw [join,no,card_empty,zero_add] at parts
    have xc : x∈C := join ▸ mem_union_left Q xm
    have center := central_row G sat.prop uv x xc
    change 1+(mask G C x).card+(J x).card=G.degree x at center
    have sub : (mask G Q x).card≤Q.card := card_le_card inter_subset_right
    have gap : (Q\G.neighborFinset x).card=Q.card-(mask G Q x).card := by simp only [card_sdiff,mask]
    have := cap x
    omega
  exact ⟨row U D cover sep iu dc,row D U ((union_comm ..).trans cover) sep.symm id' uc⟩

private theorem isolated_witness (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (P Q : Finset V) (pq : Disjoint P Q) (ip : Independent G P) (iq : Independent G Q)
    (small : P.card≤Q.card) {p q : V} (pm : p∈P) (qm : q∈Q) (gap : ¬G.Adj p q)
    (nearP : ∀ i∈P,i≠p → G.Adj q i) (nearQ : ∀ j∈Q,j≠q → G.Adj p j) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    P∪Q=F → ∃ z∈({u,v}:Finset V)ᶜ,G.degree z≠8 ∧ mask G F z={p,q} := by
  classical
  intro F cover
  let U := (G.neighborFinset u).erase v
  let D := (G.neighborFinset v).erase u
  let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
  let B : Finset V := ({u,v}:Finset V)ᶜ
  have pf : p∈F := cover ▸ mem_union_left Q pm
  have qf : q∈F := cover ▸ mem_union_right P qm
  have ne : p≠q := fun h => Finset.disjoint_left.mp pq pm (h ▸ qm)
  obtain ⟨split,apart,_,_,_,_⟩ := root_sides G sat.prop uv du dv
  change U∪D=C at split
  change Disjoint U D at apart
  obtain ⟨fc,_,_,balance,_⟩ := residual_edge_frame G sat.prop order cap uv du dv
  have count := congrArg card cover
  rw [card_union_of_disjoint pq,fc] at count
  have wide : 4≤Q.card := by omega
  have noCommon (z) (zm : z∈F) (zp : G.Adj z p) (zq : G.Adj z q) : False := by
    rcases mem_union.mp (cover.symm ▸ zm) with m|m
    · exact ip z m p pm zp
    · exact iq z m q qm zq
  have conflict {z t x : V} (zt : G.Adj z t) (zx : G.Adj z x) : ¬G.Adj t x :=
    neighbor_independent G sat.prop z t x ((G.mem_neighborFinset _ _).mpr zt) ((G.mem_neighborFinset _ _).mpr zx)
  have pair (z) (zp : G.Adj z p) (zq : G.Adj z q) : mask G F z={p,q} := by
    ext i
    constructor
    · intro m
      obtain ⟨im,if'⟩ := mem_inter.mp m
      have zi := (G.mem_neighborFinset _ _).mp im
      rcases mem_union.mp (cover.symm ▸ if') with a|b
      · exact mem_insert.mpr (Or.inl (by by_contra h; exact conflict zq zi (nearP i a h)))
      · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (by by_contra h; exact conflict zp zi (nearQ i b h))))
    · intro m
      simp only [mem_insert,mem_singleton] at m
      rcases m with rfl|rfl
      · exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr zp,pf⟩
      · exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr zq,qf⟩
  have localQ : mask G F q=P.erase p := by
    ext x
    constructor
    · intro m
      have qx := (G.mem_neighborFinset _ _).mp (mem_inter.mp m).1
      rcases mem_union.mp (cover.symm ▸ (mem_inter.mp m).2) with a|b
      · exact mem_erase.mpr ⟨fun h => gap (h ▸ qx.symm),a⟩
      · exact False.elim (iq q qm x b qx)
    · intro m
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (nearP x (mem_erase.mp m).2 (mem_erase.mp m).1),
        cover ▸ mem_union_left Q (mem_erase.mp m).2⟩
  have vol : (mask G U q).card+(mask G D q).card+(8-G.degree q)=Q.card+1 := by
    have h := balance q qf
    change (mask G C q).card+((mask G F q).card+(8-G.degree q))=8 at h
    rw [←split,mask_add G q U D apart,localQ,card_erase_of_mem pm] at h
    have pos := card_pos.mpr (show P.Nonempty from ⟨p,pm⟩)
    omega
  have vol' : (mask G D q).card+(mask G U q).card+(8-G.degree q)=Q.card+1 := by omega
  have fb (x) (xf : x∈F) : x∈B := by
    have n : ¬G.Adj u x ∧ ¬G.Adj v x := by simpa [F] using xf
    apply mem_compl.mpr
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · exact n.2 uv.symm
    · exact n.1 uv
  have sideInfo (x) (xm : x∈C) : x∈B ∧ x∉F :=
    ⟨mem_compl.mpr (mem_sdiff.mp xm).2,fun xf => (mem_compl.mp xf) (mem_sdiff.mp xm).1⟩
  have um (x) (xm : x∈U) := sideInfo x (split ▸ mem_union_left D xm)
  have dm (x) (xm : x∈D) := sideInfo x (split ▸ mem_union_right U xm)
  have budget := FullCycle.nonroot_budget G order mass cap uv du dv B disjoint_compl_right
  have touch (k l x : V) (kl : G.Adj k l) (kx : ¬G.Adj k x) (lx : ¬G.Adj l x) :
      (mask G ((G.neighborFinset k).erase l) x).Nonempty := by
    obtain ⟨z,kz,xz⟩ := ResidualSupports.common_neighbor G sat (show k≠x from fun eq => lx (eq ▸ kl.symm)) kx
    exact ⟨z,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xz,
      mem_erase.mpr ⟨fun eq => lx (eq ▸ xz.symm),(G.mem_neighborFinset _ _).mpr kz⟩⟩⟩
  have hits (x) (xf : x∈F) : (mask G U x).Nonempty ∧ (mask G D x).Nonempty := by
    have n : ¬G.Adj u x ∧ ¬G.Adj v x := by simpa [F] using xf
    exact ⟨touch u v x uv n.1 n.2,touch v u x uv.symm n.2 n.1⟩
  obtain ⟨rowU,rowD⟩ := central_pairs G sat cap uv du dv
  have lowU := IsolatedHole.witness_low G sat.prop U D F p q Q.card ne wide pair rowU rowD
    (hits p pf).2 (hits q qf).2 vol (fun y ym => IsolatedHole.pair_budget G budget (dm y ym).1 (fb q qf)
      (fun eq => (dm y ym).2 (eq ▸ qf)))
  have lowD := IsolatedHole.witness_low G sat.prop D U F p q Q.card ne wide pair rowD rowU
    (hits p pf).1 (hits q qf).1 vol' (fun y ym => IsolatedHole.pair_budget G budget (um y ym).1 (fb q qf)
      (fun eq => (um y ym).2 (eq ▸ qf)))
  obtain ⟨z,pz,qz⟩ := ResidualSupports.common_neighbor G sat ne gap
  have zp := pz.symm
  have zq := qz.symm
  have zf : z∉F := fun zm => noCommon z zm zp zq
  have zn : z∈G.neighborFinset u∪G.neighborFinset v := by by_contra h; exact zf (mem_compl.mpr h)
  have zroot : z∉({u,v}:Finset V) := by
    have pn : ¬G.Adj u p ∧ ¬G.Adj v p := by simpa [F] using pf
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · exact pn.1 zp
    · exact pn.2 zp
  have side : z∈U ∨ z∈D := mem_union.mp (split.symm ▸ (mem_sdiff.mpr ⟨zn,zroot⟩ : z∈C))
  have zl : G.degree z≠8 := side.elim (fun m => lowU z m zp zq) (fun m => lowD z m zp zq)
  exact ⟨z,mem_compl.mpr zroot,zl,pair z zp zq⟩

/-- In any residual bipartition, at most two opposite pairs can each
be the only missing link of both endpoints. -/
theorem adjacent_sevens_isolated_pairs_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    ∀ P Q : Finset V,P∪Q=F → Disjoint P Q → P.card≤Q.card →
    (∀ i∈P,∀ j∈P,¬G.Adj i j) → (∀ i∈Q,∀ j∈Q,¬G.Adj i j) →
    ((P ×ˢ Q).filter fun e => ¬G.Adj e.1 e.2 ∧
      (∀ i∈P,i≠e.1 → G.Adj e.2 i) ∧ (∀ j∈Q,j≠e.2 → G.Adj e.1 j)).card≤2 := by
  classical
  intro F P Q join sep small ip iq
  let H := (P ×ˢ Q).filter fun e => ¬G.Adj e.1 e.2 ∧
      (∀ i∈P,i≠e.1 → G.Adj e.2 i) ∧ (∀ j∈Q,j≠e.2 → G.Adj e.1 j)
  let K := ({u,v}:Finset V)ᶜ
  let B := K.filter fun z => G.degree z≠8
  have budget := FullCycle.nonroot_budget G order mass cap uv du dv K disjoint_compl_right
  have bound := sum_le_sum_of_subset (f:=fun z => 8-G.degree z) (show B⊆K from filter_subset ..)
  have counts := sum_le_sum (s:=B) (f:=fun _ => 1) (g:=fun z => 8-G.degree z)
    (fun z m => by have := (mem_filter.mp m).2; have := cap z; omega)
  simp only [sum_const,Nat.nsmul_eq_mul,mul_one] at counts
  have two : B.card≤2 := by omega
  have lift (e : ↥H) : ∃ z : ↥B, mask G F z.val={e.val.1,e.val.2} := by
    obtain ⟨em,gap,first,second⟩ := mem_filter.mp e.property
    obtain ⟨pm,qm⟩ := mem_product.mp em
    obtain ⟨z,zk,low,pair⟩ := isolated_witness G sat order mass cap uv du dv P Q sep ip iq small pm qm gap first second join
    exact ⟨⟨z,mem_filter.mpr ⟨zk,low⟩⟩,pair⟩
  choose w spec using lift
  have inj : Function.Injective w := by
    intro a b same
    have eq : ({a.val.1,a.val.2}:Finset V)={b.val.1,b.val.2} := by rw [←spec a,←spec b,same]
    obtain ⟨ap,aq⟩ := mem_product.mp (mem_filter.mp a.property).1
    obtain ⟨bp,bq⟩ := mem_product.mp (mem_filter.mp b.property).1
    have e1 := eq ▸ (mem_insert_self a.val.1 {a.val.2})
    have e2 : a.val.2∈({b.val.1,b.val.2}:Finset V) := eq ▸ (by simp : a.val.2∈({a.val.1,a.val.2}:Finset V))
    simp only [mem_insert,mem_singleton] at e1 e2
    exact Subtype.ext (Prod.ext (e1.resolve_right (fun h => Finset.disjoint_left.mp sep ap (h ▸ bq)))
      (e2.resolve_left (fun h => Finset.disjoint_left.mp sep (h ▸ bp) aq)))
  have card := Fintype.card_le_of_injective w inj
  simpa only [Fintype.card_coe] using card.trans (show Fintype.card ↥B≤2 by simpa using two)

#print axioms adjacent_sevens_isolated_pairs_86

/-- Each root side has at least 31 minus the residual edge count incidences
with the residual. In particular each side sees an independent four-set
in one row whenever the residual has at most twelve edges. -/
theorem adjacent_sevens_wide_rows_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let U := (G.neighborFinset u).erase v
    let D := (G.neighborFinset v).erase u
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let e := (G.induce (F:Set V)).edgeFinset.card
    ∀ S∈({U,D}:Finset (Finset V)),
      31≤e+(∑ z∈S,(G.neighborFinset z∩F).card) ∧
      (e≤12 → ∃ z∈S,4≤(G.neighborFinset z∩F).card) := by
  classical
  intro U D F e
  let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
  let K := ({u,v}:Finset V)ᶜ
  let d (z : V) := 8-G.degree z
  let count (S T : Finset V) := ∑ z∈S,(mask G T z).card
  obtain ⟨join,sep,uc,dc,_,_⟩ := root_sides G sat.prop uv du dv
  change U∪D=C at join
  change Disjoint U D at sep
  change U.card=6 at uc
  change D.card=6 at dc
  obtain ⟨fc,_,_,width,_⟩ := residual_edge_frame G sat.prop order cap uv du dv
  have sums := sum_congr (s₁:=F) rfl (fun i im => width i im)
  change (∑ i∈F,((mask G C i).card+((mask G F i).card+d i)))=(∑ _i∈F,8) at sums
  change F.card=8 at fc
  have vol : (∑ i∈F,(mask G F i).card)=2*e := FiveHighParts.induced_volume G F
  rw [sum_add_distrib,sum_add_distrib,vol,sum_const,fc,Nat.nsmul_eq_mul,internal_sum G F C,
    ←join,sum_union sep] at sums
  change count U F+count D F+(2*e+∑ i∈F,d i)=8*8 at sums
  have budget := FullCycle.nonroot_budget G order mass cap uv du dv K disjoint_compl_right
  have apart : Disjoint C F := Finset.disjoint_left.mpr fun _ cm fm => mem_compl.mp fm (mem_sdiff.mp cm).1
  have inside : C∪F⊆K := by
    intro i im
    rcases mem_union.mp im with cm|fm
    · exact mem_compl.mpr (mem_sdiff.mp cm).2
    · have no : ¬G.Adj u i ∧ ¬G.Adj v i := by simpa [F] using fm
      apply mem_compl.mpr
      simp only [mem_insert,mem_singleton]; rintro (rfl|rfl)
      · exact no.2 uv.symm
      · exact no.1 uv
  have bound := sum_le_sum_of_subset (f:=d) inside
  rw [sum_union apart,←join,sum_union sep] at bound
  change (∑ z∈K,d z)≤2 at budget
  obtain ⟨rowU,rowD⟩ := central_pairs G sat cap uv du dv
  have tally (S T : Finset V) (row : IsolatedHole.Row G S T F) (sc : S.card=6) (tc : T.card=6) :
      count S T+count S F+(∑ z∈S,d z)=42 := by
    have rows (z) (zm : z∈S) : (mask G T z).card+(mask G F z).card+d z=7 := by
      have r := row z zm
      have bound := card_le_card (show mask G T z⊆T from inter_subset_right)
      have compl : (T\G.neighborFinset z).card=T.card-(mask G T z).card := by simp only [card_sdiff,mask]
      dsimp [d]; omega
    have s := sum_congr (s₁:=S) rfl rows
    simpa only [sum_add_distrib,sum_const,sc,Nat.nsmul_eq_mul,count] using s
  have a := tally U D rowU uc dc
  have b := tally D U rowD dc uc
  have flip : count D U=count U D := internal_sum G D U
  rw [flip] at b
  have output (S : Finset V) (six : S.card=6) (lo : 31≤e+count S F) :
      31≤e+count S F ∧ (e≤12 → ∃ z∈S,4≤(mask G F z).card) := by
    refine ⟨lo,?_⟩
    intro small
    by_contra! none
    have h := sum_le_sum (fun z (zm : z∈S) => show (mask G F z).card≤3 by have := none z zm; omega)
    rw [sum_const,six,Nat.nsmul_eq_mul] at h
    change count S F≤6*3 at h
    omega
  intro S sm
  rcases mem_insert.mp sm with rfl|other
  · exact output _ uc (by omega)
  · obtain rfl := mem_singleton.mp other
    exact output _ dc (by omega)

#print axioms adjacent_sevens_wide_rows_86

/-- The eight residual vertices cannot all have internal degree three. -/
theorem adjacent_sevens_not_cubic_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    ∃ x∈F,(G.neighborFinset x∩F).card≠3 := by
  classical
  intro F
  by_contra! cubic
  change ∀ x∈F,(mask G F x).card=3 at cubic
  have fc : F.card=8 := (residual_edge_frame G sat.prop order cap uv du dv).1
  have vol := FiveHighParts.induced_volume G F
  change (∑ x∈F,(mask G F x).card)=2*(G.induce (F:Set V)).edgeFinset.card at vol
  have cubes : (∑ x∈F,(mask G F x).card)=24 := by
    rw [sum_congr rfl (fun x xm => cubic x xm),sum_const,fc]; decide
  have twelve : (G.induce (F:Set V)).edgeFinset.card≤12 := by omega
  let U := (G.neighborFinset u).erase v
  have wide := adjacent_sevens_wide_rows_86 G sat order mass cap uv du dv U (mem_insert_self ..)
  obtain ⟨z,_,big⟩ := wide.2 twelve
  obtain ⟨P,sub,pc⟩ := exists_subset_card_eq big
  have pf : P⊆F := sub.trans inter_subset_right
  let Q := F\P
  have join : P∪Q=F := union_sdiff_of_subset pf
  have dis : Disjoint P Q := disjoint_sdiff
  have qc : Q.card=4 := by rw [card_sdiff_of_subset pf,fc,pc]
  have ip : Independent G P := fun i im j jm => neighbor_independent G sat.prop z i j
    (mem_inter.mp (sub im)).1 (mem_inter.mp (sub jm)).1
  have pRow (p) (pm : p∈P) : (mask G Q p).card=3 := by
    have split := mask_add G p P Q dis
    rw [join,cubic p (pf pm)] at split
    have nil : mask G P p=∅ := eq_empty_iff_forall_notMem.mpr fun x xm => ip p pm x
      (mem_inter.mp xm).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp xm).1)
    simpa [nil] using split.symm
  have qf : Q⊆F := sdiff_subset
  have qb (q) (qm : q∈Q) : (mask G P q).card≤3 := (card_le_card (show mask G P q⊆mask G F q from fun _ m => mem_inter.mpr ⟨(mem_inter.mp m).1,pf (mem_inter.mp m).2⟩)).trans_eq (cubic q (qf qm))
  have sum : (∑ q∈Q,(mask G P q).card)=∑ _q∈Q,3 := by
    rw [internal_sum G Q P,sum_congr rfl pRow,sum_const,sum_const,pc,qc]
  have qRow := (sum_eq_sum_iff_of_le qb).mp sum
  have iq : Independent G Q := by
    intro q qm y ym edge
    have split := mask_add G q P Q dis
    rw [join,cubic q (qf qm),qRow q qm] at split
    have xm : y∈mask G Q q := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr edge,ym⟩
    have pos := card_pos.mpr (show (mask G Q q).Nonempty from ⟨y,xm⟩)
    omega
  let H := (P ×ˢ Q).filter fun e => ¬G.Adj e.1 e.2 ∧
      (∀ i∈P,i≠e.1 → G.Adj e.2 i) ∧ (∀ j∈Q,j≠e.2 → G.Adj e.1 j)
  have bound : H.card≤2 := adjacent_sevens_isolated_pairs_86 G sat order mass cap uv du dv P Q join dis (by omega) ip iq
  have unique (a : V) (S : Finset V) (sc : S.card=4) (deg : (mask G S a).card=3) :
      ∃ b∈S,¬G.Adj a b ∧ ∀ j∈S,j≠b → G.Adj a j := by
    have card : (S\G.neighborFinset a).card=1 := by
      rw [card_sdiff,sc]; change 4-(mask G S a).card=1; omega
    obtain ⟨b,one⟩ := card_eq_one.mp card
    have bm := mem_sdiff.mp (one.symm ▸ mem_singleton_self b : b∈S\G.neighborFinset a)
    refine ⟨b,bm.1,fun h => bm.2 ((G.mem_neighborFinset _ _).mpr h),?_⟩
    intro j jm jb
    by_contra no
    have missing : j∈S\G.neighborFinset a := mem_sdiff.mpr ⟨jm,fun m => no ((G.mem_neighborFinset _ _).mp m)⟩
    exact jb (mem_singleton.mp (one ▸ missing))
  have all : P⊆H.image Prod.fst := by
    intro p pm
    obtain ⟨q,qm,gap,otherQ⟩ := unique p Q qc (pRow p pm)
    obtain ⟨p',_,_,otherP⟩ := unique q P pc (qRow q qm)
    have eq : p=p' := by by_contra distinct; exact gap (otherP p pm distinct).symm
    subst p'
    have pair : (p,q)∈H := mem_filter.mpr ⟨mem_product.mpr ⟨pm,qm⟩,gap,otherP,otherQ⟩
    exact mem_image_of_mem Prod.fst pair
  have h := (card_le_card all).trans card_image_le
  omega

#print axioms adjacent_sevens_not_cubic_86
private theorem near_edge (ht : G.CliqueFree 3) (F : Finset V) (fc : F.card=8)
    (size : (G.induce (F:Set V)).edgeFinset.card=12) (noncubic : ∃ x∈F,(mask G F x).card≠3) :
    ∃ x∈F,∃ y∈F,G.Adj x y ∧ 7≤(mask G F x∪mask G F y).card := by
  classical
  let N := mask G F
  let d (x : V) := (N x).card
  have vol := FiveHighParts.induced_volume G F
  change (∑ i∈F,d i)=2*(G.induce (F:Set V)).edgeFinset.card at vol
  rw [size] at vol
  by_contra! fail
  have edgeBound (x) (hx : x∈F) (y) (hy : y∈N x) : d x+d y≤6 := by
    have adj := (G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1
    have h := fail x hx y (mem_inter.mp hy).2 adj
    rw [card_union_of_disjoint (mask_disjoint G ht F adj)] at h
    exact Nat.le_of_lt_succ h
  have filt (x) : N x=F.filter (G.Adj x) := by ext; simp [N,mask,and_comm]
  have exchange : (∑ x∈F, ∑ y∈N x, d y)=∑ y∈F,d y*d y := by
    simp only [filt,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl; intro y _
    simp_rw [G.adj_comm _ y]
    rw [←sum_filter,←filt,sum_const,Nat.nsmul_eq_mul]
  have upper (x) (hx : x∈F) : d x*d x+(∑ y∈N x,d y)≤d x*6 := by
    have s := sum_le_sum (fun y hy => edgeBound x hx y hy)
    simpa only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] using s
  have bound := sum_le_sum upper
  rw [sum_add_distrib,exchange,←sum_mul] at bound
  have square (k : ℕ) : 6*k≤k*k+9 := by nlinarith [sq_nonneg ((k:ℤ)-3)]
  obtain ⟨z,zm,neq⟩ := noncubic
  have strict : 6*d z<d z*d z+9 := by
    have hn : (d z:ℤ)≠3 := by exact_mod_cast neq
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]
  have lower := sum_lt_sum (s:=F) (fun x _ => square (d x)) ⟨z,zm,strict⟩
  rw [←mul_sum,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,fc] at lower
  omega

/-- At twelve edges a nonbipartite residual has one vertex meeting every odd
cycle. Deleting it leaves two independent sets of sizes three and four.
Its neighbors force a rectangle of missing pairs. There is exactly one
additional hole if either marked side is a singleton, and none when both
marked sides have size two. -/
theorem adjacent_sevens_twelve_shapes_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=12 →
    (∃ P Q : Finset V,P∪Q=F ∧ Disjoint P Q ∧
      (∀ i∈P,∀ j∈P,¬G.Adj i j) ∧ (∀ i∈Q,∀ j∈Q,¬G.Adj i j)) ∨
    ∃ z∈F,∃ P Q : Finset V,P∪Q=F.erase z ∧ Disjoint P Q ∧ P.card=3 ∧ Q.card=4 ∧
      (∀ i∈P,∀ j∈P,¬G.Adj i j) ∧ (∀ i∈Q,∀ j∈Q,¬G.Adj i j) ∧
      let A := G.neighborFinset z∩P
      let B := G.neighborFinset z∩Q
      let H := (P ×ˢ Q).filter fun ij => ¬G.Adj ij.1 ij.2
      A ×ˢ B⊆H ∧
      ((0<A.card ∧ A.card<3 ∧ 0<B.card ∧ B.card<4 ∧ (A.card=1 ∨ B.card=1) ∧ (H \ (A ×ˢ B)).card=1) ∨
       (A.card=2 ∧ B.card=2 ∧ H=A ×ˢ B)) := by
  classical
  intro F size
  have ht := sat.prop
  have fc : F.card=8 := (residual_edge_frame G ht order cap uv du dv).1
  let N := mask G F
  have noncubic := adjacent_sevens_not_cubic_86 G sat order mass cap uv du dv
  obtain ⟨u',uf,v',vf,uv',near⟩ := near_edge G ht F fc size noncubic
  have ordered : ∃ r∈F,∃ s∈F,G.Adj r s ∧ 7≤(N r∪N s).card ∧ (N r).card≤(N s).card := by
    by_cases small : (N u').card≤(N v').card
    · exact ⟨u',uf,v',vf,uv',near,small⟩
    · exact ⟨v',vf,u',uf,uv'.symm,(union_comm (N v') (N u')).symm ▸ near,(le_of_not_ge small)⟩
  obtain ⟨r,rf,s,sf,rs,seven,sort⟩ := ordered
  let P := N r
  let Q := N s
  have ps : P⊆F := inter_subset_right
  have qs : Q⊆F := inter_subset_right
  have sub := union_subset ps qs
  have sep : Disjoint P Q := mask_disjoint G ht F rs
  have free (x) : Independent G (N x) := fun i im j jm => neighbor_independent G ht x i j (mem_inter.mp im).1 (mem_inter.mp jm).1
  by_cases all' : P∪Q=F
  · exact Or.inl ⟨P,Q,all',sep,free r,free s⟩
  have short := card_lt_card (ssubset_of_subset_of_ne sub all')
  change 7≤(P∪Q).card at seven
  have pc : (P∪Q).card=7 := by omega
  have pc' := card_union_of_disjoint sep
  have one : (F\(P∪Q)).card=1 := by rw [card_sdiff_of_subset sub,fc,pc]
  obtain ⟨z,one⟩ := card_eq_one.mp one
  have zm : z∈F\(P∪Q) := one.symm ▸ mem_singleton_self _
  obtain ⟨zf,off⟩ := mem_sdiff.mp zm
  have zp : z∉P := fun m => off (mem_union_left Q m)
  have zq : z∉Q := fun m => off (mem_union_right P m)
  have cover : (P∪Q)∪{z}=F := one ▸ union_sdiff_of_subset sub
  have erase : P∪Q=F.erase z := by rw [←cover,union_singleton,erase_insert off]
  let A := mask G P z
  let B := mask G Q z
  have split (S R : Finset V) (sj : S∪R=P∪Q) (apart : Disjoint S R)
      (iS : Independent G S) (iR : Independent G R) (mz : mask G S z=∅) :
      ∃ X Y : Finset V,X∪Y=F ∧ Disjoint X Y ∧ Independent G X ∧ Independent G Y := by
    have zS : z∉S := fun m => off (sj ▸ mem_union_left R m)
    have zR : z∉R := fun m => off (sj ▸ mem_union_right S m)
    have ind : Independent G (insert z S) := by
      intro x xm y ym xy
      have forbid (i) (m : i∈S) (zi : G.Adj z i) : False := (notMem_empty i) (mz ▸
        (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr zi,m⟩ : i∈mask G S z))
      rcases mem_insert.mp xm with e|m <;> rcases mem_insert.mp ym with e'|m'
      · exact xy.ne (e.trans e'.symm)
      · exact forbid _ m' (e ▸ xy)
      · exact forbid _ m (e' ▸ xy.symm)
      · exact iS x m y m' xy
    refine ⟨insert z S,R,?_,disjoint_insert_left.mpr ⟨zR,apart⟩,ind,iR⟩
    rw [insert_union,sj,←cover,union_singleton]
  by_cases a0 : A=∅
  · exact Or.inl (split P Q rfl sep (free r) (free s) a0)
  by_cases b0 : B=∅
  · exact Or.inl (split Q P (union_comm ..) sep.symm (free s) (free r) b0)
  have aPos : 0<A.card := card_pos.mpr (nonempty_iff_ne_empty.mpr a0)
  have bPos : 0<B.card := card_pos.mpr (nonempty_iff_ne_empty.mpr b0)
  have missed (x t) (tF : t∈F) (xt : G.Adj x t) (out : z∉N t) : (mask G (N x) z).card<(N x).card := by
    apply card_lt_card (ssubset_of_subset_of_ne inter_subset_right ?_)
    intro eq
    have tm : t∈N x := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xt,tF⟩
    have included : t∈G.neighborFinset z∩N x := eq.symm ▸ tm
    have tz := (G.mem_neighborFinset _ _).mp (mem_inter.mp included).1
    exact out (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr tz.symm,zf⟩)
  have aLt := missed r s sf rs zq
  have bLt := missed s r rf rs.symm zp
  let H := DenseThirteen.holes G P Q
  have rect : A ×ˢ B⊆H := by
    intro xy m
    obtain ⟨am,bm⟩ := mem_product.mp m
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_inter.mp am).2,(mem_inter.mp bm).2⟩,
      neighbor_independent G ht z _ _ (mem_inter.mp am).1 (mem_inter.mp bm).1⟩
  have forced := card_le_card rect
  rw [card_product] at forced
  have gaps := DenseThirteen.count_holes G P Q
  change (∑ i∈P,(mask G Q i).card)+H.card=P.card*Q.card at gaps
  have inner := volume_union G P Q sep
  rw [independent_zero G P (free r),independent_zero G Q (free s),internal_sum G Q P] at inner
  have outer := volume_union G (P∪Q) {z} (disjoint_singleton_right.mpr off)
  have iz : Independent G {z} := fun x xm y ym xy => xy.ne ((mem_singleton.mp xm).trans (mem_singleton.mp ym).symm)
  have vol := FiveHighParts.induced_volume G F
  change (∑ x∈F,(mask G F x).card)=2*(G.induce (F:Set V)).edgeFinset.card at vol
  rw [cover,vol,size,inner,independent_zero G {z} iz,sum_singleton,mask_add G z P Q sep] at outer
  change 2*12=_+0+2*(A.card+B.card) at outer
  have numbers {p q a b h : ℕ} (sum : p+q=7) (ord : p≤q)
      (ap : 0<a ∧ a<p) (bp : 0<b ∧ b<q)
      (balance : 12+h=p*q+a+b) (bound : a*b≤h) :
      p=3 ∧ q=4 ∧ (((a=1 ∨ b=1) ∧ h=a*b+1) ∨ (a=2 ∧ b=2 ∧ h=a*b)) := by
    have lim : p≤3 := by omega
    have ai : a≤2 := by omega
    interval_cases p <;> interval_cases a <;> omega
  change A.card<P.card at aLt
  change B.card<Q.card at bLt
  obtain ⟨p3,q4,patterns⟩ := numbers (p:=P.card) (q:=Q.card) (a:=A.card) (b:=B.card)
    (h:=H.card) (by omega) sort ⟨aPos,aLt⟩ ⟨bPos,bLt⟩ (by omega) forced
  refine Or.inr ⟨z,zf,P,Q,erase,sep,p3,q4,free r,free s,rect,?_⟩
  change (0<A.card ∧ A.card<3 ∧ 0<B.card ∧ B.card<4 ∧ (A.card=1 ∨ B.card=1) ∧
      (H \ (A ×ˢ B)).card=1) ∨ (A.card=2 ∧ B.card=2 ∧ H=A ×ˢ B)
  rcases patterns with ⟨one,extra⟩|⟨twoA,twoB,same⟩
  · exact Or.inl ⟨aPos,by omega,bPos,by omega,one,by rw [card_sdiff_of_subset rect,card_product,extra]; omega⟩
  · exact Or.inr ⟨twoA,twoB,(eq_of_subset_of_card_le rect (by rw [card_product,same])).symm⟩

#print axioms adjacent_sevens_twelve_shapes_86
/-- Two deletions suffice inside every twelve-edge residual. The partition
cost counts actual undirected edges of the two induced sides. -/
theorem adjacent_sevens_twelve_two_edge_partition_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=12 → ∃ X Y : Finset V,X∪Y=F ∧ Disjoint X Y ∧
      (G.induce (X:Set V)).edgeFinset.card+(G.induce (Y:Set V)).edgeFinset.card≤2 := by
  classical
  intro F size
  have no_edges (X : Finset V) (ix : Independent G X) : (G.induce (X:Set V)).edgeFinset.card=0 := by
    have v := FiveHighParts.induced_volume G X
    change (∑ i∈X,(mask G X i).card)=2*(G.induce (X:Set V)).edgeFinset.card at v
    rw [independent_zero G X ix] at v
    omega
  rcases adjacent_sevens_twelve_shapes_86 G sat order mass cap uv du dv size with
    ⟨P,Q,join,dis,ip,iq⟩ | ⟨z,zf,P,Q,join,dis,_,_,ip,iq,_,cases⟩
  · exact ⟨P,Q,join,dis,by rw [no_edges _ ip,no_edges _ iq]; decide⟩
  have two : (mask G P z).card≤2 := by
    rcases cases with h|h
    · exact Nat.le_of_lt_succ h.2.1
    · exact h.1.le
  have side (S R : Finset V) (j : S∪R=F.erase z) (d : Disjoint S R) (isS : Independent G S)
      (isR : Independent G R) (one : (mask G S z).card≤2) :
      ∃ P Q : Finset V,P∪Q=F ∧ Disjoint P Q ∧
        (G.induce (P:Set V)).edgeFinset.card+(G.induce (Q:Set V)).edgeFinset.card≤2 := by
    have off : z∉S∪R := j ▸ notMem_erase z F
    have zs : z∉S := fun m => off (mem_union_left R m)
    have zr : z∉R := fun m => off (mem_union_right S m)
    have ie : Independent G {z} := fun x xm y ym xy => xy.ne ((mem_singleton.mp xm).trans (mem_singleton.mp ym).symm)
    have v := volume_union G S {z} (disjoint_singleton_right.mpr zs)
    rw [independent_zero G S isS,independent_zero G {z} ie,sum_singleton] at v
    have k := FiveHighParts.induced_volume G (S∪{z})
    change (∑ i∈S∪{z},(mask G (S∪{z}) i).card)=2*(G.induce (↑(S∪{z} : Finset V) : Set V)).edgeFinset.card at k
    refine ⟨S∪{z},R,?_,disjoint_union_left.mpr ⟨d,disjoint_singleton_left.mpr zr⟩,?_⟩
    · rw [union_singleton,insert_union,j,insert_erase zf]
    · rw [no_edges R isR]; omega
  exact side P Q join dis ip iq two

#print axioms adjacent_sevens_twelve_two_edge_partition_86

end TwelveResidual
end Erdos23AdjacentNine
