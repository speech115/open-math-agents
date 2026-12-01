import CubicResidual

/-! Excluding the complete pentagon blow-up of widths 1,2,2,1,2. -/
open Finset SimpleGraph
namespace Erdos23AdjacentNine
namespace PentagonTwelve
open FullCycle
open private FullCycle.counts FullCycle.sum_types from PentagonBridge
open private ResidualSupports.common_neighbor ResidualSupports.row_card from Support13
open private TwelveResidual.central_pairs from CubicResidual
open private mask mask_add neighbor_independent residual_edge_frame Independent independent_zero volume_union FiveHighParts.induced_volume from AdjacentNine
open private root_sides from BicliqueRoot
open private FullCycle.nonroot_budget from FullCycle
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

private def lab : Fin 8 → Fin 5 := ![0,1,1,2,2,3,4,4]
private abbrev Row := Finset (Fin 8)
private def free (S : Row) := ∀ i∈S,∀ j∈S,step (lab i) (lab j)=false
private instance (S : Row) : Decidable (free S) := by unfold free; infer_instance
private def ss : Row := {0,5}
private def tt : Row := {6,7}
private def zone (S : Row) : Fin 5 :=
  if (S∩ss).card=2 then 2 else if (S∩ss).card=1 then 1 else
  if (S∩tt).card=2 then 4 else if (S∩tt).card=1 then 3 else 0
private def sw : Fin 5 → ℕ := ![0,1,2,0,0]
private def tw : Fin 5 → ℕ := ![0,0,0,1,2]
private def width : Fin 5 → ℕ := ![2,3,2,3,4]
private def coll (i j : Fin 5) := decide (2<sw i+sw j ∨ 2<tw i+tw j)
private theorem shape : ∀ S : Row, free S →
  S.card≤width (zone S) ∧ (S∩ss).card=sw (zone S) ∧ (S∩tt).card=tw (zone S) := by decide
private theorem forced {S T : Row} (fs : free S) (ft : free T) (h : coll (zone S) (zone T)=true) : ¬Disjoint S T := by
  intro dis
  have bound (M : Row) : (S∩M).card+(T∩M).card≤M.card := by
    rw [←card_union_of_disjoint (dis.mono inter_subset_left inter_subset_left)]
    exact card_le_card (union_subset inter_subset_right inter_subset_right)
  have f := shape S fs
  have g := shape T ft
  have a := bound ss
  have b := bound tt
  rw [f.2.1,g.2.1] at a
  rw [f.2.2,g.2.2] at b
  have sc : ss.card=2 := by decide
  have tc : tt.card=2 := by decide
  unfold coll at h
  exact (of_decide_eq_true h).elim (by omega) (by omega)

private abbrev Counts := Fin 5 → ℕ
private def dot (a b : Counts) := a 0*b 0+a 1*b 1+a 2*b 2+a 3*b 3+a 4*b 4
private theorem dot_eq (a b : Counts) : dot a b=∑ i,a i*b i := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,←add_assoc]; rfl
private def lower (a : Counts) (i : Fin 5) :=
  a 0*(if coll i 0 then 1 else 0)+a 1*(if coll i 1 then 1 else 0)+
  a 2*(if coll i 2 then 1 else 0)+a 3*(if coll i 3 then 1 else 0)+a 4*(if coll i 4 then 1 else 0)
private def fee (a b : Counts) := dot a (fun i => lower b i+1-width i)
private def sideOK (a : Counts) := decide (19≤dot a width)
private def ok (a b : Counts) := decide (dot a sw+dot b sw≤8 ∧ dot a tw+dot b tw≤12 ∧
  (8-(dot a sw+dot b sw))+(12-(dot a tw+dot b tw))+fee a b+fee b a≤2)
private def result (a b : Counts) := decide (a 4=3 ∧ b 4=3 ∧ a 3=0 ∧ b 3=0 ∧ dot a sw+dot b sw=6)
private def profiles := (List.Nat.antidiagonalTuple 5 6).filter sideOK
set_option maxRecDepth 32000 in
private theorem scan : profiles.all (fun a => profiles.all (fun b => !ok a b || result a b))=true := by decide +kernel

private def block (b : Bool) : Row := if b then {3,4,6,7} else {1,2,6,7}
private def pin (b : Bool) : Fin 8 := if b then 3 else 1
private theorem large : ∀ S : Row,free S → zone S=4 → 4≤S.card → ∃ b,S=block b := by decide
private theorem other : ∀ S : Row,free S → Disjoint (block true) S → Disjoint (block false) S → S.card≤2 := by decide
private theorem selectPin : ∀ b c,pin b∈block b ∧ (pin b∈block c → c=b) := by decide
private theorem twins : ∀ S : Row,zone S=4 → (6 : Fin 8)∈S := by decide

open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem destroy (U D : Finset V) (row : V → Row) (δ : V → ℕ)
    (indep : ∀ z,free (row z)) (uc : U.card=6) (dc : D.card=6)
    (uWide : 19≤∑ z∈U,(row z).card) (dWide : 19≤∑ z∈D,(row z).card)
    (us : ∀ z∈U,(D.filter (fun y => ¬Disjoint (row z) (row y))).card+1≤(row z).card+δ z)
    (ds : ∀ z∈D,(U.filter (fun y => ¬Disjoint (row z) (row y))).card+1≤(row z).card+δ z)
    (costS costT : ℕ)
    (sums : (∑ z∈U,(row z∩ss).card)+(∑ z∈D,(row z∩ss).card)+costS=8)
    (sumt : (∑ z∈U,(row z∩tt).card)+(∑ z∈D,(row z∩tt).card)+costT=12)
    (budget : costS+costT+(∑ z∈U,δ z)+(∑ z∈D,δ z)≤2)
    (capPin : ∀ b,(U.filter (fun z => pin b∈row z)).card+(D.filter (fun z => pin b∈row z)).card≤5)
    (hit : ∀ b,∃ z∈D,pin b∈row z) : False := by
  classical
  let k (z : V) := zone (row z)
  let f (X : Finset V) := FullCycle.counts k X
  have eqdot (X : Finset V) (w : Counts) : dot (f X) w=∑ z∈X,w (k z) := (dot_eq ..).trans (FullCycle.sum_types k X w)
  have swSum (X : Finset V) : dot (f X) sw=∑ z∈X,(row z∩ss).card := (eqdot X sw).trans (sum_congr rfl (fun z _ => (shape _ (indep z)).2.1.symm))
  have twSum (X : Finset V) : dot (f X) tw=∑ z∈X,(row z∩tt).card := (eqdot X tw).trans (sum_congr rfl (fun z _ => (shape _ (indep z)).2.2.symm))
  have isProfile (X : Finset V) (six : X.card=6) (big : 19≤∑ z∈X,(row z).card) : f X∈profiles := by
    apply List.mem_filter.mpr
    constructor
    · apply List.Nat.mem_antidiagonalTuple.mpr
      have h := FullCycle.sum_types k X (fun _ => 1)
      simpa [f,six] using h
    · apply decide_eq_true
      rw [eqdot]
      exact big.trans (sum_le_sum (fun z _ => (shape _ (indep z)).1))
  have fees (L R : Finset V) (h : ∀ z∈L,(R.filter (fun y => ¬Disjoint (row z) (row y))).card+1≤(row z).card+δ z) :
      fee (f L) (f R)≤∑ z∈L,δ z := by
    unfold fee; rw [eqdot]; apply sum_le_sum
    intro z zm
    have eq : lower (f R) (k z)=(R.filter (fun y => coll (k z) (k y))).card := by
      change dot (f R) (fun i => if coll (k z) i then 1 else 0)=_
      rw [eqdot,card_filter]
    have sub : R.filter (fun y => coll (k z) (k y)) ⊆ R.filter (fun y => ¬Disjoint (row z) (row y)) := by
      intro y ym
      exact mem_filter.mpr ⟨(mem_filter.mp ym).1,forced (indep z) (indep y) (mem_filter.mp ym).2⟩
    have bound := card_le_card sub
    have size := (shape _ (indep z)).1
    have h' := h z zm
    change (row z).card≤width (k z) at size
    change (R.filter (fun y => coll (k z) (k y))).card≤_ at bound
    omega
  have a := fees U D us
  have b := fees D U ds
  rw [←swSum,←swSum] at sums
  rw [←twSum,←twSum] at sumt
  have good : ok (f U) (f D)=true := decide_eq_true ⟨by omega,by omega,by omega⟩
  have test := List.all_eq_true.mp (List.all_eq_true.mp scan _ (isProfile U uc uWide)) _ (isProfile D dc dWide)
  rw [good] at test
  have ⟨u3,d3,_,_,total⟩ := of_decide_eq_true (show result (f U) (f D)=true from test)
  have uz : ∑ z∈U,δ z=0 := by omega
  have dz : ∑ z∈D,δ z=0 := by omega
  let rich (X : Finset V) := X.filter (fun y => k y=4)
  change (rich U).card=3 at u3
  change (rich D).card=3 at d3
  have rb (L R : Finset V) (R3 : (rich R).card=3) (zero : ∑ z∈L,δ z=0)
      (rows : ∀ z∈L,(R.filter (fun y => ¬Disjoint (row z) (row y))).card+1≤(row z).card+δ z)
      (z) (m : z∈rich L) : (∃ b,row z=block b) ∧
        ∀ y∈R,y∉rich R → Disjoint (row z) (row y) := by
    let M := R.filter fun y => ¬Disjoint (row z) (row y)
    have sub : rich R⊆M := by
      intro y ym
      exact mem_filter.mpr ⟨(mem_filter.mp ym).1,fun dis => Finset.disjoint_left.mp dis (twins _ (mem_filter.mp m).2) (twins _ (mem_filter.mp ym).2)⟩
    have bound := rows z (mem_filter.mp m).1
    rw [sum_eq_zero_iff.mp zero z (mem_filter.mp m).1,add_zero] at bound
    have small := (shape _ (indep z)).1
    change (row z).card≤width (k z) at small
    rw [(mem_filter.mp m).2] at small
    change (row z).card≤4 at small
    have le := card_le_card sub
    change M.card+1≤_ at bound
    obtain ⟨b,hb⟩ := large _ (indep z) (mem_filter.mp m).2 (by omega)
    have same : rich R=M := eq_of_subset_of_card_le sub (by omega)
    refine ⟨⟨b,hb⟩,fun y ym no => ?_⟩
    by_contra overlap
    exact no (same.symm ▸ (mem_filter.mpr ⟨ym,overlap⟩ : y∈M))
  have uniform (L R : Finset V) (lc : (rich L).card=3) (rc : (rich R).card=3)
      (six : R.card=6) (big : 19≤∑ z∈R,(row z).card)
      (props : ∀ z∈rich L,(∃ b,row z=block b) ∧ ∀ y∈R,y∉rich R → Disjoint (row z) (row y)) :
      ∃ b,∀ z∈rich L,row z=block b := by
    by_contra! none
    obtain ⟨x,xm,nx⟩ := none false
    obtain ⟨y,ym,ny⟩ := none true
    obtain ⟨i,hi⟩ := (props x xm).1
    obtain ⟨j,hj⟩ := (props y ym).1
    have hxt : row x=block true := by cases i <;> simp_all
    have hyf : row y=block false := by cases j <;> simp_all
    have small (z) (zm : z∈R\rich R) : (row z).card≤2 := by
      apply other _ (indep z)
      · rw [←hxt]; exact (props x xm).2 z (mem_sdiff.mp zm).1 (mem_sdiff.mp zm).2
      · rw [←hyf]; exact (props y ym).2 z (mem_sdiff.mp zm).1 (mem_sdiff.mp zm).2
    have loose (z) (zm : z∈rich R) : (row z).card≤4 := by
      have h := (shape _ (indep z)).1
      change (row z).card≤width (k z) at h
      rw [(mem_filter.mp zm).2] at h; exact h
    have s := sum_le_sum small
    have t := sum_le_sum loose
    have sub : rich R⊆R := filter_subset ..
    rw [sum_const,card_sdiff_of_subset sub,six,rc,Nat.nsmul_eq_mul] at s
    rw [sum_const,rc,Nat.nsmul_eq_mul] at t
    have eq := sum_sdiff sub (f:=fun z => (row z).card)
    omega
  have ru := rb U D d3 uz us
  have rd := rb D U u3 dz ds
  obtain ⟨p,hp⟩ := uniform U D u3 d3 dc dWide ru
  obtain ⟨q,hq⟩ := uniform D U d3 u3 uc uWide rd
  have inU : rich U⊆U.filter (fun z => pin p∈row z) := by
    intro z zm; exact mem_filter.mpr ⟨(mem_filter.mp zm).1,hp z zm ▸ (selectPin p p).1⟩
  obtain ⟨z,zm,hitZ⟩ := hit p
  obtain ⟨x,xm⟩ := card_pos.mp (show 0<(rich U).card by omega)
  have zr : z∈rich D := by
    by_contra no
    exact Finset.disjoint_left.mp ((ru x xm).2 z zm no) (hp x xm ▸ (selectPin p p).1) hitZ
  have qp := (selectPin p q).2 (hq z zr ▸ hitZ)
  subst q
  have inD : rich D⊆D.filter (fun z => pin p∈row z) := by
    intro y ym; exact mem_filter.mpr ⟨(mem_filter.mp ym).1,hq y ym ▸ (selectPin p p).1⟩
  have h1 := card_le_card inU
  have h2 := card_le_card inD
  have bound := capPin p
  omega

private def room : Fin 8 → ℕ := ![4,5,5,5,5,4,6,6]
private theorem room_eq : ∀ i : Fin 8,room i+(univ.filter (fun j => step (lab i) (lab j)=true)).card=8 := by decide

/-- No numbering of the residual can realize this cyclic blow-up. -/
theorem adjacent_sevens_no_pentagon_12212_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=12 →
    ¬∃ e : Fin 8 ≃ ↥F,∀ i j,
      let t : Fin 8 → Fin 5 := ![0,1,1,2,2,3,4,4]
      G.Adj (e i).1 (e j).1 ↔ t i+1=t j ∨ t j+1=t i := by
  classical
  intro F size ⟨e,adj⟩
  have shape' (i j) : G.Adj (e i).1 (e j).1 ↔ step (lab i) (lab j)=true := (adj i j).trans (by unfold step; exact decide_eq_true_iff.symm)
  let U := (G.neighborFinset u).erase v
  let D := (G.neighborFinset v).erase u
  let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
  let K := ({u,v}:Finset V)ᶜ
  let row (z : V) := univ.filter fun i => G.Adj z (e i).1
  let d (z : V) := 8-G.degree z
  let cnt (L : Finset V) (i : Fin 8) := (L.filter (fun z => i∈row z)).card
  have eqcnt (L : Finset V) (i : Fin 8) : cnt L i=(mask G L (e i).1).card := by
    unfold cnt; apply congrArg card; ext z; simp [row,mask,G.adj_comm,and_comm]
  have indep (z) : free (row z) := by
    intro i im j jm
    apply Bool.eq_false_iff.mpr
    exact fun h => neighbor_independent G sat.prop z _ _
      ((G.mem_neighborFinset _ _).mpr (mem_filter.mp im).2) ((G.mem_neighborFinset _ _).mpr (mem_filter.mp jm).2) ((shape' i j).mpr h)
  obtain ⟨join,sep,uc,dc,_,_⟩ := root_sides G sat.prop uv du dv
  change U∪D=C at join
  change Disjoint U D at sep
  have width := (residual_edge_frame G sat.prop order cap uv du dv).2.2.2.1
  have balance (i) : cnt U i+cnt D i+d (e i).1=room i := by
    have h := width (e i).1 (e i).2
    change (mask G C (e i).1).card+((G.neighborFinset (e i).1∩F).card+d (e i).1)=8 at h
    rw [←join,mask_add G _ U D sep,←eqcnt,←eqcnt,←ResidualSupports.row_card G e] at h
    have eq := congrArg card (filter_congr (s:=univ) (fun j _ => shape' i j))
    have r := room_eq i
    rw [eq] at h
    omega
  have columnSum (L : Finset V) (M : Row) : (∑ z∈L,(row z∩M).card)=∑ i∈M,cnt L i := by
    have eq (z) : row z∩M=M.filter (fun i => i∈row z) := by ext; simp [and_comm]
    simp only [eq,card_filter,cnt]
    rw [sum_comm]
  have tally (M : Row) : (∑ z∈U,(row z∩M).card)+(∑ z∈D,(row z∩M).card)+(∑ i∈M,d (e i).1)=∑ i∈M,room i := by
    rw [columnSum,columnSum,←sum_add_distrib,←sum_add_distrib]
    exact sum_congr rfl fun i _ => balance i
  have totals := FullCycle.nonroot_budget G order mass cap uv du dv K disjoint_compl_right
  have apart : Disjoint C F := Finset.disjoint_left.mpr fun _ cm fm => mem_compl.mp fm (mem_sdiff.mp cm).1
  have inside : C∪F⊆K := by
    intro i im
    rcases mem_union.mp im with cm|fm
    · exact mem_compl.mpr (mem_sdiff.mp cm).2
    · have no : ¬G.Adj u i ∧ ¬G.Adj v i := by simpa [F] using fm
      apply mem_compl.mpr; simp only [mem_insert,mem_singleton]; rintro (rfl|rfl)
      · exact no.2 uv.symm
      · exact no.1 uv
  have all := sum_le_sum_of_subset (f:=d) inside
  rw [sum_union apart,←join,sum_union sep] at all
  change (∑ z∈K,d z)≤2 at totals
  have indexSum : (∑ i,d (e i).1)=∑ z∈F,d z := by rw [←F.sum_coe_sort]; exact e.sum_comp (fun x : ↥F => d x.1)
  have distinct : Disjoint ss tt := by decide
  have some := sum_le_sum_of_subset (f:=fun i => d (e i).1) (subset_univ (ss∪tt))
  rw [sum_union distinct,indexSum] at some
  have countRow (z) : (row z).card=(mask G F z).card := ResidualSupports.row_card G e z
  have wide (S : Finset V) (sm : S∈({U,D}:Finset (Finset V))) : 19≤∑ z∈S,(row z).card := by
    have h := (TwelveResidual.adjacent_sevens_wide_rows_86 G sat order mass cap uv du dv S sm).1
    change 31≤(G.induce (F:Set V)).edgeFinset.card+∑ z∈S,(mask G F z).card at h
    rw [size] at h
    simp_rw [countRow]; omega
  have blockBound (L R : Finset V) (rows : ∀ z∈L,(R\G.neighborFinset z).card+1=(mask G F z).card+d z)
      (z) (zm : z∈L) : (R.filter (fun y => ¬Disjoint (row z) (row y))).card+1≤(row z).card+d z := by
    have sub : R.filter (fun y => ¬Disjoint (row z) (row y))⊆R\G.neighborFinset z := by
      intro y ym
      obtain ⟨i,im,jm⟩ := Finset.not_disjoint_iff.mp (mem_filter.mp ym).2
      exact mem_sdiff.mpr ⟨(mem_filter.mp ym).1,fun zy => neighbor_independent G sat.prop (e i).1 z y
        ((G.mem_neighborFinset _ _).mpr (mem_filter.mp im).2.symm) ((G.mem_neighborFinset _ _).mpr (mem_filter.mp jm).2.symm)
        ((G.mem_neighborFinset _ _).mp zy)⟩
    rw [countRow,←rows z zm]
    exact Nat.add_le_add_right (card_le_card sub) 1
  obtain ⟨us,ds⟩ := TwelveResidual.central_pairs G sat cap uv du dv
  have ss8 : (∑ i∈ss,room i)=8 := by decide
  have tt12 : (∑ i∈tt,room i)=12 := by decide
  apply destroy U D row d indep uc dc (wide U (by simp)) (wide D (by simp))
    (blockBound U D us) (blockBound D U ds) (∑ i∈ss,d (e i).1) (∑ i∈tt,d (e i).1)
    ((tally ss).trans ss8) ((tally tt).trans tt12) (by omega)
  · intro b
    have h := balance (pin b)
    have r : room (pin b)=5 := by cases b <;> decide
    change cnt U (pin b)+cnt D (pin b)≤5
    omega
  · intro b
    let x := (e (pin b)).1
    have away : ¬G.Adj u x ∧ ¬G.Adj v x := by simpa [F,x] using (e (pin b)).2
    have ne : v≠x := fun eq => away.1 (eq ▸ uv)
    obtain ⟨z,vz,xz⟩ := ResidualSupports.common_neighbor G sat ne away.2
    refine ⟨z,mem_erase.mpr ⟨fun eq => away.1 (eq ▸ xz.symm),(G.mem_neighborFinset _ _).mpr vz⟩,?_⟩
    exact mem_filter.mpr ⟨mem_univ _,xz.symm⟩

#print axioms adjacent_sevens_no_pentagon_12212_86

private theorem rectangle_numbering (F : Finset V) {z : V} (zf : z∈F) (P Q : Finset V)
    (join : P∪Q=F.erase z) (sep : Disjoint P Q) (pc : P.card=3) (qc : Q.card=4)
    (ip : ∀ i∈P,∀ j∈P,¬G.Adj i j) (iq : ∀ i∈Q,∀ j∈Q,¬G.Adj i j)
    (ac : (G.neighborFinset z∩P).card=2) (bc : (G.neighborFinset z∩Q).card=2)
    (exactH : ((P ×ˢ Q).filter fun ij => ¬G.Adj ij.1 ij.2)=(G.neighborFinset z∩P) ×ˢ (G.neighborFinset z∩Q))
    (ht : G.CliqueFree 3) :
    ∃ e : Fin 8 ≃ ↥F,∀ i j,G.Adj (e i).1 (e j).1 ↔ lab i+1=lab j ∨ lab j+1=lab i := by
  classical
  have cross (i) (im : i∈P) (j) (jm : j∈Q) : G.Adj i j ↔ ¬(G.Adj z i ∧ G.Adj z j) := by
    constructor
    · exact fun ij h => neighbor_independent G ht z i j ((G.mem_neighborFinset _ _).mpr h.1) ((G.mem_neighborFinset _ _).mpr h.2) ij
    · intro ok
      by_contra gap
      have m : (i,j)∈((P ×ˢ Q).filter fun ij => ¬G.Adj ij.1 ij.2) := mem_filter.mpr ⟨mem_product.mpr ⟨im,jm⟩,gap⟩
      rw [exactH] at m
      obtain ⟨a,b⟩ := mem_product.mp m
      exact ok ⟨(G.mem_neighborFinset _ _).mp (mem_inter.mp a).1,(G.mem_neighborFinset _ _).mp (mem_inter.mp b).1⟩
  let I := G.neighborFinset z∩P
  let J := G.neighborFinset z∩Q
  let blocks : Fin 5 → Finset V := ![{z},I,Q\J,P\I,J]
  let tag (x : V) : Fin 5 := if x=z then 0 else if x∈P then (if G.Adj z x then 1 else 3)
    else (if G.Adj z x then 4 else 2)
  have zp : z∉P := fun h => (notMem_erase z F) (join ▸ mem_union_left Q h)
  have zq : z∉Q := fun h => (notMem_erase z F) (join ▸ mem_union_right P h)
  have pq {x} (p : x∈P) : x∉Q := Finset.disjoint_left.mp sep p
  have where' (x) (xf : x∈F) (xz : x≠z) : x∈P ∨ x∈Q := mem_union.mp
    (join.symm ▸ mem_erase.mpr ⟨xz,xf⟩ : x∈P∪Q)
  have info (x) (xf : x∈F) :
      (tag x=0 ↔ x=z) ∧ ((tag x=1 ∨ tag x=3) ↔ x∈P) ∧
      ((tag x=2 ∨ tag x=4) ↔ x∈Q) ∧ ((tag x=1 ∨ tag x=4) ↔ G.Adj z x) := by
    by_cases xz : x=z
    · subst x; simp [tag,zp,zq]
    rcases where' x xf xz with p|q
    · by_cases a : G.Adj z x <;> simp [tag,xz,p,pq p,a]
    · have p : x∉P := fun h => pq h q
      by_cases a : G.Adj z x <;> simp [tag,xz,p,q,a]
  have neighbor : ∀ i j : Fin 5,(i+1=j ∨ j+1=i) ↔
      (i=0 ∧ (j=1 ∨ j=4)) ∨ (j=0 ∧ (i=1 ∨ i=4)) ∨
      ((((i=1 ∨ i=3) ∧ (j=2 ∨ j=4)) ∨ ((j=1 ∨ j=3) ∧ (i=2 ∨ i=4))) ∧
        ¬((i=1 ∨ i=4) ∧ (j=1 ∨ j=4))) := by decide
  have adj (x) (xf : x∈F) (y) (yf : y∈F) : G.Adj x y ↔ tag x+1=tag y ∨ tag y+1=tag x := by
    obtain ⟨xz,xp,xq,xn⟩ := info x xf
    obtain ⟨yz,yp,yq,yn⟩ := info y yf
    rw [neighbor,xz,xp,xq,xn,yz,yp,yq,yn]
    constructor
    · intro xy
      by_cases xe : x=z
      · exact Or.inl ⟨xe,xe ▸ xy⟩
      by_cases ye : y=z
      · exact Or.inr (Or.inl ⟨ye,ye ▸ xy.symm⟩)
      refine Or.inr (Or.inr ⟨?_,fun ⟨zx,zy⟩ => neighbor_independent G ht z x y
        ((G.mem_neighborFinset _ _).mpr zx) ((G.mem_neighborFinset _ _).mpr zy) xy⟩)
      rcases where' x xf xe with p|q <;> rcases where' y yf ye with p'|q'
      · exact False.elim (ip x p y p' xy)
      · exact Or.inl ⟨p,q'⟩
      · exact Or.inr ⟨p',q⟩
      · exact False.elim (iq x q y q' xy)
    · rintro (⟨rfl,adj⟩|⟨rfl,adj⟩|⟨h,clean⟩)
      · exact adj
      · exact adj.symm
      · rcases h with ⟨p,q⟩|⟨p,q⟩
        · exact (cross x p y q).mpr clean
        · exact ((cross y p x q).mpr (fun h => clean h.symm)).symm
  have sub : P∪Q⊆F := join ▸ erase_subset ..
  have ps : P⊆F := subset_union_left.trans sub
  have qs : Q⊆F := subset_union_right.trans sub
  have block_sub (i : Fin 5) : blocks i⊆F := by
    fin_cases i
    · exact singleton_subset_iff.mpr zf
    · exact inter_subset_right.trans ps
    · exact sdiff_subset.trans qs
    · exact sdiff_subset.trans ps
    · exact inter_subset_right.trans qs
  have exactTag (x) (xf : x∈F) (i : Fin 5) : tag x=i ↔ x∈blocks i := by
    obtain ⟨xz,xp,xq,xn⟩ := info x xf
    have e : x∈G.neighborFinset z ↔ G.Adj z x := G.mem_neighborFinset _ _
    fin_cases i <;> simp [blocks,I,J,e,←xz,←xp,←xq,←xn]
    all_goals generalize tag x=t
    all_goals fin_cases t <;> decide
  have cardEq (i : Fin 5) : (F.filter (fun x => tag x=i)).card=(blocks i).card := by
    congr 1
    ext x
    exact ⟨fun h => (exactTag x (mem_filter.mp h).1 i).mp (mem_filter.mp h).2,
      fun h => mem_filter.mpr ⟨block_sub i h,(exactTag x (block_sub i h) i).mpr h⟩⟩

  have ww (i : Fin 5) : (F.filter (fun x => tag x=i)).card=(![1,2,2,1,2] : Fin 5 → ℕ) i := by
    rw [cardEq]
    fin_cases i <;> simp [blocks,I,J,card_sdiff,pc,qc,ac,bc]
  let g (x : ↥F) := tag x.1
  have cardLab : ∀ i : Fin 5,(univ.filter (fun k : Fin 8 => lab k=i)).card=(![1,2,2,1,2] : Fin 5 → ℕ) i := by decide
  have cardinal (i : Fin 5) : Fintype.card {k // lab k=i}=Fintype.card {x // g x=i} := by
    let peel : {x // g x=i} ≃ ↥(F.filter (fun z => tag z=i)) :=
      { toFun := fun x => ⟨x.1.1,mem_filter.mpr ⟨x.1.2,x.2⟩⟩
        invFun := fun x => ⟨⟨x.1,(mem_filter.mp x.2).1⟩,(mem_filter.mp x.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr peel,Fintype.card_coe,ww,Fintype.card_subtype]
    exact cardLab i
  let fibers := fun i => Fintype.equivOfCardEq (cardinal i)
  let e := Equiv.ofFiberEquiv fibers
  have norm (i : Fin 8) : tag (e i).1=lab i := Equiv.ofFiberEquiv_map fibers i
  exact ⟨e,fun i j => by rw [adj _ (e i).2 _ (e j).2,norm,norm]⟩

/-- For twelve residual edges, at most one undirected edge need be discarded
to make the residual bipartite. -/
theorem adjacent_sevens_twelve_one_edge_partition_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=12 → ∃ X Y : Finset V,X∪Y=F ∧ Disjoint X Y ∧
      (G.induce (X:Set V)).edgeFinset.card+(G.induce (Y:Set V)).edgeFinset.card≤1 := by
  classical
  intro F size
  have no_edges (X : Finset V) (ix : Independent G X) : (G.induce (X:Set V)).edgeFinset.card=0 := by
    have v := FiveHighParts.induced_volume G X
    change (∑ i∈X,(mask G X i).card)=2*(G.induce (X:Set V)).edgeFinset.card at v
    rw [independent_zero G X ix] at v
    omega
  rcases TwelveResidual.adjacent_sevens_twelve_shapes_86 G sat order mass cap uv du dv size with
    ⟨P,Q,join,dis,ip,iq⟩ | ⟨z,zf,P,Q,join,dis,pc,qc,ip,iq,_,cases⟩
  · exact ⟨P,Q,join,dis,by rw [no_edges _ ip,no_edges _ iq]; decide⟩
  have side (S R : Finset V) (j : S∪R=F.erase z) (d : Disjoint S R) (isS : Independent G S)
      (isR : Independent G R) (one : (mask G S z).card≤1) :
      ∃ P Q : Finset V,P∪Q=F ∧ Disjoint P Q ∧
        (G.induce (P:Set V)).edgeFinset.card+(G.induce (Q:Set V)).edgeFinset.card≤1 := by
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
  rcases cases with ⟨_,_,_,_,one,_⟩ | ⟨a,b,exactH⟩
  · rcases one with low|low
    · exact side P Q join dis ip iq low.le
    · exact side Q P ((union_comm ..).trans join) dis.symm iq ip low.le
  · exact False.elim (adjacent_sevens_no_pentagon_12212_86 G sat order mass cap uv du dv size
      (rectangle_numbering G F zf P Q join dis pc qc ip iq a b exactH sat.prop))

#print axioms adjacent_sevens_twelve_one_edge_partition_86
end PentagonTwelve
end Erdos23AdjacentNine
