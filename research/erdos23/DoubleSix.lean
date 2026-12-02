import CoverTwins

/-! A four-vertex path joining leaves on opposite sides of the residual
double star constrains how the four vertices meet both root sides. -/
open SimpleGraph Finset
namespace Erdos23AdjacentNine.DoubleSix
open private SquareCut.Count SquareCut.weights SquareCut.holes SquareCut.bits SquareCut.rows SquareCut.inRows
  SquareCut.dot SquareCut.dot_eq SquareCut.sum_types SquareCut.counts SquareCut.weight_sum SquareCut.holes_sum
  SquareCut.coll SquareCut.classify SquareCut.image4 SquareCut.PathEdges from SquareCut
open private mask mask_add residual_edge_frame neighbor_independent Independent volume_union independent_zero
  loss_by_sides from AdjacentNine
open private root_sides from BicliqueRoot
open private ResidualSupports.common_neighbor from Support13
open private FullCycle.nonroot_budget from FullCycle
open private TwelveResidual.central_pairs from CubicResidual

-- The markers, in order, are leaf a, opposite centre q, leaf b, centre p.
-- Centre p has four leaves (asymmetric) or three (symmetric).
private def room (asym : Bool) : Fin 4 → ℕ := if asym then ![7,5,7,3] else ![7,4,7,4]
private def width (asym : Bool) : Fin 8 → ℕ := if asym then ![4,5,4,5,5,6,2,3] else ![4,5,3,4,5,6,3,4]
private def cost (asym : Bool) (f g : SquareCut.Count) :=
  SquareCut.dot f (fun k => SquareCut.holes g k+1-width asym k)

-- The cheap root side for leaf a is R, and for b it is L. The cheap colour for
-- each leaf has two neighbours, and that of each centre has one.
private abbrev directed (L R : Fin 4 → ℕ) : Prop :=
  L 3=1 ∧ 2≤R 3 ∧ R 1=1 ∧ R 0=2 ∧ L 2=2

private def accepted (asym : Bool) (d : Fin 5 → ℕ) (L R : Fin 4 → ℕ) : Bool :=
  decide (asym=false ∧ ((d 0=1 ∧ d 2=1) ∨ directed L R ∨ directed R L))

private def cell (asym : Bool) (x y z w : ℕ) : Bool :=
  let L := ![x,y,z,w]
  (List.Nat.antidiagonalTuple 5 2).all fun d =>
    let R (i : Fin 4) := room asym i-L i-d ⟨i.val,by omega⟩
    accepted asym d L R ||
    (SquareCut.rows x y z w).all fun f =>
      (SquareCut.rows (R 0) (R 1) (R 2) (R 3)).all fun g =>
        decide (0<f 5+g 5 → 2<cost asym f g+cost asym g f+d 0+d 1+d 2+d 3)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem scan_true : ∀ (x : Fin 6) (y : Fin 4) (z : Fin 6) (w : Fin 2),
    cell true (x.val+1) (y.val+1) (z.val+1) (w.val+1)=true := by
  intro x y z w
  fin_cases x <;> fin_cases y <;> fin_cases z <;> fin_cases w <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem scan_false : ∀ (x : Fin 6) (y : Fin 3) (z : Fin 6) (w : Fin 3),
    cell false (x.val+1) (y.val+1) (z.val+1) (w.val+1)=true := by
  intro x y z w
  fin_cases x <;> fin_cases y <;> fin_cases z <;> fin_cases w <;> decide +kernel

private theorem scan (t : Bool) (L : Fin 4 → ℕ) (pos : ∀ i,0<L i) (small : ∀ i,L i<room t i) :
    cell t (L 0) (L 1) (L 2) (L 3)=true := by
  let ix (i : Fin 4) : Fin (room t i-1) := ⟨L i-1,by have := pos i; have := small i; omega⟩
  have eq (i : Fin 4) : (ix i).val+1=L i := Nat.sub_add_cancel (pos i)
  cases t
  · simpa only [eq] using scan_false (ix 0) (ix 1) (ix 2) (ix 3)
  · simpa only [eq] using scan_true (ix 0) (ix 1) (ix 2) (ix 3)

open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem path_profile (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (t : Bool) (mark : Fin 4 → V) (inj : Function.Injective mark) (edges : SquareCut.PathEdges G mark) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (∀ i,mark i∈F) → (∀ i,(mask G F (mark i)).card+room t i=8) →
    (¬G.Adj (mark 0) (mark 2)) → (∀ z∈F,G.Adj (mark 0) z → ¬G.Adj (mark 2) z) →
    (∀ x k,(∀ i,SquareCut.bits k i=true ↔ G.Adj x (mark i)) → (mask G F x).card≤width t k) →
    let U := (G.neighborFinset u).erase v
    let D := (G.neighborFinset v).erase u
    let L := fun i => (mask G U (mark i)).card
    let R := fun i => (mask G D (mark i)).card
    t=false ∧ (((8-G.degree (mark 0))=1 ∧ (8-G.degree (mark 2))=1) ∨ directed L R ∨ directed R L) := by
  classical
  intro F inF deg off noCommon widthBound U D L R
  let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
  let d (x : V) := 8-G.degree x
  let J := mask G F
  have imageF : SquareCut.image4 mark⊆F := by
    intro x xm
    obtain ⟨i,_,rfl⟩ := mem_image.mp xm
    exact inF i
  obtain ⟨tag,marks,_⟩ := SquareCut.classify G sat.prop mark inj edges
  have bound (x) : (J x).card≤width t (tag x) := widthBound x _ (marks x)
  obtain ⟨join,sep,uc,dc,_,_⟩ := root_sides G sat.prop uv du dv
  change U∪D=C at join
  change Disjoint U D at sep
  let f (X : Finset V) := SquareCut.counts tag X
  have wt (X : Finset V) (i : Fin 4) : SquareCut.weights (f X) i=(mask G X (mark i)).card := by
    rw [SquareCut.weight_sum,SquareCut.sum_types]
    rw [show mask G X (mark i)=X.filter (fun x => G.Adj x (mark i)) by ext x; simp [mask,G.adj_comm,and_comm],card_filter]
    exact sum_congr rfl (fun x _ => if_congr (marks x i) rfl rfl)
  have vol (i : Fin 4) : SquareCut.weights (f U) i+SquareCut.weights (f D) i+d (mark i)=room t i := by
    rw [wt,wt]
    have h := (residual_edge_frame G sat.prop order cap uv du dv).2.2.2.1 _ (inF i)
    change (mask G C (mark i)).card+((J (mark i)).card+d (mark i))=8 at h
    rw [←join,mask_add G _ U D sep] at h
    have target := deg i
    change (J (mark i)).card+room t i=8 at target
    omega
  have touch (s t : V) (st : G.Adj s t) (x : V) (sx : ¬G.Adj s x) (tx : ¬G.Adj t x) :
      0<(mask G ((G.neighborFinset s).erase t) x).card := by
    obtain ⟨w,sw,xw⟩ := ResidualSupports.common_neighbor G sat (show s≠x from fun eq => tx (eq ▸ st.symm)) sx
    exact card_pos.mpr ⟨w,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xw,
      mem_erase.mpr ⟨fun eq => tx (eq ▸ xw.symm),(G.mem_neighborFinset _ _).mpr sw⟩⟩⟩
  have hit (i : Fin 4) : 0<SquareCut.weights (f U) i ∧ 0<SquareCut.weights (f D) i := by
    have n : ¬G.Adj u (mark i) ∧ ¬G.Adj v (mark i) := by simpa [F] using inF i
    rw [wt,wt]; exact ⟨touch u v uv _ n.1 n.2,touch v u uv.symm _ n.2 n.1⟩

  have fees (L R : Finset V) (row : ∀ x∈L,(R\G.neighborFinset x).card+1=(J x).card+d x) :
      cost t (f L) (f R)≤∑ x∈L,d x := by
    unfold cost
    rw [SquareCut.dot_eq,SquareCut.sum_types]
    apply sum_le_sum
    intro x xm
    have same : SquareCut.holes (f R) (tag x)=(R.filter (fun y => SquareCut.coll (tag x) (tag y))).card := by
      rw [SquareCut.holes_sum,SquareCut.sum_types,card_filter]
    have subset : R.filter (fun y => SquareCut.coll (tag x) (tag y))⊆R\G.neighborFinset x := by
      intro y ym
      obtain ⟨yr,shared⟩ := mem_filter.mp ym
      obtain ⟨i,xi,yi⟩ := of_decide_eq_true shared
      exact mem_sdiff.mpr ⟨yr,fun xy => neighbor_independent G sat.prop (mark i) x y ((G.mem_neighborFinset _ _).mpr ((marks x i).mp xi).symm) ((G.mem_neighborFinset _ _).mpr ((marks y i).mp yi).symm) ((G.mem_neighborFinset _ _).mp xy)⟩
    have small := card_le_card subset
    have h := row x xm
    have w := bound x
    rw [same]
    omega
  obtain ⟨ur,dr⟩ := TwelveResidual.central_pairs G sat cap uv du dv
  have fU := fees U D ur
  have fD := fees D U dr

  have apart : Disjoint C (SquareCut.image4 mark) := Finset.disjoint_left.mpr (by
    intro x xm hit
    have xf : x∈F := imageF hit
    exact (mem_compl.mp xf) (mem_sdiff.mp xm).1)
  have inK : Disjoint ({u,v}:Finset V) (C∪SquareCut.image4 mark) := by
    apply Finset.disjoint_left.mpr
    intro x xm both
    rcases mem_union.mp both with c|s
    · exact (mem_sdiff.mp c).2 xm
    · have off : x∈F := imageF s
      have n : ¬G.Adj u x ∧ ¬G.Adj v x := by simpa [F] using off
      simp only [mem_insert,mem_singleton] at xm
      rcases xm with rfl|rfl
      · exact n.2 uv.symm
      · exact n.1 uv
  have total := FullCycle.nonroot_budget G order mass cap uv du dv _ inK
  change (∑ z∈C∪SquareCut.image4 mark,d z)≤2 at total
  rw [sum_union apart,←join,sum_union sep] at total
  have tally : (∑ z∈SquareCut.image4 mark,d z)=d (mark 0)+d (mark 1)+d (mark 2)+d (mark 3) := by
    unfold SquareCut.image4
    rw [sum_image (fun _ _ _ _ e => inj e)]
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,←add_assoc]; rfl

  rw [tally] at total

  let wu := SquareCut.weights (f U)
  let wd := SquareCut.weights (f D)
  have wuEq : wu=L := funext (fun i => wt U i)
  have wdEq : wd=R := funext (fun i => wt D i)
  have both (X : Finset V) (six : X.card=6) (xp : ∀ i,0<SquareCut.weights (f X) i) :
      f X∈SquareCut.rows (SquareCut.weights (f X) 0) (SquareCut.weights (f X) 1)
        (SquareCut.weights (f X) 2) (SquareCut.weights (f X) 3) :=
    SquareCut.inRows _ (by simpa [f,six] using SquareCut.sum_types tag X (fun _ => 1)) xp
  have leftIn := both U uc (fun i => (hit i).1)
  have rightIn := both D dc (fun i => (hit i).2)
  have small (i) : wu i<room t i := by have := vol i; have := (hit i).2; dsimp [wu]; omega
  have all := scan t wu (fun i => (hit i).1) small

  let deficit : Fin 5 → ℕ := ![d (mark 0),d (mark 1),d (mark 2),d (mark 3),
    2-(d (mark 0)+d (mark 1)+d (mark 2)+d (mark 3))]
  have dm : deficit∈List.Nat.antidiagonalTuple 5 2 := by
    apply List.Nat.mem_antidiagonalTuple.mpr
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,←add_assoc]
    change d (mark 0)+d (mark 1)+d (mark 2)+d (mark 3)+(2-_) = 2
    omega

  let leftVec : Fin 4 → ℕ := ![wu 0,wu 1,wu 2,wu 3]
  have lv : leftVec=wu := by funext i; fin_cases i <;> rfl
  let need (i : Fin 4) := room t i-leftVec i-deficit ⟨i.val,by omega⟩
  have nv : need=wd := by
    funext i
    have eq : deficit ⟨i.val,by omega⟩=d (mark i) := by fin_cases i <;> rfl
    dsimp only [need]; rw [lv,eq]
    have h := vol i
    change wu i+wd i+d (mark i)=room t i at h
    omega
  have found := List.all_eq_true.mp all deficit dm
  change (accepted t deficit leftVec need || (SquareCut.rows (wu 0) (wu 1) (wu 2) (wu 3)).all
    (fun f => (SquareCut.rows (need 0) (need 1) (need 2) (need 3)).all
      (fun g => decide (0<f 5+g 5 → 2<cost t f g+cost t g f+deficit 0+deficit 1+deficit 2+deficit 3))))=true at found
  rw [lv,nv] at found
  rcases Bool.or_eq_true_iff.mp found with accepted'|reject
  · rw [wuEq,wdEq] at accepted'
    exact of_decide_eq_true accepted'
  have impossible := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp reject _ leftIn) _ rightIn)
  have occupied : 0<f U 5+f D 5 := by
    obtain ⟨z,az,bz⟩ := ResidualSupports.common_neighbor G sat (fun h => (by decide : (0:Fin 4)≠2) (inj h)) off
    have zf : z∉F := fun zf => noCommon z zf az bz
    have root : z∉({u,v}:Finset V) := by
      have no : ¬G.Adj u (mark 0) ∧ ¬G.Adj v (mark 0) := by simpa [F] using inF 0
      simp only [mem_insert,mem_singleton]; rintro (rfl|rfl)
      · exact no.1 az.symm
      · exact no.2 az.symm
    have inside : z∈C := mem_sdiff.mpr ⟨of_not_not (fun h => zf (mem_compl.mpr h)),root⟩
    have which : ∀ t : Fin 8,SquareCut.bits t 0=true → SquareCut.bits t 2=true → t=5 := by decide
    have typ := which (tag z) ((marks z 0).mpr az.symm) ((marks z 2).mpr bz.symm)
    have yes (X : Finset V) (hm : z∈X) : 0<f X 5 := card_pos.mpr ⟨z,mem_filter.mpr ⟨hm,typ⟩⟩
    rcases mem_union.mp (join.symm ▸ inside) with hm|hm
    · have pos := yes U hm; omega
    · have pos := yes D hm; omega
  have high := impossible occupied
  change 2<cost t (f U) (f D)+cost t (f D) (f U)+d (mark 0)+d (mark 1)+d (mark 2)+d (mark 3) at high
  omega

-- If a marked vertex is absent we lose one available place in the row.
omit [Fintype V] in
private theorem one_slot (S T : Finset V) (sub : S⊆T) {a : V} (am : a∈T) :
    S.card+1 ≤ T.card+(if a∈S then 1 else 0) := by
  classical
  by_cases h : a∈S
  · simpa [h] using Nat.add_le_add_right (card_le_card sub) 1
  · have z := card_le_card (insert_subset am sub)
    rw [card_insert_of_notMem h] at z
    simpa [h] using z

omit [Fintype V] in
private theorem two_slots (S T : Finset V) (sub : S⊆T) {a b : V} (ne : a≠b) (am : a∈T) (bm : b∈T) :
    S.card+2 ≤ T.card+(if a∈S then 1 else 0)+(if b∈S then 1 else 0) := by
  classical
  have x := one_slot S T sub am
  have y := one_slot S T sub bm
  have basic := card_le_card sub
  by_cases h : a∈S <;> by_cases j : b∈S <;> simp_all
  have z := card_le_card (insert_subset am (insert_subset bm sub))
  rw [card_insert_of_notMem (by simp [h,ne]),card_insert_of_notMem j] at z
  omega

private theorem width_bound (t : Bool) (k : Fin 8) (n : ℕ)
    (q : SquareCut.bits k 1=true → n≤(if t then 4 else 3)+(if SquareCut.bits k 0 then 1 else 0))
    (p : SquareCut.bits k 3=true → n≤(if t then 2 else 3)+(if SquareCut.bits k 2 then 1 else 0))
    (i : SquareCut.bits k 1=false → SquareCut.bits k 3=false →
        n≤4+(if SquareCut.bits k 0 then 1 else 0)+(if SquareCut.bits k 2 then 1 else 0)) : n≤width t k := by
  cases t <;> fin_cases k <;> first | exact q rfl | exact p rfl | exact i rfl rfl

private theorem mark_cases {P : Fin 4 → Prop} (a : P 0 ∧ P 1 ∧ P 2 ∧ P 3) : ∀ i,P i := by
  intro i
  fin_cases i <;> first | exact a.1 | exact a.2.1 | exact a.2.2.1 | exact a.2.2.2

omit [Fintype V] in
private theorem inject_marks {a q b p : V} (xa : a≠p) (ya : a≠q) (xb : b≠p) (yb : b≠q)
    (pq : p≠q) (ab : a≠b) : Function.Injective (![a,q,b,p] : Fin 4 → V) := by
  intro i j eq
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact False.elim (xa eq)
    | exact False.elim (xa eq.symm)
    | exact False.elim (ya eq)
    | exact False.elim (ya eq.symm)
    | exact False.elim (xb eq)
    | exact False.elim (xb eq.symm)
    | exact False.elim (yb eq)
    | exact False.elim (yb eq.symm)
    | exact False.elim (pq eq)
    | exact False.elim (pq eq.symm)
    | exact False.elim (ab eq)
    | exact False.elim (ab eq.symm)

private theorem star_profile (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (t : Bool) (I : Finset V) {p q : V} (edge : G.Adj p q) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    I⊆F → F\I={p,q} → Independent G I →
    let A := mask G I p
    let B := mask G I q
    Disjoint A B → A∪B=I → A.card=(if t then 4 else 3) → B.card=(if t then 2 else 3) →
    ∀ a∈A,∀ b∈B,
    let U := (G.neighborFinset u).erase v
    let D := (G.neighborFinset v).erase u
    let n := fun (S : Finset V) (x : V) => (mask G S x).card
    let side := fun X Y => n X p=1 ∧ 2≤n Y p ∧ n Y q=1 ∧ n Y a=2 ∧ n X b=2
    t=false ∧ (((8-G.degree a)=1 ∧ (8-G.degree b)=1) ∨ side U D ∨ side D U) := by
  classical
  intro F sub pair free A B dis join ac bc a ha b hb U D n side
  have ai : a∈I := (mem_inter.mp ha).2
  have bi : b∈I := (mem_inter.mp hb).2
  have ap : G.Adj a p := ((G.mem_neighborFinset _ _).mp (mem_inter.mp ha).1).symm
  have bq : G.Adj b q := ((G.mem_neighborFinset _ _).mp (mem_inter.mp hb).1).symm
  have pm : p∈F\I := pair ▸ mem_insert_self _ _
  have qm : q∈F\I := pair ▸ mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨pf,pi⟩ := mem_sdiff.mp pm
  obtain ⟨qf,qi⟩ := mem_sdiff.mp qm
  have pq := edge.ne
  have ab : a≠b := fun h => Finset.disjoint_left.mp dis ha (h ▸ hb)
  have err {x y z : V} (xy : G.Adj x y) (xz : G.Adj x z) : ¬G.Adj y z :=
    neighbor_independent G sat.prop x y z ((G.mem_neighborFinset _ _).mpr xy) ((G.mem_neighborFinset _ _).mpr xz)
  have split {z : V} (zf : z∈F) : z=p ∨ z=q ∨ z∈I := by
    by_cases h : z∈I
    · exact Or.inr (Or.inr h)
    · have m := pair ▸ mem_sdiff.mpr ⟨zf,h⟩
      rcases mem_insert.mp m with eq|eq
      · exact Or.inl eq
      · exact Or.inr (Or.inl (mem_singleton.mp eq))
  have af : a∈F := sub ai
  have bf : b∈F := sub bi
  have xa : a≠p := fun h => pi (h ▸ ai)
  have ya : a≠q := fun h => qi (h ▸ ai)
  have xb : b≠p := fun h => pi (h ▸ bi)
  have yb : b≠q := fun h => qi (h ▸ bi)
  have noaq : ¬G.Adj a q := err ap.symm edge
  have nobp : ¬G.Adj b p := err bq.symm edge.symm
  have leaf {x y z : V} (xf : x∈I) (xy : G.Adj x y) (yf : y∈F) (xz : ¬G.Adj x z)
      (cover : ∀ w∈F,w=y ∨ w=z ∨ w∈I) : mask G F x={y} := by
    ext w
    simp only [mask,mem_inter,G.mem_neighborFinset,mem_singleton]
    constructor
    · rintro ⟨xw,wf⟩
      rcases cover w wf with eq|rfl|wi
      · exact eq
      · exact (xz xw).elim
      · exact (free x xf w wi xw).elim
    · rintro rfl; exact ⟨xy,yf⟩
  have la := leaf ai ap pf noaq (fun _ h => split h)
  have lb := leaf bi bq qf nobp (fun _ h => by rcases split h with h|h|h <;> tauto)
  have center {x y : V} (xy : G.Adj x y) (yf : y∈F)
      (cover : ∀ w∈F,w=x ∨ w=y ∨ w∈I) : mask G F x=insert y (mask G I x) := by
    ext w
    simp only [mask,mem_inter,G.mem_neighborFinset,mem_insert]
    constructor
    · rintro ⟨xw,wf⟩
      rcases cover w wf with rfl|eq|wi
      · exact (xw.ne rfl).elim
      · exact Or.inl eq
      · exact Or.inr ⟨xw,wi⟩
    · rintro (rfl|⟨xw,wi⟩)
      · exact ⟨xy,yf⟩
      · exact ⟨xw,sub wi⟩
  have cp : mask G F p=insert q A := center edge qf (fun _ h => split h)
  have cq : mask G F q=insert p B := center edge.symm pf (fun _ h => by rcases split h with h|h|h <;> tauto)
  have qa : q∉A := fun h => qi (mem_inter.mp h).2
  have pb : p∉B := fun h => pi (mem_inter.mp h).2
  have pc := congrArg Finset.card cp
  have qc := congrArg Finset.card cq
  rw [card_insert_of_notMem qa,ac] at pc
  rw [card_insert_of_notMem pb,bc] at qc
  let mark : Fin 4 → V := ![a,q,b,p]
  have inj : Function.Injective mark := inject_marks xa ya xb yb pq ab
  have inside : ∀ i,mark i∈F := by
    exact mark_cases ⟨af,qf,bf,pf⟩
  have al := congrArg Finset.card la
  have bl := congrArg Finset.card lb
  rw [card_singleton] at al bl
  have degrees : ∀ i,(mask G F (mark i)).card+room t i=8 := by
    apply mark_cases
    change (mask G F a).card+room t 0=8 ∧ (mask G F q).card+room t 1=8 ∧
      (mask G F b).card+room t 2=8 ∧ (mask G F p).card+room t 3=8
    rw [al,bl,pc,qc]
    cases t <;> decide
  apply path_profile G sat order mass cap uv du dv t mark inj ⟨ap,bq.symm,edge.symm⟩ inside degrees
  · exact free a ai b bi
  · intro z zf az bz
    have : z∈mask G F a := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr az,zf⟩
    have other : z∈mask G F b := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr bz,zf⟩
    rw [la,mem_singleton] at this
    rw [lb,mem_singleton] at other
    exact pq (this.symm.trans other)
  · intro x k marks
    let S := mask G F x
    have bit (i) : SquareCut.bits k i=true ↔ mark i∈S := by simpa [S,mask,inside i] using marks i
    have markbit (i) : (if SquareCut.bits k i then 1 else 0 : ℕ)=(if mark i∈S then 1 else 0) :=
      if_congr (bit i) rfl rfl
    have sf : S⊆F := inter_subset_right
    have row {c d : V} (cd : G.Adj c d) (T W : Finset V) (covered : T∪W=I)
        (cw : ∀ w∈W,G.Adj c w) (partition : ∀ z∈F,z=c ∨ z=d ∨ z∈I)
        (xc : c∈S) : S⊆insert c T := by
      intro z hz
      have off := err ((G.mem_neighborFinset _ _).mp (mem_inter.mp xc).1) ((G.mem_neighborFinset _ _).mp (mem_inter.mp hz).1)
      rcases partition z (sf hz) with rfl|rfl|zi
      · exact mem_insert_self _ _
      · exact (off cd).elim
      · rcases mem_union.mp (covered.symm ▸ zi) with zt|zw
        · exact mem_insert_of_mem zt
        · exact (off (cw z zw)).elim
    apply width_bound
    · intro hit
      have cont := row edge.symm A B join (fun w hw => (G.mem_neighborFinset _ _).mp (mem_inter.mp hw).1)
        (fun _ h => by rcases split h with h|h|h <;> tauto) ((bit 1).mp hit)
      have h := one_slot S (insert q A) cont (mem_insert_of_mem ha)
      rw [card_insert_of_notMem qa,ac] at h
      rw [markbit]; change S.card≤_+(if a∈S then 1 else 0)
      omega
    · intro hit
      have cont := row edge B A ((union_comm ..).trans join) (fun w hw => (G.mem_neighborFinset _ _).mp (mem_inter.mp hw).1)
        (fun _ h => split h) ((bit 3).mp hit)
      have h := one_slot S (insert p B) cont (mem_insert_of_mem hb)
      rw [card_insert_of_notMem pb,bc] at h
      rw [markbit]; change S.card≤_+(if b∈S then 1 else 0)
      omega
    · intro hq hp
      have nq : q∉S := fun h => by simpa [hq] using (bit 1).mpr h
      have np : p∉S := fun h => by simpa [hp] using (bit 3).mpr h
      have cont : S⊆I := by
        intro z hz
        rcases split (sf hz) with rfl|rfl|zi
        · exact (np hz).elim
        · exact (nq hz).elim
        · exact zi
      have sz := card_union_of_disjoint dis
      rw [join,ac,bc] at sz
      have ic : I.card=6 := by cases t <;> simpa using sz
      have h := two_slots S I cont ab ai bi
      rw [ic] at h
      rw [markbit,markbit]; change S.card≤4+(if a∈S then 1 else 0)+(if b∈S then 1 else 0)
      omega

open private mask_disjoint from AdjacentNine

private theorem extend_double_star_arms (ht : G.CliqueFree 3) {u v : V} (uv : G.Adj u v) (S T : Finset V)
    (join : S∪T=(G.neighborFinset u∪G.neighborFinset v)ᶜ) (st : Disjoint S T)
    (sfree : Independent G S) (tfree : Independent G T) :
    lossOn G univ (fun x => decide (x∈G.neighborFinset u∪S)) =
    2*((∑ x∈S,(mask G ((G.neighborFinset u).erase v) x).card)+
       (∑ x∈T,(mask G ((G.neighborFinset v).erase u) x).card)) := by
  classical
  let A := G.neighborFinset u
  let B := G.neighborFinset v
  have ab : Disjoint A B := by simpa [A,B,mask] using mask_disjoint G ht univ uv
  have dc : Disjoint (A∪B) (S∪T) := join ▸ disjoint_compl_right
  have j' : (A∪B)∪(S∪T)=univ := join ▸ union_compl _
  have mix : Disjoint (A∪S) (B∪T) := disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨ab,dc.mono subset_union_left subset_union_right⟩,
      disjoint_union_right.mpr ⟨dc.symm.mono subset_union_left subset_union_right,st⟩⟩
  have j : (A∪S)∪(B∪T)=univ := by rw [←j']; ac_rfl
  have complement : (A∪S)ᶜ=B∪T := by
    ext x
    have all' := j.symm ▸ mem_univ x
    exact ⟨fun h => (mem_union.mp all').resolve_left (mem_compl.mp h),
      fun h => mem_compl.mpr fun n => Finset.disjoint_left.mp mix n h⟩
  have free (x) : Independent G (G.neighborFinset x) := fun i hi k hk => neighbor_independent G ht x i k hi hk
  have smaller (K : Finset V) (x z : V) (hz : ¬G.Adj x z) : mask G (K.erase z) x=mask G K x := by
    ext w
    by_cases eq : w=z <;> simp_all [mask]
  have left (x) (hx : x∈S) : mask G (A.erase v) x=mask G A x := by
    have hf := join ▸ mem_union_left T hx
    have no : ¬G.Adj u x ∧ ¬G.Adj v x := by simpa using hf
    exact smaller A x v (fun h => no.2 h.symm)
  have right (x) (hx : x∈T) : mask G (B.erase u) x=mask G B x := by
    have hf := join ▸ mem_union_right S hx
    have no : ¬G.Adj u x ∧ ¬G.Adj v x := by simpa using hf
    exact smaller B x u (fun h => no.1 h.symm)
  change lossOn G univ (fun x => decide (x∈A∪S))=_
  rw [loss_by_sides,complement,volume_union G A S (dc.mono subset_union_left subset_union_left),
      volume_union G B T (dc.mono subset_union_right subset_union_right),independent_zero G A (free u),
      independent_zero G B (free v),independent_zero G S sfree,independent_zero G T tfree]
  simp only [zero_add]
  change 2*_+2*_=2*((∑ x∈S,(mask G (A.erase v) x).card)+(∑ x∈T,(mask G (B.erase u) x).card))
  rw [sum_congr rfl (fun x hx => congrArg Finset.card (left x hx)),
      sum_congr rfl (fun x hx => congrArg Finset.card (right x hx)),Nat.mul_add]

private theorem full_leaf (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) (S : Finset V)
    (ins : S⊆(G.neighborFinset u∪G.neighborFinset v)ᶜ) (three : S.card=3) : ∃ x∈S,G.degree x=8 := by
  classical
  have sep : Disjoint ({u,v}:Finset V) S := by
    apply Finset.disjoint_left.mpr
    intro x hx hs
    have no : ¬G.Adj u x ∧ ¬G.Adj v x := by simpa using ins hs
    rcases mem_insert.mp hx with rfl|hs
    · exact no.2 uv.symm
    · exact no.1 ((mem_singleton.mp hs).symm ▸ uv)
  have budget := FullCycle.nonroot_budget G order mass cap uv du dv S sep
  by_contra! deficient
  have low := sum_le_sum (s:=S) (f:=fun _ => 1) (g:=fun x => 8-G.degree x)
    (fun x hx => by have := cap x; have := deficient x hx; omega)
  simp [three] at low
  omega

private theorem double_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (t : Bool) (I : Finset V) {p q : V} (edge : G.Adj p q) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    I⊆F → F\I={p,q} → Independent G I →
    let A := mask G I p
    let B := mask G I q
    Disjoint A B → A∪B=I → A.card=(if t then 4 else 3) → B.card=(if t then 2 else 3) →
    t=false ∧ ∃ c : V → Bool,lossOn G univ c=28 := by
  classical
  intro F sub pair free A B sep join ac bc
  have prof := star_profile G sat order mass cap uv du dv t I edge sub pair free sep join ac bc
  have aPos : 0<A.card := by rw [ac]; cases t <;> decide
  have bPos : 0<B.card := by rw [bc]; cases t <;> decide
  obtain ⟨a,am⟩ := card_pos.mp aPos
  obtain ⟨b,bm⟩ := card_pos.mp bPos
  obtain ⟨rfl,_⟩ := prof a am b bm
  change A.card=3 at ac
  change B.card=3 at bc
  refine ⟨rfl,?_⟩
  obtain ⟨a₀,a₀m,aFull⟩ := full_leaf G order mass cap uv du dv A (fun _ hx => sub (mem_inter.mp hx).2) ac
  obtain ⟨b₀,b₀m,bFull⟩ := full_leaf G order mass cap uv du dv B (fun _ hx => sub (mem_inter.mp hx).2) bc
  let U := (G.neighborFinset u).erase v
  let D := (G.neighborFinset v).erase u
  let n (X : Finset V) (x : V) := (mask G X x).card
  let side (X Y : Finset V) (a b : V) := n X p=1 ∧ 2≤n Y p ∧ n Y q=1 ∧ n Y a=2 ∧ n X b=2
  have orient (i) (im : i∈A) (j) (jm : j∈B) (h : G.degree i=8 ∨ G.degree j=8) :
      side U D i j ∨ side D U i j := by
    rcases (prof i im j jm).2 with fail|dir
    · obtain ⟨x,y⟩ := fail
      rcases h with h|h <;> omega
    · exact dir
  have pm : p∈F\I := pair ▸ mem_insert_self _ _
  have qm : q∈F\I := pair ▸ mem_insert_of_mem (mem_singleton_self _)
  have pi := (mem_sdiff.mp pm).2
  have qi := (mem_sdiff.mp qm).2
  have pb : p∉B := fun m => pi (mem_inter.mp m).2
  have qa : q∉A := fun m => qi (mem_inter.mp m).2
  let S := insert p B
  let T := insert q A
  have parts : S∪T=F := by
    calc
      S∪T = ({p,q}:Finset V)∪(A∪B) := by
        ext x
        simp only [S,T,mem_union,mem_insert,mem_singleton,or_assoc,or_comm,or_left_comm]
      _ = (F\I)∪I := by rw [pair,join]
      _ = F := sdiff_union_of_subset sub
  have apart : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro x xs xt
    rcases mem_insert.mp xs with rfl|xb <;> rcases mem_insert.mp xt with e|xa
    · exact edge.ne e
    · exact pi (mem_inter.mp xa).2
    · exact qi (e ▸ (mem_inter.mp xb).2)
    · exact Finset.disjoint_left.mp sep xa xb
  have independent (x : V) (W : Finset V) (wi : W⊆I) (miss : ∀ w∈W,¬G.Adj x w) : Independent G (insert x W) := by
    intro i hi j hj e
    rcases mem_insert.mp hi with rfl|hiW <;> rcases mem_insert.mp hj with rfl|hjW
    · exact e.ne rfl
    · exact miss _ hjW e
    · exact miss _ hiW e.symm
    · exact free _ (wi hiW) _ (wi hjW) e
  have sfree : Independent G S := independent p B inter_subset_right (fun z hz e =>
    Finset.disjoint_left.mp sep (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,(mem_inter.mp hz).2⟩) hz)
  have tfree : Independent G T := independent q A inter_subset_right (fun z hz e =>
    Finset.disjoint_left.mp sep hz (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,(mem_inter.mp hz).2⟩))
  have tally (X Y : Finset V) (one : side X Y a₀ b₀)
      (all : ∀ i∈A,∀ j∈B,G.degree i=8 ∨ G.degree j=8 → side X Y i j ∨ side Y X i j) :
      (∑ x∈S,n X x)+(∑ x∈T,n Y x)=14 := by
    have pick (i) (im : i∈A) (j) (jm : j∈B) (h : G.degree i=8 ∨ G.degree j=8) : side X Y i j := by
      rcases all i im j jm h with yes|rev
      · exact yes
      · have bad := rev.2.1
        have good := one.1
        omega
    have na (i) (im : i∈A) : n Y i=2 := (pick i im b₀ b₀m (Or.inr bFull)).2.2.2.1
    have nb (j) (jm : j∈B) : n X j=2 := (pick a₀ a₀m j jm (Or.inl aFull)).2.2.2.2
    simp only [S,T,sum_insert pb,sum_insert qa,one.1,one.2.2.1,sum_congr rfl nb,sum_congr rfl na,
      sum_const,Nat.nsmul_eq_mul,ac,bc]
    decide
  rcases orient a₀ a₀m b₀ b₀m (Or.inl aFull) with forward|backward
  · have total := tally U D forward orient
    refine ⟨_,(extend_double_star_arms G sat.prop uv S T parts apart sfree tfree).trans ?_⟩
    rw [show (∑ x∈S,n U x)+(∑ x∈T,n D x)=14 from total]
  · have total := tally D U backward (fun i im j jm h => (orient i im j jm h).symm)
    have flip : S∪T=(G.neighborFinset v∪G.neighborFinset u)ᶜ := by simpa only [union_comm (G.neighborFinset v)] using parts
    refine ⟨_,(extend_double_star_arms G sat.prop uv.symm S T flip apart sfree tfree).trans ?_⟩
    rw [show (∑ x∈S,n D x)+(∑ x∈T,n U x)=14 from total]

/-- A balanced residual double star admits a cut of the whole graph
with exactly fourteen monochromatic edges. The four-and-two double
star cannot occur under the same degree and maximality hypotheses. -/
theorem adjacent_sevens_double_star_cut_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    ∀ I⊆F, (∀ i∈I,∀ j∈I,¬G.Adj i j) → ∀ p q : V,G.Adj p q → F\I={p,q} →
    let A := G.neighborFinset p∩I
    let B := G.neighborFinset q∩I
    Disjoint A B → A∪B=I → ((A.card=4 ∧ B.card=2) ∨ (A.card=3 ∧ B.card=3)) →
    A.card=3 ∧ B.card=3 ∧ ∃ c : V → Bool,lossOn G univ c=28 := by
  classical
  intro F I sub free p q edge pair A B sep join shape
  rcases shape with ⟨ac,bc⟩|⟨ac,bc⟩
  · exact Bool.noConfusion (double_cut G sat order mass cap uv du dv true I edge sub pair free sep join ac bc).1
  · exact ⟨ac,bc,(double_cut G sat order mass cap uv du dv false I edge sub pair free sep join ac bc).2⟩

#print axioms adjacent_sevens_double_star_cut_86

/-- Six independent residual vertices suffice to meet the original
seventeen-edge deletion target for the whole graph. -/
theorem adjacent_sevens_six_independent_cut_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    ∀ I⊆F,6≤I.card → (∀ i∈I,∀ j∈I,¬G.Adj i j) → ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro F I sub six free
  by_contra bad
  obtain ⟨_,p,q,edge,pair,sep,join,shape⟩ :=
    CoverTwins.adjacent_sevens_six_set_double_star_86 G sat order mass cap uv du dv bad I sub six free
  rcases shape with ⟨ac,bc⟩|⟨ac,bc⟩
  · have flip : F\I={q,p} := pair.trans (pair_comm ..)
    have nope := (double_cut G sat order mass cap uv du dv true I edge.symm sub flip free sep.symm
      ((union_comm ..).trans join) bc ac).1
    contradiction
  · obtain ⟨c,hc⟩ := (double_cut G sat order mass cap uv du dv false I edge sub pair free sep join ac bc).2
    exact bad ⟨c,hc.le.trans (by decide)⟩

#print axioms adjacent_sevens_six_independent_cut_86

end Erdos23AdjacentNine.DoubleSix
