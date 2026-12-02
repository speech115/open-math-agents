import HubStar

/-! A six-vertex tree with a degree-four centre. Two disjoint residual
edges constrain four rectangles in the missing root pairs. Together
with four colourings this excludes every attachment profile. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.Broom

structure Counts where
  a : ℕ
  b : ℕ
  d : ℕ
  deriving DecidableEq

private def pool (D n : ℕ) : List Counts := do
  let d ← List.range (D+1)
  let a ← List.range 6
  let b := 8-n-d-a
  guard (0<a ∧ 0<b ∧ a+b+d+n=8 ∧ D+d+2*max a b≤10)
  pure ⟨a,b,d⟩

private theorem in_pool (D n : ℕ) (x : Counts) (small : x.d≤D) (pa : 0<x.a) (pb : 0<x.b)
    (sum : x.a+x.b+x.d+n=8) (pivot : D+x.d+2*max x.a x.b≤10) : x∈pool D n := by
  rcases x with ⟨a,b,d⟩
  dsimp only at *
  have := Nat.le_max_left a b
  have dr := List.mem_range.mpr (show d<D+1 by omega)
  have ar := List.mem_range.mpr (show a<6 by omega)
  unfold pool
  change _∈List.flatMap _ _
  apply List.mem_flatMap.mpr ⟨d,dr,?_⟩
  apply List.mem_flatMap.mpr ⟨a,ar,?_⟩
  simp [show 8-n-d-a=b by omega,pa,pb,sum,pivot]

-- h,k measure the centre's overlap with the distant tip. i,j measure
-- the overlap of an ordinary leaf with the same tip. Its overlap with
-- the intermediate vertex uses only the remaining rows and columns.
private def fits (D : ℕ) (z s t : Counts) (h k : ℕ) (x : Counts) : Bool :=
  (List.range (min x.a (t.a-h)+1)).any fun i =>
  (List.range (min x.b (t.b-k)+1)).any fun j =>
  decide (0 < i+j ∧ s.a*s.b+t.a*t.b+z.a*z.b+x.a*x.b+D≤
    21+h*k+i*j+min s.a (x.a-i)*min s.b (x.b-j))

private def admissible (D : ℕ) (z s t x y w : Counts) : Prop :=
  z.d+s.d+t.d+x.d+y.d+w.d=D ∧
  z.a+s.a+t.a+x.a+y.a+w.a+D≤21 ∧ z.b+s.b+t.b+x.b+y.b+w.b+D≤21 ∧
  18≤z.a+s.b+t.a+x.b+y.b+w.b ∧ 18≤z.b+s.a+t.b+x.a+y.a+w.a ∧
  18≤1+z.a+s.a+t.b+x.b+y.b+w.b ∧ 18≤1+z.b+s.b+t.a+x.a+y.a+w.a

private instance (D : ℕ) (z s t x y w : Counts) : Decidable (admissible D z s t x y w) := by
  unfold admissible; infer_instance

private def accepts (D : ℕ) : Bool :=
  (pool D 4).any fun z => (pool D 2).any fun s => (pool D 1).any fun t =>
  (List.range (min z.a t.a+1)).any fun h => (List.range (min z.b t.b+1)).any fun k =>
  decide (z.d+s.d+t.d≤D ∧ s.a*s.b+t.a*t.b+z.a*z.b+D≤21+h*k) &&
  let leaves := (pool D 1).filter (fits D z s t h k)
  leaves.any fun x => leaves.any fun y => leaves.any fun w => decide (admissible D z s t x y w)

set_option maxHeartbeats 2000000 in
private theorem impossible : ∀ D : Fin 3,accepts D.val=false := by decide

private theorem excluded (D : ℕ) (small : D≤2) (z s t x y w : Counts)
    (hz : z∈pool D 4) (hs : s∈pool D 2) (ht : t∈pool D 1)
    (h k : ℕ) (ha : h≤min z.a t.a) (kb : k≤min z.b t.b)
    (rect : s.a*s.b+t.a*t.b+z.a*z.b+D≤21+h*k)
    (hx : x∈pool D 1 ∧ fits D z s t h k x=true)
    (hy : y∈pool D 1 ∧ fits D z s t h k y=true)
    (hw : w∈pool D 1 ∧ fits D z s t h k w=true)
    (ok : admissible D z s t x y w) : False := by
  have bound := ok.1
  have accept : accepts D=true := by
    unfold accepts
    apply List.any_eq_true.mpr ⟨z,hz,?_⟩
    apply List.any_eq_true.mpr ⟨s,hs,?_⟩
    apply List.any_eq_true.mpr ⟨t,ht,?_⟩
    apply List.any_eq_true.mpr ⟨h,List.mem_range.mpr (by omega),?_⟩
    apply List.any_eq_true.mpr ⟨k,List.mem_range.mpr (by omega),?_⟩
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨⟨by omega,rect⟩,?_⟩
    apply List.any_eq_true.mpr ⟨x,List.mem_filter.mpr hx,?_⟩
    apply List.any_eq_true.mpr ⟨y,List.mem_filter.mpr hy,?_⟩
    apply List.any_eq_true.mpr ⟨w,List.mem_filter.mpr hw,?_⟩
    exact decide_eq_true ok
  exact Bool.noConfusion (accept.symm.trans (impossible ⟨D,by omega⟩))

open private mask mask_add mask_disjoint internal_sum mono loss_on_union neighbor_independent
  FiveHighParts.induced_volume from AdjacentNine
open private NineCover.proper from NineReroot
open private DenseThirteen.holes from Thirteen
open private SixIsolateCut.rect SixIsolateCut.holes_sum from SixIsolateCut
open private SixCycleCut.nonedge_common from SixCycleCut
open private HubStar.touches HubStar.root_sizes from HubStar
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

-- Pair the disjoint boxes of (s,t) against those of (z,x).
private theorem four_boxes {α : Type*} [DecidableEq α] (S T Z X H : Finset α)
    (st : Disjoint S T) (zx : Disjoint Z X) (sz : Disjoint S Z)
    (ss : S⊆H) (ts : T⊆H) (zs : Z⊆H) (xs : X⊆H) :
    S.card+T.card+Z.card+X.card≤H.card+(T∩Z).card+(T∩X).card+(S∩X).card := by
  have size := card_union_add_card_inter (S∪T) (Z∪X)
  have sub := card_le_card (union_subset (union_subset ss ts) (union_subset zs xs))
  have meet := card_union_le (S∩(Z∪X)) (T∩(Z∪X))
  rw [←union_inter_distrib_right] at meet
  have sm := card_union_le (S∩Z) (S∩X)
  have tm := card_union_le (T∩Z) (T∩X)
  rw [←inter_union_distrib_left,disjoint_iff_inter_eq_empty.mp sz,card_empty] at sm
  rw [←inter_union_distrib_left] at tm
  rw [card_union_of_disjoint st,card_union_of_disjoint zx] at size
  omega

-- A full opposite root side accounts for every external attachment as
-- at least one missing pair. Summing gives a bound on each side separately.
private theorem side_mass (cap : ∀ i,G.degree i≤8)
    {u v : V} (dv : G.degree v=8) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let R := (A∪B)ᶜ
    (∑ i∈R,(mask G A i).card)≤(DenseThirteen.holes G A B).card := by
  classical
  intro A B R
  have br : Disjoint B R := (show Disjoint (A∪B) R from disjoint_compl_right).mono_left subset_union_right
  have bound (i : V) : (mask G R i).card≤(B\G.neighborFinset i).card := by
    have add := mask_add G i B R br
    have le := card_le_card (show mask G (B∪R) i⊆G.neighborFinset i from inter_subset_left)
    have row := card_sdiff_add_card_inter B (G.neighborFinset i)
    rw [inter_comm] at row
    change _+(mask G B i).card=B.card at row
    have size : B.card=8 := (G.card_neighborFinset_eq_degree _).trans dv
    rw [G.card_neighborFinset_eq_degree] at le
    have := cap i
    omega
  rw [internal_sum G R A,SixIsolateCut.holes_sum]
  exact sum_le_sum fun i _ => bound i

-- Allow an arbitrary, possibly improper, colouring on the residual.
-- Both directions of each monochromatic residual edge are counted.
private theorem tint_lower (ht : G.CliqueFree 3) {u v : V} (uv : G.Adj u v)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (g : V → Bool) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let W := A∪B
    let R := Wᶜ
    34<lossOn G R g+2*(∑ x∈R,if g x then (mask G A x).card else (mask G B x).card) := by
  classical
  intro A B W R
  let c (x : V) := if x∈R then g x else decide (x∈A)
  have ab : Disjoint A B := by simpa [A,B,mask] using mask_disjoint G ht univ uv
  have ca (x) (xm : x∈A) : c x=true := by
    have h : x∈W := mem_union_left _ xm
    simp [c,R,h,xm]
  have cb (x) (xm : x∈B) : c x=false := by
    have h : x∈W := mem_union_right _ xm
    have na : x∉A := fun a => Finset.disjoint_left.mp ab a xm
    simp [c,R,h,na]
  have cr (x) (xm : x∈R) : c x=g x := if_pos xm
  have root := NineCover.proper G A B (fun x xm y ym => neighbor_independent G ht u x y xm ym)
    (fun x xm y ym => neighbor_independent G ht v x y xm ym)
  have cw (x) (xm : x∈W) : c x=decide (x∈A) := if_neg (fun h => (mem_compl.mp h) xm)
  have zero (S : Finset V) (proper : ∀ x∈S,∀ y∈S,G.Adj x y → c x≠c y) : lossOn G S c=0 := by
    exact sum_eq_zero fun x xm => sum_eq_zero fun y ym => if_neg (fun h => proper x xm y ym h.1 h.2)
  have zw := zero W (fun x xm y ym h => by rw [cw x xm,cw y ym]; exact root x xm y ym h)
  have zr : lossOn G R c=lossOn G R g := sum_congr rfl fun x xm => sum_congr rfl fun y ym => by
    simp only [mono,cr x xm,cr y ym]
  have row (x) (xm : x∈R) : (∑ y∈W,mono G c x y)=if g x then (mask G A x).card else (mask G B x).card := by
    unfold mono
    rw [sum_boole,Nat.cast_id]
    cases gx : g x
    · change (W.filter _).card=(mask G B x).card
      congr 1; ext y
      by_cases a : y∈A
      · have b : y∉B := Finset.disjoint_left.mp ab a
        simp [mask,b,cr x xm,gx,ca y a]
      · by_cases b : y∈B
        · simp [mask,W,a,b,cr x xm,gx,cb y b]
        · simp [mask,W,a,b]
    · change (W.filter _).card=(mask G A x).card
      congr 1; ext y
      by_cases b : y∈B
      · have a : y∉A := fun h => Finset.disjoint_left.mp ab h b
        simp [mask,a,cr x xm,gx,cb y b]
      · by_cases a : y∈A
        · simp [mask,W,a,b,cr x xm,gx,ca y a]
        · simp [mask,W,a,b]
  have cut := loss_on_union G W R disjoint_compl_right c
  rw [show W∪R=univ from union_compl _,zw,zr,sum_congr rfl row] at cut
  have lb : ¬lossOn G univ c≤34 := fun h => bad ⟨c,h⟩
  omega

/-- The labels are centre, intermediate vertex, distant tip, and the
three neighbours of the centre with residual degree one. -/
def neighbors (i : Fin 6) : Finset (Fin 6) := ![{1,3,4,5},{0,2},{1},{0},{0},{0}] i

private def tint (p q : Bool) : Fin 6 → Bool := ![p,q,!q,!p,!p,!p]

private theorem four_cuts (ht : G.CliqueFree 3) {u v : V} (uv : G.Adj u v)
    (f : Fin 6 → V) (inj : Function.Injective f)
    (cover : (G.neighborFinset u∪G.neighborFinset v)ᶜ=univ.image f)
    (shape : ∀ i j,G.Adj (f i) (f j) ↔ j∈neighbors i)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (p q : Bool) :
    let a (i : Fin 6) := (mask G (G.neighborFinset u) (f i)).card
    let b (i : Fin 6) := (mask G (G.neighborFinset v) (f i)).card
    18≤(if p=q then 1 else 0)+(∑ i,if tint p q i then a i else b i) := by
  classical
  intro a b
  let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
  let g (x : V) := decide (x∈(univ.filter fun i => tint p q i=true).image f)
  have gf (i : Fin 6) : g (f i)=tint p q i := by simp [g,inj.eq_iff]
  have pull (F : V → ℕ) : (∑ x∈R,F x)=∑ i,F (f i) := by rw [show R=univ.image f from cover,sum_image (fun _ _ _ _ h => inj h)]
  have loss : lossOn G R g=(if p=q then 2 else 0) := by
    unfold lossOn mono
    rw [pull]
    simp_rw [pull,gf,shape]
    cases p <;> cases q <;> decide
  have lo := tint_lower G ht uv bad g
  change 34<lossOn G R g+2*(∑ x∈R,if g x then _ else _) at lo
  rw [loss,pull] at lo
  simp only [gf] at lo
  change 34<(if p=q then 2 else 0)+2*(∑ i,if tint p q i then a i else b i) at lo
  split_ifs at * <;> omega

omit [Fintype V] in
private theorem pieces {U W J : Finset V} (dis : Disjoint U W) :
    (U∩J).card+(W∩J).card≤J.card := by
  rw [←card_union_of_disjoint (dis.mono inter_subset_left inter_subset_left)]
  exact card_le_card (union_subset inter_subset_right inter_subset_right)

private theorem fit_of_geometry (D : ℕ) (z s t x : Counts) (h k i j : ℕ)
    (il : i≤x.a) (it : i+h≤t.a) (jl : j≤x.b) (jt : j+k≤t.b) (touch : 0 < i+j)
    (area : s.a*s.b+t.a*t.b+z.a*z.b+x.a*x.b+D≤21+h*k+i*j+min s.a (x.a-i)*min s.b (x.b-j)) :
    fits D z s t h k x=true := by
  unfold fits
  apply List.any_eq_true.mpr ⟨i,List.mem_range.mpr (by omega),?_⟩
  apply List.any_eq_true.mpr ⟨j,List.mem_range.mpr (by omega),?_⟩
  exact decide_eq_true ⟨touch,area⟩

/-- A six-vertex residual that is a star with one of its four arms
subdivided admits a cut losing at most seventeen edges in the whole graph. -/
theorem subdivided_star_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : 86≤G.edgeFinset.card) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) (f : Fin 6 → V) (inj : Function.Injective f)
    (cover : (G.neighborFinset u∪G.neighborFinset v)ᶜ=univ.image f)
    (shape : ∀ i j,G.Adj (f i) (f j) ↔ j∈neighbors i) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let A := G.neighborFinset u
  let B := G.neighborFinset v
  let R := (A∪B)ᶜ
  let L (i : Fin 6) := mask G A (f i)
  let T (i : Fin 6) := mask G B (f i)
  let a (i : Fin 6) := (L i).card
  let b (i : Fin 6) := (T i).card
  let d (i : Fin 6) := 8-G.degree (f i)
  let D := ∑ x∈R,(8-G.degree x)
  change R=univ.image f at cover
  have inside (i : Fin 6) : f i∈R := cover ▸ mem_image_of_mem f (mem_univ i)
  have pull (F : V → ℕ) : (∑ x∈R,F x)=∑ i,F (f i) := by
    rw [cover,sum_image (fun _ _ _ _ eq => inj eq)]
  have six : R.card=6 := by rw [cover,card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  have rows (i : Fin 6) : mask G R (f i)=(neighbors i).image f := by
    ext w
    constructor
    · intro m
      obtain ⟨j,_,rfl⟩ := mem_image.mp (cover ▸ (mem_inter.mp m).2)
      exact mem_image_of_mem f ((shape i j).mp ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1))
    · intro m
      obtain ⟨j,jm,rfl⟩ := mem_image.mp m
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((shape i j).mpr jm),inside j⟩
  let n (i : Fin 6) := (neighbors i).card
  have count (i : Fin 6) : (mask G R (f i)).card=n i := by rw [rows,card_image_of_injective _ inj]
  have sizes : n=![4,2,1,1,1,1] := by funext i; fin_cases i <;> decide
  have total : (∑ x∈R,(mask G R x).card)=2*(G.induce (R:Set V)).edgeFinset.card :=
    FiveHighParts.induced_volume G R
  have five : (G.induce (R:Set V)).edgeFinset.card=5 := by
    rw [pull] at total
    simp only [count,sizes] at total
    have tab : (∑ i : Fin 6,(![4,2,1,1,1,1] : Fin 6 → ℕ) i)=10 := by decide
    rw [tab] at total
    omega
  obtain ⟨g,proper⟩ := (FiveFringe.sparse_bipartite_necessary G sat order mass cap uv six bad).2
  have budget := ResidualTree.switch_budget G sat.prop cap uv six bad g proper
  change 2*(G.induce (R:Set V)).edgeFinset.card+D+_≤12 at budget
  have Dle : D≤2 := by omega
  have dis : Disjoint A B := by simpa [A,B,mask] using mask_disjoint G sat.prop univ uv
  have exterior (i : Fin 6) : a i+b i+d i+n i=8 := by
    have t := mask_add G (f i) (A∪B) R (show Disjoint (A∪B) R from disjoint_compl_right)
    rw [show (A∪B)∪R=univ from union_compl _,mask_add G _ A B dis,count] at t
    change (G.neighborFinset (f i)∩univ).card=a i+b i+n i at t
    rw [inter_univ,G.card_neighborFinset_eq_degree] at t
    have := cap (f i)
    dsimp only [d]; omega
  have pivot (i : Fin 6) : D+d i+2*max (a i) (b i)≤10 := by
    have fail := fun bound => bad (SixSeven.six_vertex_attachment_cut G sat.prop cap uv six (f i) (inside i)
      ⟨g,fun x xm y ym xy => proper x (mem_erase.mp xm).2 y (mem_erase.mp ym).2 xy⟩ bound)
    change ¬21≤2*(G.induce (R:Set V)).edgeFinset.card+D+d i+2*max (a i) (b i) at fail
    rw [five] at fail; omega
  have dsmall (i : Fin 6) : d i≤D := single_le_sum (s:=R) (f:=fun x => 8-G.degree x) (fun _ _ => Nat.zero_le _) (inside i)
  let box (i : Fin 6) := L i ×ˢ T i
  let H := DenseThirteen.holes G A B
  have sub (i : Fin 6) : box i⊆H := SixIsolateCut.rect G sat.prop A B (f i)
  have id := SixFringe.root_pair_accounting G sat.prop cap uv
  change (∑ i∈A,(B\G.neighborFinset i).card)+D+G.edgeFinset.card+(G.induce (R:Set V)).edgeFinset.card=A.card*B.card+8*R.card at id
  rw [←SixIsolateCut.holes_sum,five,six] at id
  have ub := Nat.mul_le_mul (by simpa [A] using cap u : A.card≤8) (by simpa [B] using cap v : B.card≤8)
  have hole : H.card+D≤21 := by dsimp only [H]; omega
  have roots := HubStar.root_sizes G sat.prop order cap uv six
  have capA := side_mass G cap (u:=u) roots.2
  have capB := side_mass G cap (u:=v) roots.1
  change (∑ x∈R,(mask G A x).card)≤H.card at capA
  have mirror : (DenseThirteen.holes G B A).card=H.card := by
    dsimp only [H]
    simp only [SixIsolateCut.holes_sum]
    have sub (P Q : Finset V) : (∑ x∈P,(Q\G.neighborFinset x).card)+(∑ x∈P,(mask G Q x).card)=P.card*Q.card := by
      rw [←sum_add_distrib]
      have row (x) : (Q\G.neighborFinset x).card+(mask G Q x).card=Q.card := by
        rw [show mask G Q x=Q∩G.neighborFinset x from inter_comm ..,card_sdiff_add_card_inter]
      simp only [row,sum_const,Nat.nsmul_eq_mul]
    have ab := sub A B
    have ba := sub B A
    rw [internal_sum G B A,Nat.mul_comm B.card A.card] at ba
    omega
  change (∑ x∈(B∪A)ᶜ,(mask G B x).card)≤(DenseThirteen.holes G B A).card at capB
  rw [union_comm B A,mirror] at capB
  rw [pull] at capA capB
  change (∑ i,a i)≤H.card at capA
  change (∑ i,b i)≤H.card at capB
  let cell (i : Fin 6) : Counts := ⟨a i,b i,d i⟩
  have poolOK (i : Fin 6) : cell i∈pool D (n i) := by
    have r := inside i
    have rev : f i∈(B∪A)ᶜ := by rwa [union_comm]
    exact in_pool D (n i) _ (dsmall i) (HubStar.touches G sat uv r) (HubStar.touches G sat uv.symm rev) (exterior i) (pivot i)
  let h (i : Fin 6) := (L i∩L 2).card
  let k (i : Fin 6) := (T i∩T 2).card
  have meet (i j : Fin 6) : (box i∩box j).card=(L i∩L j).card*(T i∩T j).card := by
    simp only [box,product_inter_product,card_product]
  have cost (i : Fin 6) : (box i).card=a i*b i := card_product ..
  have dst (i j : Fin 6) (e : j∈neighbors i) : Disjoint (box i) (box j) := by
    have de := mask_disjoint G sat.prop A ((shape i j).mpr e)
    exact Finset.disjoint_left.mpr fun t ti tj => Finset.disjoint_left.mp de (mem_product.mp ti).1 (mem_product.mp tj).1
  have st : Disjoint (box 1) (box 2) := dst 1 2 (by decide)
  have sz : Disjoint (box 1) (box 0) := dst 1 0 (by decide)
  have zarea : a 1*b 1+a 2*b 2+a 0*b 0+D≤21+h 0*k 0 := by
    have value := four_boxes (box 1) (box 2) (box 0) ∅ H st (disjoint_empty_right _) sz (sub 1) (sub 2) (sub 0) (empty_subset _)
    simp only [inter_empty,card_empty,add_zero,cost,inter_comm (box 2) (box 0),meet] at value
    change _≤H.card+h 0*k 0 at value
    omega
  have leaf (x : Fin 6) (ordinary : 3≤x.val) :
      cell x∈pool D 1 ∧ fits D (cell 0) (cell 1) (cell 2) (h 0) (k 0) (cell x)=true := by
    have facts : ∀ i : Fin 6,3 ≤ i.val →
        n i=1 ∧ i∈neighbors 0 ∧ 2∉neighbors i ∧ ∀ j : Fin 6,j∈neighbors i → j∉neighbors 2 := by
      rw [sizes]; decide
    obtain ⟨one,edge,no,far⟩ := facts x ordinary
    refine ⟨one ▸ poolOK x,?_⟩
    have zx := (shape 0 x).mpr edge
    have sepS := (shape 1 2).mpr (by decide)
    have apart (K : Finset V) := pieces (J:=mask G K (f 2)) (mask_disjoint G sat.prop K zx.symm)
    have ac : h x+h 0≤a 2 := apart A
    have bc : k x+k 0≤b 2 := apart B
    have upper (K : Finset V) : (mask G K (f 1)∩mask G K (f x)).card ≤
        min (mask G K (f 1)).card ((mask G K (f x)).card-(mask G K (f x)∩mask G K (f 2)).card) := by
      have v := pieces (J:=mask G K (f x)) (mask_disjoint G sat.prop K sepS)
      rw [inter_comm (mask G K (f 2))] at v
      exact le_min (card_le_card inter_subset_left) (by omega)
    have area := four_boxes (box 1) (box 2) (box 0) (box x) H st (dst 0 x edge) sz (sub 1) (sub 2) (sub 0) (sub x)
    simp only [cost,inter_comm (box 2) (box 0),inter_comm (box 2) (box x),meet] at area
    change _≤H.card+h 0*k 0+h x*k x+(L 1∩L x).card*(T 1∩T x).card at area
    have ub := Nat.mul_le_mul (upper A) (upper B)
    change (L 1∩L x).card*(T 1∩T x).card≤min (a 1) (a x-h x)*min (b 1) (b x-k x) at ub
    have ne : f x≠f 2 := inj.ne (by intro eq; subst x; revert ordinary; decide)
    obtain ⟨w,xw,tw⟩ := SixCycleCut.nonedge_common G sat ne (fun ed => no ((shape x 2).mp ed))
    have out : w∉R := by
      intro wr
      obtain ⟨j,_,rfl⟩ := mem_image.mp (cover ▸ wr)
      exact far j ((shape x j).mp xw) ((shape 2 j).mp tw)
    have attach (K : Finset V) (wk : w∈K) : 0<(mask G K (f x)∩mask G K (f 2)).card := card_pos.mpr
      ⟨w,mem_inter.mpr ⟨mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xw,wk⟩,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr tw,wk⟩⟩⟩
    have touch : 0<h x+k x := by
      have insideW : w∈A∪B := by by_contra m; exact out (mem_compl.mpr m)
      rcases mem_union.mp insideW with m|m
      · have pos : 0<h x := attach A m; omega
      · have pos : 0<k x := attach B m; omega
    apply fit_of_geometry D (cell 0) (cell 1) (cell 2) (cell x) (h 0) (k 0) (h x) (k x)
      (card_le_card inter_subset_left) ac (card_le_card inter_subset_left) bc touch
    change a 1*b 1+a 2*b 2+a 0*b 0+a x*b x+D≤_
    change _≤21+h 0*k 0+h x*k x+min (a 1) (a x-h x)*min (b 1) (b x-k x)
    omega
  have totalD : (∑ i,d i)=D := (pull (fun i => 8-G.degree i)).symm
  have cuts (p q : Bool) := four_cuts G sat.prop uv f inj cover shape bad p q
  have ct := cuts true false
  have cf := cuts false true
  have tt := cuts true true
  have ff := cuts false false
  simp only [Fin.sum_univ_succ] at capA capB totalD ct cf tt ff
  have ok : admissible D (cell 0) (cell 1) (cell 2) (cell 3) (cell 4) (cell 5) := by
    change a 0+(a 1+(a 2+(a 3+(a 4+(a 5+0)))))≤H.card at capA
    change b 0+(b 1+(b 2+(b 3+(b 4+(b 5+0)))))≤H.card at capB
    change d 0+(d 1+(d 2+(d 3+(d 4+(d 5+0)))))=D at totalD
    change 18≤0+(a 0+(b 1+(a 2+(b 3+(b 4+(b 5+0)))))) at ct
    change 18≤0+(b 0+(a 1+(b 2+(a 3+(a 4+(a 5+0)))))) at cf
    change 18≤1+(a 0+(a 1+(b 2+(b 3+(b 4+(b 5+0)))))) at tt
    change 18≤1+(b 0+(b 1+(a 2+(a 3+(a 4+(a 5+0)))))) at ff
    dsimp only [admissible,cell]
    omega
  exact excluded D Dle (cell 0) (cell 1) (cell 2) (cell 3) (cell 4) (cell 5) (poolOK 0) (poolOK 1) (poolOK 2)
    (h 0) (k 0) (le_min (card_le_card inter_subset_left) (card_le_card inter_subset_right))
    (le_min (card_le_card inter_subset_left) (card_le_card inter_subset_right)) zarea
    (leaf 3 (by decide)) (leaf 4 (by decide)) (leaf 5 (by decide)) ok

#print axioms subdivided_star_cut

open private Independent independent_zero volume_union from AdjacentNine

set_option maxHeartbeats 700000 in
private theorem label_tree (ht : G.CliqueFree 3) (R : Finset V) (six : R.card=6)
    (five : (G.induce (R:Set V)).edgeFinset.card=5) (z : V) (zr : z∈R) (four : (mask G R z).card=4) :
    ∃ f : Fin 6 → V, Function.Injective f ∧ R=univ.image f ∧ ∀ i j,G.Adj (f i) (f j) ↔ j∈neighbors i := by
  classical
  let K := mask G R z
  have ks : K⊆R := inter_subset_right
  have zk : z∉K := fun m => G.loopless.irrefl _ ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)
  have sub : insert z K⊆R := insert_subset zr ks
  have one : (R\insert z K).card=1 := by rw [card_sdiff_of_subset sub,card_insert_of_notMem zk,six,four]
  obtain ⟨t,rem⟩ := card_eq_one.mp one
  have tm : t∈R\insert z K := rem ▸ mem_singleton_self t
  obtain ⟨tr,tout⟩ := mem_sdiff.mp tm
  have tz : t≠z := fun e => tout (mem_insert.mpr (Or.inl e))
  have tk : t∉K := fun m => tout (mem_insert_of_mem m)
  have zt : ¬G.Adj z t := fun e => tk (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,tr⟩)
  have join : K∪{z,t}=R := by
    have combine := union_sdiff_of_subset sub
    rw [rem] at combine
    rw [←combine]
    ext; simp only [mem_insert,mem_singleton,mem_union]; tauto
  have indK : Independent G K := fun i im j jm =>
    neighbor_independent G ht z i j (mem_inter.mp im).1 (mem_inter.mp jm).1
  have indP : Independent G {z,t} := by
    intro i im j jm ij
    rcases mem_insert.mp im with iz|it <;> rcases mem_insert.mp jm with jz|jt
    · exact G.loopless.irrefl _ (iz ▸ jz ▸ ij)
    · exact zt (iz ▸ mem_singleton.mp jt ▸ ij)
    · exact zt (jz ▸ mem_singleton.mp it ▸ ij.symm)
    · exact G.loopless.irrefl _ (mem_singleton.mp it ▸ mem_singleton.mp jt ▸ ij)
  have vol := volume_union G K {z,t} (disjoint_insert_right.mpr ⟨zk,disjoint_singleton_right.mpr tk⟩)
  have inside : (∑ i∈R,(mask G R i).card)=2*(G.induce (R:Set V)).edgeFinset.card := FiveHighParts.induced_volume G R
  have allK : mask G K z=K := inter_eq_right.mpr inter_subset_left
  rw [join,inside,five,independent_zero G K indK,independent_zero G {z,t} indP,sum_pair tz.symm,allK,four] at vol
  obtain ⟨s,se⟩ := card_eq_one.mp (show (mask G K t).card=1 by omega)
  have sm : s∈mask G K t := se ▸ mem_singleton_self _
  have sk := (mem_inter.mp sm).2
  have ts := (G.mem_neighborFinset _ _).mp (mem_inter.mp sm).1
  have three : (K.erase s).card=3 := by rw [card_erase_of_mem sk,four]
  obtain ⟨x,y,w,_,_,_,ord⟩ := card_eq_three.mp three
  have xx := mem_erase.mp (show x∈K.erase s from ord ▸ mem_insert_self _ _)
  have yy := mem_erase.mp (show y∈K.erase s from ord ▸ mem_insert_of_mem (mem_insert_self _ _))
  have ww := mem_erase.mp (show w∈K.erase s from ord ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
  have kc : K={s,x,y,w} := by rw [←ord,insert_erase sk]
  let f : Fin 6 → V := ![z,s,t,x,y,w]
  have image : univ.image f={z,s,t,x,y,w} := by
    ext i
    simp only [mem_image,mem_univ,true_and,Fin.exists_fin_succ,Finset.mem_insert,Finset.mem_singleton]
    change (z=i ∨ s=i ∨ t=i ∨ x=i ∨ y=i ∨ w=i ∨ _) ↔ _
    simp [eq_comm]
  have cover : R=univ.image f := by
    rw [←join,kc,image]; ext; simp only [mem_insert,mem_singleton,mem_union,or_left_comm,or_comm]
  have inj : Function.Injective f := by
    have size : (univ.image f).card=(univ : Finset (Fin 6)).card := by rw [←cover,six,card_univ,Fintype.card_fin]
    exact fun _ _ e => (card_image_iff.mp size) (mem_univ _) (mem_univ _) e
  have leaf (i) (im : i∈K) := (G.mem_neighborFinset _ _).mp (mem_inter.mp im).1
  have other (i) (im : i∈K) (ne : i≠s) : ¬G.Adj t i := fun e => ne (mem_singleton.mp
    (se ▸ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,im⟩ : i∈mask G K t)))
  have zs := leaf s sk
  have zx := leaf x xx.2
  have zy := leaf y yy.2
  have zw := leaf w ww.2
  have ntX := other x xx.2 xx.1
  have ntY := other y yy.2 yy.1
  have ntW := other w ww.2 ww.1
  have sx := indK s sk x xx.2
  have sy := indK s sk y yy.2
  have sw := indK s sk w ww.2
  have xy := indK x xx.2 y yy.2
  have xw := indK x xx.2 w ww.2
  have yw := indK y yy.2 w ww.2
  have rev {i j : V} (no : ¬G.Adj i j) : ¬G.Adj j i := fun e => no e.symm
  refine ⟨f,inj,cover,?_⟩
  intro i j
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (iff_true_right (by decide)).mpr (by first | assumption | apply SimpleGraph.Adj.symm; assumption)
    | apply (iff_false_right (by decide)).mpr
  all_goals first | assumption | exact G.loopless.irrefl _ | apply rev; assumption

/-- Intrinsic version: no labeling or enumeration is assumed of the graph. -/
theorem degree_four_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : 86≤G.edgeFinset.card) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=5 →
    ∀ z∈R,(G.neighborFinset z∩R).card=4 → ∃ c : V → Bool,lossOn G univ c≤34 := by
  intro R six five z zr four
  obtain ⟨f,inj,cover,shape⟩ := label_tree G sat.prop R six five z zr four
  exact subdivided_star_cut G sat order mass cap uv f inj cover shape

#print axioms degree_four_cut

/-- At density 86 a five-edge residual in an obstruction is a tree
of maximum degree at most three. -/
theorem subcubic_tree_necessary (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let H := G.induce (R:Set V)
    R.card=6 → H.edgeFinset.card=5 → (¬∃ c : V → Bool,lossOn G univ c≤34) →
    H.IsTree ∧ ∀ z∈R,(G.neighborFinset z∩R).card≤3 := by
  intro R H six five bad
  have tree := ResidualTree.four_edges_or_tree G sat order mass.ge cap uv six bad
  change H.edgeFinset.card≤4 ∨ (H.edgeFinset.card=5 ∧ H.IsTree) at tree
  refine ⟨(tree.resolve_left (by omega)).2,?_⟩
  intro z zr
  have max := HubStar.residual_degree_at_most_four G sat order mass cap uv six bad z zr
  change (G.neighborFinset z∩R).card≤4 at max
  by_contra! large
  have four : (G.neighborFinset z∩R).card=4 := by omega
  exact bad (degree_four_cut G sat order mass.ge cap uv six five z zr four)

#print axioms subcubic_tree_necessary
end Erdos23AdjacentNine.Broom
