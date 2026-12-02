import SquareHoles
/-! Four representatives of the doubled path rule out the last bipartite
twelve-edge residual as an obstruction to the whole-graph cut. -/
open Finset SimpleGraph
namespace Erdos23AdjacentNine
namespace SquareCut

-- Ordered representatives are: left corner, left noncorner, right
-- corner, right noncorner. The eight tags are their independent subsets.
private abbrev Count := Fin 8 → ℕ
private def bits : Fin 8 → Fin 4 → Bool := ![![false,false,false,false],![true,false,false,false],![false,true,false,false],![true,true,false,false],![false,false,true,false],![true,false,true,false],![false,false,false,true],![false,false,true,true]]
private def width : Count := ![2,3,3,4,3,4,3,4]
private def weights (a : Count) : Fin 4 → ℕ := ![a 1+a 3+a 5,a 2+a 3,a 4+a 5+a 7,a 6+a 7]
private def holes (a : Count) : Count := ![0,a 1+a 3+a 5,a 2+a 3,a 1+a 2+a 3+a 5,a 4+a 5+a 7,a 1+a 3+a 4+a 5+a 7,a 6+a 7,a 4+a 5+a 6+a 7]
private def fee (a b : Count) :=
  a 1*(b 1+b 3+b 5-2)+
  a 2*(b 2+b 3-2)+
  a 3*(b 1+b 2+b 3+b 5-3)+
  a 4*(b 4+b 5+b 7-2)+
  a 5*(b 1+b 3+b 4+b 5+b 7-3)+
  a 6*(b 6+b 7-2)+
  a 7*(b 4+b 5+b 6+b 7-3)
private def fits (a b : Count) :=
  let x := weights a 0+weights b 0
  let y := weights a 1+weights b 1
  let z := weights a 2+weights b 2
  let w := weights a 3+weights b 3
  decide (x≤6 ∧ y≤4 ∧ z≤6 ∧ w≤4 ∧ 19≤x+y+z+w ∧ fee a b+fee b a+18≤x+y+z+w)
-- For specified marker incidences, the multiplicities of the three
-- two-marker types uniquely determine the entire six-vertex histogram.
private def rows (x y z w : ℕ) : List Count := do
  if min (min x y) (min z w)=0 then [] else
  let l ← List.range (min x y+1)
  let c ← List.range (min (x-l) z+1)
  let r ← List.range (min (z-c) w+1)
  let n := (x-l-c)+(y-l)+(z-c-r)+(w-r)+l+c+r
  if n≤6 then return ![6-n,x-l-c,y-l,l,z-c-r,c,w-r,r] else []

private theorem inRows (a : Count) (six : (∑ i,a i)=6) (pos : ∀ i,0<weights a i) :
    a∈rows (weights a 0) (weights a 1) (weights a 2) (weights a 3) := by
  have op := pos 0
  have oq := pos 1
  have or' := pos 2
  have os := pos 3
  have n : a 0+a 1+a 2+a 3+a 4+a 5+a 6+a 7=6 := by
    simpa [Fin.sum_univ_succ,←add_assoc] using six
  have nz : min (min (weights a 0) (weights a 1)) (min (weights a 2) (weights a 3))≠0 := by omega
  simp only [rows,nz,if_false,List.bind_eq_flatMap,List.mem_flatMap,List.mem_range]
  refine ⟨a 3,?_,a 5,?_,a 7,?_,?_⟩
  · change a 3<min (a 1+a 3+a 5) (a 2+a 3)+1; omega
  · change a 5<min (a 1+a 3+a 5-a 3) (a 4+a 5+a 7)+1; omega
  · change a 7<min (a 4+a 5+a 7-a 5) (a 6+a 7)+1; omega
  · change a∈(if (a 1+a 3+a 5-a 3-a 5)+(a 2+a 3-a 3)+(a 4+a 5+a 7-a 5-a 7)+
        (a 6+a 7-a 7)+a 3+a 5+a 7≤6 then [_] else [])
    rw [if_pos (by omega)]
    apply List.mem_singleton.mpr
    funext i
    fin_cases i <;> dsimp [weights] <;> omega

-- h=0 means no representative deficit. h=1,...,4 locates the one unit.
private def checkRows (x y z w : ℕ) := (List.range 5).all fun h =>
  (rows x y z w).all fun a =>
  (rows (6-x-(if h=1 then 1 else 0)) (4-y-(if h=2 then 1 else 0))
        (6-z-(if h=3 then 1 else 0)) (4-w-(if h=4 then 1 else 0))).all fun b => !fits a b
private def slice (x y : ℕ) := (List.range 5).all fun z =>
  (List.range 3).all fun w => checkRows x y (z+1) (w+1)
set_option maxRecDepth 32000 in
set_option maxHeartbeats 8000000 in
private theorem scan : ∀ i : Fin 5,∀ j : Fin 3,slice (i.val+1) (j.val+1)=true := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel
open scoped Classical
private def dot (a b : Count) := a 0*b 0+a 1*b 1+a 2*b 2+a 3*b 3+a 4*b 4+a 5*b 5+a 6*b 6+a 7*b 7
private theorem dot_eq (a b : Count) : dot a b=∑ i,a i*b i := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,←add_assoc]; rfl
private theorem weight_sum (a : Count) (t : Fin 4) :
    weights a t=∑ i,a i*(if bits i t then 1 else 0) := by
  rw [←dot_eq]
  fin_cases t
  · change a 1+a 3+a 5=a 0*0+a 1*1+a 2*0+a 3*1+a 4*0+a 5*1+a 6*0+a 7*0
    omega
  · change a 2+a 3=a 0*0+a 1*0+a 2*1+a 3*1+a 4*0+a 5*0+a 6*0+a 7*0
    omega
  · change a 4+a 5+a 7=a 0*0+a 1*0+a 2*0+a 3*0+a 4*1+a 5*1+a 6*0+a 7*1
    omega
  · change a 6+a 7=a 0*0+a 1*0+a 2*0+a 3*0+a 4*0+a 5*0+a 6*1+a 7*1
    omega
private def coll (i j : Fin 8) := decide (∃ t : Fin 4,bits i t=true ∧ bits j t=true)
private def forbidden : Fin 8 → Fin 8 → Bool := ![![false,false,false,false,false,false,false,false],![false,true,false,true,false,true,false,false],![false,false,true,true,false,false,false,false],![false,true,true,true,false,true,false,false],![false,false,false,false,true,true,false,true],![false,true,false,true,true,true,false,true],![false,false,false,false,false,false,true,true],![false,false,false,false,true,true,true,true]]
private theorem collisions : ∀ i j : Fin 8, coll i j=forbidden i j := by decide
private theorem holes_sum (a : Count) (i : Fin 8) :
    holes a i=∑ j,a j*(if coll i j then 1 else 0) := by
  rw [←dot_eq]
  simp_rw [collisions]
  fin_cases i
  · change 0=a 0*0+a 1*0+a 2*0+a 3*0+a 4*0+a 5*0+a 6*0+a 7*0
    omega
  · change a 1+a 3+a 5=a 0*0+a 1*1+a 2*0+a 3*1+a 4*0+a 5*1+a 6*0+a 7*0
    omega
  · change a 2+a 3=a 0*0+a 1*0+a 2*1+a 3*1+a 4*0+a 5*0+a 6*0+a 7*0
    omega
  · change a 1+a 2+a 3+a 5=a 0*0+a 1*1+a 2*1+a 3*1+a 4*0+a 5*1+a 6*0+a 7*0
    omega
  · change a 4+a 5+a 7=a 0*0+a 1*0+a 2*0+a 3*0+a 4*1+a 5*1+a 6*0+a 7*1
    omega
  · change a 1+a 3+a 4+a 5+a 7=a 0*0+a 1*1+a 2*0+a 3*1+a 4*1+a 5*1+a 6*0+a 7*1
    omega
  · change a 6+a 7=a 0*0+a 1*0+a 2*0+a 3*0+a 4*0+a 5*0+a 6*1+a 7*1
    omega
  · change a 4+a 5+a 6+a 7=a 0*0+a 1*0+a 2*0+a 3*0+a 4*1+a 5*1+a 6*1+a 7*1
    omega
private theorem fee_sum (a b : Count) : fee a b=∑ i,a i*(holes b i+1-width i) := by
  rw [←dot_eq]
  have s (r n : ℕ) : r+1-(n+1)=r-n := by omega
  change _=a 0*0+a 1*((b 1+b 3+b 5)+1-3)+a 2*((b 2+b 3)+1-3)+a 3*((b 1+b 2+b 3+b 5)+1-4)+a 4*((b 4+b 5+b 7)+1-3)+a 5*((b 1+b 3+b 4+b 5+b 7)+1-4)+a 6*((b 6+b 7)+1-3)+a 7*((b 4+b 5+b 6+b 7)+1-4)
  simp only [Nat.mul_zero,Nat.zero_add,s _ 2,s _ 3]
  rfl

open private mask mask_add neighbor_independent residual_edge_frame Independent from AdjacentNine
open private root_sides from BicliqueRoot
open private TwelveResidual.central_pairs from CubicResidual
open private FullCycle.nonroot_budget from FullCycle
open private ResidualSupports.common_neighbor from Support13
open private SquareHoles.neighbor_size SquareHoles.gaps from SquareHoles
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private noncomputable def counts (tag : V → Fin 8) (S : Finset V) (i : Fin 8) :=
  (S.filter (fun x => tag x=i)).card

omit [Fintype V] in
private theorem sum_types (tag : V → Fin 8) (S : Finset V) (w : Fin 8 → ℕ) :
    (∑ i,counts tag S i*w i)=∑ x∈S,w (tag x) := by
  classical
  calc
    _ = ∑ i : Fin 8,∑ x∈S.filter (fun z => tag z=i), w (tag x) := by
      apply sum_congr rfl
      intro i _
      rw [show (∑ x∈S.filter (fun z => tag z=i),w (tag x))=∑ _x∈S.filter (fun z => tag z=i),w i from
        sum_congr rfl (fun x xm => congrArg w (mem_filter.mp xm).2)]
      simp [counts]
    _ = _ := sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _


private def massBits (k : Fin 8) := ∑ i : Fin 4,if bits k i then 1 else 0
private theorem bitWidth : ∀ k,width k=2+massBits k ∧ massBits k≤2 := by decide
private theorem patterns : ∀ b : Fin 4 → Bool,
    ¬(b 0=true ∧ b 3=true) → ¬(b 1=true ∧ b 2=true) → ¬(b 1=true ∧ b 3=true) →
    ∃ k,∀ i,bits k i=b i := by decide
private noncomputable abbrev image4 (f : Fin 4 → V) := univ.image f
private abbrev PathEdges (f : Fin 4 → V) :=
  G.Adj (f 0) (f 3) ∧ G.Adj (f 1) (f 2) ∧ G.Adj (f 1) (f 3)

private theorem classify (ht : G.CliqueFree 3) (f : Fin 4 → V) (inj : Function.Injective f)
    (edges : PathEdges G f) : ∃ tag : V → Fin 8,
    (∀ x i,bits (tag x) i=true ↔ G.Adj x (f i)) ∧
    ∀ x,(mask G (image4 f) x).card=massBits (tag x) := by
  classical
  let b (x : V) (i : Fin 4) := decide (G.Adj x (f i))
  have avoid (x : V) (i j : Fin 4) (ij : G.Adj (f i) (f j)) : ¬(b x i=true ∧ b x j=true) :=
    fun ⟨l,r⟩ => neighbor_independent G ht x _ _ ((G.mem_neighborFinset _ _).mpr (of_decide_eq_true l))
      ((G.mem_neighborFinset _ _).mpr (of_decide_eq_true r)) ij
  choose tag kind using fun x => patterns (b x) (avoid x 0 3 edges.1)
    (avoid x 1 2 edges.2.1) (avoid x 1 3 edges.2.2)
  refine ⟨tag,fun x i => by rw [kind]; exact decide_eq_true_iff,?_⟩
  intro x
  rw [show mask G (image4 f) x=(image4 f).filter (G.Adj x) by ext; simp [mask,and_comm],card_filter]
  unfold image4
  rw [sum_image (fun _ _ _ _ h => inj h)]
  simp only [massBits,kind,b,decide_eq_true_eq]

private def room : Fin 4 → ℕ := ![6,4,6,4]
private theorem scan_graph (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (pin spare : Fin 4 → V) (inj : Function.Injective pin) (inj' : Function.Injective spare)
    (edges : PathEdges G pin) (more : PathEdges G spare)
    (dis : Disjoint (image4 pin) (image4 spare))
    (cover : image4 pin∪image4 spare=(G.neighborFinset u∪G.neighborFinset v)ᶜ)
    (deg : ∀ i,(mask G (G.neighborFinset u∪G.neighborFinset v)ᶜ (pin i)).card+room i=8)
    (cheap : (∑ z∈image4 pin,(8-G.degree z))≤1) : False := by
  classical
  let U := (G.neighborFinset u).erase v
  let D := (G.neighborFinset v).erase u
  let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
  let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
  let d (x : V) := 8-G.degree x
  change image4 pin∪image4 spare=F at cover
  let J := mask G F
  obtain ⟨tag,marks,mkSize⟩ := classify G sat.prop pin inj edges
  obtain ⟨other,_,spareSize⟩ := classify G sat.prop spare inj' more
  have bound (x : V) : (J x).card≤width (tag x) := by
    have h := mask_add G x (image4 pin) (image4 spare) dis
    rw [cover,mkSize,spareSize] at h
    have a := bitWidth (tag x)
    have b := bitWidth (other x)
    change (J x).card=_ at h
    omega
  obtain ⟨join,sep,uc,dc,_,_⟩ := root_sides G sat.prop uv du dv
  change U∪D=C at join
  change Disjoint U D at sep
  have inF (i : Fin 4) : pin i∈F := cover ▸ mem_union_left _ (mem_image_of_mem pin (mem_univ i))
  let f (X : Finset V) := counts tag X
  have wt (X : Finset V) (i : Fin 4) : weights (f X) i=(mask G X (pin i)).card := by
    rw [weight_sum,sum_types]
    rw [show mask G X (pin i)=X.filter (fun x => G.Adj x (pin i)) by ext x; simp [mask,G.adj_comm,and_comm],card_filter]
    exact sum_congr rfl (fun x _ => if_congr (marks x i) rfl rfl)
  have vol (i : Fin 4) : weights (f U) i+weights (f D) i+d (pin i)=room i := by
    rw [wt,wt]
    have h := (residual_edge_frame G sat.prop order cap uv du dv).2.2.2.1 _ (inF i)
    change (mask G C (pin i)).card+((J (pin i)).card+d (pin i))=8 at h
    rw [←join,mask_add G _ U D sep] at h
    have target := deg i
    change (J (pin i)).card+room i=8 at target
    omega
  have touch (s t : V) (st : G.Adj s t) (x : V) (sx : ¬G.Adj s x) (tx : ¬G.Adj t x) :
      0<(mask G ((G.neighborFinset s).erase t) x).card := by
    obtain ⟨w,sw,xw⟩ := ResidualSupports.common_neighbor G sat (show s≠x from fun eq => tx (eq ▸ st.symm)) sx
    exact card_pos.mpr ⟨w,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xw,
      mem_erase.mpr ⟨fun eq => tx (eq ▸ xw.symm),(G.mem_neighborFinset _ _).mpr sw⟩⟩⟩
  have hit (i : Fin 4) : 0<weights (f U) i ∧ 0<weights (f D) i := by
    have n : ¬G.Adj u (pin i) ∧ ¬G.Adj v (pin i) := by simpa [F] using inF i
    rw [wt,wt]; exact ⟨touch u v uv _ n.1 n.2,touch v u uv.symm _ n.2 n.1⟩

  have v0 := vol 0
  have v1 := vol 1
  have v2 := vol 2
  have v3 := vol 3
  change weights (f U) 0+weights (f D) 0+d (pin 0)=6 at v0
  change weights (f U) 1+weights (f D) 1+d (pin 1)=4 at v1
  change weights (f U) 2+weights (f D) 2+d (pin 2)=6 at v2
  change weights (f U) 3+weights (f D) 3+d (pin 3)=4 at v3
  have h0 := hit 0
  have h1 := hit 1
  have h2 := hit 2
  have h3 := hit 3
  have fees (L R : Finset V) (row : ∀ x∈L,(R\G.neighborFinset x).card+1=(J x).card+d x) :
      fee (f L) (f R)≤∑ x∈L,d x := by
    rw [fee_sum,sum_types]
    apply sum_le_sum
    intro x xm
    have same : holes (f R) (tag x)=(R.filter (fun y => coll (tag x) (tag y))).card := by
      rw [holes_sum,sum_types,card_filter]
    have subset : R.filter (fun y => coll (tag x) (tag y))⊆R\G.neighborFinset x := by
      intro y ym
      obtain ⟨yr,shared⟩ := mem_filter.mp ym
      obtain ⟨i,xi,yi⟩ := of_decide_eq_true shared
      exact mem_sdiff.mpr ⟨yr,fun xy => neighbor_independent G sat.prop (pin i) x y ((G.mem_neighborFinset _ _).mpr ((marks x i).mp xi).symm) ((G.mem_neighborFinset _ _).mpr ((marks y i).mp yi).symm) ((G.mem_neighborFinset _ _).mp xy)⟩
    have small := card_le_card subset
    have h := row x xm
    have w := bound x
    rw [same]
    omega
  obtain ⟨ur,dr⟩ := TwelveResidual.central_pairs G sat cap uv du dv
  have fU := fees U D ur
  have fD := fees D U dr

  have apart : Disjoint C (image4 pin) := Finset.disjoint_left.mpr (by
    intro x xm hit
    have xf : x∈F := cover ▸ mem_union_left (image4 spare) hit
    exact (mem_compl.mp xf) (mem_sdiff.mp xm).1)
  have inK : Disjoint ({u,v}:Finset V) (C∪image4 pin) := by
    apply Finset.disjoint_left.mpr
    intro x xm both
    rcases mem_union.mp both with c|s
    · exact (mem_sdiff.mp c).2 xm
    · have off : x∈F := cover ▸ mem_union_left _ s
      have n : ¬G.Adj u x ∧ ¬G.Adj v x := by simpa [F] using off
      simp only [mem_insert,mem_singleton] at xm
      rcases xm with rfl|rfl
      · exact n.2 uv.symm
      · exact n.1 uv
  have total := FullCycle.nonroot_budget G order mass cap uv du dv _ inK
  change (∑ z∈C∪image4 pin,d z)≤2 at total
  rw [sum_union apart,←join,sum_union sep] at total
  have tally : (∑ z∈image4 pin,d z)=d (pin 0)+d (pin 1)+d (pin 2)+d (pin 3) := by
    unfold image4
    rw [sum_image (fun _ _ _ _ e => inj e)]
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,←add_assoc]; rfl
  change (∑ z∈image4 pin,d z)≤1 at cheap
  rw [tally] at cheap total
  have gen (X : Finset V) (sz : X.card=6) (pos : ∀ i,0<weights (f X) i) :=
    inRows (f X) (by simpa [f,sz] using sum_types tag X (fun _ => 1)) pos
  have left := gen U uc (fun i => (hit i).1)
  have right := gen D dc (fun i => (hit i).2)
  have yes : fits (f U) (f D)=true := by
    unfold fits
    apply decide_eq_true
    omega
  let i : Fin 5 := ⟨weights (f U) 0-1,by omega⟩
  let j : Fin 3 := ⟨weights (f U) 1-1,by omega⟩
  have ix : i.val+1=weights (f U) 0 := by dsimp [i]; omega
  have jx : j.val+1=weights (f U) 1 := by dsimp [j]; omega
  have all := scan i j
  rw [ix,jx] at all
  have sliceZ := List.all_eq_true.mp all (weights (f U) 2-1) (List.mem_range.mpr (by omega))
  have sliceW := List.all_eq_true.mp sliceZ (weights (f U) 3-1) (List.mem_range.mpr (by omega))
  rw [show weights (f U) 2-1+1=weights (f U) 2 by omega,
    show weights (f U) 3-1+1=weights (f U) 3 by omega] at sliceW
  have chooseD : ∃ h : ℕ,h<5 ∧
      (if h=1 then 1 else 0)=d (pin 0) ∧ (if h=2 then 1 else 0)=d (pin 1) ∧
      (if h=3 then 1 else 0)=d (pin 2) ∧ (if h=4 then 1 else 0)=d (pin 3) := by
    by_cases a : d (pin 0)=1
    · exact ⟨1,by decide,by change 1=d (pin 0); omega,by change 0=d (pin 1); omega,by change 0=d (pin 2); omega,by change 0=d (pin 3); omega⟩
    by_cases b : d (pin 1)=1
    · exact ⟨2,by decide,by change 0=d (pin 0); omega,by change 1=d (pin 1); omega,by change 0=d (pin 2); omega,by change 0=d (pin 3); omega⟩
    by_cases c : d (pin 2)=1
    · exact ⟨3,by decide,by change 0=d (pin 0); omega,by change 0=d (pin 1); omega,by change 1=d (pin 2); omega,by change 0=d (pin 3); omega⟩
    by_cases e : d (pin 3)=1
    · exact ⟨4,by decide,by change 0=d (pin 0); omega,by change 0=d (pin 1); omega,by change 0=d (pin 2); omega,by change 1=d (pin 3); omega⟩
    exact ⟨0,by decide,by change 0=d (pin 0); omega,by change 0=d (pin 1); omega,by change 0=d (pin 2); omega,by change 0=d (pin 3); omega⟩
  obtain ⟨h,le,a,b,c,e⟩ := chooseD
  have onLeft := List.all_eq_true.mp sliceW h (List.mem_range.mpr le)
  have onRight := List.all_eq_true.mp onLeft (f U) left
  have rn (X L R d : ℕ) (eq : L+R+d=X) : X-L-d=R := by omega
  simp only [a,b,c,e,rn _ _ _ _ v0,rn _ _ _ _ v1,rn _ _ _ _ v2,rn _ _ _ _ v3] at onRight
  have impossible := List.all_eq_true.mp onRight (f D) right
  simp [yes] at impossible

/-- A bipartite twelve-edge residual always extends to a seventeen-edge
deletion bound for the whole graph (the conclusion counts ordered arcs). -/
theorem adjacent_sevens_twelve_bipartite_cut_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=12 →
    ∀ P Q : Finset V,P∪Q=F → Disjoint P Q → (∀ i∈P,∀ j∈P,¬G.Adj i j) →
      (∀ i∈Q,∀ j∈Q,¬G.Adj i j) → ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro F size P Q join sep ip iq
  by_contra bad
  obtain ⟨pc,qc,A,ap,B,bq,ac,bc,holes⟩ :=
    SquareHoles.adjacent_sevens_twelve_bipartite_square_86 G sat order mass cap uv du dv bad size P Q join sep ip iq
  let part : Fin 4 → Finset V := ![A,P\A,B,Q\B]
  have miss (x : V) (xm : x∈P) (y : V) (ym : y∈Q) : ¬G.Adj x y ↔ x∈A ∧ y∈B := by
    have eq := Finset.ext_iff.mp holes (x,y)
    simpa [xm,ym] using eq
  have miss' (x : V) (xm : x∈Q) (y : V) (ym : y∈P) : ¬G.Adj x y ↔ x∈B ∧ y∈A := by
    rw [G.adj_comm,and_comm]
    exact miss y ym x xm
  have parts (i : Fin 4) : (part i).card=2 := by
    fin_cases i
    · exact ac
    · exact (card_sdiff_of_subset ap).trans (by rw [pc,ac])
    · exact bc
    · exact (card_sdiff_of_subset bq).trans (by rw [qc,bc])
  have within (x : V) : x∈F ↔ ∃ i,x∈part i := by
    rw [←join,mem_union]
    constructor
    · rintro (p|q)
      · by_cases a : x∈A
        · exact ⟨0,a⟩
        · exact ⟨1,mem_sdiff.mpr ⟨p,a⟩⟩
      · by_cases b : x∈B
        · exact ⟨2,b⟩
        · exact ⟨3,mem_sdiff.mpr ⟨q,b⟩⟩
    · rintro ⟨i,m⟩
      fin_cases i
      · exact Or.inl (ap m)
      · exact Or.inl (mem_sdiff.mp m).1
      · exact Or.inr (bq m)
      · exact Or.inr (mem_sdiff.mp m).1
  have unique {x : V} (i j : Fin 4) (im : x∈part i) (jm : x∈part j) : i=j := by
    have ax : x∈A → x∈P := fun m => ap m
    have bx : x∈B → x∈Q := fun m => bq m
    have dis : x∈P → x∈Q → False := fun m n => Finset.disjoint_left.mp sep m n
    fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (dis (ax im) (bx jm)) |
      exact False.elim (dis (ax jm) (bx im)) |
      (dsimp [part] at im jm; try simp only [mem_sdiff] at im jm; tauto)
  choose f g ne pair using fun i => card_eq_two.mp (parts i)
  have fm (i) : f i∈part i := (pair i).symm ▸ mem_insert_self ..
  have gm (i) : g i∈part i := (pair i).symm ▸ (show g i∈({f i,g i}:Finset V) by simp)
  have injective (r : Fin 4 → V) (m : ∀ i,r i∈part i) : Function.Injective r :=
    fun {i j} e => unique i j (m i) (e.symm ▸ m j)
  have dis : Disjoint (image4 f) (image4 g) := Finset.disjoint_left.mpr (by
    intro x l r
    obtain ⟨i,_,rfl⟩ := mem_image.mp l
    obtain ⟨j,_,e⟩ := mem_image.mp r
    have eq := unique i j (fm i) (e ▸ gm j)
    exact ne i (eq ▸ e.symm))
  have split : image4 f∪image4 g=F := by
    ext x
    rw [within,mem_union]
    constructor
    · rintro (l|r)
      · obtain ⟨i,_,rfl⟩ := mem_image.mp l; exact ⟨i,fm i⟩
      · obtain ⟨i,_,rfl⟩ := mem_image.mp r; exact ⟨i,gm i⟩
    · rintro ⟨i,m⟩
      rw [pair,mem_insert,mem_singleton] at m
      rcases m with e|e
      · exact Or.inl (mem_image.mpr ⟨i,mem_univ _,e.symm⟩)
      · exact Or.inr (mem_image.mpr ⟨i,mem_univ _,e.symm⟩)
  have edges (r : Fin 4 → V) (m : ∀ i,r i∈part i) : PathEdges G r := by
    have b := mem_sdiff.mp (show r 1∈P\A from m 1)
    have e := mem_sdiff.mp (show r 3∈Q\B from m 3)
    exact ⟨by by_contra h; exact e.2 ((miss _ (ap (m 0)) _ e.1).mp h).2,
      by by_contra h; exact b.2 ((miss _ b.1 _ (bq (m 2))).mp h).1,
      by by_contra h; exact b.2 ((miss _ b.1 _ e.1).mp h).1⟩
  have degSide (S T L M : Finset V) (cover : S∪T=F) (away : Disjoint S T)
      (free : Independent G S) (tc : T.card=4) (sub : M⊆T) (mc : M.card=2)
      (missing : ∀ i∈S,∀ j∈T,¬G.Adj i j ↔ i∈L ∧ j∈M) (x : V) (xm : x∈S) :
      (mask G F x).card+(if x∈L then 6 else 4)=8 := by
    have tally := SquareHoles.neighbor_size G S T F cover away free xm
    have eq : SquareHoles.gaps G T x=if x∈L then M else ∅ := by
      ext j
      by_cases t : j∈T
      · by_cases h : x∈L <;> simp [SquareHoles.gaps,t,h,missing x xm j t]
      · have jm : j∉M := fun m => t (sub m)
        by_cases h : x∈L <;> simp [SquareHoles.gaps,t,h,jm]
    rw [eq,tc] at tally
    by_cases h : x∈L <;> simp [h,mc] at tally ⊢ <;> omega
  have deg (r : Fin 4 → V) (m : ∀ i,r i∈part i) (i : Fin 4) :
      (mask G F (r i)).card+room i=8 := by
    have l := degSide P Q A B join sep ip qc bq bc miss
    have h := degSide Q P B A ((union_comm ..).trans join) sep.symm iq pc ap ac miss'
    fin_cases i
    · change (mask G F (r 0)).card+6=8
      simpa only [if_pos (show r 0∈A from m 0)] using l _ (ap (m 0))
    · change (mask G F (r 1)).card+4=8
      have x := mem_sdiff.mp (show r 1∈P\A from m 1)
      simpa only [if_neg x.2] using l _ x.1
    · change (mask G F (r 2)).card+6=8
      simpa only [if_pos (show r 2∈B from m 2)] using h _ (bq (m 2))
    · change (mask G F (r 3)).card+4=8
      have x := mem_sdiff.mp (show r 3∈Q\B from m 3)
      simpa only [if_neg x.2] using h _ x.1
  have away : Disjoint ({u,v}:Finset V) F := Finset.disjoint_left.mpr (by
    intro x xm xf
    have n : ¬G.Adj u x ∧ ¬G.Adj v x := by simpa [F] using xf
    simp only [mem_insert,mem_singleton] at xm
    rcases xm with rfl|rfl
    · exact n.2 uv.symm
    · exact n.1 uv)
  have budget := FullCycle.nonroot_budget G order mass cap uv du dv F away
  rw [←split,sum_union dis] at budget
  by_cases cheap : (∑ z∈image4 f,(8-G.degree z))≤1
  · exact scan_graph G sat order mass cap uv du dv f g (injective f fm) (injective g gm)
      (edges f fm) (edges g gm) dis split (deg f fm) cheap
  · exact scan_graph G sat order mass cap uv du dv g f (injective g gm) (injective f fm)
      (edges g gm) (edges f fm) dis.symm ((union_comm ..).trans split) (deg g gm) (by omega)

#print axioms adjacent_sevens_twelve_bipartite_cut_86

open private PentagonTwelve.rectangle_numbering from PentagonTwelve

/-- In the twelve-edge counterexample branch, deleting one residual vertex
exposes a three-by-four bipartite graph. Its neighbors on at least one
side form a singleton, and the forced missing rectangle has one extra gap. -/
theorem adjacent_sevens_twelve_remaining_fringe_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=12 →
    ∃ z∈F,∃ P Q : Finset V,P∪Q=F.erase z ∧ Disjoint P Q ∧ P.card=3 ∧ Q.card=4 ∧
      (∀ i∈P,∀ j∈P,¬G.Adj i j) ∧ (∀ i∈Q,∀ j∈Q,¬G.Adj i j) ∧
      let A := G.neighborFinset z∩P
      let B := G.neighborFinset z∩Q
      let H := (P ×ˢ Q).filter fun ij => ¬G.Adj ij.1 ij.2
      A ×ˢ B⊆H ∧ 0<A.card ∧ A.card<3 ∧ 0<B.card ∧ B.card<4 ∧
        (A.card=1 ∨ B.card=1) ∧ (H \ (A ×ˢ B)).card=1 := by
  classical
  intro F size
  rcases TwelveResidual.adjacent_sevens_twelve_shapes_86 G sat order mass cap uv du dv size with
    ⟨P,Q,j,d,ip,iq⟩ | ⟨z,zf,P,Q,j,d,pc,qc,ip,iq,rect,shape⟩
  · exact False.elim (bad (adjacent_sevens_twelve_bipartite_cut_86 G sat order mass cap uv du dv size P Q j d ip iq))
  rcases shape with remaining|⟨a,b,exactH⟩
  · exact ⟨z,zf,P,Q,j,d,pc,qc,ip,iq,rect,remaining⟩
  · exact False.elim (PentagonTwelve.adjacent_sevens_no_pentagon_12212_86 G sat order mass cap uv du dv size
      (PentagonTwelve.rectangle_numbering G F zf P Q j d pc qc ip iq a b exactH sat.prop))

#print axioms adjacent_sevens_twelve_remaining_fringe_86

end SquareCut
end Erdos23AdjacentNine
