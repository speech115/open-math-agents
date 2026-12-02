import SquareThree

/-! Two isolated common nonneighbours at deficit two. If both isolates
are deficient, the two orientations of the remaining square have equal
cost. The missing-pair budget rules out every balanced profile. In
a surviving counterexample one isolate has four neighbours on each
root side. Maximality and the external deficit budget force both
isolates to have identical neighbourhoods. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SquareTwo
open private mask mask_add mask_disjoint Independent neighbor_independent internal_sum FiveHighParts.induced_volume from AdjacentNine
open private neighborhood_antichain from BicliqueIsolates
open private SixCycleCut.nonedge_common from SixCycleCut
open private ComponentCut.orientation_lower from ComponentCut
open private SquareThree.alpha SquareThree.add_isolates from SquareThree
open private FourBlocks.frame FourBlocks.row_size FourBlocks.vertex from FourBlocks
open private DenseThirteen.holes from Thirteen
open private IsolateBoxes.triple IsolateBoxes.overlap IsolateBoxes.width from IsolateBoxes
open private HubStar.touches HubStar.root_sizes from HubStar
open private Broom.pieces from Broom
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private def area (a : ℕ) := a*(6-a)
private def room (a b : ℕ) := 5≤a+b ∧ a+b≤7
private def fit (a b c : ℕ) := area a+area b+area c≤20+min a b*min (6-a) (6-b)

-- a,b are the first-side counts at opposite corners and c,d at the
-- other two. Each corner has six neighbours outside the residual.
private theorem audit : ∀ a b c d : Fin 7,a.val+b.val=c.val+d.val →
    room a c → room a d → room b c → room b d →
    fit a b c → fit a b d → fit c d a → fit c d b →
    a.val=3 ∧ b.val=3 ∧ c.val=3 ∧ d.val=3 := by
  unfold room fit area
  decide +kernel

private theorem cheap (ht : G.CliqueFree 3) {u v : V} (uv : G.Adj u v)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (P Q I : Finset V) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let R := (A∪B)ᶜ
    P∪Q∪I=R → Disjoint P Q → Disjoint (P∪Q) I → Independent G P → Independent G Q →
    (∀ i∈I,∀ x∈R,¬G.Adj i x) →
    18≤(∑ x∈P,(mask G A x).card)+(∑ x∈Q,(mask G B x).card)+
      ∑ x∈I,min (mask G A x).card (mask G B x).card := by
  classical
  intro A B R cover pq sep ip iq iso
  let a (x : V) := (mask G A x).card
  let b (x : V) := (mask G B x).card
  let g (x : V) := if x∈I then decide (a x≤b x) else decide (x∈P)
  have gp (x) (m : x∈P) : g x=true := by
    have n : x∉I := Finset.disjoint_left.mp sep (mem_union_left Q m)
    simp [g,m,n]
  have gq (x) (m : x∈Q) : g x=false := by
    have n : x∉I := Finset.disjoint_left.mp sep (mem_union_right P m)
    have np : x∉P := fun h => Finset.disjoint_left.mp pq h m
    simp [g,n,np]
  have ok (x) (xm : x∈R) (y) (ym : y∈R) (xy : G.Adj x y) : g x≠g y := by
    have split (r) (rm : r∈R) (nr : r∉I) := mem_union.mp ((mem_union.mp (cover.symm ▸ rm)).resolve_right nr)
    rcases split x xm (fun m => iso x m y ym xy) with xp|xq <;>
      rcases split y ym (fun m => iso y m x xm xy.symm) with yp|yq
    · exact (ip x xp y yp xy).elim
    · simp [gp x xp,gq y yq]
    · simp [gq x xq,gp y yp]
    · exact (iq x xq y yq xy).elim
  let price (x : V) := if g x then a x else b x
  have h := ComponentCut.orientation_lower G ht uv bad g ok
  change 18≤∑ x∈R,price x at h
  rw [←cover,sum_union sep,sum_union pq] at h
  have hI (x) (m : x∈I) : price x=min (a x) (b x) := by
    by_cases c : a x≤b x <;> simp [price,g,m,c,Nat.min_def]
  rw [sum_congr rfl (fun x xm => show price x=a x by simp [price,gp x xm]),
    sum_congr rfl (fun x xm => show price x=b x by simp [price,gq x xm]),sum_congr rfl hI] at h
  exact h

private theorem uniform (ht : G.CliqueFree 3) (A B : Finset V) :
    let a (x : V) := (mask G A x).card
    let b (x : V) := (mask G B x).card
    (DenseThirteen.holes G A B).card≤20 →
    ∀ p q r s : V, G.Adj p r → G.Adj p s → G.Adj q r → G.Adj q s →
    (∀ x∈({p,q,r,s}:Finset V), a x+b x=6) →
    (∀ x∈({p,q}:Finset V),∀ y∈({r,s}:Finset V), a x+a y≤7 ∧ b x+b y≤7) →
    a p+a q=a r+a s → a p=3 ∧ a r=3 := by
  classical
  intro a b budget p q r s pr ps qr qs full space equal
  let C : Finset V := {p,q,r,s}
  have f (x) (m : x∈C) : b x=6-a x := by have := full x m; omega
  let fin (x) (m : x∈C) : Fin 7 := ⟨a x,by have := full x m; omega⟩
  have bound (x y z : V) (xm : x∈C) (ym : y∈C) (zm : z∈C) (zx : G.Adj z x) (zy : G.Adj z y) : fit (a x) (a y) (a z) := by
    have e := IsolateBoxes.triple G ht A B z x y
    have zero (S : Finset V) (t) (zt : G.Adj z t) : IsolateBoxes.overlap (mask G S z) (mask G S t)=0 :=
      congrArg card (disjoint_iff_inter_eq_empty.mp (mask_disjoint G ht S zt))
    have ne : ¬G.Adj x y := neighbor_independent G ht z x y ((G.mem_neighborFinset _ _).mpr zx) ((G.mem_neighborFinset _ _).mpr zy)
    simp only [zero A x zx,zero A y zy,Nat.zero_mul,Nat.add_zero,if_neg ne,IsolateBoxes.width] at e
    change a z*b z+a x*b x+a y*b y≤(DenseThirteen.holes G A B).card+min (a x) (a y)*min (b x) (b y) at e
    rw [f x xm,f y ym,f z zm] at e
    unfold fit area; omega
  have pm : p∈C := by simp [C]
  have qm : q∈C := by simp [C]
  have rm : r∈C := by simp [C]
  have sm : s∈C := by simp [C]
  have sp (x) (xm : x∈({p,q}:Finset V)) (y) (ym : y∈({r,s}:Finset V)) : room (a x) (a y) := by
    have xc : x∈C := (insert_subset pm (singleton_subset_iff.mpr qm)) xm
    have yc : y∈C := (insert_subset rm (singleton_subset_iff.mpr sm)) ym
    obtain ⟨ha,hb⟩ := space x xm y ym
    have fx := full x xc; have fy := full y yc
    unfold room; omega
  have h := audit (fin p pm) (fin q qm) (fin r rm) (fin s sm) equal
    (sp p (by simp) r (by simp)) (sp p (by simp) s (by simp))
    (sp q (by simp) r (by simp)) (sp q (by simp) s (by simp))
    (bound p q r pm qm rm pr.symm qr.symm) (bound p q s pm qm sm ps.symm qs.symm)
    (bound r s p rm sm pm pr ps) (bound r s q rm sm qm qr qs)
  exact ⟨h.1,h.2.2.1⟩

-- An isolate of degree seven contributes twelve missing pairs in its
-- three-by-four rectangle. Its overlap with two separated three-by-three
-- rectangles is at most nine: use the shorter coordinate of the isolate.
private theorem uniform_edge (ht : G.CliqueFree 3) (A B : Finset V) (z p r : V) (pr : G.Adj p r) :
    let a (x : V) := (mask G A x).card
    let b (x : V) := (mask G B x).card
    (DenseThirteen.holes G A B).card≤20 → a p=3 → b p=3 → a r=3 → b r=3 →
    (a z=3 ∧ b z=4) ∨ (a z=4 ∧ b z=3) → False := by
  intro a b budget ap bp ar br sizes
  let h (S : Finset V) (x : V) := (mask G S x∩mask G S z).card
  have left := Broom.pieces (J:=mask G A z) (mask_disjoint G ht A pr)
  have right := Broom.pieces (J:=mask G B z) (mask_disjoint G ht B pr)
  change h A p+h A r≤a z at left
  change h B p+h B r≤b z at right
  have over (S : Finset V) (x : V) : h S x≤(mask G S x).card := card_le_card inter_subset_left
  have a1 : h A p≤3 := (over A p).trans ap.le
  have a2 : h A r≤3 := (over A r).trans ar.le
  have b1 : h B p≤3 := (over B p).trans bp.le
  have b2 : h B r≤3 := (over B r).trans br.le
  have vol := IsolateBoxes.triple G ht A B z p r
  simp only [if_pos pr,Nat.add_zero,IsolateBoxes.overlap,inter_comm (mask G A z),inter_comm (mask G B z)] at vol
  change a z*b z+a p*b p+a r*b r≤(DenseThirteen.holes G A B).card+h A p*h B p+h A r*h B r at vol
  have low : h A p*h B p+h A r*h B r≤9 := by
    rcases sizes with sz|sz
    · have t := Nat.add_le_add (Nat.mul_le_mul_left (h A p) b1) (Nat.mul_le_mul_left (h A r) b2)
      rw [←Nat.add_mul] at t
      have l := left.trans sz.1.le; omega
    · have t := Nat.add_le_add (Nat.mul_le_mul_right (h B p) a1) (Nat.mul_le_mul_right (h B r) a2)
      rw [←Nat.mul_add] at t
      have l := right.trans sz.2.le; omega
  rw [ap,bp,ar,br] at vol
  rcases sizes with ⟨az,bz⟩|⟨az,bz⟩ <;> rw [az,bz] at vol <;> omega

private theorem sides_at_two (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let R := (A∪B)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=4 → (∑ x∈R,(8-G.degree x))=2 →
    ∀ t∈R,(8-G.degree t)+2*max (mask G A t).card (mask G B t).card≤10 := by
  intro A B R six four two t tm
  obtain ⟨g,proper⟩ := (FiveFringe.sparse_bipartite_necessary G sat order mass.ge cap uv six bad).2
  have h := fun k => bad (SixSeven.six_vertex_attachment_cut G sat.prop cap uv six t tm
    ⟨g,fun x xm y ym e => proper x (mem_erase.mp xm).2 y (mem_erase.mp ym).2 e⟩ k)
  change ¬21≤2*(G.induce (R:Set V)).edgeFinset.card+(∑ x∈R,(8-G.degree x))+(8-G.degree t)+
    2*max (mask G A t).card (mask G B t).card at h
  rw [four,two] at h; omega

/-- At residual deficit two, if both isolated common nonneighbours have
degree below eight, the whole graph admits a cut losing at most 17 edges. -/
theorem deficient_pair_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=4 → (∑ x∈R,(8-G.degree x))=2 →
    ∀ z∈R,∀ w∈R,z≠w → G.neighborFinset z∩R=∅ → G.neighborFinset w∩R=∅ →
    G.degree z<8 → G.degree w<8 → ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro R six four two z zr w wr zw iz iw dz dw
  by_contra bad
  let A := G.neighborFinset u
  let B := G.neighborFinset v
  let a (x : V) := (mask G A x).card
  let b (x : V) := (mask G B x).card
  let k (x : V) := (mask G R x).card
  let d (x : V) := 8-G.degree x
  let I : Finset V := {z,w}
  let C := R\I
  have ir : I⊆R := insert_subset zr (singleton_subset_iff.mpr wr)
  have isc : I.card=2 := card_pair zw
  have cs : C.card=4 := by rw [show C=R\I from rfl,card_sdiff_of_subset ir,six,isc]
  have cr : C⊆R := sdiff_subset
  have sep : Disjoint C I := sdiff_disjoint
  have parts : C∪I=R := sdiff_union_of_subset ir
  have isin (t) (tm : t∈I) : G.neighborFinset t∩R=∅ := by
    rcases mem_insert.mp tm with rfl|e
    · exact iz
    · exact mem_singleton.mp e ▸ iw
  have off (t) (tm : t∈I) (x) (xm : x∈R) : ¬G.Adj t x := fun e => notMem_empty x
    (isin t tm ▸ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,xm⟩ : x∈G.neighborFinset t∩R))
  have ki (x) (xm : x∈R) : Disjoint I (mask G R x) := Finset.disjoint_left.mpr fun t tm tk =>
    off t tm x xm ((G.mem_neighborFinset _ _).mp (mem_inter.mp tk).1).symm
  have small := SquareThree.alpha G sat order mass cap uv bad six four
  have bounds (x) (xm : x∈R) : k x≤2 := by
    have h := SquareThree.add_isolates G R _ I small inter_subset_right ir (fun i im j jm =>
      neighbor_independent G sat.prop x i j (mem_inter.mp im).1 (mem_inter.mp jm).1) (ki x xm) off
    rw [isc] at h; change 2+k x≤4 at h; omega
  have regular (x) (xm : x∈C) : k x=2 := by
    have vol : (∑ r∈R,k r)=2*_ := FiveHighParts.induced_volume G R
    rw [←parts,sum_union sep,show (∑ r∈I,k r)=k z+k w from sum_pair zw,
      show k z=0 from congrArg card iz,show k w=0 from congrArg card iw] at vol
    rw [parts,four] at vol
    have h := bounds x (cr xm)
    by_contra ne
    have lt := sum_lt_sum (s:=C) (f:=k) (g:=fun _ => 2) (fun r rm => bounds r (cr rm)) ⟨x,xm,by omega⟩
    rw [sum_const,cs,Nat.nsmul_eq_mul] at lt; omega
  have turn := sum_sdiff (f:=d) ir
  change (∑ r∈C,d r)+(∑ r∈I,d r)=∑ r∈R,d r at turn
  rw [show (∑ r∈I,d r)=d z+d w from sum_pair zw,show (∑ r∈R,d r)=2 from two] at turn
  have d1 : d z=1 ∧ d w=1 := by dsimp only [d] at turn ⊢; omega
  obtain ⟨holes,rows⟩ := FourBlocks.frame G sat order mass.ge cap uv six four bad
  change (DenseThirteen.holes G A B).card+(∑ r∈R,(8-G.degree r))≤22 at holes
  rw [two] at holes
  have h20 : (DenseThirteen.holes G A B).card≤20 := by omega
  have sz (x) (xm : x∈R) : a x+b x+d x+k x=8 := FourBlocks.row_size (rows x xm)
  have full (x) (xm : x∈C) : a x+b x=6 := by
    have h := single_le_sum (s:=C) (f:=d) (fun _ _ => Nat.zero_le _) xm
    have eq := sz x (cr xm); rw [regular x xm] at eq; omega
  have isoSz (x) (xm : x∈I) : (a x=3 ∧ b x=4) ∨ (a x=4 ∧ b x=3) := by
    have hi := sides_at_two G sat order mass cap uv bad six four two x (ir xm)
    change d x+2*max (a x) (b x)≤10 at hi
    have eq := sz x (ir xm)
    have one : d x=1 := by rcases mem_insert.mp xm with rfl|e; exact d1.1; exact mem_singleton.mp e ▸ d1.2
    rw [show k x=0 from congrArg card (isin x xm)] at eq
    have := Nat.le_max_left (a x) (b x); have := Nat.le_max_right (a x) (b x)
    omega
  obtain ⟨o,om⟩ := card_pos.mp (show 0<C.card by omega)
  let P := mask G R o
  let Q := C\P
  have pc : P.card=2 := regular o om
  have inC (x) (xm : x∈R) : mask G R x⊆C := fun y ym =>
    mem_sdiff.mpr ⟨(mem_inter.mp ym).2,fun yi => Finset.disjoint_left.mp (ki x xm) yi ym⟩
  have pcsub : P⊆C := inC o (cr om)
  have qcsub : Q⊆C := sdiff_subset
  have qc : Q.card=2 := by rw [show Q=C\P from rfl,card_sdiff_of_subset pcsub,cs,pc]
  have pq : Disjoint P Q := disjoint_sdiff
  have allC : P∪Q=C := union_sdiff_of_subset pcsub
  have ip : Independent G P := fun x xm y ym => neighbor_independent G sat.prop o x y (mem_inter.mp xm).1 (mem_inter.mp ym).1
  have cross (x) (xp : x∈P) (y) (yq : y∈Q) : G.Adj x y := by
    have sub : mask G R x⊆Q := fun t tm => mem_sdiff.mpr ⟨inC x (cr (pcsub xp)) tm,fun tp =>
      ip x xp t tp ((G.mem_neighborFinset _ _).mp (mem_inter.mp tm).1)⟩
    have eq := eq_of_subset_of_card_le sub (by change Q.card≤k x; rw [qc,regular x (pcsub xp)])
    exact (G.mem_neighborFinset _ _).mp (mem_inter.mp (eq.symm ▸ yq : y∈mask G R x)).1
  obtain ⟨p,q,neP,eP⟩ := card_eq_two.mp pc
  obtain ⟨r,s,neQ,eQ⟩ := card_eq_two.mp qc
  have pm : p∈P := by simp [eP]
  have qm : q∈P := by simp [eP]
  have rm : r∈Q := by simp [eQ]
  have sm : s∈Q := by simp [eQ]
  have iq : Independent G Q := fun x xm y ym => neighbor_independent G sat.prop p x y
    ((G.mem_neighborFinset _ _).mpr (cross p pm x xm)) ((G.mem_neighborFinset _ _).mpr (cross p pm y ym))
  have costs (U T : Finset V) (cover : U∪T=C) (dis : Disjoint U T) (iu : Independent G U) (it : Independent G T) :
      12≤(∑ x∈U,a x)+(∑ x∈T,b x) := by
    have low := cheap G sat.prop uv bad U T I (cover ▸ parts) (dis) (cover ▸ sep) iu it off
    change 18≤(∑ x∈U,a x)+(∑ x∈T,b x)+∑ x∈I,min (a x) (b x) at low
    have eq (x) (xm : x∈I) : min (a x) (b x)=3 := by rcases isoSz x xm with h|h <;> omega
    rw [sum_congr rfl eq,sum_const,isc,Nat.nsmul_eq_mul] at low; omega
  have h1 := costs P Q allC pq ip iq
  have h2 := costs Q P ((union_comm Q P).trans allC) pq.symm iq ip
  rw [eP,eQ,sum_pair neP,sum_pair neQ] at h1 h2
  have equal : a p+a q=a r+a s := by
    have := full p (pcsub pm); have := full q (pcsub qm)
    have := full r (qcsub rm); have := full s (qcsub sm); omega
  have side (X : Finset V) (t x y : V) (tm : t∈X) (Xc : X.card≤8)
      (xt : ¬G.Adj x t) (yt : ¬G.Adj y t) (xy : G.Adj x y) : (mask G X x).card+(mask G X y).card≤7 := by
    have avoid (i) (n : ¬G.Adj i t) : mask G X i⊆X.erase t := fun j jm =>
      mem_erase.mpr ⟨fun eq => n (eq ▸ (G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1),(mem_inter.mp jm).2⟩
    have h := card_le_card (union_subset (avoid x xt) (avoid y yt))
    rw [card_union_of_disjoint (mask_disjoint G sat.prop X xy),card_erase_of_mem tm] at h; omega
  have away (x) (xm : x∈C) : ¬G.Adj x u ∧ ¬G.Adj x v := by
    simpa [R,G.adj_comm u x,G.adj_comm v x] using cr xm
  have space (x) (xp : x∈P) (y) (yq : y∈Q) : a x+a y≤7 ∧ b x+b y≤7 := by
    have l := away x (pcsub xp)
    have h := away y (qcsub yq)
    exact ⟨side A v x y ((G.mem_neighborFinset _ _).mpr uv) (by simpa [A] using cap u) l.2 h.2 (cross x xp y yq),
      side B u x y ((G.mem_neighborFinset _ _).mpr uv.symm) (by simpa [B] using cap v) l.1 h.1 (cross x xp y yq)⟩
  have fourC : ({p,q,r,s}:Finset V)⊆C := insert_subset (pcsub pm) (insert_subset (pcsub qm)
    (insert_subset (qcsub rm) (singleton_subset_iff.mpr (qcsub sm))))
  obtain ⟨ap,ar⟩ := uniform G sat.prop A B h20 p q r s (cross p pm r rm) (cross p pm s sm)
    (cross q qm r rm) (cross q qm s sm) (fun x xm => full x (fourC xm)) (eP ▸ eQ ▸ space) equal
  have fp := full p (pcsub pm); have fr := full r (qcsub rm)
  change a p=3 at ap; change a r=3 at ar
  exact uniform_edge G sat.prop A B z p r (cross p pm r rm) h20 ap (by change b p=3; omega)
    ar (by change b r=3; omega) (isoSz z (mem_insert_self _ _))

#print axioms deficient_pair_cut

private theorem confined (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    {u v z : V} (uv : G.Adj u v) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let W := A∪B
    let R := Wᶜ
    G.neighborFinset z∩R=∅ →
    (∀ x∈mask G A z,B\G.neighborFinset x=mask G B z) →
    (∀ x∈mask G B z,A\G.neighborFinset x=mask G A z) →
    ∀ r∈R,mask G W r⊆G.neighborFinset z := by
  classical
  intro A B W R iso fromA fromB r rm
  by_cases eq : r=z
  · subst r; exact inter_subset_left
  have no : ¬G.Adj r z := fun e => notMem_empty r (iso ▸ (mem_inter.mpr
    ⟨(G.mem_neighborFinset _ _).mpr e.symm,rm⟩ : r∈G.neighborFinset z∩R))
  obtain ⟨t,rt,zt⟩ := SixCycleCut.nonedge_common G sat eq no
  have tw : t∈W := by
    by_contra h
    exact notMem_empty t (iso ▸ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr zt,mem_compl.mpr h⟩ : t∈G.neighborFinset z∩R))
  have close (S T : Finset V) (cl : ∀ x∈mask G S z,T\G.neighborFinset x=mask G T z)
      (meet : (mask G S r∩mask G S z).Nonempty) : mask G T r⊆mask G T z := by
    obtain ⟨x,xm⟩ := meet
    intro j jm
    rw [←cl x (mem_inter.mp xm).2]
    exact mem_sdiff.mpr ⟨(mem_inter.mp jm).2,fun xj => neighbor_independent G sat.prop r x j
      (mem_inter.mp (mem_inter.mp xm).1).1 (mem_inter.mp jm).1 ((G.mem_neighborFinset _ _).mp xj)⟩
  have hit (S : Finset V) (ts : t∈S) : (mask G S r∩mask G S z).Nonempty := ⟨t,mem_inter.mpr
    ⟨mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr rt,ts⟩,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr zt,ts⟩⟩⟩
  have flip (S : Finset V) (non : 0<(mask G S r).card) (h : mask G S r⊆mask G S z) :
      (mask G S r∩mask G S z).Nonempty := by
    obtain ⟨x,xm⟩ := card_pos.mp non; exact ⟨x,mem_inter.mpr ⟨xm,h xm⟩⟩
  have both : mask G A r⊆mask G A z ∧ mask G B r⊆mask G B z := by
    rcases mem_union.mp tw with ta|tb
    · have b := close A B fromA (hit A ta)
      exact ⟨close B A fromB (flip B (HubStar.touches G sat uv.symm (by rwa [union_comm] : r∈(B∪A)ᶜ)) b),b⟩
    · have a := close B A fromB (hit B tb)
      exact ⟨a,close A B fromA (flip A (HubStar.touches G sat uv rm) a)⟩
  intro y ym
  rcases mem_union.mp (mem_inter.mp ym).2 with m|m
  · exact (mem_inter.mp (both.1 (mem_inter.mpr ⟨(mem_inter.mp ym).1,m⟩))).1
  · exact (mem_inter.mp (both.2 (mem_inter.mpr ⟨(mem_inter.mp ym).1,m⟩))).1

-- The degree deficit pays both for additional missing pairs incident to
-- N(z) and for vertices there that fail to see the other isolate.
set_option maxHeartbeats 600000 in
private theorem overlap (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let W := A∪B
    let R := Wᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=4 → (∑ x∈R,(8-G.degree x))=2 →
    ∀ z∈R,∀ w∈R,G.neighborFinset z∩R=∅ → G.neighborFinset w∩R=∅ → G.degree z=8 →
    (mask G A z).card=4 ∧ (mask G B z).card=4 ∧ 7≤(G.neighborFinset z∩G.neighborFinset w).card ∧
    (∀ x∈G.neighborFinset z,x∉G.neighborFinset w → G.degree x<8) ∧
    (¬G.neighborFinset z⊆G.neighborFinset w → ∀ y∈W,y∉G.neighborFinset z → G.degree y=8) := by
  classical
  intro A B W R six four two z zr w wr iz iw dz
  let N := G.neighborFinset z
  let L := mask G A z
  let T := mask G B z
  let k (x : V) := (mask G R x).card
  let d (x : V) := 8-G.degree x
  let price (x : V) := if x∈A then (B\G.neighborFinset x).card else (A\G.neighborFinset x).card
  have sub : N⊆W := by
    intro x xm; by_contra h
    exact notMem_empty x (iz ▸ (mem_inter.mpr ⟨xm,mem_compl.mpr h⟩ : x∈G.neighborFinset z∩R))
  have ns : N.card=8 := (G.card_neighborFinset_eq_degree _).trans dz
  have sep : Disjoint A B := by simpa [A,B,mask] using mask_disjoint G sat.prop univ uv
  obtain ⟨du,dv⟩ := HubStar.root_sizes G sat.prop order cap uv six
  have ac : A.card=8 := (G.card_neighborFinset_eq_degree _).trans du
  have bc : B.card=8 := (G.card_neighborFinset_eq_degree _).trans dv
  have account (x) : (mask G A x).card+(mask G B x).card+k x=G.degree x := by
    have h := mask_add G x W R (show Disjoint W R from disjoint_compl_right)
    rw [show W∪R=univ from union_compl _,show W=A∪B from rfl,mask_add G x A B sep] at h
    simpa [mask,k] using h.symm
  have sides := account z
  rw [show k z=0 from congrArg card iz,dz,add_zero] at sides
  change L.card+T.card=8 at sides
  have pv := sides_at_two G sat order mass cap uv bad six four two z zr
  change (8-G.degree z)+2*max L.card T.card≤10 at pv
  rw [dz] at pv
  have small := SquareThree.alpha G sat order mass cap uv bad six four
  have ind (x) : Independent G (mask G R x) := fun i im j jm =>
    neighbor_independent G sat.prop x i j (mem_inter.mp im).1 (mem_inter.mp jm).1
  have width (x) : k x≤4 := small _ inter_subset_right (ind x)
  have count := sum_congr (s₁:=(univ : Finset V)) rfl fun i _ => Nat.sub_add_cancel (cap i)
  rw [sum_add_distrib,G.sum_degrees_eq_twice_card_edges,mass,sum_const,card_univ,order,Nat.nsmul_eq_mul] at count
  have total : (∑ x,d x)=4 := by dsimp only [d]; omega
  have parts : (∑ x∈W,d x)+(∑ x∈R,d x)=∑ x,d x := by
    rw [←sum_union (show Disjoint W R from disjoint_compl_right),show W∪R=univ from union_compl _]
  have ext : (∑ x∈W,d x)=2 := by have h : (∑ x∈R,d x)=2 := two; omega
  have pay (S : Finset V) (hs : S⊆W) : (∑ x∈S,d x)≤2 := ext ▸ sum_le_sum_of_subset (f:=d) hs
  have onside (r x : V) (xr : x∈G.neighborFinset r) : mask G (G.neighborFinset r) x=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y ym
    exact neighbor_independent G sat.prop r x y xr (mem_inter.mp ym).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1)
  have pA (x) (xa : x∈A) : price x=(B\G.neighborFinset x).card := if_pos xa
  have pB (x) (xb : x∈B) : price x=(A\G.neighborFinset x).card := if_neg (fun a => Finset.disjoint_left.mp sep a xb)
  have exactPrice (x) (xw : x∈W) : price x=k x+d x := by
    have cnt := account x
    have deg := cap x
    rcases mem_union.mp xw with xa|xb
    · rw [onside u x xa,card_empty,zero_add] at cnt
      have h := card_sdiff_add_card_inter B (G.neighborFinset x)
      rw [inter_comm,bc] at h
      change _+(mask G B x).card=8 at h
      rw [pA x xa]; dsimp only [d]; omega
    · rw [onside v x xb,card_empty,add_zero] at cnt
      have h := card_sdiff_add_card_inter A (G.neighborFinset x)
      rw [inter_comm,ac] at h
      change _+(mask G A x).card=8 at h
      rw [pB x xb]; dsimp only [d]; omega
  have away (S : Finset V) (x) (xn : x∈N) : mask G S z⊆S\G.neighborFinset x := fun y ym =>
    mem_sdiff.mpr ⟨(mem_inter.mp ym).2,fun xy => neighbor_independent G sat.prop z x y xn
      (mem_inter.mp ym).1 ((G.mem_neighborFinset _ _).mp xy)⟩
  have sideA (x) (xm : x∈L) : T.card≤price x := by rw [pA x (mem_inter.mp xm).2]; exact card_le_card (away B x (mem_inter.mp xm).1)
  have sideB (x) (xm : x∈T) : L.card≤price x := by rw [pB x (mem_inter.mp xm).2]; exact card_le_card (away A x (mem_inter.mp xm).1)
  have sideBound (S : Finset V) (hS : S⊆N) (m : ℕ) (h : ∀ x∈S,m≤price x) : S.card*m≤S.card*4+2 := by
    have q := sum_le_sum (s:=S) (f:=fun _ => m) (g:=fun x => 4+d x) (by
      intro x xm; have := h x xm; have := width x; have := exactPrice x (sub (hS xm)); omega)
    rw [sum_add_distrib,sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul] at q
    have := pay S (hS.trans sub); omega
  have ba := sideBound L inter_subset_left T.card sideA
  have bb := sideBound T inter_subset_left L.card sideB
  have bl := Nat.le_max_left L.card T.card
  have bt := Nat.le_max_right L.card T.card
  have ls : L.card=4 := by
    by_contra ne
    have h : (L.card=3 ∧ T.card=5) ∨ (L.card=5 ∧ T.card=3) := by omega
    rcases h with ⟨l,t⟩|⟨l,t⟩ <;> simp [l,t] at ba bb
  have ts : T.card=4 := by omega
  refine ⟨ls,ts,?_⟩
  have base (x) (xn : x∈N) : 4≤price x := by
    rcases mem_union.mp (sub xn) with xa|xb
    · exact ts ▸ sideA x (mem_inter.mpr ⟨xn,xa⟩)
    · exact ls ▸ sideB x (mem_inter.mpr ⟨xn,xb⟩)
  have leak : ∃ x∈N,5≤price x := by
    by_contra! none
    have left (x) (xm : x∈L) : B\G.neighborFinset x=T := by
      have h := none x (mem_inter.mp xm).1; rw [pA x (mem_inter.mp xm).2] at h
      exact (eq_of_subset_of_card_le (away B x (mem_inter.mp xm).1) (by change _≤T.card; omega)).symm
    have right (x) (xm : x∈T) : A\G.neighborFinset x=L := by
      have h := none x (mem_inter.mp xm).1; rw [pB x (mem_inter.mp xm).2] at h
      exact (eq_of_subset_of_card_le (away A x (mem_inter.mp xm).1) (by change _≤L.card; omega)).symm
    have inside := confined G sat uv iz left right
    have h := sum_le_sum (s:=R) (f:=fun r => (mask G W r).card) (g:=fun r => (mask G N r).card) (by
      intro r rm; exact card_le_card (fun _ tm => mem_inter.mpr ⟨(mem_inter.mp tm).1,inside r rm tm⟩))
    rw [internal_sum G R N] at h
    have ub := sum_le_sum (s:=N) (f:=k) (g:=fun _ => 4) (fun x _ => width x)
    rw [sum_const,ns,Nat.nsmul_eq_mul] at ub
    change _≤∑ x∈N,k x at h
    have vol : (∑ r∈R,k r)=2*_ := FiveHighParts.induced_volume G R
    have row (r) : (mask G W r).card+k r+d r=8 := by
      have v := mask_add G r W R (show Disjoint W R from disjoint_compl_right)
      rw [show W∪R=univ from union_compl _] at v
      simp only [mask,inter_univ,G.card_neighborFinset_eq_degree] at v
      have := cap r; dsimp only [mask,k,d]; omega
    have eq := sum_congr (s₁:=R) rfl fun r _ => row r
    simp only [sum_add_distrib,vol,four,show (∑ r∈R,d r)=2 from two,sum_const,six,Nat.nsmul_eq_mul] at eq
    omega
  obtain ⟨p,pn,large⟩ := leak
  let miss (x : V) : ℕ := if x∈G.neighborFinset w then 0 else 1
  have pricing (x) (xm : x∈N) : (price x-4)+miss x≤d x := by
    have e := exactPrice x (sub xm)
    have h := base x xm
    have cap4 := width x
    by_cases xw : x∈G.neighborFinset w
    · simp only [miss,if_pos xw,add_zero]; omega
    · have dis : Disjoint {w} (mask G R x) := Finset.disjoint_left.mpr (by
        intro j jm jk
        have eq := mem_singleton.mp jm
        exact xw ((G.mem_neighborFinset _ _).mpr (eq ▸ (G.mem_neighborFinset _ _).mp (mem_inter.mp jk).1).symm))
      have lim := SquareThree.add_isolates G R _ {w} small inter_subset_right (singleton_subset_iff.mpr wr)
        (ind x) dis (by
          intro j jm r rm e
          exact notMem_empty r (iw ▸ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (mem_singleton.mp jm ▸ e),rm⟩ : r∈G.neighborFinset w∩R)))
      rw [card_singleton] at lim
      change 1+k x≤4 at lim
      simp only [miss,if_neg xw]; omega
  have h := sum_le_sum pricing
  rw [sum_add_distrib] at h
  have paid := pay N sub
  have used := single_le_sum (s:=N) (f:=fun x => price x-4) (fun _ _ => Nat.zero_le _) pn
  have m : (∑ x∈N,miss x)=(N\G.neighborFinset w).card := by
    rw [show N\G.neighborFinset w=N.filter (fun x => x∉G.neighborFinset w) by ext; simp]
    exact (sum_congr rfl fun x _ => (show miss x=(if x∉G.neighborFinset w then (1:ℕ) else 0) by
      unfold miss
      split <;> rfl)).trans
      (Finset.sum_boole (R:=ℕ) _ _)
  have diff := card_sdiff_add_card_inter N (G.neighborFinset w)
  refine ⟨by change 7≤(N∩G.neighborFinset w).card; omega,?_,?_⟩
  · intro x xn xw
    have bill := pricing x xn
    simp only [miss,if_neg xw] at bill
    change _≤8-G.degree x at bill
    omega
  · intro ne y yw yn
    have pos : 0<(N\G.neighborFinset w).card := card_pos.mpr (by
      by_contra empty
      apply ne
      intro x xn
      by_contra xw
      exact empty ⟨x,mem_sdiff.mpr ⟨xn,xw⟩⟩)
    have bound := pay (insert y N) (insert_subset yw sub)
    rw [sum_insert (show y∉N from yn)] at bound
    have := cap y
    change (8-G.degree y)+_≤2 at bound
    omega

/-- Every counterexample at deficit two with two residual isolates has
two degree-eight isolates with the same four neighbours on each root side. -/
theorem twin_isolates (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let R := (A∪B)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=4 → (∑ x∈R,(8-G.degree x))=2 →
    (¬∃ c : V → Bool,lossOn G univ c≤34) →
    ∀ z∈R,∀ w∈R,z≠w → G.neighborFinset z∩R=∅ → G.neighborFinset w∩R=∅ →
    G.neighborFinset z=G.neighborFinset w ∧ G.degree z=8 ∧ G.degree w=8 ∧
    (G.neighborFinset z∩A).card=4 ∧ (G.neighborFinset z∩B).card=4 := by
  classical
  intro A B R six four two bad z zr w wr zw iz iw
  have forward (z w : V) (zr : z∈R) (wr : w∈R) (iz : G.neighborFinset z∩R=∅)
      (iw : G.neighborFinset w∩R=∅) (dz : G.degree z=8) :
      G.neighborFinset z=G.neighborFinset w ∧ (G.neighborFinset z∩A).card=4 ∧
      (G.neighborFinset z∩B).card=4 := by
    obtain ⟨a,b,seven,deficient,_⟩ := overlap G sat order mass cap uv bad six four two z zr w wr iz iw dz
    refine ⟨?_,a,b⟩
    by_contra ne
    have ns : ¬G.neighborFinset w⊆G.neighborFinset z := fun sub => ne (neighborhood_antichain G sat sub).symm
    have nt : ¬G.neighborFinset z⊆G.neighborFinset w := fun sub => ne (neighborhood_antichain G sat sub)
    have dw : G.degree w=8 := by
      by_contra low
      have := cap w
      have eq : G.neighborFinset z∩G.neighborFinset w=G.neighborFinset w :=
        eq_of_subset_of_card_le inter_subset_right (by rw [G.card_neighborFinset_eq_degree]; omega)
      apply ns
      rw [←eq]
      exact inter_subset_left
    obtain ⟨_,_,_,_,outside⟩ := overlap G sat order mass cap uv bad six four two w wr z zr iw iz dw
    apply nt
    intro x xn
    by_contra xw
    have xside : x∈A∪B := by
      by_contra h
      exact notMem_empty x (iz ▸ (mem_inter.mpr ⟨xn,mem_compl.mpr h⟩ : x∈G.neighborFinset z∩R))
    have := deficient x xn xw
    have := outside ns x xside xw
    omega
  by_cases dz : G.degree z=8
  · obtain ⟨eq,a,b⟩ := forward z w zr wr iz iw dz
    exact ⟨eq,dz,by simpa only [←G.card_neighborFinset_eq_degree,←eq] using dz,a,b⟩
  · have dw : G.degree w=8 := by
      by_contra ne
      exact bad (deficient_pair_cut G sat order mass cap uv six four two z zr w wr zw iz iw
        (lt_of_le_of_ne (cap z) dz) (lt_of_le_of_ne (cap w) ne))
    obtain ⟨eq,_,_⟩ := forward w z wr zr iw iz dw
    exact (dz (by simpa only [←G.card_neighborFinset_eq_degree,←eq] using dw)).elim

#print axioms twin_isolates
end Erdos23AdjacentNine.SquareTwo
