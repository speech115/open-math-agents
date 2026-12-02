import SquareIsolates

/-! A four-edge residual with two isolates at deficit three. Two full
endpoints force more missing pairs than the graph allows. A full isolate
instead confines all but four external incidences to its neighbourhood. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SquareThree
open private mask mask_add mask_disjoint Independent neighbor_independent internal_sum
  FiveHighParts.induced_volume from AdjacentNine
open private HubStar.root_sizes HubStar.touches from HubStar
open private SixCycleCut.nonedge_common from SixCycleCut
open private FourBlocks.frame FourBlocks.row_size FourBlocks.vertex from FourBlocks
open private IsolateBoxes.triple IsolateBoxes.overlap from IsolateBoxes
open private Broom.pieces from Broom
open private DenseThirteen.holes from Thirteen
open private SquareIsolates.alpha_four from SquareIsolates
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem alpha (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=4 → ∀ I⊆R,Independent G I → I.card≤4 := by
  intro R six four
  have f := FourLeaf.sparse_or_isolated_subcubic G sat order mass cap uv six bad
  exact SquareIsolates.alpha_four G R six four
    (f.resolve_left (by change ¬(G.induce (R:Set V)).edgeFinset.card≤3; omega)).2.2

-- An independent subset missing some isolated vertices can be enlarged
-- by all of them at once.
omit [Fintype V] in
private theorem add_isolates (R I P : Finset V) (small : ∀ J⊆R,Independent G J → J.card≤4)
    (ir : I⊆R) (pr : P⊆R) (ind : Independent G I) (dis : Disjoint P I)
    (iso : ∀ p∈P,∀ r∈R,¬G.Adj p r) : P.card+I.card≤4 := by
  rw [←card_union_of_disjoint dis]
  apply small _ (union_subset pr ir)
  intro s sm t tm st
  rcases mem_union.mp sm with sp|si
  · exact iso s sp t (union_subset pr ir tm) st
  rcases mem_union.mp tm with tp|ti
  · exact iso t tp s (ir si) st.symm
  exact ind s si t ti st

private theorem pivot (ht : G.CliqueFree 3) (cap : ∀ i,G.degree i≤8) {u v : V} (uv : G.Adj u v)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let R := (A∪B)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=4 → (∑ i∈R,(8-G.degree i))=3 →
    (∃ g : V → Bool,∀ i∈R,∀ j∈R,G.Adj i j → g i≠g j) →
    ∀ x∈R,3+(8-G.degree x)+2*max (mask G A x).card (mask G B x).card≤12 := by
  intro A B R six four three ⟨g,proper⟩ x xm
  have h := fun t => bad (SixSeven.six_vertex_attachment_cut G ht cap uv six x xm
    ⟨g,fun i im j jm ij => proper i (mem_erase.mp im).2 j (mem_erase.mp jm).2 ij⟩ t)
  change ¬21≤2*(G.induce (R:Set V)).edgeFinset.card+(∑ i∈R,(8-G.degree i))+
    (8-G.degree x)+2*max (mask G A x).card (mask G B x).card at h
  rw [four,three] at h
  omega

-- Upper bound the overlap with two disjoint endpoint rectangles. All
-- six side sizes and the four intersection sizes are at most four.

private def corners : List (ℕ×ℕ) := [(2,4),(3,3),(4,2)]
private def isolates : List (ℕ×ℕ) := [(3,4),(4,3),(4,4)]
private def audit : Prop := ∀ ab∈corners,∀ cd∈corners,∀ ij∈isolates,
  ∀ x∈List.range (min ab.1 ij.1+1),∀ y∈List.range (min ab.2 ij.2+1),
  ∀ s∈List.range (min cd.1 ij.1+1),∀ t∈List.range (min cd.2 ij.2+1),
  x+s ≤ ij.1 → y+t ≤ ij.2 → 0<x+y → 0<s+t →
    19+x*y+s*t<ab.1*ab.2+cd.1*cd.2+ij.1*ij.2
private theorem checked : audit := by unfold audit; decide +kernel

private theorem corner_mem (a b : ℕ) (s : a+b=6) (hi : max a b≤4) : (a,b)∈corners := by
  have ha := (Nat.le_max_left a b).trans hi
  have hb := (Nat.le_max_right a b).trans hi
  simp [corners]; omega

private theorem full_edge (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let R := (A∪B)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=4 → (∑ i∈R,(8-G.degree i))=3 →
    ∀ z∈R,G.neighborFinset z∩R=∅ → 7≤G.degree z →
    ∀ p∈R,∀ q∈R,G.Adj p q → (mask G R p).card=2 → (mask G R q).card=2 →
    G.degree p=8 → G.degree q=8 → False := by
  classical
  intro A B R six four three z zr iso high p pm q qm pq pk qk dp dq
  let a (x : V) := (mask G A x).card
  let b (x : V) := (mask G B x).card
  let h (S : Finset V) (t : V) := (mask G S t∩mask G S z).card
  have shapes := pivot G sat.prop cap uv bad six four three
    (FiveFringe.sparse_bipartite_necessary G sat order mass.ge cap uv six bad).2
  obtain ⟨holes,rows⟩ := FourBlocks.frame G sat order mass.ge cap uv six four bad
  change (DenseThirteen.holes G A B).card+(∑ i∈R,(8-G.degree i))≤22 at holes
  rw [three] at holes
  have size (x) (xm : x∈R) : a x+b x+(8-G.degree x)+(mask G R x).card=8 := FourBlocks.row_size (rows x xm)
  have model (x) (xm : x∈R) (dx : G.degree x=8) (k : (mask G R x).card=2) : (a x,b x)∈corners := by
    have sz := size x xm; rw [dx,k] at sz
    have hi := shapes x xm; change 3+(8-G.degree x)+2*max (a x) (b x)≤12 at hi
    rw [dx] at hi
    exact corner_mem _ _ (by omega) (by omega)
  have zs : (a z,b z)∈isolates := by
    have sz := size z zr
    have zero : (mask G R z).card=0 := congrArg card iso
    have hi := shapes z zr
    change 3+(8-G.degree z)+2*max (a z) (b z)≤12 at hi
    have ca := Nat.le_max_left (a z) (b z)
    have cb := Nat.le_max_right (a z) (b z)
    have dz := cap z
    simp [isolates]; omega
  have no (x) (xm : x∈R) : ¬G.Adj z x := fun e => notMem_empty x (iso ▸
    (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,xm⟩ : x∈G.neighborFinset z∩R))
  have meet (t) (tm : t∈R) (ne : t≠z) : 0<h A t+h B t := by
    obtain ⟨j,tj,zj⟩ := SixCycleCut.nonedge_common G sat ne (fun e => no t tm e.symm)
    have jw : j∈A∪B := by by_contra n; exact no j (mem_compl.mpr n) zj
    have hit (S : Finset V) (js : j∈S) : 0<h S t := card_pos.mpr ⟨j,mem_inter.mpr
      ⟨mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr tj,js⟩,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr zj,js⟩⟩⟩
    rcases mem_union.mp jw with ja|jb
    · have := hit A ja; omega
    · have := hit B jb; omega
  have hp := meet p pm (fun e => no q qm (e ▸ pq))
  have hq := meet q qm (fun e => no p pm (e ▸ pq.symm))
  have left := Broom.pieces (J:=mask G A z) (mask_disjoint G sat.prop A pq)
  have right := Broom.pieces (J:=mask G B z) (mask_disjoint G sat.prop B pq)
  change h A p+h A q≤a z at left
  change h B p+h B q≤b z at right

  have range (S : Finset V) (x) : h S x∈List.range (min (mask G S x).card (mask G S z).card+1) :=
    List.mem_range.mpr (Nat.lt_succ_of_le (le_min (card_le_card inter_subset_left) (card_le_card inter_subset_right)))
  have bound := checked _ (model p pm dp pk) _ (model q qm dq qk) _ zs
    _ (range A p) _ (range B p) _ (range A q) _ (range B q) left right hp hq
  change 19+h A p*h B p+h A q*h B q<a p*b p+a q*b q+a z*b z at bound
  have rect := IsolateBoxes.triple G sat.prop A B z p q
  simp only [if_pos pq,Nat.add_zero,IsolateBoxes.overlap,inter_comm (mask G A z),inter_comm (mask G B z)] at rect
  change a z*b z+a p*b p+a q*b q≤(DenseThirteen.holes G A B).card+h A p*h B p+h A q*h B q at rect
  omega

-- Orient the roots so that the unique deficient neighbour p of z lies
-- on side A. Every other neighbour of z misses exactly the four
-- neighbours on the opposite side. Only p can miss one further vertex.
set_option maxHeartbeats 700000 in
private theorem full_isolate_left (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let W := A∪B
    let R := Wᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=4 → (∑ i∈R,(8-G.degree i))=3 →
    ∀ z∈R,∀ w∈R,z≠w → G.neighborFinset z∩R=∅ → G.neighborFinset w∩R=∅ → G.degree z=8 →
    ∀ p∈G.neighborFinset z,p∈A → G.degree p=7 → (∀ x∈W,x≠p → G.degree x=8) → False := by
  classical
  intro A B W R six four three z zr w wr zw iz iw dz p pz pa dp clean
  let N := G.neighborFinset z
  let L := mask G A z
  let T := mask G B z
  let k (x : V) := (mask G R x).card
  have small := alpha G sat order mass cap uv bad six four
  have independent (x) : Independent G (mask G R x) := fun i im j jm =>
    neighbor_independent G sat.prop x i j (mem_inter.mp im).1 (mem_inter.mp jm).1
  have width (x) : k x≤4 := small _ inter_subset_right (independent x)
  have sub : N⊆W := by
    intro x xm
    by_contra h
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
  have piv := pivot G sat.prop cap uv bad six four three
    (FiveFringe.sparse_bipartite_necessary G sat order mass.ge cap uv six bad).2 z zr
  change 3+(8-G.degree z)+2*max L.card T.card≤12 at piv
  rw [dz] at piv
  change L.card+T.card=8 at sides
  have ls : L.card=4 := by have := Nat.le_max_right L.card T.card; have := Nat.le_max_left L.card T.card; omega
  have ts : T.card=4 := by omega
  have onside (r x : V) (xr : x∈G.neighborFinset r) : mask G (G.neighborFinset r) x=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y ym
    exact neighbor_independent G sat.prop r x y xr (mem_inter.mp ym).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1)
  have missingA (x) (xa : x∈A) : (B\G.neighborFinset x).card=k x+(8-G.degree x) := by
    have cnt := account x
    rw [onside u x xa,card_empty,zero_add] at cnt
    have h := card_sdiff_add_card_inter B (G.neighborFinset x)
    rw [inter_comm,bc] at h
    change _+(mask G B x).card=8 at h
    have := cap x; omega
  have missingB (x) (xb : x∈B) : (A\G.neighborFinset x).card=k x+(8-G.degree x) := by
    have cnt := account x
    rw [onside v x xb,card_empty,add_zero] at cnt
    have h := card_sdiff_add_card_inter A (G.neighborFinset x)
    rw [inter_comm,ac] at h
    change _+(mask G A x).card=8 at h
    have := cap x; omega
  have away (S : Finset V) (x) (xz : x∈N) : mask G S z⊆S\G.neighborFinset x := fun y ym =>
    mem_sdiff.mpr ⟨(mem_inter.mp ym).2,fun xy => neighbor_independent G sat.prop z x y xz
      (mem_inter.mp ym).1 ((G.mem_neighborFinset _ _).mp xy)⟩
  have right (x) (xm : x∈T) : A\G.neighborFinset x=L := by
    have xb := (mem_inter.mp xm).2
    have ne : x≠p := fun eq => Finset.disjoint_left.mp sep pa (eq ▸ xb)
    have h := missingB x xb
    rw [clean x (mem_union_right A xb) ne] at h
    exact (eq_of_subset_of_card_le (away A x (mem_inter.mp xm).1) (by change _≤L.card; have := width x; omega)).symm
  have left (x) (xm : x∈L) (ne : x≠p) : B\G.neighborFinset x=T := by
    have xa := (mem_inter.mp xm).2
    have h := missingA x xa
    rw [clean x (mem_union_left B xa) ne] at h
    exact (eq_of_subset_of_card_le (away B x (mem_inter.mp xm).1) (by change _≤T.card; have := width x; omega)).symm
  have avoid (r x y : V) (rx : G.Adj r x) (ry : G.Adj r y) : y∉G.neighborFinset x := fun xy =>
    neighbor_independent G sat.prop r x y ((G.mem_neighborFinset _ _).mpr rx) ((G.mem_neighborFinset _ _).mpr ry)
      ((G.mem_neighborFinset _ _).mp xy)
  have meetL (r) (rm : r∈R) : ∃ x∈L,G.Adj r x := by
    by_cases rz : r=z
    · obtain ⟨x,xm⟩ := card_pos.mp (show 0<L.card by omega)
      exact ⟨x,xm,rz ▸ (G.mem_neighborFinset _ _).mp (mem_inter.mp xm).1⟩
    have no : ¬G.Adj r z := fun e => notMem_empty r (iz ▸ (mem_inter.mpr
      ⟨(G.mem_neighborFinset _ _).mpr e.symm,rm⟩ : r∈G.neighborFinset z∩R))
    obtain ⟨t,rt,zt⟩ := SixCycleCut.nonedge_common G sat rz no
    have tn : t∈N := (G.mem_neighborFinset _ _).mpr zt
    rcases mem_union.mp (sub tn) with ta|tb
    · exact ⟨t,mem_inter.mpr ⟨tn,ta⟩,rt⟩
    · obtain ⟨x,xm⟩ := card_pos.mp (HubStar.touches G sat uv rm)
      have rx := (G.mem_neighborFinset _ _).mp (mem_inter.mp xm).1
      exact ⟨x,right t (mem_inter.mpr ⟨tn,tb⟩) ▸ mem_sdiff.mpr ⟨(mem_inter.mp xm).2,avoid r t x rt rx⟩,rx⟩
  let F := (W\N).filter (fun x => k x≠0)
  have total : (∑ x∈W,k x)=37 := by
    have vol : (∑ r∈R,k r)=2*_ := FiveHighParts.induced_volume G R
    rw [four] at vol
    have row (r) : (mask G W r).card+k r+(8-G.degree r)=8 := by
      have h := mask_add G r W R (show Disjoint W R from disjoint_compl_right)
      rw [show W∪R=univ from union_compl _] at h
      simp only [mask,inter_univ,G.card_neighborFinset_eq_degree] at h
      have t := Nat.sub_add_cancel (cap r)
      dsimp only [mask,k]; omega
    have h := sum_congr (s₁:=R) rfl fun r _ => row r
    simp only [sum_add_distrib,vol,three,sum_const,six,Nat.nsmul_eq_mul] at h
    change (∑ x∈W,(mask G R x).card)=37
    rw [internal_sum]; omega
  have inside := sum_le_sum (s:=N) (f:=k) (g:=fun _ => 4) (fun x _ => width x)
  rw [sum_const,ns,Nat.nsmul_eq_mul] at inside
  have split := sum_sdiff (f:=k) sub
  have filterSum : (∑ x∈F,k x)=∑ x∈W\N,k x := sum_filter_ne_zero _
  have five : 5≤∑ x∈F,k x := by omega
  have witness (x) (xm : x∈F) : ∃ r∈R,G.Adj r x := by
    obtain ⟨r,rm⟩ := card_pos.mp (Nat.pos_of_ne_zero (mem_filter.mp xm).2)
    exact ⟨r,(mem_inter.mp rm).2,((G.mem_neighborFinset _ _).mp (mem_inter.mp rm).1).symm⟩
  have outside (x) (xm : x∈F) := (mem_sdiff.mp (mem_filter.mp xm).1).2
  have backed (x) (xm : x∈F) (xa : x∈A) : ∃ b∈F,b∈B ∧ b∉G.neighborFinset x := by
    obtain ⟨r,rm,rx⟩ := witness x xm
    obtain ⟨b,bm⟩ := card_pos.mp (HubStar.touches G sat uv.symm (by rwa [union_comm] : r∈(B∪A)ᶜ))
    have rb := (G.mem_neighborFinset _ _).mp (mem_inter.mp bm).1
    have bb := (mem_inter.mp bm).2
    have bx := avoid r b x rb rx
    have bn : b∉N := by
      intro n
      have ex := right b (mem_inter.mpr ⟨n,bb⟩)
      have xl : x∈L := ex ▸ (mem_sdiff.mpr ⟨xa,bx⟩ : x∈A\G.neighborFinset b)
      exact outside x xm (mem_inter.mp xl).1
    exact ⟨b,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_union_right A bb,bn⟩,Nat.ne_of_gt (card_pos.mpr
      ⟨r,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr rb.symm,rm⟩⟩)⟩,bb,avoid r x b rx rb⟩
  obtain ⟨t,tf,tb⟩ : ∃ t∈F,t∈B := by
    obtain ⟨x,xm⟩ := nonempty_iff_ne_empty.mpr (show F≠∅ by intro h; rw [h,sum_empty] at five; omega)
    rcases mem_union.mp (mem_sdiff.mp (mem_filter.mp xm).1).1 with xa|xb
    · obtain ⟨t,tf,tb,_⟩ := backed x xm xa; exact ⟨t,tf,tb⟩
    · exact ⟨x,xm,xb⟩
  let M := B\G.neighborFinset p
  have tm : T⊆M := away B p pz
  have gap (b) (bf : b∈F) (bb : b∈B) : b∈M\T := by
    obtain ⟨r,rm,rb⟩ := witness b bf
    obtain ⟨x,xl,rx⟩ := meetL r rm
    have xb := avoid r x b rx rb
    have bt : b∉T := fun m => outside b bf (mem_inter.mp m).1
    by_cases eq : x=p
    · exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨bb,eq ▸ xb⟩,bt⟩
    · exact (bt (left x xl eq ▸ (mem_sdiff.mpr ⟨bb,xb⟩ : b∈B\G.neighborFinset x))).elim
  have inc := gap t tf tb
  have mp := missingA p pa
  change M.card=k p+(8-G.degree p) at mp
  rw [dp] at mp
  have delta := card_sdiff_of_subset tm
  have kp := width p
  have pos := card_pos.mpr ⟨t,inc⟩
  have one : (M\T).card=1 := by omega
  have only (b) (bf : b∈F) (bb : b∈B) : b=t :=
    card_le_one.mp one.le b (gap b bf bb) t inc
  have kmax (x) (xn : x∈N) : k x=4 := by
    by_cases eq : x=p
    · subst x; omega
    have deg := clean x (sub xn) eq
    rcases mem_union.mp (sub xn) with xa|xb
    · have h := missingA x xa
      rw [left x (mem_inter.mpr ⟨xn,xa⟩) eq,ts,deg] at h; omega
    · have h := missingB x xb
      rw [right x (mem_inter.mpr ⟨xn,xb⟩),ls,deg] at h; omega
  have off (j r : V) (empty : G.neighborFinset j∩R=∅) (rm : r∈R) : ¬G.Adj j r := fun e =>
    notMem_empty r (empty ▸ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,rm⟩ : r∈G.neighborFinset j∩R))
  have twin : N=G.neighborFinset w := by
    apply eq_of_subset_of_card_le _ (by rw [G.card_neighborFinset_eq_degree,ns]; exact cap w)
    intro x xn
    by_contra wx
    have dis : Disjoint {w} (mask G R x) := Finset.disjoint_left.mpr fun j jm jk => wx
      ((G.mem_neighborFinset _ _).mpr (mem_singleton.mp jm ▸ (G.mem_neighborFinset _ _).mp (mem_inter.mp jk).1).symm)
    have bound := add_isolates G R _ {w} small inter_subset_right (singleton_subset_iff.mpr wr)
      (independent x) dis (fun j jm r rm => mem_singleton.mp jm ▸ off w r iw rm)
    rw [card_singleton] at bound
    change 1+k x≤4 at bound
    have := kmax x xn; omega
  have low (x) (xf : x∈F) : k x≤2 := by
    let P : Finset V := {z,w}
    have dis : Disjoint P (mask G R x) := Finset.disjoint_left.mpr (by
      intro j jm jk
      have e := ((G.mem_neighborFinset _ _).mp (mem_inter.mp jk).1).symm
      rcases mem_insert.mp jm with rfl|jq
      · exact outside x xf ((G.mem_neighborFinset _ _).mpr e)
      · have n : x∈G.neighborFinset w := (G.mem_neighborFinset _ _).mpr (mem_singleton.mp jq ▸ e)
        exact outside x xf (twin.symm ▸ n))
    have bound := add_isolates G R _ P small inter_subset_right (insert_subset zr (singleton_subset_iff.mpr wr))
      (independent x) dis (by
        intro j jm r rm
        rcases mem_insert.mp jm with rfl|e
        · exact off _ _ iz rm
        · exact mem_singleton.mp e ▸ off w r iw rm)
    rw [show P.card=2 from card_pair zw] at bound
    change 2+k x≤4 at bound; omega
  have pt : p∈A\G.neighborFinset t := mem_sdiff.mpr ⟨pa,fun e =>
    (mem_sdiff.mp (mem_sdiff.mp inc).1).2 ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp e).symm)⟩
  have ntp : t≠p := fun e => Finset.disjoint_left.mp sep pa (e ▸ tb)
  have bound := missingB t tb
  rw [clean t (mem_union_right A tb) ntp] at bound
  have rest : F.erase t⊆(A\G.neighborFinset t).erase p := by
    intro x xm
    obtain ⟨ne,xf⟩ := mem_erase.mp xm
    have xa := (mem_union.mp (mem_sdiff.mp (mem_filter.mp xf).1).1).resolve_right (fun xb => ne (only x xf xb))
    obtain ⟨b,bf,bb,bx⟩ := backed x xf xa
    have eq := only b bf bb
    refine mem_erase.mpr ⟨fun xp => outside x xf (xp ▸ pz),mem_sdiff.mpr ⟨xa,?_⟩⟩
    exact fun e => bx ((G.mem_neighborFinset _ _).mpr (eq.symm ▸ ((G.mem_neighborFinset _ _).mp e).symm))
  have sz := card_le_card rest
  rw [card_erase_of_mem tf,card_erase_of_mem pt] at sz
  have kt := low t tf
  have v := sum_le_sum (s:=F) (f:=k) (g:=fun _ => 2) (fun x xm => low x xm)
  rw [sum_const,Nat.nsmul_eq_mul] at v
  omega

/-- With four edges and two isolates among six common nonneighbours of an
adjacent pair, residual degree deficit three suffices for a cut losing
at most seventeen edges in the original graph. -/
theorem two_isolates_deficit_three_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=4 → (∑ x∈R,(8-G.degree x))=3 →
    ∀ z∈R,∀ w∈R,z≠w → G.neighborFinset z∩R=∅ → G.neighborFinset w∩R=∅ →
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro R six four three z zr w wr zw iz iw
  by_contra bad
  let W := G.neighborFinset u∪G.neighborFinset v
  let d (x : V) := 8-G.degree x
  have count := sum_congr (s₁:=(univ : Finset V)) rfl fun i _ => Nat.sub_add_cancel (cap i)
  rw [sum_add_distrib,G.sum_degrees_eq_twice_card_edges,mass,sum_const,card_univ,order,Nat.nsmul_eq_mul] at count
  have total : (∑ x,d x)=4 := by dsimp only [d]; omega
  have parts : (∑ x∈W,d x)+(∑ x∈R,d x)=∑ x,d x := by
    rw [←sum_union (show Disjoint W R from disjoint_compl_right),show W∪R=univ from union_compl _]
  have rd : (∑ x∈R,d x)=3 := three
  have ext : (∑ x∈W,d x)=1 := by omega
  have nofull (a b : V) (ar : a∈R) (br : b∈R) (ab : a≠b) (ia : G.neighborFinset a∩R=∅)
      (ib : G.neighborFinset b∩R=∅) : G.degree a≠8 := by
    intro da
    obtain ⟨p,ap,low⟩ := SquareIsolates.deficient_neighbour_of_isolate G sat order mass cap uv six four bad a ar ia da
    have pw : p∈W := by
      by_contra h
      exact notMem_empty p (ia ▸ (mem_inter.mpr ⟨ap,mem_compl.mpr h⟩ : p∈G.neighborFinset a∩R))
    have pc := single_le_sum (s:=W) (f:=d) (fun _ _ => Nat.zero_le _) pw
    rw [ext] at pc
    have dp : G.degree p=7 := by dsimp only [d] at pc; omega
    have clean (x) (xm : x∈W) (ne : x≠p) : G.degree x=8 := by
      have h := sum_le_sum_of_subset (f:=d) (insert_subset xm (singleton_subset_iff.mpr pw))
      rw [sum_pair ne,ext] at h
      dsimp only [d] at h
      have := cap x
      omega
    rcases mem_union.mp pw with pa|pb
    · exact full_isolate_left G sat order mass cap uv bad six four three a ar b br ab ia ib da p ap pa dp clean
    · have rev := full_isolate_left G sat order mass cap uv.symm bad
      dsimp only at rev
      rw [union_comm (G.neighborFinset v) (G.neighborFinset u)] at rev
      exact rev six four three a ar b br ab ia ib da p ap pb dp clean
  have zd : 1≤d z := by have h := nofull z w zr wr zw iz iw; have := cap z; dsimp only [d]; omega
  have wd : 1≤d w := by have h := nofull w z wr zr zw.symm iw iz; have := cap w; dsimp only [d]; omega
  let P : Finset V := {z,w}
  let C := R\P
  let k (x : V) := (mask G R x).card
  have pr : P⊆R := insert_subset zr (singleton_subset_iff.mpr wr)
  have csize : C.card=4 := by rw [show C=R\P from rfl,card_sdiff_of_subset pr,six,show P.card=2 from card_pair zw]
  have sump (f : V → ℕ) : ∑ x∈P,f x=f z+f w := sum_pair zw
  have csum := sum_sdiff (f:=d) pr
  change (∑ x∈C,d x)+(∑ x∈P,d x)=∑ x∈R,d x at csum
  rw [sump,rd] at csum
  have isin (t) (tm : t∈P) : G.neighborFinset t∩R=∅ := by
    rcases mem_insert.mp tm with rfl|e
    · exact iz
    · exact mem_singleton.mp e ▸ iw
  have off (t) (tm : t∈P) (x) (xm : x∈R) : ¬G.Adj t x := fun e =>
    notMem_empty _ (isin t tm ▸ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,xm⟩ : x∈G.neighborFinset t∩R))
  have small := alpha G sat order mass cap uv bad six four
  have bounds (x) (xm : x∈R) : k x≤2 := by
    have dis : Disjoint P (mask G R x) := Finset.disjoint_left.mpr fun t tm tk =>
      off t tm x xm ((G.mem_neighborFinset _ _).mp (mem_inter.mp tk).1).symm
    have hi := add_isolates G R _ P small inter_subset_right pr (fun i im j jm =>
      neighbor_independent G sat.prop x i j (mem_inter.mp im).1 (mem_inter.mp jm).1) dis off
    rw [show P.card=2 from card_pair zw] at hi
    change 2+k x≤4 at hi; omega
  have regular (x) (xc : x∈C) : k x=2 := by
    have volume : (∑ r∈R,k r)=2*_ := FiveHighParts.induced_volume G R
    have c := sum_sdiff (f:=k) pr
    change (∑ r∈C,k r)+(∑ r∈P,k r)=∑ r∈R,k r at c
    rw [sump,show k z=0 from congrArg card iz,show k w=0 from congrArg card iw,volume,four] at c
    have cx := bounds x (mem_sdiff.mp xc).1
    by_contra h
    have lt := sum_lt_sum (s:=C) (f:=k) (g:=fun _ => 2) (fun i im => bounds i (mem_sdiff.mp im).1)
      ⟨x,xc,by omega⟩
    rw [sum_const,csize,Nat.nsmul_eq_mul] at lt
    omega
  let F := C.filter (fun x => G.degree x=8)
  let D := C\F
  have dc : D.card≤1 := by
    have pay := sum_le_sum_of_subset (f:=d) (show D⊆C from sdiff_subset)
    have h := sum_le_sum (s:=D) (f:=fun _ => 1) (g:=d) (by
      intro x xm
      have ne : G.degree x≠8 := fun eq => (mem_sdiff.mp xm).2 (mem_filter.mpr ⟨(mem_sdiff.mp xm).1,eq⟩)
      have := cap x; dsimp only [d]; omega)
    rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at h
    omega
  have fs := card_sdiff_of_subset (show F⊆C from filter_subset _ _)
  change D.card=C.card-F.card at fs
  obtain ⟨p,pf,q,qf,pq⟩ : ∃ p∈F,∃ q∈F,G.Adj p q := by
    by_contra! edgeless
    have fr : F⊆R := (filter_subset _ _).trans sdiff_subset
    have dis : Disjoint P F := (disjoint_sdiff : Disjoint P C).mono_right (filter_subset _ _)
    have lim := add_isolates G R F P small fr pr edgeless dis off
    rw [show P.card=2 from card_pair zw] at lim; omega
  obtain ⟨t,tr,it,hi⟩ : ∃ t∈R,G.neighborFinset t∩R=∅ ∧ 7≤G.degree t := by
    by_cases h : 7≤G.degree z
    · exact ⟨z,zr,iz,h⟩
    · refine ⟨w,wr,iw,?_⟩
      dsimp only [d] at csum; omega
  obtain ⟨pc,dp⟩ := mem_filter.mp pf
  obtain ⟨qc,dq⟩ := mem_filter.mp qf
  exact full_edge G sat order mass cap uv bad six four three t tr it hi p (mem_sdiff.mp pc).1 q
    (mem_sdiff.mp qc).1 pq (regular p pc) (regular q qc) dp dq

#print axioms two_isolates_deficit_three_cut

/-- A counterexample with two isolated common nonneighbours and four
residual edges has at most two units of residual degree deficit. -/
theorem two_isolates_deficit_at_most_two (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=4 → (¬∃ c : V → Bool,lossOn G univ c≤34) →
    ∀ z∈R,∀ w∈R,z≠w → G.neighborFinset z∩R=∅ → G.neighborFinset w∩R=∅ →
    (∑ x∈R,(8-G.degree x))≤2 := by
  intro R six four bad z zr w wr zw iz iw
  let d (x : V) := 8-G.degree x
  have count := sum_congr (s₁:=(univ : Finset V)) rfl fun i _ => Nat.sub_add_cancel (cap i)
  rw [sum_add_distrib,G.sum_degrees_eq_twice_card_edges,mass,sum_const,card_univ,order,Nat.nsmul_eq_mul] at count
  have total : (∑ x,d x)=4 := by dsimp only [d]; omega
  have bound := sum_le_sum_of_subset (f:=d) (subset_univ R)
  rw [total] at bound
  change (∑ x∈R,d x)≤2
  have three (h : (∑ x∈R,d x)=3) := bad (two_isolates_deficit_three_cut G sat order mass cap uv six four h z zr w wr zw iz iw)
  have fourD (h : (∑ x∈R,d x)=4) := bad (SquareIsolates.two_isolates_deficit_four_cut G sat order mass cap uv six four h z zr w wr zw iz iw)
  by_contra! high
  by_cases h : (∑ x∈R,d x)=3
  · exact three h
  · exact fourD (by omega)

#print axioms two_isolates_deficit_at_most_two
end Erdos23AdjacentNine.SquareThree
