import FourLeaf

/-! Four edges on six common nonneighbours. An isolate of full degree
forces a deficient neighbour. Two isolates rule out spending all four
units of degree deficit inside the residual. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SquareIsolates
open private mask mask_add mask_disjoint Independent independent_zero neighbor_independent
  volume_union internal_sum FiveHighParts.induced_volume from AdjacentNine
open private HubStar.root_sizes HubStar.touches from HubStar
open private SixCycleCut.nonedge_common from SixCycleCut
open private FourBlocks.frame FourBlocks.row_size FourBlocks.vertex from FourBlocks
open private IsolateBoxes.triple IsolateBoxes.overlap from IsolateBoxes
open private Broom.pieces from Broom
open private DenseThirteen.holes from Thirteen
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem alpha_four (R : Finset V) (six : R.card=6)
    (four : (G.induce (R:Set V)).edgeFinset.card=4)
    (subcubic : ∀ x∈R,(mask G R x).card≤3) (I : Finset V) (sub : I⊆R)
    (free : Independent G I) : I.card≤4 := by
  classical
  by_contra! large
  obtain ⟨J,ji,five⟩ := exists_subset_card_eq (show 5≤I.card from large)
  have jr := ji.trans sub
  have size := card_sdiff_of_subset jr
  rw [six,five] at size
  obtain ⟨p,eq⟩ := card_eq_one.mp (show (R\J).card=1 from size)
  have pm : p∈R\J := eq ▸ mem_singleton_self p
  have cover : J∪{p}=R := by rw [←eq,union_sdiff_of_subset jr]
  have vol := volume_union G J {p} (disjoint_singleton_right.mpr (mem_sdiff.mp pm).2)
  have volume : (∑ x∈R,(mask G R x).card)=2*_ := FiveHighParts.induced_volume G R
  rw [cover,volume,four,independent_zero G J
    (fun x xm y ym => free x (ji xm) y (ji ym))] at vol
  simp [mask] at vol
  have bound := card_le_card (inter_subset_inter_left (s:=G.neighborFinset p) jr)
  have lim := subcubic p (mem_sdiff.mp pm).1
  change (G.neighborFinset p∩R).card≤3 at lim
  omega

private theorem no_full_isolate (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let W := A∪B
    let R := Wᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=4 →
    (∀ I⊆R,Independent G I → I.card≤4) →
    ∀ z∈R,mask G R z=∅ → G.degree z=8 →
    (∀ x∈G.neighborFinset z,G.degree x=8) → False := by
  classical
  intro A B W R six four alpha z zr iso dz clean
  let N := G.neighborFinset z
  have nsize : N.card=8 := (G.card_neighborFinset_eq_degree _).trans dz
  have sep : Disjoint A B := by simpa [A,B,mask] using mask_disjoint G sat.prop univ uv
  have account (x) : (mask G A x).card+(mask G B x).card+(mask G R x).card=G.degree x := by
    have h := mask_add G x W R (show Disjoint W R from disjoint_compl_right)
    rw [show W∪R=univ from union_compl _,show W=A∪B from rfl,mask_add G x A B sep] at h
    simpa [mask] using h.symm
  have residual (x) : (mask G R x).card≤4 := alpha _ inter_subset_right fun i im j jm =>
    neighbor_independent G sat.prop x i j (mem_inter.mp im).1 (mem_inter.mp jm).1
  have sides := account z
  rw [iso,card_empty,add_zero,dz] at sides
  obtain ⟨du,dv⟩ := HubStar.root_sizes G sat.prop order cap uv six
  have ac : A.card=8 := (G.card_neighborFinset_eq_degree _).trans du
  have bc : B.card=8 := (G.card_neighborFinset_eq_degree _).trans dv
  have apos := HubStar.touches G sat uv zr
  have rev : z∈(B∪A)ᶜ := by rwa [union_comm]
  have bpos := HubStar.touches G sat uv.symm rev
  have onside (r x : V) (xr : x∈G.neighborFinset r) : mask G (G.neighborFinset r) x=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y ym
    exact neighbor_independent G sat.prop r x y xr (mem_inter.mp ym).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1)
  have bound (X : Finset V) (sz : X.card=8) (x : V) (xz : x∈N)
      (count : (mask G X x).card+(mask G R x).card=G.degree x) :
      mask G X z⊆X\G.neighborFinset x ∧ (X\G.neighborFinset x).card≤4 := by
    have sub : mask G X z⊆X\G.neighborFinset x := fun y ym => mem_sdiff.mpr ⟨(mem_inter.mp ym).2,
      fun yx => neighbor_independent G sat.prop z x y xz (mem_inter.mp ym).1 ((G.mem_neighborFinset _ _).mp yx)⟩
    have h := card_sdiff_add_card_inter X (G.neighborFinset x)
    rw [inter_comm,sz] at h
    change _+(mask G X x).card=8 at h
    have := residual x
    rw [clean x xz] at count
    exact ⟨sub,by omega⟩
  have fromA (x) (xm : x∈mask G A z) := bound B bc x (mem_inter.mp xm).1 (by
    have h := account x
    rwa [onside u x (mem_inter.mp xm).2,card_empty,zero_add] at h)
  have fromB (x) (xm : x∈mask G B z) := bound A ac x (mem_inter.mp xm).1 (by
    have h := account x
    rwa [onside v x (mem_inter.mp xm).2,card_empty,add_zero] at h)
  obtain ⟨a,am⟩ := card_pos.mp apos
  obtain ⟨b,bm⟩ := card_pos.mp bpos
  have la := (card_le_card (fromB b bm).1).trans (fromB b bm).2
  have lb := (card_le_card (fromA a am).1).trans (fromA a am).2
  have closed (S T : Finset V) (ts : 4≤(mask G T z).card)
      (h : ∀ x∈mask G S z,mask G T z⊆T\G.neighborFinset x ∧ (T\G.neighborFinset x).card≤4)
      (r : V) (meet : (mask G S r∩mask G S z).Nonempty) : mask G T r⊆mask G T z := by
    obtain ⟨x,xm⟩ := meet
    obtain ⟨sub,lim⟩ := h x (mem_inter.mp xm).2
    have eq := eq_of_subset_of_card_le sub (lim.trans ts)
    intro t tm
    rw [eq]
    exact mem_sdiff.mpr ⟨(mem_inter.mp tm).2,fun xt => neighbor_independent G sat.prop r x t
      (mem_inter.mp (mem_inter.mp xm).1).1 (mem_inter.mp tm).1 ((G.mem_neighborFinset _ _).mp xt)⟩
  have conf (r) (rm : r∈R) : mask G W r⊆N := by
    by_cases eq : r=z
    · subst r; exact inter_subset_left
    change G.neighborFinset z∩R=∅ at iso
    have rz : ¬G.Adj z r := fun e => notMem_empty _ (iso ▸ (mem_inter.mpr
      ⟨(G.mem_neighborFinset _ _).mpr e,rm⟩ : r∈G.neighborFinset z∩R))
    obtain ⟨x,rx,zx⟩ := SixCycleCut.nonedge_common G sat eq (fun e => rz e.symm)
    have xw : x∈W := by
      by_contra no
      exact notMem_empty _ (iso ▸ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr zx,mem_compl.mpr no⟩ : x∈G.neighborFinset z∩R))
    have hit (S : Finset V) (xs : x∈S) : (mask G S r∩mask G S z).Nonempty := ⟨x,mem_inter.mpr
      ⟨mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr rx,xs⟩,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr zx,xs⟩⟩⟩
    have flip (S : Finset V) (non : 0<(mask G S r).card) (h : mask G S r⊆mask G S z) :
        (mask G S r∩mask G S z).Nonempty := by
      obtain ⟨t,tm⟩ := card_pos.mp non
      exact ⟨t,mem_inter.mpr ⟨tm,h tm⟩⟩
    have nextB := closed A B (by omega) fromA r
    have nextA := closed B A (by omega) fromB r
    have both : mask G A r⊆mask G A z ∧ mask G B r⊆mask G B z := by
      rcases mem_union.mp xw with xA|xB
      · have t := nextB (hit A xA)
        exact ⟨nextA (flip B (HubStar.touches G sat uv.symm (by rwa [union_comm] : r∈(B∪A)ᶜ)) t),t⟩
      · have t := nextA (hit B xB)
        exact ⟨t,nextB (flip A (HubStar.touches G sat uv rm) t)⟩
    intro t tm
    rcases mem_union.mp (mem_inter.mp tm).2 with a|b
    · exact (mem_inter.mp (both.1 (mem_inter.mpr ⟨(mem_inter.mp tm).1,a⟩))).1
    · exact (mem_inter.mp (both.2 (mem_inter.mpr ⟨(mem_inter.mp tm).1,b⟩))).1
  let d (x : V) := 8-G.degree x
  have total := sum_congr (s₁:=(univ : Finset V)) rfl fun i _ => Nat.sub_add_cancel (cap i)
  rw [sum_add_distrib,G.sum_degrees_eq_twice_card_edges,mass,sum_const,card_univ,order,Nat.nsmul_eq_mul] at total
  have pay := sum_le_sum_of_subset (f:=d) (subset_univ R)
  change (∑ x∈R,d x)≤∑ x,(8-G.degree x) at pay
  have row (r) : (mask G W r).card+(mask G R r).card+d r=8 := by
    have h := mask_add G r W R (show Disjoint W R from disjoint_compl_right)
    rw [show W∪R=univ from union_compl _] at h
    simp only [mask,inter_univ,G.card_neighborFinset_eq_degree] at h
    have t := Nat.sub_add_cancel (cap r)
    dsimp only [d,mask]; omega
  have tally := sum_congr (s₁:=R) rfl fun r _ => row r
  have volume : (∑ x∈R,(mask G R x).card)=2*_ := FiveHighParts.induced_volume G R
  simp only [sum_add_distrib,volume,four,sum_const,six,Nat.nsmul_eq_mul] at tally
  have small := sum_le_sum (s:=R) (f:=fun r => (mask G W r).card) (g:=fun r => (mask G N r).card)
    fun r rm => card_le_card (fun _ tm => mem_inter.mpr ⟨(mem_inter.mp tm).1,conf r rm tm⟩)
  rw [internal_sum G R N] at small
  have lim := sum_le_sum (s:=N) (f:=fun r => (mask G R r).card) (g:=fun _ => 4) (fun r _ => residual r)
  rw [sum_const,nsize,Nat.nsmul_eq_mul] at lim
  omega

/-- In a counterexample with four residual edges, every isolated vertex
of ambient degree eight has a neighbour of strictly smaller degree. -/
theorem deficient_neighbour_of_isolate (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=4 → (¬∃ c : V → Bool,lossOn G univ c≤34) →
    ∀ z∈R,G.neighborFinset z∩R=∅ → G.degree z=8 → ∃ x∈G.neighborFinset z,G.degree x<8 := by
  classical
  intro R six four bad z zr iso dz
  have frontier := FourLeaf.sparse_or_isolated_subcubic G sat order mass cap uv six bad
  have sc := (frontier.resolve_left (by change ¬(G.induce (R:Set V)).edgeFinset.card≤3; omega)).2.2
  by_contra! clean
  exact no_full_isolate G sat order mass cap uv six four (alpha_four G R six four sc) z zr iso dz
    (fun x xm => Nat.le_antisymm (cap x) (clean x xm))

#print axioms deficient_neighbour_of_isolate

-- A three-by-three rectangle meeting two separated blocks in at least
-- one coordinate each leaves at least three cells outside the blocks.
private theorem separated (a b c d : ℕ) (x : a+c≤3) (y : b+d≤3)
    (first : 0<a+b) (second : 0<c+d) : a*b+c*d≤6 := by
  have ub := Nat.mul_le_mul (show c≤3-a by omega) (show d≤3-b by omega)
  have ha : a≤3 := by omega
  have hb : b≤3 := by omega
  interval_cases a <;> interval_cases b <;> simp_all <;> omega

private theorem area_lower (a b : ℕ) (lo : 6≤a+b) (hi : max a b≤4) : 8≤a*b := by
  have ha := (Nat.le_max_left a b).trans hi
  have hb := (Nat.le_max_right a b).trans hi
  interval_cases a <;> omega

/-- If two of the six common nonneighbours are isolated and four edges
remain among the six, putting all four deficit units there gives a cut
of the whole graph losing at most seventeen edges. -/
theorem two_isolates_deficit_four_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=4 → (∑ x∈R,(8-G.degree x))=4 →
    ∀ z∈R,∀ w∈R,z≠w → G.neighborFinset z∩R=∅ → G.neighborFinset w∩R=∅ →
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro R six four allD z zr w wr zw isoZ isoW
  by_contra bad
  let A := G.neighborFinset u
  let B := G.neighborFinset v
  let a (x : V) := (mask G A x).card
  let b (x : V) := (mask G B x).card
  let k (x : V) := (mask G R x).card
  let d (x : V) := 8-G.degree x
  let P : Finset V := {z,w}
  have pr : P⊆R := insert_subset zr (singleton_subset_iff.mpr wr)
  have isin (t) (tm : t∈P) : G.neighborFinset t∩R=∅ := by
    rcases mem_insert.mp tm with rfl|e
    · exact isoZ
    · exact mem_singleton.mp e ▸ isoW
  have off (t) (tm : t∈P) (x) (xm : x∈R) : ¬G.Adj t x := fun e =>
    notMem_empty _ (isin t tm ▸ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,xm⟩ : x∈G.neighborFinset t∩R))
  have frontier := FourLeaf.sparse_or_isolated_subcubic G sat order mass cap uv six bad
  have sc := (frontier.resolve_left (by change ¬(G.induce (R:Set V)).edgeFinset.card≤3; omega)).2.2
  have alpha := alpha_four G R six four sc
  have bounds (x) (xm : x∈R) : k x≤2 := by
    let K := mask G R x
    have dis : Disjoint P K := Finset.disjoint_left.mpr fun t tm tk =>
      off t tm x xm ((G.mem_neighborFinset _ _).mp (mem_inter.mp tk).1).symm
    have i := alpha (P∪K) (union_subset pr inter_subset_right) (by
      intro s sm t tm adj
      rcases mem_union.mp sm with sp|sk
      · exact off s sp t (union_subset pr inter_subset_right tm) adj
      rcases mem_union.mp tm with tp|tk
      · exact off t tp s (mem_inter.mp sk).2 adj.symm
      exact neighbor_independent G sat.prop x s t (mem_inter.mp sk).1 (mem_inter.mp tk).1 adj)
    rw [card_union_of_disjoint dis,show P.card=2 from card_pair zw] at i
    change 2+k x≤4 at i
    omega
  have total := sum_congr (s₁:=(univ : Finset V)) rfl fun i _ => Nat.sub_add_cancel (cap i)
  rw [sum_add_distrib,G.sum_degrees_eq_twice_card_edges,mass,sum_const,card_univ,order,Nat.nsmul_eq_mul] at total
  have totalD : (∑ x,d x)=4 := by dsimp only [d]; omega
  have ext (x) (xm : x∉R) : G.degree x=8 := by
    have h := sum_le_sum_of_subset (f:=d) (subset_univ (insert x R))
    rw [sum_insert xm,totalD,show (∑ x∈R,d x)=4 from allD] at h
    have := cap x
    change 8-G.degree x+4≤4 at h
    omega
  obtain ⟨g,proper⟩ := (FiveFringe.sparse_bipartite_necessary G sat order mass.ge cap uv six bad).2
  have pivot (x) (xm : x∈R) : 4+d x+2*max (a x) (b x)≤12 := by
    have fail := fun h => bad (SixSeven.six_vertex_attachment_cut G sat.prop cap uv six x xm
      ⟨g,fun i im j jm ij => proper i (mem_erase.mp im).2 j (mem_erase.mp jm).2 ij⟩ h)
    change ¬21≤2*(G.induce (R:Set V)).edgeFinset.card+(∑ i∈R,d i)+d x+2*max (a x) (b x) at fail
    rw [four,show (∑ x∈R,d x)=4 from allD] at fail
    omega
  obtain ⟨holes,rows⟩ := FourBlocks.frame G sat order mass.ge cap uv six four bad
  change (DenseThirteen.holes G A B).card+(∑ i∈R,d i)≤22 at holes
  rw [show (∑ x∈R,d x)=4 from allD] at holes
  have size (x) (xm : x∈R) : a x+b x+d x+k x=8 := FourBlocks.row_size (rows x xm)
  have isolated (t) (tm : t∈P) : 2≤d t ∧ a t=b t := by
    have non : G.degree t≠8 := by
      intro full
      obtain ⟨x,tx,dx⟩ := deficient_neighbour_of_isolate G sat order mass cap uv six four bad t (pr tm) (isin t tm) full
      have nw : x∉R := fun m => off t tm x m ((G.mem_neighborFinset _ _).mp tx)
      exact Nat.not_lt_of_ge (ext x nw).ge dx
    have zero : k t=0 := congrArg card (isin t tm)
    have hi := pivot t (pr tm)
    have lo := size t (pr tm)
    have := Nat.le_max_left (a t) (b t)
    have := Nat.le_max_right (a t) (b t)
    have pos : 0<d t := by dsimp only [d]; have := cap t; omega
    omega
  have zm : z∈P := mem_insert_self _ _
  have wm : w∈P := mem_insert_of_mem (mem_singleton_self _)
  have cost := sum_le_sum_of_subset (f:=d) pr
  rw [show (∑ x∈P,d x)=d z+d w from sum_pair zw,show (∑ x∈R,d x)=4 from allD] at cost
  obtain ⟨zd,balanced⟩ := isolated z zm
  obtain ⟨wd,_⟩ := isolated w wm
  have az : a z=3 := by have := size z zr; have zero : k z=0 := congrArg card isoZ; omega
  have bz : b z=3 := by omega
  have fat (x) (xm : x∈R) (xp : x∉P) : 8≤a x*b x := by
    have sub := sum_le_sum_of_subset (f:=d) (insert_subset xm pr)
    rw [sum_insert xp,show (∑ x∈P,d x)=d z+d w from sum_pair zw,show (∑ x∈R,d x)=4 from allD] at sub
    have hi := pivot x xm
    have sz := size x xm
    have k2 := bounds x xm
    exact area_lower _ _ (by omega) (by omega)
  obtain ⟨p,pm,q,qm,pq⟩ : ∃ p∈R,∃ q∈R,G.Adj p q := by
    by_contra! edgeless
    have h := independent_zero G R edgeless
    have volume : (∑ x∈R,(mask G R x).card)=2*_ := FiveHighParts.induced_volume G R
    rw [volume,four] at h
    contradiction
  have fp := fat p pm (fun m => off p m q qm pq)
  have fq := fat q qm (fun m => off q m p pm pq.symm)
  let h (S : Finset V) (t : V) := (mask G S t∩mask G S z).card
  have meet (t) (tm : t∈R) (ne : t≠z) : 0<h A t+h B t := by
    obtain ⟨j,tj,zj⟩ := SixCycleCut.nonedge_common G sat ne (fun e => off z zm t tm e.symm)
    have jw : j∈A∪B := by by_contra n; exact off z zm j (mem_compl.mpr n) zj
    have hit (S : Finset V) (js : j∈S) : 0<h S t := card_pos.mpr ⟨j,mem_inter.mpr
      ⟨mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr tj,js⟩,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr zj,js⟩⟩⟩
    rcases mem_union.mp jw with ja|jb
    · have := hit A ja; omega
    · have := hit B jb; omega
  have hp := meet p pm (fun e => off z zm q qm (e ▸ pq))
  have hq := meet q qm (fun e => off z zm p pm (e ▸ pq.symm))
  have left := Broom.pieces (J:=mask G A z) (mask_disjoint G sat.prop A pq)
  have right := Broom.pieces (J:=mask G B z) (mask_disjoint G sat.prop B pq)
  change h A p+h A q≤a z at left
  change h B p+h B q≤b z at right
  rw [az] at left
  rw [bz] at right
  have bound := separated _ _ _ _ left right hp hq
  have rect := IsolateBoxes.triple G sat.prop A B z p q
  simp only [if_pos pq,Nat.add_zero,IsolateBoxes.overlap,inter_comm (mask G A z),inter_comm (mask G B z)] at rect
  change a z*b z+a p*b p+a q*b q≤(DenseThirteen.holes G A B).card+h A p*h B p+h A q*h B q at rect
  rw [az,bz] at rect
  omega

#print axioms two_isolates_deficit_four_cut
end Erdos23AdjacentNine.SquareIsolates
