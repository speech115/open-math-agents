import ClawBudget
import ClawProfiles

/-! The six common nonneighbours of adjacent roots cannot span three
edges in a counterexample at density 86. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.ClawCut
open Broom (Counts)
open ClawProfiles (Isolate width price fits overlapOK allFail switchFails)
open private Independent mask mask_add mask_disjoint neighbor_independent independent_zero volume_peel
  FiveHighParts.induced_volume from AdjacentNine
open private HubStar.touches from HubStar
open private SixCycleCut.nonedge_common from SixCycleCut
open private SixIsolateCut.holes_sum from SixIsolateCut
open private DenseThirteen.holes from Thirteen
open private IsolateBoxes.triple IsolateBoxes.overlap from IsolateBoxes
open private ComponentCut.orientation_lower from ComponentCut
open private Broom.pieces from Broom
open private ClawProfiles.charge from ClawProfiles

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem side_charge (ht : G.CliqueFree 3) (cap : ∀ x,G.degree x≤8) {u v : V} (uv : G.Adj u v) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let R := (A∪B)ᶜ
    ∀ h z w : V, (∀ t∈R,t=h ∨ t=z ∨ t=w ∨ G.Adj h t) →
    let X := mask G A h
    let Y := mask G B h
    let p (t : V) := (X∩mask G A t).card
    let q (t : V) := (Y∩mask G B t).card
    ClawProfiles.charge X.card Y.card (mask G B z).card (p z) (q z)≤
      (∑ x∈X,(8-G.degree x))+p w := by
  classical
  intro A B R h z w cover X Y p q
  have compat (t : V) : (X∩G.neighborFinset t).card=p t := by
    apply congrArg Finset.card
    ext x
    simp only [X,mask,mem_inter]; tauto
  have c := ClawBudget.hub_overlap_charge G ht cap uv h z w cover
  change (X∩G.neighborFinset z).card*((Y∪mask G B z).card-2)+
    (X.card-(X∩G.neighborFinset z).card)*(Y.card-1)≤_+(X∩G.neighborFinset w).card at c
  rw [compat,compat] at c
  have eq := card_union_add_card_inter Y (mask G B z)
  change _+q z=_ at eq
  rw [show (Y∪mask G B z).card=Y.card+(mask G B z).card-q z by omega] at c
  exact c

private theorem switch_lower (ht : G.CliqueFree 3) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let R := (A∪B)ᶜ
    ∀ h∈R,(∀ x∈R,∀ y∈R,G.Adj x y → x=h ∨ y=h) → ∀ z : V,
    let J := mask G A z\G.neighborFinset h
    let n := (mask G A z).card-(mask G A h∩mask G A z).card
    18+2*(n*(mask G B z).card)≤(mask G B h).card+
      (∑ x∈R.erase h,(mask G A x).card)+8*n+∑ x∈J,(8-G.degree x) := by
  classical
  intro A B R h hr center z J n
  obtain ⟨c,cut⟩ := ClawBudget.neighborhood_switch G ht cap uv h hr center z
  have overlap : mask G A z∩G.neighborFinset h=mask G A h∩mask G A z := by
    ext x; simp only [mask,mem_inter]; tauto
  have cards := card_sdiff_add_card_inter (mask G A z) (G.neighborFinset h)
  rw [overlap] at cards
  have num : J.card=n := by dsimp only [n]; change J.card+_=_ at cards; omega
  change lossOn G univ c+4*(J.card*(mask G B z).card)≤
    2*((mask G B h).card+(∑ x∈R.erase h,(mask G A x).card)+8*J.card+∑ x∈J,(8-G.degree x)) at cut
  rw [num] at cut
  have lb : 34<lossOn G univ c := by by_contra! no; exact bad ⟨c,no⟩
  omega

set_option maxHeartbeats 2000000 in
/-- At 86 edges and maximum degree eight, the three-edge case among the six
common nonneighbours of two adjacent vertices always admits the target cut. -/
theorem three_edges_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=3 → ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro R six three
  by_contra bad
  let A := G.neighborFinset u
  let B := G.neighborFinset v
  let a (x : V) := mask G A x
  let b (x : V) := mask G B x
  let d (x : V) := 8-G.degree x
  let D := ∑ x∈R,d x
  let r (x : V) : Counts := ⟨(a x).card,(b x).card,d x⟩
  obtain ⟨h,hr,center⟩ := ResidualPath.three_edges_force_star G sat order mass cap uv six three bad
  change ∀ x∈R,∀ y∈R,G.Adj x y → x=h ∨ y=h at center
  let I := R.erase h
  let L := mask G R h
  have lc : L.card=3 := by
    have eq := volume_peel G I {h} (disjoint_singleton_right.mpr (notMem_erase h R))
    have ind : Independent G I := fun x xm y ym edge =>
      (center x (mem_of_mem_erase xm) y (mem_of_mem_erase ym) edge).elim (ne_of_mem_erase xm) (ne_of_mem_erase ym)
    have sing : Independent G {h} := by intro x xm y ym; rw [mem_singleton.mp xm,mem_singleton.mp ym]; exact G.loopless.irrefl _
    have vol : (∑ t∈R,(mask G R t).card)=2*(G.induce (R:Set V)).edgeFinset.card := FiveHighParts.induced_volume G R
    rw [show I∪{h}=R by rw [union_singleton,insert_erase hr],independent_zero G _ sing,
      independent_zero G _ ind,sum_singleton,vol,three] at eq
    change _+0=0+2*L.card at eq; omega
  have sep : Disjoint A B := by simpa [A,B,mask] using mask_disjoint G sat.prop univ uv
  have vu : (G.neighborFinset v∪G.neighborFinset u)ᶜ=R := by rw [union_comm]
  have parts (x : V) : (r x).a+(r x).b+(r x).d+(mask G R x).card=8 := by
    have eq := mask_add G x (A∪B) R (show Disjoint (A∪B) R from disjoint_compl_right)
    rw [show (A∪B)∪R=univ from union_compl _,mask_add G x A B sep] at eq
    change (G.neighborFinset x∩univ).card=(r x).a+(r x).b+(mask G R x).card at eq
    rw [inter_univ,G.card_neighborFinset_eq_degree] at eq
    have dd : (r x).d+G.degree x=8 := Nat.sub_add_cancel (cap x)
    omega
  obtain ⟨z,zr,w,wr,zw,iz,iw⟩ := IsolateWidth.two_isolates_necessary G sat order mass cap uv six bad
  have outside (x : V) (iso : G.neighborFinset x∩R=∅) : x≠h ∧ x∉L := by
    constructor
    · rintro rfl
      change L=∅ at iso
      have := lc
      rw [iso,card_empty] at this; omega
    · intro xm
      have adj := (G.mem_neighborFinset _ _).mp (mem_inter.mp xm).1
      exact notMem_empty _ (iso ▸ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr adj.symm,hr⟩ : h∈G.neighborFinset x∩R))
  obtain ⟨zh,zl⟩ := outside z iz
  obtain ⟨wh,wl⟩ := outside w iw
  have hl : h∉L := fun m => G.loopless.irrefl h ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)
  have hzmem : h∉insert z (insert w L) := by simp only [mem_insert]; tauto
  have zwmem : z∉insert w L := by simp only [mem_insert]; tauto
  have cover : insert h (insert z (insert w L))=R := by
    apply eq_of_subset_of_card_le (insert_subset hr (insert_subset zr (insert_subset wr inter_subset_right)))
    change R.card≤(insert h (insert z (insert w L))).card
    rw [card_insert_of_notMem hzmem,card_insert_of_notMem zwmem,card_insert_of_notMem wl,lc,six]
  have casesR (x : V) (xm : x∈R) : x=h ∨ x=z ∨ x=w ∨ x∈L := by
    simpa only [mem_insert] using (cover.symm ▸ xm : x∈insert h (insert z (insert w L)))
  obtain ⟨i,j,k,ij,ik,jk,leaves⟩ := card_eq_three.mp lc
  have inside (x : V) (xm : x∈L) : x∈R := (mem_inter.mp xm).2
  have members : i∈L ∧ j∈L ∧ k∈L := by rw [leaves]; simp
  have sumL (F : V → ℕ) : (∑ x∈L,F x)=F i+F j+F k := by
    rw [leaves]; simp [ij,ik,jk,add_assoc]
  have sumI (F : V → ℕ) : (∑ x∈I,F x)=F z+F w+F i+F j+F k := by
    have ee : I=insert z (insert w L) := by
      change R.erase h=_; rw [←cover,erase_insert hzmem]
    rw [ee,sum_insert zwmem,sum_insert wl,sumL]; omega
  have sumR (F : V → ℕ) : (∑ x∈R,F x)=F h+F z+F w+F i+F j+F k := by
    rw [←cover,sum_insert hzmem,sum_insert zwmem,sum_insert wl,sumL]; omega
  let p (x : V) := (a h∩a x).card
  let q (x : V) := (b h∩b x).card
  let iso (x : V) : Isolate := ⟨r x,p x,q x⟩
  have overlaps (x : V) (xh : x≠h) (empty : mask G R x=∅) : overlapOK (r h) (iso x) := by
    change G.neighborFinset x∩R=∅ at empty
    obtain ⟨t,xt,ht⟩ := SixCycleCut.nonedge_common G sat xh (fun e => notMem_empty _
      (empty ▸ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,hr⟩ : h∈mask G R x)))
    have side : t∈A∪B := by by_contra no; exact notMem_empty _ (empty ▸
      (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xt,mem_compl.mpr no⟩ : t∈mask G R x))
    have pos (S : Finset V) (m : t∈S) : 0<(mask G S h∩mask G S x).card :=
      card_pos.mpr ⟨t,mem_inter.mpr ⟨mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ht,m⟩,
        mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xt,m⟩⟩⟩
    refine ⟨le_min (card_le_card inter_subset_left) (card_le_card inter_subset_right),
      le_min (card_le_card inter_subset_left) (card_le_card inter_subset_right),?_⟩
    exact (mem_union.mp side).elim (fun m => Nat.add_pos_left (pos A m) _) (fun m => Nat.add_pos_right _ (pos B m))
  have leafRow (x : V) (xm : x∈L) : (r x).a+(r x).b+(r x).d=7 := by
    have xh := ne_of_mem_of_not_mem xm hl
    have one : mask G R x={h} := by
      ext y
      constructor
      · intro m
        exact mem_singleton.mpr ((center _ (inside _ xm) _ (mem_inter.mp m).2
          ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)).resolve_left xh)
      · intro m; rw [mem_singleton.mp m]
        exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp xm).1).symm,hr⟩
    have eq := parts x
    rw [one,card_singleton] at eq
    omega
  have ac : A.card≤8 := by simpa [A] using cap u
  have bc : B.card≤8 := by simpa [B] using cap v
  have account := SixFringe.root_pair_accounting G sat.prop cap uv
  change (∑ x∈A,(B\G.neighborFinset x).card)+_+_+_=A.card*B.card+8*R.card at account
  rw [←SixIsolateCut.holes_sum,six,three,mass] at account
  change (DenseThirteen.holes G A B).card+D+86+3=_ at account
  have holes : (DenseThirteen.holes G A B).card+D≤23 := by have := Nat.mul_le_mul ac bc; omega
  have rectangles (l : V) (lm : l∈L) (x : V) : fits D (r h) (iso x) (r l) := by
    have e := (G.mem_neighborFinset _ _).mp (mem_inter.mp lm).1
    have pair (S : Finset V) (root : V) (rm : root∈S) (sz : S.card≤8)
        (miss : ∀ t∈R,¬G.Adj t root) : (mask G S h).card+(mask G S l).card≤7 := by
      have sub (t : V) (tr : t∈R) : mask G S t⊆S.erase root := fun y ym =>
        mem_erase.mpr ⟨fun eq => miss t tr (eq ▸ (G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1),(mem_inter.mp ym).2⟩
      have bound := card_le_card (union_subset (sub h hr) (sub l (inside _ lm)))
      rw [card_union_of_disjoint (mask_disjoint G sat.prop S e),card_erase_of_mem rm] at bound; omega
    have geo := IsolateBoxes.triple G sat.prop A B x h l
    simp only [if_pos e,Nat.add_zero,IsolateBoxes.overlap,inter_comm (mask G A x),inter_comm (mask G B x)] at geo
    change (r x).a*(r x).b+(r h).a*(r h).b+(r l).a*(r l).b ≤
      (DenseThirteen.holes G A B).card+p x*q x+(a l∩a x).card*(b l∩b x).card at geo
    have piecesA := Broom.pieces (J:=a x) (mask_disjoint G sat.prop A e)
    have piecesB := Broom.pieces (J:=b x) (mask_disjoint G sat.prop B e)
    change p x+(a l∩a x).card≤(r x).a at piecesA
    change q x+(b l∩b x).card≤(r x).b at piecesB
    have ua : (a l∩a x).card≤min (r l).a ((r x).a-p x) := le_min (card_le_card inter_subset_left) (by omega)
    have ub : (b l∩b x).card≤min (r l).b ((r x).b-q x) := le_min (card_le_card inter_subset_left) (by omega)
    refine ⟨pair A v ((G.mem_neighborFinset _ _).mpr uv) ac ?_,pair B u ((G.mem_neighborFinset _ _).mpr uv.symm) bc ?_,?_⟩
    · exact fun t tr adj => (mem_compl.mp tr) (mem_union_right _ ((G.mem_neighborFinset _ _).mpr adj.symm))
    · exact fun t tr adj => (mem_compl.mp tr) (mem_union_left _ ((G.mem_neighborFinset _ _).mpr adj.symm))
    · have area := Nat.mul_le_mul ua ub
      change (r h).a*(r h).b+(r l).a*(r l).b+(r x).a*(r x).b+D≤23+p x*q x+
        min (r l).a ((r x).a-p x)*min (r l).b ((r x).b-q x)
      omega
  let da := ∑ t∈a h,d t
  let db := ∑ t∈b h,d t
  let P := price (r h) (iso z) (iso w)
  have shared (x y : V) (cov : ∀ t∈R,t=h ∨ t=x ∨ t=y ∨ G.Adj h t) :
      ClawProfiles.charge (r h).a (r h).b (r x).b (p x) (q x)≤da+p y ∧
      ClawProfiles.charge (r h).b (r h).a (r x).a (q x) (p x)≤db+q y := by
    exact ⟨side_charge G sat.prop cap uv h x y cov,
      side_charge G sat.prop cap uv.symm h x y (fun t tm => cov t (vu ▸ tm))⟩
  have cov (t : V) (tm : t∈R) : t=h ∨ t=z ∨ t=w ∨ G.Adj h t :=
    (casesR t tm).imp_right (Or.imp_right (Or.imp_right fun lt => (G.mem_neighborFinset _ _).mp (mem_inter.mp lt).1))
  have priceBound : P≤da+db := by
    have e1 := shared z w cov
    have e2 := shared w z (fun t tm => by have := cov t tm; tauto)
    apply Nat.add_le_add (max_le _ _) (max_le _ _)
    · exact Nat.sub_le_iff_le_add.mpr e1.1
    · exact Nat.sub_le_iff_le_add.mpr e2.1
    · exact Nat.sub_le_iff_le_add.mpr e1.2
    · exact Nat.sub_le_iff_le_add.mpr e2.2
  have total : (∑ t,d t)=4 := by
    have eq := sum_congr (s₁:=(univ : Finset V)) rfl fun t _ => Nat.sub_add_cancel (cap t)
    rw [sum_add_distrib,G.sum_degrees_eq_twice_card_edges,mass,sum_const,card_univ,order,Nat.nsmul_eq_mul] at eq
    change (∑ t,d t)+_=_ at eq; omega
  have free (J : Finset V) (side : J⊆A∪B) (no : Disjoint J (G.neighborFinset h)) :
      D+P+(∑ t∈J,d t)≤4 := by
    have ah : a h⊆G.neighborFinset h := inter_subset_left
    have bh : b h⊆G.neighborFinset h := inter_subset_left
    have st : Disjoint (a h) (b h) := sep.mono inter_subset_right inter_subset_right
    have au : a h∪b h⊆A∪B := union_subset_union inter_subset_right inter_subset_right
    have rs : Disjoint R (a h∪b h) := (show Disjoint R (A∪B) from disjoint_compl_left).mono_right au
    have rj : Disjoint R J := (show Disjoint R (A∪B) from disjoint_compl_left).mono_right side
    have sj : Disjoint (a h∪b h) J := no.symm.mono_left (union_subset ah bh)
    have bill := sum_le_sum_of_subset (f:=d) (subset_univ ((R∪(a h∪b h))∪J))
    rw [sum_union (disjoint_union_left.mpr ⟨rj,sj⟩),sum_union rs,sum_union st,total] at bill
    change D+(da+db)+_≤4 at bill
    omega
  have budget : D+P≤4 := by simpa using free ∅ (empty_subset _) (Finset.disjoint_empty_left ..)
  let la := (r i).a+(r j).a+(r k).a
  let lb := (r i).b+(r j).b+(r k).b
  have moved (x : V) : switchFails (4-D-P) ((r h).b+(r z).a+(r w).a+la) ((r h).a+(r z).b+(r w).b+lb) (iso x) := by
    have expense (S : Finset V) (ss : S⊆A∪B) :
        (∑ t∈(S\G.neighborFinset h),d t)≤4-D-P := by
      have c := free (S\G.neighborFinset h) (sdiff_subset.trans ss) (disjoint_left.mpr fun _ m n => (mem_sdiff.mp m).2 n)
      omega
    have ea := expense (a x) (inter_subset_right.trans subset_union_left)
    have eb := expense (b x) (inter_subset_right.trans subset_union_right)
    have costA := switch_lower G sat.prop cap uv bad h hr center x
    have costB := switch_lower G sat.prop cap uv.symm bad h (vu.symm ▸ hr)
      (fun t tm s sm adj => center t (vu ▸ tm) s (vu ▸ sm) adj) x
    change 18+2*(((r x).a-p x)*(r x).b)≤(r h).b+(∑ t∈I,(r t).a)+8*((r x).a-p x)+∑ t∈a x\G.neighborFinset h,d t at costA
    rw [vu] at costB
    change 18+2*(((r x).b-q x)*(r x).a)≤(r h).a+(∑ t∈I,(r t).b)+8*((r x).b-q x)+∑ t∈b x\G.neighborFinset h,d t at costB
    rw [sumI] at costA costB
    change 18+2*(((r x).a-p x)*(r x).b)≤_+8*((r x).a-p x)+(4-D-P) ∧
      18+2*(((r x).b-q x)*(r x).a)≤_+8*((r x).b-q x)+(4-D-P)
    dsimp only [la,lb]
    omega
  have orient (s : Bool) : 18≤width (iso z)+width (iso w)+
      (if s then (r h).a+lb else (r h).b+la) := by
    let g (t : V) := if t=h then s else if t=z ∨ t=w then decide ((r t).a≤(r t).b) else !s
    let cost (t : V) := if g t then (r t).a else (r t).b
    have gh : g h=s := by simp [g]
    have gl (t : V) (tm : t∈L) : g t=(!s) := by
      simp [g,ne_of_mem_of_not_mem tm hl,ne_of_mem_of_not_mem tm zl,ne_of_mem_of_not_mem tm wl]
    have proper (x : V) (xr : x∈R) (y : V) (yr : y∈R) (adj : G.Adj x y) : g x≠g y := by
      rcases center x xr y yr adj with rfl|rfl
      · rw [gh,gl y (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr adj,yr⟩)]; cases s <;> decide
      · rw [gh,gl x (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr adj.symm,xr⟩)]; cases s <;> decide
    have cheap (x : V) (xh : x≠h) (m : x=z ∨ x=w) : cost x=width (iso x) := by
      simp [cost,g,xh,m,width,iso,Nat.min_def]
    have bound := ComponentCut.orientation_lower G sat.prop uv bad g proper
    change 18≤∑ x∈R,cost x at bound
    rw [sumR,cheap z zh (Or.inl rfl),cheap w wh (Or.inr rfl)] at bound
    simp only [cost,gh,gl i members.1,gl j members.2.1,gl k members.2.2] at bound
    cases s <;> simp [la,lb] at bound ⊢ <;> omega
  have ordinary : 18≤width (iso z)+width (iso w)+min ((r h).a+lb) ((r h).b+la) := by
    have a1 := orient true
    have b1 := orient false
    simp only [if_true,if_false,Bool.false_eq_true] at a1 b1
    omega
  have forbids := ClawProfiles.no_failing_profile D (r h) (iso z) (iso w) (r i) (r j) (r k)
  apply forbids (by omega) _ _ _ (leafRow _ members.1) (leafRow _ members.2.1) (leafRow _ members.2.2)
    _ (overlaps z zh iz) (overlaps w wh iw) _ budget _
  · refine ⟨ordinary,moved z,moved w⟩
  · have hh := parts h; change _+L.card=8 at hh; omega
  · have eq := parts z; change mask G R z=∅ at iz
    rw [iz,card_empty] at eq; exact Nat.add_zero _ ▸ eq
  · have eq := parts w; change mask G R w=∅ at iw
    rw [iw,card_empty] at eq; exact Nat.add_zero _ ▸ eq
  · have pp (t : V) (tr : t∈R) : 0<(r t).a ∧ 0<(r t).b :=
      ⟨HubStar.touches G sat uv tr,HubStar.touches G sat uv.symm (vu.symm ▸ tr)⟩
    intro x xm
    change x∈[r h,r z,r w,r i,r j,r k] at xm
    simp only [List.mem_cons,List.not_mem_nil] at xm
    rcases xm with rfl|rfl|rfl|rfl|rfl|rfl|no
    · exact pp _ hr
    · exact pp _ zr
    · exact pp _ wr
    · exact pp _ (inside _ members.1)
    · exact pp _ (inside _ members.2.1)
    · exact pp _ (inside _ members.2.2)
    · exact no.elim
  · exact (sumR d).symm
  · intro l lm
    simp only [List.mem_cons,List.not_mem_nil] at lm
    rcases lm with rfl|rfl|rfl|no
    · exact ⟨rectangles _ members.1 z,rectangles _ members.1 w⟩
    · exact ⟨rectangles _ members.2.1 z,rectangles _ members.2.1 w⟩
    · exact ⟨rectangles _ members.2.2 z,rectangles _ members.2.2 w⟩
    · exact no.elim

#print axioms three_edges_cut

/-- Every pair of adjacent roots with six common nonneighbours in a
counterexample at density 86 leaves at most two edges among those six. -/
theorem at_most_two_residual_edges (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 → (¬∃ c : V → Bool,lossOn G univ c≤34) → (G.induce (R:Set V)).edgeFinset.card≤2 := by
  intro R six bad
  have bound := TreeOverlap.at_most_three_residual_edges G sat order mass cap uv six bad
  have no : (G.induce (R:Set V)).edgeFinset.card≠3 := fun eq => bad (three_edges_cut G sat order mass cap uv six eq)
  change (G.induce (R:Set V)).edgeFinset.card≤3 at bound
  omega

#print axioms at_most_two_residual_edges

end Erdos23AdjacentNine.ClawCut
