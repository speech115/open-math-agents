import TriplePairs18

/-! The low edges and single-contact vertices when the repeated rows form four pairs. -/
open Finset
namespace Erdos23AdjacentNine.FourPairLows85

-- An edge joining two degree-seven vertices needs at least four internal
-- incidences at its ends. Among the six possible low edges this leaves no
-- triangle-free three-edge pattern with internal degrees at most two.
private theorem low_pattern : ∀ a b c d e f : Bool,
    let A := a.toNat; let B := b.toNat; let C := c.toNat
    let D := d.toNat; let E := e.toNat; let F := f.toNat
    let dp := A + B + C; let di := A + D + E; let dj := B + D + F; let dk := C + E + F
    dp ≤ 2 → di ≤ 2 → dj ≤ 2 → dk ≤ 2 →
    4 * D ≤ di + dj → 4 * E ≤ di + dk → 4 * F ≤ dj + dk →
    A+B+D≤2 → A+C+E≤2 → B+C+F≤2 → D+E+F≤2 →
    dp + di + dj + dk ≠ 6 := by
  intro a b c d e f
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> norm_num

open scoped Classical
open private N S symN from Deficit85
open private mask mask_add internal_sum neighbor_independent FiveHighParts.induced_volume from AdjacentNine
open private edge edge_sum from FourSevens85
open private exchange from TriplePairs18
open private single_edge_on from SixSingletons85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem disj_on (tri : G.CliqueFree 3) (D : Finset V) {v w : V} (vw : G.Adj v w) :
    Disjoint (mask G D v) (mask G D w) := by
  classical
  apply Finset.disjoint_left.mpr
  intro z zv zw
  exact neighbor_independent G tri v w z ((G.mem_neighborFinset _ _).mpr vw) (mem_inter.mp zv).1
    ((G.mem_neighborFinset _ _).mp (mem_inter.mp zw).1)

/-- If ten vertices supply all external neighbours of the four lows, and
each one sees two lows, three low-low edges are impossible. -/
theorem no_three_edges_of_ten_double (tri : G.CliqueFree 3) (L U : Finset V) (p : V)
    (lc : L.card=4) (uc : U.card=10) (pl : p∈L) (dp : G.degree p=5)
    (seven : ∀ i∈L,i≠p → G.degree i=7) (dis : Disjoint L U)
    (cover : ∀ i∈L,G.neighborFinset i⊆L∪U) (two : ∀ x∈U,(G.neighborFinset x∩L).card=2) :
    (G.induce (L : Set V)).edgeFinset.card≠3 := by
  classical
  let q := fun i => (mask G L i).card
  let h := fun i => (mask G U i).card
  have account (i) (im : i∈L) : G.degree i=q i+h i := by
    have eq := mask_add G i L U dis
    rw [show mask G (L∪U) i=N G i from inter_eq_left.mpr (cover i im),G.card_neighborFinset_eq_degree] at eq
    exact eq
  have cap (i) (im : i∈L) : q i≤2 := by
    have z := account i im
    have qi : q i≤4 := (card_le_card (inter_subset_right : mask G L i⊆L)).trans_eq lc
    have floor : 5≤G.degree i := by
      by_cases eq : i=p
      · rw [eq,dp]
      · rw [seven i im eq]; decide
    obtain ⟨x,xm⟩ := card_pos.mp (show 0<(mask G U i).card by change 0<h i; omega)
    have dx := two x (mem_inter.mp xm).2
    have d := disj_on G tri L ((G.mem_neighborFinset _ _).mp (mem_inter.mp xm).1)
    have size := card_le_card (union_subset (inter_subset_right : mask G L i⊆L) (inter_subset_right : mask G L x⊆L))
    change (mask G L i∪mask G L x).card≤L.card at size
    change (mask G L x).card=2 at dx
    rw [card_union_of_disjoint d,lc] at size
    change q i+(mask G L x).card≤4 at size; omega
  have adjacent (i j) (im : i∈L) (jm : j∈L) (ip : i≠p) (jp : j≠p) :
      4*edge G i j≤q i+q j := by
    by_cases ij : G.Adj i j
    · have d := disj_on G tri U ij
      have size := card_le_card (union_subset (inter_subset_right : mask G U i⊆U) (inter_subset_right : mask G U j⊆U))
      change (mask G U i∪mask G U j).card≤U.card at size
      rw [card_union_of_disjoint d,uc] at size
      change h i+h j≤10 at size
      have zi := account i im
      have zj := account j jm
      rw [seven i im ip] at zi
      rw [seven j jm jp] at zj
      simp [edge,ij]; omega
    · simp [edge,ij]
  have triangle (i j k : V) : edge G i j+edge G i k+edge G j k≤2 := by
    by_cases ij : G.Adj i j <;> by_cases ik : G.Adj i k <;> by_cases jk : G.Adj j k <;>
      simp [edge, *]
    exact neighbor_independent G tri i j k ((G.mem_neighborFinset _ _).mpr ij) ((G.mem_neighborFinset _ _).mpr ik) jk
  obtain ⟨a,b,c,ab,ac,bc,rest⟩ := card_eq_three.mp (show (L.erase p).card=3 by rw [card_erase_of_mem pl,lc])
  have lm (x) (xm : x∈({a,b,c}:Finset V)) : x≠p ∧ x∈L := mem_erase.mp (rest.symm ▸ xm)
  obtain ⟨ap,al⟩ := lm a (by simp)
  obtain ⟨bp,bl⟩ := lm b (by simp)
  obtain ⟨cp,cl⟩ := lm c (by simp)
  have ldef : L={p,a,b,c} := by rw [←insert_erase pl,rest]
  have expand (v) : q v=edge G p v+edge G a v+edge G b v+edge G c v := by
    change (mask G L v).card=_
    rw [←edge_sum,ldef]
    simp [ap.symm,bp.symm,cp.symm,ab,ac,bc,Nat.add_assoc]
  have sym (i j : V) : edge G j i=edge G i j := by simp only [edge,G.adj_comm j i]
  have refl (i : V) : edge G i i=0 := by simp [edge]
  have ep : q p=edge G p a+edge G p b+edge G p c := by rw [expand,refl,sym p a,sym p b,sym p c,Nat.zero_add]
  have ea : q a=edge G p a+edge G a b+edge G a c := by rw [expand,refl,sym a b,sym a c,Nat.add_zero]
  have eb : q b=edge G p b+edge G a b+edge G b c := by rw [expand,refl,sym b c,Nat.add_zero]
  have ec : q c=edge G p c+edge G a c+edge G b c := by rw [expand,refl,Nat.add_zero]
  let bits := fun (i j : V) => decide (G.Adj i j)
  have val (i j) : (bits i j).toNat=edge G i j := by by_cases ij : G.Adj i j <;> simp [bits,edge,ij]
  have pat := low_pattern (bits p a) (bits p b) (bits p c) (bits a b) (bits a c) (bits b c)
  simp only [val,←ep,←ea,←eb,←ec] at pat
  have bound := pat (cap p pl) (cap a al) (cap b bl) (cap c cl)
    (adjacent a b al bl ap bp) (adjacent a c al cl ap cp) (adjacent b c bl cl bp cp)
    (by simpa only [←ep,←ea,←eb,←ec] using triangle p a b)
    (by simpa only [←ep,←ea,←eb,←ec] using triangle p a c)
    (by simpa only [←ep,←ea,←eb,←ec] using triangle p b c)
    (by simpa only [←ep,←ea,←eb,←ec] using triangle a b c)
  have volume := FiveHighParts.induced_volume G L
  change (∑ i∈L,q i)=2*(G.induce (L : Set V)).edgeFinset.card at volume
  have exactSum : (∑ i∈L,q i)=q p+q a+q b+q c := by
    rw [ldef]; simp [ap.symm,bp.symm,cp.symm,ab,ac,bc,Nat.add_assoc]
  rw [exactSum] at volume; omega

#print axioms no_three_edges_of_ten_double

/-- With only one low edge, an isolated low cannot see a single-contact
singleton or any of its two or more replacement vertices. -/
private theorem isolated_budget (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ i,G.degree i≤8)
    (floor : ∀ i,5≤G.degree i) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    (L : Finset V) (defL : L=univ.filter fun i => G.degree i<8)
    (one : (G.induce (L : Set V)).edgeFinset.card=1) (c : V) (cl : c∈L)
    (isolated : ∀ i∈L,¬G.Adj c i) :
    let U := S G\L
    let M := U.filter fun x => (mask G L x).card=1
    G.degree c+3*M.card≤U.card+(S G)ᶜ.card := by
  classical
  intro U M
  let P := (S G)ᶜ
  have full (x) (xm : x∈M) : G.degree x=8 := by
    have off := (mem_sdiff.mp (mem_filter.mp xm).1).2
    rw [defL] at off
    simp only [mem_filter,mem_univ,true_and,not_lt] at off
    exact (cap x).antisymm off
  have pick (x) : ∃ (i z : V) (T : Finset V),x∈M → i∈L ∧ z∈L ∧ G.Adj i z ∧ mask G L x={i} ∧
      2≤T.card ∧ T⊆P ∧ ∀ v∈T,mask G L v={z} ∧ N G v\L=N G x\L := by
    by_cases m : x∈M
    · obtain ⟨i,il,z,zl,iz,li,T,tc,ts,rows⟩ := exchange G sat order mass cap floor bad L defL x (full x m)
        (mem_filter.mp (mem_sdiff.mp (mem_filter.mp m).1).1).2 (mem_filter.mp m).2
      exact ⟨i,z,T,fun _ => ⟨il,zl,iz,li,tc,ts,rows⟩⟩
    · exact ⟨x,x,∅,fun h => (m h).elim⟩
  choose i z T spec using pick
  obtain ⟨a,_,b,_,ab,edgeLow⟩ := single_edge_on G L one
  have partner (l r s) (lm : l∈L) (rm : r∈L) (sm : s∈L) (rl : G.Adj r l) (sl : G.Adj s l) : r=s := by
    rcases (edgeLow r rm l lm).mp rl with ⟨ra,lb⟩|⟨rb,la⟩ <;>
      rcases (edgeLow s sm l lm).mp sl with ⟨sa,lb'⟩|⟨sb,la'⟩ <;> grind
  have separate : (↑M : Set V).PairwiseDisjoint T := by
    intro x xm y ym ne
    obtain ⟨ix,zx,xedge,xlow,_,_,xr⟩ := spec x xm
    obtain ⟨iy,zy,yedge,ylow,_,_,yr⟩ := spec y ym
    apply Finset.disjoint_left.mpr
    intro v vx vy
    have sameZ := singleton_inj.mp ((xr v vx).1.symm.trans (yr v vy).1)
    have sameI := partner (z x) (i x) (i y) zx ix iy xedge (sameZ.symm ▸ yedge)
    have rest := (xr v vx).2.symm.trans (yr v vy).2
    have lows : N G x∩L=N G y∩L := xlow.trans ((congrArg singleton sameI).trans ylow.symm)
    apply ne
    apply (mem_filter.mp (mem_sdiff.mp (mem_filter.mp ym).1).1).2 x
    calc
      N G x = (N G x\L)∪(N G x∩L) := (sdiff_union_inter ..).symm
      _ = (N G y\L)∪(N G y∩L) := by rw [rest,lows]
      _ = N G y := sdiff_union_inter ..
  let R := M.biUnion T
  have rp : R⊆P := biUnion_subset.mpr fun x xm => (spec x xm).2.2.2.2.2.1
  have lb : 2*M.card≤R.card := by
    have h := sum_le_sum (s:=M) (fun x xm => show 2≤(T x).card from (spec x xm).2.2.2.2.1)
    rw [sum_const,Nat.nsmul_eq_mul] at h
    rw [show R=M.biUnion T from rfl,card_biUnion separate,Nat.mul_comm]; exact h
  have avoids (x l r) (lr : G.Adj l r) (rl : r∈L) (row : mask G L x={l}) : x∉N G c := by
    intro xc
    have eq : c=l := mem_singleton.mp (row ▸ (mem_inter.mpr ⟨symN G xc,cl⟩ : c∈mask G L x))
    exact isolated r rl (eq ▸ lr)
  have outside : N G c⊆(U\M)∪(P\R) := by
    intro v m
    have vl : v∉L := fun h => isolated v h ((G.mem_neighborFinset _ _).mp m)
    by_cases vp : v∈P
    · apply mem_union_right; apply mem_sdiff.mpr; refine ⟨vp,?_⟩
      intro vr
      obtain ⟨x,xm,vt⟩ := mem_biUnion.mp vr
      obtain ⟨ix,_,xz,_,_,_,rt⟩ := spec x xm
      exact avoids v (z x) (i x) xz.symm ix (rt v vt).1 m
    · apply mem_union_left; apply mem_sdiff.mpr
      refine ⟨mem_sdiff.mpr ⟨notMem_compl.mp vp,vl⟩,?_⟩
      intro vm
      obtain ⟨_,zx,xz,row,_⟩ := spec v vm
      exact avoids v (i v) (z v) xz zx row m
  have lim := (card_le_card outside).trans (card_union_le _ _)
  have ms : M⊆U := filter_subset _ _
  rw [G.card_neighborFinset_eq_degree,card_sdiff_of_subset ms,card_sdiff_of_subset rp] at lim
  have hM := card_le_card ms
  have hR := card_le_card rp
  change G.degree c+3*M.card≤U.card+P.card; omega

set_option maxHeartbeats 1200000 in
/-- The number of low edges, the number of full singletons meeting one low,
and the incidences from repeated vertices to lows have five possible profiles. -/
theorem four_pair_incidence_profiles_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (types : (univ.image (fun i => G.neighborFinset i)).card=18) (p : V) (dp : G.degree p=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let B := univ.filter fun x => ∀ y,G.neighborFinset y=G.neighborFinset x → y=x
    let L := univ.filter fun x => G.degree x<8
    let M := (B\L).filter fun x => (G.neighborFinset x∩L).card=1
    let e := (G.induce (L : Set V)).edgeFinset.card
    let n := ∑ x∈Bᶜ,(G.neighborFinset x∩L).card
    (e=0 ∧ M.card=0 ∧ n=6) ∨ (e=1 ∧ M.card=0 ∧ n=4) ∨
    (e=1 ∧ M.card=2 ∧ n=6) ∨ (e=2 ∧ M.card=0 ∧ n=2) ∨ (e=2 ∧ M.card=2 ∧ n=4) := by
  classical
  intro B L M e n
  let P := Bᶜ
  let U := B\L
  have ht : 14≤(univ.image (N G)).card := by change (univ.image (N G)).card=18 at types; omega
  obtain ⟨pc,_,pairs⟩ := TriplePairs18.eighteen_only_pairs_85 G sat order mass cap types p dp bad
  change P.card=8 at pc
  obtain ⟨zero,rest⟩ := NineteenPairs85.eighteen_types_frontier_85 G sat order mass cap types p dp bad
  change e=0 → M.card=0 at zero
  have up : 2*e+M.card≤6 := by
    rcases rest with h|h
    · exact False.elim ((by omega : P.card≠7) h.1)
    · exact h.2.2.1
  obtain ⟨lc,sub,_,vol⟩ := ContactBudget85.low_contact_budget_85 G sat order mass cap ht p dp bad
  change L.card=4 at lc
  change L⊆B at sub
  change 2*e+2*U.card+n=26+M.card at vol
  have uc : U.card=10 := by
    have h := card_compl_add_card B
    change P.card+B.card=Fintype.card V at h
    rw [show U=B\L from rfl,card_sdiff_of_subset sub,lc]; omega
  obtain ⟨D,_,_,twice⟩ := OneTriple85.pair_representatives G P pairs
  have ns : n=2*(∑ l∈L,(mask G D l).card) := by
    change (∑ x∈P,(mask G L x).card)=_
    rw [internal_sum G P L]
    change (∑ l∈L,(G.neighborFinset l∩P).card)=_
    simp_rw [twice]; rw [mul_sum]; rfl
  have pl : p∈L := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have floor := (FourFinish85.remaining_five_six_85 G sat order mass cap ht bad).1
  have seven (i) (im : i∈L) (ne : i≠p) : G.degree i=7 := by
    obtain ⟨only,zero,_⟩ := TripleTwo85.minimum_five_remaining_85 G sat order mass cap ht p dp bad
    have no5 : G.degree i≠5 := fun m => ne (only i m)
    have no6 : G.degree i≠6 := fun m => notMem_empty i
      (card_eq_zero.mp zero ▸ (mem_filter.mpr ⟨mem_univ i,m⟩ : i∈univ.filter fun z => G.degree z=6))
    have lb := floor i
    have ub : G.degree i<8 := (mem_filter.mp im).2
    omega
  have no3 : e≠3 := by
    intro eq
    have mn : M.card=0 := by omega
    have nn : n=0 := by omega
    have miss (v) (vp : v∈P) : mask G L v=∅ := by
      have h := single_le_sum (f:=fun x => (mask G L x).card) (fun _ _ => Nat.zero_le _) vp
      change (mask G L v).card≤n at h
      exact card_eq_zero.mp (by omega)
    have cover (i) (im : i∈L) : N G i⊆L∪U := by
      intro v vm
      by_cases vl : v∈L
      · exact mem_union_left _ vl
      have off : v∉P := fun m => notMem_empty i (miss v m ▸
        (mem_inter.mpr ⟨symN G vm,im⟩ : i∈mask G L v))
      exact mem_union_right _ (mem_sdiff.mpr ⟨notMem_compl.mp off,vl⟩)
    have two (v) (vm : v∈U) : (mask G L v).card=2 := by
      have full : G.degree v=8 := by
        have h := cap v; by_contra no
        exact (mem_sdiff.mp vm).2 (mem_filter.mpr ⟨mem_univ _,by omega⟩)
      have h := TripleContact85.one_or_two_contacts_at_five_85 G sat order mass cap ht p dp v full
        (mem_filter.mp (mem_sdiff.mp vm).1).2 bad
      change 1≤_ ∧ _≤2 ∧ _ at h
      rw [show (N G v).filter (fun i => G.degree i<8)=mask G L v by ext i; simp [L,mask]] at h
      have off : (mask G L v).card≠1 := fun s => notMem_empty v
        (card_eq_zero.mp mn ▸ (mem_filter.mpr ⟨vm,s⟩ : v∈M))
      omega
    exact no_three_edges_of_ten_double G sat.prop L U p lc uc pl dp seven disjoint_sdiff cover two eq
  have few (one : e=1) : M.card≤3 := by
    obtain ⟨a,_,b,_,_,edgeLow⟩ := single_edge_on G L one
    let Z : Finset V := {p,a,b}
    have zc : Z.card≤3 := by
      have m := card_insert_le p ({a,b}:Finset V)
      have n := card_insert_le a ({b}:Finset V)
      rw [card_singleton] at n
      change (insert p ({a,b}:Finset V)).card≤3; omega
    obtain ⟨c,cl,off⟩ : ∃ c∈L,c∉Z := by
      by_contra! h
      have m := card_le_card (show L⊆Z from h)
      omega
    have cp : c≠p := fun eq => off (eq ▸ mem_insert_self _ _)
    have ca : c≠a := fun eq => off (eq ▸ mem_insert_of_mem (mem_insert_self _ _))
    have cb : c≠b := fun eq => off (eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    have isolated (i) (im : i∈L) (ci : G.Adj c i) : False := by
      rcases (edgeLow c cl i im).mp ci with h|h
      · exact ca h.1
      · exact cb h.1
    have bound := isolated_budget G sat order mass cap floor bad L rfl one c cl isolated
    change G.degree c+3*M.card≤U.card+P.card at bound
    rw [seven c cl cp] at bound
    omega
  by_cases h0 : e=0 <;> by_cases h1 : e=1 <;> omega

#print axioms four_pair_incidence_profiles_85

open private tag complementary same_traces from NineteenPairs85
open private fiberSum from Deficit85
open private volume_peel volume_union from AdjacentNine

private theorem tag_size (P : Finset V) (x : V)
    (pairs : ∀ Y∈P.image (N G),(P.filter fun v => N G v=Y).card=2) :
    (mask G P x).card=2*(tag G P x).card := by
  classical
  let T := mask G P x
  have two (Y) (ym : Y∈tag G P x) : (T.filter fun v => N G v=Y).card=2 := by
    obtain ⟨y,yt,rfl⟩ := mem_image.mp ym
    have eq : T.filter (fun v => N G v=N G y)=P.filter (fun v => N G v=N G y) := by
      apply Subset.antisymm (filter_subset_filter _ inter_subset_right)
      intro v vm
      obtain ⟨vp,row⟩ := mem_filter.mp vm
      have xy := symN G (mem_inter.mp yt).1
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨symN G (row.symm ▸ xy),vp⟩,row⟩
    rw [eq]; exact pairs _ (mem_image_of_mem _ (mem_inter.mp yt).2)
  have count := fiberSum G T
  change (∑ Y∈tag G P x,(T.filter fun v => N G v=Y).card)=T.card at count
  rw [sum_congr rfl two,sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at count
  exact count.symm

/-- With double low contacts and four repeated pairs, the induced graph on
full singletons is independent or has at least six edges. -/
theorem six_edges_or_independent (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (B L : Finset V) (lc : L.card=4) (sub : L⊆B)
    (unique : ∀ x∈B,∀ y,G.neighborFinset y=G.neighborFinset x → y=x)
    (full : ∀ x∈B\L,G.degree x=8)
    (two : ∀ x∈B\L,(G.neighborFinset x∩L).card=2)
    (jc : (Bᶜ.image (fun v => G.neighborFinset v)).card=4)
    (pairs : ∀ Y∈Bᶜ.image (fun v => G.neighborFinset v),(Bᶜ.filter fun x => G.neighborFinset x=Y).card=2) :
    let U := B\L
    G.IsIndepSet (↑U : Set V) ∨ 6≤(G.induce (U : Set V)).edgeFinset.card := by
  classical
  intro U
  let P := Bᶜ
  let J := P.image (N G)
  let Q := tag G P
  let H := mask G U
  change J.card=4 at jc
  change ∀ x∈U,(mask G L x).card=2 at two
  have deg (x) (xm : x∈U) : (H x).card+2*(Q x).card=6 := by
    have part := mask_add G x L U (show Disjoint L U from disjoint_sdiff)
    rw [show L∪U=B from union_sdiff_of_subset sub,two x xm] at part
    have whole := mask_add G x B P disjoint_compl_right
    rw [show B∪P=univ from union_compl _,show (mask G univ x).card=G.degree x by simp [mask],
      full x xm,part,tag_size G P x pairs] at whole
    change 8=2+(H x).card+2*(Q x).card at whole; omega
  have inJ (x) : Q x⊆J := image_subset_image inter_subset_right
  have dis (x y) (xy : G.Adj x y) : Disjoint (Q x) (Q y) := by
    apply Finset.disjoint_left.mpr
    intro Y mx my
    obtain ⟨a,ax,ar⟩ := mem_image.mp mx
    obtain ⟨b,by',br⟩ := mem_image.mp my
    have xa := symN G (mem_inter.mp ax).1
    rw [ar.trans br.symm] at xa
    exact neighbor_independent G sat.prop b x y xa (symN G (mem_inter.mp by').1) xy
  by_cases big : ∃ x∈U,4≤(H x).card
  · right
    obtain ⟨x,xm,large⟩ := big
    have sum := sum_le_sum (s:=H x) (fun y (ym : y∈H x) => show 2≤(H y).card by
      have m : x∈H y := mem_inter.mpr ⟨symN G (mem_inter.mp ym).1,xm⟩
      have pos := card_pos.mpr (show (H y).Nonempty from ⟨x,m⟩)
      have eq := deg y (mem_inter.mp ym).2; omega)
    rw [sum_const,Nat.nsmul_eq_mul] at sum
    have lim := sum_le_sum_of_subset (f:=fun y => (H y).card) (insert_subset xm (inter_subset_right : H x⊆U))
    have off : x∉H x := fun m => G.loopless.irrefl x ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)
    change (∑ y∈insert x (H x),(H y).card)≤∑ y∈U,(H y).card at lim
    rw [sum_insert off] at lim
    have total := FiveHighParts.induced_volume G U
    change (∑ y∈U,(H y).card)=2*(G.induce (U : Set V)).edgeFinset.card at total
    omega
  · left
    have small (x) (xm : x∈U) : (H x).card<4 := Nat.lt_of_not_ge (fun m => big ⟨x,xm,m⟩)
    have counts (x y) (xm : x∈U) (ym : y∈U) (xy : G.Adj x y) : (H x).card=2 ∧ (Q x).card=2 := by
      have pos := card_pos.mpr (show (H x).Nonempty from ⟨y,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy,ym⟩⟩)
      have hi := small x xm; have eq := deg x xm; omega
    intro x xm y ym _ xy
    have ⟨hc,qc⟩ := counts x y xm ym xy
    have known (v) (vm : v∈H x) : Q v=J\Q x := by
      have xv := (G.mem_neighborFinset _ _).mp (mem_inter.mp vm).1
      have vc := (counts v x (mem_inter.mp vm).2 xm xv.symm).2
      apply eq_of_subset_of_card_le _ (by rw [card_sdiff_of_subset (inJ x),jc,qc,vc])
      intro t tm
      exact mem_sdiff.mpr ⟨inJ v tm,fun tx => Finset.disjoint_left.mp (dis x v xv) tx tm⟩
    obtain ⟨v,w,ne,eq⟩ := card_eq_two.mp hc
    have vm : v∈H x := eq.symm ▸ mem_insert_self _ _
    have wm : w∈H x := eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    have low (a) (am : a∈H x) := complementary G sat.prop L lc
      ((G.mem_neighborFinset _ _).mp (mem_inter.mp am).1) (two x xm) (two a (mem_inter.mp am).2)
    exact ne (same_traces G sat B L lc two unique (mem_inter.mp vm).2 (mem_inter.mp wm).2
      ((low v vm).trans (low w wm).symm) ((known v vm).trans (known w wm).symm))

#print axioms six_edges_or_independent

/-- Edge counts inside the repeated vertices and the full singletons, including
the stronger lower bounds when all full singletons have two low neighbours. -/
theorem four_pair_internal_edges_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (types : (univ.image (fun i => G.neighborFinset i)).card=18) (p : V) (dp : G.degree p=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let B := univ.filter fun x => ∀ y,G.neighborFinset y=G.neighborFinset x → y=x
    let L := univ.filter fun x => G.degree x<8
    let P := Bᶜ
    let U := B\L
    let M := U.filter fun x => (G.neighborFinset x∩L).card=1
    let e := (G.induce (L : Set V)).edgeFinset.card
    let r := (G.induce (P : Set V)).edgeFinset.card
    let s := (G.induce (U : Set V)).edgeFinset.card
    4 ∣ r ∧ 4≤r ∧ s+e=1+M.card+r ∧ (M.card=0 → 8≤r ∧ 6≤s) := by
  classical
  intro B L P U M e r s
  have ht : 14≤(univ.image (N G)).card := by change (univ.image (N G)).card=18 at types; omega
  obtain ⟨pc,jc,pairs⟩ := TriplePairs18.eighteen_only_pairs_85 G sat order mass cap types p dp bad
  change P.card=8 at pc
  obtain ⟨lc,sub,_,_⟩ := ContactBudget85.low_contact_budget_85 G sat order mass cap ht p dp bad
  change L.card=4 at lc
  change L⊆B at sub
  have uc : U.card=10 := by
    have h := card_compl_add_card B
    change P.card+B.card=Fintype.card V at h
    rw [show U=B\L from rfl,card_sdiff_of_subset sub,lc]; omega
  have full (x) (xl : x∉L) : G.degree x=8 := by
    have h := cap x; by_contra no
    exact xl (mem_filter.mpr ⟨mem_univ _,by omega⟩)
  have contacts (x) (xm : x∈U) : 1≤(mask G L x).card ∧ (mask G L x).card≤2 := by
    have h := TripleContact85.one_or_two_contacts_at_five_85 G sat order mass cap ht p dp x
      (full x (mem_sdiff.mp xm).2) (mem_filter.mp (mem_sdiff.mp xm).1).2 bad
    change 1≤_ ∧ _≤2 ∧ _ at h
    rw [show (N G x).filter (fun i => G.degree i<8)=mask G L x by ext i; simp [L,mask]] at h
    exact ⟨h.1,h.2.1⟩
  obtain ⟨D,_,scaled,twice⟩ := OneTriple85.pair_representatives G P pairs
  change r=4*(G.induce (D : Set V)).edgeFinset.card at scaled
  let n := ∑ v∈P,(mask G L v).card
  have limits : e≤2 ∧ n≤6 := by
    have h := four_pair_incidence_profiles_85 G sat order mass cap types p dp bad
    change (e=0 ∧ M.card=0 ∧ n=6) ∨ (e=1 ∧ M.card=0 ∧ n=4) ∨ (e=1 ∧ M.card=2 ∧ n=6) ∨
      (e=2 ∧ M.card=0 ∧ n=2) ∨ (e=2 ∧ M.card=2 ∧ n=4) at h
    omega
  have alpha := Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad
  have positive : 0<r := by
    obtain ⟨l,lm,miss⟩ : ∃ l∈L,mask G P l=∅ := by
      by_contra! all
      have lb := sum_le_sum (s:=L) (fun l lm => show 2≤(mask G P l).card by
        have pos := card_pos.mpr (all l lm)
        have h := twice l
        change (mask G P l).card=2*(mask G D l).card at h; omega)
      rw [sum_const,Nat.nsmul_eq_mul,lc,internal_sum G L P] at lb
      change 4*2≤n at lb; omega
    by_contra! zero
    have pv := FiveHighParts.induced_volume G P
    change (∑ i∈P,(mask G P i).card)=2*r at pv
    have ind : G.IsIndepSet (↑(insert l P) : Set V) := by
      intro x xm y ym ne xy
      rcases mem_insert.mp xm with rfl|xp
      · rcases mem_insert.mp ym with rfl|yp
        · exact ne rfl
        · exact notMem_empty y (miss ▸ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy,yp⟩ : y∈mask G P x))
      · rcases mem_insert.mp ym with rfl|yp
        · exact notMem_empty x (miss ▸ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy.symm,xp⟩ : x∈mask G P y))
        · have lb := single_le_sum (f:=fun v => (mask G P v).card) (fun _ _ => Nat.zero_le _) xp
          have pos := card_pos.mpr (show (mask G P x).Nonempty from ⟨y,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy,yp⟩⟩)
          omega
    have lim := ind.card_le_indepNum.trans_eq alpha
    have off : l∉P := fun m => mem_compl.mp m (sub lm)
    rw [card_insert_of_notMem off,pc] at lim; omega
  have ul : (∑ v∈U,(mask G L v).card)+M.card=20 := by
    have eq := sum_congr (s₁:=U) rfl (fun v (vm : v∈U) => show
      (mask G L v).card+(if (mask G L v).card=1 then 1 else 0)=2 by
        have h := contacts v vm; split <;> omega)
    rw [sum_add_distrib,sum_boole,Nat.cast_id,sum_const,Nat.nsmul_eq_mul,uc] at eq
    exact eq
  have lp := FiveHighParts.induced_volume G L
  have up := FiveHighParts.induced_volume G U
  have pp := FiveHighParts.induced_volume G P
  change (∑ v∈L,(mask G L v).card)=2*e at lp
  change (∑ v∈U,(mask G U v).card)=2*s at up
  change (∑ v∈P,(mask G P v).card)=2*r at pp
  have inner := volume_union G L U (show Disjoint L U from disjoint_sdiff)
  rw [show L∪U=B from union_sdiff_of_subset sub,lp,up] at inner
  have total := volume_peel G B P disjoint_compl_right
  rw [show B∪P=univ from union_compl _,pp,inner] at total
  simp_rw [show ∀ v,(mask G univ v).card=G.degree v by intro v; simp [mask]] at total
  rw [G.sum_degrees_eq_twice_card_edges,mass,
    sum_congr (s₁:=P) rfl (fun v (vm : v∈P) => full v (fun h => mem_compl.mp vm (sub h))),
    sum_const,Nat.nsmul_eq_mul,pc] at total
  have identity : s+e=1+M.card+r := by omega
  refine ⟨⟨_,scaled⟩,by omega,identity,?_⟩
  intro none
  have two (x) (xm : x∈U) : (mask G L x).card=2 := by
    have h := contacts x xm
    have off : (mask G L x).card≠1 := fun z => notMem_empty x (card_eq_zero.mp none ▸ (mem_filter.mpr ⟨xm,z⟩ : x∈M))
    omega
  rcases six_edges_or_independent G sat B L lc sub (fun _ m => (mem_filter.mp m).2)
    (fun x xm => full x (mem_sdiff.mp xm).2) two jc pairs with ind|bound
  · have lim := ind.card_le_indepNum.trans_eq alpha
    change U.card≤8 at lim; omega
  · change 6≤s at bound
    exact ⟨by omega,bound⟩

#print axioms four_pair_internal_edges_85

end Erdos23AdjacentNine.FourPairLows85
