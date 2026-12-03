import PairTriples17
/-! Five paired neighbourhoods and the eight remaining full singletons. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.PairCut17
open private N S symN fiberSum from Deficit85
open private Independent shift_into mask mask_add internal_sum volume_union volume_peel neighbor_independent
  FiveHighParts.induced_volume from AdjacentNine
open private tag_size from FourPairLows85
open private tag same_tag_neighbours complementary same_traces from NineteenPairs85
open PairTriples17
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Exact internal edge balance and parity of the single-contact count. -/
theorem five_pair_budget_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (types : (univ.image (fun i => G.neighborFinset i)).card=17) (p : V) (dp : G.degree p=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let B := univ.filter fun x => ∀ y,G.neighborFinset y=G.neighborFinset x → y=x
    let L := univ.filter fun x => G.degree x<8
    let P := Bᶜ
    let U := B\L
    let M := U.filter fun x => (G.neighborFinset x∩L).card=1
    let e := (G.induce (L : Set V)).edgeFinset.card
    let r := (G.induce (P : Set V)).edgeFinset.card
    let s := (G.induce (U : Set V)).edgeFinset.card
    4 ∣ r ∧ r+M.card=11+e+s ∧ (M.card=0 ∨ M.card=2 ∨ M.card=4) ∧ e≤4 := by
  classical
  intro B L P U M e r s
  have ht : 14≤(univ.image (N G)).card := by change (univ.image (N G)).card=17 at types; omega
  obtain ⟨pc,jc,pairs⟩ := FourFinish17.five_pairs_required_85 G sat order mass cap types p dp bad
  change P.card=10 at pc
  obtain ⟨lc,sub,_,_⟩ := ContactBudget85.low_contact_budget_85 G sat order mass cap ht p dp bad
  change L.card=4 at lc
  change L⊆B at sub
  have uc : U.card=8 := by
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
  have ul : (∑ v∈U,(mask G L v).card)+M.card=16 := by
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
  have account := (EighteenCut85.seventeen_types_frontier_85 G sat order mass cap types p dp bad).2.2.1
  let n := ∑ v∈P,(mask G L v).card
  change n+2*e+10=2*P.card+M.card at account
  have parity : 2 ∣ n := by
    refine ⟨∑ v∈L,(mask G D v).card,?_⟩
    rw [mul_sum]
    change (∑ v∈P,(mask G L v).card)=_
    rw [internal_sum G P L]; exact sum_congr rfl (fun v _ => twice v)
  have floor := (FourFinish85.remaining_five_six_85 G sat order mass cap ht bad).1
  have mc := FourTraceGraph17.exchange_class_bound G sat order mass cap floor bad
  change M.card≤((P.filter fun v => (mask G L v).card=1).image (N G)).card at mc
  have ub := (card_le_card (image_subset_image (filter_subset (fun v => (mask G L v).card=1) P) :
    (P.filter fun v => (mask G L v).card=1).image (N G)⊆P.image (N G))).trans_eq jc
  have tr := ((G.cliqueFree_induce_iff (L : Set V) 3).mpr sat.prop.cliqueFreeOn).card_edgeFinset_le (r:=2)
  rw [show Fintype.card (L : Set V)=4 from (Fintype.card_coe L).trans lc] at tr
  exact ⟨⟨_,scaled⟩,by omega,by omega,tr⟩

#print axioms five_pair_budget_85

/-- Flipping both twins across an independent eight-set gains at least four
edges if their common neighbourhood meets the set at most three times. -/
theorem four_hits_for_twins (mass : G.edgeFinset.card=85) (I T : Finset V)
    (ic : I.card=8) (ind : G.IsIndepSet (↑I : Set V)) (full : ∀ v∈I,G.degree v=8)
    (tc : T.card=2) (sep : Disjoint I T) (x : V) (dx : G.degree x=8)
    (rows : ∀ v∈T,G.neighborFinset v=G.neighborFinset x)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    4≤(G.neighborFinset x∩I).card := by
  classical
  have ii : Independent G I := fun v vm w wm adj => ind vm wm adj.ne adj
  have it : Independent G T := by
    intro v vm w wm adj
    have h : w∈G.neighborFinset v := (G.mem_neighborFinset _ _).mpr adj
    rw [(rows v vm).trans (rows w wm).symm] at h
    exact G.loopless.irrefl w ((G.mem_neighborFinset _ _).mp h)
  have start := independent_identity G I ii
  rw [sum_congr (s₁:=I) rfl full,sum_const,Nat.nsmul_eq_mul,ic,mass] at start
  have slide := shift_into G I T sep it
  have deg (v) (vm : v∈T) : G.degree v=8 := by
    rw [←G.card_neighborFinset_eq_degree,rows v vm,G.card_neighborFinset_eq_degree,dx]
  have same (v) (vm : v∈T) : (mask G I v).card=(mask G I x).card := by
    change (G.neighborFinset v∩I).card=_; rw [rows v vm]; rfl
  rw [sum_congr (s₁:=T) rfl deg,sum_congr (s₁:=T) rfl same,sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,tc] at slide
  have lo : 34<lossOn G univ (fun v => decide (v∈I∪T)) := by by_contra! h; exact bad ⟨_,h⟩
  change 4≤(mask G I x).card; omega

#print axioms four_hits_for_twins

/-- In the seventeen-type branch, independence of the full unique-neighbourhood
vertices forces the seventeen-edge cut. -/
theorem independent_singletons_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (types : (univ.image (fun v => G.neighborFinset v)).card=17) (p : V) (dp : G.degree p=5)
    (quiet : G.IsIndepSet (↑(univ.filter fun x => (∀ y,G.neighborFinset y=G.neighborFinset x → y=x) ∧ G.degree x=8) : Set V)) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let B := S G
  let L := univ.filter fun v => G.degree v<8
  let P := Bᶜ
  let J := P.image (N G)
  let U := B\L
  let M := U.filter fun v => (mask G L v).card=1
  let e := (G.induce (L : Set V)).edgeFinset.card
  let r := (G.induce (P : Set V)).edgeFinset.card
  let s := (G.induce (U : Set V)).edgeFinset.card
  have ht : 14≤(univ.image (N G)).card := by change (univ.image (N G)).card=17 at types; omega
  obtain ⟨pc,jc,pairs⟩ := FourFinish17.five_pairs_required_85 G sat order mass cap types p dp bad
  change P.card=10 at pc
  change J.card=5 at jc
  change ∀ Y∈J,(P.filter fun v => N G v=Y).card=2 at pairs
  obtain ⟨lc,sub,_,_⟩ := ContactBudget85.low_contact_budget_85 G sat order mass cap ht p dp bad
  change L.card=4 at lc
  change L⊆B at sub
  have uc : U.card=8 := by
    have h := card_compl_add_card B
    change P.card+B.card=Fintype.card V at h
    rw [show U=B\L from rfl,card_sdiff_of_subset sub,lc]; omega
  have full (x) (xl : x∉L) : G.degree x=8 := by
    have h := cap x; by_contra ne
    exact xl (mem_filter.mpr ⟨mem_univ _,by omega⟩)
  have fu (x) (xm : x∈U) := full x (mem_sdiff.mp xm).2
  have fp (x) (xm : x∈P) := full x (fun h => mem_compl.mp xm (sub h))
  have only (x) (xm : x∈U) : ∀ y,N G y=N G x → y=x := (mem_filter.mp (mem_sdiff.mp xm).1).2
  have ii : G.IsIndepSet (↑U : Set V) := by
    intro x xm y ym ne
    exact quiet (mem_filter.mpr ⟨mem_univ _,only x xm,fu x xm⟩) (mem_filter.mpr ⟨mem_univ _,only y ym,fu y ym⟩) ne
  have none (v) (vm : v∈U) : mask G U v=∅ := eq_empty_iff_forall_notMem.mpr
    (fun w wm => by
      have adj := (G.mem_neighborFinset _ _).mp (mem_inter.mp wm).1
      exact ii vm (mem_inter.mp wm).2 adj.ne adj)
  have sc : s=0 := by
    have h := FiveHighParts.induced_volume G U
    change (∑ v∈U,(mask G U v).card)=2*s at h
    rw [sum_eq_zero (fun v vm => by rw [none v vm,card_empty])] at h; omega
  let idx := Fintype.equivFinOfCardEq (α:=↥J) (show Fintype.card ↥J=5 by simpa using jc)
  let label (Y : Finset V) : Fin 5 := if h : Y∈J then idx ⟨Y,h⟩ else 0
  let f (v : V) := label (N G v)
  let Q (v : V) := (mask G P v).image f
  have inj : Set.InjOn label J := by
    intro a am b bm eq
    simp only [label,dif_pos (show a∈J from am),dif_pos (show b∈J from bm)] at eq
    exact congrArg Subtype.val (idx.injective eq)
  have elem (v) (vm : v∈P) := mem_image_of_mem (N G) vm
  have sees (v) (vp : v∈P) (x) : f v∈Q x ↔ v∈N G x := by
    constructor
    · intro h
      obtain ⟨w,wm,we⟩ := mem_image.mp h
      have eq := inj (elem w (mem_inter.mp wm).2) (elem v vp) we
      have xw := symN G (mem_inter.mp wm).1
      rw [eq] at xw; exact symN G xw
    · exact fun vx => mem_image_of_mem f (mem_inter.mpr ⟨vx,vp⟩)
  have twice (x) : (mask G P x).card=2*(Q x).card := by
    have eq : Q x=(tag G P x).image label := by simp only [Q,f,tag,Finset.image_image]; rfl
    rw [eq,card_image_of_injOn (inj.mono (show tag G P x⊆J from image_subset_image inter_subset_right))]
    exact tag_size G P x pairs
  have parts (x) : (mask G L x).card+(mask G U x).card+(mask G P x).card=G.degree x := by
    have h := mask_add G x B P disjoint_compl_right
    have k := mask_add G x L U (show Disjoint L U from disjoint_sdiff)
    rw [show L∪U=B from union_sdiff_of_subset sub] at k
    rw [show B∪P=univ from union_compl _,show mask G univ x=N G x by simp [mask],G.card_neighborFinset_eq_degree,k] at h
    exact h.symm
  have counts (x) (xm : x∈U) : (mask G L x).card=2 ∧ (Q x).card=3 := by
    have d := parts x
    rw [none x xm,card_empty,twice,fu x xm] at d
    have h := TripleContact85.one_or_two_contacts_at_five_85 G sat order mass cap ht p dp x (fu x xm) (only x xm) bad
    have eq : (N G x).filter (fun v => G.degree v<8)=mask G L x := by ext v; simp [L,mask]
    rw [eq] at h; omega
  have mc : M.card=0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr (fun x xm => by
    have lo := (counts x (mem_filter.mp xm).1).1
    have one : (mask G L x).card=1 := (mem_filter.mp xm).2
    omega))
  obtain ⟨div,bal,_,emax⟩ := five_pair_budget_85 G sat order mass cap types p dp bad
  change 4∣r at div
  change r+M.card=11+e+s at bal
  change e≤4 at emax
  have ec : e=1 := by omega
  have rc : r=12 := by omega
  have hit (v) (vp : v∈P) : 4≤(mask G U v).card := by
    let T := P.filter fun w => N G w=N G v
    have tc : T.card=2 := pairs _ (elem v vp)
    have sep : Disjoint U T := Finset.disjoint_left.mpr fun w wu wt => mem_compl.mp (mem_filter.mp wt).1 (mem_sdiff.mp wu).1
    exact four_hits_for_twins G mass U T uc ii fu tc sep v (fp v vp) (fun w wt => (mem_filter.mp wt).2) bad
  have split (x y) (xp : x∈P) (yp : y∈P) (adj : G.Adj x y) (v) (vu : v∈U) :
      opposite (Q v) (f x) (f y)=true := by
    have ds : Disjoint (mask G U x) (mask G U y) := Finset.disjoint_left.mpr fun z zx zy =>
      neighbor_independent G sat.prop z x y (symN G (mem_inter.mp zx).1) (symN G (mem_inter.mp zy).1) adj
    have cov : mask G U x∪mask G U y=U := eq_of_subset_of_card_le (union_subset inter_subset_right inter_subset_right)
      (by rw [card_union_of_disjoint ds,uc]; have h := hit x xp; have k := hit y yp; omega)
    have vIn := mem_union.mp (cov.symm ▸ vu)
    have no (vx : v∈N G x) (vy : v∈N G y) := neighbor_independent G sat.prop v x y (symN G vx) (symN G vy) adj
    unfold opposite
    rcases vIn with vx|vy
    · have a := (sees x xp v).mpr (symN G (mem_inter.mp vx).1)
      have b : f y∉Q v := fun m => no (mem_inter.mp vx).1 (symN G ((sees y yp v).mp m))
      simp [a,b]
    · have b := (sees y yp v).mpr (symN G (mem_inter.mp vy).1)
      have a : f x∉Q v := fun m => no (symN G ((sees x xp v).mp m)) (mem_inter.mp vy).1
      simp [a,b]
  have group (j : Fin 5) : (P.filter fun v => f v=j).card=2 := by
    let Y := idx.symm j
    have lj : label Y.val=j := by simp [label,Y]
    have eq : P.filter (fun v => f v=j)=P.filter (fun v => N G v=Y.val) := by
      ext v
      simp only [mem_filter]
      constructor
      · rintro ⟨vp,vj⟩; exact ⟨vp,inj (elem v vp) Y.property (vj.trans lj.symm)⟩
      · rintro ⟨vp,vr⟩; exact ⟨vp,by change label (N G v)=j; rw [vr,lj]⟩
    exact eq ▸ pairs Y.val Y.property
  let K := U.image Q
  have narrow : K.card≤2 := by
    by_contra! big
    obtain ⟨a,b,c,am,bm,cm,ab,ac,bc⟩ := Finset.two_lt_card_iff.mp big
    obtain ⟨x,xu,rfl⟩ := mem_image.mp am
    obtain ⟨y,yu,rfl⟩ := mem_image.mp bm
    obtain ⟨z,zu,rfl⟩ := mem_image.mp cm
    let a := Q x
    let b := Q y
    let c := Q z
    let bound := fun j => (partners a b c j).card
    have rowBound (v) (vp : v∈P) : (Q v).card≤bound (f v) := by
      apply card_le_card
      intro j jm
      obtain ⟨w,wm,rfl⟩ := mem_image.mp jm
      obtain ⟨wv,wp⟩ := mem_inter.mp wm
      have vw := (G.mem_neighborFinset _ _).mp wv
      exact mem_filter.mpr ⟨mem_univ _,by simp only [Bool.and_eq_true]; exact ⟨⟨split v w vp wp vw x xu,split v w vp wp vw y yu⟩,split v w vp wp vw z zu⟩⟩
    have sparse : (∑ j,bound j)≤4 := three_triples _ _ _ (counts x xu).2 (counts y yu).2 (counts z zu).2 ab ac bc
    have vol := FiveHighParts.induced_volume G P
    change (∑ v∈P,(mask G P v).card)=2*r at vol
    have maxRow := sum_le_sum (s:=P) (fun v vp => (twice v).le.trans (Nat.mul_le_mul_left 2 (rowBound v vp)))
    have rearr := sum_fiberwise_of_maps_to (s:=P) (t:=(univ : Finset (Fin 5))) (g:=f) (fun _ _ => mem_univ _) (fun v => bound (f v))
    have term (j : Fin 5) : (∑ v∈P.filter (fun v => f v=j),bound (f v))=2*bound j := by
      rw [sum_congr rfl (fun v vm => congrArg bound (mem_filter.mp vm).2),sum_const,Nat.nsmul_eq_mul,group]
    rw [sum_congr rfl (fun j _ => term j),←mul_sum] at rearr
    rw [←mul_sum,←rearr,vol,rc] at maxRow
    omega
  have account := (EighteenCut85.seventeen_types_frontier_85 G sat order mass cap types p dp bad).2.2.1
  change (∑ v∈P,(mask G L v).card)+2*e+10=2*P.card+M.card at account
  obtain ⟨v,vp,l,lm⟩ : ∃ v∈P,∃ l,l∈mask G L v := by
    by_contra! zero
    have sum := sum_eq_zero (s:=P) (f:=fun v => (mask G L v).card) (fun v vp =>
      card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr (zero v vp)))
    omega
  obtain ⟨lv,ll⟩ := mem_inter.mp lm
  let W := mask G U v
  have large : 4≤W.card := hit v vp
  have wu : W⊆U := inter_subset_right
  obtain ⟨w,ww⟩ := card_pos.mp (show 0<(U\W).card by
    have le := card_le_card (show insert l W⊆N G v from insert_subset lv inter_subset_left)
    have off : l∉W := fun m => (mem_sdiff.mp (wu m)).2 ll
    rw [card_insert_of_notMem off,G.card_neighborFinset_eq_degree,fp v vp] at le
    rw [card_sdiff_of_subset wu,uc]; omega)
  have wout : f v∉Q w := fun h => (mem_sdiff.mp ww).2 (mem_inter.mpr ⟨symN G ((sees v vp w).mp h),(mem_sdiff.mp ww).1⟩)
  have trace (x) (xm : x∈W) : f v∈Q x := (sees v vp x).mpr (symN G (mem_inter.mp xm).1)
  have uniform (x) (xm : x∈W) (y) (ym : y∈W) : Q x=Q y := by
    by_contra ne
    have big : 2<K.card := Finset.two_lt_card_iff.mpr ⟨Q x,Q y,Q w,mem_image_of_mem _ (wu xm),
      mem_image_of_mem _ (wu ym),mem_image_of_mem _ (mem_sdiff.mp ww).1,ne,
      fun eq => wout (eq ▸ trace x xm),fun eq => wout (eq ▸ trace y ym)⟩
    omega
  have distinct : Set.InjOn (mask G L) W := by
    intro x xm y ym low
    apply only y (wu ym) x
    ext z
    by_cases zl : z∈L
    · have eq := Finset.ext_iff.mp low z
      simpa [mask,zl] using eq
    by_cases zp : z∈P
    · rw [←sees z zp x,←sees z zp y,uniform x xm y ym]
    have zu : z∈U := mem_sdiff.mpr ⟨notMem_compl.mp zp,zl⟩
    have off (t) (tm : t∈W) : z∉N G t := fun h =>
      notMem_empty z (none t (wu tm) ▸ (mem_inter.mpr ⟨h,zu⟩ : z∈mask G U t))
    exact iff_of_false (off x xm) (off y ym)
  have into : W.image (mask G L)⊆(L.erase l).powersetCard 2 := by
    intro T tm
    obtain ⟨x,xm,rfl⟩ := mem_image.mp tm
    refine mem_powersetCard.mpr ⟨?_,(counts x (wu xm)).1⟩
    intro t im
    refine mem_erase.mpr ⟨?_,(mem_inter.mp im).2⟩
    rintro rfl
    exact neighbor_independent G sat.prop v x t (mem_inter.mp xm).1 lv ((G.mem_neighborFinset _ _).mp (mem_inter.mp im).1)
  have le := card_le_card into
  rw [card_image_of_injOn distinct,card_powersetCard,card_erase_of_mem ll,lc] at le
  change W.card≤3 at le
  omega

#print axioms independent_singletons_cut_85
end Erdos23AdjacentNine.PairCut17
