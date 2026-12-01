import SixCover

/-! Two three-neighbor centers in a six-edge residual graph. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine
open private mask Independent neighbor_independent mask_add mask_disjoint residual_clean_twin
  residual_edge_frame independent_zero volume_peel star_of_no_matching from AdjacentNine
open private FiveHighParts.induced_volume from AdjacentNine
open private meets_two_edges tight_edge_witness central_edge_count from FiveResidual
open private two_exceptions center_needs_two from SixCover
open private central_row from FiveCenters
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem cover_volume (F S : Finset V) (sub : S⊆F)
    (cover : ∀ i∈F,∀ j∈F,G.Adj i j → i∈S ∨ j∈S) :
    2*(G.induce (F:Set V)).edgeFinset.card + (∑ i∈S,(mask G S i).card) = 2*∑ i∈S,(mask G F i).card := by
  classical
  have free : Independent G (F\S) := fun i im j jm ij =>
    (cover i (mem_sdiff.mp im).1 j (mem_sdiff.mp jm).1 ij).elim (mem_sdiff.mp im).2 (mem_sdiff.mp jm).2
  have h := volume_peel G (F\S) S sdiff_disjoint
  rw [sdiff_union_of_subset sub,independent_zero G _ free,zero_add] at h
  have e : (∑ i∈F,(mask G F i).card)=2*(G.induce (F:Set V)).edgeFinset.card := FiveHighParts.induced_volume G F
  rwa [e] at h

set_option maxHeartbeats 1000000 in
/-- Exactly six residual edges at deficit two must all meet two nonadjacent
three-valent residual vertices in any counterexample. -/
theorem adjacent_sevens_six_three_centers_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let J := fun x => G.neighborFinset x∩F
    (G.induce (F:Set V)).edgeFinset.card=6 → (∑ x∈F,(8-G.degree x))=2 →
    ∃ s∈F,∃ t∈F,s≠t ∧ ¬G.Adj s t ∧ (J s).card=3 ∧ (J t).card=3 ∧
      ∀ i∈F,∀ j∈F,G.Adj i j → i=s ∨ i=t ∨ j=s ∨ j=t := by
  classical
  intro F J size df
  let L := F.filter (fun i => G.degree i<8)
  have lc := (two_exceptions G F df).1
  change L.card≤2 at lc
  have fc := (residual_edge_frame G sat.prop order cap uv du dv).1
  change F.card=8 at fc
  have subc (x) (xf : x∈F) : (J x).card≤3 := by
    by_contra! h
    exact bad (adjacent_sevens_six_hub_cut_86 G sat order mass cap uv du dv size df x xf h)
  have matching : ∃ a∈F,∃ b∈F,∃ g∈F,∃ h∈F,G.Adj a b ∧ G.Adj g h ∧ Disjoint ({a,b}:Finset V) {g,h} := by
    by_contra! no
    obtain ⟨z,zf,cov⟩ := star_of_no_matching G sat.prop F (card_pos.mp (by omega)) no
    have h := cover_volume G F {z} (singleton_subset_iff.mpr zf)
      (fun i im j jm ij => by simpa only [mem_singleton] using cov i im j jm ij)
    rw [size,sum_singleton] at h
    have k := subc z zf
    change (J z).card≤3 at k
    change 2*6+_=2*(J z).card at h
    omega
  obtain ⟨a,af,b,bf,g,gf,h,hf,ab,gh,dis⟩ := matching
  have strict (i) (im : i∈F) (j) (jm : j∈F) (ij : G.Adj i j) :
      5≤(J i).card+(8-G.degree i)+((J j).card+(8-G.degree j)) := by
    have floor := (residual_edge_frame G sat.prop order cap uv du dv).2.2.2.2 i im j jm ij
    change 4≤(J i).card+(8-G.degree i)+((J j).card+(8-G.degree j)) at floor
    by_contra! small
    obtain ⟨r,ri,nr,avoid⟩ := tight_edge_witness G sat.prop order mass cap uv du dv bad
      (by change (G.induce (F:Set V)).edgeFinset.card≠7; omega) df a af b bf g gf h hf ab gh dis i im j jm ij (by change (J i).card+(8-G.degree i)+((J j).card+(8-G.degree j))=4; omega)
    have no : ¬G.Adj r i := fun adj => nr ((G.mem_neighborFinset _ _).mpr adj.symm)
    obtain ⟨K,ir,ii,cr,ci⟩ := exists_of_maximal_cliqueFree_not_adj (n:=2) sat ri no
    have one : K.card=1 := by have k := cr.2; rw [card_insert_of_notMem ir] at k; omega
    obtain ⟨z,rfl⟩ := card_eq_one.mp one
    have iz : G.Adj i z := ci.1 (by simp) (by simp) (by simpa using ii)
    exact avoid z ((G.mem_neighborFinset _ _).mpr iz) (cr.1 (by simp) (by simp) (by simpa using ir))
  obtain ⟨s,sf,ds⟩ : ∃ s∈F,(J s).card=3 := by
    by_contra! no
    have small (i) (im : i∈F) : (J i).card≤2 := by have := subc i im; have := no i im; omega
    have cov (i) (im : i∈F) (j) (jm : j∈F) (ij : G.Adj i j) : i∈L ∨ j∈L := by
      by_contra! off
      have full (x) (xm : x∈F) (out : x∉L) : G.degree x=8 := le_antisymm (cap _) (by
        by_contra! l; exact out (mem_filter.mpr ⟨xm,l⟩))
      have k := strict i im j jm ij
      rw [full i im off.1,full j jm off.2] at k
      have := small i im; have := small j jm; omega
    have vol := cover_volume G F L (filter_subset ..) cov
    have limit := sum_le_sum (s:=L) (fun i im => small i (mem_filter.mp im).1)
    rw [sum_const,Nat.nsmul_eq_mul] at limit; rw [size] at vol
    change 2*6+_=2*(∑ x∈L,(J x).card) at vol
    omega
  let K := F.erase s
  have deny (M : Finset (Finset V)) (many : 3≤M.card)
      (pairs : ∀ p∈M,∃ i∈F,∃ j∈F,G.Adj i j ∧ p={i,j})
      (apart : ∀ p∈M,∀ q∈M,p≠q → Disjoint p q) : False := by
    have k := (adjacent_sevens_strong_matching_budget_86 G sat.prop order mass cap uv du dv bad
      (by change (G.induce (F:Set V)).edgeFinset.card≠7; omega) df M (by omega) pairs apart).2 sat
    change 5*M.card≤2*(G.induce (F:Set V)).edgeFinset.card+2 at k
    omega
  have no (i) (im : i∈K) (j) (jm : j∈K) (p) (pm : p∈K) (q) (qm : q∈K)
      (ij : G.Adj i j) (pq : G.Adj p q) (apart : Disjoint ({i,j}:Finset V) {p,q}) : False := by
    let A : Finset V := {i,j}
    let B : Finset V := {p,q}
    have off : s∉A∪B := by simp only [A,B,mem_union,mem_insert,mem_singleton]; grind [mem_erase.mp im,mem_erase.mp jm,mem_erase.mp pm,mem_erase.mp qm]
    have incl : J s⊆A∪B := fun y ym => (meets_two_edges G deny (mem_erase.mp im).2 (mem_erase.mp jm).2
      (mem_erase.mp pm).2 (mem_erase.mp qm).2 ij pq apart sf (mem_inter.mp ym).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1)).resolve_left off
    have one (i j : V) (ij : G.Adj i j) : ((J s)∩{i,j}).card≤1 := by
      by_cases si : i∈J s
      · have sj : j∉J s := fun h => neighbor_independent G sat.prop s i j (mem_inter.mp si).1 (mem_inter.mp h).1 ij
        exact (card_le_card (show J s∩{i,j}⊆{i} from fun y ym => by
          rcases mem_insert.mp (mem_inter.mp ym).2 with e|e
          · exact mem_singleton.mpr e
          · exact False.elim (sj ((mem_singleton.mp e) ▸ (mem_inter.mp ym).1)))).trans_eq (card_singleton i)
      · exact (card_le_card (show J s∩{i,j}⊆{j} from fun y ym => (mem_insert.mp (mem_inter.mp ym).2).resolve_left
          (fun e => si (e ▸ (mem_inter.mp ym).1)))).trans_eq (card_singleton j)
    have union := card_union_le (J s∩A) (J s∩B)
    rw [←inter_union_distrib_left,inter_eq_left.mpr incl,ds] at union
    have x : (J s∩A).card≤1 := one i j ij
    have y : (J s∩B).card≤1 := one p q pq
    omega
  obtain ⟨t,tk,cov⟩ := star_of_no_matching G sat.prop K (card_pos.mp (show 0<(F.erase s).card by rw [card_erase_of_mem sf,fc]; decide)) no
  obtain ⟨ts,tf⟩ := mem_erase.mp tk
  have cover (i) (im : i∈F) (j) (jm : j∈F) (ij : G.Adj i j) : i=s ∨ i=t ∨ j=s ∨ j=t := by
    by_cases e : i=s
    · tauto
    by_cases f : j=s
    · tauto
    rcases cov i (mem_erase.mpr ⟨e,im⟩) j (mem_erase.mpr ⟨f,jm⟩) ij with k|k <;> tauto
  let E : Finset V := {s,t}
  have eSub : E⊆F := insert_subset sf (singleton_subset_iff.mpr tf)
  have k := cover_volume G F E eSub (fun i im j jm ij => by
    simp only [E,mem_insert,mem_singleton]; rcases cover i im j jm ij with h|h|h|h <;> tauto)
  have costs : (∑ i∈E,(mask G F i).card)=(J s).card+(J t).card := sum_pair ts.symm
  rw [size,costs,ds] at k
  have hi := subc t tf
  have dt : (J t).card=3 := by omega
  refine ⟨s,sf,t,tf,ts.symm,?_,ds,dt,cover⟩
  intro st
  have atS : t∈mask G E s := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr st,mem_insert_of_mem (mem_singleton_self _)⟩
  have pos := card_pos.mpr ⟨t,atS⟩
  have sub := single_le_sum (f:=fun i => (mask G E i).card) (fun _ _ => Nat.zero_le _) (show s∈E from mem_insert_self s _)
  omega

#print axioms adjacent_sevens_six_three_centers_86

-- For a private leaf of the first center the only residual neighbor is s.
private theorem private_row (F : Finset V) {s t z : V} (sf : s∈F) (st : ¬G.Adj s t)
    (cover : ∀ i∈F,∀ j∈F,G.Adj i j → i=s ∨ i=t ∨ j=s ∨ j=t)
    (zm : z∈(mask G F s)\(mask G F t)) : mask G F z={s} := by
  classical
  obtain ⟨zs,zt⟩ := mem_sdiff.mp zm
  have sz := (G.mem_neighborFinset _ _).mp (mem_inter.mp zs).1
  have zf := (mem_inter.mp zs).2
  have ne : z≠t := fun e => st (e ▸ sz)
  apply Subset.antisymm _ (singleton_subset_iff.mpr (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr sz.symm,sf⟩))
  intro x xm
  have zx := (G.mem_neighborFinset _ _).mp (mem_inter.mp xm).1
  rcases ((cover z zf x (mem_inter.mp xm).2 zx).resolve_left sz.ne.symm).resolve_left ne with h|h
  · exact mem_singleton.mpr h
  · exact False.elim (zt (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (h ▸ zx.symm),zf⟩))

set_option maxHeartbeats 1300000 in
/-- Two three-valent covering centers with different residual neighborhoods
must have disjoint neighborhoods. Both centers then have ambient degree
seven and every other residual vertex has degree eight. -/
theorem adjacent_sevens_six_distinct_stars_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let J := fun x => G.neighborFinset x∩F
    (G.induce (F:Set V)).edgeFinset.card=6 → (∑ x∈F,(8-G.degree x))=2 →
    ∀ s∈F,∀ t∈F,s≠t → ¬G.Adj s t → (J s).card=3 → (J t).card=3 → J s≠J t →
      (∀ i∈F,∀ j∈F,G.Adj i j → i=s ∨ i=t ∨ j=s ∨ j=t) →
      Disjoint (J s) (J t) ∧ G.degree s=7 ∧ G.degree t=7 ∧
      ∀ x∈F,x≠s → x≠t → G.degree x=8 := by
  classical
  intro F J size df s sf t tf ne st ds dt diff cover
  let L := F.filter (fun x => G.degree x<8)
  have lim := (two_exceptions G F df).1
  change L.card≤2 at lim
  have ts : t∉J s := fun m => st ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)
  have sn : s∉J t := fun m => st ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1).symm
  have rev := fun i hi j hj e => (show i=t ∨ i=s ∨ j=t ∨ j=s from by rcases cover i hi j hj e with h|h|h|h <;> tauto)
  have req := center_needs_two G sat order mass cap uv du dv bad df
  have left := req s sf t tf diff (by rw [erase_eq_of_notMem ts,ds]; decide) cover
  have right := req t tf s sf diff.symm (by rw [erase_eq_of_notMem sn,dt]; decide) rev
  have status : (L={s,t} ∨ L⊆J s∩J t) ∧ L.card=2 := by
    by_cases hs : G.degree s=8
    · obtain ⟨cnt,incl⟩ := left hs
      have ht : G.degree t=8 := by
        by_contra n
        exact ts (incl (mem_filter.mpr ⟨tf,lt_of_le_of_ne (cap _) n⟩))
      exact ⟨Or.inr (subset_inter incl (right ht).2),cnt⟩
    · have sl : s∈L := mem_filter.mpr ⟨sf,lt_of_le_of_ne (cap _) hs⟩
      have tl : t∈L := by
        refine mem_filter.mpr ⟨tf,?_⟩; by_contra! h
        exact sn ((right (le_antisymm (cap _) h)).2 sl)
      have eq : ({s,t}:Finset V)=L := eq_of_subset_of_card_le (insert_subset sl (singleton_subset_iff.mpr tl)) (by rw [card_pair ne]; exact lim)
      exact ⟨Or.inl eq.symm,eq ▸ card_pair ne⟩
  have seven (x) (xm : x∈L) : G.degree x=7 := by
    obtain ⟨y,ym,yx⟩ := Finset.exists_mem_ne (s:=L) (by have := status.2; omega) x
    exact ((two_exceptions G F df).2 x xm y ym yx.symm).1
  have full (x) (xf : x∈F) (xs : x≠s) (xt : x≠t) (out : x∉J s∩J t) : G.degree x=8 := by
    apply le_antisymm (cap _); by_contra! h
    have xl : x∈L := mem_filter.mpr ⟨xf,h⟩
    rcases status.1 with e|i
    · simp [e,xs,xt] at xl
    · exact out (i xl)
  have overlap : Disjoint (J s) (J t) := by
    by_contra h
    have pos := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp h)
    let Z := F\insert s (insert t (J s∪J t))
    have fc := (residual_edge_frame G sat.prop order cap uv du dv).1
    change F.card=8 at fc
    have noSelf (x : V) : x∉J x := fun m => G.loopless.irrefl x ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)
    have vc := card_union_add_card_inter (J s) (J t)
    have both : J s∪J t⊆F := union_subset inter_subset_right inter_subset_right
    have n := card_sdiff_of_subset (insert_subset sf (insert_subset tf both))
    rw [card_insert_of_notMem (by simp [ne,noSelf,sn]),card_insert_of_notMem (by simp [noSelf,ts]),fc] at n
    change Z.card=_ at n
    obtain ⟨a,az⟩ := card_pos.mp (show 0<Z.card by omega)
    have af := (mem_sdiff.mp az).1
    obtain ⟨as',at',ans,ant⟩ : a≠s ∧ a≠t ∧ a∉J s ∧ a∉J t := by
      simpa only [mem_insert,mem_union,not_or] using (mem_sdiff.mp az).2
    have iso : J a=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y ym
      have ay := (G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1
      have flip : a∈J y := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ay.symm,af⟩
      exact (((cover a af y (mem_inter.mp ym).2 ay).resolve_left as').resolve_left at').elim
        (fun e => ans (e ▸ flip)) (fun e => ant (e ▸ flip))
    have notSub : ¬J s⊆J t := fun sub => diff (eq_of_subset_of_card_le sub (ds.trans dt.symm).ge)
    obtain ⟨z,zs,zt⟩ := not_subset.mp notSub
    have sz := (G.mem_neighborFinset _ _).mp (mem_inter.mp zs).1
    have zf := (mem_inter.mp zs).2
    have row := private_row G F sf st cover (mem_sdiff.mpr ⟨zs,zt⟩)
    have hs : 7≤G.degree s := by
      by_contra! low
      have fix := seven s (mem_filter.mpr ⟨sf,by omega⟩); omega
    exact bad (adjacent_sevens_six_isolate_leaf_cut_86 G sat order mass cap uv du dv size df a af
      (full a af as' at' (fun m => ans (mem_inter.mp m).1)) iso z zf s sf
      (full z zf sz.ne.symm (fun e => ts (e ▸ zs)) (fun m => zt (mem_inter.mp m).2)) row hs)
  have eq : L={s,t} := status.1.resolve_right fun sub => by
    have empty := disjoint_iff_inter_eq_empty.mp overlap
    rw [empty] at sub
    have k := card_le_card sub
    rw [status.2,card_empty] at k; omega
  refine ⟨overlap,seven s (eq.symm ▸ mem_insert_self _ _),seven t (eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)),?_⟩
  intro x xf xs xt
  apply le_antisymm (cap _); by_contra! h
  have xl : x∈L := mem_filter.mpr ⟨xf,h⟩
  simp [eq,xs,xt] at xl

#print axioms adjacent_sevens_six_distinct_stars_86

omit [Fintype V] in
private theorem three_same {α : Type*} (A : Finset V) (f : V → α) (three : A.card=3)
    (other : ∀ x∈A,∃ y∈A,y≠x ∧ f y=f x) : ∀ x∈A,∀ y∈A,f x=f y := by
  classical
  intro x xm y ym
  by_contra diff
  obtain ⟨a,am,ax,ea⟩ := other x xm
  obtain ⟨b,bm,by',eb⟩ := other y ym
  have apart : Disjoint ({x,a}:Finset V) {y,b} := by
    apply Finset.disjoint_left.mpr
    intro z zl zr
    simp only [mem_insert,mem_singleton] at zl zr
    grind
  have k := card_le_card (union_subset (insert_subset xm (singleton_subset_iff.mpr am))
    (insert_subset ym (singleton_subset_iff.mpr bm)))
  rw [card_union_of_disjoint apart,card_pair ax.symm,card_pair by'.symm,three] at k
  omega

private theorem leaf_triple (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let J := mask G F
    (∑ x∈F,(8-G.degree x))=2 → ∀ s∈F,∀ t : V,¬G.Adj s t → (J s).card=3 →
    Disjoint (J s) (J t) → G.degree s=7 → (∀ x∈F,x≠s → x≠t → G.degree x=8) →
    (∀ i∈F,∀ j∈F,G.Adj i j → i=s ∨ i=t ∨ j=s ∨ j=t) →
    ∀ x∈J s,∀ y∈J s,G.neighborFinset x=G.neighborFinset y := by
  classical
  intro F J df s sf t st three apart seven full cover
  have frame := residual_edge_frame G sat.prop order cap uv du dv
  have regular (x) (xc : x∈(G.neighborFinset u∪G.neighborFinset v)\{u,v}) : G.degree x=8 := by
    have r := (central_edge_count G sat.prop order mass cap uv du dv bad df).2.2.1 x xc
    have k := central_row G sat.prop uv x xc
    omega
  have leafFull (x) (xm : x∈J s) : G.degree x=8 := by
    have sx := (G.mem_neighborFinset _ _).mp (mem_inter.mp xm).1
    exact full x (mem_inter.mp xm).2 sx.ne.symm (fun e => st (e ▸ sx))
  apply three_same _ _ three
  intro x xm
  have xf := (mem_inter.mp xm).2
  have sx := (G.mem_neighborFinset _ _).mp (mem_inter.mp xm).1
  have sn := (G.mem_neighborFinset _ _).mpr sx.symm
  have row := private_row G F sf st cover (mem_sdiff.mpr ⟨xm,disjoint_left.mp apart xm⟩)
  have around (y) (yn : y∈G.neighborFinset s) : G.degree y=8 := by
    obtain cy|fy := mem_union.mp (frame.2.2.1 s sf ▸ yn)
    · exact regular y (mem_inter.mp cy).2
    · exact leafFull y fy
  have clean (y) (yn : y∈(G.neighborFinset x).erase s) : G.degree y=8 := by
    obtain ⟨ys,yn⟩ := mem_erase.mp yn
    obtain cy|fy := mem_union.mp (frame.2.2.1 x xf ▸ yn)
    · exact regular y (mem_inter.mp cy).2
    · exact False.elim (ys (mem_singleton.mp (row ▸ fy)))
  by_contra! no
  apply bad (singleton_seven_cut_86 G sat order mass cap (leafFull x xm) sn seven clean around ?_)
  intro b eq
  by_contra bx
  have transfer (i) : G.Adj i b ↔ G.Adj i x := by
    simpa only [G.mem_neighborFinset,adj_comm] using
      (show i∈G.neighborFinset b ↔ i∈G.neighborFinset x by rw [eq])
  have bf : b∈F := by
    apply mem_compl.mpr
    intro m
    have trans (i) (m : b∈G.neighborFinset i) : x∈G.neighborFinset i :=
      (G.mem_neighborFinset _ _).mpr ((transfer i).mp ((G.mem_neighborFinset _ _).mp m))
    exact mem_compl.mp xf ((mem_union.mp m).elim (fun h => mem_union_left _ (trans u h)) (fun h => mem_union_right _ (trans v h)))
  exact no b (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((transfer s).mpr sx),bf⟩) bx eq

open private internal_sum from AdjacentNine

-- Each common neighbor of the two leaf triples needs a central neighbor
-- outside both triples' neighborhoods. The latter vertices have degree five.
private theorem central_stars_impossible (C U B P Q : Finset V)
    (cc : C.card=12) (pc : P.card=7) (qc : Q.card=7) (ps : P⊆C) (qs : Q⊆C)
    (split : U∪B=C) (sep : Disjoint U B) (uc : U.card=6) (bc : B.card=6)
    (iu : Independent G U) (ib : Independent G B) (ip : Independent G P) (iq : Independent G Q)
    (vol : (∑ x∈C,(mask G C x).card)=34)
    (lo : ∀ x∈C,x∉P∩Q → 3≤(mask G C x).card)
    (one : ∀ x∈P∩Q,(mask G C x).card=1)
    (outside : ∀ h∈C\(P∪Q),3≤(mask G (P∩Q) h).card) : False := by
  classical
  let K := P∩Q
  let H := C\(P∪Q)
  have hc : H.card+2=K.card := by
    have e := card_union_add_card_inter P Q
    have f := card_sdiff_add_card_eq_card (union_subset ps qs)
    change H.card+(P∪Q).card=C.card at f
    change H.card+2=(P∩Q).card
    omega
  have hsub : H⊆C := sdiff_subset
  have ksub : K⊆C := inter_subset_left.trans ps
  have small : H.card≤1 := by
    have a := sum_le_sum (s:=H) outside
    have b := sum_le_sum (s:=K) (fun x xm =>
      (card_le_card (inter_subset_inter_left hsub : mask G H x⊆mask G C x)).trans_eq (one x xm))
    rw [sum_const,Nat.nsmul_eq_mul] at a b
    change (∑ i∈K,(mask G H i).card)≤K.card*1 at b
    rw [internal_sum G H K] at a
    omega
  have kstep (k) (km : k∈K) : ∃ h∈H,G.Adj k h := by
    obtain ⟨h,hm⟩ := card_pos.mp (show 0<(mask G C k).card by rw [one k km]; decide)
    have kh := (G.mem_neighborFinset _ _).mp (mem_inter.mp hm).1
    refine ⟨h,mem_sdiff.mpr ⟨(mem_inter.mp hm).2,?_⟩,kh⟩
    intro m
    exact (mem_union.mp m).elim (fun p => ip k (mem_inter.mp km).1 h p kh) (fun q => iq k (mem_inter.mp km).2 h q kh)
  have side (X Y : Finset V) (eq : X∪Y=C) (di : Disjoint X Y) (xc : X.card=6)
      (ix : Independent G X) (iy : Independent G Y) : ∃ h∈H,h∈Y := by
    have a := volume_peel G Y X di.symm
    rw [(union_comm Y X).trans eq,vol,independent_zero G Y iy,independent_zero G X ix] at a
    obtain ⟨k,kx,km⟩ : ∃ k∈X,k∈K := by
      by_contra! no
      have s := sum_le_sum (s:=X) (fun x xm => lo x (eq ▸ mem_union_left Y xm) (no x xm))
      rw [sum_const,Nat.nsmul_eq_mul,xc] at s; omega
    obtain ⟨h,hm,kh⟩ := kstep k km
    exact ⟨h,hm,(mem_union.mp (eq.symm ▸ hsub hm)).resolve_left (fun hx => ix k kx h hx kh)⟩
  obtain ⟨h,hm,hb⟩ := side U B split sep uc iu ib
  obtain ⟨g,gm,gu⟩ := side B U ((union_comm B U).trans split) sep.symm bc ib iu
  have ne : g≠h := fun e => disjoint_left.mp sep (e ▸ gu) hb
  have r := card_le_card (insert_subset gm (singleton_subset_iff.mpr hm))
  rw [card_pair ne] at r
  omega

-- One triple of twins has a common seven-vertex central neighborhood P.
-- Away from P, its parent is the only member of this star visible from C.
private theorem triple_row (ht : G.CliqueFree 3) (F C : Finset V) (s : V) (sf : s∈F)
    (ds : G.degree s=7) (three : (mask G F s).card=3) (cc : C.card=12)
    (weight : ∀ x∈F,(mask G C x).card+((mask G F x).card+(8-G.degree x))=8)
    (full : ∀ x∈mask G F s,G.degree x=8)
    (leaf : ∀ x∈mask G F s,mask G F x={s})
    (twins : ∀ x∈mask G F s,∀ y∈mask G F s,G.neighborFinset x=G.neighborFinset y) :
    ∃ P⊆C,P.card=7 ∧ Independent G P ∧
      (C\(P∪mask G C s)).card=1 ∧
      ∀ x∈C, (x∈P → mask G F s⊆mask G F x) ∧
        (x∉P → Disjoint (mask G F s) (mask G F x)) := by
  classical
  let J := mask G F
  obtain ⟨l,lm⟩ := card_pos.mp (show 0<(J s).card by rw [show (J s).card=3 from three]; decide)
  let P := mask G C l
  have ps : P⊆C := inter_subset_right
  have lf := (mem_inter.mp lm).2
  have sl := (G.mem_neighborFinset _ _).mp (mem_inter.mp lm).1
  have pc : P.card=7 := by
    have r := weight l lf
    rw [leaf l lm,card_singleton,full l lm] at r
    change (mask G C l).card=7; omega
  have ac : (mask G C s).card=4 := by have r := weight s sf; rw [three,ds] at r; omega
  have apart : Disjoint P (mask G C s) := mask_disjoint G ht C sl.symm
  refine ⟨P,ps,pc,fun i im j jm => neighbor_independent G ht l i j (mem_inter.mp im).1 (mem_inter.mp jm).1,?_,?_⟩
  · rw [card_sdiff_of_subset (union_subset ps (show mask G C s⊆C from inter_subset_right)),card_union_of_disjoint apart,cc,pc,ac]
  intro x xc
  have equiv (z) (zm : z∈J s) : z∈J x ↔ x∈P := by
    have e := twins z zm l lm
    constructor
    · intro h
      have a := (G.mem_neighborFinset _ _).mp (mem_inter.mp h).1
      exact mem_inter.mpr ⟨e ▸ (G.mem_neighborFinset _ _).mpr a.symm,xc⟩
    · intro h
      have xl := (mem_inter.mp h).1
      have xz : x∈G.neighborFinset z := e.symm ▸ xl
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp xz).symm,(mem_inter.mp zm).2⟩
  exact ⟨fun xp z zm => (equiv z zm).mpr xp,fun xp => Finset.disjoint_left.mpr fun z zm zx => xp ((equiv z zm).mp zx)⟩

set_option maxHeartbeats 1400000 in
/-- A pair of disjoint residual three-stars at deficit two admits a cut
with at most seventeen monochromatic edges. -/
theorem adjacent_sevens_six_disjoint_stars_cut_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let J := fun x => G.neighborFinset x∩F
    (G.induce (F:Set V)).edgeFinset.card=6 → (∑ x∈F,(8-G.degree x))=2 →
    ∀ s∈F,∀ t∈F,s≠t → ¬G.Adj s t → (J s).card=3 → (J t).card=3 → J s≠J t →
    (∀ i∈F,∀ j∈F,G.Adj i j → i=s ∨ i=t ∨ j=s ∨ j=t) → ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro F J size df s sf t tf ne st ds dt diff cover
  by_contra bad
  let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
  let W := mask G C
  have frame := residual_edge_frame G sat.prop order cap uv du dv
  obtain ⟨apart,sevenS,sevenT,full⟩ := adjacent_sevens_six_distinct_stars_86 G sat order mass cap uv du dv bad size df s sf t tf ne st ds dt diff cover
  change Disjoint (J s) (J t) at apart
  have rev := fun i hi j hj e => (show i=t ∨ i=s ∨ j=t ∨ j=s from by rcases cover i hi j hj e with h|h|h|h <;> tauto)
  have full' := fun x xf xt xs => full x xf xs xt
  have form (a b : V) (af : a∈F) (ab : ¬G.Adj a b) (da : (J a).card=3) (dis : Disjoint (J a) (J b))
      (seven : G.degree a=7) (rest : ∀ x∈F,x≠a → x≠b → G.degree x=8)
      (cov : ∀ i∈F,∀ j∈F,G.Adj i j → i=a ∨ i=b ∨ j=a ∨ j=b) :
      ∃ P⊆C,P.card=7 ∧ Independent G P ∧ (C\(P∪W a)).card=1 ∧
        ∀ x∈C,(x∈P → J a⊆J x) ∧ (x∉P → Disjoint (J a) (J x)) := by
    apply triple_row G sat.prop F C a af seven da frame.2.1 frame.2.2.2.1
    · intro x xm
      have ax := (G.mem_neighborFinset _ _).mp (mem_inter.mp xm).1
      exact rest x (mem_inter.mp xm).2 ax.ne.symm (fun e => ab (e ▸ ax))
    · exact fun x xm => private_row G F af ab cov (mem_sdiff.mpr ⟨xm,Finset.disjoint_left.mp dis xm⟩)
    · exact leaf_triple G sat order mass cap uv du dv bad df a af b ab da dis seven rest cov
  obtain ⟨P,ps,pc,ip,holeP,pRow⟩ := form s t sf st ds apart sevenS full cover
  obtain ⟨Q,qs,qc,iq,holeQ,qRow⟩ := form t s tf (fun e => st e.symm) dt apart.symm sevenT full' rev
  obtain ⟨fc,cc,rows,vol⟩ := central_edge_count G sat.prop order mass cap uv du dv bad df
  change F.card=8 at fc
  change C.card=12 at cc
  change ∀ x∈C,(W x).card+(J x).card=7 at rows
  change (∑ x∈C,(W x).card)=2*(G.induce (F:Set V)).edgeFinset.card+22 at vol
  rw [size] at vol
  have noSelf (x : V) : x∉J x := fun m => G.loopless.irrefl x ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)
  have sn : s∉J t := fun m => st ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1).symm
  have tn : t∉J s := fun m => st ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)
  have partition : insert s (insert t (J s∪J t))=F := by
    apply eq_of_subset_of_card_le (insert_subset sf (insert_subset tf (union_subset inter_subset_right inter_subset_right)))
    have ns : s∉insert t (J s∪J t) := fun m => (mem_insert.mp m).elim ne (fun h => (mem_union.mp h).elim (noSelf s) sn)
    have nt : t∉J s∪J t := fun m => (mem_union.mp m).elim tn (noSelf t)
    rw [card_insert_of_notMem ns,card_insert_of_notMem nt,card_union_of_disjoint apart,ds,dt,fc]
  have allowed (a) (S : Finset V) (x) (xc : x∈C)
      (row : ∀ y∈C,(y∈S → J a⊆J y) ∧ (y∉S → Disjoint (J a) (J y))) (nc : (J a).card=3) :
      (insert a (J a)∩J x)⊆(if x∈S then J a else {a}) := by
    intro i im
    obtain ⟨il,ix⟩ := mem_inter.mp im
    by_cases xm : x∈S
    · rw [if_pos xm]
      rcases mem_insert.mp il with e|h
      · subst i
        obtain ⟨j,jm⟩ := card_pos.mp (show 0<(J a).card by omega)
        have jx := (row x xc).1 xm jm
        exact False.elim (neighbor_independent G sat.prop x a j (mem_inter.mp ix).1 (mem_inter.mp jx).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1))
      · exact h
    · rw [if_neg xm]
      exact mem_singleton.mpr ((mem_insert.mp il).resolve_right (fun m => Finset.disjoint_left.mp ((row x xc).2 xm) m ix))
  have sub (x) (xc : x∈C) : J x⊆(if x∈P then J s else {s})∪(if x∈Q then J t else {t}) := by
    intro i im
    have m := partition.symm ▸ (mem_inter.mp im).2
    rcases mem_insert.mp m with e|m
    · exact mem_union_left _ (allowed s P x xc pRow ds (mem_inter.mpr ⟨mem_insert.mpr (Or.inl e),im⟩))
    rcases mem_insert.mp m with e|m
    · exact mem_union_right _ (allowed t Q x xc qRow dt (mem_inter.mpr ⟨mem_insert.mpr (Or.inl e),im⟩))
    exact (mem_union.mp m).elim
      (fun m => mem_union_left _ (allowed s P x xc pRow ds (mem_inter.mpr ⟨mem_insert_of_mem m,im⟩)))
      (fun m => mem_union_right _ (allowed t Q x xc qRow dt (mem_inter.mpr ⟨mem_insert_of_mem m,im⟩)))
  let N := G.neighborFinset
  let U := (N u).erase v
  let B := (N v).erase u
  have split : U∪B=C := by
    ext x
    by_cases xu : x=u
    · subst x; simp [U,B,C,N]
    by_cases xv : x=v
    · subst x; simp [U,B,C,N]
    simp [U,B,C,N,xu,xv]
  have ub : Disjoint (N u) (N v) := by simpa [mask,N] using mask_disjoint G sat.prop univ uv
  have uc : U.card=6 := by change ((N u).erase v).card=6; rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr uv),G.card_neighborFinset_eq_degree,du]
  have bc : B.card=6 := by change ((N v).erase u).card=6; rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr uv.symm),G.card_neighborFinset_eq_degree,dv]
  have ind (z r : V) : Independent G ((N z).erase r) := fun x xm y ym =>
    neighbor_independent G sat.prop z x y (mem_erase.mp xm).2 (mem_erase.mp ym).2
  apply central_stars_impossible G C U B P Q cc pc qc ps qs split (ub.mono (erase_subset ..) (erase_subset ..)) uc bc (ind u v) (ind v u) ip iq vol
  · intro x xc outside
    have a := (card_le_card (sub x xc)).trans (card_union_le ..)
    have b := rows x xc
    change 3≤(W x).card
    by_cases xp : x∈P <;> by_cases xq : x∈Q
    · exact False.elim (outside (mem_inter.mpr ⟨xp,xq⟩))
    all_goals (simp only [xp,xq,if_true,if_false,ds,dt,card_singleton] at a; omega)
  · intro x xm
    have xp := (mem_inter.mp xm).1
    have xq := (mem_inter.mp xm).2
    have xc := ps xp
    have eq := Subset.antisymm (show J x⊆J s∪J t by simpa only [xp,xq,if_true] using sub x xc)
      (union_subset ((pRow x xc).1 xp) ((qRow x xc).1 xq))
    have b := rows x xc
    rw [eq,card_union_of_disjoint apart,ds,dt] at b
    change (W x).card=1; omega
  · intro h hm
    obtain ⟨hc,out⟩ := mem_sdiff.mp hm
    have hp : h∉P := fun m => out (mem_union_left _ m)
    have hq : h∉Q := fun m => out (mem_union_right _ m)
    have lower := adjacent_sevens_central_pair_86 G sat order mass cap uv du dv bad df h hc
    change 2≤(J h).card at lower
    have eq : J h={s,t} := eq_of_subset_of_card_le
      (by simpa only [hp,hq,if_false,singleton_union] using sub h hc) (by rw [card_pair ne]; exact lower)
    have deg := rows h hc
    rw [eq,card_pair ne] at deg
    have apartRow (a) (am : a∈J h) : Disjoint (W h) (W a) :=
      mask_disjoint G sat.prop C ((G.mem_neighborFinset _ _).mp (mem_inter.mp am).1)
    have ha := apartRow s (eq.symm ▸ mem_insert_self s _)
    have hb := apartRow t (eq.symm ▸ mem_insert_of_mem (mem_singleton_self t))
    have incl : W h⊆mask G (P∩Q) h∪((C\(P∪W s))∪(C\(Q∪W t))) := by
      intro j jm
      have jc := (mem_inter.mp jm).2
      by_cases jp : j∈P
      · by_cases jq : j∈Q
        · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp jm).1,mem_inter.mpr ⟨jp,jq⟩⟩)
        · exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨jc,fun m => (mem_union.mp m).elim jq (Finset.disjoint_left.mp hb jm)⟩))
      · exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨jc,fun m => (mem_union.mp m).elim jp (Finset.disjoint_left.mp ha jm)⟩))
    have a := (card_le_card incl).trans (card_union_le ..)
    have b := card_union_le (C\(P∪W s)) (C\(Q∪W t))
    rw [holeP,holeQ] at b; omega

#print axioms adjacent_sevens_six_disjoint_stars_cut_86

/-- At six residual edges and deficit two, every hypothetical failure
has residual graph K₂,₃ together with three isolated vertices. -/
theorem adjacent_sevens_six_biclique_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=6 → (∑ x∈F,(8-G.degree x))=2 →
    ∃ A⊆F,∃ B⊆F,Disjoint A B ∧ A.card=2 ∧ B.card=3 ∧ (F\(A∪B)).card=3 ∧
      ∀ i∈F,∀ j∈F,G.Adj i j ↔ (i∈A ∧ j∈B) ∨ (j∈A ∧ i∈B) := by
  classical
  intro F size df
  let J := mask G F
  obtain ⟨s,sf,t,tf,ne,st,ds,dt,cover⟩ := adjacent_sevens_six_three_centers_86 G sat order mass cap uv du dv bad size df
  have eq : J s=J t := by
    by_contra diff
    exact bad (adjacent_sevens_six_disjoint_stars_cut_86 G sat order mass cap uv du dv size df s sf t tf ne st ds dt diff cover)
  let A : Finset V := {s,t}
  have asub : A⊆F := insert_subset sf (singleton_subset_iff.mpr tf)
  have bsub : J s⊆F := inter_subset_right
  have ac : A.card=2 := card_pair ne
  have apart : Disjoint A (J s) := by
    apply Finset.disjoint_left.mpr; intro x am bm
    have sx := (G.mem_neighborFinset _ _).mp (mem_inter.mp bm).1
    rcases mem_insert.mp am with e|e
    · exact sx.ne e.symm
    · exact st ((mem_singleton.mp e) ▸ sx)
  have fc : F.card=8 := (residual_edge_frame G sat.prop order cap uv du dv).1
  change (J s).card=3 at ds
  refine ⟨A,asub,J s,bsub,apart,ac,ds,?_,?_⟩
  · rw [card_sdiff_of_subset (union_subset asub bsub),card_union_of_disjoint apart,fc,ac,ds]
  have row (i) (im : i∈A) : J i=J s := by
    rcases mem_insert.mp im with e|e
    · exact e ▸ rfl
    · exact (mem_singleton.mp e) ▸ eq.symm
  intro i im j jm
  constructor
  · intro ij
    have a : j∈J i := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ij,jm⟩
    have b : i∈J j := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ij.symm,im⟩
    have h : i∈A ∨ j∈A := by
      simpa only [A,mem_insert,mem_singleton,or_assoc] using cover i im j jm ij
    exact h.elim (fun m => Or.inl ⟨m,row i m ▸ a⟩) (fun m => Or.inr ⟨m,row j m ▸ b⟩)
  · rintro (⟨am,bm⟩|⟨am,bm⟩)
    · exact (G.mem_neighborFinset _ _).mp (mem_inter.mp ((row i am).symm ▸ bm : j∈J i)).1
    · exact ((G.mem_neighborFinset _ _).mp (mem_inter.mp ((row j am).symm ▸ bm : i∈J j)).1).symm

#print axioms adjacent_sevens_six_biclique_86
end Erdos23AdjacentNine
