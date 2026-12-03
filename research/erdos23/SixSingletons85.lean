import TripleContact85

/-! The degree-five frontier needs at least seven singleton neighbourhoods. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SixSingletons85
open Erdos23AdjacentNine.TripleContact85
open private N S symN singleton_profile from Deficit85
open private mask mask_add FiveHighParts.induced_volume internal_sum volume_peel volume_union neighbor_independent from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- If precisely six neighbourhoods occur just once, the four deficient vertices
span a single edge. The two remaining singleton vertices are nonadjacent, and
each has exactly two deficient neighbours. -/
theorem six_singletons_at_five_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ i,G.degree i≤8)
    (types : 14≤(univ.image (fun i => G.neighborFinset i)).card) (p : V) (dp : G.degree p=5)
    (six : (univ.filter fun x => ∀ y,G.neighborFinset y=G.neighborFinset x → y=x).card=6)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let L := univ.filter fun i => G.degree i<8
    (G.induce (L : Set V)).edgeFinset.card=1 ∧
      ∃ a b,a≠b ∧ ¬G.Adj a b ∧
        (univ.filter fun x => G.degree x=8 ∧ ∀ y,G.neighborFinset y=G.neighborFinset x → y=x)={a,b} ∧
        (G.neighborFinset a∩L).card=2 ∧ (G.neighborFinset b∩L).card=2 := by
  classical
  intro L
  let S₀ := S G
  let U := S₀\L
  let T := S₀ᶜ
  let d := fun (A : Finset V) (v : V) => (mask G A v).card
  let n := fun (A : Finset V) => ∑ v∈A,d A v
  change S₀.card=6 at six
  obtain ⟨only,zero,three⟩ := TripleTwo85.minimum_five_remaining_85 G sat order mass cap types p dp bad
  have floor := (FourFinish85.remaining_five_six_85 G sat order mass cap types bad).1
  have deg (v) (vm : v∈L) : G.degree v=5 ∨ G.degree v=7 := by
    have dv : G.degree v<8 := (mem_filter.mp vm).2
    have no6 : G.degree v≠6 := fun h => notMem_empty v (card_eq_zero.mp zero ▸ (mem_filter.mpr ⟨mem_univ v,h⟩ : v∈univ.filter fun i => G.degree i=6))
    have f := floor v; omega
  have high (v) (vm : v∉L) : G.degree v=8 := by
    have h := cap v
    by_contra no
    exact vm (mem_filter.mpr ⟨mem_univ _,by omega⟩)
  have lows : L=insert p (univ.filter fun i => G.degree i=7) := by
    ext v
    constructor
    · intro vm
      exact (deg v vm).elim (fun h => mem_insert.mpr (.inl (only v h))) (fun h => mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,h⟩))
    · intro m
      apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
      rcases mem_insert.mp m with rfl|m
      · omega
      have dv := (mem_filter.mp m).2; omega
  have lc : L.card=4 := by
    rw [lows,card_insert_of_notMem (fun m => by have h := (mem_filter.mp m).2; omega),three]
  have sub : L⊆S₀ := fun v vm => mem_filter.mpr ⟨mem_univ _,FourContact85.all_low_rows_unique_at_five_85 G sat order mass cap types p dp bad v (mem_filter.mp vm).2⟩
  have uc : U.card=2 := by rw [show U=S₀\L from rfl,card_sdiff_of_subset sub,six,lc]
  obtain ⟨a,b,ab,ue⟩ := card_eq_two.mp uc
  have au : a∈U := ue.symm ▸ mem_insert_self _ _
  have bu : b∈U := ue.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have full (x) (xm : x∈U) := high x (mem_sdiff.mp xm).2
  have uniq (x) (xm : x∈U) : ∀ v,N G v=N G x → v=x := (mem_filter.mp (mem_sdiff.mp xm).1).2
  have identify (x) : ((N G x).filter fun i => G.degree i<8)=mask G L x := by
    ext i; simp [mask,L]
  have cnt (x) (xm : x∈U) : 1≤d L x ∧ d L x≤2 := by
    have h := one_or_two_contacts_at_five_85 G sat order mass cap types p dp x (full x xm) (uniq x xm) bad
    rw [identify] at h; exact ⟨h.1,h.2.1⟩
  have ha := cnt a au
  have hb := cnt b bu
  have tc : T.card=16 := by rw [show T=S₀ᶜ from rfl,card_compl,six,order]
  have ft (v) (vm : v∈T) := high v (fun m => mem_compl.mp vm (sub m))
  obtain ⟨D,_,dEdges,twice⟩ := OneTriple85.pair_representatives G T ((singleton_profile G order types).2 six).1
  have evenD (v) : G.degree v=d S₀ v+2*d D v := by
    have h := mask_add G v S₀ T disjoint_compl_right
    rw [show S₀∪T=univ from union_compl _,show (mask G univ v).card=G.degree v by simp [mask]] at h
    exact h.trans (congrArg ((mask G S₀ v).card+·) (twice v))
  have peel := volume_peel G S₀ T disjoint_compl_right
  rw [show S₀∪T=univ from union_compl _,sum_congr (s₁:=univ) rfl (fun i _ => show (mask G univ i).card=G.degree i by simp [mask]),
    G.sum_degrees_eq_twice_card_edges,mass,sum_congr (s₁:=T) rfl (fun i m => show (mask G univ i).card=8 by simpa [mask] using ft i m),
    sum_const,Nat.nsmul_eq_mul,tc] at peel
  have tv := FiveHighParts.induced_volume G T
  change n T=2*(G.induce (T : Set V)).edgeFinset.card at tv
  rw [dEdges] at tv
  change 2*85+n T=n S₀+2*(16*8) at peel
  let e := (G.induce (L : Set V)).edgeFinset.card
  have lv := FiveHighParts.induced_volume G L
  change n L=2*e at lv
  have tr : (G.induce (L : Set V)).CliqueFree (2+1) := (G.cliqueFree_induce_iff _ _).mpr sat.prop.cliqueFreeOn
  have small := tr.card_edgeFinset_le
  rw [show Fintype.card (L : Set V)=L.card from Fintype.card_coe _,lc] at small
  have emax : e≤4 := small
  have dis : Disjoint L U := sdiff_disjoint.symm
  have lu : L∪U=S₀ := by rw [union_comm]; exact sdiff_union_of_subset sub
  have split (v) : d S₀ v=d L v+d U v := lu ▸ mask_add G v L U dis
  have sep : a∉({b}:Finset V) := fun m => ab (mem_singleton.mp m)
  have su (f : V → ℕ) : (∑ i∈U,f i)=f a+f b := by rw [ue,sum_insert sep,sum_singleton]
  have join := volume_union G L U dis
  rw [lu] at join
  change n S₀=n L+n U+2*∑ i∈U,d L i at join
  rw [su] at join
  have nu : n U=d U a+d U b := su _
  have maskOne (v y : V) : (mask G {y} v).card=if G.Adj v y then 1 else 0 := by
    by_cases h : G.Adj v y
    · rw [if_pos h,show mask G {y} v={y} from inter_eq_right.mpr (singleton_subset_iff.mpr ((G.mem_neighborFinset _ _).mpr h)),card_singleton]
    · rw [if_neg h]; exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr (fun i m => h (mem_singleton.mp (mem_inter.mp m).2 ▸ (G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)))
  have inU (v) : d U v=(if G.Adj v a then 1 else 0)+(if G.Adj v b then 1 else 0) := by
    have h := mask_add G v {a} {b} (disjoint_singleton_left.mpr sep)
    rw [singleton_union,←ue,maskOne,maskOne] at h; exact h
  have ea := evenD a; rw [full a au,split a] at ea
  have eb := evenD b; rw [full b bu,split b] at eb
  have da := inU a; have db := inU b
  simp only [G.loopless.irrefl,if_false,zero_add,add_zero] at da db
  have nonedge : ¬G.Adj a b := by
    intro edge
    rw [if_pos edge] at da
    rw [if_pos edge.symm] at db
    have la : d L a=1 := by omega
    have lb : d L b=1 := by omega
    have edgeCount : e=2 := by omega
    have single (x) (xm : x∈U) : d L x=1 := by
      rcases mem_insert.mp (ue ▸ xm) with rfl|m
      · exact la
      · exact mem_singleton.mp m ▸ lb
    have limit (v) : d U v≤1 := by
      rw [inU]
      by_cases va : G.Adj v a <;> by_cases vb : G.Adj v b <;> simp [va,vb]
      exact False.elim (neighbor_independent G sat.prop v a b ((G.mem_neighborFinset _ _).mpr va) ((G.mem_neighborFinset _ _).mpr vb) edge)
    have positive (v) (vm : v∈L) : 1≤d L v := by
      by_contra! no
      have vv := evenD v; rw [split v] at vv
      have odd := deg v vm
      have one : 0<d U v := by rcases odd with h|h <;> omega
      obtain ⟨x,xm⟩ := card_pos.mp one
      have ⟨vx,xu⟩ := mem_inter.mp xm
      have row := card_eq_one.mp (single x xu)
      obtain ⟨i,eq⟩ := row
      have member : v∈mask G L x := mem_inter.mpr ⟨symN G vx,vm⟩
      rw [eq,mem_singleton] at member
      subst i
      have other (z) (zm : z∈(N G x).erase v) : G.degree z=8 := by
        apply high
        intro m
        have member : z∈mask G L x := mem_inter.mpr ⟨mem_of_mem_erase zm,m⟩
        rw [eq,mem_singleton] at member
        exact ne_of_mem_erase zm member
      obtain ⟨z,dz,adj,_⟩ := LowExchange85.deficient_replacement_85 G sat order mass cap x v (full x xu) (floor v)
        (symN G vx) other (uniq x xu) bad
      have pos : 0<d L v := card_pos.mpr ⟨z,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr adj,mem_filter.mpr ⟨mem_univ _,dz⟩⟩⟩
      omega
    have eqSum : (∑ _∈L,1)=∑ v∈L,d L v := by
      rw [sum_const,Nat.nsmul_eq_mul,lc]; change 4*1=n L; omega
    have unit := (sum_eq_sum_iff_of_le positive).mp eqSum
    have empty (v) (vm : v∈L) : d U v=0 := by
      have h := evenD v; rw [split v,←unit v vm] at h
      have z := limit v
      rcases deg v vm with t|t <;> omega
    have balance := internal_sum G L U
    change (∑ i∈L,d U i)=∑ i∈U,d L i at balance
    rw [sum_eq_zero empty,su,la,lb] at balance
    omega
  rw [if_neg nonedge] at da
  rw [if_neg (fun e => nonedge e.symm)] at db
  have la : d L a=2 := by omega
  have lb : d L b=2 := by omega
  have us : (univ.filter fun x => G.degree x=8 ∧ ∀ y,G.neighborFinset y=G.neighborFinset x → y=x)=U := by
    ext i
    constructor
    · intro m
      obtain ⟨di,si⟩ := (mem_filter.mp m).2
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,si⟩,fun im => by have h : G.degree i<8 := (mem_filter.mp im).2; omega⟩
    · intro m; exact mem_filter.mpr ⟨mem_univ _,full i m,uniq i m⟩
  exact ⟨show e=1 by omega,a,b,ab,nonedge,us.trans ue,la,lb⟩

#print axioms six_singletons_at_five_85

namespace SixTree

/-- The centre (0), its short leaf (1), the two full roots (2 and 3),
and their respective leaves (4 and 5). -/
def edge (i j : Fin 6) : Bool :=
  [(0,1),(0,2),(0,3),(2,4),(3,5)].contains (min i j,max i j)

def allowed (A : Finset (Fin 6)) : Prop :=
  ∀ i∈A,∀ j∈A,edge i j=false

instance (A : Finset (Fin 6)) : Decidable (allowed A) := by unfold allowed; infer_instance

/-- Each independent set in this tree hits at most one vertex on each of
its three disjoint matching edges. -/
private theorem small : ∀ A : Finset (Fin 6),allowed A → A.card≤3 := by decide

private theorem partners : ∀ A : Finset (Fin 6),allowed A → Even A.card → 0∈A → 4∈A ∨ 5∈A := by decide

private theorem short_distances :
    ∀ s : Fin 6,s=4 ∨ s=5 →
      ∀ v∈(if s=4 then ({1,3,5} : Finset (Fin 6)) else {1,2,4}),
        v≠s ∧ v≠0 ∧ edge s v=false ∧ ∀ w,edge s w=true → edge v w=false := by decide

/-- An even independent exterior trace has room for at most two labels.
For each long leaf s, saturation at its three distance-at-least-three
vertices forces three distinct traces meeting s. No further trace meeting
s can then also contain the centre. These constraints are already
inconsistent whenever the centre belongs to a trace. -/
theorem no_six_tree_extension {W : Type*} [Fintype W]
    (row : W → Finset (Fin 6)) (ind : ∀ w,allowed (row w))
    (even : ∀ w,Even (row w).card)
    (capacity : ∀ s : Fin 6,s=4 ∨ s=5 → (univ.filter fun w => s∈row w).card≤3)
    (saturated : ∀ s v : Fin 6,s≠v → edge s v=false →
      (∀ w,edge s w=true → edge v w=false) → ∃ t,s∈row t ∧ v∈row t)
    (centre : ∃ w,0∈row w) : False := by
  classical
  obtain ⟨w,wm⟩ := centre
  obtain ⟨s,leaf,sw⟩ : ∃ s : Fin 6,(s=4 ∨ s=5) ∧ s∈row w := by
    rcases partners (row w) (ind w) (even w) wm with h|h
    · exact ⟨4,.inl rfl,h⟩
    · exact ⟨5,.inr rfl,h⟩
  let P : Finset (Fin 6) := if s=4 then {1,3,5} else {1,2,4}
  have pc : P.card=3 := by rcases leaf with rfl|rfl <;> decide
  have dist := short_distances s leaf
  have pick (v : Fin 6) (vm : v∈P) := saturated s v (dist v vm).1.symm (dist v vm).2.2.1 (dist v vm).2.2.2
  let f (v : Fin 6) := if m : v∈P then (pick v m).choose else w
  have spec (v) (vm : v∈P) : s∈row (f v) ∧ v∈row (f v) := by
    simpa only [f,dif_pos vm] using (pick v vm).choose_spec
  have two (t : W) : (row t).card≤2 := by have := small (row t) (ind t); obtain ⟨k,h⟩ := even t; omega
  have pair (t : W) (v : Fin 6) (sv : s≠v) (a : s∈row t) (b : v∈row t) : row t={s,v} :=
    (eq_of_subset_of_card_le (insert_subset a (singleton_subset_iff.mpr b)) (by rw [card_pair sv]; exact two t)).symm
  have inj : Set.InjOn f (↑P) := by
    intro i im j jm eq
    have hp := pair (f j) j (dist j jm).1.symm (spec j jm).1 (spec j jm).2
    have inside : i∈row (f j) := eq ▸ (spec i im).2
    rw [hp] at inside
    exact mem_singleton.mp ((mem_insert.mp inside).resolve_left (dist i im).1)
  have extra : w∉P.image f := by
    intro m
    obtain ⟨i,im,eq⟩ := mem_image.mp m
    have hp := pair (f i) i (dist i im).1.symm (spec i im).1 (spec i im).2
    have inside : (0 : Fin 6)∈row (f i) := eq.symm ▸ wm
    rw [hp] at inside
    have nz : (0 : Fin 6)≠s := by rcases leaf with rfl|rfl <;> decide
    exact (dist i im).2.1 (mem_singleton.mp ((mem_insert.mp inside).resolve_left nz)).symm
  have sub : insert w (P.image f)⊆univ.filter fun t => s∈row t := by
    intro t tm
    apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
    rcases mem_insert.mp tm with rfl|m
    · exact sw
    obtain ⟨v,vm,rfl⟩ := mem_image.mp m
    exact (spec v vm).1
  have h := (card_le_card sub).trans (capacity s leaf)
  rw [card_insert_of_notMem extra,card_image_of_injOn inj,pc] at h
  omega

end SixTree

#print axioms SixTree.no_six_tree_extension

open private common_of_nonedge from ThreeSevens85

/-- The six singleton rows cannot induce the tree with arm lengths 1,2,2 when
the other rows have even degree and the central vertex has degree at least four. -/
theorem six_tree_impossible_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (cap : ∀ i,G.degree i≤8)
    (types : 14≤(univ.image (fun i => G.neighborFinset i)).card)
    (lab : Fin 6 ↪ V)
    (labels : univ.image lab=univ.filter fun x => ∀ y,G.neighborFinset y=G.neighborFinset x → y=x)
    (core : ∀ i j,G.Adj (lab i) (lab j) ↔ SixTree.edge i j=true)
    (outside : ∀ v,v∉univ.image lab → Even (G.degree v))
    (centre : 4≤G.degree (lab 0)) : False := by
  classical
  let B := univ.image lab
  let T := Bᶜ
  let J := T.image (N G)
  let pull := fun (Y : Finset V) => univ.filter fun i : Fin 6 => lab i∈Y
  have inj := lab.injective
  have pull_count (Y : Finset V) : (pull Y).card=(Y∩B).card := by
    have h : (pull Y).image lab=Y∩B := by
      ext v
      constructor
      · intro m
        obtain ⟨i,im,rfl⟩ := mem_image.mp m
        exact mem_inter.mpr ⟨(mem_filter.mp im).2,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
      · intro m
        obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_inter.mp m).2
        exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(mem_inter.mp m).1⟩,rfl⟩
    rw [←h,card_image_of_injective _ inj]
  have six : (S G).card=6 := by rw [←show B=S G from labels,show B=univ.image lab from rfl,card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  obtain ⟨pairs,even⟩ := ((singleton_profile G order types).2 six)
  rw [←show B=S G from labels] at pairs even
  let row := fun w : (J : Set (Finset V)) => pull w.val
  apply SixTree.no_six_tree_extension row
  · intro w i im j jm
    obtain ⟨v,_,e⟩ := mem_image.mp w.property
    have vi : lab i∈N G v := e.symm ▸ (show lab i∈w.val from (mem_filter.mp im).2)
    have vj : lab j∈N G v := e.symm ▸ (show lab j∈w.val from (mem_filter.mp jm).2)
    apply Bool.eq_false_iff.mpr
    intro yes
    exact neighbor_independent G sat.prop v _ _ vi vj ((core i j).mpr yes)
  · intro w
    obtain ⟨v,vm,e⟩ := mem_image.mp w.property
    change Even (pull w.val).card
    rw [←e,pull_count]
    obtain ⟨m,hm⟩ := even v
    obtain ⟨k,hk⟩ := outside v (mem_compl.mp vm)
    have split := card_sdiff_add_card_inter (N G v) B
    have dv : (N G v).card=G.degree v := G.card_neighborFinset_eq_degree _
    exact ⟨k-m,by omega⟩
  · intro s hs
    let C := J.filter fun Y => lab s∈Y
    let H := T.filter fun v => lab s∈N G v
    have count := sum_fiberwise_of_maps_to (s:=H) (t:=C) (g:=N G)
      (fun v vm => mem_filter.mpr ⟨mem_image.mpr ⟨v,(mem_filter.mp vm).1,rfl⟩,(mem_filter.mp vm).2⟩) (fun _ => (1:ℕ))
    have fiber (Y) (ym : Y∈C) : (H.filter fun v => N G v=Y)=(T.filter fun v => N G v=Y) := by
      ext v
      exact ⟨fun m => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp m).1).1,(mem_filter.mp m).2⟩,
        fun m => mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp m).1,(mem_filter.mp m).2 ▸ (mem_filter.mp ym).2⟩,(mem_filter.mp m).2⟩⟩
    simp only [sum_const,Nat.nsmul_eq_mul,mul_one] at count
    rw [sum_congr rfl (fun Y ym => (congrArg Finset.card (fiber Y ym)).trans (pairs Y (mem_filter.mp ym).1)),
      sum_const,Nat.nsmul_eq_mul] at count
    let U := univ.filter fun w : (J : Set (Finset V)) => s∈row w
    have map : U.image Subtype.val=C := by
      ext Y; constructor
      · intro m; obtain ⟨w,wm,rfl⟩ := mem_image.mp m
        exact mem_filter.mpr ⟨w.property,(mem_filter.mp (mem_filter.mp wm).2).2⟩
      · intro m
        exact mem_image.mpr ⟨⟨Y,(mem_filter.mp m).1⟩,mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2⟩⟩,rfl⟩
    have bij : U.card=C.card := by rw [←map,card_image_of_injective _ Subtype.val_injective]
    have inside : ∃ i, SixTree.edge s i=true := by rcases hs with rfl|rfl; exact ⟨2,by decide⟩; exact ⟨3,by decide⟩
    obtain ⟨i,si⟩ := inside
    have bi : lab i∈B := mem_image.mpr ⟨i,mem_univ _,rfl⟩
    have ni : lab i∈N G (lab s) := (G.mem_neighborFinset _ _).mpr ((core s i).mpr si)
    have ne : lab i∉H := fun m => mem_compl.mp (mem_filter.mp m).1 bi
    have bound := card_le_card (insert_subset ni (show H⊆N G (lab s) from fun v vm => symN G (mem_filter.mp vm).2))
    rw [card_insert_of_notMem ne,G.card_neighborFinset_eq_degree] at bound
    have d := cap (lab s)
    change U.card≤3
    omega
  · intro s v ne no apart
    obtain ⟨y,sy,vy⟩ := common_of_nonedge G sat (inj.ne ne) (fun e => by have h := (core s v).mp e; rw [no] at h; contradiction)
    have yt : y∈T := mem_compl.mpr (by
      intro m; obtain ⟨i,_,rfl⟩ := mem_image.mp m
      have h := apart i ((core s i).mp sy)
      have c := (core v i).mp vy
      rw [h] at c; contradiction)
    exact ⟨⟨N G y,mem_image_of_mem _ yt⟩,mem_filter.mpr ⟨mem_univ _,(G.mem_neighborFinset _ _).mpr sy.symm⟩,
      mem_filter.mpr ⟨mem_univ _,(G.mem_neighborFinset _ _).mpr vy.symm⟩⟩
  · have eq : pull (N G (lab 0))=univ.filter fun i => SixTree.edge 0 i=true := by
      ext i; simp [pull,N,core]
    have n : (pull (N G (lab 0))).card=3 := eq.symm ▸ (by decide : (univ.filter fun i => SixTree.edge 0 i=true).card=3)
    obtain ⟨v,vm,off⟩ := not_subset.mp (show ¬N G (lab 0)⊆B from by
      intro sub
      rw [pull_count,inter_eq_left.mpr sub,G.card_neighborFinset_eq_degree] at n
      omega)
    exact ⟨⟨N G v,mem_image_of_mem _ (show v∈T from mem_compl.mpr off)⟩,mem_filter.mpr ⟨mem_univ _,symN G vm⟩⟩

#print axioms six_tree_impossible_85

private theorem single_edge_on {V : Type*} [Fintype V] (G : SimpleGraph V) (L : Finset V)
    (one : (G.induce (L : Set V)).edgeFinset.card=1) :
    ∃ c∈L,∃ r∈L,c≠r ∧ ∀ v∈L,∀ w∈L,
      G.Adj v w ↔ (v=c ∧ w=r) ∨ (v=r ∧ w=c) := by
  classical
  let H := G.induce (L : Set V)
  obtain ⟨e,eq⟩ := card_eq_one.mp one
  induction e using Sym2.inductionOn with
  | _ i j =>
    have m : s(i,j)∈H.edgeFinset := eq.symm ▸ mem_singleton_self _
    have adj : G.Adj i.val j.val := H.mem_edgeFinset.mp m
    refine ⟨i.val,i.property,j.val,j.property,adj.ne,?_⟩
    intro v vm w wm
    let a : (L : Set V) := ⟨v,vm⟩
    let b : (L : Set V) := ⟨w,wm⟩
    constructor
    · intro vw
      have am : s(a,b)∈H.edgeFinset := H.mem_edgeFinset.mpr (show H.Adj a b from vw)
      have he := mem_singleton.mp (eq ▸ am)
      rcases Sym2.eq_iff.mp he with h|h
      · exact .inl ⟨congrArg Subtype.val h.1,congrArg Subtype.val h.2⟩
      · exact .inr ⟨congrArg Subtype.val h.1,congrArg Subtype.val h.2⟩
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact adj
      · exact adj.symm

namespace SixTree

private def label (u v : Bool) : Fin 6 → Fin 6 :=
  ![if u then 1 else 0,if u then 0 else 1,4,5,if v then 3 else 2,if v then 2 else 3]

private def raw (A B : Finset (Fin 4)) (i j : Fin 6) : Bool :=
  if h : i.val<4 then
    if j.val<4 then decide ((i=0 ∧ j=1) ∨ (i=1 ∧ j=0))
    else decide (⟨i.val,h⟩∈if j=4 then A else B)
  else if h : j.val<4 then decide (⟨j.val,h⟩∈if i=4 then A else B)
  else false

private theorem relabel : ∀ A B : Finset (Fin 4), A.card=2 → B.card=2 →
    (∀ i : Fin 4,Odd ((univ.filter fun j => raw A B i.castSucc.castSucc j=true).card)) →
    ∃ u v : Bool,∀ i j,raw A B (label u v i) (label u v j)=edge i j := by decide
private theorem bijective_label : ∀ u v : Bool,Function.Bijective (label u v) := by decide
end SixTree

private theorem labelled_count {V T : Type*} [Fintype V] [Fintype T] (G : SimpleGraph V)
    (f : T → V) (inj : Function.Injective f) (v : V) :
    (univ.filter fun i => G.Adj v (f i)).card=(N G v∩univ.image f).card := by
  classical
  let A := univ.filter fun i => G.Adj v (f i)
  have eq : A.image f=N G v∩univ.image f := by
    ext j; constructor
    · intro m; obtain ⟨i,im,rfl⟩ := mem_image.mp m
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (mem_filter.mp im).2,mem_image_of_mem _ (mem_univ _)⟩
    · intro m; obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_inter.mp m).2
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(G.mem_neighborFinset _ _).mp (mem_inter.mp m).1⟩,rfl⟩
  rw [←eq,card_image_of_injective _ inj]


/-- A degree-five obstruction must have at least seven vertices whose open
neighbourhood occurs just once. This excludes the entire six-singleton case. -/
theorem seven_singletons_at_five_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ i,G.degree i≤8)
    (types : 14≤(univ.image (fun i => G.neighborFinset i)).card) (p : V) (dp : G.degree p=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    7≤(univ.filter fun x => ∀ y,G.neighborFinset y=G.neighborFinset x → y=x).card := by
  classical
  let L := univ.filter fun i => G.degree i<8
  let S₀ := S G
  change 7≤S₀.card
  obtain ⟨atLeast,profile⟩ := singleton_profile G order types
  change 6≤S₀.card at atLeast
  by_contra! few
  have six : S₀.card=6 := by omega
  obtain ⟨one,a,b,ab,nonedge,both,da,db⟩ := six_singletons_at_five_85 G sat order mass cap types p dp six bad
  change (G.induce (L : Set V)).edgeFinset.card=1 at one
  change (G.neighborFinset a∩L).card=2 at da
  change (G.neighborFinset b∩L).card=2 at db
  let U : Finset V := {a,b}
  change _=U at both
  have high (v) (vm : v∉L) : G.degree v=8 := by
    have d := cap v
    by_contra no
    exact vm (mem_filter.mpr ⟨mem_univ _,by omega⟩)
  have sub : L⊆S₀ := fun v vm => mem_filter.mpr ⟨mem_univ _,FourContact85.all_low_rows_unique_at_five_85 G sat order mass cap types p dp bad v (mem_filter.mp vm).2⟩
  have ud (v) (vm : v∈U) : G.degree v=8 := ((mem_filter.mp (both.symm ▸ vm)).2).1
  have us (v) (vm : v∈U) : v∈S₀ := mem_filter.mpr ⟨mem_univ _,((mem_filter.mp (both.symm ▸ vm)).2).2⟩
  have sep : Disjoint L U := Finset.disjoint_left.mpr (fun v lm um => by have d : G.degree v<8 := (mem_filter.mp lm).2; have := ud v um; omega)
  have join : L∪U=S₀ := by
    apply Subset.antisymm (union_subset sub (fun v m => us v m))
    intro v vm
    by_cases m : v∈L
    · exact mem_union_left _ m
    · exact mem_union_right _ (both ▸ (mem_filter.mpr ⟨mem_univ _,high v m,(mem_filter.mp vm).2⟩))
  have lc : L.card=4 := by
    have h := card_union_of_disjoint sep
    rw [join,six,show U.card=2 from card_pair ab] at h; omega
  obtain ⟨c,cm,r,rm,cr,lowRow⟩ := single_edge_on G L one
  let E : Finset V := {c,r}
  have es : E⊆L := insert_subset cm (singleton_subset_iff.mpr rm)
  obtain ⟨s,t,st,rest⟩ := card_eq_two.mp (show (L\E).card=2 by rw [card_sdiff_of_subset es,lc,show E.card=2 from card_pair cr])
  have sm : s∈L\E := rest.symm ▸ mem_insert_self _ _
  have tm : t∈L\E := rest.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have sl := (mem_sdiff.mp sm).1
  have tl := (mem_sdiff.mp tm).1
  have sc : s≠c := fun e => (mem_sdiff.mp sm).2 (e ▸ mem_insert_self _ _)
  have sr : s≠r := fun e => (mem_sdiff.mp sm).2 (mem_insert_of_mem (mem_singleton.mpr e))
  have tc : t≠c := fun e => (mem_sdiff.mp tm).2 (e ▸ mem_insert_self _ _)
  have tr : t≠r := fun e => (mem_sdiff.mp tm).2 (mem_insert_of_mem (mem_singleton.mpr e))
  have au : a∈U := mem_insert_self _ _
  have bu : b∈U := mem_insert_of_mem (mem_singleton_self _)
  have an (v) (lm : v∈L) : v≠a := fun h => Finset.disjoint_left.mp sep lm (h ▸ au)
  have bn (v) (lm : v∈L) : v≠b := fun h => Finset.disjoint_left.mp sep lm (h ▸ bu)
  let f : Fin 6 → V := ![c,r,s,t,a,b]
  let u : Fin 4 → V := ![c,r,s,t]
  have embed (i : Fin 4) : f i.castSucc.castSucc=u i := by fin_cases i <;> rfl
  have fi : Function.Injective f := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (by
      first | exact cr eq | exact sc eq | exact sr eq | exact tc eq | exact tr eq | exact st eq | exact ab eq | exact an _ cm eq | exact an _ rm eq | exact an _ sl eq | exact an _ tl eq | exact bn _ cm eq | exact bn _ rm eq | exact bn _ sl eq | exact bn _ tl eq | exact cr eq.symm | exact sc eq.symm | exact sr eq.symm | exact tc eq.symm | exact tr eq.symm | exact st eq.symm | exact ab eq.symm | exact an _ cm eq.symm | exact an _ rm eq.symm | exact an _ sl eq.symm | exact an _ tl eq.symm | exact bn _ cm eq.symm | exact bn _ rm eq.symm | exact bn _ sl eq.symm | exact bn _ tl eq.symm)
  have ui : Function.Injective u := by
    intro i j eq
    have h := fi ((embed i).trans (eq.trans (embed j).symm))
    exact Fin.ext (congrArg (fun x : Fin 6 => x.val) h)
  have uL (i) : u i∈L := by fin_cases i <;> first | exact cm | exact rm | exact sl | exact tl
  have imageL : univ.image u=L := by
    apply eq_of_subset_of_card_le
    · intro v m; obtain ⟨i,_,rfl⟩ := mem_image.mp m; exact uL i
    · rw [card_image_of_injective _ ui,card_univ,Fintype.card_fin,lc]
  have imageS : univ.image f=S₀ := by
    apply eq_of_subset_of_card_le
    · intro v m; obtain ⟨i,_,rfl⟩ := mem_image.mp m
      fin_cases i <;> first | exact sub cm | exact sub rm | exact sub sl | exact sub tl | exact us _ au | exact us _ bu
    · rw [six,card_image_of_injective _ fi,card_univ,Fintype.card_fin]
  let A := univ.filter fun i => G.Adj a (u i)
  let B := univ.filter fun i => G.Adj b (u i)
  have ca : A.card=2 := (labelled_count G u ui a).trans ((congrArg (fun Y : Finset V => (N G a∩Y).card) imageL).trans da)
  have cb : B.card=2 := (labelled_count G u ui b).trans ((congrArg (fun Y : Finset V => (N G b∩Y).card) imageL).trans db)
  have raw (i j : Fin 6) : G.Adj (f i) (f j) ↔ SixTree.raw A B i j=true := by
    fin_cases i <;> fin_cases j <;> simp [SixTree.raw,A,B,f,u] <;> first
      | exact G.adj_comm _ _
      | exact (lowRow _ cm _ rm).mpr (.inl ⟨rfl,rfl⟩)
      | exact ((lowRow _ cm _ rm).mpr (.inl ⟨rfl,rfl⟩)).symm
      | exact nonedge
      | exact fun e => nonedge e.symm
      | (rw [lowRow _ (by assumption) _ (by assumption)]; tauto)
  have floor := (FourFinish85.remaining_five_six_85 G sat order mass cap types bad).1
  obtain ⟨_,zero,_⟩ := TripleTwo85.minimum_five_remaining_85 G sat order mass cap types p dp bad
  have par := (profile six).2
  have odd (i : Fin 4) : Odd ((univ.filter fun j => SixTree.raw A B i.castSucc.castSucc j=true).card) := by
    have h : (univ.filter fun j => SixTree.raw A B i.castSucc.castSucc j=true)=univ.filter fun j => G.Adj (u i) (f j) := by
      ext j; simp only [mem_filter,mem_univ,true_and,←raw,embed]
    rw [h,labelled_count G f fi,imageS]
    have m := uL i
    have d : G.degree (u i)<8 := (mem_filter.mp m).2
    have no6 : G.degree (u i)≠6 := fun h => notMem_empty _ (card_eq_zero.mp zero ▸ (mem_filter.mpr ⟨mem_univ _,h⟩ : u i∈univ.filter fun x => G.degree x=6))
    have fl := floor (u i)
    obtain ⟨k,eq⟩ := par (u i)
    have n := card_sdiff_add_card_inter (N G (u i)) S₀
    change (N G (u i)\S₀).card=2*k at eq
    rw [G.card_neighborFinset_eq_degree] at n
    exact ⟨((N G (u i)∩S₀).card)/2,by omega⟩
  obtain ⟨g,h,form⟩ := SixTree.relabel A B ca cb odd
  let lab : Fin 6 ↪ V := ⟨f ∘ SixTree.label g h,fi.comp (SixTree.bijective_label g h).1⟩
  have same : univ.image lab=S₀ := by
    rw [←imageS]
    apply Subset.antisymm
    · intro v m; obtain ⟨i,_,rfl⟩ := mem_image.mp m; exact mem_image_of_mem _ (mem_univ _)
    · intro v m; obtain ⟨i,_,rfl⟩ := mem_image.mp m
      obtain ⟨j,e⟩ := (SixTree.bijective_label g h).2 i
      exact mem_image.mpr ⟨j,mem_univ _,congrArg f e⟩
  exact six_tree_impossible_85 G sat order cap types lab same
    (fun i j => (raw (SixTree.label g h i) (SixTree.label g h j)).trans (by rw [form])) (fun v vm => by
      rw [same] at vm
      rw [high v (fun m => vm (sub m))]; decide) (by have := floor (lab 0); omega)

#print axioms seven_singletons_at_five_85

end Erdos23AdjacentNine.SixSingletons85
