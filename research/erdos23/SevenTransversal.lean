import DoubleSix
import Mathlib.Combinatorics.Hall.Finite

/-! At seven residual edges a maximum independent set has five vertices in
any counterexample. Its three-vertex complement can be matched into it.
The six matched endpoints constrain a change of roots. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SevenTransversal
open private mask mask_disjoint residual_edge_frame Independent neighbor_independent internal_sum
  FiveHighParts.induced_volume from AdjacentNine
open private root_sides from BicliqueRoot
open private TwelveResidual.central_pairs from CubicResidual
open private FullCycle.nonroot_budget from FullCycle
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

-- For Hall's condition, separate the chosen vertices by colour.
-- Each colour can replace its entire neighbourhood in the independent
-- five-set, and the two neighbourhoods have opposite colours.
private theorem cover_matching (F I : Finset V) (sub : I⊆F) (free : Independent G I)
    (largest : ∀ Z⊆F,Independent G Z → Z.card≤I.card)
    (c : V → Bool) (col : ∀ i∈F,∀ j∈F,G.Adj i j → c i≠c j) :
    ∃ f : ↥(F\I) → V,Function.Injective f ∧ ∀ i,f i∈mask G I i.val := by
  classical
  let T := F\I
  let N (s : Finset T) := s.biUnion (fun i => mask G I i.val)
  have hall (s : Finset T) (b : Bool) (fixed : ∀ i∈s,c i.val=b) : s.card≤(N s).card := by
    let P := s.image Subtype.val
    have pm {x} (hx : x∈P) : x∈T := by obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact i.property
    have sam {x} (hx : x∈P) : c x=b := by obtain ⟨i,im,rfl⟩ := mem_image.mp hx; exact fixed i im
    have ps : P⊆F := fun _ h => (mem_sdiff.mp (pm h)).1
    have ns : N s⊆I := by
      intro x hx
      obtain ⟨_,_,hm⟩ := mem_biUnion.mp hx
      exact (mem_inter.mp hm).2
    have apart : Disjoint P (I\N s) := Finset.disjoint_left.mpr (fun _ h m => (mem_sdiff.mp (pm h)).2 (mem_sdiff.mp m).1)
    have cross {x y} (hx : x∈P) (hy : y∈I\N s) (xy : G.Adj x y) : False := by
      obtain ⟨i,im,rfl⟩ := mem_image.mp hx
      exact (mem_sdiff.mp hy).2 (mem_biUnion.mpr ⟨i,im,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy,(mem_sdiff.mp hy).1⟩⟩)
    have ind : Independent G (P∪(I\N s)) := by
      intro x hx y hy e
      rcases mem_union.mp hx with xP|xI <;> rcases mem_union.mp hy with yP|yI
      · exact col x (ps xP) y (ps yP) e ((sam xP).trans (sam yP).symm)
      · exact cross xP yI e
      · exact cross yP xI e.symm
      · exact free x (mem_sdiff.mp xI).1 y (mem_sdiff.mp yI).1 e
    have count := largest _ (union_subset ps (sdiff_subset.trans sub)) ind
    rw [card_union_of_disjoint apart,card_sdiff_of_subset ns,show P.card=s.card from card_image_of_injective _ Subtype.val_injective] at count
    have := card_le_card ns
    omega
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' _).mp
  intro s
  let A := s.filter (fun i => c i.val=true)
  let B := s\A
  have ha (i) (h : i∈A) : c i.val=true := (mem_filter.mp h).2
  have hb (i) (h : i∈B) : c i.val=false := by
    by_contra! ne
    exact (mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_sdiff.mp h).1,by simpa using ne⟩)
  have ns {a : Finset T} (h : a⊆s) : N a⊆N s := by
    intro x hx; obtain ⟨i,im,hm⟩ := mem_biUnion.mp hx; exact mem_biUnion.mpr ⟨i,h im,hm⟩
  have color {a : Finset T} {b : Bool} (h : ∀ i∈a,c i.val=b) {x} (m : x∈N a) : c x≠b := by
    obtain ⟨i,im,hm⟩ := mem_biUnion.mp m
    exact fun eq => col i.val (mem_sdiff.mp i.property).1 x (sub (mem_inter.mp hm).2)
      ((G.mem_neighborFinset _ _).mp (mem_inter.mp hm).1) ((h i im).trans eq.symm)
  have sep : Disjoint (N A) (N B) := Finset.disjoint_left.mpr (fun x h k => by
    have ht := color ha h; have hf := color hb k; cases e : c x <;> contradiction)
  have count := card_le_card (union_subset (ns (filter_subset ..)) (ns sdiff_subset) : N A∪N B⊆N s)
  rw [card_union_of_disjoint sep] at count
  have lo := hall A true ha
  have hi := hall B false hb
  have size : B.card+A.card=s.card := card_sdiff_add_card_eq_card (filter_subset ..)
  change s.card≤(N s).card
  omega

private theorem matched_core (F I : Finset V) (sub : I⊆F) (fc : F.card=8) (ic : I.card=5)
    (f : ↥(F\I) → V) (inj : Function.Injective f) (mate : ∀ i,f i∈mask G I i.val)
    (ht : G.CliqueFree 3) :
    let S := (F\I)∪univ.image f
    S⊆F ∧ S.card=6 ∧ (∀ x,(mask G S x).card≤3) := by
  classical
  let T := F\I
  let J := (univ : Finset T).image f
  have tc : T.card=3 := by dsimp [T]; rw [card_sdiff_of_subset sub,fc,ic]
  have jc : J.card=3 := by rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe,tc]
  have js : J⊆I := by intro y hy; obtain ⟨i,_,rfl⟩ := mem_image.mp hy; exact (mem_inter.mp (mate i)).2
  have sep : Disjoint T J := disjoint_sdiff.symm.mono_right js
  let P (i : T) : Finset V := {i.val,f i}
  have cover : (univ.biUnion P)=T∪J := by
    ext z
    constructor
    · intro h
      obtain ⟨i,_,hz⟩ := mem_biUnion.mp h
      rcases mem_insert.mp hz with rfl|hz
      · exact mem_union_left _ i.property
      · exact mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,(mem_singleton.mp hz).symm⟩)
    · intro h
      rcases mem_union.mp h with m|m
      · exact mem_biUnion.mpr ⟨⟨z,m⟩,mem_univ _,mem_insert_self _ _⟩
      · obtain ⟨i,_,rfl⟩ := mem_image.mp m
        exact mem_biUnion.mpr ⟨i,mem_univ _,mem_insert_of_mem (mem_singleton_self _)⟩
  have edge (i : T) : G.Adj i.val (f i) := (G.mem_neighborFinset _ _).mp (mem_inter.mp (mate i)).1
  refine ⟨union_subset sdiff_subset (js.trans sub),by rw [card_union_of_disjoint sep,tc,jc],?_⟩
  · intro x
    have eq : mask G (T∪J) x=univ.biUnion (fun i : T => mask G (P i) x) := by
      rw [←cover]
      ext z
      simp only [mask,mem_inter,mem_biUnion,mem_univ,true_and]
      constructor
      · rintro ⟨h,i,hi⟩; exact ⟨i,h,hi⟩
      · rintro ⟨i,h,hi⟩; exact ⟨h,i,hi⟩
    have one (i : T) : (mask G (P i) x).card≤1 := by
      by_cases h : G.Adj x i.val
      · have miss : ¬G.Adj x (f i) := fun g => neighbor_independent G ht x _ _
          ((G.mem_neighborFinset _ _).mpr h) ((G.mem_neighborFinset _ _).mpr g) (edge i)
        exact (card_le_card (show mask G (P i) x⊆{i.val} from by
          intro z hz; rcases mem_insert.mp (mem_inter.mp hz).2 with rfl|m
          · exact mem_singleton_self _
          · exact (miss ((mem_singleton.mp m) ▸ (G.mem_neighborFinset _ _).mp (mem_inter.mp hz).1)).elim)).trans_eq (card_singleton _)
      · exact (card_le_card (show mask G (P i) x⊆{f i} from by
          intro z hz; rcases mem_insert.mp (mem_inter.mp hz).2 with rfl|m
          · exact (h ((G.mem_neighborFinset _ _).mp (mem_inter.mp hz).1)).elim
          · exact m)).trans_eq (card_singleton _)
    rw [eq]
    exact (card_biUnion_le.trans (sum_le_sum (fun i _ => one i))).trans_eq (by simp [tc])

private theorem change_roots (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let U := (G.neighborFinset u).erase v
    let D := (G.neighborFinset v).erase u
    let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
    (G.induce (F:Set V)).edgeFinset.card=7 →
    ∀ S⊆F,S.card=6 → (∀ x,(mask G S x).card≤3) →
    let d := fun x => 8-G.degree x
    let h := fun x => 3-(mask G S x).card
    let r := ∑ x∈F\S,(mask G F x).card
    (∑ x∈C,h x)+r=2+(∑ x∈S,d x) ∧
    (∑ x∈C,(h x+d x))+r≤4 ∧
    (0<r → ∃ x∈U,∃ y∈D,G.Adj x y ∧ G.degree x=8 ∧ G.degree y=8 ∧
      (mask G S x).card=3 ∧ (mask G S y).card=3 ∧ mask G S x∪mask G S y=S) := by
  classical
  intro F U D C seven S ss sc lim d h r
  let a (X : Finset V) (x : V) := (mask G X x).card
  let w (x : V) := h x+d x
  obtain ⟨join,sep,uc,dc,_,_⟩ := root_sides G sat.prop uv du dv
  change U∪D=C at join
  change Disjoint U D at sep
  obtain ⟨fc,cc,_,balance,_⟩ := residual_edge_frame G sat.prop order cap uv du dv
  change F.card=8 at fc
  change C.card=12 at cc
  have volume (x) (xf : x∈F) : a C x+(a F x+d x)=8 := balance x xf
  have budget : (∑ x∈C,d x)+(∑ x∈S,d x)≤2 := by
    have cf : Disjoint C F := disjoint_compl_right.mono_left sdiff_subset
    have fr : Disjoint ({u,v}:Finset V) F := by
      apply Finset.disjoint_left.mpr
      intro x hx xf
      have no : ¬G.Adj u x ∧ ¬G.Adj v x := by simpa [F] using xf
      rcases mem_insert.mp hx with rfl|hx
      · exact no.2 uv.symm
      · exact no.1 ((mem_singleton.mp hx).symm ▸ uv)
    have sep' : Disjoint ({u,v}:Finset V) (C∪S) :=
      disjoint_union_right.mpr ⟨disjoint_sdiff,fr.mono_right ss⟩
    have b := FullCycle.nonroot_budget G order mass cap uv du dv (C∪S) sep'
    rwa [sum_union (cf.mono_right ss)] at b
  have hs := sum_congr (s₁:=C) rfl (fun x _ => show h x+a S x=3 from Nat.sub_add_cancel (lim x))
  have vs := sum_congr (s₁:=S) rfl (fun x xm => volume x (ss xm))
  have vf := sum_congr (s₁:=F) rfl (fun x xm => volume x xm)
  have cross (X Y : Finset V) : (∑ x∈X,a Y x)=∑ x∈Y,a X x := internal_sum G X Y
  rw [sum_add_distrib,cross C S,sum_const,cc,Nat.nsmul_eq_mul] at hs
  rw [sum_add_distrib,sum_add_distrib,sum_const,sc,Nat.nsmul_eq_mul] at vs
  rw [sum_add_distrib,sum_add_distrib,←cross C F,sum_const,fc,Nat.nsmul_eq_mul] at vf
  have degsum : (∑ x∈F,a F x)=14 := (FiveHighParts.induced_volume G F).trans (by rw [seven])
  have remainder : r+(∑ x∈S,a F x)=14 := (sum_sdiff ss).trans degsum
  have exactH : (∑ x∈C,h x)+r=2+(∑ x∈S,d x) := by omega
  have exactW : (∑ x∈C,w x)+r≤4 := by dsimp only [w]; rw [sum_add_distrib]; omega
  refine ⟨exactH,exactW,?_⟩
  intro positive
  obtain ⟨rowsU,rowsD⟩ := TwelveResidual.central_pairs G sat cap uv du dv
  have row (X Y : Finset V) (yc : Y.card=6)
      (rows : ∀ x∈X,(Y\G.neighborFinset x).card+1=a F x+d x) (x) (xm : x∈X) :
      a Y x+(a F x+d x)=7 := by
    have z := rows x xm
    have eq : (Y\G.neighborFinset x).card=6-a Y x := by rw [card_sdiff,yc]; rfl
    have bound : a Y x≤6 := (card_le_card inter_subset_right).trans_eq yc
    omega
  have up := row U D dc rowsU
  have down := row D U uc rowsD
  have sumU := sum_congr (s₁:=U) rfl up
  have sumD := sum_congr (s₁:=D) rfl down
  rw [sum_add_distrib,sum_add_distrib,sum_const,uc,Nat.nsmul_eq_mul] at sumU
  rw [sum_add_distrib,sum_add_distrib,←cross U D,sum_const,dc,Nat.nsmul_eq_mul] at sumD
  have unionSum (f : V → ℕ) : (∑ x∈C,f x)=(∑ x∈U,f x)+(∑ x∈D,f x) := join ▸ sum_union sep
  have centre : 16≤∑ x∈U,a D x := by
    rw [unionSum (a F)] at vf
    rw [unionSum d] at budget
    omega
  have charge (X Y : Finset V) (eq : ∀ x∈X,a Y x+(a F x+d x)=7) (x) (xm : x∈X) (non : w x≠0) :
      a Y x≤5*w x := by
    have base := eq x xm
    have mono : a S x≤a F x := card_le_card (inter_subset_inter_left ss)
    have gap : h x+a S x=3 := Nat.sub_add_cancel (lim x)
    dsimp only [w] at *
    omega
  have hit : ∃ x∈U,∃ y∈D,G.Adj x y ∧ w x=0 ∧ w y=0 := by
    by_contra! no
    let L := U.filter (fun x => w x≠0)
    let R := D.filter (fun x => w x≠0)
    have ls : L⊆U := filter_subset ..
    have restriction (x) (xm : x∈U\L) : mask G D x⊆mask G R x := by
      intro y hy
      have good : w x=0 := by
        by_contra ne
        exact (mem_sdiff.mp xm).2 (mem_filter.mpr ⟨(mem_sdiff.mp xm).1,ne⟩)
      have ym := (mem_inter.mp hy).2
      have xy := (G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1
      exact mem_inter.mpr ⟨(mem_inter.mp hy).1,mem_filter.mpr ⟨ym,no x (mem_sdiff.mp xm).1 y ym xy good⟩⟩
    have goodCost := (sum_le_sum (fun x xm => card_le_card (restriction x xm))).trans
      (sum_le_sum_of_subset (f:=a R) (sdiff_subset : U\L⊆U))
    change (∑ x∈U\L,a D x)≤∑ x∈U,a R x at goodCost
    rw [cross U R] at goodCost
    have badCost (X Y : Finset V) (eq : ∀ x∈X,a Y x+(a F x+d x)=7) :
        (∑ x∈X.filter (fun z => w z≠0),a Y x)≤5*(∑ x∈X,w x) := by
      have pay := sum_le_sum (fun x (xm : x∈X.filter (fun z => w z≠0)) =>
        charge X Y eq x (mem_filter.mp xm).1 (mem_filter.mp xm).2)
      rw [←mul_sum] at pay
      exact pay.trans (Nat.mul_le_mul_left 5 (sum_le_sum_of_subset (filter_subset ..)))
    have l : (∑ x∈L,a D x)≤5*(∑ x∈U,w x) := badCost U D up
    have r' : (∑ x∈R,a U x)≤5*(∑ x∈D,w x) := badCost D U down
    have split := sum_sdiff ls (f:=a D)
    rw [unionSum w] at exactW
    omega
  obtain ⟨x,xu,y,yd,xy,wx,wy⟩ := hit
  have state (z : V) (zero : w z=0) : G.degree z=8 ∧ a S z=3 := by
    have bound : a S z≤3 := lim z
    have c := cap z
    change 3-a S z+(8-G.degree z)=0 at zero
    omega
  obtain ⟨dx,sx⟩ := state x wx
  obtain ⟨dy,sy⟩ := state y wy
  refine ⟨x,xu,y,yd,xy,dx,dy,sx,sy,eq_of_subset_of_card_le (union_subset inter_subset_right inter_subset_right) ?_⟩
  rw [card_union_of_disjoint (mask_disjoint G sat.prop S xy),sc]
  change 6≤a S x+a S y
  omega

open private NineCover.six_outside NineCover.proper from NineReroot

-- If every edge has endpoint degree sum at most five, then twice the
-- sum of squared degrees is at most five times the sum of degrees.
-- For integer degrees d²+6 ≥ 5d; on six vertices this forces e ≤ 7.
private theorem dense_six (ht : G.CliqueFree 3) (R : Finset V) (six : R.card=6)
    (many : 8≤(G.induce (R:Set V)).edgeFinset.card) :
    ∃ c : V → Bool,∀ a∈R,∀ b∈R,G.Adj a b → c a≠c b := by
  classical
  let k (x : V) := (mask G R x).card
  have vol : (∑ x∈R,k x)=2*(G.induce (R:Set V)).edgeFinset.card := FiveHighParts.induced_volume G R
  have large : ∃ x∈R,∃ y∈R,G.Adj x y ∧ 6≤k x+k y := by
    by_contra! no
    let arc (x y : V) : ℕ := if G.Adj x y then 1 else 0
    have row (x) : (∑ y∈R,arc x y)=k x := by
      simp only [arc,sum_boole,Nat.cast_id]
      congr 1
      ext y; simp [mask,and_comm]
    have first (x) : (∑ y∈R,arc x y*k x)=k x*k x := by rw [←sum_mul,row]
    have forward : (∑ x∈R,∑ y∈R,arc x y*k x)=∑ x∈R,k x*k x :=
      sum_congr rfl (fun x _ => first x)
    have reverse : (∑ x∈R,∑ y∈R,arc x y*k y)=∑ x∈R,k x*k x := by
      rw [sum_comm]
      exact sum_congr rfl (fun x _ => by simpa only [arc,G.adj_comm (v:=x)] using first x)
    have price (x) (xm : x∈R) (y) (ym : y∈R) : arc x y*k x+arc x y*k y≤5*arc x y := by
      by_cases e : G.Adj x y
      · have := no x xm y ym e; simp [arc,e]; omega
      · simp [arc,e]
    have pay := sum_le_sum (fun x xm => sum_le_sum (fun y ym => price x xm y ym))
    simp only [sum_add_distrib,←mul_sum,forward,reverse,row] at pay
    have intBound (z : ℕ) : 5*z≤z*z+6 := by
      by_cases h : z≤2
      · interval_cases z <;> decide
      · have hb : 3≤z := by omega
        obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hb
        nlinarith
    have low := sum_le_sum (s:=R) (fun x _ => intBound (k x))
    rw [←mul_sum,sum_add_distrib,sum_const,six,Nat.nsmul_eq_mul] at low
    omega
  obtain ⟨x,_,y,_,xy,lb⟩ := large
  let P := mask G R x
  let Q := mask G R y
  have cover : P∪Q=R := eq_of_subset_of_card_le (union_subset inter_subset_right inter_subset_right) (by
    rw [six,card_union_of_disjoint (mask_disjoint G ht R xy)]; exact lb)
  have ind (z : V) : Independent G (mask G R z) := fun i im j jm =>
    neighbor_independent G ht z i j (mem_inter.mp im).1 (mem_inter.mp jm).1
  exact ⟨_,cover ▸ NineCover.proper G P Q (ind x) (ind y)⟩

private theorem six_sparse (ht : G.CliqueFree 3) (cap : ∀ x,G.degree x≤8)
    (x y : V) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let R := (G.neighborFinset x∪G.neighborFinset y)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card≤7 := by
  classical
  intro R six
  by_contra! many
  have bound := NineCover.six_outside G ht cap x y bad six (dense_six G ht R six many)
  change 2*(G.induce (R:Set V)).edgeFinset.card+(∑ i∈R,(8-G.degree i))≤12 at bound
  omega


/-- Two neighbourhoods leaving just six vertices with at least eight
internal edges guarantee a seventeen-edge cut of the entire graph. -/
theorem dense_six_neighbourhood_cut (ht : G.CliqueFree 3) (cap : ∀ x,G.degree x≤8) :
    ∀ x y : V,let R := (G.neighborFinset x∪G.neighborFinset y)ᶜ
    R.card=6 → 8≤(G.induce (R:Set V)).edgeFinset.card → ∃ c : V → Bool,lossOn G univ c≤34 := by
  intro x y R six eight
  by_contra bad
  exact (Nat.not_succ_le_self 7) (eight.trans (six_sparse G ht cap x y bad six))

#print axioms dense_six_neighbourhood_cut

/-- In a seven-edge obstruction a root-side five-set leaves three
vertices matched into that five-set. Either two residual isolates
leave a three-by-three core, or new degree-eight roots cover six of
the original residual vertices. Their own six-vertex residual has
at most seven edges. -/
theorem adjacent_sevens_seven_matched_roots_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let U := (G.neighborFinset u).erase v
    let D := (G.neighborFinset v).erase u
    (G.induce (F:Set V)).edgeFinset.card=7 → (¬∃ c : V → Bool,lossOn G univ c≤34) →
    ∃ z∈U∪D,let I := G.neighborFinset z∩F
    I.card=5 ∧ ∃ f : ↥(F\I) → V,Function.Injective f ∧ (∀ i,f i∈I ∧ G.Adj i.val (f i)) ∧
    ∃ S⊆F,S.card=6 ∧ F\I⊆S ∧ (∀ i,f i∈S) ∧ (∀ x,(G.neighborFinset x∩S).card≤3) ∧
      (∑ x∈U∪D,((3-(G.neighborFinset x∩S).card)+(8-G.degree x))) +
        (∑ i∈F\S,(G.neighborFinset i∩F).card)≤4 ∧
      (((∀ i∈F\S,G.neighborFinset i∩F=∅) ∧
        ∃ P Q : Finset V,P∪Q=S ∧ P.card=3 ∧ Q.card=3 ∧
          (∀ a∈P,∀ b∈P,¬G.Adj a b) ∧ (∀ a∈Q,∀ b∈Q,¬G.Adj a b)) ∨
       ∃ x∈U,∃ y∈D,G.Adj x y ∧ G.degree x=8 ∧ G.degree y=8 ∧
         (G.neighborFinset x∩S).card=3 ∧ (G.neighborFinset y∩S).card=3 ∧
         (G.neighborFinset x∩S)∪(G.neighborFinset y∩S)=S ∧
         let R := (G.neighborFinset x∪G.neighborFinset y)ᶜ
         R.card=6 ∧ (R∩F).card≤2 ∧ (∀ a∈R∩F,∀ b∈R∩F,¬G.Adj a b) ∧
         (G.induce (R:Set V)).edgeFinset.card≤7) := by
  classical
  intro F U D seven bad
  obtain ⟨z,zm,wide⟩ := SevenWidth.adjacent_sevens_seven_five_neighbours_86 G sat order mass cap uv du dv seven
  obtain ⟨join,_,_,_,_,_⟩ := root_sides G sat.prop uv du dv
  let I := mask G F z
  have sub : I⊆F := inter_subset_right
  have free : Independent G I := fun a am b bm =>
    neighbor_independent G sat.prop z a b (mem_inter.mp am).1 (mem_inter.mp bm).1
  have limit (X : Finset V) (xs : X⊆F) (xf : Independent G X) : X.card≤5 := by
    by_contra! six
    exact bad (DoubleSix.adjacent_sevens_six_independent_cut_86 G sat order mass cap uv du dv X xs six xf)
  have ic : I.card=5 := Nat.le_antisymm (limit I sub free) wide
  obtain ⟨c,col⟩ := NineRim.adjacent_sevens_nine_bipartite_86 G sat order mass cap uv du dv (seven.le.trans (by decide))
  have fc : F.card=8 := (residual_edge_frame G sat.prop order cap uv du dv).1
  obtain ⟨f,inj,adj⟩ := cover_matching G F I sub free (fun X xs xf => ic.symm ▸ limit X xs xf) c col
  let S := (F\I)∪univ.image f
  have ts : F\I⊆S := subset_union_left
  obtain ⟨ss,sc,thin⟩ := matched_core G F I sub fc ic f inj adj sat.prop
  change S⊆F at ss
  change S.card=6 at sc
  have outside : (F\S).card=2 := by rw [card_sdiff_of_subset ss,fc,sc]
  have remI : F\S⊆I := by
    intro i im
    by_contra no
    exact (mem_sdiff.mp im).2 (ts (mem_sdiff.mpr ⟨(mem_sdiff.mp im).1,no⟩))
  let r := ∑ x∈F\S,(mask G F x).card
  obtain ⟨_,paid,roots⟩ := change_roots G sat order mass cap uv du dv seven S ss sc thin
  refine ⟨z,join.symm ▸ zm,ic,f,inj,(fun i => ⟨(mem_inter.mp (adj i)).2,
    (G.mem_neighborFinset _ _).mp (mem_inter.mp (adj i)).1⟩),S,ss,sc,ts,
    (fun i => mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)),thin,?_,?_⟩
  · change U∪D=(G.neighborFinset u∪G.neighborFinset v)\{u,v} at join
    rw [join]
    exact paid
  by_cases zero : r=0
  · left
    have empty (i) (im : i∈F\S) : mask G F i=∅ := card_eq_zero.mp ((sum_eq_zero_iff.mp zero) i im)
    refine ⟨empty,?_⟩
    let P := S.filter (fun i => c i=true)
    let Q := S\P
    have ps : P⊆S := filter_subset ..
    have qs : Q⊆S := sdiff_subset
    have sameQ (i) (im : i∈Q) : c i=false := by
      by_contra! ne
      exact (mem_sdiff.mp im).2 (mem_filter.mpr ⟨(mem_sdiff.mp im).1,by simpa using ne⟩)
    have ip : Independent G P := fun a am b bm e => col a (ss (ps am)) b (ss (ps bm)) e
      ((mem_filter.mp am).2.trans (mem_filter.mp bm).2.symm)
    have iq : Independent G Q := fun a am b bm e => col a (ss (qs am)) b (ss (qs bm)) e
      ((sameQ a am).trans (sameQ b bm).symm)
    have half (X : Finset V) (xs : X⊆S) (xf : Independent G X) : X.card≤3 := by
      have total : X∪(F\S)⊆F := union_subset (xs.trans ss) sdiff_subset
      have miss (i) (im : i∈F\S) (j) (jm : j∈F) (e : G.Adj i j) : False := by
        exact (notMem_empty j) (empty i im ▸ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,jm⟩ : j∈mask G F i))
      have ind : Independent G (X∪(F\S)) := by
        intro i im j jm e
        rcases mem_union.mp im with ix|ir
        · rcases mem_union.mp jm with jx|jr
          · exact xf i ix j jx e
          · exact miss j jr i (ss (xs ix)) e.symm
        · exact miss i ir j (total jm) e
      have n := limit _ total ind
      rw [card_union_of_disjoint (disjoint_sdiff.mono_left xs),outside] at n
      omega
    have a := half P ps ip
    have b := half Q qs iq
    have size : Q.card+P.card=S.card := card_sdiff_add_card_eq_card ps
    exact ⟨P,Q,(union_comm ..).trans (sdiff_union_of_subset ps),by omega,by omega,ip,iq⟩
  · right
    obtain ⟨x,xu,y,yd,xy,dx,dy,sx,sy,cover⟩ := roots (Nat.pos_of_ne_zero zero)
    let R := (G.neighborFinset x∪G.neighborFinset y)ᶜ
    have dis : Disjoint (G.neighborFinset x) (G.neighborFinset y) := by
      simpa [mask] using mask_disjoint G sat.prop univ xy
    have rc : R.card=6 := by
      simp only [R,card_compl,order,card_union_of_disjoint dis,G.card_neighborFinset_eq_degree,dx,dy]
    have left : R∩F⊆F\S := by
      intro i im
      refine mem_sdiff.mpr ⟨(mem_inter.mp im).2,fun si => ?_⟩
      have no := mem_compl.mp (mem_inter.mp im).1
      rcases mem_union.mp (cover.symm ▸ si) with xm|ym
      · exact no (mem_union_left _ (mem_inter.mp xm).1)
      · exact no (mem_union_right _ (mem_inter.mp ym).1)
    exact ⟨x,xu,y,yd,xy,dx,dy,sx,sy,cover,rc,(card_le_card left).trans_eq outside,
      fun a am b bm => free a (remI (left am)) b (remI (left bm)),six_sparse G sat.prop cap x y bad rc⟩

#print axioms adjacent_sevens_seven_matched_roots_86

end Erdos23AdjacentNine.SevenTransversal
