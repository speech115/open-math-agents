import DegreeFiveResidual

/-! The 86-edge stratum with at most two degree-nine vertices. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.TwoNinesCut86
open private mask mask_disjoint neighbor_independent Independent internal_sum from AdjacentNine
open private DegreeFiveResidual.independent_cap DegreeFiveResidual.group_bound from DegreeFiveResidual
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Every maximal triangle-free graph of order 22 and size 86, of maximum degree
at most nine with at most two vertices of degree nine, has a cut losing at most
seventeen undirected edges. -/
theorem at_most_two (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (few : (univ.filter fun x => G.degree x=9).card≤2) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let A := univ.filter fun x => G.degree x=9
  have pos := (SingleEdgeCut.degree_nine_frontier G sat order mass cap bad).1
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<A.card from pos)
  have da : G.degree a=9 := (mem_filter.mp ha).2
  let S := G.neighborFinset a
  let B := Sᶜ\A
  let M := mask G S
  let N := mask G B
  let X := B.filter fun x => (N x).card=3
  let F := B.filter fun x => (N x).card=4
  let L := B.filter fun x => (N x).card=5
  let E (x : V) := S\M x
  let P (x : V) := F.filter fun y => M y=E x
  let C (x : V) := X.filter fun y => E y=E x
  have none (l) (lb : l∈B) : (N l).card≠5 := fun d =>
    bad (DegreeFiveResidual.cut_at_five G sat order mass cap few a da ⟨l,lb,d⟩)
  have empty : L=∅ := eq_empty_iff_forall_notMem.mpr fun l hl => none l (mem_filter.mp hl).1 (mem_filter.mp hl).2
  obtain ⟨_,balance,counts⟩ := NineteenResidual86.twenty_edge_profile G sat order mass cap few bad a da
  change ∀ x∈B,G.degree x=8 ∧ (N x).card+(M x).card=8 at balance
  change (X.card=4 ∧ F.card=7 ∧ L.card=0) ∨ (X.card=5 ∧ F.card=5 ∧ L.card=1) at counts
  obtain ⟨xc,fc,_⟩ := counts.resolve_right (by simp [empty])
  have bc := (TwoHigh86.eleven_vertex_residual G sat order mass cap few bad a da).1
  change B.card=11 at bc
  have nine : S.card=9 := (G.card_neighborFinset_eq_degree a).trans da
  have ms (x : V) : M x⊆S := inter_subset_right
  have xb : X⊆B := filter_subset _ _
  have fb : F⊆B := filter_subset _ _
  have oo {x} (hx : x∈B) : x∉S := mem_compl.mp (mem_sdiff.mp hx).1
  have xf {x} (hx : x∈X) : (M x).card=5 := by have := (balance x (xb hx)).2; have h := (mem_filter.mp hx).2; omega
  have ff {x} (hx : x∈F) : (M x).card=4 := by have := (balance x (fb hx)).2; have h := (mem_filter.mp hx).2; omega
  have xd {x} (hx : x∈X) : (N x).card=3 := (mem_filter.mp hx).2
  have fd {y} (hy : y∈F) : (N y).card=4 := (mem_filter.mp hy).2
  have dx : Disjoint X F := disjoint_left.mpr fun _ x f => by have := xd x; have := fd f; omega
  have split : X∪F=B := by
    apply eq_of_subset_of_card_le (union_subset xb fb)
    rw [card_union_of_disjoint dx,xc,fc,bc]
  have parts {y} (hy : y∈B) : y∈X ∨ y∈F := mem_union.mp (split ▸ hy : y∈X∪F)
  have es (x) : E x⊆S := sdiff_subset
  have ec {x} (hx : x∈X) : (E x).card=4 := by rw [show E x=S\M x from rfl,card_sdiff_of_subset (ms x),nine,xf hx]
  have back (x) : S\E x=M x := by simp [E,inter_eq_right.mpr (ms x)]
  have ix : Independent G X := by
    intro x hx z hz adj
    have h := card_le_card (union_subset (ms x) (ms z))
    rw [card_union_of_disjoint (mask_disjoint G sat.prop S adj),xf hx,xf hz,nine] at h; omega
  have comp {x y} (hx : x∈X) (hy : y∈F) (xy : G.Adj x y) : M y=E x := by
    apply eq_of_subset_of_card_le (fun z zm => mem_sdiff.mpr ⟨ms y zm,fun h => disjoint_left.mp (mask_disjoint G sat.prop S xy) h zm⟩)
    rw [ec hx,ff hy]
  have pf (x) : P x⊆F := filter_subset _ _
  have inc (x) (hx : x∈X) : N x⊆P x := by
    intro y hy
    have xy := (G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1
    rcases parts (mem_inter.mp hy).2 with yx|yf
    · exact (ix x hx y yx xy).elim
    · exact mem_filter.mpr ⟨yf,comp hx yf xy⟩
  have lo (x) (hx : x∈X) : 3≤(P x).card := xd hx ▸ card_le_card (inc x hx)
  have sep {x w : V} (ne : E x≠E w) : Disjoint (P x) (P w) :=
    disjoint_left.mpr fun _ h k => ne ((mem_filter.mp h).2.symm.trans (mem_filter.mp k).2)
  have group := DegreeFiveResidual.group_bound G sat.prop a (S:=S) rfl (fun _ h => oo h)
    (DegreeFiveResidual.independent_cap G sat order mass cap few bad) (B:=B)
  obtain ⟨b,bx⟩ := card_pos.mp (show 0<X.card by omega)
  obtain ⟨w,wx,wb⟩ : ∃ w∈X,E w≠E b := by
    by_contra! uniform
    let T := F\P b
    have tc : T.card≤4 := by
      have t := card_sdiff_of_subset (pf b)
      change T.card=_ at t; have := lo b bx; omega
    have row {z} (zt : z∈T) : Disjoint (M z) (E b) := by
      obtain ⟨zf,zp⟩ := mem_sdiff.mp zt
      have hr : ∃ y∈N z,y∈P b := by
        by_contra! no
        have incl : N z⊆T.erase z := by
          intro y ny
          have zy := (G.mem_neighborFinset _ _).mp (mem_inter.mp ny).1
          refine mem_erase.mpr ⟨zy.ne.symm,?_⟩
          rcases parts (mem_inter.mp ny).2 with yx|yf
          · exact (zp (mem_filter.mpr ⟨zf,(comp yx zf zy.symm).trans (uniform y yx)⟩)).elim
          · exact mem_sdiff.mpr ⟨yf,no y ny⟩
        have h := card_le_card incl
        rw [fd zf,card_erase_of_mem zt] at h; omega
      obtain ⟨y,ny,yp⟩ := hr
      have dis := mask_disjoint G sat.prop S ((G.mem_neighborFinset _ _).mp (mem_inter.mp ny).1)
      change Disjoint (M z) (M y) at dis
      rwa [(mem_filter.mp yp).2] at dis
    have inside {z} (zt : z∈T) : M z⊆M b := by
      rw [←back b]
      exact fun s h => mem_sdiff.mpr ⟨ms z h,fun he => disjoint_left.mp (row zt) h he⟩
    have atMost : T.card≤1 := by
      by_contra! h
      obtain ⟨y,z,yt,zt,ne⟩ := one_lt_card_iff.mp h
      have sum := card_le_card (union_subset (inside yt) (inside zt))
      have e := card_union_add_card_inter (M y) (M z)
      rw [ff (mem_sdiff.mp yt).1,ff (mem_sdiff.mp zt).1] at e
      rw [xf bx] at sum
      obtain ⟨s,si⟩ := card_pos.mp (show 0<(M y∩M z).card by omega)
      have sb := inside yt (mem_inter.mp si).1
      have same (u) (ux : u∈X) : M u=M b :=
        (back u).symm.trans ((congrArg (fun k => S\k) (uniform u ux)).trans (back b))
      let Z : Finset V := X∪{y,z}
      have bound := group Z (E b) (union_subset xb (insert_subset (fb (mem_sdiff.mp yt).1) (singleton_subset_iff.mpr (fb (mem_sdiff.mp zt).1)))) (es b) s
        (fun u hu => by
          change s∈M u
          rcases mem_union.mp hu with ux|p
          · exact same u ux ▸ sb
          · rcases mem_insert.mp p with rfl|q
            · exact (mem_inter.mp si).1
            · exact mem_singleton.mp q ▸ (mem_inter.mp si).2)
        (fun u hu => by
          change Disjoint (M u) (E b)
          rcases mem_union.mp hu with ux|p
          · rw [same u ux]; exact disjoint_sdiff_self_right
          · rcases mem_insert.mp p with rfl|q
            · exact row yt
            · exact mem_singleton.mp q ▸ row zt)
      have sep' : Disjoint X {y,z} := dx.mono_right (insert_subset (mem_sdiff.mp yt).1 (singleton_subset_iff.mpr (mem_sdiff.mp zt).1))
      change (X∪{y,z}).card+_≤9 at bound
      rw [card_union_of_disjoint sep',card_pair ne,xc,ec bx] at bound; omega
    have pp : Independent G (P b) := by
      obtain ⟨s,se⟩ := card_pos.mp (show 0<(E b).card by rw [ec bx]; decide)
      have see (y) (yp : y∈P b) : s∈M y := (mem_filter.mp yp).2 ▸ se
      exact fun y yp z zp yz => disjoint_left.mp (mask_disjoint G sat.prop S yz) (see y yp) (see z zp)
    have floor (y) (yp : y∈P b) : 3≤(mask G X y).card := by
      have sub : N y⊆mask G X y∪T := by
        intro z nz
        have yz := (G.mem_neighborFinset _ _).mp (mem_inter.mp nz).1
        rcases parts (mem_inter.mp nz).2 with x|f
        · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp nz).1,x⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨f,fun p => pp y yp z p yz⟩)
      have := card_le_card sub; have := card_union_le (mask G X y) T; have := fd (pf b yp); omega
    have low := sum_le_sum floor
    have upper := sum_le_sum (s:=X) (fun x hx => show (mask G (P b) x).card≤3 by
      have sub : mask G (P b) x⊆N x := fun y h => mem_inter.mpr ⟨(mem_inter.mp h).1,fb (pf b (mem_inter.mp h).2)⟩
      exact (card_le_card sub).trans_eq (xd hx))
    rw [sum_const,Nat.nsmul_eq_mul,internal_sum G (P b) X] at low
    rw [sum_const,Nat.nsmul_eq_mul,xc] at upper
    have count := card_sdiff_of_subset (pf b)
    change T.card=_ at count; omega
  have disP := sep wb
  have coverX (v) (vx : v∈X) : E v=E w ∨ E v=E b := by
    by_contra! ne
    have disj : Disjoint (P v) (P w∪P b) := Finset.disjoint_union_right.mpr ⟨sep ne.1,sep ne.2⟩
    have h := card_le_card (union_subset (pf v) (union_subset (pf w) (pf b)))
    rw [card_union_of_disjoint disj,card_union_of_disjoint disP,fc] at h
    have := lo v vx; have := lo w wx; have := lo b bx; omega
  let T := F\(P w∪P b)
  have rest := card_sdiff_of_subset (union_subset (pf w) (pf b))
  rw [card_union_of_disjoint disP,fc] at rest
  change T.card=_ at rest
  have lw := lo w wx; have lb := lo b bx
  have tc : T.card≤1 := by omega
  have de : Disjoint (E w) (E b) := by
    by_contra no
    obtain ⟨s,si⟩ := not_disjoint_iff_nonempty_inter.mp no
    have hit {y} (hy : y∈P w∪P b) : s∈M y := by
      rcases mem_union.mp hy with p|p
      · exact (mem_filter.mp p).2 ▸ (mem_inter.mp si).1
      · exact (mem_filter.mp p).2 ▸ (mem_inter.mp si).2
    have indep : Independent G (P w∪P b) := fun y hy z hz yz =>
      disjoint_left.mp (mask_disjoint G sat.prop S yz) (hit hy) (hit hz)
    have large (v) (vx : v∈X) (sub : P v⊆P w∪P b) : 3≤(C v).card := by
      obtain ⟨y,yp⟩ := card_pos.mp (show 0<(P v).card by have := lo v vx; omega)
      have yf := pf v yp
      have inc' : N y⊆C v∪T := by
        intro z h
        have yz := (G.mem_neighborFinset _ _).mp (mem_inter.mp h).1
        rcases parts (mem_inter.mp h).2 with zx|zf
        · exact mem_union_left _ (mem_filter.mpr ⟨zx,(comp zx yf yz.symm).symm.trans (mem_filter.mp yp).2⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨zf,fun p => indep y (sub yp) z p yz⟩)
      have := card_le_card inc'; have := card_union_le (C v) T; have := fd yf; omega
    have m := large w wx subset_union_left; have n := large b bx subset_union_right
    have cd : Disjoint (C w) (C b) := disjoint_left.mpr fun _ h k => wb ((mem_filter.mp h).2.symm.trans (mem_filter.mp k).2)
    have u := card_le_card (show C w∪C b⊆X from union_subset (filter_subset _ _) (filter_subset _ _))
    rw [card_union_of_disjoint cd,xc] at u; omega
  have coverF (y) (yf : y∈F) : M y=E w ∨ M y=E b := by
    by_contra! ne
    have yt : y∈T := mem_sdiff.mpr ⟨yf,fun m => (mem_union.mp m).elim (fun h => ne.1 (mem_filter.mp h).2) (fun h => ne.2 (mem_filter.mp h).2)⟩
    have tp := card_pos.mpr (show T.Nonempty from ⟨y,yt⟩)
    have sides := card_le_card (union_subset (pf w) (pf b))
    rw [card_union_of_disjoint disP,fc] at sides
    have mw : (P w).card=3 := by omega
    have mb : (P b).card=3 := by omega
    have nf : N y⊆P w∪P b := by
      intro z nz
      have yz := (G.mem_neighborFinset _ _).mp (mem_inter.mp nz).1
      rcases parts (mem_inter.mp nz).2 with zx|zf
      · have eq := comp zx yf yz.symm
        exact ((coverX z zx).elim (fun h => ne.1 (eq.trans h)) (fun h => ne.2 (eq.trans h))).elim
      · by_contra no
        exact yz.ne (card_le_one.mp tc y yt z (mem_sdiff.mpr ⟨zf,no⟩))
    have meet (i j : V) (count : (P j).card=3) (covered : N y⊆P i∪P j) : Disjoint (M y) (E i) := by
      obtain ⟨z,nz,zp⟩ : ∃ z∈N y,z∈P i := by
        by_contra! no
        have sub : N y⊆P j := fun z h => (mem_union.mp (covered h)).resolve_left (no z h)
        have := card_le_card sub; have := fd yf; omega
      have d := mask_disjoint G sat.prop S ((G.mem_neighborFinset _ _).mp (mem_inter.mp nz).1)
      change Disjoint (M y) (M z) at d
      rwa [(mem_filter.mp zp).2] at d
    have dw := meet w b mb nf; have db := meet b w mw (by rwa [union_comm])
    have outside : M y⊆S\(E w∪E b) := fun s h => mem_sdiff.mpr ⟨ms y h,fun e =>
      (mem_union.mp e).elim (fun sw => disjoint_left.mp dw h sw) (fun sb => disjoint_left.mp db h sb)⟩
    have bound := card_le_card outside
    rw [ff yf,card_sdiff_of_subset (union_subset (es w) (es b)),card_union_of_disjoint de,ec wx,ec bx,nine] at bound
    omega
  obtain ⟨s,sw⟩ := card_pos.mp (show 0<(E w).card by rw [ec wx]; decide)
  obtain ⟨t,tb⟩ := card_pos.mp (show 0<(E b).card by rw [ec bx]; decide)
  let Z := B.filter fun x => s∈M x ∧ Disjoint (M x) (E b)
  let W := B.filter fun x => t∈M x ∧ Disjoint (M x) (E w)
  have bz := group Z (E b) (filter_subset _ _) (es b) s
    (fun x hx => (mem_filter.mp hx).2.1) (fun x hx => (mem_filter.mp hx).2.2)
  have bw := group W (E w) (filter_subset _ _) (es w) t
    (fun x hx => (mem_filter.mp hx).2.1) (fun x hx => (mem_filter.mp hx).2.2)
  have covered : B⊆Z∪W := by
    intro x h
    rcases parts h with xh|fh
    · rcases coverX x xh with e|e
      · have m : M x=S\E w := (back x).symm.trans (congrArg (fun k => S\k) e)
        apply mem_union_right _ (mem_filter.mpr ⟨h,?_⟩)
        rw [m]; exact ⟨mem_sdiff.mpr ⟨es b tb,fun p => disjoint_left.mp de p tb⟩,disjoint_sdiff_self_left⟩
      · have m : M x=S\E b := (back x).symm.trans (congrArg (fun k => S\k) e)
        apply mem_union_left _ (mem_filter.mpr ⟨h,?_⟩)
        rw [m]; exact ⟨mem_sdiff.mpr ⟨es w sw,fun p => disjoint_left.mp de sw p⟩,disjoint_sdiff_self_left⟩
    · rcases coverF x fh with e|e
      · exact mem_union_left _ (mem_filter.mpr ⟨h,e ▸ sw,e ▸ de⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨h,e ▸ tb,e ▸ de.symm⟩)
  have := card_le_card covered
  have := card_union_le Z W
  rw [ec bx] at bz; rw [ec wx] at bw; omega

#print axioms at_most_two
/-- At 86 edges and under the degree-nine cap, a failed cut now requires three
through seven pairwise nonadjacent degree-nine vertices. -/
theorem remaining_high_counts (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let A := univ.filter fun x => G.degree x=9
    3≤A.card ∧ A.card≤7 ∧ (∀ x∈A,∀ y∈A,¬G.Adj x y) := by
  classical
  intro A
  have lower : ¬A.card≤2 := fun h => bad (at_most_two G sat order mass cap h)
  obtain ⟨_,upper,ind,_⟩ := SingleEdgeCut.degree_nine_frontier G sat order mass cap bad
  exact ⟨by omega,upper,ind⟩

#print axioms remaining_high_counts
end Erdos23AdjacentNine.TwoNinesCut86
