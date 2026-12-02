import NineteenResidual86

/-! Excluding an internal degree-five vertex in the two-high, twenty-edge residual. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.DegreeFiveResidual
open private mask mask_add mask_disjoint neighbor_independent Independent internal_sum from AdjacentNine
open private NineteenResidual86.join_independent from NineteenResidual86
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem independent_cap (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (few : (univ.filter fun x => G.degree x=9).card≤2)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (I : Finset V) (ii : Independent G I) : I.card≤9 := by
  classical
  let A := univ.filter fun x => G.degree x=9
  change A.card≤2 at few
  let δ (x : V) := 8-G.degree x
  have total := (SingleEdgeCut.degree_nine_frontier G sat order mass cap bad).2.2.2.1
  change (∑ x,δ x)=A.card+4 at total
  have bd := sum_le_sum_of_subset (f:=δ) (subset_univ I)
  have floor := sum_le_sum (s:=I) fun y _ => show 8≤G.degree y+δ y by dsimp [δ]; omega
  rw [sum_const,Nat.nsmul_eq_mul,sum_add_distrib] at floor
  have eq := independent_identity G I ii
  have no : 34<lossOn G univ (fun x => decide (x∈I)) := by by_contra! h; exact bad ⟨_,h⟩
  omega

private theorem group_bound (tri : G.CliqueFree 3) (a : V) {S B : Finset V}
    (root : S=G.neighborFinset a) (outside : ∀ y∈B,y∉S)
    (small : ∀ I : Finset V,Independent G I → I.card≤9)
    (Z H : Finset V) (zb : Z⊆B) (hs : H⊆S) (s : V)
    (see : ∀ z∈Z,s∈mask G S z) (avoid : ∀ z∈Z,Disjoint (mask G S z) H) : Z.card+H.card≤9 := by
  classical
  subst S
  have zi : Independent G Z := by
    intro x hx y hy xy
    exact disjoint_left.mp (mask_disjoint G tri (G.neighborFinset a) xy) (see x hx) (see y hy)
  have hi : Independent G H := fun x hx y hy => neighbor_independent G tri a x y (hs hx) (hs hy)
  have joined := NineteenResidual86.join_independent G zi hi (fun x hx y hy xy =>
    disjoint_left.mp (avoid x hx) (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy,hs hy⟩) hy)
  have dis : Disjoint Z H := disjoint_left.mpr fun y zy hy => outside y (zb zy) (hs hy)
  have := small _ joined
  rwa [card_union_of_disjoint dis] at this

/-- A residual vertex with five residual neighbours gives a seventeen-edge cut,
irrespective of the distinct-neighbourhood and extremality assumptions of H3. -/
theorem cut_at_five (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (few : (univ.filter fun x => G.degree x=9).card≤2) (a : V) (da : G.degree a=9)
    (high : let A := univ.filter fun x => G.degree x=9
            let B := (G.neighborFinset a)ᶜ\A
            ∃ l∈B,(G.neighborFinset l∩B).card=5) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let A := univ.filter fun x => G.degree x=9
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
  obtain ⟨l,lb,ld⟩ := high
  change l∈B at lb; change (N l).card=5 at ld
  have ll : l∈L := mem_filter.mpr ⟨lb,ld⟩
  obtain ⟨_,balance,counts⟩ := NineteenResidual86.twenty_edge_profile G sat order mass cap few bad a da
  change ∀ x∈B,G.degree x=8 ∧ (N x).card+(M x).card=8 at balance
  change (X.card=4 ∧ F.card=7 ∧ L.card=0) ∨ (X.card=5 ∧ F.card=5 ∧ L.card=1) at counts
  have pos := card_pos.mpr (show L.Nonempty from ⟨l,ll⟩)
  obtain ⟨xc,fc,lc⟩ := counts.resolve_left (by rintro ⟨_,_,h⟩; omega)
  have bc := (TwoHigh86.eleven_vertex_residual G sat order mass cap few bad a da).1
  change B.card=11 at bc
  obtain ⟨two,_,_,range,_,_,_,_⟩ := TwoHigh86.twin_profile G sat order mass cap few bad a da
  change A.card=2 at two
  have nine : S.card=9 := (G.card_neighborFinset_eq_degree a).trans da
  have ms (x : V) : M x⊆S := inter_subset_right
  have xb : X⊆B := filter_subset _ _
  have fb : F⊆B := filter_subset _ _
  have oo {x} (hx : x∈B) : x∉S := mem_compl.mp (mem_sdiff.mp hx).1
  have parts {x} (hx : x∈B) : x∈X ∨ x∈F ∨ x=l := by
    have ⟨lo,hi⟩ := range x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2
    change 3≤(M x).card at lo; change (M x).card≤5 at hi
    have bal := (balance x hx).2
    rcases (show (N x).card=3 ∨ (N x).card=4 ∨ (N x).card=5 by omega) with v|v|v
    · exact Or.inl (mem_filter.mpr ⟨hx,v⟩)
    · exact Or.inr (Or.inl (mem_filter.mpr ⟨hx,v⟩))
    · exact Or.inr (Or.inr (card_le_one.mp lc.le x (mem_filter.mpr ⟨hx,v⟩) l ll))
  have xf {x} (hx : x∈X) : (M x).card=5 := by have := (balance x (xb hx)).2; have h := (mem_filter.mp hx).2; omega
  have ff {x} (hx : x∈F) : (M x).card=4 := by have := (balance x (fb hx)).2; have h := (mem_filter.mp hx).2; omega
  have lm : (M l).card=3 := by have := (balance l lb).2; omega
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
  have adjPart {x y} (hx : x∈X) (hy : y∈N x) : y∈P x ∨ y=l := by
    obtain ⟨adj,yb⟩ := mem_inter.mp hy
    have xy := (G.mem_neighborFinset _ _).mp adj
    rcases parts yb with yx|yf|eq
    · exact (ix x hx y yx xy).elim
    · exact Or.inl (mem_filter.mpr ⟨yf,comp hx yf xy⟩)
    · exact Or.inr eq
  have support (x) (hx : x∈X) : N x⊆insert l (P x) := fun y hy =>
    mem_insert.mpr ((adjPart hx hy).symm)
  have atLeast (x) (hx : x∈X) : 2≤(P x).card := by
    have h := card_le_card (support x hx)
    have bound := card_insert_le l (P x)
    have e := (mem_filter.mp hx).2
    change (N x).card=3 at e; omega
  have forced (x) (hx : x∈X) (sz : (P x).card=2) : N x=insert l (P x) := by
    apply eq_of_subset_of_card_le (support x hx)
    have bound := card_insert_le l (P x)
    have deg := (mem_filter.mp hx).2
    change (N x).card=3 at deg; omega
  have sep {x w : V} (ne : E x≠E w) : Disjoint (P x) (P w) :=
    disjoint_left.mpr fun _ h k => ne ((mem_filter.mp h).2.symm.trans (mem_filter.mp k).2)
  have ceq {x w : V} (h : E x=E w) : P x=P w := by simp only [P,h]
  have group := group_bound G sat.prop a (S:=S) rfl (fun _ h => oo h) (independent_cap G sat order mass cap few bad) (B:=B)
  obtain ⟨b,bx⟩ := card_pos.mp (show 0<X.card by omega)
  obtain ⟨w,wx,wb⟩ : ∃ w∈X,E w≠E b := by
    by_contra! uniform
    have block {y z} (yp : y∈P b) (zb : z∈B) (zx : z∉X) (yz : G.Adj y z) : False := by
      have dis := mask_disjoint G sat.prop S yz.symm
      change Disjoint (M z) (M y) at dis
      rw [(mem_filter.mp yp).2] at dis
      obtain ⟨s,sm⟩ := card_pos.mp (show 0<(M z).card by
        have lo := (range z (mem_sdiff.mp zb).1 (mem_sdiff.mp zb).2).1
        change 3≤(M z).card at lo; omega)
      have each (x) (hx : x∈X) : M x=S\E b := (back x).symm.trans (congrArg (fun T => S\T) (uniform x hx))
      have inD : s∈S\E b := mem_sdiff.mpr ⟨ms z sm,fun m => disjoint_left.mp dis sm m⟩
      have size := group (insert z X) (E b) (insert_subset zb xb) (es b) s
        (fun x hx => by rcases mem_insert.mp hx with rfl|xx; exact sm; change s∈M x; rw [each x xx]; exact inD)
        (fun x hx => by rcases mem_insert.mp hx with rfl|xx; exact dis; change Disjoint (M x) (E b); rw [each x xx]; exact disjoint_sdiff_self_left)
      rw [card_insert_of_notMem zx,xc,ec bx] at size; omega
    have allF (y) (yf : y∈F) : y∈P b := by
      by_contra no
      let U := insert l (F\P b)
      have covered : N y⊆U.erase y := by
        intro z nz
        have adj := (G.mem_neighborFinset _ _).mp (mem_inter.mp nz).1
        refine mem_erase.mpr ⟨adj.ne.symm,?_⟩
        rcases parts (mem_inter.mp nz).2 with zx|zf|rfl
        · exact (no (mem_filter.mpr ⟨yf,(comp zx yf adj.symm).trans (uniform z zx)⟩)).elim
        · have yx : y∉X := by intro yx; have := ff yf; have := xf yx; omega
          exact mem_insert_of_mem (mem_sdiff.mpr ⟨zf,fun zp => block zp (fb yf) yx adj.symm⟩)
        · exact mem_insert_self _ _
      have m := card_le_card covered
      have yu : y∈U := mem_insert_of_mem (mem_sdiff.mpr ⟨yf,no⟩)
      have bound := card_insert_le l (F\P b)
      have card := card_sdiff_of_subset (pf b)
      have low := atLeast b bx
      have deg := (mem_filter.mp yf).2
      change (N y).card=4 at deg
      rw [card_erase_of_mem yu] at m; change U.card≤_ at bound; omega
    have each (y) (yf : y∈F) : (mask G X y).card=4 := by
      have sub : N y⊆mask G X y := fun z nz => mem_inter.mpr ⟨(mem_inter.mp nz).1,by
        by_contra zx; exact block (allF y yf) (mem_inter.mp nz).2 zx ((G.mem_neighborFinset _ _).mp (mem_inter.mp nz).1)⟩
      have eq := Subset.antisymm sub (fun z mz => mem_inter.mpr ⟨(mem_inter.mp mz).1,xb (mem_inter.mp mz).2⟩)
      exact eq ▸ (mem_filter.mp yf).2
    have bound := sum_le_sum (s:=X) fun x hx => show (mask G F x).card≤3 by
      have m := card_le_card (show mask G F x⊆N x from fun z h => mem_inter.mpr ⟨(mem_inter.mp h).1,fb (mem_inter.mp h).2⟩)
      have deg := (mem_filter.mp hx).2; change (N x).card=3 at deg; omega
    rw [internal_sum G X F,sum_congr rfl each,sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,xc,fc] at bound
    omega
  have disP := sep wb
  have coverX (v) (vx : v∈X) : E v=E w ∨ E v=E b := by
    by_contra! ne
    have disj : Disjoint (P v) (P w∪P b) := Finset.disjoint_union_right.mpr ⟨sep ne.1,sep ne.2⟩
    have sum := card_le_card (union_subset (pf v) (union_subset (pf w) (pf b)))
    rw [card_union_of_disjoint disj,card_union_of_disjoint disP,fc] at sum
    have := atLeast v vx; have := atLeast w wx; have := atLeast b bx; omega
  let U := F\(P w∪P b)
  have rest := card_sdiff_of_subset (union_subset (pf w) (pf b))
  rw [card_union_of_disjoint disP,fc] at rest
  change U.card=_ at rest
  have nsum := card_le_card (union_subset (pf w) (pf b))
  rw [card_union_of_disjoint disP,fc] at nsum
  have lw := atLeast w wx; have lb' := atLeast b bx
  have smallL (v) (vx : v∈X) (s2 : (P v).card=2) : M l⊆E v := by
    have adj : G.Adj v l := (G.mem_neighborFinset _ _).mp (mem_inter.mp (show l∈N v by rw [forced v vx s2]; exact mem_insert_self _ _)).1
    exact fun s h => mem_sdiff.mpr ⟨ms l h, fun m => disjoint_left.mp (mask_disjoint G sat.prop S adj) m h⟩
  have de : Disjoint (E w) (E b) := by
    by_contra no
    obtain ⟨s,sBoth⟩ := not_disjoint_iff_nonempty_inter.mp no
    obtain ⟨sw,sb⟩ := mem_inter.mp sBoth
    have independent : Independent G (P w∪P b) := by
      have key (y) (hy : y∈P w∪P b) : s∈M y := by
        rcases mem_union.mp hy with p|p
        · rw [(mem_filter.mp p).2]; exact sw
        · rw [(mem_filter.mp p).2]; exact sb
      exact fun y hy z hz yz => disjoint_left.mp (mask_disjoint G sat.prop S yz) (key y hy) (key z hz)
    have large (v) (vx : v∈X) (inc : P v⊆P w∪P b) : 3≤(C v).card := by
      obtain ⟨y,yp⟩ := card_pos.mp (show 0<(P v).card by have := atLeast v vx; omega)
      have yf := pf v yp
      have bound : N y⊆C v∪insert l U := by
        intro z h
        have yz := (G.mem_neighborFinset _ _).mp (mem_inter.mp h).1
        rcases parts (mem_inter.mp h).2 with zx|zf|rfl
        · exact mem_union_left _ (mem_filter.mpr ⟨zx,(comp zx yf yz.symm).symm.trans (mem_filter.mp yp).2⟩)
        · exact mem_union_right _ (mem_insert_of_mem (mem_sdiff.mpr ⟨zf,fun m => independent y (inc yp) z m yz⟩))
        · exact mem_union_right _ (mem_insert_self _ _)
      have deg := (mem_filter.mp yf).2
      change (N y).card=4 at deg
      by_cases empty : U.card=0
      · have sum := card_le_card bound
        have := card_union_le (C v) (insert l U); have := card_insert_le l U; omega
      · have count : (P v).card=2 := by
          rcases coverX v vx with hw|hb
          · rw [ceq hw]; omega
          · rw [ceq hb]; omega
        have full := forced v vx count
        have vl : G.Adj v l := (G.mem_neighborFinset _ _).mp (mem_inter.mp (show l∈N v by rw [full]; exact mem_insert_self _ _)).1
        have vy : G.Adj v y := (G.mem_neighborFinset _ _).mp (mem_inter.mp (show y∈N v by rw [full]; exact mem_insert_of_mem yp)).1
        have yl : ¬G.Adj y l := neighbor_independent G sat.prop v y l ((G.mem_neighborFinset _ _).mpr vy) ((G.mem_neighborFinset _ _).mpr vl)
        have refined : N y⊆C v∪U := by
          intro z h
          rcases mem_union.mp (bound h) with zz|zz
          · exact mem_union_left _ zz
          · rcases mem_insert.mp zz with rfl|zu
            · exact (yl ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1)).elim
            · exact mem_union_right _ zu
        have := card_le_card refined; have := card_union_le (C v) U; omega
    have m := large w wx subset_union_left
    have n := large b bx subset_union_right
    have cd : Disjoint (C w) (C b) := disjoint_left.mpr fun _ h k => wb ((mem_filter.mp h).2.symm.trans (mem_filter.mp k).2)
    have u := card_le_card (show C w∪C b⊆X from union_subset (filter_subset _ _) (filter_subset _ _))
    rw [card_union_of_disjoint cd,xc] at u; omega
  have noUnused : U.card=0 := by
    by_contra! non
    have left := smallL w wx (by omega); have right := smallL b bx (by omega)
    obtain ⟨s,sm⟩ := card_pos.mp (show 0<(M l).card by omega)
    exact disjoint_left.mp de (left sm) (right sm)
  have coverF (y) (yf : y∈F) : M y=E w ∨ M y=E b := by
    have ymem : y∈P w∪P b := by
      by_contra no; have yu : y∈U := mem_sdiff.mpr ⟨yf,no⟩
      exact notMem_empty y ((card_eq_zero.mp noUnused) ▸ yu)
    rcases mem_union.mp ymem with h|h
    · exact Or.inl (mem_filter.mp h).2
    · exact Or.inr (mem_filter.mp h).2
  have location : M l⊆E w ∨ M l⊆E b := by
    by_cases sz : (P w).card=2
    · exact Or.inl (smallL w wx sz)
    · exact Or.inr (smallL b bx (by omega))
  have impossible (u v : V) (ux : u∈X) (vx : v∈X) (disj : Disjoint (E u) (E v))
      (loc : M l⊆E u) (xs : ∀ x∈X,E x=E u ∨ E x=E v) (fs : ∀ y∈F,M y=E u ∨ M y=E v) : False := by
    obtain ⟨s,sl⟩ := card_pos.mp (show 0<(M l).card by omega)
    have su := loc sl
    obtain ⟨t,tv⟩ := card_pos.mp (show 0<(E v).card by rw [ec vx]; decide)
    let Z := B.filter fun x => s∈M x ∧ Disjoint (M x) (E v)
    let W := B.filter fun x => t∈M x ∧ Disjoint (M x) (E u)
    have bz := group Z (E v) (filter_subset _ _) (es v) s
      (fun x hx => (mem_filter.mp hx).2.1) (fun x hx => (mem_filter.mp hx).2.2)
    have bw := group W (E u) (filter_subset _ _) (es u) t
      (fun x hx => (mem_filter.mp hx).2.1) (fun x hx => (mem_filter.mp hx).2.2)
    have all : B⊆Z∪W := by
      intro x h
      rcases parts h with xh|fh|rfl
      · rcases xs x xh with e|e
        · have m : M x=S\E u := (back x).symm.trans (congrArg (fun k => S\k) e)
          apply mem_union_right _ (mem_filter.mpr ⟨h,?_⟩)
          rw [m]; exact ⟨mem_sdiff.mpr ⟨es v tv,fun p => disjoint_left.mp disj p tv⟩,disjoint_sdiff_self_left⟩
        · have m : M x=S\E v := (back x).symm.trans (congrArg (fun k => S\k) e)
          apply mem_union_left _ (mem_filter.mpr ⟨h,?_⟩)
          rw [m]; exact ⟨mem_sdiff.mpr ⟨es u su,fun p => disjoint_left.mp disj su p⟩,disjoint_sdiff_self_left⟩
      · rcases fs x fh with e|e
        · exact mem_union_left _ (mem_filter.mpr ⟨h,e ▸ su,e ▸ disj⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨h,e ▸ tv,e ▸ disj.symm⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨h,sl,disj.mono_left loc⟩)
    have := card_le_card all
    have := card_union_le Z W
    rw [ec vx] at bz; rw [ec ux] at bw; omega
  rcases location with h|h
  · exact impossible w b wx bx de h coverX coverF
  · exact impossible b w bx wx de.symm h (fun x hx => (coverX x hx).symm) (fun y hy => (coverF y hy).symm)

#print axioms cut_at_five
end Erdos23AdjacentNine.DegreeFiveResidual
