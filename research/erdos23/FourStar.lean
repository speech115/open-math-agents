import FourBlocks

/-! The four-leaf star and one isolated vertex. Neighbours shared by its
centre and the isolate see at most two residual vertices. The resulting
deficits on the two root sides constrain the degree of the isolate. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FourStar
open private mask mask_add mask_disjoint Independent independent_zero volume_union general_cut neighbor_independent
  from AdjacentNine
open private AttachmentCut.pair_count AttachmentCut.pair_edges from AttachmentCut
open private FiveHighParts.induced_volume from AdjacentNine
open private HubStar.touches HubStar.move_one from HubStar
open private SixCycleCut.nonedge_common from SixCycleCut
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem hub_cut_count (ht : G.CliqueFree 3) (cap : ∀ i,G.degree i≤8)
    {u v z : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let S := G.neighborFinset z∪{u,v}
    z∈R →
    lossOn G univ (fun i => decide (i∈S))+16*(G.degree z+2) =
      2*G.edgeFinset.card+4*(1+(G.degree z-(G.neighborFinset z∩R).card))+2*(∑ i∈S,(8-G.degree i)) := by
  classical
  intro R S zr
  obtain ⟨uz,vz⟩ : ¬G.Adj u z ∧ ¬G.Adj v z := by simpa [R] using zr
  let N := G.neighborFinset z
  let T : Finset V := {u,v}
  have dis : Disjoint N T := by simp [N,T,disjoint_insert_right,uz,vz,G.adj_comm z u,G.adj_comm z v]
  have free : Independent G N := fun i im j jm e => Finset.disjoint_left.mp (mask_disjoint G ht univ e)
    (by simpa [mask] using (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp im).symm)
    (by simpa [mask] using (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp jm).symm)
  have pair := AttachmentCut.pair_count G ht uv z
  change (∑ i∈T,(mask G N i).card)+(G.neighborFinset z∩R).card=G.degree z at pair
  have vol := volume_union G N T dis
  have two : (∑ i∈T,(mask G T i).card)=2*(G.induce (T:Set V)).edgeFinset.card := FiveHighParts.induced_volume G T
  rw [independent_zero G N free,two,AttachmentCut.pair_edges G uv] at vol
  have size : S.card=G.degree z+2 := by change (N∪T).card=_; rw [card_union_of_disjoint dis,card_pair uv.ne,G.card_neighborFinset_eq_degree]
  have row (i : V) : 8-G.degree i+((G.neighborFinset i\S).card+(mask G S i).card)=8 := by
    dsimp only [mask]; rw [card_sdiff_add_card_inter,G.card_neighborFinset_eq_degree,Nat.sub_add_cancel (cap i)]
  have tally := sum_congr (s₁:=S) rfl fun i _ => row i
  simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,size] at tally
  change (∑ i∈S,(mask G S i).card)=_ at vol
  have cut := general_cut G S
  omega

-- A vertex on the near side that sees both z and w misses all of w's
-- far-side neighbours, as well as any far-side neighbour of z outside that set.
private theorem common_price (ht : G.CliqueFree 3) (cap : ∀ i,G.degree i≤8)
    (B R : Finset V) (size : B.card≤8) (z w x : V) (zx : G.Adj z x) (wx : G.Adj w x)
    (partition : (mask G B x).card+(mask G R x).card=G.degree x)
    (row : (mask G R x).card≤2) :
    (mask G B w).card≤2+(8-G.degree x) ∧
    (¬mask G B z⊆mask G B w → (mask G B w).card≤1+(8-G.degree x)) := by
  classical
  have dis := mask_disjoint G ht B wx.symm
  let U := mask G B x∪mask G B w
  have sz : U.card=(mask G B x).card+(mask G B w).card := card_union_of_disjoint dis
  have sub : U⊆B := union_subset inter_subset_right inter_subset_right
  have ub := card_le_card sub
  have lim := cap x
  constructor
  · omega
  · intro more
    obtain ⟨y,ym,notw⟩ := Finset.not_subset.mp more
    have absent : y∉U := fun h => (mem_union.mp h).elim
      (fun m => Finset.disjoint_left.mp (mask_disjoint G ht B zx) ym m)
      notw
    have strict := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun e => absent (e ▸ (mem_inter.mp ym).2)⟩)
    omega

/-- In a counterexample the star residual has deficit one or two. If the
centre and isolate have a common neighbour on each root side, the
isolate contains all external neighbours of the centre. The two
attachment counts are then forced up to interchanging the sides. -/
theorem star_obstruction (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let R := (A∪B)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=4 →
    ∀ z∈R, (G.neighborFinset z∩R).card=4 →
    ∀ w∈R, G.neighborFinset w∩R=∅ →
    let D := ∑ i∈R,(8-G.degree i)
    let L (i : V) := G.neighborFinset i∩A
    let T (i : V) := G.neighborFinset i∩B
    (¬∃ c : V → Bool,lossOn G univ c≤34) →
    0<D ∧ D≤2 ∧ ((L z∩L w).Nonempty → (T z∩T w).Nonempty →
      8-G.degree w=D ∧ L z⊆L w ∧ T z⊆T w ∧
      (((L z).card=1 ∧ (T z).card=3 ∧ (L w).card=2 ∧ (T w).card+D=6) ∨
       ((L z).card=3 ∧ (T z).card=1 ∧ (L w).card+D=6 ∧ (T w).card=2))) := by
  classical
  intro A B R six four z zr deg4 w wr iso D L T bad
  let d (i : V) := 8-G.degree i

  have total := sum_congr (s₁:=(univ : Finset V)) rfl fun i _ => Nat.sub_add_cancel (cap i)
  rw [sum_add_distrib,G.sum_degrees_eq_twice_card_edges,mass,sum_const,card_univ,order,Nat.nsmul_eq_mul] at total
  have allD : (∑ i,d i)=4 := by dsimp only [d]; omega
  let out := ∑ i∈Rᶜ,d i
  have charge : D+out=4 := (sum_add_sum_compl R d).trans allD
  have zw : z≠w := by intro e; subst w; rw [iso] at deg4; simp at deg4
  have no : ¬G.Adj z w := by
    intro h
    exact notMem_empty z (iso ▸ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h.symm,zr⟩ : z∈G.neighborFinset w∩R))
  have cover : insert z (insert w (mask G R z))=R := by
    apply eq_of_subset_of_card_le (insert_subset zr (insert_subset wr inter_subset_right))
    have nz : z∉mask G R z := fun h => G.loopless.irrefl _ ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1)
    have nw : w∉mask G R z := fun h => no ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1)
    change R.card≤(insert z (insert w (mask G R z))).card
    rw [card_insert_of_notMem (show z∉insert w (mask G R z) by simp [zw,nz]),card_insert_of_notMem nw,six]
    change 6≤(G.neighborFinset z∩R).card+1+1
    omega
  have thin (x : V) (zx : G.Adj z x) : mask G R x⊆{z,w} := by
    intro y ym
    rcases mem_insert.mp (cover.symm ▸ (mem_inter.mp ym).2 : y∈insert z (insert w (mask G R z))) with ez|rest
    · simp [ez]
    rcases mem_insert.mp rest with ew|zm
    · simp [ew]
    exact (Finset.disjoint_left.mp (mask_disjoint G sat.prop R zx) zm ym).elim
  have few (x : V) (zx : G.Adj z x) : (mask G R x).card≤2 := (card_le_card (thin x zx)).trans_eq (card_pair zw)
  have sep : Disjoint A B := by simpa [A,B,mask] using mask_disjoint G sat.prop univ uv
  have accounting (x : V) : (mask G A x).card+(mask G B x).card+(mask G R x).card=G.degree x := by
    have h := mask_add G x (A∪B) R (show Disjoint (A∪B) R from disjoint_compl_right)
    rw [show (A∪B)∪R=univ from union_compl _,mask_add G x A B sep] at h
    simpa [mask] using h.symm
  have ax (x) (xm : x∈A) : mask G A x=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y ym
    exact neighbor_independent G sat.prop u x y xm (mem_inter.mp ym).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1)
  have bx (x) (xm : x∈B) : mask G B x=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y ym
    exact neighbor_independent G sat.prop v x y xm (mem_inter.mp ym).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1)
  let H (S : Finset V) := mask G S z∩mask G S w
  have on (S : Finset V) (x : V) (xm : x∈H S) : x∈S ∧ G.Adj z x ∧ G.Adj w x := by
    obtain ⟨p,q⟩ := mem_inter.mp xm
    exact ⟨(mem_inter.mp p).2,(G.mem_neighborFinset _ _).mp (mem_inter.mp p).1,
      (G.mem_neighborFinset _ _).mp (mem_inter.mp q).1⟩
  have acap : A.card≤8 := by simpa [A] using cap u
  have bcap : B.card≤8 := by simpa [B] using cap v
  have pa := card_pos.mp (HubStar.touches G sat uv zr)
  have pb := card_pos.mp (HubStar.touches G sat uv.symm (by simpa [R,A,B,union_comm] using zr : z∈(G.neighborFinset v∪G.neighborFinset u)ᶜ))
  have priceA (x : V) (xm : x∈H A) : (mask G B w).card≤2+d x ∧ (¬mask G B z⊆mask G B w → (mask G B w).card≤1+d x) := by
    obtain ⟨am,zx,wx⟩ := on A x xm
    have ac := accounting x
    rw [ax x am,card_empty,zero_add] at ac
    exact common_price G sat.prop cap B R bcap z w x zx wx ac (few x zx)
  have priceB (x : V) (xm : x∈H B) : (mask G A w).card≤2+d x ∧ (¬mask G A z⊆mask G A w → (mask G A w).card≤1+d x) := by
    obtain ⟨bm,zx,wx⟩ := on B x xm
    have ac := accounting x
    rw [bx x bm,card_empty,add_zero] at ac
    exact common_price G sat.prop cap A R acap z w x zx wx ac (few x zx)
  let a := (mask G A w).card
  let b := (mask G B w).card
  have ws := accounting w
  change a+b+(G.neighborFinset w∩R).card=G.degree w at ws
  rw [iso,card_empty,add_zero] at ws
  have norm : a+b+d w=8 := by have := cap w; dsimp only [d]; omega
  obtain ⟨g,proper⟩ := (FiveFringe.sparse_bipartite_necessary G sat order mass.ge cap uv six bad).2
  have fail := fun h => bad (SixSeven.six_vertex_attachment_cut G sat.prop cap uv six w wr
    ⟨g,fun i im j jm ij => proper i (mem_erase.mp im).2 j (mem_erase.mp jm).2 ij⟩ h)
  change ¬21≤2*(G.induce (R:Set V)).edgeFinset.card+D+d w+2*max a b at fail
  rw [four] at fail
  have amax := Nat.le_max_left a b
  have bmax := Nat.le_max_right a b
  have extA (x) (xm : x∈H A) : x∈Rᶜ := mem_compl.mpr fun m => mem_compl.mp m (mem_union_left B (on A x xm).1)
  have extB (x) (xm : x∈H B) : x∈Rᶜ := mem_compl.mpr fun m => mem_compl.mp m (mem_union_right A (on B x xm).1)
  have outsideZ : d z+d w≤D := by
    have h := sum_le_sum_of_subset (f:=d) (insert_subset zr (singleton_subset_iff.mpr wr))
    rwa [sum_pair zw] at h
  have tight (x) (xm : x∈H A) (y) (ym : y∈H B) :
      b=2+d x ∧ a=2+d y ∧ d x+d y=out ∧ d w=D := by
    have ne : x≠y := fun e => Finset.disjoint_left.mp sep (on A x xm).1 (e ▸ (on B y ym).1)
    have cnt := sum_le_sum_of_subset (f:=d) (insert_subset (extA x xm) (singleton_subset_iff.mpr (extB y ym)))
    rw [sum_pair ne] at cnt
    change d x+d y≤out at cnt
    have p : b≤2+d x := (priceA x xm).1
    have q : a≤2+d y := (priceB y ym).1
    exact ⟨by omega,by omega,by omega,by omega⟩
  have small : D≤2 := by
    by_contra! large
    have debt : 3≤d w := by
      by_cases ha : (H A).Nonempty
      · obtain ⟨x,xm⟩ := ha
        by_cases hb : (H B).Nonempty
        · obtain ⟨y,ym⟩ := hb
          have ⟨_,_,_,dw⟩ := tight x xm y ym
          omega
        · have p : b≤1+d x := (priceA x xm).2 (fun sub => hb (pb.imp (fun y hy => mem_inter.mpr ⟨hy,sub hy⟩)))
          have q : d x≤out := single_le_sum (fun _ _ => Nat.zero_le _) (extA x xm)
          omega
      · obtain ⟨y,zy,wy⟩ := SixCycleCut.nonedge_common G sat zw no
        have outside : y∈A∪B := by
          by_contra h
          exact notMem_empty y (iso ▸ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr wy,mem_compl.mpr h⟩ : y∈G.neighborFinset w∩R))
        have ym (S : Finset V) (m : y∈S) : y∈H S := mem_inter.mpr
          ⟨mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr zy,m⟩,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr wy,m⟩⟩
        rcases mem_union.mp outside with ya|yb
        · exact (ha ⟨y,ym A ya⟩).elim
        have p : a≤1+d y := (priceB y (ym B yb)).2 (fun sub => ha (pa.imp (fun y hy => mem_inter.mpr ⟨hy,sub hy⟩)))
        have q : d y≤out := single_le_sum (fun _ _ => Nat.zero_le _) (extB y (ym B yb))
        omega
    let S := G.neighborFinset z∪{u,v}
    have wn : w∉S := by
      obtain ⟨uw,vw⟩ : ¬G.Adj u w ∧ ¬G.Adj v w := by simpa [R,A,B] using wr
      simp [S,no,show w≠u from fun h => vw (h ▸ uv.symm),show w≠v from fun h => uw (h ▸ uv)]
    -- The arithmetic above actually charges the entire residual deficit
    -- to w, as D is either three or four.
    have centered : d z=0 := by
      by_contra! nd
      have fourD : D=4 := by omega
      have dw : d w=3 := by omega
      rw [fourD,dw] at fail
      omega
    have dz : G.degree z=8 := by have := cap z; change 8-G.degree z=0 at centered; omega
    have paid := sum_le_sum_of_subset (f:=d) (show insert w S⊆univ from subset_univ _)
    rw [sum_insert wn,allD] at paid
    have cs := hub_cut_count G sat.prop cap uv zr
    change lossOn G univ (fun i => decide (i∈S))+16*(G.degree z+2)=
      2*G.edgeFinset.card+4*(1+(G.degree z-(G.neighborFinset z∩R).card))+2*(∑ i∈S,d i) at cs
    rw [mass,deg4,dz] at cs
    exact bad ⟨fun i => decide (i∈S),by omega⟩

  have bilateral : (L z∩L w).Nonempty → (T z∩T w).Nonempty →
      8-G.degree w=D ∧ L z⊆L w ∧ T z⊆T w ∧
      (((L z).card=1 ∧ (T z).card=3 ∧ (L w).card=2 ∧ (T w).card+D=6) ∨
       ((L z).card=3 ∧ (T z).card=1 ∧ (L w).card+D=6 ∧ (T w).card=2)) := by
    intro left right
    obtain ⟨x,xm⟩ := left
    obtain ⟨y,ym⟩ := right
    change x∈H A at xm
    change y∈H B at ym
    obtain ⟨xd,yd,paid,wd⟩ := tight x xm y ym
    have lsub : mask G A z⊆mask G A w := by
      by_contra ns
      have p : a≤1+d y := (priceB y ym).2 ns
      omega
    have rsub : mask G B z⊆mask G B w := by
      by_contra ns
      have p : b≤1+d x := (priceA x xm).2 ns
      omega
    have ha : H A=mask G A z := inter_eq_left.mpr lsub
    have hb : H B=mask G B z := inter_eq_left.mpr rsub
    have ne (i j) (im : i∈H A) (jm : j∈H B) : i≠j := fun eq =>
      Finset.disjoint_left.mp sep (on A i im).1 (eq ▸ (on B j jm).1)
    have third (p q t : V) (pm : p∈Rᶜ) (qm : q∈Rᶜ) (tm : t∈Rᶜ)
        (pq : p≠q) (pt : p≠t) (qt : q≠t) (paid : d p+d q=out) : d t=0 := by
      have cnt := sum_le_sum_of_subset (f:=d) (insert_subset tm (insert_subset pm (singleton_subset_iff.mpr qm)))
      have far : t∉({p,q}:Finset V) := by simp [pt.symm,qt.symm]
      rw [sum_insert far,sum_pair pq] at cnt
      change d t+(d p+d q)≤out at cnt
      omega
    have lone : 2<b → (H A).card=1 := by
      intro high
      have eq : H A={x} := eq_singleton_iff_unique_mem.mpr ⟨xm,by
        intro t tm
        by_contra tx
        have zero := third x y t (extA x xm) (extB y ym) (extA t tm) (ne x y xm ym) (Ne.symm tx) (ne t y tm ym).symm paid
        have same := (tight t tm y ym).1
        omega⟩
      rw [eq,card_singleton]
    have rone : 2<a → (H B).card=1 := by
      intro high
      have eq : H B={y} := eq_singleton_iff_unique_mem.mpr ⟨ym,by
        intro t tm
        by_contra ty
        have zero := third x y t (extA x xm) (extB y ym) (extB t tm) (ne x y xm ym) (ne x t xm tm) (Ne.symm ty) paid
        have same := (tight x xm t tm).2.1
        omega⟩
      rw [eq,card_singleton]
    rw [ha] at lone
    rw [hb] at rone
    have degz : G.degree z=8 := by have := cap z; change 8-G.degree z+d w≤D at outsideZ; omega
    have zs := accounting z
    change (mask G A z).card+(mask G B z).card+(G.neighborFinset z∩R).card=G.degree z at zs
    rw [deg4,degz] at zs
    refine ⟨wd,lsub,rsub,?_⟩
    change ((mask G A z).card=1 ∧ (mask G B z).card=3 ∧ a=2 ∧ b+D=6) ∨
      ((mask G A z).card=3 ∧ (mask G B z).card=1 ∧ a+D=6 ∧ b=2)
    omega

  refine ⟨?_,small,bilateral⟩
  by_contra! zero
  have d0 : D=0 := by omega
  have degz : G.degree z=8 := by have := cap z; change 8-G.degree z+d w≤D at outsideZ; omega
  have degw : G.degree w=8 := by have := cap w; change d z+(8-G.degree w)≤D at outsideZ; omega
  have dzero : d w=0 := by simp [d,degw]
  have atA : 2≤a := by omega
  have atB : 2≤b := by omega
  have apart (x y : V) (ne : x≠y) : d x+d y≤4 := by
    have h := sum_le_sum_of_subset (f:=d) (show ({x,y}:Finset V)⊆univ from subset_univ _)
    rwa [sum_pair ne,allD] at h
  have partsA (x) (xm : x∈A) : (mask G B x).card+(mask G R x).card=G.degree x := by
    have h := accounting x
    rwa [ax x xm,card_empty,zero_add] at h
  have partsB (x) (xm : x∈B) : (mask G A x).card+(mask G R x).card=G.degree x := by
    have h := accounting x
    rwa [bx x xm,card_empty,add_zero] at h
  -- On the side with two neighbours of the isolate, its second neighbour
  -- misses the centre and all six far-side neighbours of the isolate.
  have extra (S T : Finset V) (sz : T.card≤8) (shared : (H S).Nonempty)
      (ext : ∀ x∈S,(mask G T x).card+(mask G R x).card=G.degree x)
      (one : (mask G S z).card=1) (two : (mask G S w).card=2)
      (big : (mask G T w).card=6) (price : ∀ x∈H S,(mask G T w).card≤2+d x) : False := by
    obtain ⟨x,xm⟩ := shared
    have dx := price x xm
    have ns : ¬mask G S w⊆mask G S z := fun sub => by have := card_le_card sub; omega
    obtain ⟨t,tm,away⟩ := Finset.not_subset.mp ns
    have ne : x≠t := fun e => away (e ▸ (mem_inter.mp xm).1)
    have budget := apart x t ne
    have wt := (G.mem_neighborFinset _ _).mp (mem_inter.mp tm).1
    have sub : mask G R t⊆R.erase z := by
      intro j jm
      apply mem_erase.mpr
      refine ⟨?_,(mem_inter.mp jm).2⟩
      intro e
      apply away
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (e ▸ (G.mem_neighborFinset _ _).mp (mem_inter.mp jm).1).symm,(mem_inter.mp tm).2⟩
    have lim := card_le_card sub
    rw [card_erase_of_mem zr,six] at lim
    have opposite := card_le_card (union_subset (show mask G T t⊆T from inter_subset_right) (show mask G T w⊆T from inter_subset_right))
    rw [card_union_of_disjoint (mask_disjoint G sat.prop T wt.symm),big] at opposite
    have volume := ext t (mem_inter.mp tm).2
    change (8-G.degree x)+(8-G.degree t)≤4 at budget
    rw [big] at dx
    change 6≤2+(8-G.degree x) at dx
    omega
  -- Moving w to the side containing N(z) and the two roots gives a cut
  -- unless z and w have at least three common neighbours.
  have many : 3≤(H A).card+(H B).card := by
    let N := G.neighborFinset z
    let S := N∪{u,v}
    obtain ⟨uw,vw⟩ : ¬G.Adj u w ∧ ¬G.Adj v w := by simpa [R,A,B] using wr
    have wu : w≠u := fun e => vw (e ▸ uv.symm)
    have wv : w≠v := fun e => uw (e ▸ uv)
    have wn : w∉S := by simp [S,N,no,wu,wv]
    have cnt := hub_cut_count G sat.prop cap uv zr
    change lossOn G univ (fun i => decide (i∈S))+16*(G.degree z+2)=
      2*G.edgeFinset.card+4*(1+(G.degree z-(G.neighborFinset z∩R).card))+2*(∑ i∈S,d i) at cnt
    rw [mass,deg4,degz] at cnt
    have paid := sum_le_sum_of_subset (f:=d) (subset_univ S)
    rw [allD] at paid
    have seteq : mask G S w=H A∪H B := by
      ext t
      simp only [H,mask,mem_inter,mem_union,S,N,mem_insert,mem_singleton]
      constructor
      · rintro ⟨tw,tz|tu|tv⟩
        · have side : t∈A∪B := by
            by_contra h
            exact notMem_empty t (iso ▸ (mem_inter.mpr ⟨tw,mem_compl.mpr h⟩ : t∈G.neighborFinset w∩R))
          rcases mem_union.mp side with m|m
          · exact Or.inl ⟨⟨tz,m⟩,tw,m⟩
          · exact Or.inr ⟨⟨tz,m⟩,tw,m⟩
        · exact (uw (tu ▸ (G.mem_neighborFinset _ _).mp tw).symm).elim
        · exact (vw (tv ▸ (G.mem_neighborFinset _ _).mp tw).symm).elim
      · rintro (⟨⟨tz,_⟩,tw,_⟩|⟨⟨tz,_⟩,tw,_⟩) <;> exact ⟨tw,Or.inl tz⟩
    have moved := HubStar.move_one G S w wn
    rw [seteq,card_union_of_disjoint (sep.mono (fun _ m => (on A _ m).1) (fun _ m => (on B _ m).1)),degw] at moved
    by_contra! low
    exact bad ⟨fun i => decide (i∈S∪{w}),by omega⟩
  have clash (S T : Finset V) (sc : S.card≤8)
      (rows : ∀ y∈T,(mask G S y).card+(mask G R y).card=G.degree y)
      (dis : Disjoint S T) (three : 3≤(H S).card) (empty : ¬(H T).Nonempty)
      (pos : (mask G T z).Nonempty) (low : ∀ x∈H S,1≤d x) : False := by
    obtain ⟨y,ym⟩ := pos
    have yt := (mem_inter.mp ym).2
    have zy := (G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1
    have yw : ¬G.Adj y w := fun e => empty ⟨y,mem_inter.mpr ⟨ym,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e.symm,yt⟩⟩⟩
    have sub : mask G R y⊆{z} := by
      intro i im
      rcases mem_insert.mp (thin y zy im) with iz|iw
      · simpa using iz
      · exact (yw ((mem_singleton.mp iw) ▸ (G.mem_neighborFinset _ _).mp (mem_inter.mp im).1)).elim
    have lim := card_le_card sub
    rw [card_singleton] at lim
    have ub := card_le_card (union_subset (show mask G S y⊆S from inter_subset_right) (show mask G S z⊆S from inter_subset_right))
    rw [card_union_of_disjoint (mask_disjoint G sat.prop S zy.symm)] at ub
    have hs := card_le_card (show H S⊆mask G S z from inter_subset_left)
    have vol := rows y yt
    have dy : 2≤d y := by dsimp only [d]; omega
    have nt : y∉H S := fun e => Finset.disjoint_left.mp dis (on S y e).1 yt
    have sum := Finset.sum_le_sum (f:=fun _ => 1) (g:=d) low
    simp only [sum_const,Nat.nsmul_eq_mul,mul_one] at sum
    have paid := sum_le_sum_of_subset (f:=d) (subset_univ (insert y (H S)))
    rw [sum_insert nt,allD] at paid
    omega
  by_cases ha : (H A).Nonempty
  · by_cases hb : (H B).Nonempty
    · obtain ⟨_,_,_,prof⟩ := bilateral ha hb
      rcases prof with ⟨l,_,ww,big⟩|⟨_,r,big,ww⟩
      · exact extra A B bcap ha partsA l ww (by change (T w).card=6; simpa only [d0,Nat.add_zero] using big) (fun x xm => (priceA x xm).1)
      · exact extra B A acap hb partsB r ww (by change (L w).card=6; simpa only [d0,Nat.add_zero] using big) (fun y ym => (priceB y ym).1)
    · have nil := Finset.not_nonempty_iff_eq_empty.mp hb
      rw [nil,card_empty,add_zero] at many
      exact clash A B acap partsB sep many hb pb (fun x xm => by
        have h := (priceA x xm).2 (fun sub => hb (pb.imp (fun y hy => mem_inter.mpr ⟨hy,sub hy⟩)))
        change b≤1+d x at h
        omega)
  · have nil := Finset.not_nonempty_iff_eq_empty.mp ha
    rw [nil,card_empty,zero_add] at many
    exact clash B A bcap partsA sep.symm many ha pa (fun x xm => by
      have h := (priceB x xm).2 (fun sub => ha (pa.imp (fun y hy => mem_inter.mpr ⟨hy,sub hy⟩)))
      change a≤1+d x at h
      omega)


#print axioms star_obstruction

/-- A four-edge residual with a vertex of degree at least four admits the
required cut unless its total ambient degree deficit is one or two. -/
theorem star_cut_of_deficit_zero_or_ge_three (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let R := (A∪B)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=4 →
    ((∑ i∈R,(8-G.degree i))=0 ∨ 3≤∑ i∈R,(8-G.degree i)) →
    ∀ z∈R, 4≤(G.neighborFinset z∩R).card → ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro A B R six four large z zr lo
  by_contra bad
  have hi := HubStar.residual_degree_at_most_four G sat order mass cap uv six bad z zr
  have deg := Nat.le_antisymm hi lo
  by_cases iso : ∃ w∈R,G.neighborFinset w∩R=∅
  · obtain ⟨w,wr,empty⟩ := iso
    have small := (star_obstruction G sat order mass cap uv six four z zr deg w wr empty bad)
    obtain ⟨pos,upper,_⟩ := small
    change 0<(∑ i∈R,(8-G.degree i)) at pos
    change (∑ i∈R,(8-G.degree i))≤2 at upper
    omega
  · exact bad (FourBlocks.four_edge_no_isolate_cut G sat order mass.ge cap uv six four
      (fun w wr => card_pos.mpr (nonempty_iff_ne_empty.mpr (fun empty => iso ⟨w,wr,empty⟩))))

#print axioms star_cut_of_deficit_zero_or_ge_three
end Erdos23AdjacentNine.FourStar
