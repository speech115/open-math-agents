import SharedFour86

/-! Singleton attachments at a five-point overlap of repeated high neighbourhoods. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SingleFive86
open private Independent mask mask_add independent_zero neighbor_independent FiveHighParts.induced_volume from AdjacentNine
open private Repeated86.Obs Repeated86.Obs.mk Repeated86.Obs.ht Repeated86.Obs.order Repeated86.Obs.mass Repeated86.Obs.six Repeated86.Obs.cap Repeated86.Obs.bad Repeated86.ns Repeated86.lows Repeated86.rem_size Repeated86.other_cost Repeated86.two_each Repeated86.degree_eight_budget from Repeated86
open private SevenPairs86.high_pair_balance_86 from SevenPairs86
open private DoubleFour86.row_cut DoubleFour86.capacity from DoubleFour86
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private noncomputable abbrev N (v : V) := G.neighborFinset v
private noncomputable abbrev A := univ.filter fun x => G.degree x=9
private noncomputable abbrev C (v : V) := (A G).filter fun j => N G j=N G v
private noncomputable abbrev K (a b : V) := (A G)ᶜ\(N G a∪N G b)
private noncomputable abbrev count (i : V) (T : Finset V) := (N G i∩T).card

/-- A high vertex with one neighbour outside the root union differs from
one of the roots by a single exchange. -/
theorem singleton_near_root (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (six : (univ.filter (fun x => G.degree x=9)).card=6) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    (a b i : V) (da : G.degree a=9) (db : G.degree b=9) (di : G.degree i=9)
    (five : (G.neighborFinset a∩G.neighborFinset b).card=5)
    (one : (G.neighborFinset i∩((univ.filter (fun x => G.degree x=9))ᶜ\(G.neighborFinset a∪G.neighborFinset b))).card=1) :
    (G.neighborFinset i∩G.neighborFinset a).card=8 ∨ (G.neighborFinset i∩G.neighborFinset b).card=8 := by
  classical
  let S := N G a
  let R := N G b
  let F := S∩R
  let P := S\R
  let Q := R\S
  have part (T U : Finset V) : (T∩U)∪(T\U)=T := by ext; simp; tauto
  have split (T U : Finset V) : count G i T=count G i (T∩U)+count G i (T\U) := by
    have dj : Disjoint (T∩U) (T\U) := disjoint_left.mpr fun _ h t => (mem_sdiff.mp t).2 (mem_inter.mp h).2
    have e := mask_add G i (T∩U) (T\U) dj
    rwa [part] at e
  have es := split S R
  have er := split R S
  rw [inter_comm R S] at er
  have t := SharedFour86.high_row_profile G ht order mass cap six bad a b i da db di (.inr five) (Nat.zero_lt_one.trans_le one.ge)
  rw [five] at t
  change (count G i (K G a b),count G i F,min (count G i P) (count G i Q),max (count G i P) (count G i Q))∈_ at t
  rw [show count G i (K G a b)=1 from one] at t
  change (1,count G i F,min (count G i P) (count G i Q),max (count G i P) (count G i Q))∈_ at t
  simp [SharedFour86.allowedRows] at t
  change count G i S=count G i F+count G i P at es
  change count G i R=count G i F+count G i Q at er
  change count G i S=8 ∨ count G i R=8
  clear * - es er t; omega

private theorem sum_roles (o : Repeated86.Obs G) {a b c d : V}
    (da : G.degree a=9) (db : G.degree b=9) (diff : N G a≠N G b)
    (ta : 2≤(C G a).card) (tb : 2≤(C G b).card) (ne : c≠d)
    (roles : A G\(C G a∪C G b)={c,d}) (f : Finset V → ℕ) :
    (∑ i∈A G,f (N G i))=2*f (N G a)+2*f (N G b)+f (N G c)+f (N G d) := by
  classical
  let U := C G a∪C G b
  have dj : Disjoint (C G a) (C G b) := disjoint_left.mpr fun _ h t =>
    diff ((mem_filter.mp h).2.symm.trans (mem_filter.mp t).2)
  have sub : U⊆A G := union_subset (filter_subset _ _) (filter_subset _ _)
  have e := sum_union (f:=fun j => f (N G j)) (show Disjoint U (A G\U) from disjoint_sdiff)
  rw [union_sdiff_of_subset sub,show A G\U={c,d} from roles] at e
  dsimp only [U] at e
  rw [sum_union dj,sum_congr rfl (fun j h => congrArg f (show N G j=N G a from (mem_filter.mp h).2)),
    sum_congr rfl (fun j h => congrArg f (show N G j=N G b from (mem_filter.mp h).2)),
    sum_const,sum_const,Repeated86.two_each G o da ta,Repeated86.two_each G o db tb] at e
  simpa [ne,Nat.nsmul_eq_mul,Nat.add_assoc] using e

private theorem eight_off (o : Repeated86.Obs G) {i v : V} (di : G.degree i=9) (dv : G.degree v=9)
    (close : count G i (N G v)=8) {z : V} (zl : z∈(A G)ᶜ) (zi : z∉N G i) (zv : z∉N G v) :
    G.degree z=8 :=
  ((SixBlocks86.residual_counts G (Repeated86.Obs.ht o) (Repeated86.Obs.order o) (Repeated86.Obs.mass o) (Repeated86.Obs.cap o) (Repeated86.Obs.six o) (Repeated86.Obs.bad o) i v di dv (.inr close)).2.2.2.1 z
    (mem_sdiff.mpr ⟨zl,fun h => (mem_union.mp h).elim zi zv⟩)).1

private theorem opposite_near (o : Repeated86.Obs G) {a b c d : V}
    (da : G.degree a=9) (db : G.degree b=9) (dc : G.degree c=9) (dd : G.degree d=9)
    (five : count G a (N G b)=5) (diff : N G a≠N G b)
    (ta : 2≤(C G a).card) (tb : 2≤(C G b).card) (ne : c≠d)
    (roles : A G\(C G a∪C G b)={c,d}) (ca : count G c (N G a)=8) : count G d (N G a)≠8 := by
  intro ha
  let D := K G c a
  have bound := (SixBlocks86.residual_counts G (Repeated86.Obs.ht o) (Repeated86.Obs.order o) (Repeated86.Obs.mass o) (Repeated86.Obs.cap o) (Repeated86.Obs.six o) (Repeated86.Obs.bad o) c a dc da (.inr ca))
  have sz := bound.1
  change D.card+2=count G c (N G a) at sz
  rw [ca] at sz
  have lo := bound.2.2.1
  change 4*D.card≤14+(∑ j∈A G,count G j D) at lo
  have ap (v : V) : count G v D≤(N G v\N G a).card := by
    apply card_le_card; intro x hx
    exact mem_sdiff.mpr ⟨(mem_inter.mp hx).1,fun h => (mem_sdiff.mp (mem_inter.mp hx).2).2 (mem_union_right _ h)⟩
  have zero (v : V) (sub : N G v⊆N G c∪N G a) : count G v D=0 := by
    apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr; intro x h
    exact (mem_sdiff.mp (mem_inter.mp h).2).2 (sub (mem_inter.mp h).1)
  have e := sum_roles G o da db diff ta tb ne roles (fun T => (T∩D).card)
  change (∑ j∈A G,count G j D)=2*count G a D+2*count G b D+count G c D+count G d D at e
  rw [e,zero a subset_union_right,zero c subset_union_left] at lo
  have br := card_sdiff_add_card_inter (N G b) (N G a)
  rw [inter_comm (N G b),show (N G a∩N G b).card=5 from five,Repeated86.ns G db] at br
  have dr := card_sdiff_add_card_inter (N G d) (N G a)
  rw [show (N G d∩N G a).card=8 from ha,Repeated86.ns G dd] at dr
  have bnd := ap b; have dnd := ap d
  clear * - lo sz br dr bnd dnd; omega

private theorem low_bipartition (o : Repeated86.Obs G) (D : Finset V) (size : D.card=2)
    (low : D⊆(A G)ᶜ) (dk : ∀ k∈D,G.degree k=8) (off : ∀ j∈A G,N G j∩D=∅) :
    ∃ X Y : Finset V,Disjoint X Y ∧ X∪Y=(A G)ᶜ ∧ Independent G X ∧ Independent G Y := by
  let g := (G.induce (D : Set V)).edgeFinset.card
  have budget := Repeated86.degree_eight_budget G o D low dk
  change 8*D.card≤14+2*g+2*(∑ j∈A G,(N G j∩D).card) at budget
  rw [sum_eq_zero (fun j hj => card_eq_zero.mpr (off j hj)),size] at budget
  obtain ⟨x,y,ne,set⟩ := card_eq_two.mp size
  have hx : x∈D := set ▸ by simp
  have hy : y∈D := set ▸ by simp
  have edge : G.Adj x y := by
    by_contra no
    have ind : Independent G D := by
      intro j hj k hk; rw [set] at hj hk; simp only [mem_insert,mem_singleton] at hj hk
      rcases hj with rfl|rfl <;> rcases hk with rfl|rfl
      · exact G.loopless.irrefl _
      · exact no
      · exact fun e => no e.symm
      · exact G.loopless.irrefl _
    have vol : (∑ k∈D,(mask G D k).card)=2*g := FiveHighParts.induced_volume G D
    have z := independent_zero G D ind; omega
  have dis : Disjoint (N G x) (N G y) := Finset.disjoint_left.mpr fun j v w =>
    neighbor_independent G (Repeated86.Obs.ht o) j x y ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp v).symm)
      ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp w).symm) edge
  have inc (k) (hk : k∈D) : N G k⊆(A G)ᶜ := by
    intro j jk; apply mem_compl.mpr; intro hj
    have kj : k∈N G j := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp jk).symm
    have h : k∈N G j∩D := mem_inter.mpr ⟨kj,hk⟩
    rw [off j hj] at h; simp at h
  have ind (v : V) : Independent G (N G v) := fun i hi j hj => neighbor_independent G (Repeated86.Obs.ht o) v i j hi hj
  refine ⟨N G x,N G y,dis,eq_of_subset_of_card_le (union_subset (inc x hx) (inc y hy)) ?_,ind x,ind y⟩
  rw [card_compl,Repeated86.Obs.order o,show (A G).card=6 from Repeated86.Obs.six o,card_union_of_disjoint dis]
  change 22-6≤(G.neighborFinset x).card+(G.neighborFinset y).card
  rw [G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree,dk x hx,dk y hy]

private theorem singles_bipartition (o : Repeated86.Obs G) {a b c d : V}
    (da : G.degree a=9) (db : G.degree b=9) (dc : G.degree c=9) (dd : G.degree d=9)
    (five : count G a (N G b)=5) (diff : N G a≠N G b)
    (ta : 2≤(C G a).card) (tb : 2≤(C G b).card) (ne : c≠d)
    (roles : A G\(C G a∪C G b)={c,d})
    (ca : count G c (N G a)=8) (db' : count G d (N G b)=8)
    (c1 : count G c (K G a b)=1) (d1 : count G d (K G a b)=1) :
    ∃ X Y : Finset V,Disjoint X Y ∧ X∪Y=(A G)ᶜ ∧ Independent G X ∧ Independent G Y := by
  classical
  let T := K G a b
  have sz := Repeated86.rem_size G o da db
  change T.card+2=count G a (N G b) at sz
  have three : T.card=3 := by omega
  have za (v) (sub : N G v⊆N G a∪N G b) : count G v T=0 := by
    apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr; intro x h
    exact (mem_sdiff.mp (mem_inter.mp h).2).2 (sub (mem_inter.mp h).1)
  have e := sum_roles G o da db diff ta tb ne roles (fun B => (B∩T).card)
  change (∑ j∈A G,count G j T)=2*count G a T+2*count G b T+count G c T+count G d T at e
  rw [za a subset_union_left,za b subset_union_right,c1,d1] at e
  have c8 (z) (hz : z∈T) (nc : z∉N G c) := eight_off G o dc da ca (mem_sdiff.mp hz).1 nc
    (fun h => (mem_sdiff.mp hz).2 (mem_union_left _ h))
  have d8 (z) (hz : z∈T) (nd : z∉N G d) := eight_off G o dd db db' (mem_sdiff.mp hz).1 nd
    (fun h => (mem_sdiff.mp hz).2 (mem_union_right _ h))
  have shared : (N G c∩T∩N G d).Nonempty := by
    by_contra missing
    have high (z) (hz : z∈T) : G.degree z=8 := by
      by_cases h : z∈N G c
      · exact d8 z hz (fun t => missing ⟨z,mem_inter.mpr ⟨mem_inter.mpr ⟨h,hz⟩,t⟩⟩)
      · exact c8 z hz h
    have budget := Repeated86.degree_eight_budget G o T sdiff_subset high
    change 8*T.card≤14+2*(G.induce (T : Set V)).edgeFinset.card+2*(∑ j∈A G,count G j T) at budget
    rw [e,three] at budget
    have lim := ((G.cliqueFree_induce_iff (T : Set V) 3).mpr (Repeated86.Obs.ht o).cliqueFreeOn).card_edgeFinset_le (r:=2)
    rw [show Fintype.card (T : Set V)=3 from (Fintype.card_coe T).trans three] at lim
    change (G.induce (T : Set V)).edgeFinset.card≤2 at lim; omega
  obtain ⟨x,hx⟩ := shared
  obtain ⟨hxt,xd⟩ := mem_inter.mp hx
  obtain ⟨xc,xt⟩ := mem_inter.mp hxt
  let D := T.erase x
  have two : D.card=2 := by dsimp [D]; rw [card_erase_of_mem xt,three]
  have omitX (i : V) (only : count G i T=1) (xi : x∈N G i) : N G i∩D=∅ := by
    have eq : N G i∩T={x} := eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨xi,xt⟩)) (by simpa only [card_singleton] using only.le) |>.symm
    apply eq_empty_iff_forall_notMem.mpr
    intro k hk; obtain ⟨ki,kd⟩ := mem_inter.mp hk
    have h := eq.le (mem_inter.mpr ⟨ki,(mem_erase.mp kd).2⟩)
    exact (mem_erase.mp kd).1 (mem_singleton.mp h)
  have ce := omitX c c1 xc
  have de := omitX d d1 xd
  apply low_bipartition G o D two (Subset.trans (erase_subset _ _) sdiff_subset)
  · intro k hk
    exact c8 k (mem_erase.mp hk).2 (fun h => (eq_empty_iff_forall_notMem.mp ce k (mem_inter.mpr ⟨h,hk⟩)))
  · intro j hj
    by_cases root : j∈C G a∪C G b
    · have sub : N G j⊆N G a∪N G b := (mem_union.mp root).elim
        (fun h => (mem_filter.mp h).2 ▸ subset_union_left) (fun h => (mem_filter.mp h).2 ▸ subset_union_right)
      exact eq_empty_iff_forall_notMem.mpr fun k hk => (mem_sdiff.mp (mem_erase.mp (mem_inter.mp hk).2).2).2 (sub (mem_inter.mp hk).1)
    · have h := roles.le (mem_sdiff.mpr ⟨hj,root⟩)
      rcases mem_insert.mp h with rfl|h
      · exact ce
      · rwa [mem_singleton.mp h]

/-- Thirteen edges on four by four force the two four-sets onto opposite
sides of any bipartition of the low graph. -/
private theorem orient (P Q X Y : Finset V) (ps : P.card=4) (qs : Q.card=4)
    (dj : Disjoint X Y) (cov : P∪Q⊆X∪Y) (ix : Independent G X) (iy : Independent G Y)
    (edges : 13≤∑ i∈Q,count G i P) : (P⊆X ∧ Q⊆Y) ∨ (P⊆Y ∧ Q⊆X) := by
  have split (T : Finset V) (sub : T⊆X∪Y) : (T∩X).card+(T∩Y).card=T.card := by
    rw [←card_union_of_disjoint (dj.mono inter_subset_right inter_subset_right),
      ←inter_union_distrib_left,inter_eq_left.mpr sub]
  have p := split P (subset_trans subset_union_left cov)
  have q := split Q (subset_trans subset_union_right cov)
  rw [ps] at p; rw [qs] at q
  have enough := edges.trans (DoubleFour86.capacity G P Q X Y dj cov ix iy)
  have num {u v w z : ℕ} (p : u+w=4) (q : v+z=4) (h : 13≤v*w+z*u) :
      (u=4 ∧ z=4) ∨ (w=4 ∧ v=4) := by
    have wu : w=4-u := by omega
    have zv : z=4-v := by omega
    subst w; subst z
    have hu : u≤4 := by omega
    have hv : v≤4 := by omega
    interval_cases u <;> interval_cases v <;> revert h <;> decide
  have full (B T : Finset V) (b : B.card=4) (f : (B∩T).card=4) : B⊆T := by
    have eq : B∩T=B := eq_of_subset_of_card_le inter_subset_left (b.trans f.symm).le
    exact fun _ h => (mem_inter.mp (eq.ge h)).2
  exact (num p q enough).elim (fun h => .inl ⟨full P X ps h.1,full Q Y qs h.2⟩)
    (fun h => .inr ⟨full P Y ps h.1,full Q X qs h.2⟩)

private theorem paired_impossible (o : Repeated86.Obs G) {a b c d : V}
    (da : G.degree a=9) (db : G.degree b=9) (dc : G.degree c=9) (dd : G.degree d=9)
    (five : count G a (N G b)=5) (diff : N G a≠N G b)
    (ta : 2≤(C G a).card) (tb : 2≤(C G b).card) (ne : c≠d)
    (roles : A G\(C G a∪C G b)={c,d}) (ca : count G c (N G a)=8) (db' : count G d (N G b)=8)
    (c1 : count G c (K G a b)=1) (d1 : count G d (K G a b)=1) : False := by
  obtain ⟨X,Y,dj,cover,ix,iy⟩ := singles_bipartition G o da db dc dd five diff ta tb ne roles ca db' c1 d1
  let S := N G a
  let R := N G b
  let P := S\R
  let Q := R\S
  let F := S∩R
  have sl := Repeated86.lows G o da
  have rl := Repeated86.lows G o db
  have ps := card_sdiff_add_card_inter S R
  have qs := card_sdiff_add_card_inter R S
  rw [show S.card=9 from Repeated86.ns G da,show (S∩R).card=5 from five] at ps
  rw [inter_comm R S,show R.card=9 from Repeated86.ns G db,show (S∩R).card=5 from five] at qs
  have p4 : P.card=4 := by dsimp only [P]; omega
  have q4 : Q.card=4 := by dsimp only [Q]; omega
  have floor := (SevenPairs86.high_pair_balance_86 G (Repeated86.Obs.ht o) (Repeated86.Obs.order o)
    (Repeated86.Obs.mass o) (Repeated86.Obs.cap o) (Repeated86.Obs.bad o) a b da db diff).2.2.2.2.2.1
  change 8*Q.card+_≤(A G).card+2*(∑ i∈Q,count G i P) at floor
  rw [q4,show (A G).card=6 from Repeated86.Obs.six o] at floor
  have edges : 13≤∑ i∈Q,count G i P := by clear * - floor; omega
  have cov : P∪Q⊆X∪Y := cover ▸ union_subset (Subset.trans sdiff_subset sl) (Subset.trans sdiff_subset rl)
  have side := orient G P Q X Y p4 q4 dj cov ix iy edges
  suffices cut : ∀ U Z : Finset V,Disjoint U Z → U∪Z=(A G)ᶜ → Independent G U → Independent G Z →
      P⊆U → Q⊆Z → False by
    exact side.elim (fun h => cut X Y dj cover ix iy h.1 h.2)
      (fun h => cut Y X dj.symm ((union_comm _ _).trans cover) iy ix h.1 h.2)
  intro U Z sep all iu iz pu qz
  let f (B : Finset V) := min (B∩U).card (B∩Z).card
  have az : S∩Z⊆F∩Z := by
    intro j h; obtain ⟨js,jz⟩ := mem_inter.mp h
    have jr : j∈R := by by_contra no; exact disjoint_left.mp sep (pu (mem_sdiff.mpr ⟨js,no⟩)) jz
    exact mem_inter.mpr ⟨mem_inter.mpr ⟨js,jr⟩,jz⟩
  have bu : R∩U⊆F∩U := by
    intro j h; obtain ⟨jr,ju⟩ := mem_inter.mp h
    have js : j∈S := by by_contra no; exact disjoint_left.mp sep ju (qz (mem_sdiff.mpr ⟨jr,no⟩))
    exact mem_inter.mpr ⟨mem_inter.mpr ⟨js,jr⟩,ju⟩
  have ex (v : V) (B T : Finset V) (dv : G.degree v=9) (near : count G v B=8) :
      count G v T≤(B∩T).card+1 := by
    have size := card_sdiff_add_card_inter (N G v) B
    rw [Repeated86.ns G dv,show (N G v∩B).card=8 from near] at size
    have sub : N G v∩T⊆(B∩T)∪(N G v\B) := by
      intro i h; obtain ⟨iv,it⟩ := mem_inter.mp h
      by_cases bi : i∈B
      · exact mem_union_left _ (mem_inter.mpr ⟨bi,it⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨iv,bi⟩)
    have bound := (card_le_card sub).trans (card_union_le _ _)
    change (N G v∩T).card≤_; omega
  have af : f S≤(F∩Z).card := (min_le_right ..).trans (card_le_card az)
  have bf : f R≤(F∩U).card := (min_le_left ..).trans (card_le_card bu)
  have cf : f (N G c)≤(F∩Z).card+1 := (min_le_right ..).trans ((ex c S Z dc ca).trans (Nat.add_le_add_right (card_le_card az) 1))
  have df : f (N G d)≤(F∩U).card+1 := (min_le_left ..).trans ((ex d R U dd db').trans (Nat.add_le_add_right (card_le_card bu) 1))
  have plus : (F∩U).card+(F∩Z).card=5 := by
    rw [←card_union_of_disjoint (sep.mono inter_subset_right inter_subset_right),←inter_union_distrib_left,
      all,inter_eq_left.mpr (Subset.trans (show F⊆S from inter_subset_left) sl)]
    exact five
  have total := sum_roles G o da db diff ta tb ne roles f
  change (∑ i∈A G,f (N G i))=2*f S+2*f R+f (N G c)+f (N G d) at total
  have lim : (∑ i∈A G,f (N G i))≤17 := by clear * - total af bf cf df plus; omega
  have high := (obstruction_profile G (Repeated86.Obs.ht o) (Repeated86.Obs.order o) (Repeated86.Obs.cap o) (Repeated86.Obs.bad o)).1
  have z := independent_zero G (A G) high
  obtain ⟨color,bound⟩ := DoubleFour86.row_cut G U Z (A G) sep (all ▸ disjoint_compl_left) iu iz
  change lossOn G ((U∪Z)∪A G) color≤(∑ j∈A G,(mask G (A G) j).card)+2*(∑ j∈A G,f (N G j)) at bound
  rw [z,all,show (A G)ᶜ∪A G=univ by ext j; simp; tauto] at bound
  exact (Repeated86.Obs.bad o) ⟨color,by omega⟩

/-- If the two high vertices outside the repeated classes each have just one
neighbour in the low remainder, there is a cut losing at most seventeen edges. -/
theorem five_singletons_cut (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (six : (univ.filter (fun x => G.degree x=9)).card=6)
    (a b : V) (da : G.degree a=9) (db : G.degree b=9)
    (five : (G.neighborFinset a∩G.neighborFinset b).card=5)
    (ta : 2≤((univ.filter fun x => G.degree x=9).filter (fun j => G.neighborFinset j=G.neighborFinset a)).card)
    (tb : 2≤((univ.filter fun x => G.degree x=9).filter (fun j => G.neighborFinset j=G.neighborFinset b)).card) :
    let H := univ.filter fun i => G.degree i=9
    let T := Hᶜ\(G.neighborFinset a∪G.neighborFinset b)
    (∀ i∈H,G.neighborFinset i≠G.neighborFinset a → G.neighborFinset i≠G.neighborFinset b →
      (G.neighborFinset i∩T).card=1) → ∃ h : V → Bool,lossOn G univ h≤34 := by
  classical
  intro H T single
  by_contra bad
  let o : Repeated86.Obs G := Repeated86.Obs.mk ht order mass cap six bad
  have diff : N G a≠N G b := by intro e; change (N G a∩N G b).card=5 at five; rw [e,inter_self,Repeated86.ns G db] at five; omega
  let E := A G\(C G a∪C G b)
  obtain ⟨c,d,ne,roles⟩ := card_eq_two.mp (Repeated86.other_cost G o da db diff ta tb).1
  change E={c,d} at roles
  have ec : c∈E := roles ▸ by simp
  have ed : d∈E := roles ▸ by simp
  have shape (i) (hi : i∈E) : G.degree i=9 ∧ count G i T=1 ∧
      (count G i (N G a)=8 ∨ count G i (N G b)=8) := by
    obtain ⟨h,no⟩ := mem_sdiff.mp hi
    have di : G.degree i=9 := (mem_filter.mp h).2
    have one := single i h (fun eq => no (mem_union_left _ (mem_filter.mpr ⟨h,eq⟩)))
      (fun eq => no (mem_union_right _ (mem_filter.mpr ⟨h,eq⟩)))
    exact ⟨di,one,singleton_near_root G ht order mass cap six bad a b i da db di five one⟩
  obtain ⟨dc,c1,ca|cb⟩ := shape c ec
  · obtain ⟨dd,d1,ha|hb⟩ := shape d ed
    · exact opposite_near G o da db dc dd five diff ta tb ne roles ca ha
    · exact paired_impossible G o da db dc dd five diff ta tb ne roles ca hb c1 d1
  · have role' : A G\(C G b∪C G a)={c,d} := by rw [union_comm]; exact roles
    have role'' : E={d,c} := roles.trans (pair_comm _ _)
    obtain ⟨dd,d1,ha|hb⟩ := shape d ed
    · exact paired_impossible G o da db dd dc five diff ta tb ne.symm role'' ha cb d1 c1
    · have swap : count G b (N G a)=5 := by change (N G b∩N G a).card=5; rw [inter_comm]; exact five
      exact opposite_near G o db da dc dd swap diff.symm tb ta ne role' cb hb

/-- At least one of the two remaining high vertices sees all three low
vertices outside two distinct repeated roots in a maximal obstruction. -/
theorem full_residual_row (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (six : (univ.filter (fun x => G.degree x=9)).card=6) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    (a b : V) (da : G.degree a=9) (db : G.degree b=9) (diff : G.neighborFinset a≠G.neighborFinset b)
    (ta : 2≤((univ.filter fun x => G.degree x=9).filter (fun j => G.neighborFinset j=G.neighborFinset a)).card)
    (tb : 2≤((univ.filter fun x => G.degree x=9).filter (fun j => G.neighborFinset j=G.neighborFinset b)).card) :
    let H := univ.filter fun i => G.degree i=9
    let T := Hᶜ\(G.neighborFinset a∪G.neighborFinset b)
    T.card=3 ∧ ∃ i∈H,G.neighborFinset i≠G.neighborFinset a ∧ G.neighborFinset i≠G.neighborFinset b ∧ T⊆G.neighborFinset i := by
  classical
  intro H T
  let o : Repeated86.Obs G := Repeated86.Obs.mk sat.prop order mass cap six bad
  have five := SharedFour86.repeated_overlap_five G sat order mass cap six bad a b da db diff ta tb
  have sz := Repeated86.rem_size G o da db
  change T.card+2=(G.neighborFinset a∩G.neighborFinset b).card at sz
  have three : T.card=3 := by omega
  refine ⟨three,?_⟩
  by_contra no
  apply bad (five_singletons_cut G sat.prop order mass cap six a b da db five ta tb ?_)
  intro i hi ia ib
  have di := (mem_filter.mp hi).2
  have hit := Repeated86.five_overlap_hits_remainder G sat order mass cap six bad a b da db five ta tb i hi ia ib
  have row := SharedFour86.high_row_profile G sat.prop order mass cap six bad a b i da db di (.inr five) (card_pos.mpr hit)
  rw [five] at row
  have fromTable {k f p q : ℕ} (row : (k,f,p,q)∈SharedFour86.allowedRows 5) : k=1 ∨ k=3 := by
    simp [SharedFour86.allowedRows] at row
    rcases row with h|h|h|h|h|h|h|h|h
    all_goals first | exact Or.inl h.1 | exact Or.inr h.1
  have sizes : count G i T=1 ∨ count G i T=3 := fromTable row
  refine sizes.resolve_right (fun all => no ⟨i,hi,ia,ib,?_⟩)
  have eq : N G i∩T=T := eq_of_subset_of_card_le inter_subset_right (three.trans all.symm).le
  exact fun _ h => (mem_inter.mp (eq.ge h)).1

#print axioms singleton_near_root
#print axioms five_singletons_cut
#print axioms full_residual_row
end Erdos23AdjacentNine.SingleFive86
