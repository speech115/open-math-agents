import TwoNinesCut86

/-! Degree-nine roots at 86 edges, using independent switches across their neighbourhood. -/
open Finset SimpleGraph
open scoped Classical

namespace Erdos23AdjacentNine.ThreeTwins86
open private Independent mask mask_disjoint internal_sum neighbor_independent transfer
  equal_of_neighbor_subset high_twins_eq from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem root_profile (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (three : (univ.filter fun x => G.degree x=9).card=3)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (a : V) (da : G.degree a=9) :
    let A := univ.filter fun x => G.degree x=9
    let S := G.neighborFinset a
    let n (x : V) := (G.neighborFinset x ∩ S).card
    let L := Sᶜ.filter fun x => n x=3
    let X := Sᶜ.filter fun x => n x=5
    let U := Sᶜ.filter fun x => n x=6
    let rem := ∑ x∈Sᶜ, (8-G.degree x)
    let C := A.filter fun x => G.neighborFinset x=S
    2≤C.card ∧ rem≤3 ∧ X.card+2*U.card+5*C.card=13+rem+L.card ∧
      L.card≤2 ∧ U.card≤1 ∧ (∀ x∈Sᶜ,G.neighborFinset x≠S → 3≤n x ∧ n x≤6) ∧
      (∀ x∈L,rem≤8-G.degree x+1) ∧ (∀ x∈U,G.degree x=7) := by
  classical
  intro A S n L X U rem C
  let δ (x : V) := 8-G.degree x
  let w := ∑ x∈S,G.degree x
  have ha : a∈A := mem_filter.mpr ⟨mem_univ _,da⟩
  change A.card=3 at three
  obtain ⟨_,_,ia,total,_,_⟩ := SingleEdgeCut.degree_nine_frontier G sat order mass cap bad
  change Independent G A at ia
  change (∑ x,δ x)=A.card+4 at total
  have nine : S.card=9 := (G.card_neighborFinset_eq_degree a).trans da
  have co : Sᶜ.card=13 := by rw [card_compl,order,nine]
  have ind : Independent G S := fun x hx y hy => neighbor_independent G sat.prop a x y hx hy
  have capS (x) (hx : x∈S) : G.degree x≤8 := by
    have ne : G.degree x≠9 := fun h => ia a ha x (mem_filter.mpr ⟨mem_univ _,h⟩) ((G.mem_neighborFinset _ _).mp hx)
    have := cap x; omega
  have balance : rem+68=A.card+w := by
    have part := sum_add_sum_compl S δ
    have h := sum_congr (s₁:=S) rfl fun x hx => Nat.sub_add_cancel (capS x hx)
    change (∑ x∈S,(δ x+G.degree x))=∑ _∈S,8 at h
    rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,nine] at h
    change _+rem=_ at part
    change _+w=_ at h
    omega
  have weight (I : Finset V) (hi : Independent G I) : (∑ x∈I,G.degree x)≤68 := by
    have eq := independent_identity G I hi
    have fail : 34<lossOn G univ (fun x => decide (x∈I)) := by by_contra! h; exact bad ⟨_,h⟩
    omega
  have wcap : w≤68 := weight S ind
  have small : rem≤3 := by omega
  have gain (T : Finset V) (out : T⊆Sᶜ) (it : Independent G T) :
      8*T.card+rem≤A.card+2*(∑ x∈T,n x)+(∑ x∈T,δ x) := by
    have e := transfer G S T (disjoint_left.mpr fun x hx tx => (mem_compl.mp (out tx)) hx) ind it
    have fail : 34<lossOn G univ (fun x => decide (x∈S∪T)) := by by_contra! h; exact bad ⟨_,h⟩
    change _+2*(w+_)=2*G.edgeFinset.card+4*(∑ x∈T,n x) at e
    have floor := sum_le_sum (s:=T) fun x _ => show 8≤G.degree x+δ x by dsimp [δ]; omega
    simp only [sum_const,Nat.nsmul_eq_mul,sum_add_distrib] at floor
    omega
  have one (x) (ox : x∈Sᶜ) : 8+rem≤A.card+2*n x+δ x := by
    have h := gain {x} (singleton_subset_iff.mpr ox) (fun u hu v hv => by
      simpa only [mem_singleton.mp hu,mem_singleton.mp hv] using G.loopless.irrefl x)
    simpa using h
  have dsub (T : Finset V) (out : T⊆Sᶜ) : (∑ x∈T,δ x)≤rem := sum_le_sum_of_subset out
  have dlo (x) (ox : x∈Sᶜ) : δ x≤rem := single_le_sum (fun _ _ => Nat.zero_le _) ox
  have lower (x) (ox : x∈Sᶜ) : 3≤n x := by have := one x ox; have := dlo x ox; omega
  have exhausted (y) (hy : y∈L) : rem≤δ y+1 := by
    have oy := (mem_filter.mp hy).1
    have ny : n y=3 := (mem_filter.mp hy).2
    have := one y oy; have := dlo y oy; omega
  have pair {x y : V} (xy : G.Adj x y) : n x+n y≤9 := by
    have sub : mask G S x ∪ mask G S y ⊆ S := union_subset inter_subset_right inter_subset_right
    have h := card_le_card sub
    rwa [card_union_of_disjoint (mask_disjoint G sat.prop S xy),nine] at h
  have six (x) (_ox : x∈Sᶜ) (ne : G.neighborFinset x≠S) (big : 6≤n x) :
      n x=6 ∧ G.degree x=7 ∧ ∃ y∈L,G.Adj x y := by
    let T := G.neighborFinset x \ S
    have out : T⊆Sᶜ := fun _ h => mem_compl.mpr (mem_sdiff.mp h).2
    have it : Independent G T := fun u hu v hv =>
      neighbor_independent G sat.prop x u v (mem_sdiff.mp hu).1 (mem_sdiff.mp hv).1
    have ns : ¬G.neighborFinset x⊆S := fun h => ne (equal_of_neighbor_subset G sat h)
    obtain ⟨y,ny,sy⟩ := not_subset.mp ns
    have yt : y∈T := mem_sdiff.mpr ⟨ny,sy⟩
    have each (z) (hz : z∈T) : n z=3 := by
      have := lower z (out hz); have := pair ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp hz).1); omega
    have h := gain T out it
    rw [sum_congr rfl each,sum_const,Nat.nsmul_eq_mul] at h
    have := dsub T out
    have pos := card_pos.mpr (show T.Nonempty from ⟨y,yt⟩)
    have nx := pair ((G.mem_neighborFinset _ _).mp ny)
    have three := each y yt
    have deg := card_sdiff_add_card_inter (G.neighborFinset x) S
    change T.card+n x=_ at deg
    rw [G.card_neighborFinset_eq_degree] at deg
    have dx : G.degree x=7 := by omega
    exact ⟨by omega,dx,y,mem_filter.mpr ⟨out yt,three⟩,(G.mem_neighborFinset _ _).mp ny⟩
  have usix (x) (hx : x∈U) : G.degree x=7 ∧ ∃ y∈L,G.Adj x y := by
    obtain ⟨ox,nx⟩ := mem_filter.mp hx
    change n x=6 at nx
    have ne : G.neighborFinset x≠S := by intro e; simp [n,e,nine] at nx
    exact (six x ox ne nx.ge).2
  have ucap : U.card≤1 := by
    by_contra! big
    obtain ⟨x,xu,z,zu,ne⟩ := one_lt_card.mp big
    obtain ⟨dx,y,yl,_⟩ := usix x xu
    have dz := (usix z zu).1
    have yl3 : n y=3 := (mem_filter.mp yl).2
    have xu6 : n x=6 := (mem_filter.mp xu).2
    have zu6 : n z=6 := (mem_filter.mp zu).2
    have xy : x≠y := by rintro rfl; omega
    have zy : z≠y := by rintro rfl; omega
    have hx := dsub {x,z,y} (insert_subset (mem_filter.mp xu).1 (insert_subset
      (mem_filter.mp zu).1 (singleton_subset_iff.mpr (mem_filter.mp yl).1)))
    rw [sum_insert (show x∉({z,y}:Finset V) by simp [ne,xy]),sum_pair zy,
      show δ x=1 by simp [δ,dx],show δ z=1 by simp [δ,dz]] at hx
    have := exhausted y yl; omega
  have inc := internal_sum G Sᶜ S
  have row (x) (hx : x∈S) : (mask G Sᶜ x).card=G.degree x := by
    have ns : G.neighborFinset x⊆Sᶜ := fun y hy => mem_compl.mpr fun sy => ind x hx y sy ((G.mem_neighborFinset _ _).mp hy)
    simp [mask,inter_eq_left.mpr ns]
  rw [sum_congr rfl row] at inc
  change (∑ x∈Sᶜ,n x)=w at inc
  have eqC : Sᶜ.filter (fun x => G.neighborFinset x=S)=C :=
    high_twins_eq G ia (fun x => by simp [A]) ha
  let J := Sᶜ.filter fun x => 5≤n x
  have ji : Independent G J := by
    intro x hx y hy e
    have bx : 5≤n x := (mem_filter.mp hx).2
    have by' : 5≤n y := (mem_filter.mp hy).2
    have := pair e; omega
  have floor := sum_le_sum (s:=J) fun x _ => show 8≤G.degree x+δ x by dsimp [δ]; omega
  simp only [sum_const,Nat.nsmul_eq_mul,sum_add_distrib] at floor
  have := weight J ji
  have := dsub J (filter_subset _ _)
  have jcap : J.card≤8 := by omega
  have rowProfile (x) (hx : x∈Sᶜ) : G.neighborFinset x≠S → 3≤n x ∧ n x≤6 := by
    intro ne
    exact ⟨lower x hx,by by_contra! h; have := (six x hx ne (by omega)).1; omega⟩
  have tally (x) (hx : x∈Sᶜ) : n x+(if n x=3 then 1 else 0)=
      4+(if n x=5 then 1 else 0)+(if n x=6 then 2 else 0)+(if G.neighborFinset x=S then 5 else 0) := by
    by_cases eq : G.neighborFinset x=S
    · have v : n x=9 := by simp [n,eq,nine]
      simp [eq,v]
    · have ⟨lo,hi⟩ := rowProfile x hx eq
      rcases (show n x=3 ∨ n x=4 ∨ n x=5 ∨ n x=6 by omega) with e|e|e|e <;> simp [eq,e]
  have count := sum_congr rfl tally
  simp only [sum_add_distrib,inc,sum_boole,Nat.cast_id,sum_const,Nat.nsmul_eq_mul,co,sum_ite,mul_zero,add_zero,eqC] at count
  change w+L.card=13*4+X.card+U.card*2+C.card*5 at count
  have jcount (x) (hx : x∈Sᶜ) : (if 5≤n x then 1 else 0 : ℕ)=
      (if n x=5 then 1 else 0)+(if n x=6 then 1 else 0)+(if G.neighborFinset x=S then 1 else 0) := by
    by_cases eq : G.neighborFinset x=S
    · have v : n x=9 := by simp [n,eq,nine]
      simp [eq,v]
    · have ⟨lo,hi⟩ := rowProfile x hx eq
      rcases (show n x=3 ∨ n x=4 ∨ n x=5 ∨ n x=6 by omega) with e|e|e|e <;> simp [eq,e]
  have jc := sum_congr rfl jcount
  simp only [sum_add_distrib,sum_boole,Nat.cast_id,eqC] at jc
  change J.card=X.card+U.card+C.card at jc
  have ud : U.card≤rem := by
    have := dsub U (filter_subset _ _)
    rw [sum_congr (s₁:=U) rfl (fun x hx => show δ x=1 by simp [δ,(usix x hx).1])] at this
    simpa using this
  have clique (x) (hx : x∈L) (y) (hy : y∈L) (ne : x≠y) : G.Adj x y := by
    by_contra no
    let T : Finset V := {x,y}
    have out : T⊆Sᶜ := insert_subset (mem_filter.mp hx).1 (singleton_subset_iff.mpr (mem_filter.mp hy).1)
    have it : Independent G T := by
      intro u hu v hv
      rcases mem_insert.mp hu with rfl|h <;> rcases mem_insert.mp hv with rfl|h'
      · exact G.loopless.irrefl _
      · simpa only [mem_singleton.mp h'] using no
      · simp only [mem_singleton.mp h]; exact fun e => no e.symm
      · simp only [mem_singleton.mp h,mem_singleton.mp h']; exact G.loopless.irrefl _
    have t := gain T out it
    have bound := dsub T out
    have nx : n x=3 := (mem_filter.mp hx).2
    have ny : n y=3 := (mem_filter.mp hy).2
    simp only [T,card_pair ne,sum_pair ne,nx,ny] at t bound
    omega
  have lcap : L.card≤2 := by
    by_contra! h
    obtain ⟨U,ul,u3⟩ := exists_subset_card_eq (show 3≤L.card by omega)
    exact sat.prop U ⟨fun x hx y hy ne => clique x (ul hx) y (ul hy) ne,u3⟩
  exact ⟨by omega,small,by omega,lcap,ucap,rowProfile,exhausted,fun x h => (usix x h).1⟩

/-- In an 86-edge obstruction with exactly three vertices of degree nine, all
three have the same open neighbourhood. The 3-, 5- and 6-attachment counts
outside it and the degree deficit obey the displayed balance. -/
theorem twin_profile (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (three : (univ.filter fun x => G.degree x=9).card=3)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (a : V) (da : G.degree a=9) :
    let A := univ.filter fun x => G.degree x=9
    let S := G.neighborFinset a
    let n (x : V) := (G.neighborFinset x ∩ S).card
    let count (i : ℕ) := (Sᶜ.filter fun x => n x=i).card
    let d := ∑ x∈Sᶜ,(8-G.degree x)
    (∀ b∈A,G.neighborFinset b=S) ∧ d≤3 ∧ count 5+2*count 6+2=d+count 3 ∧
      count 3≤2 ∧ count 6≤1 ∧ (∀ x∈Sᶜ,x∉A → 3≤n x ∧ n x≤6) ∧
      (∀ x∈Sᶜ,n x=3 → d≤8-G.degree x+1) ∧ (∀ x∈Sᶜ,n x=6 → G.degree x=7) := by
  classical
  intro A S n count d
  let C (x : V) := A.filter fun z => G.neighborFinset z=G.neighborFinset x
  have two (x) (dx : G.degree x=9) : 2≤(C x).card := (root_profile G sat order mass cap three bad x dx).1
  have same (b) (hb : b∈A) : G.neighborFinset b=S := by
    by_contra no
    have dis : Disjoint (C a) (C b) := disjoint_left.mpr fun _ hx hy => no ((mem_filter.mp hy).2.symm.trans (mem_filter.mp hx).2)
    have sub := card_le_card (show C a ∪ C b ⊆ A from union_subset (filter_subset _ _) (filter_subset _ _))
    rw [card_union_of_disjoint dis] at sub
    have := two a da; have := two b (mem_filter.mp hb).2
    change A.card=3 at three; omega
  have full : C a=A := filter_true_of_mem same
  obtain ⟨_,small,balance,low,six,range,spent,deg⟩ := root_profile G sat order mass cap three bad a da
  change count 5+2*count 6+5*(C a).card=13+d+count 3 at balance
  rw [full,show A.card=3 from three] at balance
  refine ⟨same,small,by omega,low,six,?_,fun x hx nx => spent x (mem_filter.mpr ⟨hx,nx⟩),fun x hx nx => deg x (mem_filter.mpr ⟨hx,nx⟩)⟩
  intro x hx na
  apply range x hx
  intro e
  exact na (mem_filter.mpr ⟨mem_univ _, (G.card_neighborFinset_eq_degree x).symm.trans ((congrArg Finset.card e).trans ((G.card_neighborFinset_eq_degree a).trans da))⟩)

#print axioms twin_profile

open private volume_union mask_add split_row_coloring restore_three_high three_twin_parts loss_by_sides
  independent_zero FiveHighParts.induced_volume from AdjacentNine

/-- A ten-vertex triangle-free residual of minimum degree four and at most
21 edges costs at most four deletions together with the nine independent
vertices sending at least 38 edges into it, at most five per vertex. -/
private theorem min_four_cut (ht : G.CliqueFree 3) (T S : Finset V)
    (sep : Disjoint T S) (ten : T.card=10) (nine : S.card=9) (ind : Independent G S)
    (floor : ∀ x∈T,4≤(mask G T x).card) (rows : ∀ x∈S,(mask G T x).card≤5)
    (edges : (G.induce (T : Set V)).edgeFinset.card≤21)
    (total : 38≤∑ x∈S,(mask G T x).card) :
    ∃ c : V → Bool,lossOn G (T∪S) c≤8 := by
  classical
  have full : ∃ s∈S,(mask G T s).card=5 := by
    by_contra! no
    have h := sum_le_sum (s:=S) (fun x hx => show (mask G T x).card≤4 by have := rows x hx; have := no x hx; omega)
    rw [sum_const,Nat.nsmul_eq_mul,nine] at h; omega
  obtain ⟨s,hs,ps⟩ := full
  let P := mask G T s
  let Q := T \ P
  have pt : P⊆T := inter_subset_right
  have qt : Q⊆T := sdiff_subset
  have pq : Disjoint P Q := disjoint_left.mpr fun _ hx hq => (mem_sdiff.mp hq).2 hx
  have cov : P∪Q=T := union_sdiff_of_subset pt
  change P.card=5 at ps
  have qs : Q.card=5 := by dsimp only [Q]; rw [card_sdiff_of_subset pt,ten,ps]
  have ip : Independent G P := fun x hx y hy => neighbor_independent G ht s x y (mem_inter.mp hx).1 (mem_inter.mp hy).1
  have crossP (p) (hp : p∈P) : 4≤(mask G Q p).card := by
    have z : mask G P p=∅ := eq_empty_iff_forall_notMem.mpr fun y hy =>
      ip p hp y (mem_inter.mp hy).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1)
    have e := mask_add G p P Q pq
    rw [cov,z,card_empty,zero_add] at e; exact e ▸ floor p (pt hp)
  have cross := sum_le_sum crossP
  rw [sum_const,Nat.nsmul_eq_mul,ps] at cross
  have vv := volume_union G P Q pq
  rw [cov,independent_zero G P ip,←internal_sum G P Q] at vv
  have vol := FiveHighParts.induced_volume G T
  change (∑ y∈T,(mask G T y).card)=2*(G.induce (T : Set V)).edgeFinset.card at vol
  have qcap : (∑ y∈Q,(mask G Q y).card)≤2 := by omega
  have qone (q) (hq : q∈Q) : (mask G Q q).card≤1 := by
    let N := mask G Q q
    have ex : q∉N := fun h => G.loopless.irrefl q ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1)
    have one (y) (hy : y∈N) : 1≤(mask G Q y).card := card_pos.mpr
      ⟨q,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1).symm,hq⟩⟩
    have part := sum_le_sum_of_subset (f:=fun y => (mask G Q y).card) (insert_subset hq (inter_subset_right : N⊆Q))
    change (∑ y∈insert q N,(mask G Q y).card)≤_ at part
    rw [sum_insert ex] at part
    have twice := sum_le_sum one
    simp only [sum_const,Nat.nsmul_eq_mul,mul_one] at twice
    change _+_≤_ at part
    change N.card≤1; change N.card+_≤_ at part; omega
  have crossQ (q) (hq : q∈Q) : 3≤(mask G P q).card := by
    have e := mask_add G q P Q pq
    rw [cov] at e; have := qone q hq; have := floor q (qt hq); omega
  have mixed (x) (hx : x∈S) : 2*min (mask G P x).card (mask G Q x).card+(mask G T x).card≤5 := by
    have row := mask_add G x P Q pq
    rw [cov] at row
    by_cases lp : (mask G P x).Nonempty
    · by_cases lq : (mask G Q x).Nonempty
      · obtain ⟨p,hp⟩ := lp; obtain ⟨q,hq⟩ := lq
        have bound (K : Finset V) (v : V) (hv : G.Adj x v) : (mask G K x).card+(mask G K v).card≤K.card := by
          have e := card_le_card (show mask G K x ∪ mask G K v ⊆ K from union_subset inter_subset_right inter_subset_right)
          rwa [card_union_of_disjoint (mask_disjoint G ht K hv)] at e
        have l := bound P q ((G.mem_neighborFinset _ _).mp (mem_inter.mp hq).1)
        have r := bound Q p ((G.mem_neighborFinset _ _).mp (mem_inter.mp hp).1)
        rw [ps] at l; rw [qs] at r
        have := crossQ q (mem_inter.mp hq).2
        have := crossP p (mem_inter.mp hp).2
        omega
      · rw [not_nonempty_iff_eq_empty.mp lq]; simp [rows x hx]
    · rw [not_nonempty_iff_eq_empty.mp lp]; simp [rows x hx]
  have budget := sum_le_sum mixed
  simp only [sum_add_distrib,← mul_sum,sum_const,Nat.nsmul_eq_mul,nine] at budget
  obtain ⟨c,e⟩ := split_row_coloring G P Q S pq (cov ▸ sep) ip ind
  rw [cov] at e
  exact ⟨c,by omega⟩

/-- In the three-high case, the ten residual vertices include a vertex of
internal degree at most three. They span 21 minus the outside deficit edges;
that deficit is between one and three. -/
theorem residual_obstruction (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (three : (univ.filter fun x => G.degree x=9).card=3)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (a : V) (da : G.degree a=9) :
    let A := univ.filter fun x => G.degree x=9
    let S := G.neighborFinset a
    let B := Sᶜ \ A
    let d := ∑ x∈Sᶜ,(8-G.degree x)
    B.card=10 ∧ 1≤d ∧ d≤3 ∧ (G.induce (B : Set V)).edgeFinset.card+d=21 ∧
      (∑ s∈S,(G.neighborFinset s ∩ B).card)=38+d ∧
      (∃ x∈B,(G.neighborFinset x ∩ B).card≤3) := by
  classical
  intro A S B d
  let n (x : V) := (G.neighborFinset x ∩ S).card
  let count (i : ℕ) := (Sᶜ.filter fun x => n x=i).card
  obtain ⟨twins,small,bal,low,_,range,_,_⟩ := twin_profile G sat order mass cap three bad a da
  change ∀ b∈A,G.neighborFinset b=S at twins
  change count 5+2*count 6+2=d+count 3 at bal
  change count 3≤2 at low
  obtain ⟨asub,sz,parts,row,rows⟩ := three_twin_parts G sat.prop order cap three a da twins
  change A⊆Sᶜ at asub; change B.card=10 at sz
  change ∀ x∈B,(mask G B x).card+n x=G.degree x at parts
  change ∀ s∈S,(mask G B s).card+3=G.degree s at row
  obtain ⟨_,_,ia,total,_,_⟩ := SingleEdgeCut.degree_nine_frontier G sat order mass cap bad
  change Independent G A at ia
  let δ (x : V) := 8-G.degree x
  change (∑ x,δ x)=A.card+4 at total
  change A.card=3 at three
  have nine : S.card=9 := (G.card_neighborFinset_eq_degree a).trans da
  have ind : Independent G S := fun x hx y hy => neighbor_independent G sat.prop a x y hx hy
  have split : A∪B=Sᶜ := union_sdiff_of_subset asub
  have sep : Disjoint A B := disjoint_left.mpr fun _ ax bx => (mem_sdiff.mp bx).2 ax
  have nonadj (x) (hx : x∈A) (y) (hy : y∈Sᶜ) : ¬G.Adj x y := fun adj =>
    (mem_compl.mp hy) (twins x hx ▸ (G.mem_neighborFinset _ _).mpr adj)
  have capS (x) (hx : x∈S) : G.degree x≤8 := by
    have ne : G.degree x≠9 := fun e => (mem_compl.mp (asub (mem_filter.mpr ⟨mem_univ _,e⟩))) hx
    have := cap x; omega
  have sums := sum_congr (s₁:=S) rfl fun x hx => Nat.sub_add_cancel (capS x hx)
  change (∑ x∈S,(δ x+G.degree x))=∑ _∈S,8 at sums
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,nine] at sums
  have part := sum_add_sum_compl S δ
  change _+d=_ at part
  have w : (∑ x∈S,G.degree x)=65+d := by omega
  have residualEdges : (G.induce (B : Set V)).edgeFinset.card+d=21 := by
    have noA (x) (hx : x∈A) : (mask G Sᶜ x).card=0 := by simp [mask,twins x hx]
    have onlyB (x) (hx : x∈B) : mask G Sᶜ x=mask G B x := by
      apply Subset.antisymm _ (fun y hy => mem_inter.mpr ⟨(mem_inter.mp hy).1,(mem_sdiff.mp (mem_inter.mp hy).2).1⟩)
      intro y hy
      obtain ⟨ny,oy⟩ := mem_inter.mp hy
      exact mem_inter.mpr ⟨ny,mem_sdiff.mpr ⟨oy,fun ay => nonadj y ay x (mem_sdiff.mp hx).1 ((G.mem_neighborFinset _ _).mp ny).symm⟩⟩
    have z := loss_by_sides G S
    rw [independent_zero G S ind,zero_add] at z
    conv at z => rhs; arg 1; rw [← split]
    rw [sum_union sep,sum_eq_zero noA,zero_add,sum_congr rfl (fun x hx => congrArg Finset.card (onlyB x hx))] at z
    have vol := FiveHighParts.induced_volume G B
    change (∑ x∈B,(mask G B x).card)=2*(G.induce (B : Set V)).edgeFinset.card at vol
    have e := independent_identity G S ind
    omega

  have rowSum := sum_congr (s₁:=S) rfl row
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,nine,w] at rowSum
  have attach : (∑ s∈S,(mask G B s).card)=38+d := by omega
  have sparse : ∃ x∈B,(mask G B x).card≤3 := by
    by_contra! no
    obtain ⟨c,h⟩ := min_four_cut G sat.prop B S (disjoint_left.mpr fun _ hb => mem_compl.mp (mem_sdiff.mp hb).1)
      sz nine ind (fun x hx => no x hx) rows (by omega) (by omega)
    obtain ⟨f,hf⟩ := restore_three_high G S c three asub
    change lossOn G univ f≤lossOn G (B∪S) c+24 at hf
    exact bad ⟨f,by omega⟩
  refine ⟨sz,?_,small,residualEdges,attach,sparse⟩
  by_contra! z
  obtain ⟨x,xb,deg⟩ := sparse
  have ox := (mem_sdiff.mp xb).1
  have ds : δ x≤d := single_le_sum (fun _ _ => Nat.zero_le _) ox
  have cx : 8≤G.degree x := by dsimp only [δ] at ds; omega
  obtain ⟨lo,hi⟩ := range x ox (mem_sdiff.mp xb).2
  change n x≤6 at hi
  have p := parts x xb
  have big : 5≤n x := by omega
  have present (k : ℕ) (e : n x=k) : 0<count k := card_pos.mpr ⟨x,mem_filter.mpr ⟨ox,e⟩⟩
  rcases (show n x=5 ∨ n x=6 by omega) with v|v
  · have := present 5 v; omega
  · have := present 6 v; omega

#print axioms residual_obstruction
end Erdos23AdjacentNine.ThreeTwins86
