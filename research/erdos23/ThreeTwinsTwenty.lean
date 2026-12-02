import ThreeTwins86

/-! Cut bounds for the twenty-edge residual of three degree-nine twins. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.ThreeTwinsTwenty
open private mask mask_add mask_disjoint Independent internal_sum independent_zero
  neighbor_independent split_row_coloring transfer three_twin_parts FiveHighParts.induced_volume from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem split_from_budget (ht : G.CliqueFree 3) (T : Finset V) (ten : T.card=10)
    (k : ℕ) (volume : 38+2*k≤∑ z∈T,(mask G T z).card)
    (budget : ∀ R⊆T,(∑ z∈R,(mask G T z).card)≤4*R.card+k)
    (u : V) (five : (mask G T u).card=5) :
    ∃ P Q : Finset V,P∪Q=T ∧ Disjoint P Q ∧ P.card=5 ∧ Q.card=5 ∧ Independent G P ∧ Independent G Q := by
  classical
  have ind (x : V) : Independent G (mask G T x) := fun y hy z hz =>
    neighbor_independent G ht x y z (mem_inter.mp hy).1 (mem_inter.mp hz).1
  let P := mask G T u
  let Q := T \ P
  have pt : P⊆T := inter_subset_right
  have qt : Q⊆T := sdiff_subset
  have pq : Disjoint P Q := disjoint_left.mpr fun _ hp hq => (mem_sdiff.mp hq).2 hp
  have cov : P∪Q=T := union_sdiff_of_subset pt
  have ps : P.card=5 := five
  have qs : Q.card=5 := by dsimp only [Q]; rw [card_sdiff_of_subset pt,ten,ps]
  have cross (z) (hz : z∈P) : (mask G Q z).card=(mask G T z).card := by
    have empty : mask G P z=∅ := eq_empty_iff_forall_notMem.mpr fun y hy =>
      ind u z hz y (mem_inter.mp hy).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1)
    rw [←cov,mask_add G z P Q pq,empty,card_empty,zero_add]
  have flow : 18+k≤∑ z∈Q,(mask G P z).card := by
    rw [internal_sum G Q P,sum_congr rfl cross]
    have split := sum_union (f:=fun z => (mask G T z).card) pq
    rw [cov] at split
    have h := budget Q qt; rw [qs] at h; omega
  refine ⟨P,Q,cov,pq,ps,qs,ind u,?_⟩
  intro q hq r hr qr
  let E : Finset V := {q,r}
  have ne := qr.ne
  have es : E.card=2 := by simp [E,ne]
  have sub : E⊆Q := insert_subset hq (singleton_subset_iff.mpr hr)
  have tail : (Q \ E).card=3 := by rw [card_sdiff_of_subset sub,qs,es]
  have pair := card_le_card (show mask G P q ∪ mask G P r ⊆ P from union_subset inter_subset_right inter_subset_right)
  rw [card_union_of_disjoint (mask_disjoint G ht P qr),ps] at pair
  have small := budget (Q \ E) (sdiff_subset.trans qt); rw [tail] at small
  have rest := sum_le_sum (s:=Q \ E) (fun z _ => card_le_card (show mask G P z⊆mask G T z from
    fun _ hy => mem_inter.mpr ⟨(mem_inter.mp hy).1,pt (mem_inter.mp hy).2⟩))
  have both := sum_sdiff sub (f:=fun z => (mask G P z).card)
  rw [show (∑ z∈E,(mask G P z).card)=(mask G P q).card+(mask G P r).card by simp [E,ne]] at both
  omega

/-- If the vertices of degree five in a triangle-free graph of order ten and
size twenty are pairwise adjacent, an independent five-set suffices to force
a bipartition into two independent five-sets (maximum degree at most five). -/
private theorem twenty_split (ht : G.CliqueFree 3) (T : Finset V)
    (ten : T.card=10) (volume : (∑ z∈T,(mask G T z).card)=40)
    (cap : ∀ z∈T,(mask G T z).card≤5)
    (adj : ∀ x∈T,∀ y∈T,(mask G T x).card=5 → (mask G T y).card=5 → x≠y → G.Adj x y)
    (u : V) (five : (mask G T u).card=5) :
    ∃ P Q : Finset V,P∪Q=T ∧ Disjoint P Q ∧ P.card=5 ∧ Q.card=5 ∧ Independent G P ∧ Independent G Q := by
  classical
  let H := T.filter fun z => (mask G T z).card=5
  have ind (x : V) : Independent G (mask G T x) := fun y hy z hz =>
    neighbor_independent G ht x y z (mem_inter.mp hy).1 (mem_inter.mp hz).1
  by_cases big : 1<H.card
  · obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp big
    have dx : (mask G T x).card=5 := (mem_filter.mp hx).2
    have dy : (mask G T y).card=5 := (mem_filter.mp hy).2
    have xy := adj x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 dx dy ne
    have dis := mask_disjoint G ht T xy
    have cov : mask G T x ∪ mask G T y=T := by
      apply eq_of_subset_of_card_le (union_subset inter_subset_right inter_subset_right)
      change T.card≤(mask G T x ∪ mask G T y).card
      rw [card_union_of_disjoint dis,dx,dy,ten]
    exact ⟨_,_,cov,dis,dx,dy,ind x,ind y⟩
  have budget (R : Finset V) (rt : R⊆T) : (∑ z∈R,(mask G T z).card)≤4*R.card+1 := by
    have h := sum_le_sum (s:=R) (fun z hz => show (mask G T z).card≤4+(if z∈H then 1 else 0) by
      have hi := cap z (rt hz)
      by_cases zh : z∈H
      · rw [if_pos zh]; omega
      · have ne : (mask G T z).card≠5 := fun e => zh (mem_filter.mpr ⟨rt hz,e⟩)
        rw [if_neg zh]; omega)
    simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,sum_boole,Nat.cast_id] at h
    have := card_le_card (show R.filter (fun z => z∈H) ⊆ H from fun _ hz => (mem_filter.mp hz).2)
    omega
  exact split_from_budget G ht T ten 1 (by omega) budget u five

/-- For a balanced bipartition of the residual, three twins and at least
39 attachment edges give a sixteen-edge cut when residual minimum degree
is two and at most one residual vertex has degree two. -/
private theorem balanced_cut (ht : G.CliqueFree 3) (A S T P Q : Finset V)
    (decomp : T=Sᶜ \ A) (ac : A⊆Sᶜ) (three : A.card=3) (nine : S.card=9)
    (twins : ∀ b∈A,G.neighborFinset b=S) (isS : Independent G S)
    (cov : P∪Q=T) (pq : Disjoint P Q) (ps : P.card=5) (qs : Q.card=5)
    (ip : Independent G P) (iq : Independent G Q) (rows : ∀ s∈S,(mask G T s).card≤5)
    (total : 39≤∑ s∈S,(mask G T s).card)
    (floor : ∀ x∈T,2≤(mask G T x).card)
    (unique : ∀ x∈T,∀ y∈T,(mask G T x).card≤2 → (mask G T y).card≤2 → x=y) :
    ∃ c : V → Bool,lossOn G univ c≤32 := by
  classical
  have pure (s : V) (full : (mask G T s).card=5) : mask G P s=∅ ∨ mask G Q s=∅ := by
    have opposite (K R : Finset V) (cover : K∪R=T) (apart : Disjoint K R)
        (ind : Independent G R) (size : K.card=5) (big : 3≤(mask G K s).card) :
        mask G R s=∅ := by
      have rt : R⊆T := cover ▸ subset_union_right
      have h (z) (hz : z∈mask G R s) : (mask G K s).card+(mask G T z).card≤5 := by
        have non : mask G R z=∅ := eq_empty_iff_forall_notMem.mpr fun y hy =>
          ind z (mem_inter.mp hz).2 y (mem_inter.mp hy).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1)
        have v := mask_add G z K R apart; rw [cover,non,card_empty,add_zero] at v
        have u := card_le_card (show mask G K s ∪ mask G K z⊆K from union_subset inter_subset_right inter_subset_right)
        rwa [card_union_of_disjoint (mask_disjoint G ht K ((G.mem_neighborFinset _ _).mp (mem_inter.mp hz).1)),size,←v] at u
      by_contra e
      obtain ⟨z,hz⟩ := nonempty_iff_ne_empty.mpr e
      have len := mask_add G s K R apart; rw [cover,full] at len
      have zt := rt (mem_inter.mp hz).2
      have f := floor z zt; have zdeg := h z hz
      have many : 1<(mask G R s).card := by omega
      obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp many
      have dx := h x hx; have dy := h y hy
      exact ne (unique x (rt (mem_inter.mp hx).2) y (rt (mem_inter.mp hy).2) (by omega) (by omega))
    have len := mask_add G s P Q pq; rw [cov,full] at len
    by_cases le : 3≤(mask G P s).card
    · exact Or.inr (opposite P Q cov pq iq ps le)
    · exact Or.inl (opposite Q P ((union_comm _ _).trans cov) pq.symm ip qs (by omega))
  have clear : Disjoint T A := disjoint_left.mpr fun _ h => (mem_sdiff.mp (decomp ▸ h)).2
  have ts : Disjoint T S := disjoint_left.mpr fun _ h => mem_compl.mp (mem_sdiff.mp (decomp ▸ h)).1
  have aS : Disjoint A S := disjoint_left.mpr fun _ hb => mem_compl.mp (ac hb)
  have cover : (T∪A)∪S=univ := by rw [decomp]; ext x; simp only [mem_union,mem_sdiff,mem_compl,mem_univ,iff_true]; tauto
  have orient (B C : Finset V) (equal : B∪C=T) (dj : Disjoint B C)
      (ib : Independent G B) (ic : Independent G C) :
      ∃ c : V → Bool, lossOn G univ c =
        2*∑ s∈S, min ((mask G B s).card+(mask G A s).card) (mask G C s).card := by
    have bt : B⊆T := equal ▸ subset_union_left
    have ct : C⊆T := equal ▸ subset_union_right
    have union : (B∪A)∪C=T∪A := by rw [← equal,union_right_comm]
    have merged : Independent G (B∪A) := by
      have no (b) (hb : b∈A) (z) (hz : z∈B∪A) : ¬G.Adj b z := fun edge => by
        have mem := (G.mem_neighborFinset _ _).mpr edge
        rw [twins b hb] at mem
        exact (mem_union.mp hz).elim (fun h => disjoint_left.mp ts (bt h) mem) (fun h => disjoint_left.mp aS h mem)
      intro x hx y hy edge
      rcases mem_union.mp hx with xb|xa
      · rcases mem_union.mp hy with yb|ya
        · exact ib x xb y yb edge
        · exact no y ya x hx edge.symm
      · exact no x xa y hy edge
    have sep : Disjoint ((B∪A)∪C) S := union ▸ disjoint_union_left.mpr ⟨ts,aS⟩
    obtain ⟨c,h⟩ := split_row_coloring G (B∪A) C S
      (disjoint_union_left.mpr ⟨dj,clear.symm.mono_right ct⟩) sep merged isS
    rw [union,cover,independent_zero G C ic,zero_add] at h
    simpa only [mask_add G _ B A (clear.mono_left bt)] using (show ∃ c, lossOn G univ c =
      2*∑ s∈S, min (mask G (B∪A) s).card (mask G C s).card from ⟨c,h⟩)
  obtain ⟨c,left⟩ := orient P Q cov pq ip iq
  obtain ⟨f,right⟩ := orient Q P ((union_comm _ _).trans cov) pq.symm iq ip
  have charge (s) (hs : s∈S) :
      min ((mask G P s).card+(mask G A s).card) (mask G Q s).card +
      min ((mask G Q s).card+(mask G A s).card) (mask G P s).card +
      (if (mask G T s).card=5 then 2 else 0) ≤ (mask G T s).card := by
    have sum := mask_add G s P Q pq
    rw [cov] at sum
    have ha := card_le_card (show mask G A s⊆A from inter_subset_right)
    by_cases full : (mask G T s).card=5
    · rw [if_pos full]
      rcases pure s full with no|no <;> rw [no,card_empty] <;> omega
    · rw [if_neg full]; omega
  have cost := sum_le_sum charge
  simp only [sum_add_distrib,sum_ite,sum_const,Nat.nsmul_eq_mul,mul_zero,add_zero] at cost
  have fives := sum_le_sum (s:=S) (fun z hz => show (mask G T z).card≤4+(if (mask G T z).card=5 then 1 else 0) by
    have := rows z hz; split <;> omega)
  simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,sum_boole,Nat.cast_id,nine] at fives
  by_cases good : lossOn G univ c≤32
  · exact ⟨c,good⟩
  · exact ⟨f,by omega⟩

/-- With exactly three degree-nine vertices at 86 edges, at least twenty
edges among the ten residual vertices imply a seventeen-edge deletion cut. -/
theorem cut_at_twenty (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (three : (univ.filter fun x => G.degree x=9).card=3) (a : V) (da : G.degree a=9)
    (dense : let S := G.neighborFinset a
             let B := Sᶜ \ (univ.filter fun x => G.degree x=9)
             20≤(G.induce (B : Set V)).edgeFinset.card) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let A := univ.filter fun x => G.degree x=9
  let S := G.neighborFinset a
  let B := Sᶜ \ A
  let δ (x : V) := 8-G.degree x
  let d := ∑ x∈Sᶜ,δ x
  let n (x : V) := (mask G S x).card
  let m (x : V) := (mask G B x).card
  let count (i : ℕ) := (Sᶜ.filter fun x => n x=i).card
  obtain ⟨twins,_,balance,low,_,range,_,_⟩ := ThreeTwins86.twin_profile G sat order mass cap three bad a da
  change ∀ b∈A,G.neighborFinset b=S at twins
  change count 5+2*count 6+2=d+count 3 at balance
  change count 3≤2 at low
  obtain ⟨ten,pos,_,edges,attach,_⟩ := ThreeTwins86.residual_obstruction G sat order mass cap three bad a da
  change 20≤(G.induce (B : Set V)).edgeFinset.card at dense
  change (G.induce (B : Set V)).edgeFinset.card+d=21 at edges
  change 1≤d at pos
  change (∑ s∈S,(mask G B s).card)=38+d at attach
  have one : d=1 := by omega
  have noSix : count 6=0 := by omega
  have nine : S.card=9 := (G.card_neighborFinset_eq_degree a).trans da
  obtain ⟨ac,_,parts,row,rows⟩ := three_twin_parts G sat.prop order cap three a da twins
  change ∀ x∈B,m x+n x=G.degree x at parts
  change ∀ s∈S,(mask G B s).card+3=G.degree s at row
  change ∀ s∈S,(mask G B s).card≤5 at rows
  have sum := sum_congr (s₁:=S) rfl row
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,nine,attach,one] at sum
  have weight : (∑ s∈S,G.degree s)=66 := by omega
  have iS : Independent G S := fun x hx y hy => neighbor_independent G sat.prop a x y hx hy
  have bounds (x) (bx : x∈B) : 3≤n x ∧ n x≤5 ∧ G.degree x≤8 ∧ 2≤m x ∧ m x≤5 := by
    obtain ⟨ox,ax⟩ := mem_sdiff.mp bx
    obtain ⟨lo,hi⟩ := range x ox ax
    change 3≤n x at lo; change n x≤6 at hi
    have ne : n x≠6 := fun eq => (Nat.not_lt_of_ge noSix.le) (card_pos.mpr (show (Sᶜ.filter fun z => n z=6).Nonempty from ⟨x,mem_filter.mpr ⟨ox,eq⟩⟩))
    have high : G.degree x≠9 := fun e => ax (mem_filter.mpr ⟨mem_univ _,e⟩)
    have defic : δ x≤d := single_le_sum (fun _ _ => Nat.zero_le _) ox
    dsimp only [δ] at defic
    have := cap x; have := parts x bx; omega
  have unique (x) (bx : x∈B) (y) (by' : y∈B) (dx : m x≤2) (dy : m y≤2) : x=y := by
    by_contra ne
    have hx := bounds x bx; have hy := bounds y by'
    have rx := parts x bx; have ry := parts y by'
    have both := sum_le_sum_of_subset (f:=δ) (insert_subset (mem_sdiff.mp bx).1 (singleton_subset_iff.mpr (mem_sdiff.mp by').1) :
      ({x,y}:Finset V)⊆Sᶜ)
    rw [sum_pair ne] at both
    change (8-G.degree x)+(8-G.degree y)≤d at both; omega
  have adj (x) (bx : x∈B) (y) (by' : y∈B) (dx : m x=5) (dy : m y=5) (ne : x≠y) : G.Adj x y := by
    by_contra no
    have facts (v) (bv : v∈B) (dv : m v=5) : n v=3 ∧ G.degree v=8 := by
      have := bounds v bv; have := parts v bv; omega
    obtain ⟨nx,gx⟩ := facts x bx dx; obtain ⟨ny,gy⟩ := facts y by' dy
    let W : Finset V := {x,y}
    have out : W⊆Sᶜ := insert_subset (mem_sdiff.mp bx).1 (singleton_subset_iff.mpr (mem_sdiff.mp by').1)
    have iw : Independent G W := by
      intro u hu v hv
      rcases mem_insert.mp hu with rfl|h <;> rcases mem_insert.mp hv with rfl|h'
      · exact G.loopless.irrefl _
      · simpa only [mem_singleton.mp h'] using no
      · simp only [mem_singleton.mp h]; exact fun e => no e.symm
      · simp only [mem_singleton.mp h,mem_singleton.mp h']; exact G.loopless.irrefl _
    have gain := transfer G S W (disjoint_left.mpr fun z zs wz => mem_compl.mp (out wz) zs) iS iw
    have fail : 34<lossOn G univ (fun z => decide (z∈S∪W)) := by by_contra! h; exact bad ⟨_,h⟩
    change _+2*((∑ z∈S,G.degree z)+∑ z∈W,G.degree z)=2*G.edgeFinset.card+4*∑ z∈W,n z at gain
    rw [weight,mass,show W=({x,y}:Finset V) from rfl,sum_pair ne,sum_pair ne,gx,gy,nx,ny] at gain
    change 34<lossOn G univ (fun z => decide (z∈S∪{x,y})) at fail
    omega
  have volume := FiveHighParts.induced_volume G B
  change (∑ z∈B,m z)=2*(G.induce (B : Set V)).edgeFinset.card at volume
  have full : ∃ s∈S,(mask G B s).card=5 := by
    by_contra! no
    have h := sum_le_sum (s:=S) (fun z hz => show (mask G B z).card≤4 by have := rows z hz; have := no z hz; omega)
    rw [sum_const,Nat.nsmul_eq_mul,nine,attach] at h; omega
  obtain ⟨u,_,five⟩ := full
  obtain ⟨P,Q,cov,pq,ps,qs,ip,iq⟩ := twenty_split G sat.prop B ten (show (∑ x∈B,m x)=40 by omega)
    (fun z hz => (bounds z hz).2.2.2.2) adj u five
  obtain ⟨c,h⟩ := balanced_cut G sat.prop A S B P Q rfl ac three nine twins iS cov pq ps qs
    ip iq rows (by omega) (fun z hz => (bounds z hz).2.2.2.1) unique
  exact bad ⟨c,by omega⟩

#print axioms cut_at_twenty

/-- At nineteen residual edges the degree deficit is two. In that stratum
the residual is subquartic, and its two independent halves give the cut. -/
theorem cut_at_nineteen (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (three : (univ.filter fun x => G.degree x=9).card=3) (a : V) (da : G.degree a=9)
    (dense : let S := G.neighborFinset a
             let B := Sᶜ \ (univ.filter fun x => G.degree x=9)
             19≤(G.induce (B : Set V)).edgeFinset.card) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let A := univ.filter fun x => G.degree x=9
  let S := G.neighborFinset a
  let B := Sᶜ \ A
  let δ (x : V) := 8-G.degree x
  let d := ∑ x∈Sᶜ,δ x
  let n (x : V) := (mask G S x).card
  let m (x : V) := (mask G B x).card
  let L := Sᶜ.filter fun x => n x=3
  let X := Sᶜ.filter fun x => n x=5
  let U := Sᶜ.filter fun x => n x=6
  change 19≤(G.induce (B : Set V)).edgeFinset.card at dense
  have below : ¬20≤(G.induce (B : Set V)).edgeFinset.card := fun he => bad (cut_at_twenty G sat order mass cap three a da he)
  obtain ⟨twins,_,balance,low,_,range,spent,deg6⟩ := ThreeTwins86.twin_profile G sat order mass cap three bad a da
  change ∀ b∈A,G.neighborFinset b=S at twins
  change X.card+2*U.card+2=d+L.card at balance
  change L.card≤2 at low
  change ∀ x∈Sᶜ,n x=3 → d≤δ x+1 at spent
  obtain ⟨ten,_,_,edges,attach,_⟩ := ThreeTwins86.residual_obstruction G sat order mass cap three bad a da
  change (G.induce (B : Set V)).edgeFinset.card+d=21 at edges
  change (∑ s∈S,(mask G B s).card)=38+d at attach
  have two : d=2 := by omega
  have lowDef (l) (hl : l∈L) : 1≤δ l := by
    have h := spent l (mem_filter.mp hl).1 (mem_filter.mp hl).2; omega
  have stock (R : Finset V) (out : R⊆Sᶜ) : (∑ x∈R,δ x)≤2 := by
    have h : (∑ x∈R,δ x)≤d := sum_le_sum_of_subset out; omega
  have lowSum := sum_le_sum lowDef
  simp only [sum_const,Nat.nsmul_eq_mul,mul_one] at lowSum
  have u0 : U=∅ := by
    by_contra ne
    obtain ⟨x,hu⟩ := nonempty_iff_ne_empty.mpr ne
    have nx : n x=6 := (mem_filter.mp hu).2
    have notL : x∉L := fun h => by have ny : n x=3 := (mem_filter.mp h).2; omega
    have both := stock (insert x L) (insert_subset (mem_filter.mp hu).1 (filter_subset _ _))
    rw [sum_insert notL,show δ x=1 by simp [δ,deg6 x (mem_filter.mp hu).1 nx]] at both
    have uPos := card_pos.mpr (show U.Nonempty from ⟨x,hu⟩); omega
  rw [u0,card_empty] at balance
  have equal : X.card=L.card := by omega
  have nine : S.card=9 := (G.card_neighborFinset_eq_degree a).trans da
  obtain ⟨ac,_,parts,_,rows⟩ := three_twin_parts G sat.prop order cap three a da twins
  change ∀ x∈B,m x+n x=G.degree x at parts
  change ∀ s∈S,(mask G B s).card≤5 at rows
  have iS : Independent G S := fun x hx y hy => neighbor_independent G sat.prop a x y hx hy
  have localData (x) (bx : x∈B) : 3≤n x ∧ n x≤5 ∧ m x+n x+δ x=8 ∧ δ x≤2 := by
    obtain ⟨ox,ax⟩ := mem_sdiff.mp bx
    obtain ⟨lo,hi⟩ := range x ox ax
    change n x≤6 at hi
    have ne : n x≠6 := fun e => notMem_empty x (u0 ▸ (mem_filter.mpr ⟨ox,e⟩ : x∈U))
    have dx := cap x; have hi8 : G.degree x≠9 := fun e => ax (mem_filter.mpr ⟨mem_univ _,e⟩)
    have ds : δ x≤d := single_le_sum (fun _ _ => Nat.zero_le _) ox
    have r := parts x bx
    exact ⟨lo,by omega,by dsimp only [δ]; omega,by omega⟩
  have paid (x) (bx : x∈B) (nx : n x=5) : δ x+L.card≤2 := by
    have out := (mem_sdiff.mp bx).1
    have notL : x∉L := fun h => by have nh : n x=3 := (mem_filter.mp h).2; omega
    have e := stock (insert x L) (insert_subset out (filter_subset _ _))
    rw [sum_insert notL] at e; omega
  have floor (x) (bx : x∈B) : 2≤m x := by
    obtain ⟨_,hi,row,_⟩ := localData x bx
    by_contra! badDeg
    have nx : n x=5 := by have := (localData x bx).2.2.2; omega
    have := paid x bx nx
    have := card_pos.mpr (show X.Nonempty from ⟨x,mem_filter.mpr ⟨(mem_sdiff.mp bx).1,nx⟩⟩)
    omega
  have unique (x) (bx : x∈B) (y) (by' : y∈B) (dx : m x≤2) (dy : m y≤2) : x=y := by
    by_contra ne
    have qx := localData x bx; have qy := localData y by'
    have both := stock {x,y} (insert_subset (mem_sdiff.mp bx).1 (singleton_subset_iff.mpr (mem_sdiff.mp by').1))
    rw [sum_pair ne] at both
    have nx : n x=5 := by omega
    have ny : n y=5 := by omega
    have many := one_lt_card.mpr (show ∃ x∈X,∃ y∈X,x≠y from ⟨x,mem_filter.mpr ⟨(mem_sdiff.mp bx).1,nx⟩,y,mem_filter.mpr ⟨(mem_sdiff.mp by').1,ny⟩,ne⟩)
    have := paid x bx nx; omega
  have capB (x) (bx : x∈B) : m x≤4 := by
    have h := localData x bx
    by_cases e : n x=3
    · have := lowDef x (mem_filter.mpr ⟨(mem_sdiff.mp bx).1,e⟩); omega
    · omega
  have bound (R : Finset V) (rb : R⊆B) : (∑ x∈R,m x)≤4*R.card+0 := by
    have h := sum_le_sum (s:=R) (fun z hz => capB z (rb hz))
    rwa [sum_const,Nat.nsmul_eq_mul,mul_comm,←Nat.add_zero (4*R.card)] at h
  have volume := FiveHighParts.induced_volume G B
  change (∑ z∈B,m z)=2*(G.induce (B : Set V)).edgeFinset.card at volume
  have full : ∃ s∈S,(mask G B s).card=5 := by
    by_contra! no
    have h := sum_le_sum (s:=S) (fun z hz => show (mask G B z).card≤4 by have := rows z hz; have := no z hz; omega)
    rw [sum_const,Nat.nsmul_eq_mul,nine,attach] at h; omega
  obtain ⟨u,_,five⟩ := full
  obtain ⟨P,Q,cov,pq,ps,qs,ip,iq⟩ := split_from_budget G sat.prop B ten 0
    (show 38+2*0≤∑ x∈B,m x by omega) bound u five
  obtain ⟨c,h⟩ := balanced_cut G sat.prop A S B P Q rfl ac three nine twins iS cov pq ps qs ip iq rows (by omega) floor unique
  exact bad ⟨c,by omega⟩

#print axioms cut_at_nineteen

/-- A failed cut in the three-high case leaves exactly eighteen residual edges. -/
theorem eighteen_edges (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (three : (univ.filter fun x => G.degree x=9).card=3)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (a : V) (da : G.degree a=9) :
    let A := univ.filter fun x => G.degree x=9
    let S := G.neighborFinset a
    let B := Sᶜ \ A
    let e := (G.induce (B : Set V)).edgeFinset.card
    e=18 := by
  classical
  intro A S B e
  obtain ⟨_,_,hi,edges,_,_⟩ := ThreeTwins86.residual_obstruction G sat order mass cap three bad a da
  let d := ∑ x∈Sᶜ,(8-G.degree x)
  change d≤3 at hi; change e+d=21 at edges
  have upper : ¬19≤e := fun h => bad (cut_at_nineteen G sat order mass cap three a da h)
  omega

#print axioms eighteen_edges
end Erdos23AdjacentNine.ThreeTwinsTwenty
