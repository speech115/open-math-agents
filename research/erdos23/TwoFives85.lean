import FourFinish85

/-! The 85-edge layer with two vertices of degree five. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.TwoFives85
open private N S symN clean_repeats singleton_profile sameSize from Deficit85
open private mask mask_add Independent transfer neighbor_independent internal_sum volume_union FiveHighParts.induced_volume from AdjacentNine
open private six_square from FiveAvoid85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem low_singletons (tri : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (types : 14≤(univ.image (N G)).card) (a b : V) (da : G.degree a=5) (db : G.degree b=5)
    (full : ∀ v,v≠a → v≠b → G.degree v=8) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    N G a≠N G b ∧ a∈S G ∧ b∈S G := by
  classical
  obtain ⟨x,y,dx,dy,rows⟩ := Deficit85.distinct_low_types_85 G tri order mass cap types bad
  have either (v) (dv : G.degree v<8) : v=a ∨ v=b := by
    by_contra! h; have := full v h.1 h.2; omega
  have diff : N G a≠N G b := by
    intro eq
    rcases either x dx with rfl|rfl <;> rcases either y dy with rfl|rfl <;> simp_all
  refine ⟨diff,mem_filter.mpr ⟨mem_univ _,?_⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  · intro w eq; have deg := sameSize G eq
    exact (either w (by omega)).resolve_right fun e => diff (by simpa [e] using eq.symm)
  · intro w eq; have deg := sameSize G eq
    exact (either w (by omega)).resolve_left fun e => diff (by simpa [e] using eq)

private theorem hits_low (tri : G.CliqueFree 3) (order : Fintype.card V=22)
    (cap : ∀ v,G.degree v≤8) (alpha : G.indepNum≤8) (a b x : V)
    (full : ∀ v,v≠a → v≠b → G.degree v=8) (dx : G.degree x=8) (sx : x∈S G) :
    a∈N G x ∨ b∈N G x := by
  by_contra! h
  exact clean_repeats G tri order cap alpha x dx
    (fun v m => full v (fun e => h.1 (e ▸ m)) (fun e => h.2 (e ▸ m))) sx

private theorem six_square_degree (tri : G.CliqueFree 3) (C : Finset V) (sc : C.card=6)
    (vol : (∑ v∈C,(mask G C v).card)=18) (v : V) (vm : v∈C) : (mask G C v).card=3 := by
  classical
  obtain ⟨A,ac,sz,ia,ib,links⟩ := six_square G tri C sc vol
  have other : (C\A).card=3 := by rw [card_sdiff_of_subset ac,sc,sz]
  by_cases m : v∈A
  · have eq : mask G C v=C\A := by
      ext w; constructor
      · rintro h
        exact mem_sdiff.mpr ⟨(mem_inter.mp h).2,fun wm =>
          ia v m w wm ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1)⟩
      · intro wm; exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (links w wm v m).symm,(mem_sdiff.mp wm).1⟩
    rw [eq,other]
  · have vb := mem_sdiff.mpr ⟨vm,m⟩
    have eq : mask G C v=A := by
      apply Subset.antisymm
      · intro w h; by_contra no
        exact ib v vb w (mem_sdiff.mpr ⟨(mem_inter.mp h).2,no⟩) ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1)
      · exact fun w wm => mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (links v vb w wm),ac wm⟩
    rw [eq,sz]

/-- In a counterexample with degree sequence 5,5,8,...,8, at least seven
vertices are the sole representatives of their open neighbourhoods. -/
theorem seven_singletons_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (types : 14≤(univ.image (fun v => G.neighborFinset v)).card) (a b : V) (ne : a≠b)
    (da : G.degree a=5) (db : G.degree b=5) (full : ∀ v,v≠a → v≠b → G.degree v=8)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    7≤(univ.filter fun x => ∀ y,G.neighborFinset y=G.neighborFinset x → y=x).card := by
  classical
  let C := S G
  let L : Finset V := {a,b}
  let U := C\L
  let R := Cᶜ
  change 7≤C.card
  by_contra small
  have sp := singleton_profile G order types
  have six : C.card=6 := by have h : 6≤C.card := sp.1; omega
  obtain ⟨pairs,even⟩ := sp.2 six
  obtain ⟨_,as',bs'⟩ := low_singletons G sat.prop order mass cap types a b da db full bad
  have lc : L.card=2 := card_pair ne
  have sub : L⊆C := insert_subset as' (singleton_subset_iff.mpr bs')
  have uc : U.card=4 := by rw [show U=C\L from rfl,card_sdiff_of_subset sub,six,lc]
  have high (v) (vm : v∉L) : G.degree v=8 := by
    simp only [L,mem_insert,mem_singleton,not_or] at vm
    exact full v vm.1 vm.2
  have rc : R.card=16 := by rw [show R=Cᶜ from rfl,card_compl,order,six]
  have highR (v) (vm : v∈R) : G.degree v=8 := high v (fun h => mem_compl.mp vm (sub h))
  let d := fun v => (mask G C v).card
  have deg (v) : G.degree v=d v+(mask G R v).card := by
    change G.degree v=(mask G C v).card+(mask G R v).card
    rw [←mask_add G v C R disjoint_compl_right,show C∪R=univ from union_compl C]; simp [mask]
  have par (v) : ∃ n,G.degree v=d v+2*n := by
    obtain ⟨n,h⟩ := even v
    have eq : mask G R v=N G v\C := by ext w; simp [mask,R,N]
    exact ⟨n,(deg v).trans (congrArg (d v+·) ((congrArg card eq).trans h))⟩
  have alpha := (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad).le
  have meet (v) (vm : v∈U) : 1≤(mask G L v).card := by
    obtain ⟨vc,vl⟩ := mem_sdiff.mp vm
    rcases hits_low G sat.prop order cap alpha a b v full (high v vl) vc with m|m
    · exact card_pos.mpr ⟨a,mem_inter.mpr ⟨m,mem_insert_self _ _⟩⟩
    · exact card_pos.mpr ⟨b,mem_inter.mpr ⟨m,mem_insert_of_mem (mem_singleton_self _)⟩⟩
  have two (v) (vm : v∈U) : 2≤d v := by
    have pos := (meet v vm).trans (card_le_card (show mask G L v⊆mask G C v from fun _ m => mem_inter.mpr ⟨(mem_inter.mp m).1,sub (mem_inter.mp m).2⟩))
    change 1≤d v at pos
    obtain ⟨n,h⟩ := par v; rw [high v (mem_sdiff.mp vm).2] at h; omega
  have hiVol := sum_le_sum two
  have bridges := sum_le_sum meet
  simp only [sum_const,Nat.nsmul_eq_mul,uc] at hiVol bridges
  rw [internal_sum G U L] at bridges
  have loVol := sum_le_sum (s:=L) (fun v _ => card_le_card
    (show mask G U v⊆mask G C v from fun _ m => mem_inter.mpr ⟨(mem_inter.mp m).1,(mem_sdiff.mp (mem_inter.mp m).2).1⟩))
  change (∑ v∈L,(mask G U v).card)≤∑ v∈L,d v at loVol
  have core := sum_sdiff sub (f:=d)
  change (∑ v∈U,d v)+(∑ v∈L,d v)=∑ v∈C,d v at core
  have degR := sum_congr (s₁:=R) rfl (fun v _ => deg v)
  rw [sum_congr rfl highR,sum_const,Nat.nsmul_eq_mul,rc,sum_add_distrib] at degR
  obtain ⟨D,_,ep,_⟩ := OneTriple85.pair_representatives G R pairs
  have total := volume_union G C R disjoint_compl_right
  rw [show C∪R=univ from union_compl _,sum_congr rfl (fun v _ => show (mask G univ v).card=G.degree v by simp [mask]),
    G.sum_degrees_eq_twice_card_edges,mass] at total
  change 2*85=(∑ v∈C,d v)+(∑ v∈R,(mask G R v).card)+2*(∑ v∈R,d v) at total
  have rv := FiveHighParts.induced_volume G R
  change (∑ v∈R,(mask G R v).card)=2*(G.induce (R : Set V)).edgeFinset.card at rv
  have cv := FiveHighParts.induced_volume G C
  change (∑ v∈C,d v)=2*(G.induce (C : Set V)).edgeFinset.card at cv
  have tr : (G.induce (C : Set V)).CliqueFree (2+1) := (G.cliqueFree_induce_iff _ _).mpr sat.prop.cliqueFreeOn
  have mantel := tr.card_edgeFinset_le
  have nC : Fintype.card (C : Set V)=6 := (Fintype.card_coe C).trans six
  simp only [nC] at mantel
  change (G.induce (C : Set V)).edgeFinset.card≤9 at mantel
  have eighteen : (∑ v∈C,d v)=18 := by omega
  obtain ⟨v,vm⟩ := card_pos.mp (show 0<U.card by omega)
  have three := six_square_degree G sat.prop C six eighteen v (mem_sdiff.mp vm).1
  change d v=3 at three
  obtain ⟨n,h⟩ := par v
  rw [high v (mem_sdiff.mp vm).2,three] at h; omega

#print axioms seven_singletons_85

private theorem exchange_capacity (P : Finset V) (p q : V) (dq : G.degree q=5)
    (roots : ∀ x∈P,x∈S G ∧ p∈N G x ∧ q∉N G x)
    (pairs : ∀ x∈P,2≤(univ.filter fun v => N G v=insert q ((N G x).erase p)).card) :
    P.card≤2 := by
  classical
  let T (x : V) := univ.filter fun v => N G v=insert q ((N G x).erase p)
  have dis : (↑P : Set V).PairwiseDisjoint T := by
    intro x hx y hy ne
    apply Finset.disjoint_left.mpr
    intro v vx vy
    have eq := (mem_filter.mp vx).2.symm.trans (mem_filter.mp vy).2
    change insert q ((N G x).erase p)=insert q ((N G y).erase p) at eq
    have back := congrArg (fun A : Finset V => insert p (A.erase q)) eq
    have restore (u) (hu : u∈P) : (insert q ((N G u).erase p)).erase q=(N G u).erase p :=
      erase_insert (fun h => (roots u hu).2.2 (mem_of_mem_erase h))
    simp only [restore x hx,restore y hy,insert_erase (roots x hx).2.1,insert_erase (roots y hy).2.1] at back
    exact ne ((mem_filter.mp (roots y hy).1).2 x back)
  have sub : P.biUnion T⊆N G q := by
    intro v m
    obtain ⟨x,_,vx⟩ := mem_biUnion.mp m
    exact symN G ((mem_filter.mp vx).2.symm ▸ mem_insert_self _ _)
  have count := card_le_card sub
  rw [card_biUnion dis,G.card_neighborFinset_eq_degree,dq] at count
  have two := sum_le_sum pairs
  change (∑ _∈P,2)≤∑ x∈P,(T x).card at two
  rw [sum_const,Nat.nsmul_eq_mul] at two; omega

/-- A singleton root meeting exactly one five admits an exchange with a
degree-eight vertex. The new row occurs at least twice. -/
theorem full_exchange_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (types : 14≤(univ.image (fun v => G.neighborFinset v)).card) (a b : V) (ne : a≠b)
    (da : G.degree a=5) (db : G.degree b=5) (full : ∀ v,v≠a → v≠b → G.degree v=8)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    ∃ p q x z,((p=a ∧ q=b) ∨ (p=b ∧ q=a)) ∧ G.degree x=8 ∧
      (∀ y,G.neighborFinset y=G.neighborFinset x → y=x) ∧
      p∈G.neighborFinset x ∧ q∉G.neighborFinset x ∧ G.degree z=8 ∧
      G.Adj p z ∧ G.neighborFinset z∩G.neighborFinset x={p} ∧
      2≤(univ.filter fun v => G.neighborFinset v=insert z ((G.neighborFinset x).erase p)).card := by
  classical
  by_contra no
  let U := S G\{a,b}
  have seven := seven_singletons_85 G sat order mass cap types a b ne da db full bad
  obtain ⟨diff,as',bs'⟩ := low_singletons G sat.prop order mass cap types a b da db full bad
  have uc : 5≤U.card := by
    change 7≤(S G).card at seven
    rw [show U=S G\{a,b} from rfl,card_sdiff_of_subset (insert_subset as' (singleton_subset_iff.mpr bs')),card_pair ne]
    omega
  have high (x) (xm : x∈U) : G.degree x=8 := by
    have h := (mem_sdiff.mp xm).2
    simp only [mem_insert,mem_singleton,not_or] at h
    exact full x h.1 h.2
  have alpha := (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad).le
  have hit (x) (xm : x∈U) := hits_low G sat.prop order cap alpha a b x full (high x xm) (mem_sdiff.mp xm).1
  have exch (p q x : V) (labels : (p=a ∧ q=b) ∨ (p=b ∧ q=a)) (xm : x∈U)
      (px : p∈N G x) (qx : q∉N G x) : G.Adj p q ∧
      2≤(univ.filter fun v => N G v=insert q ((N G x).erase p)).card := by
    have rest (v) (vp : v≠p) (vq : v≠q) : G.degree v=8 := by
      rcases labels with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact full v vp vq
      · exact full v vq vp
    have one (y) (ym : y∈(N G x).erase p) := rest y (ne_of_mem_erase ym) (fun e => qx (e ▸ mem_of_mem_erase ym))
    have uniq := (mem_filter.mp (mem_sdiff.mp xm).1).2
    obtain ⟨z,pz,common,_,pair⟩ := Deficit85.exchange_obstruction_85 G sat order mass cap (high x xm) px one uniq bad
    by_cases eq : z=q
    · subst z; exact ⟨pz,pair⟩
    exact False.elim (no ⟨p,q,x,z,labels,high x xm,uniq,px,qx,rest z pz.ne.symm eq,pz,common,pair⟩)
  have ab : G.Adj a b := by
    by_contra miss
    have all : ∀ x∈U,a∈N G x ∧ b∈N G x := by
      intro x xm
      by_cases ax : a∈N G x <;> by_cases bx : b∈N G x
      · exact ⟨ax,bx⟩
      · exact False.elim (miss (exch a b x (.inl ⟨rfl,rfl⟩) xm ax bx).1)
      · exact False.elim (miss (exch b a x (.inr ⟨rfl,rfl⟩) xm bx ax).1.symm)
      · exact False.elim ((hit x xm).elim ax bx)
    have left : U⊆N G a := fun x xm => symN G (all x xm).1
    have right : U⊆N G b := fun x xm => symN G (all x xm).2
    have eqL := eq_of_subset_of_card_le left ((G.card_neighborFinset_eq_degree a).trans da ▸ uc)
    have eqR := eq_of_subset_of_card_le right ((G.card_neighborFinset_eq_degree b).trans db ▸ uc)
    exact diff (eqL.symm.trans eqR)
  have small (p q) (labels : (p=a ∧ q=b) ∨ (p=b ∧ q=a)) (pq : G.Adj p q) (dq : G.degree q=5) :
      (U∩N G p).card≤2 := by
    have info (x) (m : x∈U∩N G p) : x∈S G ∧ p∈N G x ∧ q∉N G x := by
      obtain ⟨xm,xp⟩ := mem_inter.mp m
      have px := symN G xp
      exact ⟨(mem_sdiff.mp xm).1,px,fun qx => neighbor_independent G sat.prop x p q px qx pq⟩
    exact exchange_capacity G _ p q dq info fun x m =>
      (exch p q x labels (mem_inter.mp m).1 (info x m).2.1 (info x m).2.2).2
  have cover : U⊆(U∩N G a)∪(U∩N G b) := by
    intro x xm
    exact (hit x xm).elim (fun h => mem_union_left _ (mem_inter.mpr ⟨xm,symN G h⟩))
      (fun h => mem_union_right _ (mem_inter.mpr ⟨xm,symN G h⟩))
  have count := (card_le_card cover).trans (card_union_le _ _)
  have h := small a b (.inl ⟨rfl,rfl⟩) ab db
  have k := small b a (.inr ⟨rfl,rfl⟩) ab.symm da
  omega

#print axioms full_exchange_85

/-- With degrees 5,5,8,...,8 there is a cut losing at most eighteen edges. -/
theorem eighteen_edge_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (types : 14≤(univ.image (fun v => G.neighborFinset v)).card) (a b : V) (ne : a≠b)
    (da : G.degree a=5) (db : G.degree b=5) (full : ∀ v,v≠a → v≠b → G.degree v=8) :
    ∃ c : V → Bool,lossOn G univ c≤36 := by
  classical
  by_cases good : ∃ c : V → Bool,lossOn G univ c≤34
  · obtain ⟨c,h⟩ := good; exact ⟨c,by omega⟩
  obtain ⟨p,q,x,z,labs,dx,_,px,qx,dz,pz,common,_⟩ :=
    full_exchange_85 G sat order mass cap types a b ne da db full good
  let A := N G x
  have dp : G.degree p=5 := by rcases labs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption
  have clean (v) (m : v∈A.erase p) : G.degree v=8 := by
    have vp := ne_of_mem_erase m
    have vq : v≠q := fun e => qx (e ▸ mem_of_mem_erase m)
    rcases labs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact full v vp vq
    · exact full v vq vp
  have seven : (A.erase p).card=7 := by
    rw [card_erase_of_mem px,show A.card=8 from (G.card_neighborFinset_eq_degree _).trans dx]
  have weight := sum_erase_add A (fun v => G.degree v) px
  rw [sum_congr rfl clean,sum_const,Nat.nsmul_eq_mul,seven,dp] at weight
  have ind : Independent G A := fun v vm w wm => neighbor_independent G sat.prop x v w vm wm
  have za : z∉A := fun m => ind p px z m pz
  have iz : Independent G {z} := fun v vm w wm => by
    rw [mem_singleton.mp vm,mem_singleton.mp wm]; exact G.loopless.irrefl _
  have cut := transfer G A {z} (Finset.disjoint_left.mpr fun _ h k => za (mem_singleton.mp k ▸ h)) ind iz
  have one : (mask G A z).card=1 := by change (N G z∩N G x).card=1; rw [common,card_singleton]
  rw [sum_singleton,sum_singleton,one,mass,dz,←weight] at cut
  exact ⟨fun v => decide (v∈A∪{z}),by omega⟩

#print axioms eighteen_edge_cut_85
end Erdos23AdjacentNine.TwoFives85
