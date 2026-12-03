import LowExchange85

/-! Counting the repeated rows forced by single contacts with the degree
five, six and seven vertices. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.PathLow85
open private N S sameSize symN clean_repeats singleton_profile from Deficit85
open private mask Independent neighbor_independent mask_add internal_sum insert_independent_vertex FiveHighParts.induced_volume from AdjacentNine
open private edge edge_sum from FourSevens85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Distinct singleton roots exchanging their sole deficient neighbour have
distinct replacement rows, even if they initially met different neighbours. -/
theorem exchange_rows_injective (tri : G.CliqueFree 3) (alpha : G.indepNum≤8)
    (L : Finset V) (x y p q z w : V)
    (dx : G.degree x=8) (unique : ∀ v,G.neighborFinset v=G.neighborFinset x → v=x)
    (origX : G.neighborFinset x∩L={p}) (origY : G.neighborFinset y∩L={q})
    (zl : z∈L) (wl : w∈L) (pz : G.Adj p z) (qw : G.Adj q w)
    (eq : insert z ((G.neighborFinset x).erase p)=insert w ((G.neighborFinset y).erase q)) : x=y := by
  classical
  let A := (N G x).erase p
  let B := (N G y).erase q
  have px : p∈N G x := (mem_inter.mp (origX.symm ▸ mem_singleton_self p)).1
  have qy : q∈N G y := (mem_inter.mp (origY.symm ▸ mem_singleton_self q)).1
  have ql : q∈L := (mem_inter.mp (origY.symm ▸ mem_singleton_self q)).2
  have disX (i) (im : i∈A) : i∉L := fun m =>
    (ne_of_mem_erase im) (mem_singleton.mp (origX ▸ mem_inter.mpr ⟨mem_of_mem_erase im,m⟩))
  have disY (i) (im : i∈B) : i∉L := fun m =>
    (ne_of_mem_erase im) (mem_singleton.mp (origY ▸ mem_inter.mpr ⟨mem_of_mem_erase im,m⟩))
  change insert z A=insert w B at eq
  have zw : z=w := (mem_insert.mp (eq ▸ mem_insert_self z A)).resolve_right (fun h => disY z h zl)
  subst w
  have ab := congrArg (fun T : Finset V => T.erase z) eq
  simp only [erase_insert (fun m => disX z m zl),erase_insert (fun m => disY z m wl)] at ab
  have pq : p=q := by
    by_contra ne
    have sep : ¬G.Adj q p := neighbor_independent G tri z q p ((G.mem_neighborFinset _ _).mpr qw.symm)
      ((G.mem_neighborFinset _ _).mpr pz.symm)
    have extra : ∀ i∈N G x,¬G.Adj q i := by
      intro i im
      by_cases ip : i=p
      · simpa [ip] using sep
      have ia : i∈A := mem_erase.mpr ⟨ip,im⟩
      exact neighbor_independent G tri y q i qy (mem_of_mem_erase (show i∈B from ab ▸ ia))
    have indep := insert_independent_vertex G (N G x) (fun i im j jm => neighbor_independent G tri x i j im jm) q extra
    have h : G.IsIndepSet (↑(insert q (N G x)) : Set V) := fun _ a _ b _ => indep _ a _ b
    have bound := h.card_le_indepNum.trans alpha
    have off : q∉N G x := fun m => ne (mem_singleton.mp (origX ▸ mem_inter.mpr ⟨m,ql⟩)).symm
    rw [card_insert_of_notMem off,G.card_neighborFinset_eq_degree,dx] at bound; omega
  subst q
  exact (unique y ((insert_erase qy).symm.trans ((congrArg (insert p) ab.symm).trans (insert_erase px)))).symm

#print axioms exchange_rows_injective

/-- Four disjoint groups of three have the same neighbours within F as their
four representatives. If F has nineteen vertices of degrees seven or eight
within F, and each representative has degree seven there, no vertex can see
three representatives in a triangle-free graph. -/
theorem four_triples_neighbour_bound (tri : G.CliqueFree 3)
    (F U : Finset V) (P : V → Finset V) (fc : F.card=19) (uc : U.card=4) (uf : U⊆F)
    (sub : ∀ x∈U,P x⊆F) (sizes : ∀ x∈U,(P x).card=3)
    (dis : (↑U : Set V).PairwiseDisjoint P)
    (equal : ∀ x∈U,∀ v∈P x,∀ y∈F,(G.Adj y v ↔ G.Adj y x))
    (degrees : ∀ y∈F,7≤(G.neighborFinset y∩F).card ∧ (G.neighborFinset y∩F).card≤8)
    (rootdeg : ∀ x∈U,(G.neighborFinset x∩F).card=7) (c : V) :
    (G.neighborFinset c∩U).card≤2 := by
  classical
  let D := U.biUnion P
  let J := F\D
  have df : D⊆F := fun _ m => by obtain ⟨x,xm,vm⟩ := mem_biUnion.mp m; exact sub x xm vm
  have dc : D.card=12 := by
    rw [show D.card=_ from card_biUnion dis,sum_congr rfl sizes,sum_const,Nat.nsmul_eq_mul,uc]
  have jc : J.card=7 := by rw [show J.card=_ from card_sdiff_of_subset df,fc,dc]
  have degree (y) (yf : y∈F) : (mask G D y).card=3*(mask G U y).card := by
    have eq : mask G D y=(mask G U y).biUnion P := by
      ext v; constructor
      · intro m
        obtain ⟨yv,vd⟩ := mem_inter.mp m
        obtain ⟨x,xm,vx⟩ := mem_biUnion.mp vd
        have yx := (equal x xm v vx y yf).mp ((G.mem_neighborFinset _ _).mp yv)
        exact mem_biUnion.mpr ⟨x,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr yx,xm⟩,vx⟩
      · intro m
        obtain ⟨x,xm,vx⟩ := mem_biUnion.mp m
        obtain ⟨yx,xu⟩ := mem_inter.mp xm
        exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((equal x xu v vx y yf).mpr ((G.mem_neighborFinset _ _).mp yx)),
          mem_biUnion.mpr ⟨x,xu,vx⟩⟩
    have d : (↑(mask G U y) : Set V).PairwiseDisjoint P :=
      fun i im j jm => dis (mem_inter.mp im).2 (mem_inter.mp jm).2
    rw [eq,card_biUnion d,sum_congr (s₁:=mask G U y) rfl (fun x h => sizes x (mem_inter.mp h).2),sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]
  have split (y) : (mask G J y).card+(mask G D y).card=(mask G F y).card := by
    rw [←mask_add G y J D (show Disjoint J D from sdiff_disjoint),show J∪D=F from sdiff_union_of_subset df]
  have atMost (y) (yf : y∈F) : (mask G U y).card≤2 := by
    have := degree y yf; have := split y; have h : (mask G F y).card≤8 := (degrees y yf).2; omega
  have noniso (x) (xm : x∈U) : (mask G U x).Nonempty := by
    by_contra empty
    have zero := Finset.not_nonempty_iff_eq_empty.mp empty
    have h := degree x (uf xm); rw [zero,card_empty,mul_zero] at h
    have s := split x
    have n : (mask G F x).card=7 := rootdeg x xm
    have jrow : mask G J x=J := eq_of_subset_of_card_le inter_subset_right (by omega)
    obtain ⟨y,ym⟩ := card_pos.mp (show 0<J.card by omega)
    have yf : y∈F := (mem_sdiff.mp ym).1
    have nj : mask G J y=∅ := by
      apply eq_empty_iff_forall_notMem.mpr; intro v m
      have memN (w) (wm : w∈J) : w∈N G x := (mem_inter.mp (jrow.symm ▸ wm)).1
      exact neighbor_independent G tri x y v (memN y ym) (memN v (mem_inter.mp m).2) ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)
    have b := split y
    rw [nj,card_empty,zero_add,degree y yf] at b
    have lo : 7≤(mask G F y).card := (degrees y yf).1
    have hi : (mask G F y).card≤8 := (degrees y yf).2
    omega
  let Y := mask G U c
  have ys : Y⊆U := inter_subset_right
  change Y.card≤2
  by_contra! many
  have outside (x) (xm : x∈Y) : ∃ w∈U\Y,G.Adj x w := by
    obtain ⟨w,wx⟩ := noniso x (ys xm)
    obtain ⟨wx,wu⟩ := mem_inter.mp wx
    have a := (G.mem_neighborFinset _ _).mp wx
    exact ⟨w,mem_sdiff.mpr ⟨wu,fun wy => neighbor_independent G tri c x w (mem_inter.mp xm).1 (mem_inter.mp wy).1 a⟩,a⟩
  obtain ⟨x,xm⟩ := card_pos.mp (show 0<Y.card by omega)
  obtain ⟨w,wm,_⟩ := outside x xm
  have n := card_sdiff_of_subset ys
  have one : (U\Y).card=1 := by have := card_pos.mpr ⟨w,wm⟩; omega
  obtain ⟨a,ea⟩ := card_eq_one.mp one
  have aU : a∈U := (mem_sdiff.mp (ea.symm ▸ mem_singleton_self a)).1
  have incl : Y⊆mask G U a := by
    intro i im; obtain ⟨b,bm,ib⟩ := outside i im
    have be := mem_singleton.mp (ea ▸ bm); subst b
    exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ib.symm,ys im⟩
  have := card_le_card incl; have := atMost a (uf aU); omega

#print axioms four_triples_neighbour_bound

private theorem path_volume (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (types : 14≤(univ.image (fun v => G.neighborFinset v)).card) (u v t : V)
    (du : G.degree u=5) (dv : G.degree v=6) (dt : G.degree t=7)
    (full : ∀ x,x≠u → x≠v → x≠t → G.degree x=8)
    (single : ∀ x,G.degree x=8 → (∀ y,N G y=N G x → y=x) → (mask G {u,v,t} x).card≤1)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let L : Finset V := {u,v,t}
    (∑ x∈L,(mask G L x).card)=4 ∧ (∑ x∈Lᶜ,(mask G L x).card)=14 := by
  classical
  intro L
  have uv : u≠v := by rintro rfl; omega
  have ut : u≠t := by rintro rfl; omega
  have vt : v≠t := by rintro rfl; omega
  have isolate (a b c : V) (per : ({a,b,c} : Finset V)=L)
      (prof : (G.degree a=5 ∧ G.degree b=6 ∧ G.degree c=7) ∨ (G.degree a=5 ∧ G.degree b=7 ∧ G.degree c=6) ∨
          (G.degree a=6 ∧ G.degree b=7 ∧ G.degree c=5)) (ac : ¬G.Adj a c) (bc : ¬G.Adj b c) : False := by
    have high (x) (xa : x≠a) (xb : x≠b) (xc : x≠c) : G.degree x=8 := by
      have off : x∉L := per ▸ (by simp [xa,xb,xc] : x∉({a,b,c}:Finset V))
      simp only [L,mem_insert,mem_singleton,not_or] at off; exact full x off.1 off.2.1 off.2.2
    obtain ⟨x,dx,un,h⟩ := LowExchange85.isolated_low_double_contact_85 G sat order mass cap types a b c prof high ac bc bad
    rw [per] at h
    have := single x dx un
    exact (Nat.not_succ_le_self 1) (h.trans this)
  have notU := isolate v t u (by ext; simp [L]; tauto) (Or.inr (Or.inr ⟨dv,dt,du⟩))
  have notV := isolate u t v (by ext; simp [L]; tauto) (Or.inr (Or.inl ⟨du,dt,dv⟩))
  have notT := isolate u v t rfl (Or.inl ⟨du,dv,dt⟩)
  have val : (∑ x∈L,(mask G L x).card)=4 := by
    simp_rw [←edge_sum G L]
    change (∑ x∈L,∑ y∈L,if G.Adj y x then (1:ℕ) else 0)=4
    simp only [L,sum_insert (show u∉({v,t}:Finset V) by simp [uv,ut]),sum_pair vt]
    by_cases a : G.Adj u v <;> by_cases b : G.Adj u t <;> by_cases c : G.Adj v t
    all_goals first
      | exact (neighbor_independent G sat.prop u v t ((G.mem_neighborFinset _ _).mpr a) ((G.mem_neighborFinset _ _).mpr b) c).elim
      | exact (notT b c).elim
      | exact (notV a (fun h => c h.symm)).elim
      | exact (notU (fun h => a h.symm) (fun h => b h.symm)).elim
      | simp [a,b,c,G.adj_comm v u,G.adj_comm t u,G.adj_comm t v]
  have part (x) : (mask G L x).card+(mask G Lᶜ x).card=G.degree x := by
    rw [←mask_add G x L Lᶜ disjoint_compl_right,union_compl]; simp [mask]
  have total := sum_congr (s₁:=L) rfl (fun x _ => part x)
  rw [sum_add_distrib,val,internal_sum G L Lᶜ] at total
  have sumL : (∑ x∈L,G.degree x)=18 := by simp [L,uv,ut,vt,du,dv,dt]
  exact ⟨val,by omega⟩

/-- Every obstruction in the (5,6,7) profile has a full singleton seeing
at least two of the three deficient vertices. -/
theorem double_contact_567_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (types : 14≤(univ.image (fun v => G.neighborFinset v)).card) (u v t : V)
    (du : G.degree u=5) (dv : G.degree v=6) (dt : G.degree t=7)
    (full : ∀ x,x≠u → x≠v → x≠t → G.degree x=8)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    ∃ x,G.degree x=8 ∧ (∀ y,G.neighborFinset y=G.neighborFinset x → y=x) ∧
      2≤(G.neighborFinset x∩{u,v,t}).card := by
  classical
  by_contra no
  have single (x) (dx : G.degree x=8) (un : ∀ y,N G y=N G x → y=x) :
      (mask G {u,v,t} x).card≤1 := by
    by_contra! h; exact no ⟨x,dx,un,h⟩
  let L : Finset V := {u,v,t}
  let U := S G\L
  have uv : u≠v := by rintro rfl; omega
  have une : u≠t := by rintro rfl; omega
  have vne : v≠t := by rintro rfl; omega
  have lc : L.card=3 := by simp [L,uv,une,vne]
  have lo (x) (xm : x∈L) : 5≤G.degree x ∧ G.degree x<8 := by
    simp only [L,mem_insert,mem_singleton] at xm; rcases xm with rfl|rfl|rfl <;> omega
  have high (x) (h : x∉L) : G.degree x=8 := by
    simp only [L,mem_insert,mem_singleton,not_or] at h
    exact full x h.1 h.2.1 h.2.2
  have lone : L⊆S G := by
    intro x xm
    apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩; intro y eq
    have d := sameSize G eq
    by_cases ym : y∈L
    · simp only [L,mem_insert,mem_singleton] at xm ym
      rcases xm with rfl|rfl|rfl <;> rcases ym with rfl|rfl|rfl <;> first | rfl | omega
    · have := high y ym; have := (lo x xm).2; omega
  have sc : U.card+3=(S G).card := by
    rw [show U.card=_ from card_sdiff_of_subset lone,←lc]; have := card_le_card lone; omega
  have ux (x) (xm : x∈U) := high x (mem_sdiff.mp xm).2
  have uniq (x) (xm : x∈U) : ∀ y,N G y=N G x → y=x := (mem_filter.mp (mem_sdiff.mp xm).1).2
  have alpha := (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad).le
  have contact (x) (xm : x∈U) : (mask G L x).card=1 := by
    have upper : (mask G L x).card≤1 := single x (ux x xm) (uniq x xm)
    have lower : (mask G L x).Nonempty := by
      by_contra empty
      exact clean_repeats G sat.prop order cap alpha x (ux x xm)
        (fun y h => high y (fun m => empty ⟨y,mem_inter.mpr ⟨h,m⟩⟩)) (mem_sdiff.mp xm).1
    have := card_pos.mpr lower; omega
  obtain ⟨six,paired⟩ := singleton_profile G order types
  have four : 4≤U.card := by
    by_contra! few
    have uc : U.card=3 := by omega
    have par := (paired (by omega)).2
    let f (x : V) := (N G x\S G).card/2
    have point (x) (xm : x∈U) : 2*f x+(mask G U x).card=7 := by
      have eq := mask_add G x U L (show Disjoint U L from sdiff_disjoint)
      rw [show U∪L=S G from sdiff_union_of_subset lone,contact x xm] at eq
      have part := card_sdiff_add_card_inter (N G x) (S G)
      rw [G.card_neighborFinset_eq_degree,ux x xm] at part
      change (N G x\S G).card+(mask G (S G) x).card=8 at part
      have := par x; dsimp only [f]; omega
    have total := sum_congr (s₁:=U) rfl point
    rw [sum_add_distrib,←mul_sum,sum_const,Nat.nsmul_eq_mul,uc] at total
    have parity := FiveHighParts.induced_volume G U
    change (∑ x∈U,(mask G U x).card)=2*_ at parity
    omega
  have assigned (x : V) : ∃ p z, x∈U →
      mask G L x={p} ∧ z∈L ∧ G.Adj p z ∧
        2≤(univ.filter fun y => N G y=insert z ((N G x).erase p)).card := by
    by_cases xm : x∈U
    · obtain ⟨p,row⟩ := card_eq_one.mp (contact x xm)
      have ⟨px,pl⟩ := mem_inter.mp (show p∈mask G L x from row.symm ▸ mem_singleton_self p)
      have clean (y) (ym : y∈(N G x).erase p) := high y (fun yl =>
        (ne_of_mem_erase ym) (mem_singleton.mp (row ▸ (show y∈mask G L x from mem_inter.mpr ⟨mem_of_mem_erase ym,yl⟩))))
      obtain ⟨z,dz,adj,_,_,pair⟩ := LowExchange85.deficient_replacement_85 G sat order mass cap x p (ux x xm)
        (lo p pl).1 px clean (uniq x xm) bad
      exact ⟨p,z,fun _ => ⟨row,by by_contra off; have := high z off; omega,adj,pair⟩⟩
    · exact ⟨u,u,fun h => (xm h).elim⟩
  choose p z chosen using assigned
  let row (x : V) := insert (z x) ((N G x).erase (p x))
  let T (x : V) := univ.filter fun w => N G w=row x
  let B := U.biUnion T
  have counts (x) (xm : x∈U) : 2≤(T x).card := (chosen x xm).2.2.2
  have dis : (↑U : Set V).PairwiseDisjoint T := by
    intro x xm y ym ne
    apply Finset.disjoint_left.mpr
    intro w wx wy
    have rx := chosen x xm; have ry := chosen y ym
    exact ne (exchange_rows_injective G sat.prop alpha L x y (p x) (p y) (z x) (z y) (ux x xm) (uniq x xm)
      rx.1 ry.1 rx.2.1 ry.2.1 rx.2.2.1 ry.2.2.1 ((mem_filter.mp wx).2.symm.trans (mem_filter.mp wy).2))
  have bsize : 2*U.card≤B.card := by
    have m := sum_le_sum counts
    rw [sum_const,Nat.nsmul_eq_mul,←card_biUnion dis] at m; simpa [B,Nat.mul_comm] using m
  have bsingle (w) (wm : w∈B) : w∉S G := by
    obtain ⟨x,xm,wx⟩ := mem_biUnion.mp wm
    intro ws
    have sub : T x⊆{w} := fun y ym => mem_singleton.mpr ((mem_filter.mp ws).2 y
      ((mem_filter.mp ym).2.trans (mem_filter.mp wx).2.symm))
    have n := card_le_card sub; rw [card_singleton] at n
    have := counts x xm; omega
  have bcontact (w) (wm : w∈B) : (mask G L w).card=1 := by
    obtain ⟨x,xm,wx⟩ := mem_biUnion.mp wm
    have ⟨orig,zl,_,_⟩ := chosen x xm
    have eq : N G w=row x := (mem_filter.mp wx).2
    have inter : mask G L w={z x} := by
      ext i; constructor
      · intro im
        obtain ⟨iw,il⟩ := mem_inter.mp im
        rw [show G.neighborFinset w=row x from eq] at iw
        rcases mem_insert.mp iw with e|m
        · exact mem_singleton.mpr e
        have a : i∈mask G L x := mem_inter.mpr ⟨mem_of_mem_erase m,il⟩
        exact ((ne_of_mem_erase m) (mem_singleton.mp (orig ▸ a))).elim
      · intro im
        obtain rfl := mem_singleton.mp im
        exact mem_inter.mpr ⟨show z x∈N G w from eq.symm ▸ mem_insert_self _ _,zl⟩
    rw [inter,card_singleton]
  let D := U∪B
  let R := Lᶜ\D
  have ub : Disjoint U B := Finset.disjoint_left.mpr fun w wu wb => bsingle w wb (mem_sdiff.mp wu).1
  have sub : D⊆Lᶜ := by
    intro w wm
    rcases mem_union.mp wm with wu|wb
    · exact mem_compl.mpr (mem_sdiff.mp wu).2
    · exact mem_compl.mpr fun wl => bsingle w wb (lone wl)
  have dc : D.card=U.card+B.card := card_union_of_disjoint ub
  have one (w) (wm : w∈D) : (mask G L w).card=1 := (mem_union.mp wm).elim (contact w) (bcontact w)
  have sumD : (∑ w∈D,(mask G L w).card)=D.card := by
    rw [sum_congr rfl one,sum_const,Nat.nsmul_eq_mul,mul_one]
  obtain ⟨internal,tot⟩ := path_volume G sat order mass cap types u v t du dv dt full single bad
  change (∑ w∈Lᶜ,(mask G L w).card)=14 at tot
  have balance := sum_union (f:=fun w => (mask G L w).card) (show Disjoint R D from sdiff_disjoint)
  rw [show R∪D=Lᶜ from sdiff_union_of_subset sub,tot,sumD] at balance
  have uc : U.card=4 := by omega
  have resid : (∑ w∈R,(mask G L w).card)≤2 := by omega
  have bounded (x) (xl : x∈Lᶜ) : (mask G L x).card≤1 := by
    by_contra! h
    have xs : x∉S G := fun m => Nat.not_lt_of_ge (single x (high x (mem_compl.mp xl)) (mem_filter.mp m).2) h
    obtain ⟨y,eq,ne⟩ : ∃ y,N G y=N G x ∧ y≠x := by
      by_contra! uniq; exact xs (mem_filter.mpr ⟨mem_univ _,uniq⟩)
    have ly : y∈Lᶜ := by
      apply mem_compl.mpr; intro yl
      exact ne ((mem_filter.mp (lone yl)).2 x eq.symm).symm
    have same : mask G L y=mask G L x := congrArg (fun r : Finset V => r∩L) eq
    have xr : x∈R := mem_sdiff.mpr ⟨xl,fun m => by rw [one x m] at h; omega⟩
    have yr : y∈R := mem_sdiff.mpr ⟨ly,fun m => by have k := one y m; rw [same] at k; omega⟩
    have lower := sum_le_sum_of_subset_of_nonneg (f:=fun w => (mask G L w).card)
      (insert_subset yr (singleton_subset_iff.mpr xr)) (fun _ _ _ => Nat.zero_le _)
    rw [sum_pair ne,same] at lower; omega
  have select (x : V) : ∃ A : Finset V,x∈U → A⊆T x ∧ A.card=2 := by
    by_cases xm : x∈U
    · obtain ⟨A,atw,ac⟩ := exists_subset_card_eq (counts x xm)
      exact ⟨A,fun _ => ⟨atw,ac⟩⟩
    · exact ⟨∅,fun h => (xm h).elim⟩
  choose A hA using select
  let P (x : V) := insert x (A x)
  have inB {x w : V} (xm : x∈U) (wm : w∈A x) : w∈B := mem_biUnion.mpr ⟨x,xm,(hA x xm).1 wm⟩
  have inS {x : V} (xm : x∈U) : x∈S G := (mem_sdiff.mp xm).1
  have uf : U⊆Lᶜ := fun _ m => mem_compl.mpr (mem_sdiff.mp m).2
  have pf (x) (xm : x∈U) : P x⊆Lᶜ := insert_subset (uf xm) (fun _ m => sub (mem_union_right _ (inB xm m)))
  have sizes (x) (xm : x∈U) : (P x).card=3 := by
    rw [show P x=insert x (A x) from rfl,card_insert_of_notMem (fun m => bsingle x (inB xm m) (inS xm)),(hA x xm).2]
  have separate : (↑U : Set V).PairwiseDisjoint P := by
    intro x xm y ym ne; apply Finset.disjoint_left.mpr
    intro w wx wy
    rcases mem_insert.mp wx with rfl|a <;> rcases mem_insert.mp wy with e|b
    · exact ne e
    · exact bsingle _ (inB ym b) (inS xm)
    · subst w; exact bsingle _ (inB xm a) (inS ym)
    · exact Finset.disjoint_left.mp (dis xm ym ne) ((hA x xm).1 a) ((hA y ym).1 b)
  have orig (x) (xm : x∈U) : p x∈N G x ∧ p x∈L :=
    mem_inter.mp (show p x∈mask G L x from (chosen x xm).1.symm ▸ mem_singleton_self _)
  have equal (x) (xm : x∈U) (w) (wm : w∈P x) (y) (yf : y∈Lᶜ) : G.Adj y w ↔ G.Adj y x := by
    rcases mem_insert.mp wm with rfl|m
    · rfl
    have eq : N G w=row x := (mem_filter.mp ((hA x xm).1 m)).2
    have yp : y≠p x := fun e => mem_compl.mp yf (e ▸ (orig x xm).2)
    have yz : y≠z x := fun e => mem_compl.mp yf (e ▸ (chosen x xm).2.1)
    rw [G.adj_comm y w,G.adj_comm y x,←G.mem_neighborFinset,←G.mem_neighborFinset]
    change y∈N G w ↔ y∈N G x
    rw [eq]; simp [row,yp,yz]
  have partition (x) : (mask G L x).card+(mask G Lᶜ x).card=G.degree x := by
    rw [←mask_add G x L Lᶜ disjoint_compl_right,union_compl]; simp [mask]
  have degrees (x) (xm : x∈Lᶜ) : 7≤(mask G Lᶜ x).card ∧ (mask G Lᶜ x).card≤8 := by
    have := partition x; have := bounded x xm; have := high x (mem_compl.mp xm); omega
  have rootdeg (x) (xm : x∈U) : (mask G Lᶜ x).card=7 := by
    have := partition x; rw [ux x xm,contact x xm] at this; omega
  obtain ⟨c,cl,center⟩ : ∃ c∈L,2≤(mask G L c).card := by
    by_contra! h
    have sum := sum_le_sum (s:=L) (fun x m => Nat.le_of_lt_succ (h x m))
    change (∑ x∈L,(mask G L x).card)=4 at internal
    rw [internal,sum_const,Nat.nsmul_eq_mul,lc] at sum; omega
  have cdeg := (lo c cl).2
  have adjacent {a : V} (al : a∈L) (ac : a≠c) : G.Adj c a := by
    have incl : mask G L c⊆L.erase c := fun i m => mem_erase.mpr
      ⟨fun e => by subst i; exact G.loopless.irrefl c ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1),(mem_inter.mp m).2⟩
    have eq : mask G L c=L.erase c := eq_of_subset_of_card_le incl (by rw [card_erase_of_mem cl,lc]; exact center)
    exact (G.mem_neighborFinset _ _).mp (mem_inter.mp (show a∈mask G L c from eq.symm ▸ mem_erase.mpr ⟨ac,al⟩)).1
  let C := mask G U c
  let K := U\C
  have cc : C.card≤2 := four_triples_neighbour_bound G sat.prop Lᶜ U P (by rw [card_compl,order,lc]) uc uf pf sizes separate equal degrees rootdeg c
  have cs : C⊆U := inter_subset_right
  have ks : K⊆U := sdiff_subset
  have kc : K.card=4-C.card := (card_sdiff_of_subset cs).trans (by rw [uc])
  have target (x) (xm : x∈K) : z x=c := by
    have xu := ks xm
    have pc : p x≠c := by
      intro eq
      exact (mem_sdiff.mp xm).2 (mem_inter.mpr ⟨symN G (eq ▸ (orig x xu).1),xu⟩)
    by_contra zc
    have h := chosen x xu
    exact neighbor_independent G sat.prop c (p x) (z x) ((G.mem_neighborFinset _ _).mpr (adjacent (orig x xu).2 pc))
      ((G.mem_neighborFinset _ _).mpr (adjacent h.2.1 zc)) h.2.2.1
  have dar : (↑K : Set V).PairwiseDisjoint A := fun x xm y ym ne =>
    (dis (ks xm) (ks ym) ne).mono (hA x (ks xm)).1 (hA y (ks ym)).1
  let W := K.biUnion A
  have wc : W.card=2*K.card := by
    rw [show W.card=_ from card_biUnion dar,sum_congr (s₁:=K) rfl (fun x m => (hA x (ks m)).2),sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]
  have inc : W⊆mask G Lᶜ c := by
    intro w wm; obtain ⟨x,xm,wx⟩ := mem_biUnion.mp wm
    have eq : N G w=row x := (mem_filter.mp ((hA x (ks xm)).1 wx)).2
    have zw : z x∈N G w := eq.symm ▸ mem_insert_self _ _
    exact mem_inter.mpr ⟨symN G (target x xm ▸ zw),pf x (ks xm) (mem_insert_of_mem wx)⟩
  have cw : Disjoint C W := by
    apply Finset.disjoint_left.mpr; intro w cm wm
    obtain ⟨x,xm,wx⟩ := mem_biUnion.mp wm
    exact bsingle w (inB (ks xm) wx) (inS (cs cm))
  have lim := card_le_card (union_subset (show C⊆mask G Lᶜ c from
    fun _ m => mem_inter.mpr ⟨(mem_inter.mp m).1,uf (cs m)⟩) inc)
  rw [card_union_of_disjoint cw,wc] at lim
  have := partition c
  omega

#print axioms double_contact_567_85

end Erdos23AdjacentNine.PathLow85
