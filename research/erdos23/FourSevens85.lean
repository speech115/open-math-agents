import CoreLift85

/-! Adjacent degree-seven vertices in the degree-four branch at 85 edges. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FourSevens85
open Deficit85
open private N S F symN sameSize
  clean_repeats singleton_profile no_proper_containment fiberSum from Deficit85
open private neighbor_independent mask mask_add volume_union FiveHighParts.induced_volume from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem singles_in_four (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (types : 14≤(univ.image (fun v => G.neighborFinset v)).card) (l a b : V)
    (dl : G.degree l=4) (da : G.degree a=7) (db : G.degree b=7) (ab : G.Adj a b)
    (full : ∀ v,v≠l → v≠a → v≠b → G.degree v=8)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    S G=N G l∪{l,a,b} ∧ (∀ x∈N G l,G.degree x=8) := by
  classical
  let B := N G l
  let L : Finset V := {l,a,b}
  let U := S G\L
  have abn := ab.ne
  have la : l≠a := by intro h; subst a; omega
  have lb : l≠b := by intro h; subst b; omega
  have lc : L.card=3 := by simp [L,la,lb,abn]
  have bc : B.card=4 := (G.card_neighborFinset_eq_degree l).trans dl
  have lone (u : V) (um : u∈L) : u∈S G := by
    apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
    intro v eq
    have d := sameSize G eq
    by_cases vl : v=l
    · subst v; simp only [L,mem_insert,mem_singleton] at um; rcases um with rfl|rfl|rfl <;> first | rfl | omega
    by_cases va : v=a
    · subst v; simp only [L,mem_insert,mem_singleton] at um; rcases um with rfl|rfl|rfl
      · omega
      · rfl
      · have h : u∈N G a := (G.mem_neighborFinset _ _).mpr ab
        rw [eq] at h; exact False.elim (G.loopless.irrefl _ ((G.mem_neighborFinset _ _).mp h))
    by_cases vb : v=b
    · subst v; simp only [L,mem_insert,mem_singleton] at um; rcases um with rfl|rfl|rfl
      · omega
      · have h : u∈N G b := (G.mem_neighborFinset _ _).mpr ab.symm
        rw [eq] at h; exact False.elim (G.loopless.irrefl _ ((G.mem_neighborFinset _ _).mp h))
      · rfl
    have := full v vl va vb
    simp only [L,mem_insert,mem_singleton] at um; rcases um with rfl|rfl|rfl <;> omega
  have sc : U.card+3=(S G).card := by rw [show U.card=_ from card_sdiff_of_subset lone,←lc]; have := card_le_card lone; omega
  obtain ⟨six,even⟩ := singleton_profile G order types
  have eight (x) (xm : x∈U) : G.degree x=8 := by
    have off := (mem_sdiff.mp xm).2; simp only [L,mem_insert,mem_singleton,not_or] at off
    exact full x off.1 off.2.1 off.2.2
  have uniq (x) (xm : x∈U) : ∀ v,N G v=N G x → v=x := (mem_filter.mp (mem_sdiff.mp xm).1).2
  have alpha := (Nine85.independence_in_obstruction_85 G sat.prop order mass cap bad).le
  let outside := U\B
  have exchange (x) (xm : x∈outside) : ∃ p∈({a,b} : Finset V), p∈N G x ∧ p∈B ∧
      2≤(F G (insert l ((N G x).erase p))).card := by
    obtain ⟨xu,xb⟩ := mem_sdiff.mp xm
    have lx : l∉N G x := fun h => xb (symN G h)
    have some : a∈N G x ∨ b∈N G x := by
      by_contra! h
      exact clean_repeats G sat.prop order cap alpha x (eight x xu) (fun v m =>
        full v (fun e => lx (e ▸ m)) (fun e => h.1 (e ▸ m)) (fun e => h.2 (e ▸ m))) (mem_sdiff.mp xu).1
    have rule (p q) (dp : G.degree p=7) (dq : G.degree q=7) (pq : G.Adj p q)
        (prof : ∀ v,v≠l → v≠p → v≠q → G.degree v=8) (px : p∈N G x) :
        p∈B ∧ 2≤(F G (insert l ((N G x).erase p))).card := by
      have qx : q∉N G x := fun h => neighbor_independent G sat.prop x p q px h pq
      obtain ⟨z,pz,_,limit,many⟩ := Deficit85.exchange_obstruction_85 G sat order mass cap (eight x xu) px
        (fun v m => prof v (fun e => lx (e ▸ mem_of_mem_erase m)) (mem_erase.mp m).1
          (fun e => qx (e ▸ mem_of_mem_erase m))) (uniq x xu) bad
      have zl : z=l := by
        by_contra ne
        by_cases eq : z=q
        · subst z; omega
        · have := prof z ne pz.ne.symm eq; omega
      subst z; exact ⟨(G.mem_neighborFinset _ _).mpr pz.symm,many⟩
    rcases some with h|h
    · exact ⟨a,by simp,h,rule a b da db ab full h⟩
    · exact ⟨b,by simp,h,rule b a db da ab.symm (fun v i j k => full v i k j) h⟩
  have singleP (p q : V) (pm : p∈({a,b}:Finset V)) (qm : q∈({a,b}:Finset V))
      (pb : p∈B) (qb : q∈B) : p=q := by
    simp only [mem_insert,mem_singleton] at pm qm
    rcases pm with rfl|rfl <;> rcases qm with rfl|rfl <;> first | rfl | exact False.elim (neighbor_independent G sat.prop l _ _ pb qb ab) | exact False.elim (neighbor_independent G sat.prop l _ _ pb qb ab.symm)
  have inside : U⊆B := by
    intro x xu; by_contra xb
    have xo : x∈outside := mem_sdiff.mpr ⟨xu,xb⟩
    obtain ⟨p,pm,px,pb,many⟩ := exchange x xo
    let C (v : V) := F G (insert l ((N G v).erase p))
    have slots (v : V) : C v⊆B := fun z m => symN G (show l∈N G z from (mem_filter.mp m).2.symm ▸ mem_insert_self _ _)
    have lowp : G.degree p=7 := by simp only [mem_insert,mem_singleton] at pm; rcases pm with rfl|rfl <;> assumption
    have single (v) (vm : v∈outside) : p∈N G v ∧ 2≤(C v).card := by
      obtain ⟨q,qm,qv,qb,sz⟩ := exchange v vm
      rw [singleP q p qm pm qb pb] at qv sz; exact ⟨qv,sz⟩
    have fullC (v) (vm : v∈outside) (w) (wm : w∈C v) : G.degree w=8 := by
      have sz := congrArg card (mem_filter.mp wm).2
      have vl : l∉N G v := fun m => (mem_sdiff.mp vm).2 (symN G m)
      rw [card_insert_of_notMem (fun m => vl (mem_of_mem_erase m)),card_erase_of_mem (single v vm).1] at sz
      simpa only [G.card_neighborFinset_eq_degree,eight v (mem_sdiff.mp vm).1] using sz
    have noP (v) (vm : v∈outside) : C v⊆B.erase p := fun w wm =>
      mem_erase.mpr ⟨fun e => by have := fullC v vm w wm; subst w; omega,slots v wm⟩
    have out1 : outside.card≤1 := by
      apply card_le_one.mpr; intro v vm w wm; by_contra ne
      have dis : Disjoint (C v) (C w) := by
        apply Finset.disjoint_left.mpr; intro z zv zw
        have eq := (mem_filter.mp zv).2.symm.trans (mem_filter.mp zw).2
        have peel (t) (tm : t∈outside) : (insert l ((N G t).erase p)).erase l=(N G t).erase p :=
          erase_insert (fun h => (mem_sdiff.mp tm).2 (symN G (mem_of_mem_erase h)))
        have h := congrArg (fun A : Finset V => insert p (A.erase l)) eq
        rw [peel _ vm,peel _ wm,insert_erase (single _ vm).1,insert_erase (single _ wm).1] at h
        exact ne (uniq _ (mem_sdiff.mp wm).1 v h)
      have sz := card_le_card (union_subset (noP _ vm) (noP _ wm))
      rw [card_union_of_disjoint dis,card_erase_of_mem pb,bc] at sz
      have := (single _ vm).2; have := (single _ wm).2; omega
    have dis : Disjoint (U∩B) (C x) := by
      apply Finset.disjoint_left.mpr; intro z zu zc
      have sub : C x⊆{z} := fun w wm => mem_singleton.mpr (uniq _ (mem_inter.mp zu).1 w ((mem_filter.mp wm).2.trans (mem_filter.mp zc).2.symm))
      have sz := card_le_card sub; rw [card_singleton] at sz; change 2≤(C x).card at many; omega
    have ub : U∩B⊆B.erase p := fun z zm => mem_erase.mpr ⟨fun e => by have := eight _ (mem_inter.mp zm).1; subst z; omega,(mem_inter.mp zm).2⟩
    have sz := card_le_card (union_subset ub (noP _ xo))
    rw [card_union_of_disjoint dis,card_erase_of_mem pb,bc] at sz
    have eq := card_sdiff_add_card_inter U B; change outside.card+_=U.card at eq
    change 2≤(C x).card at many; omega
  have decomp : S G=U∪L := (sdiff_union_of_subset lone).symm
  have upper := card_le_card inside
  have eq : U=B := by
    apply eq_of_subset_of_card_le inside
    by_contra! lt
    have uc : U.card=3 := by omega
    have s6 : (S G).card=6 := by omega
    have one : (B\U).card=1 := by rw [card_sdiff_of_subset inside,bc,uc]
    obtain ⟨p,hp⟩ := card_eq_one.mp one
    have pm : p∈B\U := hp.symm ▸ mem_singleton_self _
    have cover (v) (vb : v∈B) : v∈U ∨ v=p := by
      by_cases vu : v∈U
      · exact .inl vu
      · exact .inr (mem_singleton.mp (hp ▸ mem_sdiff.mpr ⟨vb,vu⟩))
    have others (v) (vs : v∈S G) : v∈U ∨ v=l ∨ v=a ∨ v=b := by
      rw [decomp] at vs; simpa only [L,mem_union,mem_insert,mem_singleton] using vs
    have pl : p≠l := by intro h; have hv : p∈N G l := (mem_sdiff.mp pm).1; rw [h] at hv; exact G.loopless.irrefl _ ((G.mem_neighborFinset _ _).mp hv)
    have pair : p=a ∨ p=b := by
      by_contra! h
      have ps : p∉S G := fun m => (others _ m).elim (mem_sdiff.mp pm).2 (fun e => e.elim pl (fun z => z.elim h.1 h.2))
      have eq : B\S G={p} := by
        ext v; constructor
        · intro m; exact mem_singleton.mpr ((cover _ (mem_sdiff.mp m).1).resolve_left (fun u => (mem_sdiff.mp m).2 (mem_sdiff.mp u).1))
        · intro m; rw [mem_singleton.mp m]; exact mem_sdiff.mpr ⟨(mem_sdiff.mp pm).1,ps⟩
      obtain ⟨k,evenl⟩ := (even s6).2 l
      change (B\S G).card=_ at evenl; rw [eq,card_singleton] at evenl; omega
    have force (q r) (pr : p=q) (qr : G.Adj q r) (dr : G.degree r=7)
        (split : ∀ v,v∈S G → v∈U ∨ v=l ∨ v=q ∨ v=r) : False := by
      have incl : B⊆N G r := by
        intro v vb
        rcases cover _ vb with vu|vp
        · by_contra absent
          have inter : N G v∩S G={l} := by
            apply Subset.antisymm
            · intro z m; rcases split z (mem_inter.mp m).2 with zu|zl|zq|zr
              · exact False.elim (neighbor_independent G sat.prop l v z vb (inside zu) ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1))
              · exact mem_singleton.mpr zl
              · subst z; exact False.elim (neighbor_independent G sat.prop l v q vb (pr ▸ (mem_sdiff.mp pm).1) ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1))
              · subst z; exact False.elim (absent (symN G (mem_inter.mp m).1))
            · exact singleton_subset_iff.mpr (mem_inter.mpr ⟨symN G vb,lone _ (by simp [L])⟩)
          have h := card_sdiff_add_card_inter (N G v) (S G)
          rw [inter,card_singleton,G.card_neighborFinset_eq_degree,eight v vu] at h
          obtain ⟨k,hk⟩ := (even s6).2 v
          omega
        · rw [vp,pr]; exact (G.mem_neighborFinset _ _).mpr qr.symm
      have e := sameSize G (no_proper_containment G sat incl); omega
    rcases pair with pa|pb
    · exact force a b pa ab db others
    · exact force b a pb ab.symm da (fun v m => (others v m).imp_right (fun h => h.imp_right Or.symm))
  exact ⟨decomp.trans (congrArg (·∪L) eq), fun v h => eight _ (eq.symm ▸ h)⟩

/-- With seven vertices having unique open neighbourhoods and at least
fourteen neighbourhoods in total, deleting seven pairs leaves precisely the
seven singletons and one representative of a triple. -/
theorem seven_singletons_pairs (order : Fintype.card V=22)
    (types : 14≤(univ.image (fun v => G.neighborFinset v)).card)
    (sz : (univ.filter fun v => ∀ w,G.neighborFinset w=G.neighborFinset v → w=v).card=7) :
    let U := univ.filter fun v => ∀ w,G.neighborFinset w=G.neighborFinset v → w=v
    ∃ t∉U,let P := (insert t U)ᶜ
          ∀ Y∈P.image (fun v => G.neighborFinset v),(P.filter fun v => G.neighborFinset v=Y).card=2 := by
  classical
  intro U
  let R := Uᶜ
  let J := R.image (N G)
  let f (Y : Finset V) := (R.filter fun v => N G v=Y).card
  change U.card=7 at sz
  have rc : R.card=15 := by rw [show R=Uᶜ from rfl,card_compl,order,sz]
  have tot := fiberSum G R
  change (∑ Y∈J,f Y)=R.card at tot
  have two (Y) (ym : Y∈J) : 2≤f Y := by
    obtain ⟨v,vm,rfl⟩ := mem_image.mp ym
    obtain ⟨w,e,ne⟩ : ∃ w,N G w=N G v ∧ w≠v := by
      by_contra! h
      exact mem_compl.mp vm (mem_filter.mpr ⟨mem_univ _,h⟩)
    have wm : w∈R := mem_compl.mpr fun m => ne ((mem_filter.mp m).2 v e.symm).symm
    have inc : ({v,w} : Finset V)⊆R.filter (fun x => N G x=N G v) := insert_subset (mem_filter.mpr ⟨vm,rfl⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨wm,e⟩))
    have h := card_le_card inc; rwa [card_pair ne.symm] at h
  have all : univ.image (N G)=U.image (N G)∪J := by rw [←image_union,show U∪R=univ from union_compl _]
  have n := card_union_le (U.image (N G)) J; rw [←all] at n
  change 14≤(univ.image (N G)).card at types
  have a := card_image_le (f:=N G) (s:=U)
  have bot := sum_le_sum two; rw [sum_const,Nat.nsmul_eq_mul,tot] at bot
  have jc : J.card=7 := by omega
  obtain ⟨Y,ym,hy⟩ : ∃ Y∈J,3≤f Y := by
    by_contra! h
    have lim := sum_le_sum (s:=J) (fun i m => Nat.le_of_lt_succ (h i m))
    rw [sum_const,Nat.nsmul_eq_mul,tot] at lim; omega
  have rest := sum_erase_add J f ym; rw [tot] at rest
  have min := sum_le_sum (s:=J.erase Y) (fun z m => two z (mem_erase.mp m).2)
  rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem ym,jc] at min
  have fy : f Y=3 := by omega
  have other (Z) (zm : Z∈J) (ne : Z≠Y) : f Z=2 := by
    have m : Z∈J.erase Y := mem_erase.mpr ⟨ne,zm⟩
    have eq := sum_erase_add (J.erase Y) f m
    have min2 := sum_le_sum (s:=(J.erase Y).erase Z) (fun z h => two z (mem_erase.mp (mem_erase.mp h).2).2)
    rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem m,card_erase_of_mem ym,jc] at min2
    have := two Z zm; omega
  obtain ⟨t,tm,row⟩ := mem_image.mp ym
  refine ⟨t,mem_compl.mp tm,?_⟩
  intro P Z zm
  have eq : P=R.erase t := by ext v; simp [P,R]
  rw [eq] at zm ⊢
  have fEq : ((R.erase t).filter fun v => N G v=Z)=(R.filter fun v => N G v=Z).erase t := by
    ext v; simp; tauto
  rw [fEq]
  by_cases same : Z=Y
  · subst Z; rw [card_erase_of_mem (mem_filter.mpr ⟨tm,row⟩)]; change f Y-1=2; omega
  · have off : t∉R.filter (fun v => N G v=Z) := fun m => same ((mem_filter.mp m).2.symm.trans row)
    rw [erase_eq_of_notMem off]
    exact other Z (image_subset_image (erase_subset _ _) zm) same

#print axioms seven_singletons_pairs

private theorem meets_four (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (l v : V) (ne : l≠v) (off : v∉N G l) : 0<(mask G (N G l) v).card := by
  have no : ¬G.Adj l v := fun h => off ((G.mem_neighborFinset _ _).mpr h)
  obtain ⟨s,il,iv,cl,cv⟩ := exists_of_maximal_cliqueFree_not_adj (n:=2) sat ne no
  have one : s.card=1 := by have k := cl.2; rw [card_insert_of_notMem il] at k; omega
  obtain ⟨z,rfl⟩ := card_eq_one.mp one
  have lz : G.Adj l z := cl.1 (by simp) (by simp) (by simpa using il)
  have vz : G.Adj v z := cv.1 (by simp) (by simp) (by simpa using iv)
  exact card_pos.mpr ⟨z,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr vz,(G.mem_neighborFinset _ _).mpr lz⟩⟩

private noncomputable def edge (v w : V) : ℕ := if G.Adj v w then 1 else 0

private theorem edge_sum (B : Finset V) (v : V) : (∑ w∈B,edge G w v)=(mask G B v).card := by
  classical
  have eq : mask G B v=B.filter fun w => G.Adj w v := by ext w; simp [mask,and_comm,G.adj_comm v w]
  rw [eq,card_eq_sum_ones,sum_filter]; rfl

private theorem core_impossible (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (l a b t : V) (dl : G.degree l=4) (da : G.degree a=7) (db : G.degree b=7)
    (dt : G.degree t=8) (ab : G.Adj a b) (fullB : ∀ v∈N G l,G.degree v=8)
    (toff : t∉N G l)
    (C : Finset V) (cover : C=insert t (insert b (insert a (insert l (N G l)))))
    (parity : ∀ v,∃ k,G.degree v=(mask G C v).card+2*k)
    (odd : (G.induce (C : Set V)).edgeFinset.card%2=1) : False := by
  classical
  let B := N G l
  let d (v : V) := (mask G B v).card
  let c (v : V) := (mask G C v).card
  have bs : B.card=4 := (G.card_neighborFinset_eq_degree _).trans dl
  have al : a≠l := by intro h; subst a; omega
  have bl : b≠l := by intro h; subst b; omega
  have tl : t≠l := by intro h; subst t; omega
  have ta : t≠a := by intro h; subst t; omega
  have tb : t≠b := by intro h; subst t; omega
  have ao : a∉B := fun m => by have := fullB a m; omega
  have bo : b∉B := fun m => by have := fullB b m; omega
  have lo : l∉B := by simp [B,N]
  have ha : a∉insert l B := by simp [al,ao]
  have hb : b∉insert a (insert l B) := by simp [ab.ne.symm,bl,bo]
  have ht : t∉insert b (insert a (insert l B)) := by simp [ta,tb,tl,show t∉B from toff]
  have localDeg (v) : c v=d v+edge G v l+edge G v a+edge G v b+edge G v t := by
    dsimp only [c,d]; rw [cover,←edge_sum,←edge_sum,sum_insert ht,sum_insert hb,sum_insert ha,sum_insert lo]
    simp only [edge,G.adj_comm t v,G.adj_comm b v,G.adj_comm a v,G.adj_comm l v]; omega
  have tnot : ¬G.Adj l t := fun e => toff ((G.mem_neighborFinset _ _).mpr e)
  have anot : ¬G.Adj l a := fun e => ao ((G.mem_neighborFinset _ _).mpr e)
  have bnot : ¬G.Adj l b := fun e => bo ((G.mem_neighborFinset _ _).mpr e)
  have abnd (v) : edge G v a+edge G v b≤1 := by
    by_cases va : G.Adj v a <;> by_cases vb : G.Adj v b
    · exact False.elim (neighbor_independent G sat.prop v a b ((G.mem_neighborFinset _ _).mpr va)
        ((G.mem_neighborFinset _ _).mpr vb) ab)
    all_goals simp [edge,va,vb]
  have tbound (v) : edge G v t≤1 := by unfold edge; split <;> decide
  have leaf (v) (vm : v∈B) : c v=2 ∧ edge G v a+edge G v b+edge G v t=1 := by
    have emp : mask G B v=∅ := eq_empty_iff_forall_notMem.mpr fun w m => neighbor_independent G sat.prop l v w vm
      (mem_inter.mp m).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1)
    have z : d v=0 := by simp [d,emp]
    have e : edge G v l=1 := by simp [edge,((G.mem_neighborFinset _ _).mp vm).symm]
    obtain ⟨k,p⟩ := parity v
    change G.degree v=c v+2*k at p
    rw [fullB v vm] at p
    have h := localDeg v; have uv := abnd v; have vt := tbound v
    omega
  have rows := sum_congr (s₁:=B) rfl (fun v m => (leaf v m).2)
  rw [sum_add_distrib,sum_add_distrib,edge_sum,edge_sum,edge_sum,sum_const,Nat.nsmul_eq_mul,bs] at rows
  change d a+d b+d t=4*1 at rows
  have leaves := sum_congr (s₁:=B) rfl (fun v m => (leaf v m).1)
  rw [sum_const,Nat.nsmul_eq_mul,bs] at leaves
  have d0 : d l=4 := by simpa only [d,mask,B,N,inter_self] using bs
  have cl : c l=4 := by simpa [edge,anot,bnot,tnot,d0] using localDeg l
  have ca : c a=d a+1+edge G a t := by
    simpa [edge,ab,show ¬G.Adj a l from fun e => anot e.symm] using localDeg a
  have cb : c b=d b+1+edge G b t := by
    simpa [edge,ab.symm,show ¬G.Adj b l from fun e => bnot e.symm] using localDeg b
  have ct : c t=d t+edge G a t+edge G b t := by
    simpa [edge,G.adj_comm t a,G.adj_comm t b,show ¬G.Adj t l from fun e => tnot e.symm] using localDeg t
  have vol := FiveHighParts.induced_volume G C
  change (∑ v∈C,c v)=2*_ at vol
  rw [cover,sum_insert ht,sum_insert hb,sum_insert ha,sum_insert lo,leaves,cl,ca,cb,ct] at vol
  -- Rewriting the set in the sum also rewrites the type of the induced graph.
  rw [cover] at odd
  have ec : edge G a t+edge G b t≤1 := by simpa only [edge,G.adj_comm a t,G.adj_comm b t] using abnd t
  have zero : edge G a t+edge G b t=0 := by omega
  obtain ⟨ka,pa⟩ := parity a; obtain ⟨kb,pb⟩ := parity b; obtain ⟨kt,pt⟩ := parity t
  change G.degree a=c a+2*ka at pa; change G.degree b=c b+2*kb at pb; change G.degree t=c t+2*kt at pt
  have pa' : 0<d a := meets_four G sat l a al.symm ao
  have pb' : 0<d b := meets_four G sat l b bl.symm bo
  have pt' : 0<d t := meets_four G sat l t tl.symm toff
  omega

/-- Two adjacent degree-seven vertices together with one degree-four vertex
and nineteen degree-eight vertices have the required cut. -/
theorem adjacent_sevens_four_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (types : 14≤(univ.image (fun v => G.neighborFinset v)).card) (l a b : V)
    (dl : G.degree l=4) (da : G.degree a=7) (db : G.degree b=7) (ab : G.Adj a b)
    (full : ∀ v,v≠l → v≠a → v≠b → G.degree v=8) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  obtain ⟨sing,high⟩ := singles_in_four G sat order mass cap types l a b dl da db ab full bad
  let B := N G l
  have lb : l∉B := by simp [B,N]
  have ab' : a∉B := fun m => by have := high a m; omega
  have bb : b∉B := fun m => by have := high b m; omega
  have la : l≠a := by intro h; subst a; omega
  have ln : l≠b := by intro h; subst b; omega
  have el : S G=insert b (insert a (insert l B)) := by rw [sing]; ext v; simp [B]; tauto
  have ha : a∉insert l B := by simp [ab',la.symm]
  have hb : b∉insert a (insert l B) := by simp [bb,ln.symm,ab.ne.symm]
  have sc : (S G).card=7 := by
    rw [el,card_insert_of_notMem hb,card_insert_of_notMem ha,card_insert_of_notMem lb,
      show B.card=4 from (G.card_neighborFinset_eq_degree _).trans dl]
  obtain ⟨t,toff,pairs⟩ := seven_singletons_pairs G order types sc
  change t∉S G at toff
  let C := insert t (S G)
  let P := Cᶜ
  change ∀ Y∈P.image (N G),(P.filter fun v => N G v=Y).card=2 at pairs
  have cs : C.card=8 := by rw [show C=insert t (S G) from rfl,card_insert_of_notMem toff,sc]
  have pc : P.card=14 := by rw [show P=Cᶜ from rfl,card_compl,order,cs]
  have tlow (v) (vm : v∉S G) : G.degree v=8 := by
    rw [sing] at vm
    simp only [mem_union,mem_insert,mem_singleton,not_or] at vm
    exact full v vm.2.1 vm.2.2.1 vm.2.2.2
  have highP (v) (vm : v∈P) : G.degree v=8 := tlow v (fun m => mem_compl.mp vm (mem_insert_of_mem m))
  obtain ⟨D,_,ep,twice⟩ := OneTriple85.pair_representatives G P pairs
  have deg (v) : G.degree v=(mask G C v).card+(mask G P v).card := by
    rw [←mask_add G v C P disjoint_compl_right,show C∪P=univ from union_compl C]; simp [mask]
  have degrees := sum_congr (s₁:=P) rfl (fun v _ => deg v)
  rw [sum_congr rfl highP,sum_const,Nat.nsmul_eq_mul,pc,sum_add_distrib] at degrees
  have vol := volume_union G C P disjoint_compl_right
  rw [show C∪P=univ from union_compl _,sum_congr rfl (fun v _ => show (mask G univ v).card=G.degree v by simp [mask]),
    G.sum_degrees_eq_twice_card_edges,mass] at vol
  have pv := FiveHighParts.induced_volume G P
  have cv := FiveHighParts.induced_volume G C
  change (∑ x∈P,(mask G P x).card)=2*(G.induce (P : Set V)).edgeFinset.card at pv
  change (∑ x∈C,(mask G C x).card)=2*(G.induce (C : Set V)).edgeFinset.card at cv
  have odd : (G.induce (C : Set V)).edgeFinset.card%2=1 := by omega
  exact core_impossible G sat l a b t dl da db (tlow t toff) ab high
    (fun m => toff (sing.symm ▸ mem_union_left _ m))
    C (congrArg (insert t) el) (fun v => ⟨_,(deg v).trans (congrArg (_+·) (twice v))⟩) odd

#print axioms adjacent_sevens_four_cut_85

/-- The two degree-seven vertices forced by a degree-four vertex in any
remaining obstruction must be nonadjacent. -/
theorem nonadjacent_sevens_at_four_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (types : 14≤(univ.image (fun v => G.neighborFinset v)).card) (l : V) (dl : G.degree l=4)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    ∃ a b,a≠b ∧ G.degree a=7 ∧ G.degree b=7 ∧ ¬G.Adj a b ∧
      ∀ v,v≠l → v≠a → v≠b → G.degree v=8 := by
  obtain ⟨a,b,ne,da,db,full⟩ := (Deficit85.low_degree_frontier_85 G sat order mass cap types bad).2 l dl
  exact ⟨a,b,ne,da,db,fun ab => bad (adjacent_sevens_four_cut_85 G sat order mass cap types l a b dl da db ab full),full⟩

#print axioms nonadjacent_sevens_at_four_85
end Erdos23AdjacentNine.FourSevens85
