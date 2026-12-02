import ClawCut

/-! Three induced matching edges with two common nonneighbours. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.MatchingFrame
open private mask mask_add mask_disjoint internal_sum neighbor_independent mono loss_on_union from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

-- On fourteen vertices with at least twenty-five edges there is an edge
-- whose endpoint degrees add to eight or more.
private theorem heavy_edge (O : Finset V) (size : O.card=14)
    (vol : 50≤∑ x∈O,(mask G O x).card) :
    ∃ x∈O,∃ y∈O,G.Adj x y ∧ 8≤(mask G O x).card+(mask G O y).card := by
  classical
  by_contra! no
  let k (x : V) := (mask G O x).card
  let weight (x y : V) := if G.Adj x y then k x else 0
  have row (x : V) (n : ℕ) : (∑ y∈O,if G.Adj x y then n else 0)=k x*n := by
    have eq : O.filter (G.Adj x)=mask G O x := by ext; simp [mask,and_comm]
    simp only [sum_ite,sum_const,Nat.nsmul_eq_mul,eq,mul_zero,add_zero,k]
  have swap : (∑ x∈O,∑ y∈O,weight y x)=(∑ x∈O,∑ y∈O,weight x y) := sum_comm
  have sq : (∑ x∈O,∑ y∈O,weight x y)=∑ x∈O,k x*k x :=
    sum_congr rfl fun x _ => row x (k x)
  have limit (x : V) (xm : x∈O) (y : V) (ym : y∈O) :
      weight x y+weight y x≤(if G.Adj x y then 7 else 0) := by
    by_cases e : G.Adj x y
    · simp only [weight,if_pos e,if_pos e.symm]
      exact Nat.le_of_lt_succ (no x xm y ym e)
    · simp only [weight,if_neg e,if_neg (fun q => e (Adj.symm q)),add_zero,le_refl]
  have high := sum_le_sum (s:=O) fun x xm => sum_le_sum (s:=O) (limit x xm)
  simp only [sum_add_distrib,row,swap,sq,←sum_mul] at high
  have lower (x : V) : 7*k x≤k x*k x+12 := by
    have ar (n : ℕ) : 7*n≤n*n+12 := by
      by_cases lt : n≤3
      · interval_cases n <;> decide
      · have q : (n-3)+3=n := Nat.sub_add_cancel (by omega)
        have r : (n-4)+4=n := Nat.sub_add_cancel (by omega)
        nlinarith [Nat.zero_le ((n-3)*(n-4))]
    exact ar _
  have low := sum_le_sum (s:=O) (fun x _ => lower x)
  rw [sum_add_distrib,←mul_sum,sum_const,size,Nat.nsmul_eq_mul] at low
  change 50≤∑ x∈O,k x at vol
  omega

private def majority (b : Fin 3 → Bool) : Bool := (b 0 && b 1) || (b 0 && b 2) || (b 1 && b 2)

private theorem opposite (b c : Fin 3 → Bool) (h : ∀ i,b i≠c i) : majority b≠majority c := by
  exact (by decide : ∀ b c : Fin 3 → Bool,(∀ i,b i≠c i) → majority b≠majority c) b c h

private def minority (b : Fin 3 → Bool) := ∑ i,if b i=(!majority b) then 1 else 0

private theorem minority_le (b : Fin 3 → Bool) : minority b≤1 :=
  (by decide : ∀ b : Fin 3 → Bool,minority b≤1) b

private theorem minority_zero (b : Fin 3 → Bool) (h : (∀ i,b i=true) ∨ (∀ i,b i=false)) : minority b=0 :=
  (by decide : ∀ b : Fin 3 → Bool,((∀ i,b i=true) ∨ (∀ i,b i=false)) → minority b=0) b h

set_option maxHeartbeats 1600000 in
/-- An induced matching of three edges with six degree-eight endpoints and
two common nonneighbours admits a cut with at most fourteen monochromatic
edges at density 86. -/
theorem full_matching_cut (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ t,G.degree t≤8)
    (f : Fin 3 × Bool → V) (inj : Function.Injective f)
    (matching : ∀ i j,G.Adj (f i) (f j) ↔ i.1=j.1 ∧ i.2≠j.2)
    (full : ∀ i,G.degree (f i)=8) (z w : V) (zw : z≠w)
    (miss : ∀ i,¬G.Adj (f i) z ∧ ¬G.Adj (f i) w) :
    ∃ c : V → Bool,lossOn G univ c≤28 := by
  classical
  let M := univ.image f
  let Q : Finset V := {z,w}
  let O := (M∪Q)ᶜ
  have fm (i) : f i∈M := mem_image_of_mem f (mem_univ i)
  have edge (i : Fin 3) : G.Adj (f (i,false)) (f (i,true)) := (matching ..).mpr (by decide +revert)
  have mq : Disjoint M Q := by
    apply Finset.disjoint_left.mpr
    intro x xm xq
    obtain ⟨⟨i,b⟩,_,rfl⟩ := mem_image.mp xm
    have e : G.Adj (f (i,!b)) (f (i,b)) := (matching ..).mpr ⟨rfl,by cases b <;> simp⟩
    rcases mem_insert.mp xq with eq|m
    · exact (miss (i,!b)).1 (eq ▸ e)
    · exact (miss (i,!b)).2 (mem_singleton.mp m ▸ e)
  have mc : M.card=6 := by rw [show M=univ.image f from rfl,card_image_of_injective _ inj,card_univ]; decide
  have qc : Q.card=2 := card_pair zw
  have oc : O.card=14 := by rw [show O=(M∪Q)ᶜ from rfl,card_compl,order,card_union_of_disjoint mq,mc,qc]
  have mo : Disjoint M O := (show Disjoint (M∪Q) O from disjoint_compl_right).mono_left subset_union_left
  have oq : Disjoint O Q := ((show Disjoint (M∪Q) O from disjoint_compl_right).mono_left subset_union_right).symm
  have cover : (M∪O)∪Q=univ := by rw [union_right_comm,show (M∪Q)∪O=univ from union_compl _]
  have complete (x : V) : G.degree x=(mask G M x).card+(mask G Q x).card+(mask G O x).card := by
    have eq := mask_add G x (M∪Q) O (show Disjoint (M∪Q) O from disjoint_compl_right)
    rw [show (M∪Q)∪O=univ from union_compl _,mask_add G x M Q mq] at eq
    simpa only [mask,inter_univ,G.card_neighborFinset_eq_degree] using eq
  have seven (i : Fin 3 × Bool) : (mask G O (f i)).card=7 := by
    have eq : mask G M (f i)={f (i.1,!i.2)} := by
      ext x
      constructor
      · intro xm
        obtain ⟨⟨j,b⟩,_,rfl⟩ := mem_image.mp (mem_inter.mp xm).2
        obtain ⟨ex,ne⟩ := (matching ..).mp ((G.mem_neighborFinset _ _).mp (mem_inter.mp xm).1)
        apply mem_singleton.mpr; congr 1
        exact Prod.ext ex.symm (by cases i with | mk a s => cases s <;> cases b <;> simp_all)
      · intro m; rw [mem_singleton.mp m]
        exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((matching ..).mpr ⟨rfl,by cases i.2 <;> simp⟩),fm _⟩
    have empty : mask G Q (f i)=∅ := eq_empty_iff_forall_notMem.mpr (by
      intro t tm; have e := (G.mem_neighborFinset _ _).mp (mem_inter.mp tm).1
      rcases mem_insert.mp (mem_inter.mp tm).2 with rfl|m
      · exact (miss i).1 e
      · exact (miss i).2 (mem_singleton.mp m ▸ e))
    have split := complete (f i)
    rw [full,eq,card_singleton,empty,card_empty] at split; omega
  have allO (i : Fin 3) : mask G O (f (i,false))∪mask G O (f (i,true))=O := by
    apply eq_of_subset_of_card_le (union_subset inter_subset_right inter_subset_right)
    change O.card≤(mask G O (f (i,false))∪mask G O (f (i,true))).card
    rw [card_union_of_disjoint (mask_disjoint G ht O (edge i)),seven,seven,oc]
  let bit (t : V) (i : Fin 3) := decide (G.Adj (f (i,true)) t)
  have reads (t : V) (tm : t∈O) (i : Fin 3) (b : Bool) : G.Adj t (f (i,b)) ↔ b=bit t i := by
    have both := mask_disjoint G ht O (edge i)
    have either := mem_union.mp ((allO i).symm ▸ tm)
    cases b
    · by_cases yes : G.Adj (f (i,true)) t
      · have no : ¬G.Adj t (f (i,false)) := fun e => (disjoint_left.mp both)
          (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e.symm,tm⟩) (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr yes,tm⟩)
        simp [bit,yes,no]
      · have ok := either.resolve_right (fun m => yes ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1))
        simp [bit,yes,((G.mem_neighborFinset _ _).mp (mem_inter.mp ok).1).symm]
    · simp [bit,G.adj_comm t (f (i,true))]
  have flips (x : V) (xm : x∈O) (y : V) (ym : y∈O) (e : G.Adj x y) (i : Fin 3) : bit x i≠bit y i := by
    intro eq
    exact neighbor_independent G ht (f (i,bit x i)) x y
      ((G.mem_neighborFinset _ _).mpr (((reads x xm i _).mpr rfl).symm))
      ((G.mem_neighborFinset _ _).mpr (((reads y ym i _).mpr eq).symm)) e
  have low : 50≤∑ x∈O,(mask G O x).card := by
    have deg := G.sum_degrees_eq_twice_card_edges
    rw [←cover,sum_union (disjoint_union_left.mpr ⟨mq,oq⟩),sum_union mo,mass] at deg
    have dm : (∑ x∈M,G.degree x)=48 := by
      rw [sum_congr (g:=fun _ => 8) rfl (fun x xm => by obtain ⟨i,_,rfl⟩ := mem_image.mp xm; exact full i),sum_const,mc]; decide
    have qbound := sum_le_sum (s:=Q) (fun t _ => cap t)
    rw [sum_const,qc,Nat.nsmul_eq_mul] at qbound
    have oeq := sum_congr (s₁:=O) rfl fun t _ => complete t
    rw [sum_add_distrib,sum_add_distrib,internal_sum G O M,internal_sum G O Q] at oeq
    have m7 : (∑ x∈M,(mask G O x).card)=42 := by
      rw [sum_congr (g:=fun _ => 7) rfl (fun x xm => by obtain ⟨i,_,rfl⟩ := mem_image.mp xm; exact seven i),sum_const,mc]; decide
    have qle := sum_le_sum (s:=Q) (fun t _ => (card_le_card (inter_subset_left (s₁:=G.neighborFinset t) (s₂:=O))).trans
      ((G.card_neighborFinset_eq_degree t).le.trans (cap t)))
    change (∑ t∈Q,(mask G O t).card)≤_ at qle
    rw [sum_const,qc,Nat.nsmul_eq_mul] at qle
    omega
  obtain ⟨x,xm,y,ym,xy,large⟩ := heavy_edge G O oc low
  let J := mask G O x∪mask G O y
  have jo : J⊆O := union_subset inter_subset_right inter_subset_right
  have jc : 8≤J.card := by rwa [show J=mask G O x∪mask G O y from rfl,card_union_of_disjoint (mask_disjoint G ht O xy)]
  let tag (i : Fin 3) (s : Bool) := decide (s=bit x i)
  let pattern (t : V) (i : Fin 3) := tag i (bit t i)
  let marked := univ.image fun i : Fin 3 => f (i,bit x i)
  let c (t : V) := if t∈M then decide (t∈marked) else !majority (pattern t)
  have cf (i : Fin 3) (s : Bool) : c (f (i,s))=tag i s := by
    have iff : f (i,s)∈marked ↔ s=bit x i := by
      constructor
      · intro m; obtain ⟨j,_,eq⟩ := mem_image.mp m
        have h := inj eq
        obtain rfl : j=i := congrArg Prod.fst h
        exact (congrArg Prod.snd h).symm
      · rintro rfl; exact mem_image_of_mem _ (mem_univ _)
    simp only [c,if_pos (fm (i,s)),tag,iff]
  have co (t : V) (tm : t∈O) : c t=(!majority (pattern t)) := if_neg (fun m => Finset.disjoint_left.mp mo m tm)
  have properM : ∀ t∈M,∀ s∈M,G.Adj t s → c t≠c s := by
    intro t tm s sm e
    obtain ⟨⟨i,b⟩,_,rfl⟩ := mem_image.mp tm
    obtain ⟨⟨j,d⟩,_,rfl⟩ := mem_image.mp sm
    obtain ⟨eq,ne⟩ := (matching ..).mp e
    change i=j at eq; subst j
    change b≠d at ne
    rw [cf,cf]
    change decide (b=bit x i)≠decide (d=bit x i)
    cases b <;> cases d <;> cases bit x i <;> simp_all
  have properO : ∀ t∈O,∀ s∈O,G.Adj t s → c t≠c s := by
    intro t tm s sm adj
    rw [co t tm,co s sm]
    have fli (i) : pattern t i≠pattern s i := by
      have e := flips t tm s sm adj i
      exact (by decide : ∀ a b c : Bool,a≠b → decide (a=c)≠decide (b=c)) _ _ (bit x i) e
    exact fun eq => opposite (pattern t) (pattern s) fli ((by decide : ∀ a b : Bool, (!a)=(!b) → a=b) _ _ eq)
  have free (S : Finset V) (p : ∀ t∈S,∀ s∈S,G.Adj t s → c t≠c s) : lossOn G S c=0 := by
    apply sum_eq_zero; intro t tm; apply sum_eq_zero; intro s sm
    exact if_neg fun e => p t tm s sm e.1 e.2
  have contacts (t : V) (tm : t∈O) : (∑ v∈M,mono G c t v)=minority (pattern t) := by
    rw [show M=univ.image f from rfl,sum_image (fun _ _ _ _ eq => inj eq),Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    rw [sum_eq_single (bit t i)]
    · have on := (reads t tm i _).mpr rfl
      simp only [mono,on,true_and,cf,co t tm,eq_comm (a:=!majority (pattern t))]
      rfl
    · intro b _ ne
      exact if_neg fun e => ne ((reads t tm i b).mp e.1)
    · simp
  have aligned (t : V) (tm : t∈J) : minority (pattern t)=0 := by
    have toO := jo tm
    rcases mem_union.mp tm with tx|ty
    · apply minority_zero _ (Or.inr _)
      intro i
      have e := flips x xm t toO ((G.mem_neighborFinset _ _).mp (mem_inter.mp tx).1) i
      exact decide_eq_false (Ne.symm e)
    · apply minority_zero _ (Or.inl _)
      intro i
      have e1 := flips x xm y ym xy i
      have e2 := flips y ym t toO ((G.mem_neighborFinset _ _).mp (mem_inter.mp ty).1) i
      apply decide_eq_true
      exact (by decide : ∀ a b c : Bool,a≠b → b≠c → c=a) _ _ _ e1 e2
  have bound := sum_le_sum (s:=O) (f:=fun t => minority (pattern t)) (g:=fun t => if t∈J then 0 else 1) (by
    intro t _; by_cases m : t∈J
    · simp [m,aligned t m]
    · simpa only [if_neg m] using minority_le (pattern t))
  have filt : O.filter (fun t => t∉J)=O\J := by ext; simp
  simp only [sum_ite,sum_const,Nat.nsmul_eq_mul,mul_zero,zero_add,mul_one,filt,card_sdiff_of_subset jo,oc] at bound
  have base := loss_on_union G M O mo c
  rw [free M properM,free O properO,sum_congr rfl contacts] at base
  obtain ⟨d,hd⟩ := extend_cut G (M∪O) Q c (disjoint_union_left.mpr ⟨mq,oq⟩)
  rw [cover] at hd
  have extra := sum_le_sum (s:=Q) (f:=fun t => 2*(G.degree t/2)) (g:=fun _ => 8) (by intro t _; have := cap t; omega)
  rw [sum_const,qc,Nat.nsmul_eq_mul] at extra
  exact ⟨d,by omega⟩

#print axioms full_matching_cut

open private HubStar.root_sizes from HubStar
open private FiveHighParts.induced_volume from AdjacentNine

/-- If the two residual edges form a matching and all their endpoints have
degree eight, the fourteen-edge bound applies. -/
theorem two_disjoint_edges_cut (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=86) (cap : ∀ t,G.degree t≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=2 →
    (∀ t∈R,(G.neighborFinset t∩R).card≤1) →
    (∀ x∈R,∀ y∈R,G.Adj x y → G.degree x=8) →
    ∃ c : V → Bool,lossOn G univ c≤28 := by
  classical
  intro R six two sparse deg
  let N (t : V) := G.neighborFinset t∩R
  let F := R.filter fun t => (N t).card=1
  have fr : F⊆R := filter_subset ..
  have four : F.card=4 := by
    have vol := FiveHighParts.induced_volume G R
    change (∑ t∈R,(N t).card)=2*(G.induce (R:Set V)).edgeFinset.card at vol
    rw [two] at vol
    have row (t : V) (tm : t∈R) : (N t).card=(if (N t).card=1 then 1 else 0) := by
      have bound := sparse t tm; change (N t).card≤1 at bound
      split <;> omega
    rw [sum_congr rfl row,sum_boole] at vol
    exact vol
  have mate (a : V) (am : a∈F) : ∃ b∈F,G.Adj a b := by
    obtain ⟨b,bm⟩ := card_pos.mp (show 0<(N a).card by rw [(mem_filter.mp am).2]; decide)
    obtain ⟨e,br⟩ := mem_inter.mp bm
    have ab := (G.mem_neighborFinset _ _).mp e
    have pos := card_pos.mpr (show (N b).Nonempty from ⟨a,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ab.symm,fr am⟩⟩)
    have lim := sparse b br
    change (N b).card≤1 at lim
    exact ⟨b,mem_filter.mpr ⟨br,by omega⟩,ab⟩
  have unique (a b t : V) (ar : a∈R) (br : b∈R) (tr : t∈R) (ab : G.Adj a b) (at' : G.Adj a t) : t=b := by
    have sub : {b}⊆N a := singleton_subset_iff.mpr (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ab,br⟩)
    have eq : {b}=N a := eq_of_subset_of_card_le sub (by rw [card_singleton]; exact sparse a ar)
    exact mem_singleton.mp (eq.symm ▸ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr at',tr⟩ : t∈G.neighborFinset a∩R))
  obtain ⟨a,af⟩ := card_pos.mp (show 0<F.card by omega)
  obtain ⟨b,bf,ab⟩ := mate a af
  let T := F\{a,b}
  have tc : T.card=2 := by
    rw [show T=F\{a,b} from rfl,card_sdiff_of_subset (insert_subset af (singleton_subset_iff.mpr bf)),card_pair ab.ne,four]
  obtain ⟨k,l,kl,teq⟩ := card_eq_two.mp tc
  have kt : k∈T := teq ▸ mem_insert_self _ _
  have lt : l∈T := teq ▸ mem_insert_of_mem (mem_singleton_self _)
  have kf := (mem_sdiff.mp kt).1
  have lf := (mem_sdiff.mp lt).1
  have off (x : V) (xm : x∈T) : x≠a ∧ x≠b := by simpa [T] using (mem_sdiff.mp xm).2
  have edge : G.Adj k l := by
    obtain ⟨t,tf,adj⟩ := mate k kf
    have ta : t≠a := by intro eq; subst t; exact (off _ kt).2 (unique a b k (fr af) (fr bf) (fr kf) ab adj.symm)
    have tb : t≠b := by intro eq; subst t; exact (off _ kt).1 (unique b a k (fr bf) (fr af) (fr kf) ab.symm adj.symm)
    have tm : t∈T := mem_sdiff.mpr ⟨tf,by simp [ta,tb]⟩
    rw [teq] at tm
    rcases mem_insert.mp tm with eq|eq
    · exact (adj.ne eq.symm).elim
    · exact (mem_singleton.mp eq) ▸ adj
  let Z := R\F
  have zc : Z.card=2 := by rw [show Z=R\F from rfl,card_sdiff_of_subset fr,six,four]
  obtain ⟨z,w,zw,zeq⟩ := card_eq_two.mp zc
  have zm : z∈Z := zeq ▸ mem_insert_self _ _
  have wm : w∈Z := zeq ▸ mem_insert_of_mem (mem_singleton_self _)
  have iso (t : V) (tm : t∈Z) (x : V) (xr : x∈R) : ¬G.Adj x t := by
    intro e
    have tr := (mem_sdiff.mp tm).1
    have pos := card_pos.mpr (show (N t).Nonempty from ⟨x,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e.symm,xr⟩⟩)
    have lim := sparse t tr
    change (N t).card≤1 at lim
    exact (mem_sdiff.mp tm).2 (mem_filter.mpr ⟨tr,by omega⟩)
  have roots (t : V) (tm : t∈R) : ¬G.Adj u t ∧ ¬G.Adj v t := by simpa [R] using tm
  let f (p : Fin 3 × Bool) : V := (if p.2 then ![v,b,l] else ![u,a,k]) p.1
  have ed (i : Fin 3) : G.Adj (f (i,false)) (f (i,true)) := by
    fin_cases i <;> first | exact uv | exact ab | exact edge
  have other (j : Fin 3) (s : Bool) (nj : j≠0) : f (j,s)∈R := by
    fin_cases j <;> cases s <;> first | exact (nj rfl).elim | exact fr af | exact fr bf | exact fr kf | exact fr lf
  have separate (i j : Fin 3) (s t : Bool) (ne : i≠j) : ¬G.Adj (f (i,s)) (f (j,t)) := by
    by_cases e0 : i=0
    · subst i; have h := roots _ (other j t (Ne.symm ne)); cases s <;> first | exact h.1 | exact h.2
    by_cases f0 : j=0
    · subst j; have h := roots _ (other i s ne); cases t <;> first | exact fun e => h.1 e.symm | exact fun e => h.2 e.symm
    have cross (x : V) (xm : x∈T) : ¬G.Adj a x ∧ ¬G.Adj b x :=
      ⟨fun e => (off x xm).2 (unique a b x (fr af) (fr bf) (fr (mem_sdiff.mp xm).1) ab e),
       fun e => (off x xm).1 (unique b a x (fr bf) (fr af) (fr (mem_sdiff.mp xm).1) ab.symm e)⟩
    have hk := cross k kt; have hl := cross l lt
    fin_cases i <;> fin_cases j <;> cases s <;> cases t <;> first
      | exact (ne rfl).elim | exact (e0 rfl).elim | exact (f0 rfl).elim
      | exact hk.1 | exact hk.2 | exact hl.1 | exact hl.2
      | exact fun e => hk.1 e.symm | exact fun e => hk.2 e.symm | exact fun e => hl.1 e.symm | exact fun e => hl.2 e.symm
  have shape (i j : Fin 3 × Bool) : G.Adj (f i) (f j) ↔ i.1=j.1 ∧ i.2≠j.2 := by
    obtain ⟨i,s⟩ := i; obtain ⟨j,t⟩ := j
    by_cases eq : i=j
    · subst j; cases s <;> cases t <;> simp [ed i,(ed i).symm]
    · exact ⟨fun e => (separate _ _ _ _ eq e).elim,fun z => (eq z.1).elim⟩
  have inj : Function.Injective f := by
    rintro ⟨i,s⟩ ⟨j,t⟩ eq
    have ei : G.Adj (f (i,s)) (f (i,!s)) := (shape ..).mpr ⟨rfl,by cases s <;> simp⟩
    have same := ((shape (j,t) (i,!s)).mp (eq ▸ ei)).1
    change j=i at same; subst j
    refine Prod.ext (by rfl) ?_
    change s=t
    by_contra! diff
    exact ((shape (i,s) (i,t)).mpr ⟨rfl,diff⟩).ne eq
  obtain ⟨du,dv⟩ := HubStar.root_sizes G ht order cap uv six
  have full (i : Fin 3 × Bool) : G.degree (f i)=8 := by
    rcases i with ⟨i,s⟩; fin_cases i <;> cases s <;> first
      | exact du | exact dv | exact deg _ (fr af) _ (fr bf) ab | exact deg _ (fr bf) _ (fr af) ab.symm
      | exact deg _ (fr kf) _ (fr lf) edge | exact deg _ (fr lf) _ (fr kf) edge.symm
  apply full_matching_cut G ht order mass cap f inj shape full z w zw
  rintro ⟨i,s⟩
  by_cases e : i=0
  · subst i; have zz := roots z (mem_sdiff.mp zm).1; have ww := roots w (mem_sdiff.mp wm).1
    cases s <;> first | exact ⟨zz.1,ww.1⟩ | exact ⟨zz.2,ww.2⟩
  · exact ⟨iso z zm _ (other i s e),iso w wm _ (other i s e)⟩

#print axioms two_disjoint_edges_cut

/-- Whenever the residual graph of a counterexample contains at least two
edges and every residual degree is at most one, an endpoint of one of
those edges must have degree at most seven in the full graph. -/
theorem matching_needs_deficit (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ t,G.degree t≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 → 2≤(G.induce (R:Set V)).edgeFinset.card →
    (∀ t∈R,(G.neighborFinset t∩R).card≤1) →
    (¬∃ c : V → Bool,lossOn G univ c≤34) →
    ∃ x∈R,∃ y∈R,G.Adj x y ∧ G.degree x≤7 := by
  classical
  intro R six lo sparse bad
  have hi := ClawCut.at_most_two_residual_edges G sat order mass cap uv six bad
  have two := Nat.le_antisymm hi lo
  by_contra! no
  apply bad
  obtain ⟨c,cost⟩ := two_disjoint_edges_cut G sat.prop order mass cap uv six two sparse
    (fun x xm y ym e => Nat.le_antisymm (cap x) (no x xm y ym e))
  exact ⟨c,cost.trans (by decide)⟩

#print axioms matching_needs_deficit

end Erdos23AdjacentNine.MatchingFrame
