import FourOverlap87
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

open Finset SimpleGraph Erdos23AdjacentNine
namespace Erdos23FiveOverlap

/-- A row records the neighbors in F, P, Q and the deficit from degree eight. -/
private structure StarRow where
  f : ℕ
  p : ℕ
  q : ℕ
  d : ℕ

private def starRows (d deg : ℕ) : List StarRow := do
  let p ← List.range 5
  let q ← List.range 5
  let t ← List.range (d+1)
  let used := p+q+t+deg
  if used≤8 ∧ 8-used≤5 ∧ 13+d+p*q≤16 then return ⟨8-used,p,q,t⟩ else failure

private abbrev compatible (d : ℕ) (a b : StarRow) : Prop :=
  a.f+b.f≤5 ∧ a.p+b.p≤4 ∧ a.q+b.q≤4 ∧ 13+d+a.p*a.q+b.p*b.q≤16 ∧ a.d+b.d≤d

private abbrev admiss (d : ℕ) (a b c l : StarRow) : Prop :=
  let sp := 13+d+a.p+b.p+c.p+l.p
  let sq := 13+d+a.q+b.q+c.q+l.q
  sp≤20 ∧ sq≤24 ∧ 20-sp+d≤4 ∧ 24-sq+d≤4 ∧ a.d+b.d+c.d+l.d=d

/-- P and Q have opposite colors. Both twin classes are colored opposite F. -/
private def starCharge (r : StarRow) (f k : Bool) :=
  (if k=f then r.f else 0)+(if k then r.q else r.p)

private def leafCharge (r : StarRow) (f center k : Bool) :=
  starCharge r f k + (if center=k then 1 else 0)

/-- Once F and the center are colored, the three leaves minimize independently. -/
private def starCost (d : Bool) (center : Bool) (a b c l : StarRow) :=
  (if d then 12 else 8)+starCharge a d center+
    min (leafCharge b d center false) (leafCharge b d center true)+
    min (leafCharge c d center false) (leafCharge c d center true)+
    min (leafCharge l d center false) (leafCharge l d center true)

private def starCheck (d : ℕ) : Bool :=
  (starRows d 3).all fun a =>
    let leaves := (starRows d 1).filter fun b => decide (compatible d a b)
    leaves.all fun b => leaves.all fun c => leaves.all fun l =>
      !(decide (admiss d a b c l)) || [false,true].any fun f =>
        [false,true].any fun k => decide (starCost f k a b c l≤17)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem star_checked (d : ℕ) (h : d=2 ∨ d=3) : starCheck d=true := by
  rcases h with rfl|rfl <;> decide +kernel

private theorem in_rows (d deg : ℕ) (a : StarRow) (p : a.p≤4) (q : a.q≤4) (dt : a.d≤d)
    (f : a.f≤5) (eq : a.f+a.p+a.q+a.d+deg=8) (rect : 13+d+a.p*a.q≤16) : a∈starRows d deg := by
  have u : a.p+a.q+a.d+deg≤8 := by omega
  have rem : 8-(a.p+a.q+a.d+deg)=a.f := by omega
  unfold starRows
  apply List.mem_flatMap.mpr; refine ⟨a.p,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_flatMap.mpr; refine ⟨a.q,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_flatMap.mpr; refine ⟨a.d,List.mem_range.mpr (by omega),?_⟩
  dsimp only; rw [if_pos ⟨u,rem ▸ f,rect⟩,rem]; exact List.mem_singleton.mpr rfl

private theorem star_colors (d : ℕ) (a b c l : StarRow) (hd : d=2 ∨ d=3)
    (ra : a∈starRows d 3) (rb : b∈starRows d 1) (rc : c∈starRows d 1) (rl : l∈starRows d 1)
    (ab : compatible d a b) (ac : compatible d a c) (al : compatible d a l)
    (global : admiss d a b c l) : ∃ f k, starCost f k a b c l≤17 := by
  have h := star_checked d hd
  unfold starCheck at h
  have ha := List.all_eq_true.mp h a ra
  have hb := List.all_eq_true.mp ha b (List.mem_filter.mpr ⟨rb,decide_eq_true ab⟩)
  have hc := List.all_eq_true.mp hb c (List.mem_filter.mpr ⟨rc,decide_eq_true ac⟩)
  have hl := List.all_eq_true.mp hc l (List.mem_filter.mpr ⟨rl,decide_eq_true al⟩)
  simp only [decide_eq_true global,Bool.not_true,Bool.false_or] at hl
  obtain ⟨f,_,hf⟩ := List.any_eq_true.mp hl
  obtain ⟨k,_,hk⟩ := List.any_eq_true.mp hf
  exact ⟨f,k,of_decide_eq_true hk⟩

end Erdos23FiveOverlap

open scoped Classical

namespace Erdos23FiveOverlap
variable {V : Type*} [Fintype V] (G : SimpleGraph V) (B : FiveHighParts V)

private noncomputable def inc (x y : V) : ℕ := if G.Adj x y then 1 else 0

private theorem rowDegree (T : Finset V) (x : V) :
    FiveHighParts.attachments G T x=∑ y∈T, inc G x y := by
  classical
  have filt : T.filter (G.Adj x)=G.neighborFinset x∩T := by ext; simp [and_comm]
  simp [inc,FiveHighParts.attachments,filt]

/-- The sum of the residual row degrees counts each induced edge twice. -/
private theorem induced_volume (T : Finset V) :
    (∑ x∈T, FiveHighParts.attachments G T x)=2*(G.induce (T : Set V)).edgeFinset.card := by
  classical
  let H := G.induce (T : Set V)
  have degree (x : (T : Set V)) : H.degree x=FiveHighParts.attachments G T x := by
    let emb := Function.Embedding.subtype (· ∈ (T : Set V))
    have mapped : (H.neighborFinset x).map emb=G.neighborFinset x.val∩T := by
      ext z
      constructor
      · intro h
        obtain ⟨y,hy,rfl⟩ := mem_map.mp h
        exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((H.mem_neighborFinset _ _).mp hy),y.prop⟩
      · intro h
        obtain ⟨nz,tz⟩ := mem_inter.mp h
        exact mem_map.mpr ⟨⟨z,tz⟩,(H.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp nz),rfl⟩
    simpa only [card_map,H.card_neighborFinset_eq_degree,FiveHighParts.attachments] using congrArg card mapped
  have h := H.sum_degrees_eq_twice_card_edges
  simp only [degree] at h
  change (∑ x : T, FiveHighParts.attachments G T x.val)=2*H.edgeFinset.card at h
  rwa [Finset.sum_coe_sort] at h

private theorem internal_upper (T : Finset V) (color : V → Bool) :
    lossOn G T color≤2*(G.induce (T : Set V)).edgeFinset.card := by
  classical
  rw [← induced_volume]
  apply sum_le_sum; intro x _
  rw [rowDegree]
  change (∑ y∈T, if G.Adj x y ∧ color x=color y then 1 else 0)≤_
  apply sum_le_sum; intro y _; by_cases h : G.Adj x y <;> by_cases same : color x=color y <;> simp [inc,h,same]

/-- For either color of the common block, minimize the cost at each
residual vertex independently, charging every internal edge as a loss. -/
private theorem greedy (ok : B.Valid G) (m : B.F.card=5) (p4 : B.P.card=4) (q4 : B.Q.card=4)
    (side : Bool) :
    ∃ color : V → Bool, lossOn G univ color≤2*(G.induce (B.K : Set V)).edgeFinset.card+
      2*((if side then 12 else 8)+∑ t∈B.K,
        min (FiveHighParts.attachments G B.P t+(if side then 0 else FiveHighParts.attachments G B.F t))
            (FiveHighParts.attachments G B.Q t+(if side then FiveHighParts.attachments G B.F t else 0))) := by
  classical
  let n := FiveHighParts.attachments G
  let l (t : V) := n B.P t+(if side then 0 else n B.F t)
  let r (t : V) := n B.Q t+(if side then n B.F t else 0)
  let k (t : V) := decide (r t≤l t)
  have term (t) :
      (if k t=side then 1 else 0)*(G.neighborFinset t∩B.F).card+
      (if k t=false then 1 else 0)*(G.neighborFinset t∩B.P).card+
      (if k t=true then 1 else 0)*(G.neighborFinset t∩B.Q).card=min (l t) (r t) := by
    by_cases choose : r t≤l t
    · rw [min_eq_right choose]; have h : k t=true := decide_eq_true choose
      cases side <;> simp [h,r,n,FiveHighParts.attachments,Nat.add_comm]
    · rw [min_eq_left (by omega : l t≤r t)]; have h : k t=false := decide_eq_false choose
      cases side <;> simp [h,l,n,FiveHighParts.attachments,Nat.add_comm]
  obtain ⟨color,e⟩ := B.realize G ok side true (!side) (!side) k
  have fixed : (3*((if (!side)=side then 1 else 0)*B.F.card+(if (!side)=false then 1 else 0)*B.P.card)+
      2*((if (!side)=side then 1 else 0)*B.F.card+(if (!side)=true then 1 else 0)*B.Q.card))=
      (if side then 12 else 8) := by cases side <;> simp [m,p4,q4]
  have eq : B.score G side true (!side) (!side) k=lossOn G B.K k+
      2*((if side then 12 else 8)+∑ t∈B.K, min (l t) (r t)) := by
    simp only [FiveHighParts.score,Bool.true_eq_false,if_false,zero_mul,zero_add,term,fixed]
  refine ⟨color,?_⟩
  rw [e,eq]; exact Nat.add_le_add_right (internal_upper G B.K k) _

private abbrev Weight := ℕ × ℕ
private def weights : List Weight :=
  (List.range 5).map (fun i => (i,0)) ++ (List.range 5).map (fun i => (0,i))
private def possible (a b : Weight) : ℕ :=
  if a.1+a.2≤3 ∧ b.1+b.2≤3 ∧ a.1+b.1≤4 ∧ a.2+b.2≤4 then 1 else 0

private def pairs (a b c d : Weight) := possible a b+possible a c+possible a d+
  possible b c+possible b d+possible c d

/-- Four one-sided weights totaling (4,8) allow at most one residual edge
whose endpoints both have positive remaining degree. -/
private theorem weight_bound (a b c d : Weight)
    (ha : a∈weights) (hb : b∈weights) (hc : c∈weights) (hd : d∈weights)
    (p : a.1+b.1+c.1+d.1=4) (q : a.2+b.2+c.2+d.2=8) : pairs a b c d≤1 := by
  have cert : (weights.all fun i => weights.all fun j => weights.all fun k => weights.all fun l =>
    decide (i.1+j.1+k.1+l.1=4 → i.2+j.2+k.2+l.2=8 → pairs i j k l≤1))=true := by decide +kernel
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp cert a ha) b hb) c hc) d hd
  exact of_decide_eq_true h p q

private theorem few_edges (T : Finset V) (cardT : T.card=4) (w : V → Weight)
    (mem : ∀ x∈T, w x∈weights) (p : (∑ x∈T, (w x).1)=4) (q : (∑ x∈T, (w x).2)=8)
    (bound : ∀ x∈T, ∀ y∈T, inc G x y≤possible (w x) (w y)) :
    (G.induce (T : Set V)).edgeFinset.card≤1 := by
  classical
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,parts⟩ := Finset.card_eq_four.mp cardT
  have sum4 (h : V → ℕ) : (∑ t∈T, h t)=h a+h b+h c+h d := by
    rw [parts]; simp [ab,ac,ad,bc,bd,cd,Nat.add_assoc]
  have ma : a∈T := parts ▸ by simp
  have mb : b∈T := parts ▸ by simp
  have mc : c∈T := parts ▸ by simp
  have md : d∈T := parts ▸ by simp
  rw [sum4] at p q
  have num := weight_bound _ _ _ _ (mem a ma) (mem b mb) (mem c mc) (mem d md) p q
  unfold pairs at num
  have vol := induced_volume G T
  simp only [rowDegree,sum4] at vol
  have symm (x y) : inc G y x=inc G x y := by simp only [inc,G.adj_comm y x]
  have diag (x) : inc G x x=0 := by simp [inc]
  rw [diag a,diag b,diag c,diag d,symm a b,symm a c,symm a d,symm b c,symm b d,symm c d] at vol
  have b₁ := bound a ma b mb; have b₂ := bound a ma c mc; have b₃ := bound a ma d md
  have b₄ := bound b mb c mc; have b₅ := bound b mb d md; have b₆ := bound c mc d md
  omega

/-- In the five-overlap triple/pair configuration, at most two edges
among the four residual vertices suffice for a seventeen-edge cut. -/
theorem two_residual_edges_cut (ok : B.Valid G) (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9) (m : B.F.card=5)
    (two : (G.induce (B.K : Set V)).edgeFinset.card≤2) : ∃ c : V → Bool, lossOn G univ c≤34 := by
  classical
  by_contra bad
  have adm := B.admissible G ok ht order mass cap bad
  let g := (G.induce (B.K : Set V)).edgeFinset.card
  let d := FiveHighParts.deficit G
  let e := B.crossEdges G
  let f := FiveHighParts.attachments G B.F
  let p := FiveHighParts.attachments G B.P
  let q := FiveHighParts.attachments G B.Q
  have notThin : 8≤2*g+d B.K := by
    by_contra! small; exact bad (B.sparse_remainder_cut G ok ht order mass cap m (Or.inr (by change 2*g+d B.K≤7; omega)))
  have p4 : B.P.card=4 := by have h := adm.side; omega
  have q4 : B.Q.card=4 := adm.otherSide.trans p4
  have k4 : B.K.card=4 := by have h := adm.remainder; omega
  have left := adm.leftBudget; have right := adm.rightBudget
  rw [m] at left right
  change d B.P+d B.K+0≤4 at left
  change d B.Q+d B.K+0≤4 at right
  change g≤2 at two
  have g2 : g=2 := by omega
  have dk : d B.K=4 := by omega
  have balance := adm.edgeBalance
  rw [m,induced_volume] at balance
  change 2*e+16*5=100+2*g+2*d B.K at balance
  have e16 : e=16 := by omega
  have sp := adm.leftDegree; rw [p4] at sp; change d B.P+e+(∑ x∈B.K, p x)=5*4 at sp
  have sq := adm.rightDegree; rw [q4] at sq; change d B.Q+e+(∑ x∈B.K, q x)=6*4 at sq
  have sf := adm.commonDegree; rw [m] at sf; change d B.F+(∑ x∈B.K, f x)=3*5 at sf
  have total := adm.totalDeficit; change d B.F+d B.P+d B.Q+d B.K=7 at total
  have sumP : (∑ x∈B.K, p x)=4 := by omega
  have sumQ : (∑ x∈B.K, q x)=8 := by omega
  have sumF : (∑ x∈B.K, f x)=12 := by omega
  have separate (x : V) : p x=0 ∨ q x=0 := by
    have h := adm.missing x; rw [p4,q4] at h
    change e+p x*q x≤4*4 at h
    exact Nat.mul_eq_zero.mp (by omega)
  obtain ⟨c₀,h₀⟩ := greedy G B ok m p4 q4 false
  obtain ⟨c₁,h₁⟩ := greedy G B ok m p4 q4 true
  simp only [Bool.false_eq_true,if_false,if_true,add_zero] at h₀ h₁
  change lossOn G univ c₀≤2*g+2*(8+∑ x∈B.K, min (p x+f x) (q x)) at h₀
  change lossOn G univ c₁≤2*g+2*(12+∑ x∈B.K, min (p x) (q x+f x)) at h₁
  have big (c : V → Bool) : 34<lossOn G univ c := by by_contra! h; exact bad ⟨c,h⟩
  have v₀ := big c₀; have v₁ := big c₁
  have le₀ (x : V) (_ : x∈B.K) : min (p x+f x) (q x)≤q x := min_le_right _ _
  have le₁ (x : V) (_ : x∈B.K) : min (p x) (q x+f x)≤p x := min_le_left _ _
  have s₀ := Finset.sum_le_sum le₀; have s₁ := Finset.sum_le_sum le₁
  have eq₀ := (Finset.sum_eq_sum_iff_of_le le₀).mp (by omega)
  have eq₁ := (Finset.sum_eq_sum_iff_of_le le₁).mp (by omega)
  have lower (x : V) (hx : x∈B.K) : p x+q x≤f x := by
    have a := (eq₀ x hx).symm.trans_le (min_le_left _ _)
    have b := (eq₁ x hx).symm.trans_le (min_le_right _ _)
    rcases separate x with h|h <;> omega
  have exactRow := (Finset.sum_eq_sum_iff_of_le lower).mp (by rw [sum_add_distrib,sumP,sumQ,sumF])
  let w (x : V) : Weight := (p x,q x)
  have inRange (x : V) : p x≤4 ∧ q x≤4 :=
    ⟨(card_le_card (show G.neighborFinset x∩B.P⊆B.P from inter_subset_right)).trans_eq p4,
     (card_le_card (show G.neighborFinset x∩B.Q⊆B.Q from inter_subset_right)).trans_eq q4⟩
  have allowed (x : V) (_ : x∈B.K) : w x∈weights := by
    rcases separate x with hp|hq
    · apply List.mem_append_right; apply List.mem_map.mpr
      exact ⟨q x,List.mem_range.mpr (by have h := (inRange x).2; omega),by simp [w,hp]⟩
    · apply List.mem_append_left; apply List.mem_map.mpr
      exact ⟨p x,List.mem_range.mpr (by have h := (inRange x).1; omega),by simp [w,hq]⟩
  have short (x y : V) (hx : x∈B.K) (hy : y∈B.K) (adj : G.Adj x y) : p x+q x≤3 := by
    have localDeg := adm.localDegree x hx
    change 8-G.degree x+f x+p x+q x+FiveHighParts.attachments G B.K x=8 at localDeg
    have pos : 0<FiveHighParts.attachments G B.K x := Finset.card_pos.mpr
      ⟨y,Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr adj,hy⟩⟩
    have row := exactRow x hx
    omega
  have bound (x : V) (hx : x∈B.K) (y : V) (hy : y∈B.K) : inc G x y≤possible (w x) (w y) := by
    by_cases edge : G.Adj x y
    · have h := adm.alongEdge x y edge; rw [p4,q4] at h
      have cond : p x+q x≤3 ∧ p y+q y≤3 ∧ p x+p y≤4 ∧ q x+q y≤4 :=
        ⟨short x y hx hy edge,short y x hy hx edge.symm,h.2.1,h.2.2.1⟩
      simpa only [inc,if_pos edge,possible,w,if_pos cond] using (Nat.le_refl 1)
    · simp [inc,edge]
  have endgame := few_edges G B.K k4 w allowed sumP sumQ bound
  change g≤1 at endgame
  omega

/-- The remaining five-high obstruction has three or four residual edges.
For each edge count the cross-edge balance also restricts its degree deficit. -/
theorem residual_frontier (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (five : (univ.filter (fun x => G.degree x=9)).card=5)
    (bad : ¬∃ c : V → Bool, lossOn G univ c≤34) :
    ∃ T : FiveHighParts V, T.Valid G ∧ T.Admissible G ∧ T.F.card=5 ∧
      let g := (G.induce (T.K : Set V)).edgeFinset.card
      let d := FiveHighParts.deficit G T.K
      T.crossEdges G=10+g+d ∧ ((g=3 ∧ 2≤d ∧ d≤3) ∨ (g=4 ∧ d≤2)) := by
  classical
  obtain ⟨T,ok,adm,m,hard⟩ := Erdos23FourOverlap.remaining_overlap_five G ht order mass cap five bad
  refine ⟨T,ok,adm,m,?_⟩
  let H := G.induce (T.K : Set V)
  let g := H.edgeFinset.card
  let d := FiveHighParts.deficit G T.K
  let e := T.crossEdges G
  change e=10+g+d ∧ ((g=3 ∧ 2≤d ∧ d≤3) ∨ (g=4 ∧ d≤2))
  change 8≤2*g+d at hard
  have lo : 3≤g := by by_contra! h; exact bad (two_residual_edges_cut G T ok ht order mass cap m (by change g≤2; omega))
  have k4 : T.K.card=4 := by have h := adm.remainder; omega
  have ord : Fintype.card (T.K : Set V)=4 := by rw [← Set.toFinset_card]; simpa using k4
  have tri : H.CliqueFree 3 := (SimpleGraph.cliqueFree_induce_iff G (T.K : Set V) 3).mpr ht.cliqueFreeOn
  have hi := tri.card_edgeFinset_le (r:=2)
  dsimp only at hi; rw [ord] at hi; change g≤4 at hi
  have p4 : T.P.card=4 := by have h := adm.side; omega
  have q4 := adm.otherSide.trans p4
  obtain ⟨x,_⟩ := Finset.card_pos.mp (show 0<T.K.card by omega)
  have mx := adm.missing x; rw [p4,q4] at mx; change e+_≤4*4 at mx
  have balance := adm.edgeBalance; rw [m,induced_volume] at balance
  change 2*e+16*5=100+2*g+2*d at balance
  omega

#print axioms two_residual_edges_cut
#print axioms residual_frontier
/-- In a four-cycle the two missing edges form a perfect matching. -/
private theorem four_pattern (i j k l m n : ℕ)
    (hi : i≤1) (hj : j≤1) (hk : k≤1) (hl : l≤1) (hm : m≤1) (hn : n≤1)
    (sum : i+j+k+l+m+n=4)
    (t₁ : i+j+l≤2) (t₂ : i+k+m≤2) (t₃ : j+k+n≤2) (t₄ : l+m+n≤2) :
    (i=0 ∧ n=0 ∧ j=1 ∧ k=1 ∧ l=1 ∧ m=1) ∨
    (j=0 ∧ m=0 ∧ i=1 ∧ k=1 ∧ l=1 ∧ n=1) ∨
    (k=0 ∧ l=0 ∧ i=1 ∧ j=1 ∧ m=1 ∧ n=1) := by
  interval_cases i <;> interval_cases j <;> interval_cases k <;> omega

private structure Cycle (G : SimpleGraph V) (T : Finset V) where
  a : V
  b : V
  c : V
  d : V
  vertices : T={a,b,c,d}
  ab : a≠b
  ac : a≠c
  ad : a≠d
  bc : b≠c
  bd : b≠d
  cd : c≠d
  across : G.Adj a c ∧ G.Adj a d ∧ G.Adj b c ∧ G.Adj b d
  within : ¬G.Adj a b ∧ ¬G.Adj c d

private theorem cycle_of_four (T : Finset V) (order : T.card=4) (ht : G.CliqueFree 3)
    (four : (G.induce (T : Set V)).edgeFinset.card=4) : Nonempty (Cycle G T) := by
  classical
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,parts⟩ := Finset.card_eq_four.mp order
  have sum4 (h : V → ℕ) : (∑ t∈T, h t)=h a+h b+h c+h d := by
    rw [parts]; simp [ab,ac,ad,bc,bd,cd,Nat.add_assoc]
  have vol := induced_volume G T
  simp only [four,rowDegree,sum4] at vol
  have symm (x y) : inc G y x=inc G x y := by simp only [inc,G.adj_comm y x]
  have diag (x) : inc G x x=0 := by simp [inc]
  rw [diag a,diag b,diag c,diag d,symm a b,symm a c,symm a d,symm b c,symm b d,symm c d] at vol
  have one (x y : V) : inc G x y≤1 := by unfold inc; split <;> decide
  have tri (x y z : V) : inc G x y+inc G x z+inc G y z≤2 := by
    have no : ¬(G.Adj x y ∧ G.Adj x z ∧ G.Adj y z) :=
      fun h => ht _ (SimpleGraph.is3Clique_triple_iff.mpr h)
    by_cases h : G.Adj x y <;> by_cases j : G.Adj x z <;> by_cases k : G.Adj y z <;> simp_all [inc]
  have eq0 (x y : V) : inc G x y=0 ↔ ¬G.Adj x y := by simp [inc]
  have eq1 (x y : V) : inc G x y=1 ↔ G.Adj x y := by simp [inc]
  have shapes := four_pattern _ _ _ _ _ _ (one a b) (one a c) (one a d) (one b c) (one b d) (one c d)
    (by omega) (tri a b c) (tri a b d) (tri a c d) (tri b c d)
  simp only [eq0,eq1] at shapes
  rcases shapes with ⟨nab,ncd,hac,had,hbc,hbd⟩|⟨nac,nbd,hab,had,hbc,hcd⟩|⟨nad,nbc,hab,hac,hbd,hcd⟩
  · exact ⟨⟨a,b,c,d,parts,ab,ac,ad,bc,bd,cd,⟨hac,had,hbc,hbd⟩,nab,ncd⟩⟩
  · exact ⟨⟨a,c,b,d,by rw [parts]; ext; simp only [mem_insert,mem_singleton]; tauto,
      ac,ab,ad,bc.symm,cd,bd,⟨hab,had,hbc.symm,hcd⟩,nac,nbd⟩⟩
  · exact ⟨⟨a,d,b,c,by rw [parts]; ext; simp only [mem_insert,mem_singleton]; tauto,
      ad,ab,ac,bd.symm,cd.symm,bc,⟨hab,hac,hbd.symm,hcd.symm⟩,nad,nbc⟩⟩

private theorem cycle_coloring (ok : B.Valid G) (m : B.F.card=5) (C : Cycle G B.K)
    (qa : FiveHighParts.attachments G B.Q C.a=0) (qb : FiveHighParts.attachments G B.Q C.b=0)
    (pc : FiveHighParts.attachments G B.P C.c=0) (pd : FiveHighParts.attachments G B.P C.d=0)
    (common : FiveHighParts.attachments G B.F C.c+FiveHighParts.attachments G B.F C.d≤4) :
    ∃ color : V → Bool, lossOn G univ color≤28 := by
  classical
  let paint (x : V) := decide (x=C.a ∨ x=C.b)
  have pa : paint C.a=true := by simp [paint]
  have pb : paint C.b=true := by simp [paint]
  have sc : paint C.c=false := by simp [paint,C.ac.symm,C.bc.symm]
  have sd : paint C.d=false := by simp [paint,C.ad.symm,C.bd.symm]
  have sum4 (h : V → ℕ) : (∑ t∈B.K, h t)=h C.a+h C.b+h C.c+h C.d := by
    calc
      _ = ∑ t∈{C.a,C.b,C.c,C.d}, h t := congrArg (fun S => ∑ t∈S, h t) C.vertices
      _ = _ := by simp [C.ab,C.ac,C.ad,C.bc,C.bd,C.cd,Nat.add_assoc]
  have internal : lossOn G B.K paint=0 := by
    change (∑ x∈B.K, ∑ y∈B.K, if G.Adj x y ∧ paint x=paint y then 1 else 0)=0
    simp only [sum4,pa,pb,sc,sd]
    simp [C.within.1,C.within.2]
    exact ⟨fun h => C.within.1 h.symm,fun h => C.within.2 h.symm⟩
  obtain ⟨color,eq⟩ := B.realize G ok false true true false paint
  dsimp only [FiveHighParts.attachments] at qa qb pc pd common
  simp [FiveHighParts.score,internal,sum4,pa,pb,sc,sd,m,qa,qb,pc,pd] at eq
  exact ⟨color,by omega⟩

/-- Four residual edges force a cycle. In a putative obstruction its
opposite pairs have Q-neighbor counts zero and four, respectively. -/
theorem four_residual_edges_cut (ok : B.Valid G) (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9) (m : B.F.card=5)
    (four : (G.induce (B.K : Set V)).edgeFinset.card=4) :
    ∃ color : V → Bool, lossOn G univ color≤34 := by
  classical
  by_contra bad
  have adm := B.admissible G ok ht order mass cap bad
  have p4 : B.P.card=4 := by have h := adm.side; omega
  have q4 := adm.otherSide.trans p4
  have k4 : B.K.card=4 := by have h := adm.remainder; omega
  obtain ⟨C⟩ := cycle_of_four G B.K k4 ht four
  let f := FiveHighParts.attachments G B.F
  let p := FiveHighParts.attachments G B.P
  let q := FiveHighParts.attachments G B.Q
  let D := FiveHighParts.deficit G
  let e := B.crossEdges G
  have sum4 (h : V → ℕ) : (∑ t∈B.K, h t)=h C.a+h C.b+h C.c+h C.d := by
    calc
      _ = ∑ t∈{C.a,C.b,C.c,C.d}, h t := congrArg (fun S => ∑ t∈S, h t) C.vertices
      _ = _ := by simp [C.ab,C.ac,C.ad,C.bc,C.bd,C.cd,Nat.add_assoc]
  have edge (x y : V) (xy : G.Adj x y) :
      f x+f y≤5 ∧ q x+q y≤4 ∧ e+p x*q x+p y*q y≤16 := by
    have h := adm.alongEdge x y xy; rw [m,p4,q4] at h
    exact ⟨h.1,h.2.2.1,h.2.2.2⟩
  obtain ⟨ac,ad,bc,bd⟩ := C.across
  obtain ⟨fac,qac,pac⟩ := edge _ _ ac
  obtain ⟨fad,qad,_⟩ := edge _ _ ad
  obtain ⟨fbc,qbc,_⟩ := edge _ _ bc
  obtain ⟨fbd,qbd,pbd⟩ := edge _ _ bd
  have bal := adm.edgeBalance; rw [m,induced_volume,four] at bal
  change 2*e+16*5=100+2*4+2*D B.K at bal
  have es : e=14+D B.K := by omega
  have left := adm.leftDegree; rw [p4,sum4] at left
  change D B.P+e+(p C.a+p C.b+p C.c+p C.d)=20 at left
  have right := adm.rightDegree; rw [q4,sum4] at right
  change D B.Q+e+(q C.a+q C.b+q C.c+q C.d)=24 at right
  have common := adm.commonDegree; rw [m,sum4] at common
  change D B.F+(f C.a+f C.b+f C.c+f C.d)=15 at common
  have total := adm.totalDeficit; change D B.F+D B.P+D B.Q+D B.K=7 at total
  have equalA : q C.a=q C.b := by omega
  have equalC : q C.c=q C.d := by omega
  have full : q C.a+q C.c=4 := by omega
  have emptySide : q C.a=0 ∨ q C.c=0 := by
    by_contra! pos
    have prod (x : V) (hx : 0<q x) : p x≤p x*q x := by
      simpa only [Nat.mul_one] using (Nat.mul_le_mul_left (p x) hx)
    have a := prod C.a (by omega); have b := prod C.b (by omega)
    have c := prod C.c (by omega); have d := prod C.d (by omega)
    omega
  have onFull (x y z : V) (hx : x∈B.K) (hy : y∈B.K) (hz : z∈B.K)
      (yz : y≠z) (xy : G.Adj x y) (xz : G.Adj x z) (qx : q x=4) : p x=0 ∧ f x≤2 := by
    have miss := adm.missing x; rw [p4,q4] at miss
    change e+p x*q x≤16 at miss; rw [qx] at miss
    have nbr : 2≤FiveHighParts.attachments G B.K x := by
      have sub : {y,z}⊆G.neighborFinset x∩B.K := insert_subset (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy,hy⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xz,hz⟩))
      simpa only [card_pair yz,FiveHighParts.attachments] using card_le_card sub
    have loc := adm.localDegree x hx
    change 8-G.degree x+f x+p x+q x+FiveHighParts.attachments G B.K x=8 at loc
    constructor <;> omega
  have ma : C.a∈B.K := (congrArg (fun S : Finset V => C.a∈S) C.vertices).mpr (by simp)
  have mb : C.b∈B.K := (congrArg (fun S : Finset V => C.b∈S) C.vertices).mpr (by simp)
  have mc : C.c∈B.K := (congrArg (fun S : Finset V => C.c∈S) C.vertices).mpr (by simp)
  have md : C.d∈B.K := (congrArg (fun S : Finset V => C.d∈S) C.vertices).mpr (by simp)
  rcases emptySide with qa|qc
  · obtain ⟨pc,fc⟩ := onFull C.c C.a C.b mc ma mb C.ab ac.symm bc.symm (by omega)
    obtain ⟨pd,fd⟩ := onFull C.d C.a C.b md ma mb C.ab ad.symm bd.symm (by omega)
    obtain ⟨color,h⟩ := cycle_coloring G B ok m C qa (equalA.symm.trans qa) pc pd (by change f C.c+f C.d≤4; omega)
    exact bad ⟨color,by omega⟩
  · obtain ⟨pa,fa⟩ := onFull C.a C.c C.d ma mc md C.cd ac ad (by omega)
    obtain ⟨pb,fb⟩ := onFull C.b C.c C.d mb mc md C.cd bc bd (by omega)
    let swap : Cycle G B.K := ⟨C.c,C.d,C.a,C.b,C.vertices.trans (by ext; simp only [mem_insert,mem_singleton]; tauto),
      C.cd,C.ac.symm,C.bc.symm,C.ad.symm,C.bd.symm,C.ab,⟨ac.symm,bc.symm,ad.symm,bd.symm⟩,C.within.2,C.within.1⟩
    obtain ⟨color,h⟩ := cycle_coloring G B ok m swap qc (equalC.symm.trans qc) pa pb (by change f C.a+f C.b≤4; omega)
    exact bad ⟨color,by omega⟩

/-- A remaining five-high obstruction has exactly three residual edges. -/
theorem three_edges_necessary (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (five : (univ.filter (fun x => G.degree x=9)).card=5)
    (bad : ¬∃ c : V → Bool, lossOn G univ c≤34) :
    ∃ T : FiveHighParts V, T.Valid G ∧ T.Admissible G ∧ T.F.card=5 ∧
      (G.induce (T.K : Set V)).edgeFinset.card=3 ∧
      (FiveHighParts.deficit G T.K=2 ∨ FiveHighParts.deficit G T.K=3) := by
  obtain ⟨T,ok,adm,m,_,opts⟩ := residual_frontier G ht order mass cap five bad
  rcases opts with ⟨g,lo,hi⟩|⟨g,_⟩
  · exact ⟨T,ok,adm,m,g,by omega⟩
  · exact (bad (four_residual_edges_cut G T ok ht order mass cap m g)).elim

#print axioms four_residual_edges_cut
#print axioms three_edges_necessary
private structure Star (G : SimpleGraph V) (T : Finset V) where
  a : V
  b : V
  c : V
  d : V
  vertices : T={a,b,c,d}
  ab : a≠b
  ac : a≠c
  ad : a≠d
  bc : b≠c
  bd : b≠d
  cd : c≠d
  spokes : G.Adj a b ∧ G.Adj a c ∧ G.Adj a d
  leaves : ¬G.Adj b c ∧ ¬G.Adj b d ∧ ¬G.Adj c d

private theorem centers_of_bits : ∀ i j k l m n : Bool,
    (if i then 1 else 0)+(if j then 1 else 0)+(if k then 1 else 0)+
      (if l then 1 else 0)+(if m then 1 else 0)+(if n then 1 else 0)=3 →
    ¬(i=true ∧ n=true) → ¬(j=true ∧ m=true) → ¬(k=true ∧ l=true) →
    ¬(i=true ∧ j=true ∧ l=true) → ¬(i=true ∧ k=true ∧ m=true) →
    ¬(j=true ∧ k=true ∧ n=true) → ¬(l=true ∧ m=true ∧ n=true) →
    (i=true ∧ j=true ∧ k=true) ∨ (i=true ∧ l=true ∧ m=true) ∨
    (j=true ∧ l=true ∧ n=true) ∨ (k=true ∧ m=true ∧ n=true) := by
  intro i j k l m n
  cases i <;> cases j <;> cases k <;> cases l <;> cases m <;> cases n <;> simp

private theorem star_shape (adm : B.Admissible G) (ht : G.CliqueFree 3) (m : B.F.card=5)
    (three : (G.induce (B.K : Set V)).edgeFinset.card=3) : Nonempty (Star G B.K) := by
  classical
  have k4 : B.K.card=4 := by have h := adm.remainder; omega
  have p4 : B.P.card=4 := by have h := adm.side; omega
  have q4 := adm.otherSide.trans p4
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,parts⟩ := Finset.card_eq_four.mp k4
  have sum4 (h : V → ℕ) : (∑ t∈B.K, h t)=h a+h b+h c+h d := by
    rw [parts]; simp [ab,ac,ad,bc,bd,cd,Nat.add_assoc]
  let f := FiveHighParts.attachments G B.F
  let q := FiveHighParts.attachments G B.Q
  let D := FiveHighParts.deficit G
  let e := B.crossEdges G
  have bal := adm.edgeBalance; rw [m,induced_volume,three] at bal
  change 2*e+16*5=100+2*3+2*D B.K at bal
  have right := adm.rightDegree; rw [q4,sum4] at right
  change D B.Q+e+(q a+q b+q c+q d)=24 at right
  have common := adm.commonDegree; rw [m,sum4] at common
  change D B.F+(f a+f b+f c+f d)=15 at common
  have total := adm.totalDeficit; change D B.F+D B.P+D B.Q+D B.K=7 at total
  have edges (x y : V) (xy : G.Adj x y) : f x+f y≤5 ∧ q x+q y≤4 := by
    have h := adm.alongEdge x y xy; rw [m,q4] at h
    exact ⟨h.1,h.2.2.1⟩
  have matching (x y z w : V) (xy : G.Adj x y) (zw : G.Adj z w)
      (sf : f x+f y+f z+f w=f a+f b+f c+f d)
      (sq : q x+q y+q z+q w=q a+q b+q c+q d) : False := by
    obtain ⟨hf,hq⟩ := edges x y xy; obtain ⟨jf,jq⟩ := edges z w zw; omega
  have h₁ : ¬(G.Adj a b ∧ G.Adj c d) := fun h => matching a b c d h.1 h.2 rfl rfl
  have h₂ : ¬(G.Adj a c ∧ G.Adj b d) := fun h => matching a c b d h.1 h.2 (by omega) (by omega)
  have h₃ : ¬(G.Adj a d ∧ G.Adj b c) := fun h => matching a d b c h.1 h.2 (by omega) (by omega)
  have vol := induced_volume G B.K; simp only [three,rowDegree,sum4] at vol
  have symm (x y) : inc G y x=inc G x y := by simp only [inc,G.adj_comm y x]
  have diag (x) : inc G x x=0 := by simp [inc]
  rw [diag a,diag b,diag c,diag d,symm a b,symm a c,symm a d,symm b c,symm b d,symm c d] at vol
  have count : inc G a b+inc G a c+inc G a d+inc G b c+inc G b d+inc G c d=3 := by omega
  have tri (x y z : V) : ¬(G.Adj x y ∧ G.Adj x z ∧ G.Adj y z) :=
    fun h => ht _ (SimpleGraph.is3Clique_triple_iff.mpr h)
  have t₁ := tri a b c; have t₂ := tri a b d; have t₃ := tri a c d; have t₄ := tri b c d
  have centers : (G.Adj a b ∧ G.Adj a c ∧ G.Adj a d) ∨ (G.Adj a b ∧ G.Adj b c ∧ G.Adj b d) ∨
      (G.Adj a c ∧ G.Adj b c ∧ G.Adj c d) ∨ (G.Adj a d ∧ G.Adj b d ∧ G.Adj c d) := by
    have h := centers_of_bits (decide (G.Adj a b)) (decide (G.Adj a c)) (decide (G.Adj a d))
      (decide (G.Adj b c)) (decide (G.Adj b d)) (decide (G.Adj c d))
    simp only [decide_eq_true_eq] at h
    exact h count h₁ h₂ h₃ t₁ t₂ t₃ t₄
  have leaf (x y z : V) (xy : G.Adj x y) (xz : G.Adj x z) : ¬G.Adj y z := fun yz => tri _ _ _ ⟨xy,xz,yz⟩
  rcases centers with ⟨i,j,k⟩|⟨i,j,k⟩|⟨i,j,k⟩|⟨i,j,k⟩
  · exact ⟨⟨a,b,c,d,parts,ab,ac,ad,bc,bd,cd,⟨i,j,k⟩,leaf _ _ _ i j,leaf _ _ _ i k,leaf _ _ _ j k⟩⟩
  · exact ⟨⟨b,a,c,d,parts.trans (by ext; simp [or_left_comm]),ab.symm,bc,bd,ac,ad,cd,
      ⟨i.symm,j,k⟩,leaf _ _ _ i.symm j,leaf _ _ _ i.symm k,leaf _ _ _ j k⟩⟩
  · exact ⟨⟨c,a,b,d,parts.trans (by ext; simp [or_left_comm]),ac.symm,bc.symm,cd,ab,ad,bd,
      ⟨i.symm,j.symm,k⟩,leaf _ _ _ i.symm j.symm,leaf _ _ _ i.symm k,leaf _ _ _ j.symm k⟩⟩
  · exact ⟨⟨d,a,b,c,parts.trans (by ext; simp [or_comm,or_left_comm]),ad.symm,bd.symm,cd.symm,ab,ac,bc,
      ⟨i.symm,j.symm,k.symm⟩,leaf _ _ _ i.symm j.symm,leaf _ _ _ i.symm k.symm,leaf _ _ _ j.symm k.symm⟩⟩

private noncomputable def starRow (x : V) : StarRow :=
  ⟨FiveHighParts.attachments G B.F x,FiveHighParts.attachments G B.P x,
   FiveHighParts.attachments G B.Q x,8-G.degree x⟩

omit [Fintype V] in
private theorem Star.sum4 {T : Finset V} (S : Star G T) (h : V → ℕ) :
    (∑ t∈T, h t)=h S.a+h S.b+h S.c+h S.d := by
  calc
    _ = ∑ t∈{S.a,S.b,S.c,S.d}, h t := congrArg (fun U => ∑ t∈U,h t) S.vertices
    _ = _ := by simp [S.ab,S.ac,S.ad,S.bc,S.bd,S.cd,Nat.add_assoc]

private theorem realize_star (ok : B.Valid G) (m : B.F.card=5) (p4 : B.P.card=4) (q4 : B.Q.card=4)
    (S : Star G B.K) (f k : Bool) :
    ∃ color : V → Bool, lossOn G univ color=2*starCost f k (starRow G B S.a)
      (starRow G B S.b) (starRow G B S.c) (starRow G B S.d) := by
  classical
  let r := starRow G B
  let leaf (x : V) := decide (leafCharge (r x) f k true≤leafCharge (r x) f k false)
  let paint (x : V) := if x=S.a then k else leaf x
  have pa : paint S.a=k := by simp [paint]
  have pl (x : V) (ne : x≠S.a) : paint x=leaf x := by simp [paint,ne]
  have best (x : V) : leafCharge (r x) f k (leaf x)=min (leafCharge (r x) f k false) (leafCharge (r x) f k true) := by
    by_cases h : leafCharge (r x) f k true≤leafCharge (r x) f k false
    · simp [leaf,h]
    · simp [leaf,h,min_eq_left (by omega : leafCharge (r x) f k false≤leafCharge (r x) f k true)]
  let edge (u v : V) : ℕ := if G.Adj u v ∧ paint u=paint v then 1 else 0
  have diag (u) : edge u u=0 := by simp [edge]
  have symm (u v) : edge v u=edge u v := by simp only [edge,G.adj_comm v u,show (paint v=paint u) ↔ (paint u=paint v) from eq_comm]
  have yes (v) (h : G.Adj S.a v) : edge S.a v=if k=paint v then 1 else 0 := by simp [edge,h,pa]
  have no (u v) (h : ¬G.Adj u v) : edge u v=0 := by simp [edge,h]
  have internal : lossOn G B.K paint=2*((if k=paint S.b then 1 else 0)+(if k=paint S.c then 1 else 0)+(if k=paint S.d then 1 else 0)) := by
    change (∑ u∈B.K, ∑ v∈B.K, edge u v)=_
    simp only [S.sum4 G]
    rw [diag S.a,diag S.b,diag S.c,diag S.d,symm S.a S.b,symm S.a S.c,symm S.a S.d,
      symm S.b S.c,symm S.b S.d,symm S.c S.d,no _ _ S.leaves.1,no _ _ S.leaves.2.1,no _ _ S.leaves.2.2,
      yes _ S.spokes.1,yes _ S.spokes.2.1,yes _ S.spokes.2.2]; omega
  obtain ⟨color,eq⟩ := B.realize G ok f true (!f) (!f) paint
  refine ⟨color,eq.trans ?_⟩
  have fixed : (3*((if (!f)=f then 1 else 0)*B.F.card+(if (!f)=false then 1 else 0)*B.P.card)+
      2*((if (!f)=f then 1 else 0)*B.F.card+(if (!f)=true then 1 else 0)*B.Q.card))=
      (if f then 12 else 8) := by cases f <;> simp [m,p4,q4]
  have term (t) :
      (if paint t=f then 1 else 0)*(G.neighborFinset t∩B.F).card+
      (if paint t=false then 1 else 0)*(G.neighborFinset t∩B.P).card+
      (if paint t=true then 1 else 0)*(G.neighborFinset t∩B.Q).card=starCharge (r t) f (paint t) := by
    cases h : paint t <;> cases f <;> simp [starCharge,r,starRow,FiveHighParts.attachments]
  change _ = 2*starCost f k (r S.a) (r S.b) (r S.c) (r S.d)
  simp only [FiveHighParts.score,Bool.true_eq_false,if_false,zero_mul,zero_add,term,fixed,internal,S.sum4 G,starCost,pa,
    pl _ S.ab.symm,pl _ S.ac.symm,pl _ S.ad.symm]
  rw [← best S.b,← best S.c,← best S.d]
  unfold leafCharge
  omega

private theorem star_cut (ok : B.Valid G) (adm : B.Admissible G) (ht : G.CliqueFree 3)
    (m : B.F.card=5) (three : (G.induce (B.K : Set V)).edgeFinset.card=3)
    (deficits : FiveHighParts.deficit G B.K=2 ∨ FiveHighParts.deficit G B.K=3) :
    ∃ color : V → Bool, lossOn G univ color≤34 := by
  classical
  obtain ⟨S⟩ := star_shape G B adm ht m three
  let r := starRow G B
  let d := FiveHighParts.deficit G B.K
  have p4 : B.P.card=4 := by have h := adm.side; omega
  have q4 := adm.otherSide.trans p4
  have bal := adm.edgeBalance; rw [m,induced_volume,three] at bal
  change 2*B.crossEdges G+16*5=100+2*3+2*d at bal
  have cross : B.crossEdges G=13+d := by omega
  obtain ⟨ab,ac,al⟩ := S.spokes; obtain ⟨bc,bl,cl⟩ := S.leaves
  have deg (x) : FiveHighParts.attachments G B.K x=inc G x S.a+inc G x S.b+inc G x S.c+inc G x S.d := by rw [rowDegree,S.sum4 G]
  have da : FiveHighParts.attachments G B.K S.a=3 := by rw [deg]; simp [inc,ab,ac,al]
  have db : FiveHighParts.attachments G B.K S.b=1 := by rw [deg]; simp [inc,ab.symm,bc,bl]
  have dc : FiveHighParts.attachments G B.K S.c=1 := by rw [deg]; simp [inc,ac.symm,G.adj_comm S.c S.b,bc,cl]
  have dl : FiveHighParts.attachments G B.K S.d=1 := by rw [deg]; simp [inc,al.symm,G.adj_comm S.d S.b,G.adj_comm S.d S.c,bl,cl]
  have mem (x : V) (h : x∈({S.a,S.b,S.c,S.d} : Finset V)) : x∈B.K :=
    (congrArg (fun U : Finset V => x∈U) S.vertices).mpr h
  have ma := mem S.a (by simp); have mb := mem S.b (by simp); have mc := mem S.c (by simp); have ml := mem S.d (by simp)
  have ds : (r S.a).d+(r S.b).d+(r S.c).d+(r S.d).d=d := (S.sum4 G (fun x => 8-G.degree x)).symm
  have row (x : V) (hx : x∈B.K) (j : ℕ) (degx : FiveHighParts.attachments G B.K x=j) (dx : (r x).d≤d) :
      r x∈starRows d j := by
    have bound (T : Finset V) : FiveHighParts.attachments G T x≤T.card := card_le_card inter_subset_right
    have h := adm.localDegree x hx; rw [degx] at h
    change (r x).d+(r x).f+(r x).p+(r x).q+j=8 at h
    have rect := adm.missing x; rw [cross,p4,q4] at rect
    exact in_rows d j _ ((bound B.P).trans_eq p4) ((bound B.Q).trans_eq q4) dx ((bound B.F).trans_eq m) (by omega) rect
  have pair (x : V) (hit : G.Adj S.a x) (dsum : (r S.a).d+(r x).d≤d) : compatible d (r S.a) (r x) := by
    have h := adm.alongEdge S.a x hit; rw [m,p4,q4,cross] at h
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,dsum⟩
  have regional : admiss d (r S.a) (r S.b) (r S.c) (r S.d) := by
    have p := adm.leftDegree; rw [cross,p4,S.sum4 G] at p
    have q := adm.rightDegree; rw [cross,q4,S.sum4 G] at q
    change FiveHighParts.deficit G B.P+(13+d)+((r S.a).p+(r S.b).p+(r S.c).p+(r S.d).p)=5*4 at p
    change FiveHighParts.deficit G B.Q+(13+d)+((r S.a).q+(r S.b).q+(r S.c).q+(r S.d).q)=6*4 at q
    have bp := adm.leftBudget; have bq := adm.rightBudget
    rw [m] at bp bq
    change FiveHighParts.deficit G B.P+d+0≤4 at bp; change FiveHighParts.deficit G B.Q+d+0≤4 at bq
    dsimp only [admiss]; exact ⟨by omega,by omega,by omega,by omega,ds⟩
  obtain ⟨f,k,small⟩ := star_colors d _ _ _ _ deficits (row _ ma _ da (by omega))
    (row _ mb _ db (by omega)) (row _ mc _ dc (by omega)) (row _ ml _ dl (by omega))
    (pair _ ab (by omega)) (pair _ ac (by omega)) (pair _ al (by omega)) regional
  obtain ⟨color,eq⟩ := realize_star G B ok m p4 q4 S f k
  change lossOn G univ color=2*starCost f k (r S.a) (r S.b) (r S.c) (r S.d) at eq
  exact ⟨color,by omega⟩

/-- Every triangle-free graph on 22 vertices with 87 edges, maximum degree
at most nine and exactly five vertices of degree nine has a cut losing at
most seventeen undirected edges. -/
theorem five_nines_cut_87 (ht : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=87) (cap : ∀ x, G.degree x≤9)
    (five : (univ.filter (fun x => G.degree x=9)).card=5) :
    ∃ color : V → Bool, lossOn G univ color≤34 := by
  by_contra bad
  obtain ⟨T,ok,adm,m,three,d⟩ := three_edges_necessary G ht order mass cap five bad
  exact bad (star_cut G T ok adm ht m three d)

#print axioms five_nines_cut_87
end Erdos23FiveOverlap
