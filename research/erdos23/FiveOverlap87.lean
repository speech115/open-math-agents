import FourOverlap87
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

open Finset SimpleGraph Erdos23AdjacentNine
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
end Erdos23FiveOverlap
