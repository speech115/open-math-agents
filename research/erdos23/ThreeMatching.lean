import TreeOverlap

/-! Three disjoint edges on the six vertices outside the two root neighbourhoods.
Colour each pair independently. The rectangles of missing cross pairs give a
linear bound for its cheaper orientation in terms of the two degree deficits. -/

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.ThreeMatching

private def base (D : ℕ) := if D=4 then 2 else 4
private def slope (D : ℕ) := if D=3 then 1 else 2

private theorem bounds : ∀ D : Fin 5, ∀ a b x y : Fin 8,
    a.val+b.val≤7 → x.val+y.val≤7 → a.val+x.val≤7 → b.val+y.val≤7 →
    a.val*b.val+x.val*y.val+D.val≤23 →
    min (a.val+y.val) (b.val+x.val)≤base D.val+slope D.val*(14-a.val-b.val-x.val-y.val) := by
  intro D
  fin_cases D <;> decide +kernel

open private mask mask_add mask_disjoint mono loss_on_union neighbor_independent FiveHighParts.induced_volume from AdjacentNine
open private NineCover.proper from NineReroot
open private SixIsolateCut.rect SixIsolateCut.holes_sum from SixIsolateCut
open private DenseThirteen.holes from Thirteen
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

-- Remove one matching edge at a time. Only the orientation of that edge changes.
private theorem orient (R : Finset V) (a b d : V → ℕ) (k t : ℕ)
    (price : ∀ p∈R,∀ q∈R,G.Adj p q → min (a p+b q) (b p+a q)≤k+t*(d p+d q)) :
    ∀ S : Finset V,S⊆R → (∀ p∈S,(G.neighborFinset p∩S).card=1) →
    ∃ g : V → Bool,(∀ p∈S,∀ q∈S,G.Adj p q → g p≠g q) ∧
      2*(∑ p∈S,if g p then a p else b p)≤k*S.card+2*t*(∑ p∈S,d p) := by
  classical
  intro S
  induction S using Finset.strongInductionOn
  rename_i S ih
  case _ =>
    intro sub one
    rcases S.eq_empty_or_nonempty with rfl|⟨p,ps⟩
    · exact ⟨fun _ => false,by simp,by simp⟩
    obtain ⟨q,hq⟩ := card_eq_one.mp (one p ps)
    have qs' : q∈G.neighborFinset p∩S := hq ▸ mem_singleton_self q
    obtain ⟨pq,qs⟩ := mem_inter.mp qs'
    have e := (G.mem_neighborFinset _ _).mp pq
    have hp : G.neighborFinset q∩S={p} := by
      obtain ⟨z,hz⟩ := card_eq_one.mp (one q qs)
      have m : p∈G.neighborFinset q∩S := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e.symm,ps⟩
      rw [hz] at m; rwa [mem_singleton.mp m]
    let T := (S.erase p).erase q
    have qm : q∈S.erase p := mem_erase.mpr ⟨e.ne.symm,qs⟩
    have stay (z) : z∈T ↔ z≠q ∧ z≠p ∧ z∈S := by simp [T]
    have noP (z) (zm : z∈T) (edge : G.Adj p z) : False := by
      have m : z∈G.neighborFinset p∩S := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr edge,((stay z).mp zm).2.2⟩
      exact ((stay z).mp zm).1 (mem_singleton.mp (hq ▸ m))
    have noQ (z) (zm : z∈T) (edge : G.Adj q z) : False := by
      have m : z∈G.neighborFinset q∩S := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr edge,((stay z).mp zm).2.2⟩
      exact ((stay z).mp zm).2.1 (mem_singleton.mp (hp ▸ m))
    have ts : T⊆S := fun z zm => ((stay z).mp zm).2.2
    have lt : T⊂S := Finset.ssubset_iff_subset_ne.mpr ⟨ts,fun eq => ((stay p).mp (eq ▸ ps)).2.1 rfl⟩
    have rem (z) (zm : z∈T) : G.neighborFinset z∩T=G.neighborFinset z∩S := by
      ext y
      constructor
      · exact fun h => mem_inter.mpr ⟨(mem_inter.mp h).1,ts (mem_inter.mp h).2⟩
      · intro h
        have yz := ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1).symm
        exact mem_inter.mpr ⟨(mem_inter.mp h).1,(stay y).mpr ⟨fun eq => noQ z zm (eq ▸ yz),fun eq => noP z zm (eq ▸ yz),(mem_inter.mp h).2⟩⟩
    obtain ⟨g,proper,lo⟩ := ih T lt (ts.trans sub) (fun z zm => (congrArg card (rem z zm)).trans (one z (ts zm)))
    let side := decide (a p+b q≤b p+a q)
    let c (z : V) := if z=p then side else if z=q then !side else g z
    have cp : c p=side := by simp [c]
    have cq : c q= !side := by simp [c,e.ne.symm]
    have ct (z) (zm : z∈T) : c z=g z := by simp [c,((stay z).mp zm).1,((stay z).mp zm).2.1]
    have decomp (F : V → ℕ) : (∑ z∈S,F z)=(∑ z∈T,F z)+F q+F p := by
      rw [←sum_erase_add _ _ ps,←sum_erase_add _ _ qm]
    have size : S.card=T.card+2 := by have h := decomp (fun _ => 1); simpa using h
    refine ⟨c,?_,?_⟩
    · intro i hi j hj ij
      by_cases ip : i=p
      · subst i
        have jm : j∈G.neighborFinset p∩S := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ij,hj⟩
        have jq := mem_singleton.mp (hq ▸ jm)
        rw [jq,cp,cq]; cases side <;> decide
      by_cases iq : i=q
      · subst i
        have jm : j∈G.neighborFinset q∩S := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ij,hj⟩
        have jp := mem_singleton.mp (hp ▸ jm)
        rw [jp,cp,cq]; cases side <;> decide
      have it := (stay i).mpr ⟨iq,ip,hi⟩
      have jt := (stay j).mpr ⟨fun eq => noQ i it (eq ▸ ij.symm),fun eq => noP i it (eq ▸ ij.symm),hj⟩
      rw [ct i it,ct j jt]; exact proper i it j jt ij
    · have h := price p (sub ps) q (sub qs) e
      have pairCost : (if c q then a q else b q)+(if c p then a p else b p)=min (a p+b q) (b p+a q) := by
        by_cases cmp : a p+b q≤b p+a q <;> simp [cp,cq,side,cmp,Nat.min_def] <;> omega
      have eqT := sum_congr (s₁:=T) rfl fun z zm => congrArg (fun bit : Bool => if bit then a z else b z) (ct z zm)
      rw [decomp,decomp d,size,eqT,Nat.add_assoc,pairCost]
      nlinarith only [lo,h]

private theorem extend_orientation (ht : G.CliqueFree 3) {u v : V} (uv : G.Adj u v)
    (g : V → Bool) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let W := A∪B
    let R := Wᶜ
    (∀ x∈R,∀ y∈R,G.Adj x y → g x≠g y) →
    ∃ c : V → Bool, lossOn G univ c=2*(∑ x∈R,if g x then (mask G A x).card else (mask G B x).card) := by
  classical
  intro A B W R ok
  let c (x : V) := if x∈R then g x else decide (x∈A)
  have ab : Disjoint A B := by simpa [A,B,mask] using mask_disjoint G ht univ uv
  have ca (x) (xm : x∈A) : c x=true := by
    have h : x∈W := mem_union_left _ xm
    simp [c,R,h,xm]
  have cb (x) (xm : x∈B) : c x=false := by
    have h : x∈W := mem_union_right _ xm
    have na : x∉A := fun a => Finset.disjoint_left.mp ab a xm
    simp [c,R,h,na]
  have cr (x) (xm : x∈R) : c x=g x := if_pos xm
  have root := NineCover.proper G A B (fun x xm y ym => neighbor_independent G ht u x y xm ym)
    (fun x xm y ym => neighbor_independent G ht v x y xm ym)
  have cw (x) (xm : x∈W) : c x=decide (x∈A) := if_neg (fun h => (mem_compl.mp h) xm)
  have zero (S : Finset V) (proper : ∀ x∈S,∀ y∈S,G.Adj x y → c x≠c y) : lossOn G S c=0 := by
    exact sum_eq_zero fun x xm => sum_eq_zero fun y ym => if_neg (fun h => proper x xm y ym h.1 h.2)
  have zw := zero W (fun x xm y ym h => by rw [cw x xm,cw y ym]; exact root x xm y ym h)
  have zr := zero R (fun x xm y ym h => by rw [cr x xm,cr y ym]; exact ok x xm y ym h)
  have row (x) (xm : x∈R) : (∑ y∈W,mono G c x y)=if g x then (mask G A x).card else (mask G B x).card := by
    unfold mono
    rw [sum_boole,Nat.cast_id]
    cases gx : g x
    · change (W.filter _).card=(mask G B x).card
      congr 1; ext y
      by_cases a : y∈A
      · have b : y∉B := Finset.disjoint_left.mp ab a
        simp [mask,b,cr x xm,gx,ca y a]
      · by_cases b : y∈B
        · simp [mask,W,a,b,cr x xm,gx,cb y b]
        · simp [mask,W,a,b]
    · change (W.filter _).card=(mask G A x).card
      congr 1; ext y
      by_cases b : y∈B
      · have a : y∉A := fun h => Finset.disjoint_left.mp ab h b
        simp [mask,a,cr x xm,gx,cb y b]
      · by_cases a : y∈A
        · simp [mask,W,a,b,cr x xm,gx,ca y a]
        · simp [mask,W,a,b]
  have cut := loss_on_union G W R disjoint_compl_right c
  rw [show W∪R=univ from union_compl _,zw,zr,sum_congr rfl row] at cut
  exact ⟨c,by omega⟩


/-- The orientation bound is sixteen undirected edges for a perfect matching
among the six common nonneighbours. Maximality is unnecessary here. -/
theorem matching_cut (ht : G.CliqueFree 3)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let R := (A∪B)ᶜ
    R.card=6 → (∀ i∈R,(G.neighborFinset i∩R).card=1) →
    ∃ c : V → Bool,lossOn G univ c≤32 := by
  classical
  intro A B R six one
  let a (i : V) := (mask G A i).card
  let b (i : V) := (mask G B i).card
  let d (i : V) := 8-G.degree i
  let D := ∑ i∈R,d i
  let H := DenseThirteen.holes G A B
  have total := sum_congr (s₁:=(univ : Finset V)) rfl fun i _ => Nat.sub_add_cancel (cap i)
  rw [sum_add_distrib,G.sum_degrees_eq_twice_card_edges,mass,sum_const,card_univ,order,Nat.nsmul_eq_mul] at total
  have small : D≤4 := (sum_le_sum_of_subset (f:=d) (subset_univ R)).trans (by dsimp only [d]; omega)
  have vol := FiveHighParts.induced_volume G R
  change (∑ i∈R,(G.neighborFinset i∩R).card)=_ at vol
  rw [sum_congr rfl one,sum_const,six] at vol
  change 6=2*(G.induce (R:Set V)).edgeFinset.card at vol
  have edges : (G.induce (R:Set V)).edgeFinset.card=3 := by omega
  have ca : A.card≤8 := by simpa [A] using cap u
  have cb : B.card≤8 := by simpa [B] using cap v
  have data := SixFringe.root_pair_accounting G ht cap uv
  change (∑ x∈A,(B\G.neighborFinset x).card)+D+G.edgeFinset.card+(G.induce (R:Set V)).edgeFinset.card=A.card*B.card+8*R.card at data
  rw [←SixIsolateCut.holes_sum,mass,edges,six] at data
  have maxarea := Nat.mul_le_mul ca cb
  have budget : H.card+D≤23 := by dsimp only [H]; omega
  have sep : Disjoint A B := by simpa [A,B,mask] using mask_disjoint G ht univ uv
  have split (i) (im : i∈R) : a i+b i+d i=7 := by
    have t := mask_add G i (A∪B) R (show Disjoint (A∪B) R from disjoint_compl_right)
    rw [show (A∪B)∪R=univ from union_compl _,mask_add G i A B sep] at t
    change (G.neighborFinset i∩univ).card=a i+b i+(G.neighborFinset i∩R).card at t
    rw [inter_univ,G.card_neighborFinset_eq_degree,one i im] at t
    have := cap i
    dsimp only [d]; omega
  have price (p) (pr : p∈R) (q) (qr : q∈R) (pq : G.Adj p q) :
      min (a p+b q) (b p+a q)≤base D+slope D*(d p+d q) := by
    let box (x : V) := mask G A x ×ˢ mask G B x
    have h := card_le_card (union_subset (SixIsolateCut.rect G ht A B p) (SixIsolateCut.rect G ht A B q))
    change (box p∪box q).card≤H.card at h
    have dis : Disjoint (box p) (box q) := Finset.disjoint_left.mpr fun _ hx hy =>
      Finset.disjoint_left.mp (mask_disjoint G ht A pq) (mem_product.mp hx).1 (mem_product.mp hy).1
    rw [card_union_of_disjoint dis] at h
    simp only [box,card_product] at h
    change a p*b p+a q*b q≤H.card at h
    have side (K : Finset V) (w : V) (wm : w∈K) (kc : K.card≤8) (np : ¬G.Adj p w) (nq : ¬G.Adj q w) :
        (mask G K p).card+(mask G K q).card≤7 := by
      have inc (z) (no : ¬G.Adj z w) : mask G K z⊆K.erase w := fun t ht =>
        mem_erase.mpr ⟨fun eq => no (eq ▸ (G.mem_neighborFinset _ _).mp (mem_inter.mp ht).1),(mem_inter.mp ht).2⟩
      have le := card_le_card (union_subset (inc p np) (inc q nq))
      rw [card_union_of_disjoint (mask_disjoint G ht K pq),card_erase_of_mem wm] at le; omega
    have nA (i) (m : i∈R) (e : G.Adj i v) := (mem_compl.mp m) (mem_union_right A ((G.mem_neighborFinset _ _).mpr e.symm))
    have nB (i) (m : i∈R) (e : G.Adj i u) := (mem_compl.mp m) (mem_union_left B ((G.mem_neighborFinset _ _).mpr e.symm))
    have aa : a p+a q≤7 := side A v ((G.mem_neighborFinset _ _).mpr uv) ca (nA p pr) (nA q qr)
    have bb : b p+b q≤7 := side B u ((G.mem_neighborFinset _ _).mpr uv.symm) cb (nB p pr) (nB q qr)
    have sp := split p pr
    have sq := split q qr
    have cert := bounds ⟨D,by omega⟩ ⟨a p,by omega⟩ ⟨b p,by omega⟩ ⟨a q,by omega⟩ ⟨b q,by omega⟩
    change a p+b p≤7 → a q+b q≤7 → a p+a q≤7 → b p+b q≤7 →
      a p*b p+a q*b q+D≤23 → min (a p+b q) (b p+a q)≤base D+slope D*(14-a p-b p-a q-b q) at cert
    rw [show d p+d q=14-a p-b p-a q-b q by omega]
    exact cert (by omega) (by omega) aa bb (by omega)
  obtain ⟨g,proper,cheap⟩ := orient G R a b d (base D) (slope D) price R (fun _ m => m) one
  obtain ⟨c,loss⟩ := extend_orientation G ht uv g proper
  refine ⟨c,?_⟩
  change lossOn G univ c=2*(∑ i∈R,if g i then a i else b i) at loss
  rw [six] at cheap
  change 2*(∑ i∈R,if g i then a i else b i)≤base D*6+2*slope D*D at cheap
  rw [loss]
  apply cheap.trans
  interval_cases D <;> decide

#print axioms matching_cut

/-- Every six-vertex residual of a hypothetical counterexample contains an isolate. -/
theorem residual_has_isolate (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 → (¬∃ c : V → Bool,lossOn G univ c≤34) → ∃ z∈R,G.neighborFinset z∩R=∅ := by
  classical
  intro R six bad
  by_contra! none
  have pos (z) (zm : z∈R) : 1≤(G.neighborFinset z∩R).card := card_pos.mpr (none z zm)
  have three : (G.induce (R:Set V)).edgeFinset.card≤3 := TreeOverlap.at_most_three_residual_edges G sat order mass cap uv six bad
  have vol := FiveHighParts.induced_volume G R
  change (∑ i∈R,(G.neighborFinset i∩R).card)=_ at vol
  have one (z) (zm : z∈R) : (G.neighborFinset z∩R).card=1 := by
    have bound := sum_le_sum (s:=R.erase z) fun i im => pos i (mem_erase.mp im).2
    rw [sum_const,card_erase_of_mem zm,six] at bound
    change 5≤∑ i∈R.erase z,(G.neighborFinset i∩R).card at bound
    have split := sum_erase_add (s:=R) (fun i => (G.neighborFinset i∩R).card) zm
    have := pos z zm
    omega
  obtain ⟨c,hc⟩ := matching_cut G sat.prop order mass cap uv six one
  exact bad ⟨c,by omega⟩

#print axioms residual_has_isolate
end Erdos23AdjacentNine.ThreeMatching
