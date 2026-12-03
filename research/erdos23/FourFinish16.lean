import FourSides16

open Finset SimpleGraph
namespace Erdos23AdjacentNine.FourFinish16
open FourCatalog16 FourModel16 FourSides16 LowPairs16
open SixteenExchange (lows uniques fullRows)
open private double_rows from LowPairs16
open private allOn_iff from FourCatalog16
open private mask FiveHighParts.induced_volume from AdjacentNine
open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private def orient (X Y : Side) : Block := if X.card≤Y.card then (X,Y) else (Y,X)
private def flatten (a b c : Block) := [a.1,a.2,b.1,b.2,c.1,c.2]
private theorem orient_sum (X Y : Side) (f : Side → ℕ) :
    f (orient X Y).1+f (orient X Y).2=f X+f Y := by
  unfold orient; split <;> first | rfl | exact Nat.add_comm _ _
private theorem six_sum (f : Fin 6 → ℕ) : (∑ i,f i)=f 0+f 1+f 2+f 3+f 4+f 5 := by
  rw [show (univ : Finset (Fin 6))={0,1,2,3,4,5} by decide]; simp; omega
private theorem flat_sum (D : Fin 6 → Side) (f : Side → ℕ) :
    ((flatten (orient (D 0) (D 1)) (orient (D 2) (D 3)) (orient (D 4) (D 5))).map f).sum=∑ i,f (D i) := by
  have h := orient_sum (D 0) (D 1) f
  have h' := orient_sum (D 2) (D 3) f
  have h'' := orient_sum (D 4) (D 5) f
  simp only [flatten,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,six_sum]
  omega
private theorem balanced (X Y : Side) (dx : exactDegrees X Y=true) (dy : exactDegrees Y X=true) :
    sideEdges X=sideEdges Y := by
  have count (S T : Side) (d : exactDegrees S T=true) : sideEdges S=∑ t∈S,∑ u∈T,if Disjoint t u then 1 else 0 := by
    apply sum_congr rfl; intro t tm; rw [sum_boole]
    exact beq_iff_eq.mp (allOn_iff.mp d t tm)
  rw [count X Y dx,count Y X dy,sum_comm]
  apply sum_congr rfl; intro y _
  apply sum_congr rfl; intro x _
  by_cases h : Disjoint x y
  · simp [h,h.symm]
  · simp [h,show ¬Disjoint y x from fun m => h m.symm]
private theorem orient_edges (X Y : Side) (eq : sideEdges X=sideEdges Y) :
    sideEdges (orient X Y).1=sideEdges X := by unfold orient; split <;> first | rfl | exact eq.symm

private theorem block_ok (C : Side) (X Y : Side) (xs : X⊆active C) (ys : Y⊆active C)
    (card : X.card+Y.card≤8) (dx : exactDegrees X Y=true) (dy : exactDegrees Y X=true)
    (edges : 11+sideEdges X≤edgeMass C) : admissible C (orient X Y) := by
  have directed (S T : Side) (subS : S⊆active C) (subT : T⊆active C) (st : S.card≤T.card)
      (bound : S.card+T.card≤8) (dS : exactDegrees S T=true) (dT : exactDegrees T S=true)
      (eS : 11+sideEdges S≤edgeMass C) : admissible C (S,T) := by
    by_cases non : S.Nonempty
    · exact Or.inr ⟨subS,subT,non,st,bound,eS,dS,dT⟩
    · have em := not_nonempty_iff_eq_empty.mp non
      have em' : T=∅ := eq_empty_iff_forall_notMem.mpr (by
        intro t tm
        have d := beq_iff_eq.mp (allOn_iff.mp dT t tm)
        have m := (mem_filter.mp (subT tm)).2
        have small : weight t<6 := of_decide_eq_true ((Bool.and_eq_true_iff.mp m).2)
        rw [em] at d
        simp [oppositeCount,demand] at d
        omega)
      exact Or.inl (by rw [em,em'])
  unfold orient; split
  · next h => exact directed X Y xs ys h card dx dy edges
  · next h => exact directed Y X ys xs (by omega) (by omega) dy dx (by rw [←balanced X Y dx dy]; exact edges)

private theorem length_filter_count (s : List Side) (t : Trace) :
    (s.map (fun X => if t∈X then 1 else 0)).sum=(s.filter (fun X => t∈X)).length := by
  induction s with
  | nil => rfl
  | cons X l ih => by_cases h : t∈X <;> simp [h,ih,Nat.add_comm]

omit [Fintype V] in
private theorem edge_exists (L : Finset V) (pos : 0 < edgeCount G L) :
    ∃ a∈L,∃ b∈L,G.Adj a b := by
  let K := G.induce (L : Set V)
  obtain ⟨ed,em⟩ := card_pos.mp (show 0<K.edgeFinset.card from pos)
  induction ed using Sym2.inductionOn with
  | _ a b => exact ⟨a.val,a.property,b.val,b.property,K.mem_edgeFinset.mp em⟩

/-- With exactly two triple and two double classes in the sixteen-type branch,
there is a cut leaving at most seventeen edges. -/
theorem two_pairs_two_triples_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (fun v => G.neighborFinset v)).card=16) (p : V) (dp : G.degree p=5)
    (jc : (((uniques G)ᶜ).image (fun v => G.neighborFinset v)).card=4) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  obtain ⟨M⟩ := four_label_model_85 G sat order mass cap types p dp jc bad
  obtain ⟨D⟩ := four_sides_85 G sat order mass cap types p dp jc bad M
  let U := fullRows G
  let L := lows G
  let e := edgeCount G L
  let s := edgeCount G U
  let a := orient (D.side 0) (D.side 1)
  let b := orient (D.side 2) (D.side 3)
  let c := orient (D.side 4) (D.side 5)
  let sides := flatten a b c
  let k := (sides.map Finset.card).sum
  have dist (f : Trace → ℕ) : (∑ x∈U,f (M.trace x))=
      D.isolated*f triples+(sides.map (fun X => ∑ t∈X,f t)).sum := by
    rw [D.distribute,flat_sum]
  obtain ⟨lc,_,uc,_⟩ := double_rows G sat order mass cap types p dp jc bad
  have total : D.isolated+k=8 := by
    have h := dist (fun _ => 1)
    simpa [U,k,sides,uc] using h.symm
  have card6 : (∑ i,(D.side i).card)=k := (flat_sum D.side Finset.card).symm
  rw [six_sum] at card6
  have db (i j : Fin 6) (ij : opposite i=j) (ji : opposite j=i) := balanced (D.side i) (D.side j)
    (ij ▸ D.degrees i) (ji ▸ D.degrees j)
  have e01 := db 0 1 rfl rfl
  have e23 := db 2 3 rfl rfl
  have e45 := db 4 5 rfl rfl
  have edgeTotal : sideEdges (D.side 0)+sideEdges (D.side 2)+sideEdges (D.side 4)=s := by
    have h := D.distribute demand
    have sums := FiveHighParts.induced_volume G U
    change (∑ x∈U,inside G x)=2*s at sums
    have equal (x) (xu : x∈U) : demand (M.trace x)=inside G x := by
      have d := M.singleton_degree x xu; unfold demand; omega
    change (∑ x∈U,demand (M.trace x))=D.isolated*demand triples+∑ i,sideEdges (D.side i) at h
    rw [sum_congr rfl equal,sums,show demand triples=0 by decide,six_sum] at h
    omega
  have edgeOriented : sideEdges a.1+sideEdges b.1+sideEdges c.1=s := by
    change sideEdges (orient _ _).1+sideEdges (orient _ _).1+sideEdges (orient _ _).1=s
    rw [orient_edges _ _ e01,orient_edges _ _ e23,orient_edges _ _ e45,edgeTotal]
  obtain ⟨balance,emax⟩ := LowPairs16.internal_balance_85 G sat order mass cap types p dp jc bad
  change edgeCount G (uniques G)ᶜ=11+e+s at balance
  change e≤4 at emax
  have r := M.mass.trans balance
  have aok : admissible M.edges a := block_ok _ _ _ (D.active_rows 0) (D.active_rows 1)
    (by omega) (D.degrees 0) (D.degrees 1) (by omega)
  have bok : admissible M.edges b := block_ok _ _ _ (D.active_rows 2) (D.active_rows 3)
    (by omega) (D.degrees 2) (D.degrees 3) (by omega)
  have cok : admissible M.edges c := block_ok _ _ _ (D.active_rows 4) (D.active_rows 5)
    (by omega) (D.degrees 4) (D.degrees 5) (by omega)
  have posS : 0<s := by
    obtain ⟨_,_,x,xo,y,yo,xy⟩ := TripleSixteen.four_classes_frontier_85 G sat order mass cap types p dp jc bad
    let K := G.induce (U : Set V)
    let i : ↥U := ⟨x,(mem_sdiff.mp xo).1⟩
    let j : ↥U := ⟨y,(mem_sdiff.mp yo).1⟩
    exact card_pos.mpr ⟨s(i,j),K.mem_edgeFinset.mpr (show K.Adj i j from xy)⟩
  have impossible := no_four_label_configuration M.edges M.valid M.triangle (by omega) a b c aok bok cok
  let copies (t : Trace) := (if t=triples then D.isolated else 0)+(sides.filter (fun X => t∈X)).length
  let hits (t : Trace) := U.filter fun x => M.trace x=t
  have howMany (t : Trace) : (hits t).card=copies t := by
    have h := dist (fun u => if u=t then 1 else 0)
    have single (X : Side) : (∑ u∈X,if u=t then (1 : ℕ) else 0)=if t∈X then 1 else 0 := by simp
    simp_rw [single] at h
    rw [sum_boole,length_filter_count] at h
    by_cases eq : t=triples <;> simpa [hits,copies,eq,eq_comm] using h
  have load (j) : classLoad M.edges sides D.isolated j+(lowPair G (M.rep j)).card=8 := by
    have h := dist (fun t => if j∈t then 1 else 0)
    simp_rw [sum_boole] at h
    have d := M.representative_degree j
    change (lowPair G (M.rep j)).card+(U.filter (fun v => j∈M.trace v)).card+coreLoad M.edges j=8 at d
    change (U.filter (fun v => j∈M.trace v)).card=D.isolated*(if j∈triples then 1 else 0)+
      (sides.map fun X => (X.filter (fun t => j∈t)).card).sum at h
    unfold classLoad
    change ((if j∈triples then D.isolated else 0)+_+coreLoad M.edges j)+_=8
    by_cases jt : j∈triples <;> simp only [jt,if_pos,if_false,mul_one,mul_zero] at h ⊢ <;> omega
  have isolatedOK (h : k<8) : allowed M.edges triples=true := by
    have pos : (hits triples).Nonempty := by
      apply card_pos.mp
      rw [howMany]
      have ip : 0<D.isolated := by omega
      simpa [copies] using (Nat.add_pos_left ip ((sides.filter fun X => triples∈X).length))
    obtain ⟨v,vm⟩ := pos
    exact (mem_filter.mp vm).2 ▸ M.independent v
  have bounds : allOn (univ : Finset Label) (fun j => decide
      (classLoad M.edges sides D.isolated j≤8 ∧ 8≤classLoad M.edges sides D.isolated j+4))=true := by
    apply allOn_iff.mpr; intro j _; apply decide_eq_true
    have h := load j
    have lowBound := card_le_card (inter_subset_right : lowPair G (M.rep j)⊆lows G)
    change (lowPair G (M.rep j)).card≤(lows G).card at lowBound
    omega
  have mult (t : Trace) : copies t+e≤6 ∧
      (0<e → 0<demand t → 2<copies t → ∀ j∈t,8≤classLoad M.edges sides D.isolated j) := by
    by_cases em : (hits t).Nonempty
    · obtain ⟨x,xm⟩ := em
      obtain ⟨xu,xt⟩ := mem_filter.mp xm
      let R := repeatedRow G x
      have rows (v) : M.trace v=t ↔ repeatedRow G v=R := xt ▸ M.same v x
      have exactR : hits t=U.filter (fun v => repeatedRow G v=R) := by ext v; simp only [hits,mem_filter,rows]
      constructor
      · have h := row_multiplicity_85 G sat order mass cap types p dp jc bad R
        rw [←howMany,exactR]; exact h
      · intro ep need many j jt
        by_contra off
        have lp := load j
        obtain ⟨l,lm⟩ := card_pos.mp (show 0<(lowPair G (M.rep j)).card by omega)
        have jr := (M.seen x j).mp (xt ▸ jt)
        obtain ⟨a,al,b,bl,ab⟩ := edge_exists G L ep
        have lim := active_multiplicity_85 G sat order mass cap types p dp jc bad a b al bl ab R l
          (mem_inter.mp lm).2 ⟨M.rep j,mem_inter.mpr ⟨jr,(G.mem_neighborFinset _ _).mpr
            ((G.mem_neighborFinset _ _).mp (mem_inter.mp lm).1).symm⟩⟩
        have allActive : hits t⊆U.filter (fun v => repeatedRow G v=R ∧ (G.neighborFinset v∩U).Nonempty) := by
          intro v vm; obtain ⟨vu,vt⟩ := mem_filter.mp vm
          have eq := M.singleton_degree v vu
          rw [vt] at eq
          exact mem_filter.mpr ⟨vu,(rows v).mp vt,card_pos.mp (show 0 < inside G v by unfold demand at need; omega)⟩
        have h := (card_le_card allActive).trans lim
        rw [howMany] at h; omega
    · have z := not_nonempty_iff_eq_empty.mp em
      have n := howMany t
      rw [z,card_empty] at n
      omega
  have checkRows : allOn (univ : Side) (fun t => decide (copies t+e≤6) &&
      (!decide (0<e ∧ 0<demand t ∧ copies t>2) || allOn t (fun j => decide (8≤classLoad M.edges sides D.isolated j))))=true := by
    apply allOn_iff.mpr; intro t _
    have h := mult t
    by_cases cond : 0<e ∧ 0<demand t ∧ copies t>2
    · have ht := allOn_iff.mpr (fun j jm => decide_eq_true (h.2 cond.1 cond.2.1 cond.2.2 j jm))
      simp only [h.1,cond,decide_true,Bool.true_and]; exact ht
    · simp [h.1,cond]
  have test : feasible M.edges a b c=true := by
    have k8 : ¬8<k := by omega
    have no : (decide (k<8) && !allowed M.edges triples)=false := by
      by_cases h : k<8 <;> simp [h,isolatedOK]
    have rlo : ¬edgeMass M.edges<s+11 := by omega
    have rhi : ¬edgeMass M.edges>s+15 := by omega
    have subk : 8-k=D.isolated := by omega
    have subr : edgeMass M.edges-(s+11)=e := by omega
    unfold feasible
    change (if decide (8<k) || (decide (k<8) && !allowed M.edges triples) ||
      decide (edgeMass M.edges<(sideEdges a.1+sideEdges b.1+sideEdges c.1)+11) ||
      decide (edgeMass M.edges>(sideEdges a.1+sideEdges b.1+sideEdges c.1)+15) then false else _)=true
    simp only [k8,decide_false,no,edgeOriented,rlo,rhi,Bool.or_self,Bool.false_eq_true,if_false]
    change 8-(List.map Finset.card [a.1,a.2,b.1,b.2,c.1,c.2]).sum=D.isolated at subk
    rw [subk,subr]
    split
    · next fail =>
        have n : (!allOn (univ : Finset Label) (fun j => decide
            (classLoad M.edges sides D.isolated j≤8 ∧ 8≤classLoad M.edges sides D.isolated j+4)))=true := fail
        rw [bounds] at n
        contradiction
    · exact checkRows
  rw [impossible] at test
  contradiction

#print axioms two_pairs_two_triples_cut_85
/-- In the degree-five branch at sixteen types, a counterexample would
have either one triple and four pairs, or six pairs. -/
theorem remaining_sixteen_profiles_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (fun v => G.neighborFinset v)).card=16) (p : V) (dp : G.degree p=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let P := (uniques G)ᶜ
    let J := P.image (fun v => G.neighborFinset v)
    let T := J.filter fun Y => (P.filter fun v => G.neighborFinset v=Y).card=3
    (J.card=5 ∧ T.card=1) ∨ (J.card=6 ∧ T.card=0) := by
  classical
  intro P J T
  obtain ⟨_,lo,hi,_,tot⟩ := FiveFinish17.sixteen_profiles_85 G sat.prop order mass cap types bad
  change 3≤J.card at lo
  change J.card≤6 at hi
  change J.card+T.card=6 at tot
  have n3 : J.card≠3 := fun h => bad (TripleSixteen.three_triples_cut_85 G sat order mass cap types p dp h)
  have n4 : J.card≠4 := fun h => bad (two_pairs_two_triples_cut_85 G sat order mass cap types p dp h)
  omega

#print axioms remaining_sixteen_profiles_85
end Erdos23AdjacentNine.FourFinish16
