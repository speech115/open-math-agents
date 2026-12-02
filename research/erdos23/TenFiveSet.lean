import TenFiveModels
import ElevenBipartite
open Finset SimpleGraph
namespace Erdos23AdjacentNine
namespace TenFive
open private ElevenBipartite.pack ElevenBipartite.unpack ElevenBipartite.pop ElevenBipartite.measure from ElevenBipartite
open private ElevenFiveSet.color_center from ElevenFiveSet
open private mask residual_edge_frame Independent neighbor_independent from AdjacentNine

private def small (i : Fin 3) : Fin 8 := ⟨i.val,by omega⟩
private def large (i : Fin 5) : Fin 8 := ⟨3+i.val,by omega⟩
private theorem covers : ∀ i : Fin 8,(∃ t,i=small t) ∨ ∃ t,i=large t := by decide
private theorem cross_formula (r : Fin 5 → Fin 8) (i : Fin 3) (j : Fin 5) :
    raw r (small i) (large j)=(r j).val.testBit i.val := by
  fin_cases i <;> fin_cases j <;> simp [raw,small,large]
private theorem mass_identity (r : Fin 5 → Fin 8) :
    (∑ i,∑ j,if raw r i j then 1 else 0)=2*(1+ElevenBipartite.pop (r 0)+ElevenBipartite.pop (r 1)+ElevenBipartite.pop (r 2)+ElevenBipartite.pop (r 3)+ElevenBipartite.pop (r 4)) := by
  have eight (f : Fin 8 → ℕ) : ∑ i,f i =
      f 0+(f 1+(f 2+(f 3+(f 4+(f 5+(f 6+f 7)))))) := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    rfl
  simp only [eight]
  simp +decide [raw,ElevenBipartite.pop]
  omega


private inductive Result where
  | triangle (i j k : Fin 8)
  | color (mask : ℕ)
  | shape (m : Fin 5) (rename : Fin 8 → Fin 8)

private def encode (a b c d e : Fin 8) := (((a.val*8+b.val)*8+c.val)*8+d.val)*8+e.val
private def certificate : ℕ → Result
  | 511 | 959 | 1471 | 1975 | 2495 | 2999 => .triangle 1 2 5
  | 5047 | 5559 | 6070 | 6583 | 7094 | 9655 => .triangle 1 2 5
  | 10166 | 10679 | 11190 | 14774 | 18871 | 19382 => .triangle 1 2 5
  | 767 | 895 | 1279 | 1407 | 1783 | 1855 => .triangle 1 2 6
  | 1911 | 2431 | 2935 | 4735 | 4799 | 4855 => .triangle 1 2 6
  | 4927 | 4983 | 5311 | 5367 | 5439 | 5495 => .triangle 1 2 6
  | 5878 | 5943 | 6006 | 6463 | 6519 | 7030 => .triangle 1 2 6
  | 9407 | 9463 | 9535 | 9591 | 9974 | 10039 => .triangle 1 2 6
  | 10102 | 10559 | 10615 | 11126 | 14134 | 14647 => .triangle 1 2 6
  | 14710 | 18751 | 18807 | 19318 => .triangle 1 2 6
  | 1759 | 1775 | 1903 | 2927 | 4831 | 4847 => .triangle 1 2 7
  | 4975 | 5343 | 5359 | 5487 | 5854 | 5863 => .triangle 1 2 7
  | 5870 | 5935 | 5998 | 6511 | 7022 | 9439 => .triangle 1 2 7
  | 9455 | 9583 | 9950 | 9959 | 9966 | 10031 => .triangle 1 2 7
  | 10094 | 10607 | 11118 | 14054 | 14119 | 14126 => .triangle 1 2 7
  | 14639 | 14702 | 18799 | 19310 => .triangle 1 2 7
  | 3511 | 7606 | 11702 | 19894 => .triangle 1 2 4
  | 5851 | 9947 => .color 3
  | 5853 => .shape 0 ![0,1,2,3,4,5,6,7]
  | 5869 => .shape 1 ![0,1,2,3,4,5,6,7]
  | 5997 => .shape 0 ![0,2,1,3,5,6,7,4]
  | 7021 | 19309 => .color 5
  | 9949 => .shape 2 ![0,1,2,3,4,5,6,7]
  | 9965 => .shape 3 ![0,1,2,3,4,5,6,7]
  | 10093 => .shape 4 ![0,1,2,3,4,5,6,7]
  | 11117 => .color 13
  | 14044 => .color 124
  | 14053 => .shape 4 ![0,2,1,6,7,3,4,5]
  | 14125 => .shape 3 ![0,2,1,5,6,7,3,4]
  | 14701 => .shape 2 ![0,2,1,4,5,6,7,3]
  | _ => .color 0

private def valid (g : Fin 8 → Fin 8 → Bool) : Result → Bool
  | .triangle i j k => g i j && g i k && g j k
  | .color b => decide (∀ i j,g i j=true → b.testBit i.val≠b.testBit j.val)
  | .shape m t => decide (Function.Injective t ∧ ∀ i j,model m i j=g (t i) (t j))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem atlas : ∀ a b c d e : Fin 8,a≤b → b≤c → c≤d → d≤e →
    ElevenBipartite.pop a+ElevenBipartite.pop b+ElevenBipartite.pop c+ElevenBipartite.pop d+ElevenBipartite.pop e=9 →
    valid (raw ![a,b,c,d,e]) (certificate (encode a b c d e))=true := by
  intro a b; fin_cases a <;> fin_cases b <;> decide +kernel

open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

-- Sort the five incidence columns against an ordered triple x,p,q, with p--q its only edge.
omit [Fintype V] in
private theorem number (F I : Finset V) (sub : I⊆F) (fc : F.card=8) (five : I.card=5)
    (ind : Independent G I) {x p q : V} (ws : F\I={x,p,q}) (pq : G.Adj p q)
    (nxp : ¬G.Adj x p) (nxq : ¬G.Adj x q) :
    ∃ (r : Fin 5 → Fin 8) (e : Fin 8 ≃ ↥F),Monotone r ∧
      ∀ i j,G.Adj (e i).1 (e j).1 ↔ raw r i j=true := by
  classical
  let l := (Fintype.equivFinOfCardEq ((Fintype.card_coe I).trans five)).symm
  let yn : Fin 3 → V := ![x,p,q]
  let adjBit (a b : V) := decide (G.Adj a b)
  let bits (z : V) := ElevenBipartite.pack (adjBit (yn 0) z) (adjBit (yn 1) z) (adjBit (yn 2) z)
  let rows (i : Fin 5) := bits (l i).1
  let ord := Tuple.sort rows
  let z (i : Fin 5) := (l (ord i)).1
  let r (i : Fin 5) := bits (z i)
  have ranked : Monotone r := Tuple.monotone_sort rows
  let v : Fin 8 → V := ![x,p,q,z 0,z 1,z 2,z 3,z 4]
  have vs (i : Fin 3) : v (small i)=yn i := by fin_cases i <;> rfl
  have vl (i : Fin 5) : v (large i)=z i := by fin_cases i <;> rfl
  have names : ({x,p,q} : Finset V)⊆F := ws ▸ sdiff_subset
  have vf (i : Fin 8) : v i∈F := by
    rcases covers i with ⟨a,rfl⟩|⟨a,rfl⟩
    · rw [vs]; fin_cases a <;> apply names <;> simp [yn]
    · exact vl a ▸ sub (l (ord a)).2
  let emb (i) : ↥F := ⟨v i,vf i⟩
  have sur : Function.Surjective emb := by
    intro t
    by_cases ti : t.1∈I
    · obtain ⟨a,eq⟩ := l.surjective ⟨t.1,ti⟩
      refine ⟨large (ord.symm a),Subtype.ext ?_⟩
      change v (large (ord.symm a))=t.1
      rw [vl]; simpa [z] using congrArg Subtype.val eq
    have hit : t.1∈({x,p,q}:Finset V) := ws ▸ mem_sdiff.mpr ⟨t.2,ti⟩
    simp only [mem_insert,mem_singleton] at hit
    rcases hit with h|h|h
    · exact ⟨0,Subtype.ext h.symm⟩
    · exact ⟨1,Subtype.ext h.symm⟩
    · exact ⟨2,Subtype.ext h.symm⟩
  let e := Equiv.ofBijective emb ((Fintype.bijective_iff_surjective_and_card emb).mpr ⟨sur,by simp [fc]⟩)
  have cross (i j) : G.Adj (v (small i)) (v (large j)) ↔ raw r (small i) (large j)=true := by
    rw [vs,vl,cross_formula]
    have hb := ElevenBipartite.unpack (adjBit (yn 0) (z j)) (adjBit (yn 1) (z j)) (adjBit (yn 2) (z j))
    change (r j).val.testBit 0=_ ∧ (r j).val.testBit 1=_ ∧ (r j).val.testBit 2=_ at hb
    fin_cases i <;> simp [hb.1,hb.2.1,hb.2.2,adjBit]
  refine ⟨r,e,ranked,?_⟩
  intro i j
  change G.Adj (v i) (v j) ↔ raw r i j=true
  rcases covers i with ⟨a,rfl⟩|⟨a,rfl⟩ <;> rcases covers j with ⟨b,rfl⟩|⟨b,rfl⟩
  · rw [vs,vs]
    fin_cases a <;> fin_cases b <;> simp [yn,raw,small,nxp,nxq,pq,G.adj_comm p x,G.adj_comm q x,G.adj_comm q p]
  · exact cross a b
  · have symm : raw r (large a) (small b)=raw r (small b) (large a) := by
      fin_cases a <;> fin_cases b <;> simp +decide [raw,large,small]
    rw [G.adj_comm,symm]; exact cross b a
  · rw [vl,vl]
    have no := ind _ (l (ord a)).2 _ (l (ord b)).2
    have off : raw r (large a) (large b)=false := by fin_cases a <;> fin_cases b <;> rfl
    rw [off]; exact iff_of_false no Bool.false_ne_true

/-- If any five of the eight residual vertices are independent, the
entire residual has a proper two-colouring. -/
theorem adjacent_sevens_ten_independent_five_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=10 →
    ∀ I⊆F,I.card=5 → (∀ a∈I,∀ b∈I,¬G.Adj a b) →
      ∃ c : V → Bool,∀ a∈F,∀ b∈F,G.Adj a b → c a≠c b := by
  classical
  intro F size I sub five ind
  let W := F\I
  have fc : F.card=8 := (residual_edge_frame G sat.prop order cap uv du dv).1
  have wc : W.card=3 := by rw [card_sdiff_of_subset sub,fc,five]
  by_cases noedge : Independent G W
  · refine ⟨fun a => decide (a∈I),fun a af b bf ab eq => ?_⟩
    by_cases ai : a∈I
    · have bi : b∈I := by simpa [ai] using eq.symm
      exact ind a ai b bi ab
    · have bi : b∉I := by simpa [ai] using eq.symm
      exact noedge a (mem_sdiff.mpr ⟨af,ai⟩) b (mem_sdiff.mpr ⟨bf,bi⟩) ab
  change ¬∀ p∈W,∀ q∈W,¬G.Adj p q at noedge
  push Not at noedge
  obtain ⟨p,pw,q,qw,pq⟩ := noedge
  have pair : ({p,q}:Finset V)⊆W := insert_subset pw (singleton_subset_iff.mpr qw)
  have one : (W\{p,q}).card=1 := by rw [card_sdiff_of_subset pair,wc,card_pair pq.ne]
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<(W\{p,q}).card by omega)
  obtain ⟨xw,xn⟩ := mem_sdiff.mp hx
  have xp : x≠p := fun h => xn (by simp [h])
  have xq : x≠q := fun h => xn (by simp [h])
  have ws : W={x,p,q} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset xw pair)
    simp [wc,card_insert_of_notMem (show x∉({p,q}:Finset V) by simp [xp,xq]),card_pair pq.ne]
  by_cases px : G.Adj p x
  · exact ElevenFiveSet.color_center G sat.prop F I ind (b:=p) (x:=x) (y:=q)
      (by change W=_; rw [ws,insert_comm x p]) px pq
  by_cases qx : G.Adj q x
  · exact ElevenFiveSet.color_center G sat.prop F I ind (b:=q) (x:=x) (y:=p)
      (by change W=_; rw [ws]; ext; simp only [mem_insert,mem_singleton]; tauto) qx pq.symm
  obtain ⟨r,e,ranked,rel⟩ := number G F I sub fc five ind ws pq (fun h => px h.symm) (fun h => qx h.symm)
  have count := ElevenBipartite.measure G F e (raw r) rel
  rw [size,mass_identity] at count
  have vec : ![r 0,r 1,r 2,r 3,r 4]=r := by funext i; fin_cases i <;> rfl
  have cert := atlas (r 0) (r 1) (r 2) (r 3) (r 4) (ranked (by decide)) (ranked (by decide))
    (ranked (by decide)) (ranked (by decide)) (by omega)
  rw [vec] at cert
  cases tag : certificate (encode (r 0) (r 1) (r 2) (r 3) (r 4)) with
  | triangle i j k =>
    rw [tag] at cert
    change (raw r i j && raw r i k && raw r j k)=true at cert
    simp only [Bool.and_eq_true] at cert
    obtain ⟨⟨a,b⟩,c⟩ := cert
    exact False.elim (neighbor_independent G sat.prop (e i).1 (e j).1 (e k).1
      ((G.mem_neighborFinset _ _).mpr ((rel ..).mpr a)) ((G.mem_neighborFinset _ _).mpr ((rel ..).mpr b)) ((rel ..).mpr c))
  | color b =>
    rw [tag] at cert
    let col (z : V) := if h : z∈F then b.testBit (e.symm ⟨z,h⟩).val else false
    refine ⟨col,fun a af d df ad => ?_⟩
    have edge := (rel (e.symm ⟨a,af⟩) (e.symm ⟨d,df⟩)).mp (by simpa using ad)
    simpa only [col,dif_pos af,dif_pos df] using (of_decide_eq_true cert) _ _ edge
  | shape m t =>
    rw [tag] at cert
    obtain ⟨inj,iso⟩ := of_decide_eq_true cert
    let perm := Equiv.ofBijective t ⟨inj,Finite.surjective_of_injective inj⟩
    apply False.elim (adjacent_sevens_ten_no_five_set_models_86 G sat order mass cap uv du dv size m ?_)
    refine ⟨perm.trans e,fun i j => ?_⟩
    rw [iso]; exact rel ..
#print axioms adjacent_sevens_ten_independent_five_86
end TenFive
end Erdos23AdjacentNine
