import SixFinish
import Mathlib.Data.Nat.Dist

/-! Triangle-free graphs with thirteen edges on eight vertices. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine
open private mask mask_disjoint mask_add independent_zero neighbor_independent Independent
  volume_union internal_sum loss_by_sides FiveHighParts.induced_volume from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

namespace DenseThirteen
-- If every edge had endpoint degree sum at most six, summing over
-- oriented edges would give ∑d² ≤ 3∑d. But k² ≥ 6k-9.
private theorem near_edge (ht : G.CliqueFree 3) (F : Finset V) (fc : F.card=8)
    (size : (G.induce (F:Set V)).edgeFinset.card=13) :
    ∃ x∈F,∃ y∈F,G.Adj x y ∧ 7≤(mask G F x∪mask G F y).card := by
  classical
  let N := mask G F
  let d (x : V) := (N x).card
  have vol := FiveHighParts.induced_volume G F
  change (∑ i∈F,d i)=2*(G.induce (F:Set V)).edgeFinset.card at vol
  rw [size] at vol
  by_contra! fail
  have edgeBound (x) (hx : x∈F) (y) (hy : y∈N x) : d x+d y≤6 := by
    have adj := (G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1
    have h := fail x hx y (mem_inter.mp hy).2 adj
    rw [card_union_of_disjoint (mask_disjoint G ht F adj)] at h
    exact Nat.le_of_lt_succ h
  have filt (x) : N x=F.filter (G.Adj x) := by ext; simp [N,mask,and_comm]
  have exchange : (∑ x∈F, ∑ y∈N x, d y)=∑ y∈F,d y*d y := by
    simp only [filt,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl; intro y _
    simp_rw [G.adj_comm _ y]
    rw [←sum_filter,←filt,sum_const,Nat.nsmul_eq_mul]
  have upper (x) (hx : x∈F) : d x*d x+(∑ y∈N x,d y)≤d x*6 := by
    have s := sum_le_sum (fun y hy => edgeBound x hx y hy)
    simpa only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] using s
  have bound := sum_le_sum upper
  rw [sum_add_distrib,exchange,←sum_mul] at bound
  have square (k : ℕ) : 6*k≤k*k+9 := by nlinarith [sq_nonneg ((k:ℤ)-3)]
  have lower := sum_le_sum (s:=F) fun x _ => square (d x)
  rw [←mul_sum,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,fc] at lower
  omega

-- Store each missing cross edge once. This gives a cardinal and,
-- if the forbidden rectangle fills it, the entire adjacency relation.
private noncomputable def holes (P Q : Finset V) : Finset (V×V) := (P ×ˢ Q).filter fun xy => ¬G.Adj xy.1 xy.2

private theorem count_holes (P Q : Finset V) :
    (∑ i∈P,(mask G Q i).card)+(holes G P Q).card=P.card*Q.card := by
  classical
  have count : ((P ×ˢ Q).filter fun ij => G.Adj ij.1 ij.2).card=∑ i∈P,(mask G Q i).card := by
    rw [card_filter,sum_product]
    simp only [sum_boole,Nat.cast_id]
    congr 1
    funext i
    congr 1
    ext j
    simp [mask,and_comm]
  have h := card_filter_add_card_filter_not (s:=P ×ˢ Q) (fun ij => G.Adj ij.1 ij.2)
  rw [count,card_product] at h
  exact h

/-- A bipartite thirteen-edge block on eight vertices has an edge whose
two endpoints together see the entire block. -/
private theorem bip_cover {F P Q : Finset V} (fc : F.card=8) (size : (G.induce (F:Set V)).edgeFinset.card=13)
    (join : P∪Q=F) (sep : Disjoint P Q) (ip : Independent G P) (iq : Independent G Q) :
    ∃ r∈F,∃ s∈F,G.Adj r s ∧ mask G F r∪mask G F s=F := by
  classical
  have pc := congrArg card join
  rw [card_union_of_disjoint sep,fc] at pc
  have vol := FiveHighParts.induced_volume G F
  change (∑ i∈F,(mask G F i).card)=2*(G.induce (F:Set V)).edgeFinset.card at vol
  have split := volume_union G P Q sep
  rw [join,vol,size,independent_zero G P ip,independent_zero G Q iq,internal_sum G Q P] at split
  have h := count_holes G P Q
  let H := holes G P Q
  change (∑ i∈P,(mask G Q i).card)+H.card=P.card*Q.card at h
  have count : 13+H.card=P.card*Q.card := by omega
  have few : H.card<P.card ∧ H.card<Q.card := by
    have b : P.card≤8 := by omega
    generalize P.card=a at pc count b ⊢
    interval_cases a <;> omega
  have full (A : Finset V) (f : V×V → V) (small : H.card<A.card) : ∃ r∈A,r∉H.image f := by
    by_contra! none
    have hle := (card_le_card (show A⊆H.image f from none)).trans card_image_le
    omega
  obtain ⟨r,rp,rfull⟩ := full P Prod.fst few.1
  obtain ⟨s,sq,sfull⟩ := full Q Prod.snd few.2
  have inF (x) (hx : x∈P ∨ x∈Q) : x∈F := join ▸ mem_union.mpr hx
  have edge (a b : V) (ap : a∈P) (bq : b∈Q) (clean : a=r ∨ b=s) : G.Adj a b := by
    by_contra gap
    have m : (a,b)∈H := mem_filter.mpr ⟨mem_product.mpr ⟨ap,bq⟩,gap⟩
    rcases clean with e|e
    · exact rfull (e ▸ mem_image_of_mem Prod.fst m)
    · exact sfull (e ▸ mem_image_of_mem Prod.snd m)
  refine ⟨r,inF _ (Or.inl rp),s,inF _ (Or.inr sq),edge r s rp sq (Or.inl rfl),Subset.antisymm
    (union_subset inter_subset_right inter_subset_right) ?_⟩
  intro i im
  rcases mem_union.mp (join.symm ▸ im : i∈P∪Q) with m|m
  · exact mem_union_right _ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (edge i s m sq (Or.inr rfl)).symm,im⟩)
  · exact mem_union_left _ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (edge r i rp m (Or.inl rfl)),im⟩)

end DenseThirteen

/-- The nonbipartite alternative: removing z leaves K₃,₄ with precisely
the rectangle N(z)×N(z) missing across its parts. The displayed pair is
the number of z-neighbors on each side. -/
def ThirteenPentagon (F : Finset V) : Prop :=
  ∃ z∈F,∃ P Q : Finset V,P∪Q=F.erase z ∧ Disjoint P Q ∧ P.card=3 ∧ Q.card=4 ∧
    (∀ i∈P,∀ j∈P,¬G.Adj i j) ∧ (∀ i∈Q,∀ j∈Q,¬G.Adj i j) ∧
    (∀ i∈P,∀ j∈Q,G.Adj i j ↔ ¬(G.Adj z i ∧ G.Adj z j)) ∧
    let a := (G.neighborFinset z∩P).card
    let b := (G.neighborFinset z∩Q).card
    (a=1 ∧ (b=1 ∨ b=2 ∨ b=3)) ∨ (a=2 ∧ b=1)

private theorem rectangle_numbers {p q a b missing : ℕ}
    (total : p+q=7) (order : p≤q) (ha : 0<a ∧ a<p) (hb : 0<b ∧ b<q)
    (edges : 13+missing=p*q+a+b) (forced : a*b≤missing) :
    p=3 ∧ q=4 ∧ missing=a*b ∧ ((a=1 ∧ (b=1 ∨ b=2 ∨ b=3)) ∨ (a=2 ∧ b=1)) := by
  have upper : p*q≤12 := by
    have le : p≤3 := by omega
    interval_cases p <;> omega
  have loss : a+b≤a*b+1 := by
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le ha.1
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hb.1
    nlinarith [Nat.zero_le (i*j)]
  have prod : p*q=12 := by omega
  have p3 : p=3 := by
    have le : p≤3 := by omega
    interval_cases p <;> omega
  have q4 : q=4 := by omega
  refine ⟨p3,q4,by omega,?_⟩
  have a2 : a≤2 := by omega
  interval_cases a <;> omega

/-- On eight vertices, thirteen edges in a triangle-free graph force
either a dominating edge or one of the four marked rectangle descriptions. -/
theorem thirteen_dominating_or_pentagon (ht : G.CliqueFree 3) (F : Finset V) (fc : F.card=8)
    (size : (G.induce (F:Set V)).edgeFinset.card=13) :
    (∃ r∈F,∃ s∈F,G.Adj r s ∧ (G.neighborFinset r∩F)∪(G.neighborFinset s∩F)=F) ∨
    ThirteenPentagon G F := by
  classical
  let N := mask G F
  obtain ⟨u,uf,v,vf,uv,near⟩ := DenseThirteen.near_edge G ht F fc size
  have ordered : ∃ r∈F,∃ s∈F,G.Adj r s ∧ 7≤(N r∪N s).card ∧ (N r).card≤(N s).card := by
    by_cases small : (N u).card≤(N v).card
    · exact ⟨u,uf,v,vf,uv,near,small⟩
    · exact ⟨v,vf,u,uf,uv.symm,(union_comm (N v) (N u)).symm ▸ near,(le_of_not_ge small)⟩
  obtain ⟨r,rf,s,sf,rs,seven,sort⟩ := ordered
  let P := N r
  let Q := N s
  have ps : P⊆F := inter_subset_right
  have qs : Q⊆F := inter_subset_right
  have sub := union_subset ps qs
  have sep : Disjoint P Q := mask_disjoint G ht F rs
  have free (x) : Independent G (N x) := fun i im j jm => neighbor_independent G ht x i j (mem_inter.mp im).1 (mem_inter.mp jm).1
  by_cases all' : P∪Q=F
  · exact Or.inl ⟨r,rf,s,sf,rs,all'⟩
  have short := card_lt_card (ssubset_of_subset_of_ne sub all')
  change 7≤(P∪Q).card at seven
  have pc : (P∪Q).card=7 := by omega
  have pc' := card_union_of_disjoint sep
  have one : (F\(P∪Q)).card=1 := by rw [card_sdiff_of_subset sub,fc,pc]
  obtain ⟨z,one⟩ := card_eq_one.mp one
  have zm : z∈F\(P∪Q) := one.symm ▸ mem_singleton_self _
  obtain ⟨zf,off⟩ := mem_sdiff.mp zm
  have zp : z∉P := fun m => off (mem_union_left Q m)
  have zq : z∉Q := fun m => off (mem_union_right P m)
  have cover : (P∪Q)∪{z}=F := one ▸ union_sdiff_of_subset sub
  have erase : P∪Q=F.erase z := by rw [←cover,union_singleton,erase_insert off]
  let A := mask G P z
  let B := mask G Q z
  have split (S R : Finset V) (sj : S∪R=P∪Q) (apart : Disjoint S R)
      (iS : Independent G S) (iR : Independent G R) (mz : mask G S z=∅) :
      ∃ r∈F,∃ s∈F,G.Adj r s ∧ N r∪N s=F := by
    have zS : z∉S := fun m => off (sj ▸ mem_union_left R m)
    have zR : z∉R := fun m => off (sj ▸ mem_union_right S m)
    have ind : Independent G (insert z S) := by
      intro x xm y ym xy
      have forbid (i) (m : i∈S) (zi : G.Adj z i) : False := (notMem_empty i) (mz ▸
        (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr zi,m⟩ : i∈mask G S z))
      rcases mem_insert.mp xm with e|m <;> rcases mem_insert.mp ym with e'|m'
      · exact xy.ne (e.trans e'.symm)
      · exact forbid _ m' (e ▸ xy)
      · exact forbid _ m (e' ▸ xy.symm)
      · exact iS x m y m' xy
    apply DenseThirteen.bip_cover G fc size _ (disjoint_insert_left.mpr ⟨zR,apart⟩) ind iR
    rw [insert_union,sj,←cover,union_singleton]
  by_cases a0 : A=∅
  · exact Or.inl (split P Q rfl sep (free r) (free s) a0)
  by_cases b0 : B=∅
  · exact Or.inl (split Q P (union_comm ..) sep.symm (free s) (free r) b0)
  have aPos : 0<A.card := card_pos.mpr (nonempty_iff_ne_empty.mpr a0)
  have bPos : 0<B.card := card_pos.mpr (nonempty_iff_ne_empty.mpr b0)
  have missed (x t) (tF : t∈F) (xt : G.Adj x t) (out : z∉N t) : (mask G (N x) z).card<(N x).card := by
    apply card_lt_card (ssubset_of_subset_of_ne inter_subset_right ?_)
    intro eq
    have tm : t∈N x := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xt,tF⟩
    have included : t∈G.neighborFinset z∩N x := eq.symm ▸ tm
    have tz := (G.mem_neighborFinset _ _).mp (mem_inter.mp included).1
    exact out (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr tz.symm,zf⟩)
  have aLt := missed r s sf rs zq
  have bLt := missed s r rf rs.symm zp
  let H := DenseThirteen.holes G P Q
  have rect : A ×ˢ B⊆H := by
    intro xy m
    obtain ⟨am,bm⟩ := mem_product.mp m
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_inter.mp am).2,(mem_inter.mp bm).2⟩,
      neighbor_independent G ht z _ _ (mem_inter.mp am).1 (mem_inter.mp bm).1⟩
  have forced := card_le_card rect
  rw [card_product] at forced
  have gaps := DenseThirteen.count_holes G P Q
  change (∑ i∈P,(mask G Q i).card)+H.card=P.card*Q.card at gaps
  have inner := volume_union G P Q sep
  rw [independent_zero G P (free r),independent_zero G Q (free s),internal_sum G Q P] at inner
  have outer := volume_union G (P∪Q) {z} (disjoint_singleton_right.mpr off)
  have iz : Independent G {z} := fun x xm y ym xy => xy.ne ((mem_singleton.mp xm).trans (mem_singleton.mp ym).symm)
  have vol := FiveHighParts.induced_volume G F
  change (∑ x∈F,(mask G F x).card)=2*(G.induce (F:Set V)).edgeFinset.card at vol
  rw [cover,vol,size,inner,independent_zero G {z} iz,sum_singleton,mask_add G z P Q sep] at outer
  change 2*13=_+0+2*(A.card+B.card) at outer
  have counts := rectangle_numbers (p:=P.card) (q:=Q.card) (a:=A.card) (b:=B.card) (missing:=H.card)
    (by omega) sort ⟨aPos,aLt⟩ ⟨bPos,bLt⟩ (by omega) forced
  obtain ⟨p3,q4,equal,families⟩ := counts
  have exactRect : A ×ˢ B=H := eq_of_subset_of_card_le rect (by rw [card_product,equal])
  refine Or.inr ⟨z,zf,P,Q,erase,sep,p3,q4,free r,free s,?_,families⟩
  intro i ip j jq
  constructor
  · rintro ij ⟨zi,zj⟩
    exact neighbor_independent G ht z i j ((G.mem_neighborFinset _ _).mpr zi) ((G.mem_neighborFinset _ _).mpr zj) ij
  · intro clean
    by_contra ij
    have m : (i,j)∈H := mem_filter.mpr ⟨mem_product.mpr ⟨ip,jq⟩,ij⟩
    obtain ⟨am,bm⟩ := mem_product.mp (exactRect.symm ▸ m : (i,j)∈A ×ˢ B)
    exact clean ⟨(G.mem_neighborFinset _ _).mp (mem_inter.mp am).1,(G.mem_neighborFinset _ _).mp (mem_inter.mp bm).1⟩

#print axioms thirteen_dominating_or_pentagon

/-- Every triangle-free thirteen-edge block on eight vertices can be split
into two parts which span at most one edge in total. -/
theorem thirteen_one_edge_partition (ht : G.CliqueFree 3) (F : Finset V) (fc : F.card=8)
    (size : (G.induce (F:Set V)).edgeFinset.card=13) :
    ∃ P Q : Finset V,P∪Q=F ∧ Disjoint P Q ∧
      (G.induce (P:Set V)).edgeFinset.card+(G.induce (Q:Set V)).edgeFinset.card≤1 := by
  classical
  have no_edges (X : Finset V) (ix : Independent G X) : (G.induce (X:Set V)).edgeFinset.card=0 := by
    have v := FiveHighParts.induced_volume G X
    change (∑ i∈X,(mask G X i).card)=2*(G.induce (X:Set V)).edgeFinset.card at v
    rw [independent_zero G X ix] at v
    omega
  rcases thirteen_dominating_or_pentagon G ht F fc size with ⟨r,_,s,_,rs,cover⟩|⟨z,zf,P,Q,join,sep,_,_,ip,iq,_,cases⟩
  · have free (x) : Independent G (mask G F x) := fun i im j jm =>
      neighbor_independent G ht x i j (mem_inter.mp im).1 (mem_inter.mp jm).1
    refine ⟨mask G F r,mask G F s,cover,mask_disjoint G ht F rs,?_⟩
    rw [no_edges _ (free r),no_edges _ (free s)]; decide
  have side (S R : Finset V) (j : S∪R=F.erase z) (d : Disjoint S R) (isS : Independent G S)
      (isR : Independent G R) (one : (mask G S z).card=1) :
      ∃ P Q : Finset V,P∪Q=F ∧ Disjoint P Q ∧
        (G.induce (P:Set V)).edgeFinset.card+(G.induce (Q:Set V)).edgeFinset.card≤1 := by
    have off : z∉S∪R := j ▸ notMem_erase z F
    have zs : z∉S := fun m => off (mem_union_left R m)
    have zr : z∉R := fun m => off (mem_union_right S m)
    have ie : Independent G {z} := fun x xm y ym xy => xy.ne ((mem_singleton.mp xm).trans (mem_singleton.mp ym).symm)
    have v := volume_union G S {z} (disjoint_singleton_right.mpr zs)
    rw [independent_zero G S isS,independent_zero G {z} ie,sum_singleton,one] at v
    have k := FiveHighParts.induced_volume G (S∪{z})
    change (∑ i∈S∪{z},(mask G (S∪{z}) i).card)=2*(G.induce (↑(S∪{z} : Finset V) : Set V)).edgeFinset.card at k
    refine ⟨S∪{z},R,?_,disjoint_union_left.mpr ⟨d,disjoint_singleton_left.mpr zr⟩,?_⟩
    · rw [union_singleton,insert_union,j,insert_erase zf]
    · rw [no_edges R isR]; omega
  rcases cases with ⟨one,_⟩|⟨_,one⟩
  · exact side P Q join sep ip iq one
  · exact side Q P ((union_comm ..).trans join) sep.symm iq ip one

#print axioms thirteen_one_edge_partition

/-- For each partition of the thirteen-edge residual, orient it in both
ways against the two root neighborhoods. The imbalance needed for the
seventeen-edge cut is smaller when residual vertices have lower degree. -/
theorem adjacent_sevens_thirteen_imbalance_cut_86 (ht : G.CliqueFree 3)
    (order : Fintype.card V=22) (cap : ∀ i,G.degree i≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let F := (A∪B)ᶜ
    let d := ∑ i∈F,(8-G.degree i)
    let count (X Y : Finset V) := ∑ i∈X,(G.neighborFinset i∩Y).card
    (G.induce (F:Set V)).edgeFinset.card=13 →
    ∀ P Q : Finset V,P∪Q=F → Disjoint P Q →
    let k := (G.induce (P:Set V)).edgeFinset.card+(G.induce (Q:Set V)).edgeFinset.card
    3+2*k≤d+Nat.dist (count P A+count Q B) (count Q A+count P B) →
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro A B F d count size P Q join pq k threshold
  have ab : Disjoint A B := by simpa [A,B,mask] using mask_disjoint G ht univ uv
  have fc : F.card=8 := by
    change (A∪B)ᶜ.card=8
    rw [card_compl,order,card_union_of_disjoint ab]
    change 22-((G.neighborFinset u).card+(G.neighborFinset v).card)=8
    rw [G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree,du,dv]
  have sep : Disjoint (A∪B) (P∪Q) := join ▸ disjoint_compl_right
  have cover : (A∪B)∪(P∪Q)=univ := join ▸ union_compl _
  have free (x) : Independent G (G.neighborFinset x) := fun i im j jm => neighbor_independent G ht x i j im jm
  have complement (S T U W : Finset V) (apart : Disjoint (S∪T) (U∪W)) (all' : (S∪T)∪(U∪W)=univ) :
      (S∪T)ᶜ=U∪W := by
    ext i
    have m := all'.symm ▸ mem_univ i
    exact ⟨fun h => (mem_union.mp m).resolve_left (mem_compl.mp h),
      fun h => mem_compl.mpr fun n => Finset.disjoint_left.mp apart n h⟩
  have cost (S T : Finset V) (st : Disjoint S T) (total : S∪T=P∪Q) :
      lossOn G univ (fun x => decide (x∈A∪S))=
        2*((G.induce (S:Set V)).edgeFinset.card+(G.induce (T:Set V)).edgeFinset.card+count S A+count T B) := by
    have j' : (A∪B)∪(S∪T)=univ := total ▸ cover
    have dc : Disjoint (A∪B) (S∪T) := total ▸ sep
    have mix : Disjoint (A∪S) (B∪T) := disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨ab,dc.mono subset_union_left subset_union_right⟩,
       disjoint_union_right.mpr ⟨dc.symm.mono subset_union_left subset_union_right,st⟩⟩
    have j : (A∪S)∪(B∪T)=univ := by rw [←j']; ac_rfl
    have volume (X : Finset V) : (∑ i∈X,(mask G X i).card)=2*(G.induce (X:Set V)).edgeFinset.card :=
      FiveHighParts.induced_volume G X
    rw [loss_by_sides,complement A S B T mix j,volume_union G A S (dc.mono subset_union_left subset_union_left),
      volume_union G B T (dc.mono subset_union_right subset_union_right),independent_zero G A (free u),
      independent_zero G B (free v),volume,volume]
    change _+2*count S A+(_+2*count T B)=_
    omega
  have tally (i : V) : (mask G (A∪B) i).card+(mask G F i).card+(8-G.degree i)=8 := by
    have h := mask_add G i (A∪B) F (show Disjoint (A∪B) F from disjoint_compl_right)
    rw [show (A∪B)∪F=univ from union_compl _] at h
    have eq : (mask G univ i).card=G.degree i := by simp [mask]
    have := cap i
    omega
  have sum := sum_congr (s₁:=F) rfl fun i _ => tally i
  have v : (∑ i∈F,(mask G F i).card)=2*(G.induce (F:Set V)).edgeFinset.card := FiveHighParts.induced_volume G F
  rw [sum_add_distrib,sum_add_distrib,v,size,sum_const,fc,Nat.nsmul_eq_mul] at sum
  have partition : (∑ i∈F,(mask G (A∪B) i).card)=count P A+count Q B+(count Q A+count P B) := by
    rw [←join,sum_union pq]
    simp only [mask_add G _ A B ab,sum_add_distrib]
    change (count P A+count P B)+(count Q A+count Q B)=_
    omega
  rw [partition] at sum
  change count P A+count Q B+(count Q A+count P B)+2*13+d=8*8 at sum
  by_cases first : count P A+count Q B≤count Q A+count P B
  · rw [Nat.dist_eq_sub_of_le first] at threshold
    have c := cost P Q pq rfl
    exact ⟨fun x => decide (x∈A∪P),by rw [c]; dsimp [k] at threshold; omega⟩
  · rw [Nat.dist_eq_sub_of_le_right (le_of_not_ge first)] at threshold
    have c := cost Q P pq.symm (union_comm ..)
    exact ⟨fun x => decide (x∈A∪Q),by rw [c]; dsimp [k] at threshold; omega⟩

#print axioms adjacent_sevens_thirteen_imbalance_cut_86

namespace DenseThirteen
private def weights (second : Bool) : Fin 5 → ℕ :=
  if second then ![1,1,2,2,2] else ![1,1,3,2,1]

private theorem necklace {a b : ℕ} (sizes : (a=1 ∧ (b=1 ∨ b=2 ∨ b=3)) ∨ (a=2 ∧ b=1)) :
    ∃ t : Bool,∃ r : Fin 5,∃ backwards : Bool,∀ i : Fin 5,
      (![1,a,4-b,3-a,b] : Fin 5 → ℕ) i=weights t (if backwards then r-i else r+i) := by
  rcases sizes with ⟨rfl,h⟩|⟨rfl,rfl⟩
  · rcases h with rfl|rfl|rfl <;> decide
  · decide
end DenseThirteen

/-- In the alternative without a dominating edge the entire residual
is a blow-up of a five-cycle with one of two cyclic multiplicity patterns. -/
theorem thirteen_two_pentagons (ht : G.CliqueFree 3) (F : Finset V) (fc : F.card=8)
    (size : (G.induce (F:Set V)).edgeFinset.card=13)
    (no : ¬∃ r∈F,∃ s∈F,G.Adj r s ∧ (G.neighborFinset r∩F)∪(G.neighborFinset s∩F)=F) :
    ∃ tag : V → Fin 5,(∀ x∈F,∀ y∈F,G.Adj x y ↔ tag x+1=tag y ∨ tag y+1=tag x) ∧
    ∃ t : Bool,∃ r : Fin 5,∃ backwards : Bool,∀ i : Fin 5,
      (F.filter (fun x => tag x=i)).card=
        (if t then (![1,1,2,2,2] : Fin 5 → ℕ) else ![1,1,3,2,1])
          (if backwards then r-i else r+i) := by
  classical
  obtain ⟨z,zf,P,Q,join,sep,pc,qc,ip,iq,cross,sizes⟩ :=
    (thirteen_dominating_or_pentagon G ht F fc size).resolve_left no
  let I := G.neighborFinset z∩P
  let J := G.neighborFinset z∩Q
  let blocks : Fin 5 → Finset V := ![{z},I,Q\J,P\I,J]
  let tag (x : V) : Fin 5 := if x=z then 0 else if x∈P then (if G.Adj z x then 1 else 3)
    else (if G.Adj z x then 4 else 2)
  have zp : z∉P := fun h => (notMem_erase z F) (join ▸ mem_union_left Q h)
  have zq : z∉Q := fun h => (notMem_erase z F) (join ▸ mem_union_right P h)
  have pq {x} (p : x∈P) : x∉Q := Finset.disjoint_left.mp sep p
  have where' (x) (xf : x∈F) (xz : x≠z) : x∈P ∨ x∈Q := mem_union.mp
    (join.symm ▸ mem_erase.mpr ⟨xz,xf⟩ : x∈P∪Q)
  have info (x) (xf : x∈F) :
      (tag x=0 ↔ x=z) ∧ ((tag x=1 ∨ tag x=3) ↔ x∈P) ∧
      ((tag x=2 ∨ tag x=4) ↔ x∈Q) ∧ ((tag x=1 ∨ tag x=4) ↔ G.Adj z x) := by
    by_cases xz : x=z
    · subst x; simp [tag,zp,zq]
    rcases where' x xf xz with p|q
    · by_cases a : G.Adj z x <;> simp [tag,xz,p,pq p,a]
    · have p : x∉P := fun h => pq h q
      by_cases a : G.Adj z x <;> simp [tag,xz,p,q,a]
  have neighbor : ∀ i j : Fin 5,(i+1=j ∨ j+1=i) ↔
      (i=0 ∧ (j=1 ∨ j=4)) ∨ (j=0 ∧ (i=1 ∨ i=4)) ∨
      ((((i=1 ∨ i=3) ∧ (j=2 ∨ j=4)) ∨ ((j=1 ∨ j=3) ∧ (i=2 ∨ i=4))) ∧
        ¬((i=1 ∨ i=4) ∧ (j=1 ∨ j=4))) := by decide
  refine ⟨tag,?_,?_⟩
  · intro x xf y yf
    obtain ⟨xz,xp,xq,xn⟩ := info x xf
    obtain ⟨yz,yp,yq,yn⟩ := info y yf
    rw [neighbor,xz,xp,xq,xn,yz,yp,yq,yn]
    constructor
    · intro xy
      by_cases xe : x=z
      · exact Or.inl ⟨xe,xe ▸ xy⟩
      by_cases ye : y=z
      · exact Or.inr (Or.inl ⟨ye,ye ▸ xy.symm⟩)
      refine Or.inr (Or.inr ⟨?_,fun ⟨zx,zy⟩ => neighbor_independent G ht z x y
        ((G.mem_neighborFinset _ _).mpr zx) ((G.mem_neighborFinset _ _).mpr zy) xy⟩)
      rcases where' x xf xe with p|q <;> rcases where' y yf ye with p'|q'
      · exact False.elim (ip x p y p' xy)
      · exact Or.inl ⟨p,q'⟩
      · exact Or.inr ⟨p',q⟩
      · exact False.elim (iq x q y q' xy)
    · rintro (⟨rfl,adj⟩|⟨rfl,adj⟩|⟨h,clean⟩)
      · exact adj
      · exact adj.symm
      · rcases h with ⟨p,q⟩|⟨p,q⟩
        · exact (cross x p y q).mpr clean
        · exact ((cross y p x q).mpr (fun h => clean h.symm)).symm
  · have sub : P∪Q⊆F := join ▸ erase_subset ..
    have ps : P⊆F := subset_union_left.trans sub
    have qs : Q⊆F := subset_union_right.trans sub
    have block_sub (i : Fin 5) : blocks i⊆F := by
      fin_cases i
      · exact singleton_subset_iff.mpr zf
      · exact inter_subset_right.trans ps
      · exact sdiff_subset.trans qs
      · exact sdiff_subset.trans ps
      · exact inter_subset_right.trans qs
    have exactTag (x) (xf : x∈F) (i : Fin 5) : tag x=i ↔ x∈blocks i := by
      obtain ⟨xz,xp,xq,xn⟩ := info x xf
      have e : x∈G.neighborFinset z ↔ G.Adj z x := G.mem_neighborFinset _ _
      fin_cases i <;> simp [blocks,I,J,e,←xz,←xp,←xq,←xn]
      all_goals generalize tag x=t
      all_goals fin_cases t <;> decide
    have cardEq (i : Fin 5) : (F.filter (fun x => tag x=i)).card=(blocks i).card := by
      congr 1
      ext x
      exact ⟨fun h => (exactTag x (mem_filter.mp h).1 i).mp (mem_filter.mp h).2,
        fun h => mem_filter.mpr ⟨block_sub i h,(exactTag x (block_sub i h) i).mpr h⟩⟩
    obtain ⟨t,r,b,rows⟩ := DenseThirteen.necklace sizes
    refine ⟨t,r,b,fun i => (cardEq i).trans (Eq.trans ?_ (rows i))⟩
    change (blocks i).card=(![1,I.card,4-J.card,3-I.card,J.card] : Fin 5 → ℕ) i
    fin_cases i <;> simp [blocks,card_sdiff_of_subset (show J⊆Q from inter_subset_right),
      card_sdiff_of_subset (show I⊆P from inter_subset_right),pc,qc]

#print axioms thirteen_two_pentagons

open private root_sides from BicliqueRoot
open private central_row from FiveCenters
open private residual_edge_frame from AdjacentNine

/-- Cross edges between the two central six-sets are determined by their
residual neighborhoods. A central vertex with residual support S misses
exactly |S|-1 plus its degree deficit on the opposite side. The total
number of missing pairs plus the residual degree deficit is fourteen. -/
theorem adjacent_sevens_thirteen_central_pairs_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ i,G.degree i≤8) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let U := (G.neighborFinset u).erase v
    let D := (G.neighborFinset v).erase u
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let J (x : V) := G.neighborFinset x∩F
    let H := (U ×ˢ D).filter fun ij => ¬G.Adj ij.1 ij.2
    (G.induce (F:Set V)).edgeFinset.card=13 →
    (∀ i∈U,∀ j∈D,G.Adj i j ↔ Disjoint (J i) (J j)) ∧
    (∀ i∈U,(D\G.neighborFinset i).card+1=(J i).card+(8-G.degree i)) ∧
    (∀ j∈D,(U\G.neighborFinset j).card+1=(J j).card+(8-G.degree j)) ∧
    H.card+(∑ i∈F,(8-G.degree i))=14 := by
  classical
  intro U D F J H size
  let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
  obtain ⟨cover,sep,uc,dc,iu,id'⟩ := root_sides G sat.prop uv du dv
  change U∪D=C at cover
  change Disjoint U D at sep
  have us : U⊆C := cover ▸ subset_union_left
  have ds : D⊆C := cover ▸ subset_union_right
  have relation (i) (im : i∈U) (j) (jm : j∈D) : G.Adj i j ↔ Disjoint (J i) (J j) := by
    constructor
    · exact fun e => mask_disjoint G sat.prop F e
    · intro dis
      by_contra gap
      have ne : i≠j := fun e => Finset.disjoint_left.mp sep im (e ▸ jm)
      obtain ⟨s,hi,hj,ci,cj⟩ := exists_of_maximal_cliqueFree_not_adj (n:=2) sat ne gap
      have one : s.card=1 := by have h := ci.2; rw [card_insert_of_notMem hi] at h; omega
      obtain ⟨w,rfl⟩ := card_eq_one.mp one
      have iw : G.Adj i w := ci.1 (by simp) (by simp) (by simpa using hi)
      have jw : G.Adj j w := cj.1 (by simp) (by simp) (by simpa using hj)
      have wf : w∈F := mem_compl.mpr fun m => (mem_union.mp m).elim
        (fun n => neighbor_independent G sat.prop u i w (mem_erase.mp im).2 n iw)
        (fun n => neighbor_independent G sat.prop v j w (mem_erase.mp jm).2 n jw)
      exact Finset.disjoint_left.mp dis (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr iw,wf⟩)
        (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr jw,wf⟩)
  have row (P Q : Finset V) (join : P∪Q=C) (pq : Disjoint P Q) (ip : Independent G P)
      (six : Q.card=6) (x) (xm : x∈P) : (Q\G.neighborFinset x).card+1=(J x).card+(8-G.degree x) := by
    have no : mask G P x=∅ := eq_empty_iff_forall_notMem.mpr fun i im =>
      ip x xm i (mem_inter.mp im).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp im).1)
    have parts := mask_add G x P Q pq
    rw [join,no,card_empty,zero_add] at parts
    have xc : x∈C := join ▸ mem_union_left Q xm
    have center := central_row G sat.prop uv x xc
    change 1+(mask G C x).card+(J x).card=G.degree x at center
    have sub : (mask G Q x).card≤Q.card := card_le_card inter_subset_right
    have gap : (Q\G.neighborFinset x).card=Q.card-(mask G Q x).card := by simp only [card_sdiff,mask]
    have := cap x
    omega
  refine ⟨relation,row U D cover sep iu dc,row D U ((union_comm ..).trans cover) sep.symm id' uc,?_⟩
  let N := G.neighborFinset u∪G.neighborFinset v
  let R : Finset V := {u,v}
  obtain ⟨fc,cc,_,width,_⟩ := residual_edge_frame G sat.prop order cap uv du dv
  change F.card=8 at fc
  change C.card=12 at cc
  have rs : R⊆N := insert_subset (mem_union_right _ ((G.mem_neighborFinset _ _).mpr uv.symm))
    (singleton_subset_iff.mpr (mem_union_left _ ((G.mem_neighborFinset _ _).mpr uv)))
  have apart : Disjoint R C := Finset.disjoint_left.mpr fun _ rm cm => (mem_sdiff.mp cm).2 rm
  have tot := G.sum_degrees_eq_twice_card_edges
  rw [mass,←sum_add_sum_compl N,←show R∪C=N from union_sdiff_of_subset rs,sum_union apart,show R∪C=N from union_sdiff_of_subset rs] at tot
  have root : (∑ i∈R,G.degree i)=14 := by change (∑ i∈({u,v}:Finset V),G.degree i)=14; rw [sum_pair uv.ne,du,dv]
  change (∑ i∈R,G.degree i)+(∑ i∈C,G.degree i)+(∑ i∈F,G.degree i)=_ at tot
  rw [root] at tot
  have tally := sum_congr (s₁:=F) rfl (fun i _ => show (8-G.degree i)+G.degree i=8 from Nat.sub_add_cancel (cap i))
  rw [sum_add_distrib,sum_const,fc,Nat.nsmul_eq_mul] at tally
  have sums := sum_congr (s₁:=F) rfl (fun i im => width i im)
  change (∑ i∈F,((mask G C i).card+((mask G F i).card+(8-G.degree i))))=(∑ _i∈F,8) at sums
  have volF : (∑ i∈F,(mask G F i).card)=2*(G.induce (F:Set V)).edgeFinset.card := FiveHighParts.induced_volume G F
  rw [sum_add_distrib,sum_add_distrib,sum_const,fc,Nat.nsmul_eq_mul,volF,size] at sums
  have scan := sum_congr (s₁:=C) rfl fun i im => central_row G sat.prop uv i im
  change (∑ i∈C,(1+(mask G C i).card+(mask G F i).card))=∑ i∈C,G.degree i at scan
  have central := volume_union G U D sep
  rw [cover,independent_zero G U iu,independent_zero G D id',internal_sum G D U] at central
  rw [sum_add_distrib,sum_add_distrib,sum_const,cc,Nat.nsmul_eq_mul,internal_sum G C F,central] at scan
  have holes := DenseThirteen.count_holes G U D
  change (∑ i∈U,(mask G D i).card)+H.card=U.card*D.card at holes
  rw [uc,dc] at holes
  omega

#print axioms adjacent_sevens_thirteen_central_pairs_86
end Erdos23AdjacentNine
