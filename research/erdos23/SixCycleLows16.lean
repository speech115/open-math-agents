import SixCycleSides16

/-! The two isolated rows contribute an odd number of incidences to either
low pair of the four-cycle. One isolated row uses an entire side and the
other uses one low from each side. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SixCycleLows16
open SixteenExchange (lows uniques fullRows)
open LowPairs16 (lowPair)
open FiveTotals16 (edgesOn)
open SixCycleSides16 (Frame)
open SixCycleQuot16 (Representatives)
open private mask mask_add internal_sum Independent neighbor_independent from AdjacentNine
open private cross_count crosses from SixBipartition16
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

theorem section_mask (A : Finset V) (sub : A⊆lows G) (x : V) :
    mask G A x=lowPair G x∩A := by simp only [mask,LowPairs16.lowPair,inter_assoc,inter_eq_right.mpr sub]

private theorem side_odd (F : Frame G) (tri : G.CliqueFree 3) (R : Representatives G (uniques G)ᶜ)
    (sub : lows G⊆uniques G) (one : edgesOn G (lows G)=1) (odd : ∀ i∈lows G,¬2 ∣ G.degree i) :
    ¬2 ∣ ∑ x∈F.I,(mask G F.A x).card := by
  classical
  let A := F.A
  let B := F.B
  let L := lows G
  let U := fullRows G
  have cover : A∪B=L := F.lows_eq
  have asub : A⊆L := cover ▸ subset_union_left
  have bsub : B⊆L := cover ▸ subset_union_right
  have ind (S : Finset V) (x : V) (eq : lowPair G x=S) : Independent G S :=
    fun i im j jm => neighbor_independent G tri x i j (mem_inter.mp (eq.symm ▸ im : i∈lowPair G x)).1
      (mem_inter.mp (eq.symm ▸ jm : j∈lowPair G x)).1
  obtain ⟨x,xm⟩ := card_pos.mp (show 0<F.X.card by rw [F.xc]; decide)
  obtain ⟨y,ym⟩ := card_pos.mp (show 0<F.Y.card by rw [F.yc]; decide)
  have ia := ind _ _ (F.left x xm)
  have ib := ind _ _ (F.right y ym)
  have rev : B∪A=L := (union_comm ..).trans F.lows_eq
  have lowSum : (∑ i∈A,(mask G L i).card)=1 := by
    rw [←cover,sum_congr rfl (fun i im => congrArg card (crosses G A B ia i im))]
    exact (cross_count G B A L F.apart.symm rev ib ia).trans one
  have row (i : V) : G.degree i=(mask G L i).card+(mask G U i).card+2*(mask G R.vertices i).card := by
    have h := mask_add G i (uniques G) (uniques G)ᶜ disjoint_compl_right
    have k := mask_add G i L U (show Disjoint L U from disjoint_sdiff)
    rw [show L∪U=uniques G from union_sdiff_of_subset sub] at k
    rw [union_compl _,show mask G univ i=G.neighborFinset i by simp [mask],G.card_neighborFinset_eq_degree,k] at h
    exact h.trans (congrArg (_ + ·) (R.neighbours i))
  have evenSum : 2 ∣ ∑ i∈A,G.degree i := by
    obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp F.ac
    change A={a,b} at eq
    have oa : ¬2 ∣ G.degree a := odd a (asub (eq ▸ mem_insert_self ..)); have ob := odd b (asub (eq ▸ mem_insert_of_mem (mem_singleton_self _)))
    rw [eq,sum_insert (by simpa using ab),sum_singleton]; omega
  have total := sum_congr (s₁:=A) rfl (fun i _ => row i)
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,lowSum,internal_sum G A U] at total
  have lx (v) (vm : v∈F.X) : (mask G A v).card=2 := by
    rw [section_mask G A asub v,F.left _ vm,inter_self,F.ac]
  have ry (v) (vm : v∈F.Y) : (mask G A v).card=0 := by
    rw [section_mask G A asub v,F.right _ vm,Finset.disjoint_iff_inter_eq_empty.mp F.apart.symm,card_empty]
  change _=1+(∑ v∈fullRows G,(mask G A v).card)+_ at total
  rw [←F.full,sum_union F.isoSep,sum_union F.sep,sum_congr rfl lx,sum_congr rfl ry,sum_const,sum_const,
    Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,F.xc,F.yc] at total
  change ¬2 ∣ ∑ x∈F.I,(mask G A x).card
  omega

/-- Orient the sides and order the two isolated vertices by their low pairs. -/
theorem orient_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (fun v => G.neighborFinset v)).card=16) (p : V) (dp : G.degree p=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (F : Frame G) (R : Representatives G (uniques G)ᶜ) :
    ∃ (K : Frame G) (u v : V),u≠v ∧ K.I={u,v} ∧ lowPair G u=K.A ∧
      (lowPair G v∩K.A).card=1 ∧ (lowPair G v∩K.B).card=1 := by
  classical
  have ht : 14≤(univ.image (fun v => G.neighborFinset v)).card := by omega
  obtain ⟨_,sub,_,_⟩ := ContactBudget85.low_contact_budget_85 G sat order mass cap ht p dp bad
  obtain ⟨_,two,one,_⟩ := SixOriginalCut16.remaining_double_contacts_85 G sat order mass cap types p dp bad
  have floor := (FourFinish85.remaining_five_six_85 G sat order mass cap ht bad).1
  have no6 := (TripleTwo85.minimum_five_remaining_85 G sat order mass cap ht p dp bad).2.1
  have odd (i) (il : i∈lows G) : ¬2 ∣ G.degree i := by
    have lt : G.degree i<8 := (mem_filter.mp il).2
    have lower := floor i
    have ne : G.degree i≠6 := fun h => notMem_empty i
      (card_eq_zero.mp no6 ▸ (mem_filter.mpr ⟨mem_univ i,h⟩ : i∈univ.filter fun v => G.degree v=6))
    omega
  have h := side_odd G F sat.prop R sub one odd
  obtain ⟨i,j,ij,iso⟩ := card_eq_two.mp F.ic
  rw [iso,sum_insert (by simpa using ij),sum_singleton] at h
  have iu : i∈fullRows G := F.full ▸ mem_union_right _ (iso ▸ mem_insert_self ..)
  have ju : j∈fullRows G := F.full ▸ mem_union_right _ (iso ▸ mem_insert_of_mem (mem_singleton_self _))
  have asub : F.A⊆lows G := F.lows_eq ▸ subset_union_left
  have bsub : F.B⊆lows G := F.lows_eq ▸ subset_union_right
  let a := fun x => (lowPair G x∩F.A).card
  let b := fun x => (lowPair G x∩F.B).card
  have split (x) (xm : x∈fullRows G) : a x+b x=2 := by
    have z := mask_add G x F.A F.B F.apart
    rw [F.lows_eq,section_mask G _ asub,section_mask G _ bsub] at z
    exact z.symm.trans (two x xm)
  rw [section_mask G _ asub,section_mask G _ asub] at h
  change ¬2 ∣ a i+a j at h
  have orderRows (u v : V) (uv : u≠v) (is : F.I={u,v}) (uf : u∈fullRows G)
      (ai : a u=0 ∨ a u=2) (av : a v=1) (bv : b v=1) :
      ∃ (K : Frame G) (u v : V),u≠v ∧ K.I={u,v} ∧ lowPair G u=K.A ∧
        (lowPair G v∩K.A).card=1 ∧ (lowPair G v∩K.B).card=1 := by
    have eq (S : Finset V) (sc : S.card=2) (inter : (lowPair G u∩S).card=2) : lowPair G u=S := by
      have e : lowPair G u∩S=lowPair G u := eq_of_subset_of_card_le inter_subset_left (by rw [inter,two u uf])
      exact e.symm.trans (eq_of_subset_of_card_le inter_subset_right (by rw [sc,inter]))
    rcases ai with az|atwo
    · have sum := split u uf
      exact ⟨F.flip,u,v,uv,is,eq F.B F.bc (by change b u=2; omega),bv,av⟩
    · exact ⟨F,u,v,uv,is,eq F.A F.ac atwo,av,bv⟩
  have hi := split i iu; have hj := split j ju
  by_cases mixed : a j=1
  · exact orderRows i j ij iso iu (by omega) mixed (by omega)
  · exact orderRows j i ij.symm (iso.trans (pair_comm ..)) ju (by omega) (by omega) (by omega)

#print axioms orient_85
end Erdos23AdjacentNine.SixCycleLows16
