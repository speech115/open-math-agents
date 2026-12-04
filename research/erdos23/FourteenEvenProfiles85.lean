import FourteenEightPairs85
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FourteenEvenProfiles85
open ThreeSixTraces85
open RepeatedLayout15 (repeated)
open TripleProfileFrontier85 (tripleTypes)
open FiveTotals16 (edgesOn)
open private N S from Deficit85
open private mask mask_add volume_peel internal_sum neighbor_independent FiveHighParts.induced_volume from AdjacentNine
open private hits from ThreeSixCut85
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- In a triangle-free induced subgraph with even degrees and an odd edge
count, every vertex cover has at least three members. -/
theorem cover_three (tri : G.CliqueFree 3) (B A : Finset V) (ab : A⊆B)
    (ind : G.IsIndepSet (A : Set V)) (even : ∀ v∈B,2 ∣ (mask G B v).card)
    (odd : edgesOn G B%2=1) : 3≤(B\A).card := by
  classical
  let T := B\A
  have dis : Disjoint A T := disjoint_sdiff
  have join : A∪T=B := union_sdiff_of_subset ab
  have no (x) (xm : x∈A) : mask G A x=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y ym
    have adj := (G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1
    exact ind xm (mem_inter.mp ym).2 adj.ne adj
  have zero : edgesOn G A=0 := by
    have h : (∑ x∈A,(mask G A x).card)=2*edgesOn G A := FiveHighParts.induced_volume G A
    rw [sum_congr (s₁:=A) rfl (fun x m => congrArg card (no x m))] at h
    simpa using h.symm
  have parity (x) (xm : x∈A) : 2 ∣ (mask G T x).card := by
    have h := mask_add G x A T dis
    rw [join,no x xm,card_empty,zero_add] at h
    exact h ▸ even x (ab xm)
  have e := PairTransversal15.edge_union G A T dis
  rw [join,zero,zero_add,internal_sum G T A] at e
  have ed : 2 ∣ ∑ x∈A,(mask G T x).card := dvd_sum parity
  let H := G.induce (T : Set V)
  obtain ⟨f,fm⟩ := card_pos.mp (show 0<edgesOn G T by omega)
  obtain ⟨⟨y,z⟩,rfl⟩ := f.exists_rep
  have yz : G.Adj y.val z.val := H.mem_edgeFinset.mp fm
  by_contra! small
  change T.card<3 at small
  have pair : ({y.val,z.val} : Finset V)=T := eq_of_subset_of_card_le
    (insert_subset y.property (singleton_subset_iff.mpr z.property)) (by rw [card_pair yz.ne]; omega)
  have none (x) (xm : x∈A) : mask G T x=∅ := by
    have proper : mask G T x≠T := by
      intro all
      exact neighbor_independent G tri x y.val z.val
        (mem_inter.mp (show y.val∈mask G T x by rw [all]; exact y.property)).1
        (mem_inter.mp (show z.val∈mask G T x by rw [all]; exact z.property)).1 yz
    have less := card_lt_card (ssubset_of_subset_of_ne (inter_subset_right : mask G T x⊆T) proper)
    have p := parity x xm
    change (mask G T x).card<T.card at less
    exact card_eq_zero.mp (by omega)
  have ny : mask G A y.val=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x xm
    have adj := ((G.mem_neighborFinset _ _).mp (mem_inter.mp xm).1).symm
    have h : y.val∈mask G T x := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr adj,y.property⟩
    rw [none x (mem_inter.mp xm).2] at h
    exact notMem_empty _ h
  have yy : mask G T y.val={z.val} := by
    ext v
    constructor
    · intro h
      obtain ⟨adj,vt⟩ := mem_inter.mp h
      have vm : v∈({y.val,z.val} : Finset V) := pair.symm ▸ vt
      rcases mem_insert.mp vm with eq|vz
      · exact False.elim (((G.mem_neighborFinset _ _).mp adj).ne eq.symm)
      · exact vz
    · intro h
      have vz := mem_singleton.mp h
      exact vz ▸ mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr yz,z.property⟩
  have h := mask_add G y.val A T dis
  rw [join,ny,yy,card_empty,card_singleton] at h
  have ep := even y.val (mem_sdiff.mp y.property).1
  omega

private theorem split_triple (K : Case G) {a : V} (ap : a∈repeated G)
    (unique : tripleTypes G={N G a})
    (ar : ((repeated G).filter fun v => N G v=N G a).card=3) :
    let C := insert a (S G)
    let D := (repeated G).erase a
    Disjoint D C ∧ C∪D=univ ∧
    ∀ Y∈D.image (N G),(D.filter fun x => N G x=Y).card=2 := by
  classical
  let P := repeated G
  let B := S G
  intro C D
  have sizes := (FifteenEvenRows85.multiplicities K).1
  have cut : Disjoint D C := disjoint_left.mpr fun v vm cm => (mem_insert.mp cm).elim (mem_erase.mp vm).1 (mem_compl.mp (mem_of_mem_erase vm))
  have allv : C∪D=univ := by
    ext v; simp only [mem_union,C,D,mem_insert,mem_erase,mem_univ,iff_true]
    by_cases e : v=a
    · exact Or.inl (Or.inl e)
    · by_cases b : v∈B
      · exact Or.inl (Or.inr b)
      · exact Or.inr ⟨e,mem_compl.mpr b⟩
  have pairs (Z) (zm : Z∈D.image (N G)) : (D.filter fun v => N G v=Z).card=2 := by
    have zp : Z∈P.image (N G) := image_subset_image (erase_subset a P) zm
    rw [show (D.filter fun v => N G v=Z)=(P.filter fun v => N G v=Z).erase a by change ((P.erase a).filter _)=(P.filter _).erase a; ext v; simp only [mem_filter,mem_erase,and_assoc]]
    by_cases r : N G a=Z
    · subst Z; rw [card_erase_of_mem (show a∈P.filter (fun x => N G x=N G a) from mem_filter.mpr ⟨ap,rfl⟩),ar]
    · rw [erase_eq_of_notMem (show a∉P.filter (fun x => N G x=Z) from fun m => r (mem_filter.mp m).2)]
      apply (sizes Z zp).resolve_right
      exact fun three => r (mem_singleton.mp (unique ▸ (mem_filter.mpr ⟨zp,three⟩ : Z∈tripleTypes G))).symm
  exact ⟨cut,allv,pairs⟩

/-- Keeping one member of the unique triple and all seven singletons
leaves an eight-set of even degrees and odd edge count. A repeated low
would place all but two of those vertices in an independent set. -/
theorem seven_single (K : Case G) (fourteen : (univ.image (N G)).card=14)
    (seven : ((repeated G).image (N G)).card=7) : lows G⊆S G := by
  classical
  let P := repeated G
  let B := S G
  obtain ⟨rows,total,_⟩ := FourteenTripleRows85.counts K fourteen
  have bc : B.card=7 := by change (S G).card=7; omega
  have one : (tripleTypes G).card=1 := by omega
  obtain ⟨Y,unique⟩ := card_eq_one.mp one
  have ym : Y∈tripleTypes G := by rw [unique]; simp
  obtain ⟨im,ar⟩ := mem_filter.mp ym
  obtain ⟨a,ap,rfl⟩ := mem_image.mp im
  let C := insert a B
  let D := P.erase a
  have abc : a∉B := mem_compl.mp ap
  have cc : C.card=8 := by rw [show C=insert a B from rfl,card_insert_of_notMem abc,bc]
  obtain ⟨cut,allv,pairs⟩ := split_triple K ap unique ar
  obtain ⟨even,odd⟩ := FourteenEightPairs85.pair_remainder K C D cut.symm allv pairs
  intro x xl
  by_contra off
  obtain ⟨inN,num⟩ := FifteenEvenRows85.repeated_low_neighbours K xl off
  have sub : roots G⊆C := fun z m => mem_insert_of_mem (mem_sdiff.mp m).1
  have ind : G.IsIndepSet (roots G : Set V) := fun u hu v hv _ =>
    neighbor_independent G K.sat.prop x u v (inN hu) (inN hv)
  have h := cover_three K.sat.prop C (roots G) sub ind (fun v _ => even v) odd
  rw [card_sdiff_of_subset sub,cc] at h
  change (S G).card=7 at bc
  omega

/-- For six double rows and one triple, both the eight surviving vertices
and the seven representatives of removed pairs induce precisely nine edges. -/
theorem seven_budget (K : Case G) (fourteen : (univ.image (N G)).card=14)
    (seven : ((repeated G).image (N G)).card=7) {a} (ap : a∈repeated G)
    (three : ((repeated G).filter fun x => N G x=N G a).card=3) (R : Finset V)
    (cov : R.image (N G)=((repeated G).erase a).image (N G)) (inj : Set.InjOn (N G) (↑R)) :
    edgesOn G (insert a (S G))=9 ∧ edgesOn G R=9 := by
  classical
  let B := S G
  let C := insert a B
  let D := (repeated G).erase a
  let U := roots G
  let L := lows G
  obtain ⟨rows,total,_⟩ := FourteenTripleRows85.counts K fourteen
  have bc : B.card=7 := by change (S G).card=7; omega
  have one : (tripleTypes G).card=1 := by omega
  obtain ⟨Y,eq⟩ := card_eq_one.mp one
  have ym : N G a∈tripleTypes G := mem_filter.mpr ⟨mem_image_of_mem _ ap,three⟩
  have ay := mem_singleton.mp (eq ▸ ym)
  obtain ⟨cut,allv,pairs⟩ := split_triple K ap (by rwa [ay]) three
  have abc : a∉B := mem_compl.mp ap
  have cc : C.card=8 := by rw [show C=insert a B from rfl,card_insert_of_notMem abc,bc]
  have sum := card_union_of_disjoint cut.symm
  rw [allv,card_univ,K.order,cc] at sum
  have dc : D.card=14 := by change 22=8+D.card at sum; omega
  obtain ⟨even,odd⟩ := FourteenEightPairs85.pair_remainder K C D cut.symm allv pairs
  have upper := SixPairTen85.eight_even_odd G K.sat.prop C cc (fun v _ => even v) odd
  obtain ⟨quad,_⟩ := PairTransversal15.doubling G D R cov inj pairs
  have sub := seven_single K fourteen seven
  have full (v) (vd : v∈D) : G.degree v=8 := high K fun l => mem_compl.mp (mem_of_mem_erase vd) (sub l)
  have vol (T : Finset V) : (∑ x∈T,(mask G T x).card)=2*edgesOn G T := FiveHighParts.induced_volume G T
  have peel := volume_peel G C D cut.symm
  rw [allv,vol D,vol C] at peel
  simp only [mask,inter_univ,G.card_neighborFinset_eq_degree,G.sum_degrees_eq_twice_card_edges,K.mass] at peel
  rw [sum_congr (s₁:=D) rfl full,sum_const,Nat.nsmul_eq_mul,dc,quad] at peel
  have lc : L.card=3 := low_count K
  have uc : U.card=4 := by change (B\L).card=4; rw [card_sdiff_of_subset sub,bc,lc]
  have parts : U∪L=B := sdiff_union_of_subset sub
  have dis : Disjoint U L := disjoint_sdiff_self_left
  have mono {X : Finset V} (xc : X⊆C) (v) : (mask G X v).card≤(mask G C v).card :=
    card_le_card fun _ m => mem_inter.mpr ⟨(mem_inter.mp m).1,xc (mem_inter.mp m).2⟩
  have lowin : L⊆C := sub.trans (subset_insert _ _)
  have highin : U⊆C := fun _ m => mem_insert_of_mem (mem_sdiff.mp m).1
  have touches (v) (vm : v∈U) : 1≤(mask G L v).card := card_pos.mpr (hits K vm)
  have udeg := sum_le_sum (s:=U) fun v vm => show 2≤(mask G C v).card by
    have pos := (touches v vm).trans (mono lowin v); have e := even v; omega
  rw [sum_const,Nat.nsmul_eq_mul,uc] at udeg
  have inc := sum_le_sum touches
  rw [sum_const,Nat.nsmul_eq_mul,uc,internal_sum G U L] at inc
  have ldeg := sum_le_sum (s:=L) fun v _ => mono highin v
  have bsum := sum_union dis (f:=fun v => (mask G C v).card)
  rw [parts] at bsum
  have csum := vol C
  change (∑ x∈insert a B,(mask G C x).card)=2*edgesOn G C at csum
  rw [sum_insert abc] at csum
  change edgesOn G C=9 ∧ edgesOn G R=9
  omega

/-- All potential counterexamples in the 85-edge even-degree profile with
at least fourteen rows have exactly fourteen. The three low rows are
singletons. The only remaining counts (repeated rows, triple rows) are
(5,3), (6,2), and (7,1). -/
theorem remaining (K : Case G) (many : 14≤(univ.image (N G)).card) :
    let k := ((repeated G).image (N G)).card
    let t := (tripleTypes G).card
    (univ.image (N G)).card=14 ∧ lows G⊆S G ∧
    ((k=5 ∧ t=3) ∨ (k=6 ∧ t=2) ∨ (k=7 ∧ t=1)) := by
  intro k t
  have lt : ¬15≤(univ.image (N G)).card := fun h =>
    K.bad (FullRowsCuts15.fifteen_types_cut K.sat K.order K.mass K.degrees h)
  have eq : (univ.image (N G)).card=14 := by omega
  obtain ⟨rows,total,start,fin⟩ := FourteenTripleRows85.counts K eq
  have off : k≠8 := FourteenEightPairs85.exclude K eq
  change (S G).card+k=14 at rows
  change k+t=8 at total
  change 5≤k at start
  change k≤8 at fin
  have sub : lows G⊆S G := by
    by_cases h : k=7
    · exact seven_single K eq h
    · exact FifteenEvenRows85.lows_single_of_eight K (by omega)
  exact ⟨eq,sub,by omega⟩

#print axioms cover_three
#print axioms seven_single
#print axioms seven_budget
#print axioms remaining
end Erdos23AdjacentNine.FourteenEvenProfiles85
