import FifteenEvenCut85
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FifteenTripleCore85
open ThreeSixTraces85
open RepeatedLayout15 (repeated)
open TwinRegion85 (twins)
open TripleProfileFrontier85 (tripleTypes)
open FiveTotals16 (edgesOn)
open private N S from Deficit85
open private mask mask_add volume_peel internal_sum FiveHighParts.induced_volume from AdjacentNine
open private hits from ThreeSixCut85
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Keeping one member of the triple leaves ten vertices. The only possible
edge counts (pair representatives, ten survivors) are (6,13) and (7,17). -/
theorem budgets (K : Case G) (fifteen : (univ.image (N G)).card=15)
    (six : ((repeated G).image (N G)).card=6)
    {a : V} (ap : a∈repeated G) (atr : (twins G a).card=3) (R : Finset V)
    (cover : R.image (N G)=((repeated G).erase a).image (N G)) (inj : Set.InjOn (N G) (↑R)) :
    let C := insert a (S G)
    C.card=10 ∧ (∀ x∈C,2 ∣ (mask G C x).card) ∧
    ((edgesOn G R=6 ∧ edgesOn G C=13) ∨ (edgesOn G R=7 ∧ edgesOn G C=17 ∧ 2≤(mask G R a).card)) := by
  classical
  intro C
  let P := repeated G
  let D := P.erase a
  let B := S G
  let U := roots G
  let L := lows G
  obtain ⟨sub,sizes,h|h⟩ := FifteenEvenCut85.remaining_profiles K fifteen
  case inl => have off := h.1; omega
  obtain ⟨_,one,uc⟩ := h
  have abc : a∉B := mem_compl.mp ap
  have bs : B⊆C := subset_insert _ _
  have parts : U∪L=B := sdiff_union_of_subset sub
  have sep : Disjoint U L := disjoint_left.mpr (fun _ m l => (mem_sdiff.mp m).2 l)
  have bc : B.card=9 := by rw [←parts,card_union_of_disjoint sep,show U.card=6 from uc,show L.card=3 from low_count K]
  have cc : C.card=10 := by rw [show C=insert a B from rfl,card_insert_of_notMem abc,bc]
  have cut : Disjoint D C := disjoint_left.mpr fun v vm cm => (mem_insert.mp cm).elim (mem_erase.mp vm).1 (mem_compl.mp (mem_of_mem_erase vm))
  have allv : C∪D=univ := by
    ext v; simp only [mem_union,C,D,mem_insert,mem_erase,mem_univ,iff_true]
    by_cases e : v=a
    · exact Or.inl (Or.inl e)
    · by_cases b : v∈B
      · exact Or.inl (Or.inr b)
      · exact Or.inr ⟨e,mem_compl.mpr b⟩
  have total := card_compl_add_card B
  change P.card+B.card=Fintype.card V at total
  have pc : P.card=13 := by rw [K.order,bc] at total; omega
  have dc : D.card=12 := by rw [show D=P.erase a from rfl,card_erase_of_mem (show a∈P from ap),pc]
  have ar : (P.filter fun v => N G v=N G a).card=3 :=
    (congrArg card (FiveTripleClasses15.repeated_fibre G ap)).symm.trans atr
  have unique : tripleTypes G={N G a} := by
    obtain ⟨Y,eq⟩ := card_eq_one.mp one
    have m : N G a∈tripleTypes G := mem_filter.mpr ⟨mem_image_of_mem _ ap,ar⟩
    have row : N G a=Y := mem_singleton.mp (eq ▸ m)
    rwa [row]
  have pairs (Z) (zm : Z∈D.image (N G)) : (D.filter fun v => N G v=Z).card=2 := by
    have zp : Z∈P.image (N G) := image_subset_image (erase_subset a P) zm
    rw [show (D.filter fun v => N G v=Z)=(P.filter fun v => N G v=Z).erase a by ext v; simp [D,and_assoc]]
    by_cases r : N G a=Z
    · subst Z; rw [card_erase_of_mem (show a∈P.filter (fun x => N G x=N G a) from mem_filter.mpr ⟨ap,rfl⟩),ar]
    · rw [erase_eq_of_notMem (show a∉P.filter (fun x => N G x=Z) from fun m => r (mem_filter.mp m).2)]
      apply (sizes Z zp).resolve_right
      exact fun three => r (mem_singleton.mp (unique ▸ (mem_filter.mpr ⟨zp,three⟩ : Z∈tripleTypes G))).symm
  obtain ⟨quad,twice⟩ := PairTransversal15.doubling G D R cover inj pairs
  have full (x) (xp : x∈P) : G.degree x=8 := high K (fun l => mem_compl.mp xp (sub l))
  have deg (v) : G.degree v=(mask G C v).card+2*(mask G R v).card := by
    have eq := mask_add G v C D cut.symm; rw [allv,twice] at eq; simpa [mask,N] using eq
  have even (v) : 2 ∣ (mask G C v).card := by have := deg v; rcases K.degrees v with h|h <;> omega
  have vol (T : Finset V) : (∑ x∈T,(mask G T x).card)=2*edgesOn G T := FiveHighParts.induced_volume G T
  have balance : edgesOn G C+11=4*edgesOn G R := by
    have peel := volume_peel G C D cut.symm
    rw [allv,vol D,vol C] at peel
    simp only [mask,inter_univ,G.card_neighborFinset_eq_degree,G.sum_degrees_eq_twice_card_edges,K.mass] at peel
    rw [sum_congr (s₁:=D) rfl (fun v vm => full v (mem_of_mem_erase vm)),sum_const,Nat.nsmul_eq_mul,dc,quad] at peel
    omega
  have odd : edgesOn G C%2=1 := by omega
  have upper := SixPairTen85.ten_even_odd G K.sat.prop C cc (fun x _ => even x) odd
  let d := fun x => (mask G L x).card
  have contact (x) (xm : x∈U) : 0<d x := card_pos.mpr (hits K xm)
  have need := sum_le_sum (s:=U) fun x xm => show 2≤d x+(if d x=1 then 1 else 0) by
    have h := contact x xm; split <;> omega
  rw [sum_const,Nat.nsmul_eq_mul,sum_add_distrib,sum_boole,Nat.cast_id,show U.card=6 from uc] at need
  change 6*2≤(∑ x∈U,(mask G L x).card)+(singleHits G).card at need
  have mon {X Y : Finset V} (xy : X⊆Y) (x) : (mask G X x).card≤(mask G Y x).card :=
    card_le_card fun _ m => mem_inter.mpr ⟨(mem_inter.mp m).1,xy (mem_inter.mp m).2⟩
  have highsum := sum_le_sum (s:=U) fun x xm => show 2≤(mask G C x).card by
    have pos := (contact x xm).trans_le (mon (sub.trans bs) x); have := even x; omega
  rw [sum_const,Nat.nsmul_eq_mul,show U.card=6 from uc] at highsum
  have low := sum_congr (s₁:=L) rfl (fun x (_ : x∈L) => mask_add G x U L sep)
  rw [sum_add_distrib,parts,vol,internal_sum G L U] at low
  have low' := sum_le_sum (s:=L) fun x _ => mon bs x
  have tally := vol C
  rw [show C=insert a B from rfl,sum_insert abc] at tally
  have combined := sum_union sep (f:=fun x => (mask G C x).card)
  rw [parts] at combined
  change (mask G C a).card+(∑ x∈B,(mask G C x).card)=2*edgesOn G C at tally
  have count : (singleHits G).card≤6 := (card_le_card (filter_subset _ U)).trans_eq uc
  have floor : 9<edgesOn G C := by
    by_contra! small
    have all : (singleHits G).card=6 := by omega
    obtain ⟨x,xm⟩ := card_pos.mp (show 0<(singleHits G).card by omega)
    obtain ⟨i,il,j,jl,ij⟩ := adjacent_lows_of_single_hit K xm
    let H := G.induce (L : Set V)
    have adj : H.Adj ⟨i,il⟩ ⟨j,jl⟩ := ij
    have pos : 0<edgesOn G L := card_pos.mpr ⟨s(⟨i,il⟩,⟨j,jl⟩),H.mem_edgeFinset.mpr adj⟩
    omega
  have last (seventeen : edgesOn G C=17) : 2≤(mask G R a).card := by
    by_contra! small
    have hi := full a ap
    have t := deg a
    have lowDeg := SixPairTen85.ten_large_degree G K.sat.prop C cc (fun x _ => even x) odd a
      (mem_insert_self ..) (by omega)
    omega
  exact ⟨cc,fun x _ => even x,by by_cases h : edgesOn G C=17; exact Or.inr ⟨by omega,h,last h⟩; exact Or.inl ⟨by omega,by omega⟩⟩

#print axioms budgets
end Erdos23AdjacentNine.FifteenTripleCore85
