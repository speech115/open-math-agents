import SixteenEvenCut85
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FifteenEvenRows85
open ThreeSixTraces85
open RepeatedLayout15 (repeated)
open TripleProfileFrontier85 (tripleTypes)
open private N S sameSize fiberSum symN from Deficit85
open private repeated_class_size from ContactBudget85
open private mask from AdjacentNine
open private partner from ThreeSixTraces85
open private two_contacts from SixPairCut85
variable {V : Type*} [Fintype V] {G : SimpleGraph V} (K : Case G)
include K

theorem multiplicities :
    let P := repeated G
    let J := P.image (N G)
    let size := fun Y => (P.filter fun v => N G v=Y).card
    (∀ Y∈J,size Y=2 ∨ size Y=3) ∧ (S G).card+J.card=(univ.image (N G)).card ∧
      P.card=2*J.card+(tripleTypes G).card := by
  classical
  intro P J size
  let B := S G
  have count := fiberSum G P
  change (∑ Y∈J,size Y)=P.card at count
  have cls (Y) (ym : Y∈J) : size Y=2 ∨ size Y=3 := by
    obtain ⟨x,xp,row⟩ := mem_image.mp ym
    have low := repeated_class_size G P rfl Y ym
    have high := RowBound85.twin_cap_85 G K.sat.prop K.order K.mass (cap K) K.bad x (P.filter fun v => N G v=Y)
      (fun v vm => (mem_filter.mp vm).2.trans row.symm)
    change 2≤size Y at low
    change size Y≤3 at high
    omega
  have inj : Set.InjOn (N G) B := fun _ _ _ ym eq => (mem_filter.mp ym).2 _ eq
  have ds : Disjoint (B.image (N G)) J := by
    apply Finset.disjoint_left.mpr
    intro Y yb yp
    obtain ⟨x,xm,rfl⟩ := mem_image.mp yb
    obtain ⟨v,vm,eq⟩ := mem_image.mp yp
    exact mem_compl.mp vm (((mem_filter.mp xm).2 v eq).symm ▸ xm)
  have total := card_compl_add_card B
  change P.card+B.card=Fintype.card V at total
  have parts : B.card+J.card=(univ.image (N G)).card := by
    rw [←card_image_of_injOn inj,←card_union_of_disjoint ds,show J=P.image (N G) from rfl,
      ←image_union,show B∪P=univ from union_compl _]
  have form := sum_congr (s₁:=J) rfl (fun Y ym => show size Y=2+(if size Y=3 then 1 else 0) by
    rcases cls Y ym with h|h <;> simp [h])
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,sum_boole,Nat.cast_id,count] at form
  change P.card=J.card*2+(tripleTypes G).card at form
  exact ⟨cls,parts,by omega⟩

/-- Every high singleton sees both members of a low twin pair. -/
theorem low_twins_neighbours {a b : V} (al : a∈lows G) (bl : b∈lows G) (ab : a≠b) (same : N G a=N G b) :
    roots G⊆N G a := by
  classical
  let L := lows G
  let D : Finset V := {a,b}
  have sub : D⊆L := insert_subset al (singleton_subset_iff.mpr bl)
  have card : (L\D).card=1 := by rw [card_sdiff_of_subset sub,show L.card=3 from low_count K,show D.card=2 from card_pair ab]
  obtain ⟨c,rest⟩ := card_eq_one.mp card
  have twins (x) : a∈N G x ↔ b∈N G x := by
    constructor
    · intro h; exact symN G (same ▸ (symN G h : x∈N G a))
    · intro h; exact symN G (same.symm ▸ (symN G h : x∈N G b))
  have sole (x i) (one : mask G L x={i}) : i=c := by
    obtain ⟨ix,il⟩ := mem_inter.mp (show i∈mask G L x from one ▸ mem_singleton_self _)
    have miss : i∉D := by
      intro id
      rcases mem_insert.mp id with rfl|ib
      · exact ab (mem_singleton.mp (one ▸ (mem_inter.mpr ⟨(twins _).mp ix,bl⟩ : b∈mask G L x))).symm
      · obtain rfl := mem_singleton.mp ib
        exact ab (mem_singleton.mp (one ▸ (mem_inter.mpr ⟨(twins _).mpr ix,al⟩ : a∈mask G L x)))
    exact mem_singleton.mp (rest ▸ (mem_sdiff.mpr ⟨il,miss⟩ : i∈L\D))
  have empty : singleHits G=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x xm
    obtain ⟨i,z,_,zl,iz,seen,many⟩ := partner K xm
    obtain ⟨t,tm⟩ := card_pos.mp (Nat.zero_lt_of_lt many)
    have eq := (mem_filter.mp tm).2
    have second : mask G L t={z} := by
      change N G t∩lows G={z}
      rw [eq]; ext y
      simp only [mem_inter,mem_insert,highPart,mem_sdiff,mem_singleton]
      exact ⟨fun ⟨h,l⟩ => h.elim id (fun n => (n.2 l).elim),fun e => ⟨Or.inl e,e ▸ zl⟩⟩
    exact iz.ne ((sole x i seen).trans (sole t z second).symm)
  have allRoots : roots G⊆N G a := by
    intro x xm
    apply symN G
    by_contra na
    have nb := fun h => na ((twins x).mpr h)
    have incl : mask G L x⊆L\D := by
      intro y ym
      refine mem_sdiff.mpr ⟨(mem_inter.mp ym).2,?_⟩
      intro yd
      rcases mem_insert.mp yd with rfl|yb
      · exact na (mem_inter.mp ym).1
      · exact nb ((mem_singleton.mp yb) ▸ (mem_inter.mp ym).1)
    have small := card_le_card incl
    have big : 2≤(mask G L x).card := two_contacts K empty xm
    omega
  exact allRoots

theorem low_twins {a b : V} (al : a∈lows G) (bl : b∈lows G) (ab : a≠b) (same : N G a=N G b) :
    (roots G).card≤6 :=
  (card_le_card (low_twins_neighbours K al bl ab same)).trans_eq
    ((G.card_neighborFinset_eq_degree _).trans (mem_filter.mp al).2)

theorem repeated_low_neighbours {a} (al : a∈lows G) (no : a∉S G) :
    roots G⊆N G a ∧ (S G).card≤(roots G).card+1 := by
  obtain ⟨b,row,ba⟩ : ∃ b,N G b=N G a ∧ b≠a := by
    by_contra! h; exact no (mem_filter.mpr ⟨mem_univ _,h⟩)
  have bl : b∈lows G := mem_filter.mpr ⟨mem_univ _,(sameSize G row).trans (mem_filter.mp al).2⟩
  have bn : b∉S G := fun s => ba ((mem_filter.mp s).2 a row.symm).symm
  have two := card_le_card (insert_subset (mem_sdiff.mpr ⟨bl,bn⟩)
    (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨al,no⟩)) : ({b,a} : Finset V)⊆lows G\S G)
  rw [card_pair ba] at two
  have e := card_sdiff_add_card_inter (lows G) (S G)
  rw [inter_comm,low_count K] at e
  have u := card_sdiff_add_card_inter (S G) (lows G)
  change (roots G).card+_= (S G).card at u
  exact ⟨low_twins_neighbours K al bl ba.symm row.symm,by omega⟩

theorem lows_single_of_eight (eight : 8≤(S G).card) : lows G⊆S G := by
  intro a al
  by_contra no
  obtain ⟨sub,count⟩ := repeated_low_neighbours K al no
  have lim := (card_le_card sub).trans_eq ((G.card_neighborFinset_eq_degree _).trans (mem_filter.mp al).2)
  omega

/-- With fifteen types all low vertices have unique rows. The seven
extra vertices allow four to seven repeated rows, all doubles or triples. -/
theorem fifteen_layout (fifteen : (univ.image (N G)).card=15) :
    let J := (repeated G).image (N G)
    lows G⊆S G ∧ 4≤J.card ∧ J.card≤7 ∧ J.card+(tripleTypes G).card=7 ∧
      (roots G).card+J.card=12 := by
  classical
  intro J
  obtain ⟨_,types,weight⟩ := multiplicities K
  have p := card_compl_add_card (S G)
  change (repeated G).card+(S G).card=Fintype.card V at p
  rw [K.order] at p
  change (repeated G).card=2*J.card+(tripleTypes G).card at weight
  change (S G).card+J.card=_ at types; rw [fifteen] at types
  have limit : (tripleTypes G).card≤J.card := card_le_card (filter_subset _ _)
  have eight : 8≤(S G).card := by omega
  have sub := lows_single_of_eight K eight
  have u := card_sdiff_add_card_inter (S G) (lows G)
  rw [inter_eq_right.mpr sub,low_count K] at u
  change (roots G).card+3=_ at u
  exact ⟨sub,by omega,by omega,by omega,by omega⟩

#print axioms multiplicities
#print axioms low_twins_neighbours
#print axioms repeated_low_neighbours
#print axioms lows_single_of_eight
#print axioms low_twins
#print axioms fifteen_layout
end Erdos23AdjacentNine.FifteenEvenRows85
