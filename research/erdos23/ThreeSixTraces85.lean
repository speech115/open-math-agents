import FourteenCut85

open SimpleGraph Finset
open scoped Classical
namespace Erdos23AdjacentNine.ThreeSixTraces85
open private N S symN totalDeficit from Deficit85
open private mask from AdjacentNine
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

noncomputable abbrev lows := univ.filter fun v => G.degree v=6
noncomputable abbrev roots := S G \ lows G
noncomputable abbrev singleHits := (roots G).filter fun x => (mask G (lows G) x).card=1
noncomputable abbrev copies := ((S G∪lows G)ᶜ).filter fun x => (mask G (lows G) x).Nonempty
noncomputable abbrev highPart (x : V) := N G x \ lows G

structure Case : Prop where
  sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G
  order : Fintype.card V=22
  mass : G.edgeFinset.card=85
  degrees : ∀ x,G.degree x=6 ∨ G.degree x=8
  bad : ¬∃ c : V → Bool,lossOn G univ c≤34

variable {G} (K : Case G)
include K in
theorem cap (v : V) : G.degree v≤8 := by rcases K.degrees v with h|h <;> omega
include K in
theorem low_count : (lows G).card=3 := by
  classical
  have h := totalDeficit G K.order K.mass (cap K)
  have eq (v : V) : 8-G.degree v=(if G.degree v=6 then 1 else 0)+(if G.degree v=6 then 1 else 0) := by
    rcases K.degrees v with d|d <;> simp [d]
  simp_rw [eq] at h
  simp only [sum_add_distrib,sum_boole,Nat.cast_id] at h
  change (lows G).card+(lows G).card=6 at h
  omega
include K in
theorem high {v} (m : v∉lows G) : G.degree v=8 :=
  (K.degrees v).resolve_left fun e => m (mem_filter.mpr ⟨mem_univ _,e⟩)

private theorem restore (x : V) {a} (cut : mask G (lows G) x={a}) :
    N G x=insert a (highPart G x) := by
  ext v
  have h := Finset.ext_iff.mp cut v
  simp only [mask,mem_inter,mem_singleton] at h
  simp only [mem_insert,mem_sdiff]
  tauto

include K in
private theorem partner {x} (xm : x∈singleHits G) :
    ∃ a z, a∈lows G ∧ z∈lows G ∧ G.Adj a z ∧ mask G (lows G) x={a} ∧
      2≤(univ.filter fun v => N G v=insert z (highPart G x)).card := by
  obtain ⟨root,one⟩ := mem_filter.mp xm
  obtain ⟨single,nl⟩ := mem_sdiff.mp root
  obtain ⟨a,h⟩ := card_eq_one.mp one
  have m : a∈mask G (lows G) x := h ▸ mem_singleton_self _
  obtain ⟨ax,al⟩ := mem_inter.mp m
  have rest {v} (vax : v∈(N G x).erase a) : v∉lows G := by
    intro vl
    exact (mem_erase.mp vax).1 (mem_singleton.mp (h ▸ (mem_inter.mpr ⟨mem_of_mem_erase vax,vl⟩ : v∈mask G (lows G) x)))
  obtain ⟨z,az,_,sum,rows⟩ := Deficit85.exchange_obstruction_85 G K.sat K.order K.mass (cap K) (high K nl)
    ax (fun v hv => high K (rest hv)) (mem_filter.mp single).2 K.bad
  have da := (mem_filter.mp al).2
  have dz : G.degree z=6 := by rcases K.degrees z with e|e <;> omega
  have er : (N G x).erase a=highPart G x := by
    ext v
    constructor
    · intro hv; exact mem_sdiff.mpr ⟨mem_of_mem_erase hv,rest hv⟩
    · intro hv; exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp hv).2 (e ▸ al),(mem_sdiff.mp hv).1⟩
  exact ⟨a,z,al,mem_filter.mpr ⟨mem_univ _,dz⟩,az,h,er ▸ rows⟩

include K in
theorem adjacent_lows_of_single_hit {x} (xm : x∈singleHits G) :
    ∃ a∈lows G,∃ z∈lows G,G.Adj a z := by
  obtain ⟨a,z,al,zl,az,_⟩ := partner K xm
  exact ⟨a,al,z,zl,az⟩

include K in
theorem occupied_fibre (Y : Finset V)
    (occupied : ((singleHits G).filter fun x => highPart G x=Y).Nonempty) :
    ((singleHits G).filter fun x => highPart G x=Y).card≤2 ∧
    2≤((copies G).filter fun x => highPart G x=Y).card := by
  classical
  let B := singleHits G
  let C := copies G
  let key := highPart G
  let P := B.filter fun x => key x=Y
  obtain ⟨x,(xp : x∈P)⟩ := occupied
  obtain ⟨xb,xkey⟩ := mem_filter.mp xp
  obtain ⟨a,z,al,zl,_,cut,many⟩ := partner K xb
  change key x=Y at xkey
  rw [show highPart G x=Y from xkey] at many
  have sep : Disjoint Y (lows G) := xkey ▸ (show Disjoint (highPart G x) (lows G) from disjoint_sdiff_self_left)
  let T := univ.filter fun v => N G v=insert z Y
  have repeated {v} (vm : v∈T) : v∉S G := by
    intro single
    have sub : T⊆{v} := fun w wm => mem_singleton.mpr ((mem_filter.mp single).2 w
      ((mem_filter.mp wm).2.trans (mem_filter.mp vm).2.symm))
    have small := card_le_card sub
    change 2≤T.card at many
    rw [card_singleton] at small; omega
  have zy : z∉Y := fun m => disjoint_left.mp sep m zl
  have sz : Y.card=7 := by
    have nx := restore (G:=G) x cut
    rw [show highPart G x=Y from xkey] at nx
    have v := congrArg card nx
    rw [G.card_neighborFinset_eq_degree,high K (mem_sdiff.mp (mem_filter.mp xb).1).2,
      card_insert_of_notMem (fun m => disjoint_left.mp sep m al)] at v
    omega
  have sub : T⊆C.filter (fun v => key v=Y) := by
    intro v vm
    have eq := (mem_filter.mp vm).2
    change N G v=insert z Y at eq
    have dv := congrArg card eq
    rw [G.card_neighborFinset_eq_degree,card_insert_of_notMem zy,sz] at dv
    have cm : v∈C := mem_filter.mpr ⟨mem_compl.mpr (fun m => (mem_union.mp m).elim (repeated vm)
      (fun low => by have h := (mem_filter.mp low).2; omega)),
      ⟨z,mem_inter.mpr ⟨(show z∈N G v from eq.symm ▸ mem_insert_self z Y),zl⟩⟩⟩
    refine mem_filter.mpr ⟨cm,?_⟩
    change N G v \ lows G=Y
    rw [eq]
    ext w
    have d : w∈Y → w∉lows G := fun m hm => disjoint_left.mp sep m hm
    simp only [mem_sdiff,mem_insert]
    constructor
    · rintro ⟨rfl|m,nl⟩; exact (nl zl).elim; exact m
    · intro m; exact ⟨Or.inr m,d m⟩
  have orig (y) (yp : y∈P) : ∃ b∈(lows G).erase z,N G y=insert b Y := by
    obtain ⟨yb,ky⟩ := mem_filter.mp yp
    obtain ⟨b,_,bl,_,_,seen,_⟩ := partner K yb
    have r := restore (G:=G) y seen
    rw [show highPart G y=Y from ky] at r
    have ne : b≠z := by
      rintro rfl
      exact repeated (mem_filter.mpr ⟨mem_univ _,r⟩) (mem_sdiff.mp (mem_filter.mp yb).1).1
    exact ⟨b,mem_erase.mpr ⟨ne,bl⟩,r⟩
  have im : P.image (N G)⊆((lows G).erase z).image (fun b => insert b Y) := by
    intro R rm
    obtain ⟨y,yp,rfl⟩ := mem_image.mp rm
    obtain ⟨b,bl,eq⟩ := orig y yp
    exact mem_image.mpr ⟨b,bl,eq.symm⟩
  have inj : Set.InjOn (N G) (↑P) := fun y _ w wm eq => (mem_filter.mp
    (mem_sdiff.mp (mem_filter.mp (mem_filter.mp wm).1).1).1).2 y eq
  have card := (card_le_card im).trans card_image_le
  rw [card_image_of_injOn inj,card_erase_of_mem zl,low_count K] at card
  exact ⟨card,many.trans (card_le_card sub)⟩

include K in
/-- Group the exchanged rows by their seven high neighbours. Each group has
at most two singleton origins and at least two repeated target vertices. -/
theorem single_hits_le_copies : (singleHits G).card≤(copies G).card := by
  classical
  let B := singleHits G
  let C := copies G
  let key := highPart G
  let J := (B∪C).image key
  have bound (Y : Finset V) : (B.filter (fun x => key x=Y)).card≤(C.filter (fun v => key v=Y)).card := by
    by_cases occupied : (B.filter fun x => key x=Y).Nonempty
    · have h := occupied_fibre K Y occupied
      exact h.1.trans h.2
    · rw [not_nonempty_iff_eq_empty.mp occupied,card_empty]
      exact Nat.zero_le _
  have total (D : Finset V) (d : D⊆B∪C) : (∑ Y∈J,(D.filter fun x => key x=Y).card)=D.card := by
    have h := sum_fiberwise_of_maps_to (s:=D) (t:=J) (g:=key) (fun _ m => mem_image_of_mem _ (d m)) (fun _ => (1:ℕ))
    simpa only [sum_const,Nat.nsmul_eq_mul,mul_one] using h
  have h := sum_le_sum (s:=J) (fun Y _ => bound Y)
  rwa [total B subset_union_left,total C subset_union_right] at h

#print axioms occupied_fibre
#print axioms adjacent_lows_of_single_hit
#print axioms single_hits_le_copies
end Erdos23AdjacentNine.ThreeSixTraces85
