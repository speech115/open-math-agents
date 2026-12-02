import TenSix
import ElevenImpossible
import ThirteenCut
open SimpleGraph Finset
namespace Erdos23AdjacentNine
namespace TenSix
open scoped Classical
open private mask mask_disjoint residual_edge_frame Independent neighbor_independent from AdjacentNine
open private AttachmentCut.cover_count from AttachmentCut
open private PairCharge.profile PairCharge.possible from PairCharge
open private ElevenBalanced.twoSix from ElevenImpossible
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- If six of the eight residual vertices are independent and the residual
has ten edges, a cut of the entire graph loses at most sixteen edges. -/
theorem adjacent_sevens_ten_six_independent_cut_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=10 →
    ∀ I⊆F,6≤I.card → (∀ i∈I,∀ j∈I,¬G.Adj i j) → ∃ c : V → Bool,lossOn G univ c≤32 := by
  classical
  intro F size I sub six free
  by_contra bad
  let J := mask G F
  let P := F\I
  have fc : F.card=8 := (residual_edge_frame G sat.prop order cap uv du dv).1
  have join : P∪I=F := sdiff_union_of_subset sub
  have sep : Disjoint P I := disjoint_sdiff.symm
  have pc : P.card=8-I.card := (card_sdiff_of_subset sub).trans (by rw [fc])
  have limit (x) (h : x∈F) : (J x).card≤5 := by
    by_contra! high
    exact bad ⟨_,AttachmentCut.residual_sixteen_cut_86 G sat order mass cap uv x h high⟩
  have cover := (AttachmentCut.cover_count G F I sub free).2
  change (G.induce (F:Set V)).edgeFinset.card≤∑ x∈P,(J x).card at cover
  rw [size] at cover
  have upper := sum_le_sum (s:=P) (fun x xm => limit x (mem_sdiff.mp xm).1)
  rw [sum_const,Nat.nsmul_eq_mul] at upper
  have two : P.card=2 := by omega
  have ic : I.card=6 := by omega
  obtain ⟨p,r,pr,pair⟩ := card_eq_two.mp two
  have pm : p∈P := pair ▸ mem_insert_self _ _
  have rm : r∈P := pair ▸ mem_insert_of_mem (mem_singleton_self _)
  have pf := (mem_sdiff.mp pm).1
  have rf := (mem_sdiff.mp rm).1
  rw [pair,sum_pair pr] at cover
  have lp := limit p pf
  have lr := limit r rf
  have dp : (J p).card=5 := by omega
  have dr : (J r).card=5 := by omega
  have off : ¬G.Adj p r := by
    intro edge
    have dis := mask_disjoint G sat.prop F edge
    have h : (J p∪J r).card≤F.card := card_le_card (union_subset inter_subset_right inter_subset_right)
    rw [card_union_of_disjoint dis,dp,dr,fc] at h
    contradiction
  have ip : Independent G P := by
    rw [pair]; intro a am b bm
    simp only [mem_insert,mem_singleton] at am bm
    rcases am with rfl|rfl <;> rcases bm with rfl|rfl <;> first | exact G.loopless.irrefl _ | exact off | exact fun h => off h.symm
  have inI (x) (xm : x∈P) : J x⊆I := by
    intro y ym
    apply (mem_union.mp (join.symm ▸ (mem_inter.mp ym).2)).resolve_left
    exact fun yp => ip x xm y yp ((G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1)
  have missing (x) (xm : x∈P) (deg : (J x).card=5) :
      ∃ q∈I,∀ y∈I,(¬G.Adj x y ↔ y=q) := by
    have card : (I\J x).card=1 := by rw [card_sdiff_of_subset (inI x xm),ic,deg]
    obtain ⟨q,eq⟩ := card_eq_one.mp card
    have here : q∈I\J x := eq ▸ mem_singleton_self _
    refine ⟨q,(mem_sdiff.mp here).1,?_⟩
    intro y ym
    have iff : y∈I\J x ↔ y=q := by rw [eq,mem_singleton]
    simpa [J,mask,ym,sub ym] using iff
  obtain ⟨q,qm,gp⟩ := missing p pm dp
  obtain ⟨t,tm,gr⟩ := missing r rm dr
  have row (x y) (yf : y∈F) : y∈J x ↔ G.Adj x y := by simp [J,mask,yf]
  have nowhere (y) (yj : y∈J q) : y∈P := by
    apply (mem_union.mp (join.symm ▸ (mem_inter.mp yj).2)).resolve_right
    exact fun yi => free q qm y yi ((G.mem_neighborFinset _ _).mp (mem_inter.mp yj).1)
  have qp := (gp q qm).mpr rfl
  by_cases same : q=t
  · have qr : ¬G.Adj r q := (gr q qm).mpr same
    have iz : J q=∅ := eq_empty_iff_forall_notMem.mpr (by
      intro y ym
      have m := nowhere y ym
      rw [pair,mem_insert,mem_singleton] at m
      have edge := ((G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1).symm
      exact m.elim (fun h => qp (h ▸ edge)) (fun h => qr (h ▸ edge)))
    apply adjacent_sevens_no_isolate_two_five_86 G sat order mass cap uv du dv q (sub qm) iz P (I.erase q) ?_
      (sep.mono_right (erase_subset ..)) two (by rw [card_erase_of_mem qm,ic])
    · intro a am b bm
      rw [pair,mem_insert,mem_singleton] at am
      obtain ⟨ne,bi⟩ := mem_erase.mp bm
      rcases am with rfl|rfl
      · exact Classical.byContradiction fun h => ne ((gp b bi).mp h)
      · exact Classical.byContradiction fun h => ne (((gr b bi).mp h).trans same.symm)
    · ext x
      have qn : q∉P := fun h => Finset.disjoint_left.mp sep h qm
      change x∈P∪I.erase q ↔ x∈F.erase q
      rw [←join,mem_union,mem_erase,mem_erase,mem_union]
      constructor
      · rintro (h|h)
        · exact ⟨fun eq => qn (eq ▸ h),Or.inl h⟩
        · exact ⟨h.1,Or.inr h.2⟩
      · rintro ⟨ne,m|m⟩
        · exact Or.inl m
        · exact Or.inr ⟨ne,m⟩
  · have rq : G.Adj r q := Classical.byContradiction fun h => same ((gr q qm).mp h)
    have degQ : (J q).card=1 := by
      have eq : J q={r} := by
        ext y
        constructor
        · intro ym
          have m := nowhere y ym
          rw [pair,mem_insert,mem_singleton] at m
          exact mem_singleton.mpr (m.resolve_left (fun h => qp (h ▸ ((row q y (mem_inter.mp ym).2).mp ym).symm)))
        · intro ym
          exact (mem_singleton.mp ym) ▸ (row q r rf).mpr rq.symm
      rw [eq,card_singleton]
    -- If a neighborhood meets a center, it can use only that center's
    -- missing leaf. The other center sees this leaf, so the width is at most two.
    have narrow (x a b y) (pa : P={a,b}) (axy : G.Adj x a) (by' : G.Adj b y)
        (gap : ∀ j∈I,¬G.Adj a j ↔ j=y) : (J x).card≤2 := by
      have holds (i) (im : i∈J x) : i∈P ∨ i=y := by
        rcases mem_union.mp (join.symm ▸ (mem_inter.mp im).2) with h|h
        · exact Or.inl h
        · exact Or.inr ((gap i h).mp (neighbor_independent G sat.prop x a i
            ((G.mem_neighborFinset _ _).mpr axy) (mem_inter.mp im).1))
      by_cases has : y∈J x
      · have n : b∉J x := fun bm => neighbor_independent G sat.prop x b y (mem_inter.mp bm).1 (mem_inter.mp has).1 by'
        have small : J x⊆{a,y} := by
          intro j jm
          rcases holds j jm with h|eq
          · rw [pa,mem_insert,mem_singleton] at h
            exact mem_insert.mpr (Or.inl (h.resolve_right (fun e => n (e ▸ jm))))
          · exact mem_insert.mpr (Or.inr (mem_singleton.mpr eq))
        exact (card_le_card small).trans (card_le_two)
      · exact (card_le_card (show J x⊆P from fun j jm => (holds j jm).resolve_right (fun e => has (e ▸ jm)))).trans_eq two
    have wp (x) (xp : G.Adj x p) := narrow x p r q pair xp rq gp
    have pt : G.Adj p t := Classical.byContradiction fun h => same ((gp t tm).mp h).symm
    have wr (x) (xr : G.Adj x r) := narrow x r p t (pair.trans (pair_comm ..)) xr pt gr
    have wq (x) (_ : G.Adj x q) : (J x).card≤6 := by
      by_cases a : G.Adj x p
      · exact (wp x a).trans (by decide)
      by_cases b : G.Adj x r
      · exact (wr x b).trans (by decide)
      have small : J x⊆I := by
        intro y ym
        apply (mem_union.mp (join.symm ▸ (mem_inter.mp ym).2)).resolve_left
        intro m
        rw [pair,mem_insert,mem_singleton] at m
        exact m.elim (fun e => a (e ▸ (row x y (mem_inter.mp ym).2).mp ym)) (fun e => b (e ▸ (row x y (mem_inter.mp ym).2).mp ym))
      exact (card_le_card small).trans_eq ic
    obtain ⟨i,j,a,c,k,l,ok⟩ := PairCharge.profile G sat order mass cap uv du dv F rfl P I join sep ip free pm qm qp 2 6 2 wp wq (fun x h _ => wp x h)
    change PairCharge.possible i.val j.val (8-(J p).card) (8-(J q).card) 2 6 2 a.val c.val k.val l.val=true at ok
    rw [dp,degQ,ElevenBalanced.twoSix i j a c k l] at ok
    contradiction
#print axioms adjacent_sevens_ten_six_independent_cut_86

/-- A failure of the seventeen-edge target requires between seven and ten
residual edges. At ten every independent residual set has at most five vertices. -/
theorem adjacent_sevens_counterexample_range_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let e := (G.induce (F:Set V)).edgeFinset.card
    7≤e ∧ e≤10 ∧ (e=10 → ∀ I⊆F,(∀ i∈I,∀ j∈I,¬G.Adj i j) → I.card≤5) := by
  intro F e
  obtain ⟨lo,hi⟩ := ThirteenCut.adjacent_sevens_seven_to_twelve_86 G sat order mass cap uv du dv bad
  change 7≤e at lo
  change e≤12 at hi
  have no11 : e≠11 := ElevenBalanced.adjacent_sevens_eleven_impossible_86 G sat order mass cap uv du dv
  have no12 : e≠12 := fun h => bad (TwelveFinish.adjacent_sevens_twelve_cut_86 G sat order mass cap uv du dv h)
  refine ⟨lo,by omega,?_⟩
  intro h I sub free
  by_contra! large
  obtain ⟨c,hc⟩ := adjacent_sevens_ten_six_independent_cut_86 G sat order mass cap uv du dv h I sub large free
  exact bad ⟨c,hc.trans (by decide)⟩
#print axioms adjacent_sevens_counterexample_range_86
end TenSix
end Erdos23AdjacentNine
