import TenFinish

open Finset SimpleGraph
namespace Erdos23AdjacentNine.NineCover
open private mask mask_disjoint residual_edge_frame Independent neighbor_independent volume_union internal_sum independent_zero FiveHighParts.induced_volume from AdjacentNine
open private AttachmentCut.cover_count from AttachmentCut
open private PairCharge.profile PairCharge.possible from PairCharge
open private ElevenBalanced.twoSix from ElevenImpossible

-- The marked vertices have residual degrees four and zero. A central
-- neighbourhood containing the first marker has room for at most three.
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem isolate_table : ∀ (dp dq : Fin 3) (a c k l : Fin 7),
    PairCharge.possible dp.val dq.val 4 8 3 6 3 a.val c.val k.val l.val=false := by
  intro dp dq; fin_cases dp <;> fin_cases dq <;> decide +kernel

open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)
/-- If six of the eight residual vertices are independent and the residual
has nine edges, a cut of the entire graph loses at most sixteen edges. -/
theorem adjacent_sevens_nine_six_independent_cut_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=9 →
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
  have off : ¬G.Adj p r := by
    intro edge
    have dis := mask_disjoint G sat.prop F edge
    have h : (J p∪J r).card≤F.card := card_le_card (union_subset inter_subset_right inter_subset_right)
    rw [card_union_of_disjoint dis,fc] at h
    change (J p).card+(J r).card≤8 at h
    omega
  have ip : Independent G P := by
    rw [pair]; intro a am b bm
    simp only [mem_insert,mem_singleton] at am bm
    rcases am with rfl|rfl <;> rcases bm with rfl|rfl <;> first | exact G.loopless.irrefl _ | exact off | exact fun h => off h.symm
  have inI (x) (xm : x∈P) : J x⊆I := by
    intro y ym
    apply (mem_union.mp (join.symm ▸ (mem_inter.mp ym).2)).resolve_left
    exact fun yp => ip x xm y yp ((G.mem_neighborFinset _ _).mp (mem_inter.mp ym).1)
  have cross (a) (am : a∈P) : mask G I a=J a := by
    ext y
    exact ⟨fun ym => mem_inter.mpr ⟨(mem_inter.mp ym).1,sub (mem_inter.mp ym).2⟩,
      fun ym => mem_inter.mpr ⟨(mem_inter.mp ym).1,inI a am ym⟩⟩
  have total := volume_union G P I sep
  have vol : (∑ x∈F,(mask G F x).card)=2*(G.induce (F:Set V)).edgeFinset.card := FiveHighParts.induced_volume G F
  rw [join,vol,size,independent_zero G P ip,independent_zero G I free,←internal_sum G P I] at total
  have eq := sum_congr (s₁:=P) rfl (fun x xm => congrArg card (cross x xm))
  rw [eq,pair,sum_pair pr] at total
  obtain ⟨a,b,ab,parts,da,db⟩ : ∃ a b : V,a≠b ∧ P={a,b} ∧ (J a).card=5 ∧ (J b).card=4 := by
    by_cases hi : (J p).card=5
    · exact ⟨p,r,pr,pair,hi,by omega⟩
    · exact ⟨r,p,pr.symm,pair.trans (pair_comm ..),by omega,by omega⟩
  have am : a∈P := parts ▸ mem_insert_self _ _
  have bm : b∈P := parts ▸ mem_insert_of_mem (mem_singleton_self _)
  let holes (z : V) := I\J z
  have ac : (holes a).card=1 := by dsimp only [holes]; rw [card_sdiff_of_subset (inI a am),ic,da]
  have bc : (holes b).card=2 := by dsimp only [holes]; rw [card_sdiff_of_subset (inI b bm),ic,db]
  obtain ⟨q,aq⟩ := card_eq_one.mp ac
  have qh : q∈holes a := aq ▸ mem_singleton_self _
  have qm := (mem_sdiff.mp qh).1
  have row (x y) (yf : y∈F) : y∈J x ↔ G.Adj x y := by simp [J,mask,yf]
  have gap : ¬G.Adj a q := fun h => (mem_sdiff.mp qh).2 ((row a q (sub qm)).mpr h)
  have blocked (x z y) (xz : G.Adj x z) (ym : y∈J x) : ¬G.Adj z y :=
    neighbor_independent G sat.prop x _ _ ((G.mem_neighborFinset _ _).mpr xz) (mem_inter.mp ym).1
  have holds (x z) (xz : G.Adj x z) : J x⊆P∪holes z := by
    intro y ym
    rcases mem_union.mp (join.symm ▸ (mem_inter.mp ym).2) with yp|yi
    · exact mem_union_left _ yp
    · exact mem_union_right _ (mem_sdiff.mpr ⟨yi,fun h => blocked x z y xz ym ((row z y (sub yi)).mp h)⟩)
  have wa (x) (xa : G.Adj x a) : (J x).card≤3 := by
    have h := (card_le_card (holds x a xa)).trans (card_union_le ..)
    omega
  have wb (x) (xb : G.Adj x b) : (J x).card≤3 := by
    by_cases xa : G.Adj x a
    · exact wa x xa
    have small : J x⊆{b}∪holes b := by
      intro y ym
      rcases mem_union.mp (holds x b xb ym) with yp|yh
      · rw [parts,mem_insert,mem_singleton] at yp
        exact mem_union_left _ (mem_singleton.mpr (yp.resolve_left (fun h => xa ((row x a (mem_sdiff.mp am).1).mp (h ▸ ym)))))
      · exact mem_union_right _ yh
    have h := (card_le_card small).trans (card_union_le ..)
    rw [card_singleton,bc] at h
    exact h
  have allwidth (x) : (J x).card≤6 := by
    by_cases xa : G.Adj x a
    · exact (wa x xa).trans (by decide)
    by_cases xb : G.Adj x b
    · exact (wb x xb).trans (by decide)
    have small : J x⊆I := by
      intro y ym
      apply (mem_union.mp (join.symm ▸ (mem_inter.mp ym).2)).resolve_left
      intro yp
      rw [parts,mem_insert,mem_singleton] at yp
      exact yp.elim (fun h => xa ((row x a (mem_sdiff.mp am).1).mp (h ▸ ym)))
        (fun h => xb ((row x b (mem_sdiff.mp bm).1).mp (h ▸ ym)))
    exact (card_le_card small).trans_eq ic
  have leaves : J q⊆P := by
    intro y ym
    exact (mem_union.mp (join.symm ▸ (mem_inter.mp ym).2)).resolve_right
      (fun yi => free q qm y yi ((row q y (sub yi)).mp ym))
  have noA : a∉J q := fun h => gap (((row q a (mem_sdiff.mp am).1).mp h).symm)
  by_cases bq : G.Adj b q
  · have qdeg : (J q).card=1 := by
      have single : J q={b} := by
        ext y
        constructor
        · intro h
          have yp := leaves h
          rw [parts,mem_insert,mem_singleton] at yp
          exact mem_singleton.mpr (yp.resolve_left (fun e => noA (e ▸ h)))
        · intro h
          exact (mem_singleton.mp h) ▸ (row q b (mem_sdiff.mp bm).1).mpr bq.symm
      rw [single,card_singleton]
    have narrow (x) (xa : G.Adj x a) : (J x).card≤2 := by
      by_cases xq : q∈J x
      · have nb : b∉J x := fun h => blocked x b q ((row x b (mem_sdiff.mp bm).1).mp h) xq bq
        have small : J x⊆{a,q} := by
          intro y ym
          have h := holds x a xa ym
          rw [parts,aq,mem_union,mem_insert,mem_singleton,mem_singleton] at h
          exact mem_insert.mpr (h.elim (fun z => Or.inl (z.resolve_right (fun e => nb (e ▸ ym)))) (fun z => Or.inr (mem_singleton.mpr z)))
        exact (card_le_card small).trans card_le_two
      · have small : J x⊆P := by
          intro y ym
          have h := holds x a xa ym
          rw [aq,mem_union,mem_singleton] at h
          exact h.resolve_right (fun e => xq (e ▸ ym))
        exact (card_le_card small).trans_eq two
    obtain ⟨i,j,t,c,k,l,ok⟩ := PairCharge.profile G sat order mass cap uv du dv F rfl P I join sep ip free am qm gap
      2 6 2 narrow (fun x _ => allwidth x) (fun x h _ => narrow x h)
    change PairCharge.possible i.val j.val (8-(J a).card) (8-(J q).card) 2 6 2 t.val c.val k.val l.val=true at ok
    rw [da,qdeg,ElevenBalanced.twoSix i j t c k l] at ok
    contradiction
  · have qdeg : (J q).card=0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro y ym
      have yp := leaves ym
      rw [parts,mem_insert,mem_singleton] at yp
      exact yp.elim (fun e => noA (e ▸ ym)) (fun e => bq (((row q b (mem_sdiff.mp bm).1).mp (e ▸ ym)).symm))
    obtain ⟨i,j,t,c,k,l,ok⟩ := PairCharge.profile G sat order mass cap uv du dv F rfl P I join sep ip free bm qm bq
      3 6 3 wb (fun x _ => allwidth x) (fun x h _ => wb x h)
    change PairCharge.possible i.val j.val (8-(J b).card) (8-(J q).card) 3 6 3 t.val c.val k.val l.val=true at ok
    rw [db,qdeg,isolate_table i j t c k l] at ok
    contradiction
#print axioms adjacent_sevens_nine_six_independent_cut_86
end Erdos23AdjacentNine.NineCover
