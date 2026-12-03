import PairExchange17

open Finset
namespace Erdos23AdjacentNine.FiveSideCert17
abbrev Trace := Finset (Fin 5)
abbrev Family := Finset Trace
def d (t : Trace) := 6-2*t.card
def code (t : Trace) := ∑ i∈t,2^i.val
private def front : List ℕ := [3,5,9,17,6]
private def back : List ℕ := [10,18,12,20,24]
private def edges := front++back
private def rows : List ℕ := [0,1,2,4,8,16]++edges
private def triangles : List (List ℕ) :=
  [[3,5,6],[3,9,10],[3,17,18],[5,9,12],[5,17,20],[9,17,24],
   [6,10,12],[6,18,20],[10,18,24],[12,20,24]]
private def deg (t : ℕ) := if t=0 then 6 else if t∈[1,2,4,8,16] then 4 else 2
private def pool (h : List ℕ) := rows.filter fun t => !h.contains t
private def count (s : List ℕ) (t : ℕ) := s.countP fun u => (t &&& u)==0
private def possible (p x : List ℕ) := p.filter fun t => deg t≤count x t
private def test (p x : List ℕ) (n : ℕ) :=
  if 11+(x.map deg).sum≤4*n then
    let y := possible p x
    !(x.all fun t => deg t≤count y t)
  else true
private def testGraph (h : List ℕ) :=
  if h.length<4 || triangles.any (fun tri => tri.all h.contains) then true else
    let p := pool h
    [1,2,3,4].all fun k => if 11+2*k≤4*h.length then
      (p.sublistsLen k).all fun x => test p x h.length
    else true
private def block (a : List ℕ) := back.sublists.all fun b => testGraph (a++b)

/- Splitting the ten edge bits into two blocks bounds kernel memory. -/
set_option maxRecDepth 32768
private theorem block_00 : block []=true := by decide +kernel
private theorem block_01 : block [3]=true := by decide +kernel
private theorem block_02 : block [5]=true := by decide +kernel
private theorem block_03 : block [3,5]=true := by decide +kernel
private theorem block_04 : block [9]=true := by decide +kernel
private theorem block_05 : block [3,9]=true := by decide +kernel
private theorem block_06 : block [5,9]=true := by decide +kernel
private theorem block_07 : block [3,5,9]=true := by decide +kernel
private theorem block_08 : block [17]=true := by decide +kernel
private theorem block_09 : block [3,17]=true := by decide +kernel
private theorem block_10 : block [5,17]=true := by decide +kernel
private theorem block_11 : block [3,5,17]=true := by decide +kernel
private theorem block_12 : block [9,17]=true := by decide +kernel
private theorem block_13 : block [3,9,17]=true := by decide +kernel
private theorem block_14 : block [5,9,17]=true := by decide +kernel
private theorem block_15 : block [3,5,9,17]=true := by decide +kernel
private theorem block_16 : block [6]=true := by decide +kernel
private theorem block_17 : block [3,6]=true := by decide +kernel
private theorem block_18 : block [5,6]=true := by decide +kernel
private theorem block_19 : block [3,5,6]=true := by decide +kernel
private theorem block_20 : block [9,6]=true := by decide +kernel
private theorem block_21 : block [3,9,6]=true := by decide +kernel
private theorem block_22 : block [5,9,6]=true := by decide +kernel
private theorem block_23 : block [3,5,9,6]=true := by decide +kernel
private theorem block_24 : block [17,6]=true := by decide +kernel
private theorem block_25 : block [3,17,6]=true := by decide +kernel
private theorem block_26 : block [5,17,6]=true := by decide +kernel
private theorem block_27 : block [3,5,17,6]=true := by decide +kernel
private theorem block_28 : block [9,17,6]=true := by decide +kernel
private theorem block_29 : block [3,9,17,6]=true := by decide +kernel
private theorem block_30 : block [5,9,17,6]=true := by decide +kernel
private theorem block_31 : block [3,5,9,17,6]=true := by decide +kernel
private theorem table : front.sublists.all block=true := by
  change [[],[3],[5],[3,5],[9],[3,9],[5,9],[3,5,9],[17],[3,17],[5,17],[3,5,17],[9,17],[3,9,17],[5,9,17],[3,5,9,17],[6],[3,6],[5,6],[3,5,6],[9,6],[3,9,6],[5,9,6],[3,5,9,6],[17,6],[3,17,6],[5,17,6],[3,5,17,6],[9,17,6],[3,9,17,6],[5,9,17,6],[3,5,9,17,6]].all block=true
  simp only [List.all_cons,List.all_nil,block_00,block_01,block_02,block_03,block_04,block_05,block_06,block_07,block_08,block_09,block_10,block_11,block_12,block_13,block_14,block_15,block_16,block_17,block_18,block_19,block_20,block_21,block_22,block_23,block_24,block_25,block_26,block_27,block_28,block_29,block_30,block_31,Bool.and_true]

private theorem facts : ∀ t : Trace,
    (code t∈edges ↔ t.card=2) ∧ (code t∈rows ↔ t.card≤2) ∧
    (t.card≤2 → deg (code t)=d t) := by decide +kernel
private theorem bits : ∀ s t : Trace,
    (code s=code t → s=t) ∧ (code s &&& code t=0 ↔ Disjoint s t) := by decide +kernel
private theorem tris : ∀ z∈triangles,∃ t∈(univ : Trace).powersetCard 3,
    ∀ e∈t.powersetCard 2,code e∈z := by decide +kernel
private theorem cinj : Function.Injective code := fun _ _ h => (bits _ _).1 h
private theorem nondup : rows.Nodup ∧ edges.Nodup := by decide +kernel

/-- The degree demands on one nonempty side of size at most four are incompatible
with the edge budget of a triangle-free graph on the five pair labels. -/
theorem no_side (H X Y : Family)
    (pairs : ∀ e∈H,e.card=2)
    (tri : ∀ t : Trace,t.card=3 → ¬t.powersetCard 2⊆H)
    (sz : X.Nonempty ∧ X.card≤4)
    (xp : ∀ t∈X,t.card≤2 ∧ t∉H) (yp : ∀ t∈Y,t.card≤2 ∧ t∉H)
    (need : 11+(∑ t∈X,d t)≤4*H.card)
    (ax : ∀ t∈X,d t≤(Y.filter fun u => Disjoint t u).card)
    (ay : ∀ t∈Y,d t≤(X.filter fun u => Disjoint t u).card) : False := by
  let hp := fun n => decide (n∈H.image code)
  let h := edges.filter hp
  let p := pool h
  let x := p.filter fun n => n∈X.image code
  have hf : h.toFinset=H.image code := by
    ext n
    simp only [h,hp,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,and_iff_right_iff_imp]
    intro hm
    obtain ⟨u,um,rfl⟩ := mem_image.mp hm
    exact (facts u).1.mpr (pairs u um)
  have hn : h.Nodup := nondup.2.filter _
  have pn : p.Nodup := nondup.1.filter _
  have xn : x.Nodup := pn.filter _
  have hl : h.length=H.card := by rw [←List.toFinset_card_of_nodup hn,hf,card_image_of_injective _ cinj]
  have hc (t : Trace) : code t∈h ↔ t∈H := by
    rw [←List.mem_toFinset,hf,mem_image]; exact ⟨fun ⟨_,hm,eq⟩ => cinj eq ▸ hm,
      fun hm => ⟨_,hm,rfl⟩⟩
  have pc (t : Trace) : code t∈p ↔ t.card≤2 ∧ t∉H := by
    simp [p,pool,hc,(facts t).2.1]
  have xf : x.toFinset=X.image code := by
    ext n
    simp only [x,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,and_iff_right_iff_imp]
    intro hm
    obtain ⟨t,tm,rfl⟩ := mem_image.mp hm
    exact (pc t).mpr (xp _ tm)
  have xl : x.length=X.card := by rw [←List.toFinset_card_of_nodup xn,xf,card_image_of_injective _ cinj]
  have xs : (x.map deg).sum=∑ t∈X,d t := by
    rw [←List.sum_toFinset deg xn,xf,sum_image cinj.injOn]
    exact sum_congr rfl (fun t tm => (facts t).2.2 (xp t tm).1)
  have lower := sum_le_sum (s:=X) (fun t tm => show 2≤d t by have b := (xp t tm).1; unfold d; omega)
  rw [sum_const,Nat.nsmul_eq_mul] at lower
  have ht : triangles.any (fun z => z.all h.contains)=false := by
    apply Bool.eq_false_iff.mpr
    intro hh
    obtain ⟨z,zm,ok⟩ := List.any_eq_true.mp hh
    obtain ⟨t,tm,incl⟩ := tris z zm
    apply tri t (mem_powersetCard.mp tm).2
    intro e em
    exact (hc e).mp (List.contains_iff_mem.mp (List.all_eq_true.mp ok _ (incl _ em)))
  have enough {S : Family} {l : List ℕ} (nd : l.Nodup)
      (sub : ∀ u∈S,code u∈l) (t : Trace) : (S.filter fun u => Disjoint t u).card≤count l (code t) := by
    rw [count,List.countP_eq_length_filter,←List.toFinset_card_of_nodup (nd.filter _),
      ←card_image_of_injective _ cinj]
    apply card_le_card
    intro j jm
    obtain ⟨u,um,rfl⟩ := mem_image.mp jm
    obtain ⟨us,dis⟩ := mem_filter.mp um
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨sub u us,beq_iff_eq.mpr ((bits t u).2.mpr dis)⟩)
  have xsub (u) (um : u∈X) : code u∈x := List.mem_toFinset.mp (xf ▸ mem_image_of_mem code um)
  have ysub (t) (tm : t∈Y) : code t∈possible p x := by
    apply List.mem_filter.mpr
    refine ⟨(pc t).mpr (yp t tm),decide_eq_true ?_⟩
    rw [(facts t).2.2 (yp t tm).1]
    exact (ay t tm).trans (enough xn xsub t)
  have ok : x.all (fun t => deg t≤count (possible p x) t)=true := by
    apply List.all_eq_true.mpr
    intro n nm
    obtain ⟨t,tm,rfl⟩ := mem_image.mp (xf ▸ List.mem_toFinset.mpr nm)
    apply decide_eq_true
    rw [(facts t).2.2 (xp t tm).1]
    exact (ax t tm).trans (enough (pn.filter _) ysub t)
  have left := List.all_eq_true.mp table _ (List.mem_sublists.mpr
    (List.filter_sublist : (front.filter hp).Sublist front))
  have checked := List.all_eq_true.mp left _ (List.mem_sublists.mpr
    (List.filter_sublist : (back.filter hp).Sublist back))
  rw [←List.filter_append] at checked
  change testGraph h=true at checked
  have pos := card_pos.mpr sz.1
  have small : ¬h.length<4 := by omega
  simp only [testGraph,decide_eq_false small,ht,Bool.false_or,Bool.false_eq_true,if_false] at checked
  have k : x.length∈([1,2,3,4] : List ℕ) := by simp; omega
  have ch := List.all_eq_true.mp checked _ k
  rw [if_pos (by omega)] at ch
  have cert := List.all_eq_true.mp ch x (List.mem_sublistsLen.mpr ⟨List.filter_sublist,rfl⟩)
  simp [test,show 11+(x.map deg).sum≤4*h.length by omega,ok,p] at cert

#print axioms no_side
end Erdos23AdjacentNine.FiveSideCert17
