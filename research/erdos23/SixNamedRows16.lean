import SixLowLabels16

/-! Read the six graph rows as an actual member of the parity table. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SixNamedRows16
open SixteenExchange (lows)
open SixActualShapes16 (Layout)
open SixLowLabels16 (Naming)
open SixCoreShapes16 (Label slot)
open SixCoreParity16 (Low Row rows lowPair)
open SixRowCounts16 (mult)
open private off from SixCoreParity16
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

noncomputable def tag (M : Layout G) (g : Naming G (lows G)) (s : Finset V) : Row :=
  (univ.filter fun j => M.label j∈s,SixLowLabels16.trace g s)

private theorem six_distinct (b : Bool) : ∀ a a' c d,(rows b a a' c d).Nodup := by
  cases b <;> decide +kernel

private theorem rep_tag (M : Layout G) (g : Naming G (lows G)) {s : Finset V} {a : Fin 5}
    (h : s∩M.reps.vertices=(slot M.shape a).map M.label) : (tag M g s).1=slot M.shape a := by
  ext j
  have jd := (congrArg (fun S : Finset V => M.label j∈S) M.cover).mp (mem_map_of_mem _ (mem_univ j))
  have e : M.label j∈s∩M.reps.vertices ↔ M.label j∈(slot M.shape a).map M.label := h ▸ Iff.rfl
  simpa only [tag,mem_filter,mem_univ,true_and,mem_map',mem_inter,jd,and_true] using e

/-- The six distinct row pairs in the finite certificate are exactly the
images of the six graph rows for one choice of its four low-pair parameters. -/
theorem arrange (M : Layout G) (g : Naming G (lows G)) :
    ∃ b a a' c d,M.shape=(if b then 4 else 1) ∧
      (rows b a a' c d).toFinset=M.family.image (tag M g) := by
  classical
  let F := M.family.image (tag M g)
  let m := mult M.shape M.label M.reps.vertices M.family
  have single (i : Fin 5) (one : m i=1) : ∃ a,(slot M.shape i,lowPair a)∈F := by
    obtain ⟨s,sm⟩ := card_pos.mp (show 0<(M.family.filter fun s => s∩M.reps.vertices=(slot M.shape i).map M.label).card by change 0<m i; omega)
    obtain ⟨sf,eq⟩ := mem_filter.mp sm
    obtain ⟨a,ha⟩ := SixLowLabels16.single g (M.members sf)
    exact ⟨a,mem_image.mpr ⟨s,sf,Prod.ext (rep_tag M g eq) ha⟩⟩
  have double (i : Fin 5) (two : m i=2) : ∃ c,
      (slot M.shape i,({0,off c} : Finset Low))∈F ∧ (slot M.shape i,({1,off c} : Finset Low))∈F := by
    obtain ⟨s,sm,r,rm,ne⟩ := one_lt_card.mp (show 1<(M.family.filter fun s => s∩M.reps.vertices=(slot M.shape i).map M.label).card by change 1<m i; omega)
    obtain ⟨sf,st⟩ := mem_filter.mp sm
    obtain ⟨rf,rt⟩ := mem_filter.mp rm
    obtain ⟨c,lr⟩ := SixLowLabels16.doubled g (M.members sf) (M.members rf) ne (st.trans rt.symm)
    refine ⟨c,?_⟩
    rcases lr with ⟨h,h'⟩|⟨h,h'⟩
    · exact ⟨mem_image.mpr ⟨s,sf,Prod.ext (rep_tag M g st) h⟩,mem_image.mpr ⟨r,rf,Prod.ext (rep_tag M g rt) h'⟩⟩
    · exact ⟨mem_image.mpr ⟨r,rf,Prod.ext (rep_tag M g rt) h⟩,mem_image.mpr ⟨s,sf,Prod.ext (rep_tag M g st) h'⟩⟩
  have finish (b : Bool) (k : M.shape=(if b then 4 else 1)) (m0 : m 0=1)
      (ms : m (if b then 1 else 2)=1) (md : m (if b then 2 else 1)=2) (m3 : m 3=2) :
      ∃ a a' c d,(rows b a a' c d).toFinset=F := by
    obtain ⟨a,sa⟩ := single 0 m0
    obtain ⟨a',sb⟩ := single _ ms
    obtain ⟨c,ca,cb⟩ := double _ md
    obtain ⟨d,da,db⟩ := double 3 m3
    let rs := rows b a a' c d
    have subset : rs.toFinset⊆F := by
      intro z zm
      change z∈(rows b a a' c d).toFinset at zm
      simp only [List.mem_toFinset,rows,←k,List.mem_cons,List.not_mem_nil,or_false] at zm
      rcases zm with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    have n := List.toFinset_card_of_nodup (six_distinct b a a' c d)
    have sz : rs.toFinset.card=6 := n
    exact ⟨a,a',c,d,eq_of_subset_of_card_le subset (by rw [sz,←M.six]; exact card_image_le)⟩
  rcases M.multiplicities with ⟨k,h0,h1,h2,h3,_⟩|⟨k,h0,h1,h2,h3,_⟩
  · obtain ⟨a,b,c,d,eq⟩ := finish false k h0 h2 h1 h3
    exact ⟨false,a,b,c,d,k,eq⟩
  · obtain ⟨a,b,c,d,eq⟩ := finish true k h0 h1 h2 h3
    exact ⟨true,a,b,c,d,k,eq⟩

#print axioms arrange
end Erdos23AdjacentNine.SixNamedRows16
