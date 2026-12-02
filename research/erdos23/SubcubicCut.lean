import SubcubicModels
/-! At eleven residual edges some internal degree is at least four, and an edge
reaches at least seven of the eight vertices by its endpoint neighbourhoods. -/
open Finset SimpleGraph
namespace Erdos23AdjacentNine
namespace ElevenCubic
open private mask mask_add neighbor_independent residual_edge_frame Independent internal_sum
  FiveHighParts.induced_volume from AdjacentNine
open private AttachmentCut.cover_count from AttachmentCut
open private TwelveFinish.indexFirst TwelveFinish.first_zero from TwelveFinish
open private ElevenPartition.near ElevenPartition.empty_edges from ElevenPartition
private def bit (a : Fin 16) (i : Fin 4) := a.val.testBit i.val
private def pack (f : Fin 4 → Bool) : Fin 16 :=
  ⟨(if f 0 then 1 else 0)+(if f 1 then 2 else 0)+(if f 2 then 4 else 0)+(if f 3 then 8 else 0),by split <;> split <;> split <;> split <;> decide⟩
private theorem unpack : ∀ (f : Fin 4 → Bool) (i : Fin 4),bit (pack f) i=f i := by decide
private def pop (a : Fin 16) := (univ.filter (fun i => bit a i)).card
private def li : Fin 4 → Fin 8 := ![0,1,2,3]
private def ri : Fin 4 → Fin 8 := ![4,5,6,7]
private theorem splitLabel : ∀ k : Fin 8,(∃ i,k=li i) ∨ ∃ j,k=ri j := by decide
private def numbered (core : Bool) (col : Fin 4 → Fin 16) (s t : Fin 8) :=
  let cross (s t : Fin 8) := if h : s.val<4 then decide (4≤t.val) && bit (col ⟨t.val-4,by omega⟩) ⟨s.val,h⟩ else false
  (core && decide ((s=4 ∧ t=5) ∨ (s=5 ∧ t=4))) || cross s t || cross t s
private theorem formulas (core : Bool) (f : Fin 4 → Fin 16) :
    (∀ i j,numbered core f (li i) (li j)=false) ∧
    (∀ i j,numbered core f (ri i) (ri j)=true ↔ core=true ∧ ((i=0 ∧ j=1) ∨ (i=1 ∧ j=0))) ∧
    (∀ i j,numbered core f (li i) (ri j)=bit (f j) i) ∧
    (∀ i j,numbered core f i j=numbered core f j i) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i j; cases core <;> fin_cases i <;> fin_cases j <;> rfl
  · intro i j; cases core <;> fin_cases i <;> fin_cases j <;> norm_num [numbered,ri,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> decide
  · intro i j; cases core <;> fin_cases i <;> fin_cases j <;> simp [numbered,li,ri,bit]
  · intro i j; unfold numbered
    have eq : ((i=4 ∧ j=5) ∨ (i=5 ∧ j=4)) ↔ ((j=4 ∧ i=5) ∨ (j=5 ∧ i=4)) := by tauto
    simp only [eq]; ac_rfl
private def code (core : Bool) (a b c d : Fin 16) : ℕ :=
  (((a.val+(if core then 0 else 16))*16+b.val)*16+c.val)*16+d.val
private def witness : ℕ → Fin 5 × (Fin 8 → Fin 8)
  | 15479 => (0,![3,2,0,1,5,4,6,7])
  | 15483 => (1,![2,3,0,1,5,4,6,7])
  | 15485 => (2,![1,3,0,2,4,5,6,7])
  | 15486 => (2,![0,3,1,2,4,5,6,7])
  | 15543 => (1,![2,3,0,1,5,4,7,6])
  | 15547 => (0,![2,3,0,1,5,4,6,7])
  | 15549 => (2,![1,2,0,3,4,5,6,7])
  | 15550 => (2,![0,2,1,3,4,5,6,7])
  | 15575 => (2,![1,3,0,2,4,5,7,6])
  | 15579 => (2,![1,2,0,3,4,5,7,6])
  | 15581 => (0,![1,0,2,3,4,5,6,7])
  | 15582 => (1,![0,1,2,3,4,5,6,7])
  | 15591 => (2,![0,3,1,2,4,5,7,6])
  | 15595 => (2,![0,2,1,3,4,5,7,6])
  | 15597 => (1,![0,1,2,3,4,5,7,6])
  | 15598 => (0,![0,1,2,3,4,5,6,7])
  | 23159 => (0,![3,1,0,2,5,4,6,7])
  | 23163 => (2,![2,3,0,1,4,5,6,7])
  | 23165 => (1,![1,3,0,2,5,4,6,7])
  | 23166 => (2,![0,3,2,1,4,5,6,7])
  | 23223 => (2,![2,3,0,1,4,5,7,6])
  | 23227 => (0,![2,0,1,3,4,5,6,7])
  | 23229 => (2,![1,2,3,0,5,4,6,7])
  | 23230 => (1,![0,2,1,3,4,5,6,7])
  | 23255 => (1,![1,3,0,2,5,4,7,6])
  | 23259 => (2,![1,2,3,0,5,4,7,6])
  | 23261 => (0,![1,3,0,2,5,4,6,7])
  | 23262 => (2,![0,1,2,3,4,5,6,7])
  | 23271 => (2,![0,3,2,1,4,5,7,6])
  | 23275 => (1,![0,2,1,3,4,5,7,6])
  | 23277 => (2,![0,1,2,3,4,5,7,6])
  | 23278 => (0,![0,2,1,3,4,5,6,7])
  | 26999 => (0,![3,0,1,2,5,4,6,7])
  | 27003 => (2,![2,3,1,0,4,5,6,7])
  | 27005 => (2,![1,3,2,0,4,5,6,7])
  | 27006 => (1,![0,3,1,2,5,4,6,7])
  | 27063 => (2,![2,3,1,0,4,5,7,6])
  | 27067 => (0,![2,1,0,3,4,5,6,7])
  | 27069 => (1,![1,2,0,3,4,5,6,7])
  | 27070 => (2,![0,2,3,1,5,4,6,7])
  | 27095 => (2,![1,3,2,0,4,5,7,6])
  | 27099 => (1,![1,2,0,3,4,5,7,6])
  | 27101 => (0,![1,2,0,3,4,5,6,7])
  | 27102 => (2,![0,1,3,2,5,4,6,7])
  | 27111 => (1,![0,3,1,2,5,4,7,6])
  | 27115 => (2,![0,2,3,1,5,4,7,6])
  | 27117 => (2,![0,1,3,2,5,4,7,6])
  | 27118 => (0,![0,3,1,2,5,4,6,7])
  | 38519 => (0,![3,0,1,2,4,5,6,7])
  | 38523 => (2,![2,3,1,0,5,4,6,7])
  | 38525 => (2,![1,3,2,0,5,4,6,7])
  | 38526 => (1,![0,3,1,2,4,5,6,7])
  | 38583 => (2,![2,3,1,0,5,4,7,6])
  | 38587 => (0,![2,1,0,3,5,4,6,7])
  | 38589 => (1,![1,2,0,3,5,4,6,7])
  | 38590 => (2,![0,2,3,1,4,5,6,7])
  | 38615 => (2,![1,3,2,0,5,4,7,6])
  | 38619 => (1,![1,2,0,3,5,4,7,6])
  | 38621 => (0,![1,2,0,3,5,4,6,7])
  | 38622 => (2,![0,1,3,2,4,5,6,7])
  | 38631 => (1,![0,3,1,2,4,5,7,6])
  | 38635 => (2,![0,2,3,1,4,5,7,6])
  | 38637 => (2,![0,1,3,2,4,5,7,6])
  | 38638 => (0,![0,3,1,2,4,5,6,7])
  | 42359 => (0,![3,1,0,2,4,5,6,7])
  | 42363 => (2,![2,3,0,1,5,4,6,7])
  | 42365 => (1,![1,3,0,2,4,5,6,7])
  | 42366 => (2,![0,3,2,1,5,4,6,7])
  | 42423 => (2,![2,3,0,1,5,4,7,6])
  | 42427 => (0,![2,0,1,3,5,4,6,7])
  | 42429 => (2,![1,2,3,0,4,5,6,7])
  | 42430 => (1,![0,2,1,3,5,4,6,7])
  | 42455 => (1,![1,3,0,2,4,5,7,6])
  | 42459 => (2,![1,2,3,0,4,5,7,6])
  | 42461 => (0,![1,3,0,2,4,5,6,7])
  | 42462 => (2,![0,1,2,3,5,4,6,7])
  | 42471 => (2,![0,3,2,1,5,4,7,6])
  | 42475 => (1,![0,2,1,3,5,4,7,6])
  | 42477 => (2,![0,1,2,3,5,4,7,6])
  | 42478 => (0,![0,2,1,3,5,4,6,7])
  | 50039 => (0,![3,2,0,1,4,5,6,7])
  | 50043 => (1,![2,3,0,1,4,5,6,7])
  | 50045 => (2,![1,3,0,2,5,4,6,7])
  | 50046 => (2,![0,3,1,2,5,4,6,7])
  | 50103 => (1,![2,3,0,1,4,5,7,6])
  | 50107 => (0,![2,3,0,1,4,5,6,7])
  | 50109 => (2,![1,2,0,3,5,4,6,7])
  | 50110 => (2,![0,2,1,3,5,4,6,7])
  | 50135 => (2,![1,3,0,2,5,4,7,6])
  | 50139 => (2,![1,2,0,3,5,4,7,6])
  | 50141 => (0,![1,0,2,3,5,4,6,7])
  | 50142 => (1,![0,1,2,3,5,4,6,7])
  | 50151 => (2,![0,3,1,2,5,4,7,6])
  | 50155 => (2,![0,2,1,3,5,4,7,6])
  | 50157 => (1,![0,1,2,3,5,4,7,6])
  | 50158 => (0,![0,1,2,3,5,4,6,7])
  | 79838 => (3,![3,2,0,1,6,7,5,4])
  | 79853 => (3,![3,2,0,1,7,6,5,4])
  | 80862 => (3,![2,3,0,1,6,7,5,4])
  | 80877 => (3,![2,3,0,1,7,6,5,4])
  | 81278 => (3,![3,2,0,1,5,7,6,4])
  | 81342 => (3,![2,3,0,1,5,7,6,4])
  | 81374 => (4,![1,2,3,0,7,4,5,6])
  | 81383 => (3,![3,2,0,1,5,6,7,4])
  | 81387 => (3,![2,3,0,1,5,6,7,4])
  | 81389 => (4,![1,2,3,0,6,4,5,7])
  | 81390 => (4,![0,2,3,1,5,4,6,7])
  | 81533 => (3,![3,2,0,1,7,5,6,4])
  | 81597 => (3,![2,3,0,1,7,5,6,4])
  | 81623 => (3,![3,2,0,1,6,5,7,4])
  | 81627 => (3,![2,3,0,1,6,5,7,4])
  | 81629 => (4,![1,2,3,0,5,4,6,7])
  | 81630 => (4,![0,2,3,1,6,4,5,7])
  | 81645 => (4,![0,2,3,1,7,4,5,6])
  | 87998 => (3,![3,1,0,2,6,7,5,4])
  | 88043 => (3,![3,1,0,2,7,6,5,4])
  | 88958 => (3,![3,1,0,2,5,7,6,4])
  | 89022 => (4,![2,1,3,0,7,4,5,6])
  | 89054 => (3,![1,3,0,2,5,7,6,4])
  | 89063 => (3,![3,1,0,2,5,6,7,4])
  | 89067 => (4,![2,1,3,0,6,4,5,7])
  | 89069 => (3,![1,3,0,2,5,6,7,4])
  | 89070 => (4,![0,1,3,2,5,4,6,7])
  | 89534 => (3,![1,3,0,2,6,7,5,4])
  | 89579 => (3,![1,3,0,2,7,6,5,4])
  | 89723 => (3,![3,1,0,2,7,5,6,4])
  | 89783 => (3,![3,1,0,2,6,5,7,4])
  | 89787 => (4,![2,1,3,0,5,4,6,7])
  | 89789 => (3,![1,3,0,2,6,5,7,4])
  | 89790 => (4,![0,1,3,2,6,4,5,7])
  | 89819 => (3,![1,3,0,2,7,5,6,4])
  | 89835 => (4,![0,1,3,2,7,4,5,6])
  | 92093 => (3,![3,0,1,2,6,7,5,4])
  | 92123 => (3,![3,0,1,2,7,6,5,4])
  | 93053 => (3,![3,0,1,2,5,7,6,4])
  | 93117 => (4,![2,0,3,1,7,4,5,6])
  | 93143 => (3,![3,0,1,2,5,6,7,4])
  | 93147 => (4,![2,0,3,1,6,4,5,7])
  | 93149 => (4,![1,0,3,2,5,4,6,7])
  | 93150 => (3,![0,3,1,2,5,6,7,4])
  | 93165 => (3,![0,3,1,2,5,7,6,4])
  | 93563 => (3,![3,0,1,2,7,5,6,4])
  | 93623 => (3,![3,0,1,2,6,5,7,4])
  | 93627 => (4,![2,0,3,1,5,4,6,7])
  | 93629 => (4,![1,0,3,2,6,4,5,7])
  | 93630 => (3,![0,3,1,2,6,5,7,4])
  | 93659 => (4,![1,0,3,2,7,4,5,6])
  | 93675 => (3,![0,3,1,2,7,5,6,4])
  | 93885 => (3,![0,3,1,2,6,7,5,4])
  | 93915 => (3,![0,3,1,2,7,6,5,4])
  | 104318 => (4,![3,1,2,0,7,4,5,6])
  | 104382 => (3,![2,1,0,3,5,7,6,4])
  | 104414 => (3,![1,2,0,3,5,7,6,4])
  | 104423 => (4,![3,1,2,0,6,4,5,7])
  | 104427 => (3,![2,1,0,3,5,6,7,4])
  | 104429 => (3,![1,2,0,3,5,6,7,4])
  | 104430 => (4,![0,1,2,3,5,4,6,7])
  | 105342 => (3,![2,1,0,3,6,7,5,4])
  | 105447 => (3,![2,1,0,3,7,6,5,4])
  | 105854 => (3,![1,2,0,3,6,7,5,4])
  | 105959 => (3,![1,2,0,3,7,6,5,4])
  | 106103 => (4,![3,1,2,0,5,4,6,7])
  | 106107 => (3,![2,1,0,3,6,5,7,4])
  | 106109 => (3,![1,2,0,3,6,5,7,4])
  | 106110 => (4,![0,1,2,3,6,4,5,7])
  | 106167 => (3,![2,1,0,3,7,5,6,4])
  | 106199 => (3,![1,2,0,3,7,5,6,4])
  | 106215 => (4,![0,1,2,3,7,4,5,6])
  | 108413 => (4,![3,0,2,1,7,4,5,6])
  | 108477 => (3,![2,0,1,3,5,7,6,4])
  | 108503 => (4,![3,0,2,1,6,4,5,7])
  | 108507 => (3,![2,0,1,3,5,6,7,4])
  | 108509 => (4,![1,0,2,3,5,4,6,7])
  | 108510 => (3,![0,2,1,3,5,6,7,4])
  | 108525 => (3,![0,2,1,3,5,7,6,4])
  | 109437 => (3,![2,0,1,3,6,7,5,4])
  | 109527 => (3,![2,0,1,3,7,6,5,4])
  | 109943 => (4,![3,0,2,1,5,4,6,7])
  | 109947 => (3,![2,0,1,3,6,5,7,4])
  | 109949 => (4,![1,0,2,3,6,4,5,7])
  | 109950 => (3,![0,2,1,3,6,5,7,4])
  | 110007 => (3,![2,0,1,3,7,5,6,4])
  | 110039 => (4,![1,0,2,3,7,4,5,6])
  | 110055 => (3,![0,2,1,3,7,5,6,4])
  | 110205 => (3,![0,2,1,3,6,7,5,4])
  | 110295 => (3,![0,2,1,3,7,6,5,4])
  | 116603 => (4,![3,0,1,2,7,4,5,6])
  | 116663 => (4,![3,0,1,2,6,4,5,7])
  | 116667 => (4,![2,0,1,3,5,4,6,7])
  | 116669 => (3,![1,0,2,3,5,6,7,4])
  | 116670 => (3,![0,1,2,3,5,6,7,4])
  | 116699 => (3,![1,0,2,3,5,7,6,4])
  | 116715 => (3,![0,1,2,3,5,7,6,4])
  | 117623 => (4,![3,0,1,2,5,4,6,7])
  | 117627 => (4,![2,0,1,3,6,4,5,7])
  | 117629 => (3,![1,0,2,3,6,5,7,4])
  | 117630 => (3,![0,1,2,3,6,5,7,4])
  | 117687 => (4,![2,0,1,3,7,4,5,6])
  | 117719 => (3,![1,0,2,3,7,5,6,4])
  | 117735 => (3,![0,1,2,3,7,5,6,4])
  | 118139 => (3,![1,0,2,3,6,7,5,4])
  | 118199 => (3,![1,0,2,3,7,6,5,4])
  | 118395 => (3,![0,1,2,3,6,7,5,4])
  | 118455 => (3,![0,1,2,3,7,6,5,4])
  | _ => (0,id)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem atlas : ∀ (core : Bool) (a b c d : Fin 16),pop a=2 → pop b=(if core then 2 else 3) → pop c=3 → pop d=3 →
    (core=true → ∀ i,¬(bit a i=true ∧ bit b i=true)) →
    (∀ i,(univ.filter (fun j : Fin 4 => bit (![a,b,c,d] j) i)).card≤3) →
    let w := witness (code core a b c d)
    Function.Injective w.2 ∧ ∀ i j,model w.1 i j=numbered core ![a,b,c,d] (w.2 i) (w.2 j) := by
  intro core a
  cases core <;> fin_cases a <;> decide +kernel
open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem card_row {S : Finset V} (e : Fin 4 ≃ ↥S) (x : V) :
    (univ.filter (fun i => G.Adj x (e i).1)).card=(mask G S x).card := by
  classical
  have eq : (univ.filter (fun i => G.Adj x (e i).1)).image (fun i => (e i).1)=mask G S x := by
    ext y
    constructor
    · intro m
      obtain ⟨i,im,rfl⟩ := mem_image.mp m
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (mem_filter.mp im).2,(e i).2⟩
    · intro m
      let j := e.symm ⟨y,(mem_inter.mp m).2⟩
      have h : (e j).1=y := congrArg Subtype.val (e.apply_symm_apply ⟨y,(mem_inter.mp m).2⟩)
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,h ▸ (G.mem_neighborFinset _ _).mp (mem_inter.mp m).1⟩,h⟩
  rw [←eq,card_image_of_injective _ (fun i j h => e.injective (Subtype.ext h))]

private theorem numbered_model (ht : G.CliqueFree 3) (F P Q : Finset V) (join : P∪Q=F)
    (ip : Independent G P) (l : Fin 4 ≃ ↥P) (r : Fin 4 ≃ ↥Q) (core : Bool) (fc : F.card=8)
    (edge : ∀ i j,G.Adj (r i).1 (r j).1 ↔ core=true ∧ ((i=0 ∧ j=1) ∨ (i=1 ∧ j=0)))
    (deg : ∀ i,(mask G P (r i).1).card=if i=0 ∨ (core=true ∧ i=1) then 2 else 3)
    (lc : ∀ i,(mask G Q (l i).1).card≤3) :
    ∃ m : Fin 5,∃ e : Fin 8 ≃ ↥F,∀ i j,G.Adj (e i).1 (e j).1 ↔ model m i j=true := by
  classical
  let col (j : Fin 4) := pack (fun i => decide (G.Adj (r j).1 (l i).1))
  have cross (i j) : bit (col j) i=true ↔ G.Adj (r j).1 (l i).1 := by
    rw [show bit (col j) i=decide (G.Adj (r j).1 (l i).1) from unpack ..,decide_eq_true_iff]
  have wt (j) : pop (col j)=(if j=0 ∨ (core=true ∧ j=1) then 2 else 3) := by
    unfold pop
    rw [filter_congr (fun i _ => cross i j),card_row,deg]
  have separate (yes : core=true) (i) : ¬(bit (col 0) i=true ∧ bit (col 1) i=true) := by
    rintro ⟨a,b⟩
    exact neighbor_independent G ht (l i).1 _ _ ((G.mem_neighborFinset _ _).mpr ((cross i 0).mp a).symm)
      ((G.mem_neighborFinset _ _).mpr ((cross i 1).mp b).symm) ((edge 0 1).mpr ⟨yes,Or.inl ⟨rfl,rfl⟩⟩)
  let v : Fin 8 → V := ![(l 0).1,(l 1).1,(l 2).1,(l 3).1,(r 0).1,(r 1).1,(r 2).1,(r 3).1]
  have vl (i) : v (li i)=(l i).1 := by fin_cases i <;> rfl
  have vr (i) : v (ri i)=(r i).1 := by fin_cases i <;> rfl
  have vf (i) : v i∈F := by
    rcases splitLabel i with ⟨j,rfl⟩|⟨j,rfl⟩
    · exact vl j ▸ join ▸ mem_union_left Q (l j).2
    · exact vr j ▸ join ▸ mem_union_right P (r j).2
  let g (i) : ↥F := ⟨v i,vf i⟩
  have sur : Function.Surjective g := by
    intro x
    have xm : x.1∈P∪Q := by rw [join]; exact x.2
    rcases mem_union.mp xm with m|m
    · obtain ⟨i,h⟩ := l.surjective ⟨x.1,m⟩
      exact ⟨li i,Subtype.ext ((vl i).trans (congrArg Subtype.val h))⟩
    · obtain ⟨i,h⟩ := r.surjective ⟨x.1,m⟩
      exact ⟨ri i,Subtype.ext ((vr i).trans (congrArg Subtype.val h))⟩
  let e := Equiv.ofBijective g ((Fintype.bijective_iff_surjective_and_card g).mpr ⟨sur,by simp [fc]⟩)
  have rel (i j) : G.Adj (v i) (v j) ↔ numbered core col i j=true := by
    obtain ⟨ll,rr,lr,comm⟩ := formulas core col
    rcases splitLabel i with ⟨a,rfl⟩|⟨a,rfl⟩ <;> rcases splitLabel j with ⟨b,rfl⟩|⟨b,rfl⟩
    · rw [ll,vl,vl]; simp [ip _ (l a).2 _ (l b).2]
    · rw [lr,vl,vr,G.adj_comm]; exact (cross a b).symm
    · rw [comm,lr,vr,vl]; exact (cross b a).symm
    · rw [rr,vr,vr]; exact edge ..
  let w := witness (code core (col 0) (col 1) (col 2) (col 3))
  have vec : ![col 0,col 1,col 2,col 3]=col := by funext i; fin_cases i <;> rfl
  have short (i : Fin 4) : (univ.filter (fun j => bit (![col 0,col 1,col 2,col 3] j) i)).card≤3 := by
    rw [vec,filter_congr (fun j _ => (cross i j).trans (G.adj_comm _ _)),card_row]
    exact lc i
  obtain ⟨inj,eq⟩ := atlas core (col 0) (col 1) (col 2) (col 3) (by simpa using wt 0)
    (by have h := wt 1; cases core <;> simpa using h) (by simpa using wt 2) (by simpa using wt 3) separate short
  rw [vec] at eq
  let perm := Equiv.ofBijective w.2 ⟨inj,Finite.surjective_of_injective inj⟩
  refine ⟨w.1,perm.trans e,fun i j => ?_⟩
  change G.Adj (v (w.2 i)) (v (w.2 j)) ↔ model w.1 i j=true
  rw [eq]; exact rel ..

omit [Fintype V] in
private theorem pair_order (S : Finset V) (sc : S.card=4) {x y : V} (xm : x∈S) (ym : y∈S) (xy : x≠y) :
    ∃ r : Fin 4 ≃ ↥S,(r 0).1=x ∧ (r 1).1=y := by
  classical
  let e := TwelveFinish.indexFirst S sc ⟨x,xm⟩
  let j := e.symm ⟨y,ym⟩
  have e0 : (e 0).1=x := congrArg Subtype.val (TwelveFinish.first_zero S sc ⟨x,xm⟩)
  have ej : (e j).1=y := congrArg Subtype.val (e.apply_symm_apply ⟨y,ym⟩)
  have ne : (0 : Fin 4)≠j := fun h => xy (e0.symm.trans ((congrArg (fun k => (e k).1) h).trans ej))
  refine ⟨(Equiv.swap 1 j).trans e,?_,?_⟩
  · change (e (Equiv.swap 1 j 0)).1=x
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) ne,e0]
  · change (e (Equiv.swap 1 j 1)).1=y
    rw [Equiv.swap_apply_left,ej]

/-- In an eleven-edge residual some vertex has at least four residual
neighbours. This uses the ambient saturation and both root-side budgets. -/
theorem adjacent_sevens_eleven_degree_four_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=11 → ∃ x∈F,4≤(G.neighborFinset x∩F).card := by
  classical
  intro F size
  by_contra! subcubic
  have small (i) (im : i∈F) : (mask G F i).card≤3 := Nat.le_of_lt_succ (subcubic i im)
  have fc : F.card=8 := (residual_edge_frame G sat.prop order cap uv du dv).1
  let U := (G.neighborFinset u).erase v
  have wide := TwelveResidual.adjacent_sevens_wide_rows_86 G sat order mass cap uv du dv U (mem_insert_self ..)
  obtain ⟨w,_,big⟩ := wide.2 (by change (G.induce (F:Set V)).edgeFinset.card≤12; omega)
  obtain ⟨P,inc,pc⟩ := exists_subset_card_eq big
  have pf : P⊆F := inc.trans inter_subset_right
  have ip : Independent G P := fun i im j jm => neighbor_independent G sat.prop w i j
    (mem_inter.mp (inc im)).1 (mem_inter.mp (inc jm)).1
  let Q := F\P
  have join : P∪Q=F := union_sdiff_of_subset pf
  have sep : Disjoint P Q := disjoint_sdiff
  have qc : Q.card=4 := by rw [card_sdiff_of_subset pf,fc,pc]
  let l := (Fintype.equivFinOfCardEq ((Fintype.card_coe P).trans pc)).symm
  have split (i) : (mask G F i).card=(mask G P i).card+(mask G Q i).card := join ▸ mask_add G i P Q sep
  have tally := (AttachmentCut.cover_count G F P pf ip).1
  change (G.induce (F:Set V)).edgeFinset.card=(G.induce (Q:Set V)).edgeFinset.card+(∑ i∈P,(mask G Q i).card) at tally
  rw [size,internal_sum G P Q] at tally
  have total : (∑ q∈Q,(mask G F q).card)=(∑ q∈Q,(mask G P q).card)+2*(G.induce (Q:Set V)).edgeFinset.card := by
    simp_rw [split,sum_add_distrib]
    rw [←FiveHighParts.induced_volume]; rfl
  have qs (i) (im : i∈Q) := small i (mem_sdiff.mp im).1
  have max := sum_le_sum qs
  rw [sum_const,qc,Nat.nsmul_eq_mul] at max
  have lc (i) : (mask G Q (l i).1).card≤3 := by
    have h := small _ (pf (l i).2)
    rw [split] at h; omega
  have excluded := adjacent_sevens_no_subcubic_models_86 G sat order mass cap uv du dv size
  by_cases free : Independent G Q
  · have z := ElevenPartition.empty_edges G Q free
    rw [z] at tally total
    have unit : (∑ q∈Q,(3-(mask G P q).card))=1 := by
      have eq := sum_congr (s₁:=Q) rfl (fun q qm => Nat.sub_add_cancel (show (mask G P q).card≤3 by have h := qs q qm; rw [split] at h; omega))
      rw [sum_add_distrib,sum_const,qc,Nat.nsmul_eq_mul] at eq
      omega
    have existsLow : ∃ q∈Q,(mask G P q).card<3 := by
      by_contra! no
      have zero := sum_eq_zero (s:=Q) (f:=fun q => 3-(mask G P q).card) (fun q qm => Nat.sub_eq_zero_of_le (no q qm))
      omega
    obtain ⟨x,xm,low⟩ := existsLow
    let r := TwelveFinish.indexFirst Q qc ⟨x,xm⟩
    have r0 : (r 0).1=x := congrArg Subtype.val (TwelveFinish.first_zero Q qc ⟨x,xm⟩)
    have other : (∑ q∈Q.erase x,(3-(mask G P q).card))+(3-(mask G P x).card)=1 := (sum_erase_add _ _ xm).trans unit
    have deg (i : Fin 4) : (mask G P (r i).1).card=if i=0 ∨ (false=true ∧ i=1) then 2 else 3 := by
      by_cases eq : i=0
      · subst i; rw [r0]; simp; omega
      · have ne : (r i).1≠x := fun h => eq (r.injective (Subtype.ext (h.trans r0.symm)))
        have sum0 : (∑ q∈Q.erase x,(3-(mask G P q).card))=0 := by omega
        have one := sum_eq_zero_iff.mp sum0 _ (mem_erase.mpr ⟨ne,(r i).2⟩)
        have h := qs _ (r i).2
        rw [split] at h
        simp [eq]; omega
    have er (i j : Fin 4) : G.Adj (r i).1 (r j).1 ↔ false=true ∧ ((i=0 ∧ j=1) ∨ (i=1 ∧ j=0)) := by simp [free _ (r i).2 _ (r j).2]
    obtain ⟨m,obs⟩ := numbered_model G sat.prop F P Q join ip l r false fc er deg lc
    exact excluded m obs
  · obtain ⟨x,xm,y,ym,xy⟩ : ∃ x∈Q,∃ y∈Q,G.Adj x y := by simpa [Independent] using free
    obtain ⟨r,r0,r1⟩ := pair_order Q qc xm ym xy.ne
    let K := G.induce (Q:Set V)
    have single : K.edgeFinset.card≤1 := by change (G.induce (Q:Set V)).edgeFinset.card≤1; omega
    have exemplar : K.Adj (r 0) (r 1) := by change G.Adj (r 0).1 (r 1).1; rwa [r0,r1]
    have mem : s(r 0,r 1)∈K.edgeFinset := SimpleGraph.mem_edgeFinset.mpr exemplar
    have pos := card_pos.mpr (show K.edgeFinset.Nonempty from ⟨_,mem⟩)
    change 0<(G.induce (Q:Set V)).edgeFinset.card at pos
    have eqSum : (∑ q∈Q,(mask G F q).card)=∑ _q∈Q,3 := by rw [sum_const,qc,Nat.nsmul_eq_mul]; omega
    have every := (sum_eq_sum_iff_of_le qs).mp eqSum
    have er (i j : Fin 4) : G.Adj (r i).1 (r j).1 ↔ true=true ∧ ((i=0 ∧ j=1) ∨ (i=1 ∧ j=0)) := by
      constructor
      · intro a
        have h : s(r i,r j)∈K.edgeFinset := SimpleGraph.mem_edgeFinset.mpr a
        obtain (⟨e,f⟩|⟨e,f⟩) := Sym2.eq_iff.mp (card_le_one.mp single _ h _ mem)
        · exact ⟨rfl,Or.inl ⟨r.injective e,r.injective f⟩⟩
        · exact ⟨rfl,Or.inr ⟨r.injective e,r.injective f⟩⟩
      · rintro ⟨_,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩
        · exact exemplar
        · exact exemplar.symm
    have inside : ∀ i : Fin 4,(univ.filter (fun j : Fin 4 => true=true ∧ ((i=0 ∧ j=1) ∨ (i=1 ∧ j=0)))).card=(if i=0 ∨ i=1 then 1 else 0) := by decide
    have deg (i : Fin 4) : (mask G P (r i).1).card=if i=0 ∨ (true=true ∧ i=1) then 2 else 3 := by
      have deg3 := every _ (r i).2
      rw [split,←card_row G r,filter_congr (fun j _ => er i j),inside] at deg3
      by_cases test : i=0 ∨ i=1 <;> simp_all
    obtain ⟨m,obs⟩ := numbered_model G sat.prop F P Q join ip l r true fc er deg lc
    exact excluded m obs

#print axioms adjacent_sevens_eleven_degree_four_86

/-- A residual edge has endpoint neighbourhoods covering all but at most
one of the eight common nonneighbours of the roots. -/
theorem adjacent_sevens_eleven_dominating_pair_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=11 →
    ∃ x∈F,∃ y∈F,G.Adj x y ∧ 7≤((G.neighborFinset x∩F)∪(G.neighborFinset y∩F)).card := by
  intro F size
  obtain ⟨x,xf,deg⟩ := adjacent_sevens_eleven_degree_four_86 G sat order mass cap uv du dv size
  have fc : F.card=8 := (residual_edge_frame G sat.prop order cap uv du dv).1
  obtain ⟨y,yf,xy,cover⟩ := ElevenPartition.near G sat.prop F fc size xf deg
  exact ⟨x,xf,y,yf,xy,cover⟩

#print axioms adjacent_sevens_eleven_dominating_pair_86
end ElevenCubic
end Erdos23AdjacentNine
