import TriangleSplit15
import FullCoreTrace15
open Finset
namespace Erdos23AdjacentNine.SevenEdgeProfiles15
open SixTraceLabels15 SixTraceBound15
open PentagonTraceCodes15 (Palette swap code decode digit)

/-- The four candidate adjacency matrices, in physical labels, stored by row bits. -/
def masks : Fin 4 → Label → ℕ :=
  ![![30,33,33,33,1,14],![14,49,49,1,6,6],![14,49,17,33,6,10],![14,17,17,33,38,24]]
def edge (k : Fin 4) (i j : Label) := (masks k i).testBit j.val
def row (k : Fin 4) (b i : Label) : Trace := univ.filter fun j => edge k (swap b i) (swap b j)
def alphabet : Fin 4 → List ℕ :=
  ![[1114112,1048577,1048576,69904,69888,69648,69632,65808,65792,65552,65536,4368,4352,4112,4096,272,256,16,1,0],[1118208,1114113,1114112,1052672,1048577,1048576,69632,65537,65536,4368,4352,4112,4096,272,256,16,1,0],[1114113,1114112,1048832,1048577,1048576,69632,65537,65536,4368,4352,4112,4096,272,256,16,1,0],[1048848,1048832,1048592,1048577,1048576,69632,65537,65536,4368,4352,4112,4096,272,256,16,1,0]]

def Possible (k : Fin 4) (b : Label) := ∀ i,weight size (row k b i)≤8
instance (k b) : Decidable (Possible k b) := by unfold Possible; infer_instance

theorem sorted : ∀ k,(alphabet k).Pairwise (·≥·) := by decide +kernel
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
theorem valid (k : Fin 4) (b : Label) : ∀ t,quiet (row k b) t → code b t∈alphabet k := by
  fin_cases k <;> fin_cases b <;> decide +kernel
theorem disj (k : Fin 4) (b : Label) : ∀ n∈alphabet k,∀ m∈alphabet k,
    Disjoint (decode b n) (decode b m) → n &&& m=0 := by
  fin_cases k <;> fin_cases b <;> decide +kernel

/-- The short exception list receives individual triangle certificates. -/
def Good (k : Fin 4) (b : Label) (X : List (List ℕ)) (L : List ℕ) :=
  L∈X ∨ ∃ C,TraceTableLift15.tableCost (row k b) b L C≤35

def Group (k : Fin 4) (b : Label) (X : List (List ℕ)) (pre : List ℕ) (n : ℕ) (A : List ℕ) (s : ℕ) :=
  ∀ L∈TraceBags15.bags n A s,Good k b X (pre++L)

def verify (k : Fin 4) (b : Label) (X : List (List ℕ)) (pre : List ℕ) : List (List ℕ) → List Palette → Bool
  | [],cs => cs.isEmpty
  | _::_,[] => false
  | l::ls,c::cs =>
      (decide (pre++l∈X) || decide (TraceTableLift15.tableCost (row k b) b (pre++l) c≤35)) &&
        verify k b X pre ls cs

private theorem verified {k b X pre ls cs} (h : verify k b X pre ls cs=true) :
    ∀ l∈ls,Good k b X (pre++l) := by
  induction ls generalizing cs with
  | nil => simp
  | cons x xs ih =>
    cases cs with
    | nil => simp [verify] at h
    | cons c cs =>
      simp only [verify,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
      intro l m; rcases List.mem_cons.mp m with rfl|m
      · exact h.1.imp_right fun z => ⟨c,z⟩
      · exact ih h.2 l m

theorem closeGroup {k b X pre n A s} (cs : List Palette)
    (h : verify k b X pre (TraceBags15.bags n A s) cs=true) : Group k b X pre n A s := verified h

theorem fork {k b X pre n a tail s} (skip : Group k b X pre (n+1) tail s)
    (take : Group k b X (pre++[a]) n (a::tail) (s-a)) : Group k b X pre (n+1) (a::tail) s := by
  intro L m; rw [TraceBags15.bags_cons] at m
  split at m
  · simp at m
  · rcases List.mem_append.mp m with z|z
    · exact skip L z
    · split at z
      · obtain ⟨l,lm,rfl⟩ := List.mem_map.mp z
        simpa only [List.append_assoc,List.singleton_append] using take l lm
      · simp at z

#print axioms valid
end Erdos23AdjacentNine.SevenEdgeProfiles15
