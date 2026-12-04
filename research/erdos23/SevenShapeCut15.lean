import SevenEdgeProfiles15
import CoveredShape15
import ClassTraceColumns15
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SevenShapeCut15
open SixTraceLabels15 SixTraceBound15 SixClasses15 SevenEdgeProfiles15
open PentagonTraceCodes15 (digit code inverse)
open RepeatedLayout15 (repeated)
open private N S from Deficit85
open private even_loss from Singleton85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

structure Checked (k : Fin 4) where
  exceptions : Label → List (List ℕ)
  profiles : ∀ b,Possible k b → Group k b (exceptions b) [] 9 (alphabet k) (columns (row k b) (digit b))
  exceptional : ∀ b,∀ L∈exceptions b,∃ g,TriangleSplit15.Starts b L g ∧ TriangleSplit15.Certified (row k b) b L g

/-- A seven-edge trace certificate needs only the singleton count, the
triangle condition and the degrees of the six representatives. -/
theorem cut_of_full_rows {k : Fin 4} (checked : Checked k) (M : Labels G) (b : Label)
    (tri : G.CliqueFree 3) (cap : ∀ x,G.degree x≤8) (nine : (S G).card=9)
    (full : ∀ i,G.degree (M.rep i)=8) (rows : ∀ i,trace G M (M.rep i)=row k b i) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  have possible : Possible k b := by
    intro i; rw [←rows i]; exact FullCoreTrace15.row_bound G M cap i
  have validCode (x) : code b (trace G M x)∈alphabet k :=
    valid k b _ (FullCoreTrace15.quiet_trace G M tri _ rows x)
  have total := ClassTraceColumns15.columns G M (digit b)
  simp only [full,rows] at total
  obtain ⟨L,lm,bag⟩ := ActualTraceBag15.enumerate G M b (row k b) (alphabet k)
    nine total (sorted k) (fun x _ => validCode x)
  have h : Good k b (checked.exceptions b) L := checked.profiles b possible L lm
  rcases h with exception|⟨C,bound⟩
  · obtain ⟨mask,root,cert⟩ := checked.exceptional b L exception
    exact TriangleSplit15.apply_to_bag G M b _ L rows tri nine bag mask root cert
  · have split (x) (_ : x∈S G) (y) (_ : y∈S G) (d : Disjoint (trace G M x) (trace G M y)) :
        code b (trace G M x) &&& code b (trace G M y)=0 := by
      apply disj k b _ (validCode x) _ (validCode y)
      simpa only [inverse] using d
    obtain ⟨c,ch⟩ := ActualTraceBag15.lift G M b _ tri rows L bag split C
    obtain ⟨m,hm⟩ := even_loss G c
    exact ⟨c,by omega⟩

theorem shape_cut_85 {k : Fin 4} (checked : Checked k)
    (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (N G)).card=15) (p : V) (dp : G.degree p=5)
    (six : ((repeated G).image (N G)).card=6) (g : Label → V)
    (near : ∀ i,g i∈repeated G) (cover : ∀ x∈repeated G,∃ i,N G x=N G (g i))
    (shape : ∀ i j,G.Adj (g i) (g j) ↔ SevenEdgeProfiles15.edge k i j=true) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let K : Case G p := ⟨sat,order,mass,cap,types,dp,six,bad⟩
  obtain ⟨b,M,rows⟩ := CoveredShape15.label_shape G K g near cover _ shape
  change ∀ i,trace G M (M.rep i)=row k b i at rows
  exact bad (cut_of_full_rows G checked M b sat.prop cap (counts G K).2.1
    (fun i => repeated_full G K (M.near i)) rows)

#print axioms cut_of_full_rows
#print axioms shape_cut_85
end Erdos23AdjacentNine.SevenShapeCut15
