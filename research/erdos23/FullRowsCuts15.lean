import FullRowsEven15
import SixEdgeFrontier15
import SixRepeatedCut15
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FullRowsCuts15
open FullRowsEven15 (Profile)
open ThreeSixTraces85 (Case cap)
open SixTraceLabels15 (Label Labels trace size weight)
open SixTraceBound15 (columns)
open RepeatedLayout15 (repeated)
open FiveTotals16 (edgesOn)
open private N S from Deficit85
open private mask volume_peel FiveHighParts.induced_volume from AdjacentNine
open private even_loss from Singleton85
open private relabel named agrees onto biclique cycle from SixEdgeFrontier15
variable {V : Type*} [Fintype V] {G : SimpleGraph V} (K : Case G) (P : Profile G)
include K P

private theorem common (M : Labels G) (b : Label)
    (rows : ∀ i,trace G M (M.rep i)=CommonLeavesShape15.row b i) : False := by
  classical
  let : Nonempty V := ⟨M.rep 0⟩
  obtain ⟨pos,allowed⟩ := CommonLeavesRows15.admissible_of_full_centre G M K.sat (cap K) b rows
  have total := ClassTraceColumns15.columns G M (PentagonTraceCodes15.digit b)
  simp only [fun i => P.full _ (M.near i),rows] at total
  obtain ⟨L,lm,eq⟩ := ActualTraceBag15.enumerate G M b _ _ P.nine total CommonLeavesShape15.sorted allowed
  have cert : CommonLeavesShape15.Group b [] 9 CommonLeavesShape15.alphabet
      (columns (CommonLeavesShape15.row b) (PentagonTraceCodes15.digit b)) := by
    rcases pos with rfl|rfl
    · exact CommonLeavesCentre15.certificate
    · exact CommonLeavesOpposite15.certificate
  have good : CommonLeavesShape15.Good b L := cert L lm
  have easy := CommonLeavesRows15.ordinary_of_rows G M K.sat b allowed L eq
  obtain ⟨C,bound⟩ := good.resolve_left (by simp [easy])
  have split (x) (xm : x∈S G) (y) (ym : y∈S G) (d : Disjoint (trace G M x) (trace G M y)) :
      PentagonTraceCodes15.code b (trace G M x) &&& PentagonTraceCodes15.code b (trace G M y)=0 :=
    (CommonLeavesShape15.disj b _ (allowed x xm) _ (allowed y ym)).mp (by simpa only [PentagonTraceCodes15.inverse] using d)
  obtain ⟨c,h⟩ := ActualTraceBag15.lift G M b _ K.sat.prop rows L eq split C
  exact K.bad ⟨c,h.trans bound⟩

private theorem pentagon (M : Labels G) (b : Label)
    (rows : ∀ i,trace G M (M.rep i)=PentagonTraceCodes15.row b i) : False := by
  have total := ClassTraceColumns15.columns G M (PentagonTraceCodes15.digit b)
  simp only [fun i => P.full _ (M.near i),rows] at total
  obtain ⟨c,h⟩ := TraceTableLift15.lift_table G M b _ _ 33 K.sat.prop P.nine rows total
    PentagonTraceCodes15.decreasing (PentagonTraceCodes15.valid_codes b)
    (fun n hn m hm => (PentagonTraceCodes15.disjoint_code b n hn m hm).mp) (PentagonLeafTable15.colour b)
  exact K.bad ⟨c,by omega⟩

private theorem hexagon (M : Labels G) (rows : ∀ i,trace G M (M.rep i)=SixCycleCertificate15.neighbours i) : False := by
  classical
  let r := SixCycleCertificate15.neighbours
  let w := SixCycleCertificate15.coefficients
  let p := SixCycleCertificate15.pick
  let s := SixCycleCertificate15.side
  have free (x) := FullCoreTrace15.quiet_trace G M K.sat.prop _ rows x
  have bound := sum_le_sum (s:=S G) (fun x _ => SixCycleCertificate15.row_bound (trace G M x) (free x))
  have total := ClassTraceColumns15.columns G M w
  simp only [fun i => P.full _ (M.near i),rows] at total
  change _=columns r w at total
  obtain ⟨z,v,t⟩ := SixCycleCertificate15.totals
  change columns r w=46 at t
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,P.nine,total,t] at bound
  have inner := SixTraceCount15.repeated_volume G M
  simp only [rows] at inner
  change 2*edgesOn G (repeated G)=SixTraceBound15.volume r at inner
  rw [show SixTraceBound15.volume r=56 from v] at inner
  let D := repeated G
  have count := card_compl_add_card (S G)
  change D.card+(S G).card=Fintype.card V at count
  rw [K.order,P.nine] at count
  have vol (T : Finset V) : (∑ x∈T,(mask G T x).card)=2*edgesOn G T := FiveHighParts.induced_volume G T
  have peel := volume_peel G (S G) D disjoint_compl_right
  rw [show S G∪D=univ from union_compl _,vol D,vol (S G)] at peel
  simp only [mask,inter_univ,G.card_neighborFinset_eq_degree,G.sum_degrees_eq_twice_card_edges,K.mass] at peel
  rw [sum_congr (s₁:=D) rfl (fun x xm => P.full x xm),sum_const,Nat.nsmul_eq_mul,show D.card=13 by omega] at peel
  change 2*edgesOn G D=56 at inner
  obtain ⟨c,h⟩ := SixTraceColour15.lift G M s p
  simp only [rows] at h
  change lossOn G univ c≤SixTraceBound15.coreLoss r s+2*edgesOn G (S G)+2*∑ x∈S G,SixTraceColour15.pay s (p (trace G M x)) (trace G M x) at h
  rw [show SixTraceBound15.coreLoss r s=0 from z] at h
  change (∑ x∈S G,SixTraceColour15.pay s (p (trace G M x)) (trace G M x))+46≤9*6 at bound
  exact K.bad ⟨c,by omega⟩

private theorem six_shapes (k : Fin 7) (g : Label → V) (near : ∀ i,g i∈repeated G)
    (cover : ∀ x∈repeated G,∃ i,N G x=N G (g i))
    (shape : ∀ i j,G.Adj (g i) (g j) ↔ named k i j=true) : False := by
  classical
  fin_cases k
  · obtain ⟨b,M,rows⟩ := FullRowsEven15.label_shape P g near cover _ shape
    exact common K P M b rows
  · obtain ⟨b,M,rows⟩ := FullRowsEven15.label_shape P g near cover _ shape
    obtain ⟨c,h⟩ := SeparateLeavesCut15.full_degrees_cut G M false b K.sat.prop P.nine (fun i => P.full _ (M.near i)) rows
    exact K.bad ⟨c,h.trans (by decide)⟩
  · have e (i j) : G.Adj (g i) (g j) ↔ IsolatedBiclique15.edge i j := (shape i j).trans decide_eq_true_iff
    have small := P.fibre _ (near 5)
    obtain ⟨c,h⟩ := IsolatedBiclique15.sixteen_edges G K.sat.prop (cap K) g cover e P.nine
      (P.full _ (near 5)) (by split at small <;> omega)
    exact K.bad ⟨c,by omega⟩
  · obtain ⟨b,M,rows⟩ := FullRowsEven15.label_shape P g near cover _ shape
    obtain ⟨c,h⟩ := SquarePathCut15.fifteen_edges G M b K.sat.prop P.nine (fun i => P.full _ (M.near i)) rows
    exact K.bad ⟨c,by omega⟩
  · obtain ⟨b,M,rows⟩ := FullRowsEven15.label_shape P g near cover _ shape
    obtain ⟨c,h⟩ := SeparateLeavesCut15.full_degrees_cut G M true b K.sat.prop P.nine (fun i => P.full _ (M.near i)) rows
    exact K.bad ⟨c,h.trans (by decide)⟩
  · obtain ⟨b,M,rows⟩ := FullRowsEven15.label_shape P g near cover _ shape
    exact pentagon K P M b rows
  · obtain ⟨a,ap,ar⟩ := mem_image.mp P.occurs
    obtain ⟨k,hk⟩ := cover a ap
    let f (i : Label) := g (k+i)
    have fc (x) (xp : x∈repeated G) : ∃ i,N G x=N G (f i) := by
      obtain ⟨i,h⟩ := cover x xp
      obtain ⟨j,hj⟩ := SixCycleCertificate15.covered k i
      exact ⟨j,by simpa only [f,hj] using h⟩
    have first : N G (f 0)=P.tripleRow := by simpa only [f,add_zero] using hk.symm.trans ar
    obtain ⟨M,rep⟩ := FullRowsEven15.label_fixed P f (fun i => near _) fc first
    apply hexagon K P M
    intro i; ext j; rw [SixTraceLabels15.seen,rep]
    simpa only [SixCycleCertificate15.neighbours,mem_filter,mem_univ,true_and] using
      ((shape (k+i) (k+j)).trans decide_eq_true_iff).trans (SixCycleCertificate15.rotate k i j)

private theorem four_shapes (k : Fin 4) (g : Label → V) (near : ∀ i,g i∈repeated G)
    (cover : ∀ x∈repeated G,∃ i,N G x=N G (g i))
    (shape : ∀ i j,G.Adj (g i) (g j) ↔ SevenEdgeProfiles15.edge k i j=true) : False := by
  obtain ⟨b,M,rows⟩ := FullRowsEven15.label_shape P g near cover _ shape
  have cert : Nonempty (SevenShapeCut15.Checked k) := by
    fin_cases k
    · exact PendantBiclique15.checked_shape
    · exact SevenWithLeaf15.checked_shape
    · exact DeletedMatching15.checked_shape
    · exact FiveCycleSeven15.checked_shape
  exact K.bad (SevenShapeCut15.cut_of_full_rows G cert.some M b K.sat.prop (cap K) P.nine
    (fun i => P.full _ (M.near i)) rows)

/-- All eleven triangle-free quotient shapes with six or seven edges give the cut. -/
theorem exclude (fifteen : (univ.image (N G)).card=15) : False := by
  classical
  obtain ⟨R,sub,cover,inj⟩ := SixQuotientCycle15.transversal G (repeated G)
  obtain ⟨rc,opts⟩ := FullRowsEven15.transversal_edges P K fifteen R cover inj
  have spans {f : Label ↪ V} (range : univ.map f=R) (u : Label → Label) (onto : ∀ i,∃ j,u j=i) :
      (∀ i,f (u i)∈repeated G) ∧ ∀ x∈repeated G,∃ i,N G x=N G (f (u i)) := by
    refine ⟨fun i => sub (range ▸ mem_map.mpr ⟨_,mem_univ _,rfl⟩),?_⟩
    intro x xp
    obtain ⟨v,vr,e⟩ := mem_image.mp (cover ▸ mem_image_of_mem (N G) xp : N G x∈R.image (N G))
    obtain ⟨t,_,rfl⟩ := mem_map.mp (range.symm ▸ vr : v∈univ.map f)
    obtain ⟨i,hi⟩ := onto t
    exact ⟨i,by rw [hi]; exact e.symm⟩
  rcases opts with six|seven
  · obtain ⟨k,f,range,shape⟩ := SixCoreOrbit16.classify G R rc six K.sat.prop
    obtain ⟨near,covers⟩ := spans range (relabel k) (onto k)
    exact six_shapes K P k _ near covers (fun i j => (shape _ _).trans (agrees k i j))
  · obtain ⟨k,f,range,shape⟩ := SevenClassify15.classify G R rc seven K.sat.prop
    obtain ⟨near,covers⟩ := spans range id (fun i => ⟨i,rfl⟩)
    exact four_shapes K P k _ near covers shape

omit K P in
theorem fifteen_types_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (degrees : ∀ x,G.degree x=6 ∨ G.degree x=8)
    (many : 15≤(univ.image (N G)).card) : ∃ c : V → Bool,lossOn G univ c≤34 := by
  by_contra bad
  let K : Case G := ⟨sat,order,mass,degrees,bad⟩
  have fifteen := (FifteenTwoTriples85.remaining_above_fourteen K many).1
  obtain ⟨P⟩ := FullRowsEven15.profile K fifteen
  exact exclude K P fifteen

#print axioms exclude
#print axioms fifteen_types_cut
end Erdos23AdjacentNine.FullRowsCuts15
