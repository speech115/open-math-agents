import FourPathEnds15
import SixRowBound15

/-! Five common singleton neighbours of the path endpoints would give
five maximal independent rows on the other six singleton vertices.
The required edge and row total is 21, above their budget. -/
open SimpleGraph Finset
open scoped Classical
namespace Erdos23AdjacentNine.FiveCommonPath15
open RepeatedLayout15 (Layout repeated fibre)
open FourShapeTable15 (Label shape)
open FiveTotals16 (edgesOn)
open private N S symN from Deficit85
open private same_adj from FourCycleExcluded15
open private mask Independent neighbor_independent independent_zero volume_union volume_peel
  FiveHighParts.induced_volume from AdjacentNine
open private common_of_nonedge from ThreeSevens85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)
private abbrev link := FourShapeTable15.edge (shape 2)

/-- In the path profile, the end neighbourhoods cannot have five common
vertices. The bound of four holds also when an endpoint is the double. -/
theorem at_most_four_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (bad : ¬∃ col : V → Bool,lossOn G univ col≤34) (M : Layout G 2) :
    ((G.neighborFinset (M.r 0))∩(G.neighborFinset (M.r 3))).card≤4 := by
  classical
  let A := fun i => N G (M.r i)
  let P := repeated G
  let B := Pᶜ
  let F := fibre G M.r
  let X := A 0∩A 3
  let D := B\X
  change X.card≤4
  obtain ⟨_,rb,xr,_,mx,triples⟩ := FourPathEnds15.end_bounds_85 G sat.prop order mass cap bad M
  change X.card≤5 at mx
  change (F 0).card=3 → (F 3).card=3 → X.card≤4 at triples
  by_contra! large
  have xc : X.card=5 := by omega
  have xb : X⊆B := fun x xm => rb (xr xm)
  have bc : B.card=11 := M.singles
  have dc : D.card=6 := by rw [show D=B\X from rfl,card_sdiff_of_subset xb,bc,xc]
  have bx : D∪X=B := sdiff_union_of_subset xb
  have pc : P.card=11 := by have h := card_compl_add_card P; change B.card+P.card=Fintype.card V at h; omega
  obtain ⟨d,pair,rest⟩ := M.pair
  change (F d).card=2 at pair
  change ∀ i,i≠d → (F i).card=3 at rest
  have endDouble : d=0 ∨ d=3 := by
    by_contra! n
    exact (by omega : ¬X.card≤4) (triples (rest 0 n.1.symm) (rest 3 n.2.symm))
  have m1 : (F 1).card=3 := rest 1 (by rcases endDouble with rfl|rfl <;> decide)
  have m2 : (F 2).card=3 := rest 2 (by rcases endDouble with rfl|rfl <;> decide)
  have ends : (F 0).card+(F 3).card=5 := by
    rcases endDouble with rfl|rfl
    · rw [pair,rest 3 (by decide)]
    · rw [pair,rest 0 (by decide)]
  have dis {i j : Label} (ne : i≠j) : Disjoint (F i) (F j) := Finset.disjoint_left.mpr fun _ u v =>
    ne (M.injective ((mem_filter.mp u).2.symm.trans (mem_filter.mp v).2))
  have family : univ.biUnion F=P := by
    ext x; constructor
    · intro m; obtain ⟨_,_,h⟩ := mem_biUnion.mp m; exact (mem_filter.mp h).1
    · intro xp
      obtain ⟨i,eq⟩ := M.cover x xp
      exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨xp,eq⟩⟩
  have member {x i} (xm : x∈F i) (j) : x∈A j ↔ link i j=true :=
    ⟨fun h => (M.adj _ _).mp ((same_adj G (mem_filter.mp xm).2 rfl).mp ((G.mem_neighborFinset _ _).mp h).symm),
     fun h => (G.mem_neighborFinset _ _).mpr (((same_adj G (mem_filter.mp xm).2 rfl).mpr ((M.adj _ _).mpr h)).symm)⟩
  have degP (x) (xp : x∈P) : G.degree x=8 := by
    obtain ⟨i,eq⟩ := M.cover x xp
    exact (G.card_neighborFinset_eq_degree _).symm.trans ((congrArg card eq).trans ((G.card_neighborFinset_eq_degree _).trans (M.degree i)))
  have row (i) : mask G P (M.r i)=(univ.filter fun j => link j i=true).biUnion F := by
    ext x; constructor
    · intro xm
      obtain ⟨xa,xp⟩ := mem_inter.mp xm
      obtain ⟨j,_,xj⟩ := mem_biUnion.mp (family.symm ▸ xp)
      exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,(member xj i).mp xa⟩,xj⟩
    · intro h
      obtain ⟨j,jm,xj⟩ := mem_biUnion.mp h
      exact mem_inter.mpr ⟨(member xj i).mpr (mem_filter.mp jm).2,(mem_filter.mp xj).1⟩
  have vr (i) : (mask G P (M.r i)).card=∑ j : Label,if link j i then (F j).card else 0 := by
    rw [row,card_biUnion (fun _ _ _ _ ne => dis ne),sum_filter]
  have totP : (∑ x∈P,(mask G P x).card)=48 := by
    rw [show (∑ x∈P,(mask G P x).card)=(∑ x∈univ.biUnion F,(mask G P x).card) by rw [family]]
    rw [sum_biUnion (fun _ _ _ _ ne => dis ne)]
    have on (i : Label) : (∑ x∈F i,(mask G P x).card)=(F i).card*(mask G P (M.r i)).card := by
      rw [sum_congr rfl (fun x h => show (mask G P x).card=(mask G P (M.r i)).card from
        congrArg card (congrArg (fun s => s∩P) (mem_filter.mp h).2)),sum_const,Nat.nsmul_eq_mul]
    simp_rw [on,vr]
    have expand (f : Label → ℕ) : (∑ i,f i)=f 0+f 1+f 2+f 3 := by
      rw [show (univ : Finset Label)={0,1,2,3} by decide,
        sum_insert (by decide : (0:Label)∉({1,2,3} : Finset Label)),
        sum_insert (by decide : (1:Label)∉({2,3} : Finset Label)),
        sum_insert (by decide : (2:Label)∉({3} : Finset Label)),sum_singleton]
      omega
    simp only [expand]
    change (F 0).card*(0+(F 1).card+0+0) + (F 1).card*((F 0).card+0+(F 2).card+0) +
      (F 2).card*(0+(F 1).card+0+(F 3).card) + (F 3).card*(0+0+(F 2).card+0)=48
    rw [m1,m2]
    omega
  have vol (T : Finset V) : (∑ x∈T,(mask G T x).card)=2*edgesOn G T := FiveHighParts.induced_volume G T
  have bEdges : edgesOn G B=21 := by
    have eq := volume_peel G B P (show Disjoint B P from disjoint_compl_left)
    rw [show B∪P=univ from (union_comm _ _).trans (Finset.union_compl P),totP] at eq
    simp_rw [show ∀ x,(mask G univ x).card=G.degree x by intro x; simp [mask]] at eq
    rw [sum_congr (s₁:=P) rfl degP,sum_const,Nat.nsmul_eq_mul,pc,G.sum_degrees_eq_twice_card_edges,mass,vol] at eq
    omega
  let E := F 0∪F 3
  have ec : E.card=5 := (card_union_of_disjoint (dis (i:=0) (j:=3) (by decide))).trans ends
  have ep : E⊆P := union_subset (filter_subset _ _) (filter_subset _ _)
  have core {x} (xm : x∈X) : mask G P x=E := by
    ext v
    constructor
    · intro h
      obtain ⟨vx,vp⟩ := mem_inter.mp h
      obtain ⟨i,_,vi⟩ := mem_biUnion.mp (family.symm ▸ vp)
      have hit : x∈A i := ((mem_filter.mp vi).2 ▸ (symN G vx) : x∈N G (M.r i))
      fin_cases i
      · exact mem_union_left _ vi
      · exact (neighbor_independent G sat.prop x _ _ (symN G (mem_inter.mp xm).1) (symN G hit) ((M.adj 0 1).mpr rfl)).elim
      · exact (neighbor_independent G sat.prop x _ _ (symN G hit) (symN G (mem_inter.mp xm).2) ((M.adj 2 3).mpr rfl)).elim
      · exact mem_union_right _ vi
    · intro ve
      refine mem_inter.mpr ⟨?_,ep ve⟩
      rcases mem_union.mp ve with f0|f3
      · exact symN G ((mem_filter.mp f0).2.symm ▸ (mem_inter.mp xm).1 : x∈N G v)
      · exact symN G ((mem_filter.mp f3).2.symm ▸ (mem_inter.mp xm).2 : x∈N G v)
  have noEnd {y} (yd : y∈D) (v) (ve : v∈E) : ¬G.Adj y v := by
    have miss (i j : Label) (hit : X⊆A i) (ij : link j i=true) (three : (F j).card=3) : y∉A i := by
      have dj : Disjoint X (F j) := Finset.disjoint_left.mpr fun u um fm => mem_compl.mp (xb um) (mem_filter.mp fm).1
      have eq : X∪F j=A i := eq_of_subset_of_card_le (union_subset hit (fun _ fm => (member fm i).mpr ij))
        (by rw [card_union_of_disjoint dj,xc,three]; exact (G.card_neighborFinset_eq_degree _).le.trans (cap _))
      intro m
      rcases mem_union.mp (eq.symm ▸ m) with yx|yf
      · exact (mem_sdiff.mp yd).2 yx
      · exact mem_compl.mp (mem_sdiff.mp yd).1 (mem_filter.mp yf).1
    intro yv
    have h : y∈N G v := (G.mem_neighborFinset _ _).mpr yv.symm
    rcases mem_union.mp ve with f0|f3
    · exact miss 0 1 inter_subset_left rfl m1 ((mem_filter.mp f0).2 ▸ h : y∈N G (M.r 0))
    · exact miss 3 2 inter_subset_right rfl m2 ((mem_filter.mp f3).2 ▸ h : y∈N G (M.r 3))
  have xi : Independent G X := fun x xm y ym => neighbor_independent G sat.prop (M.r 0) x y (mem_inter.mp xm).1 (mem_inter.mp ym).1
  have split {x} (xm : x∈X) : N G x=E∪mask G D x := by
    ext v; constructor
    · intro vx
      by_cases vp : v∈P
      · exact mem_union_left _ (core xm ▸ (mem_inter.mpr ⟨vx,vp⟩ : v∈mask G P x))
      · have vy : v∉X := fun m => xi x xm v m ((G.mem_neighborFinset _ _).mp vx)
        exact mem_union_right _ (mem_inter.mpr ⟨vx,mem_sdiff.mpr ⟨mem_compl.mpr vp,vy⟩⟩)
    · intro m
      rcases mem_union.mp m with h|h
      · exact (mem_inter.mp ((core xm).symm ▸ h : v∈mask G P x)).1
      · exact (mem_inter.mp h).1
  have small (x) (xm : x∈X) : (mask G D x).card≤3 := by
    have sep : Disjoint E (mask G D x) := Finset.disjoint_left.mpr fun v ve vd =>
      mem_compl.mp (mem_sdiff.mp (mem_inter.mp vd).2).1 (ep ve)
    have h := congrArg card (split xm)
    rw [card_union_of_disjoint sep,ec,G.card_neighborFinset_eq_degree] at h
    have c := cap x; omega
  have maximal (x) (xm : x∈X) (y) (ym : y∈D\mask G D x) : ∃ z∈mask G D x,G.Adj y z := by
    have yd := (mem_sdiff.mp ym).1
    have no : ¬G.Adj x y := fun e => (mem_sdiff.mp ym).2 (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,yd⟩)
    obtain ⟨z,xz,yz⟩ := common_of_nonedge G sat (p:=x) (q:=y) (fun eq => (mem_sdiff.mp yd).2 (eq ▸ xm)) no
    have zN : z∈N G x := (G.mem_neighborFinset _ _).mpr xz
    exact ⟨z,(mem_union.mp (split xm ▸ zN)).resolve_left (fun h => noEnd yd _ h yz),yz⟩
  have inj : Set.InjOn (mask G D) X := by
    intro x xm y ym eq
    have sy : y∈S G := by simpa only [B,P,repeated,compl_compl] using xb ym
    exact (mem_filter.mp sy).2 x ((split xm).trans ((congrArg (fun s => E∪s) eq).trans (split ym).symm))
  have smallGraph := SixRowBound15.five_row_bound G sat.prop D X dc xc small maximal inj
  have sum := volume_union G D X (show Disjoint D X from sdiff_disjoint)
  rw [bx,independent_zero G X xi,vol,vol] at sum
  change 2*edgesOn G B=2*edgesOn G D+0+2*(∑ z∈X,(mask G D z).card) at sum
  omega

/-- In a four-class obstruction, the path endpoints have three or four
common neighbours. -/
theorem path_frontier_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (fun x => G.neighborFinset x)).card=15) (p : V) (dp : G.degree p=5)
    (bad : ¬∃ col : V → Bool,lossOn G univ col≤34)
    (four : ((repeated G).image (fun x => G.neighborFinset x)).card=4) :
    ∃ M : Layout G 2,
      let X := G.neighborFinset (M.r 0)∩G.neighborFinset (M.r 3)
      X.card=3 ∨ X.card=4 := by
  obtain ⟨M⟩ := FourForkExcluded15.path_only_85 G sat order mass cap types p dp bad four
  obtain ⟨_,_,_,lo,_,_⟩ := FourPathEnds15.end_bounds_85 G sat.prop order mass cap bad M
  have hi := at_most_four_85 G sat order mass cap bad M
  change 3≤(G.neighborFinset (M.r 0)∩G.neighborFinset (M.r 3)).card at lo
  exact ⟨M,by dsimp only; omega⟩

#print axioms at_most_four_85
#print axioms path_frontier_85
end Erdos23AdjacentNine.FiveCommonPath15
