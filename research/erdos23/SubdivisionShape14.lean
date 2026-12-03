import EightPairGeometry14
import SubdivisionPalette14

/-! Label the four-cycle and distinguish whether the two neighbours of the triple see the same side. -/
open SimpleGraph Finset
open scoped Classical
namespace Erdos23AdjacentNine.SubdivisionShape14
open SingleTripleFrame14 (Lab Frame weight)
open FiveTotals16 (edgesOn)
open RepeatedLayout15 (repeated)
open TwinRegion85 (twins)
open private mask neighbor_independent from AdjacentNine
open private N from Deficit85
variable {V : Type*} [Fintype V] (G : SimpleGraph V) {p : V} (K : OneTriple14.Case G p)

def parallelRows : Lab → ℕ := ![48,48,112,112,15,15,12]
def edgeChoice (parallel : Bool) (i j : Lab) :=
  if parallel then (parallelRows i).testBit j.val else SubdivisionPalette14.edge i j

set_option maxHeartbeats 2500000 in
include K in
theorem labelled {a} (ar : a∈repeated G) (ta : (twins G a).card=3) (R : Finset V)
    (sub : R⊆repeated G\twins G a) (cover : R.image (N G)=(repeated G\twins G a).image (N G))
    (inj : Set.InjOn (N G) (↑R)) (two : (mask G R a).card=2) (eight : edgesOn G R=8) :
    ∃ f : Lab → V,Nonempty (Frame G f) ∧ ∃ parallel,∀ i j,G.Adj (f i) (f j) ↔ edgeChoice parallel i j=true := by
  classical
  let A := mask G R a
  let B := repeated G\twins G a
  let C := R\A
  obtain ⟨b,c,ab,_,eb,fc,ei,fi,cross,alt⟩ := EightPairGeometry14.square G K ar ta R cover inj two eight
  let E := mask G C b
  let F := C\E
  change A={b,c} at ab
  change E.card=2 at eb
  change F.card=2 at fc
  obtain ⟨w,z,_,wz⟩ := card_eq_two.mp eb
  obtain ⟨u,v,_,uv⟩ := card_eq_two.mp fc
  have hw : w∈E := wz ▸ mem_insert_self w {z}
  have hz : z∈E := wz ▸ mem_insert_of_mem (mem_singleton_self z)
  have hu : u∈F := uv ▸ mem_insert_self u {v}
  have hv : v∈F := uv ▸ mem_insert_of_mem (mem_singleton_self v)
  have hb : b∈A := ab ▸ mem_insert_self b {c}
  have hc : c∈A := ab ▸ mem_insert_of_mem (mem_singleton_self c)
  have coverC : F∪E=C := sdiff_union_of_subset (show E⊆C from inter_subset_right)
  have coverR : C∪A=R := sdiff_union_of_subset (show A⊆R from inter_subset_right)
  have R6 : R={u,v,b,c,w,z} := by
    rw [←coverR,←coverC,uv,wz,ab]
    ext x; simp only [mem_insert,mem_singleton,mem_union]; tauto
  let f : Lab → V := ![u,v,b,c,w,z,a]
  have image : univ.image f=insert a R := by
    rw [show (univ : Finset Lab)={0,1,2,3,4,5,6} by decide,R6]
    ext x
    simp only [image_insert,image_singleton,mem_insert,mem_singleton]
    change (x=u ∨ x=v ∨ x=b ∨ x=c ∨ x=w ∨ x=z ∨ x=a) ↔ (x=a ∨ x=u ∨ x=v ∨ x=b ∨ x=c ∨ x=w ∨ x=z)
    tauto
  have coverAll : univ.image (fun i => N G (f i))=(repeated G).image (N G) := by
    rw [←show (univ.image f).image (N G)=univ.image (fun i => N G (f i)) from image_image,image,image_insert,cover]
    ext v; constructor
    · intro m
      rcases mem_insert.mp m with eq|y
      · exact eq ▸ mem_image_of_mem _ ar
      · obtain ⟨x,xm,rfl⟩ := mem_image.mp y; exact mem_image_of_mem _ (mem_sdiff.mp xm).1
    · intro m; obtain ⟨x,xm,rfl⟩ := mem_image.mp m
      by_cases eq : N G x=N G a
      · exact mem_insert.mpr (.inl eq)
      · exact mem_insert_of_mem (mem_image_of_mem _ (mem_sdiff.mpr ⟨xm,fun h => eq (mem_filter.mp h).2⟩))
  have inR (i : Lab) (ne : i≠6) : f i∈R := by
    rw [R6]; fin_cases i <;> first | exact False.elim (ne rfl) | simp [f]
  have actual (i : Lab) : f i∈repeated G := by
    by_cases eq : i=6
    · subst i; exact ar
    · exact (mem_sdiff.mp (sub (inR i eq))).1
  have sizes (i : Lab) : (twins G (f i)).card=weight i := by
    by_cases eq : i=6
    · subst i; exact ta
    have m := sub (inR i eq)
    have off : N G (f i)≠N G a := fun e => (mem_sdiff.mp m).2 (mem_filter.mpr ⟨mem_univ _,e⟩)
    have same : B.filter (fun x => N G x=N G (f i))=twins G (f i) := by
      ext x; constructor
      · intro h; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
      · intro h
        have e := (mem_filter.mp h).2
        have rep := (mem_filter.mp (FiveTripleClasses15.repeated_fibre G (actual i) ▸ h)).1
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨rep,fun t => off (e.symm.trans (mem_filter.mp t).2)⟩,e⟩
    have n := OneTriple14.remaining_doubles G K ar ta _ (mem_image_of_mem (N G) m)
    change (B.filter _).card=2 at n
    rw [same] at n
    simpa only [weight,if_neg eq] using n
  obtain ⟨parallel,ct⟩ : ∃ t : Bool,mask G C c=(if t then E else F) := by
    rcases alt with h|h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  refine ⟨f,SingleTripleFrame14.exists_frame G f K coverAll actual sizes,parallel,?_⟩
  have fromA {x} (xm : x∈A) : G.Adj a x := (G.mem_neighborFinset _ _).mp (mem_inter.mp xm).1
  have bc : ¬G.Adj b c := neighbor_independent G K.sat.prop a b c (mem_inter.mp hb).1 (mem_inter.mp hc).1
  have fromE {x} (xm : x∈E) : G.Adj b x := (G.mem_neighborFinset _ _).mp (mem_inter.mp xm).1
  have fromF {x} (xm : x∈F) : ¬G.Adj b x := fun e =>
    (mem_sdiff.mp xm).2 (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,(mem_sdiff.mp xm).1⟩)
  have outside {x} (xm : x∈C) : ¬G.Adj a x := fun e =>
    (mem_sdiff.mp xm).2 (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,(mem_sdiff.mp xm).1⟩)
  have cm {x} (xm : x∈C) : G.Adj c x ↔ x∈(if parallel then E else F) := by
    rw [←ct]
    exact ⟨fun h => mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h,xm⟩,fun h => (G.mem_neighborFinset _ _).mp (mem_inter.mp h).1⟩
  have cE {x} (xm : x∈E) : G.Adj c x ↔ parallel=true := by
    rw [cm (mem_inter.mp xm).2]
    cases parallel <;> simp [F,xm]
  have cF {x} (xm : x∈F) : G.Adj c x ↔ parallel=false := by
    rw [cm (mem_sdiff.mp xm).1]
    cases parallel <;> simp [xm,(mem_sdiff.mp xm).2]
  have symmNo {x y : V} (h : ¬G.Adj x y) : ¬G.Adj y x := fun e => h e.symm
  have entry (i j : Lab) : if edgeChoice parallel i j then G.Adj (f i) (f j) else ¬G.Adj (f i) (f j) := by
    cases pp : parallel <;> fin_cases i <;> fin_cases j
    · exact G.irrefl
    · exact fi _ hu _ hv
    · exact symmNo (fromF hu)
    · exact ((cF hu).mpr pp).symm
    · exact (cross _ hw _ hu).symm
    · exact (cross _ hz _ hu).symm
    · exact symmNo (outside (mem_sdiff.mp hu).1)
    · exact symmNo (fi _ hu _ hv)
    · exact G.irrefl
    · exact symmNo (fromF hv)
    · exact ((cF hv).mpr pp).symm
    · exact (cross _ hw _ hv).symm
    · exact (cross _ hz _ hv).symm
    · exact symmNo (outside (mem_sdiff.mp hv).1)
    · exact fromF hu
    · exact fromF hv
    · exact G.irrefl
    · exact bc
    · exact fromE hw
    · exact fromE hz
    · exact (fromA hb).symm
    · exact (cF hu).mpr pp
    · exact (cF hv).mpr pp
    · exact symmNo (bc)
    · exact G.irrefl
    · exact (fun h => Bool.noConfusion (pp.symm.trans ((cE hw).mp h)))
    · exact (fun h => Bool.noConfusion (pp.symm.trans ((cE hz).mp h)))
    · exact (fromA hc).symm
    · exact cross _ hw _ hu
    · exact cross _ hw _ hv
    · exact (fromE hw).symm
    · exact symmNo ((fun h => Bool.noConfusion (pp.symm.trans ((cE hw).mp h))))
    · exact G.irrefl
    · exact ei _ hw _ hz
    · exact symmNo (outside (mem_inter.mp hw).2)
    · exact cross _ hz _ hu
    · exact cross _ hz _ hv
    · exact (fromE hz).symm
    · exact symmNo ((fun h => Bool.noConfusion (pp.symm.trans ((cE hz).mp h))))
    · exact symmNo (ei _ hw _ hz)
    · exact G.irrefl
    · exact symmNo (outside (mem_inter.mp hz).2)
    · exact outside (mem_sdiff.mp hu).1
    · exact outside (mem_sdiff.mp hv).1
    · exact fromA hb
    · exact fromA hc
    · exact outside (mem_inter.mp hw).2
    · exact outside (mem_inter.mp hz).2
    · exact G.irrefl
    · exact G.irrefl
    · exact fi _ hu _ hv
    · exact symmNo (fromF hu)
    · exact symmNo ((fun h => Bool.noConfusion (pp.symm.trans ((cF hu).mp h))))
    · exact (cross _ hw _ hu).symm
    · exact (cross _ hz _ hu).symm
    · exact symmNo (outside (mem_sdiff.mp hu).1)
    · exact symmNo (fi _ hu _ hv)
    · exact G.irrefl
    · exact symmNo (fromF hv)
    · exact symmNo ((fun h => Bool.noConfusion (pp.symm.trans ((cF hv).mp h))))
    · exact (cross _ hw _ hv).symm
    · exact (cross _ hz _ hv).symm
    · exact symmNo (outside (mem_sdiff.mp hv).1)
    · exact fromF hu
    · exact fromF hv
    · exact G.irrefl
    · exact bc
    · exact fromE hw
    · exact fromE hz
    · exact (fromA hb).symm
    · exact (fun h => Bool.noConfusion (pp.symm.trans ((cF hu).mp h)))
    · exact (fun h => Bool.noConfusion (pp.symm.trans ((cF hv).mp h)))
    · exact symmNo (bc)
    · exact G.irrefl
    · exact (cE hw).mpr pp
    · exact (cE hz).mpr pp
    · exact (fromA hc).symm
    · exact cross _ hw _ hu
    · exact cross _ hw _ hv
    · exact (fromE hw).symm
    · exact ((cE hw).mpr pp).symm
    · exact G.irrefl
    · exact ei _ hw _ hz
    · exact symmNo (outside (mem_inter.mp hw).2)
    · exact cross _ hz _ hu
    · exact cross _ hz _ hv
    · exact (fromE hz).symm
    · exact ((cE hz).mpr pp).symm
    · exact symmNo (ei _ hw _ hz)
    · exact G.irrefl
    · exact symmNo (outside (mem_inter.mp hz).2)
    · exact outside (mem_sdiff.mp hu).1
    · exact outside (mem_sdiff.mp hv).1
    · exact fromA hb
    · exact fromA hc
    · exact outside (mem_inter.mp hw).2
    · exact outside (mem_inter.mp hz).2
    · exact G.irrefl
  intro i j
  have e := entry i j
  cases h : edgeChoice parallel i j <;> simp [h] at e ⊢ <;> exact e

#print axioms labelled
end Erdos23AdjacentNine.SubdivisionShape14
