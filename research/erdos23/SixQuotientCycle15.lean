import SixQuotientEdges15
import Mathlib.Combinatorics.SimpleGraph.Acyclic
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.SixQuotientCycle15
open SixClasses15
open RepeatedLayout15 (repeated)
open private N from Deficit85
open private same_adj from FourCycleExcluded15
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Representatives exist for any finite set of neighbourhoods. -/
theorem transversal (P : Finset V) :
    ∃ R⊆P,R.image (N G)=P.image (N G) ∧ Set.InjOn (N G) (↑R) := by
  classical
  let J := P.image (N G)
  let r (Y : ↥J) := (mem_image.mp Y.property).choose
  have h (Y : ↥J) : r Y∈P ∧ N G (r Y)=Y.val := (mem_image.mp Y.property).choose_spec
  let R := (univ : Finset (↥J)).image r
  refine ⟨R,?_,?_,?_⟩
  · intro x xm; obtain ⟨Y,_,rfl⟩ := mem_image.mp xm; exact (h Y).1
  · ext X; constructor
    · intro xm; obtain ⟨x,xr,rfl⟩ := mem_image.mp xm
      obtain ⟨Y,_,rfl⟩ := mem_image.mp xr; exact mem_image_of_mem _ (h Y).1
    · intro xm
      let y : ↥J := ⟨X,xm⟩
      exact mem_image.mpr ⟨r y,mem_image_of_mem _ (mem_univ y),(h y).2⟩
  · intro x xm z zm eq
    obtain ⟨X,_,rfl⟩ := mem_image.mp (show x∈R from xm)
    obtain ⟨Z,_,rfl⟩ := mem_image.mp (show z∈R from zm)
    exact congrArg r (Subtype.ext ((h X).2.symm.trans (eq.trans (h Z).2)))

variable {p : V} (K : Case G p)
include K

theorem connected (R : Finset V) (sub : R⊆repeated G)
    (cover : R.image (N G)=(repeated G).image (N G)) (inj : Set.InjOn (N G) (↑R)) :
    (G.induce (R : Set V)).Connected := by
  classical
  let P := repeated G
  have lift (x : (P : Set V)) : ∃ r : (R : Set V),N G r.val=N G x.val := by
    obtain ⟨r,rm,hr⟩ := mem_image.mp (cover ▸ mem_image_of_mem (N G) x.property : N G x.val∈R.image (N G))
    exact ⟨⟨r,rm⟩,hr⟩
  let f : SixClassDistances15.core G →g G.induce (R : Set V) :=
    { toFun := fun x => (lift x).choose
      map_rel' := fun {x y} h => (same_adj G (lift x).choose_spec (lift y).choose_spec).mpr h }
  apply Connected.map f _ (SixClassDistances15.connected G K)
  intro r
  let x : (P : Set V) := ⟨r.val,sub r.property⟩
  exact ⟨x,Subtype.ext (inj (f x).property r.property (lift x).choose_spec)⟩

theorem cycle (R : Finset V) (sub : R⊆repeated G)
    (cover : R.image (N G)=(repeated G).image (N G)) (inj : Set.InjOn (N G) (↑R)) :
    ¬(G.induce (R : Set V)).IsAcyclic := by
  intro ac
  have tree : (G.induce (R : Set V)).IsTree := ⟨connected G K R sub cover inj,ac⟩
  have e := tree.card_edgeFinset
  obtain ⟨rc,lo,_⟩ := SixQuotientEdges15.edge_range G K R sub cover inj
  have n : Fintype.card (R : Set V)=6 := (Fintype.card_coe _).trans rc
  change 6≤(G.induce (R : Set V)).edgeFinset.card at lo
  rw [n] at e; omega

omit K in
/-- If even one transversal of the six repeated types induces a forest,
the target colouring exists on the original graph. -/
theorem forest_cut_85 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (N G)).card=15) (p : V) (dp : G.degree p=5)
    (six : ((repeated G).image (N G)).card=6)
    (R : Finset V) (sub : R⊆repeated G) (cover : R.image (N G)=(repeated G).image (N G))
    (inj : Set.InjOn (N G) (↑R)) (ac : (G.induce (R : Set V)).IsAcyclic) :
    ∃ col : V → Bool,lossOn G univ col≤34 := by
  by_contra bad
  let H : Case G p := ⟨sat,order,mass,cap,types,dp,six,bad⟩
  exact cycle G H R sub cover inj ac

#print axioms transversal
#print axioms connected
#print axioms cycle
#print axioms forest_cut_85
end Erdos23AdjacentNine.SixQuotientCycle15
