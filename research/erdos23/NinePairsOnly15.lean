import PairPosCut15
import NamedPairCore15
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.NinePairsOnly15
open FiveTotals16 (edgesOn)
open RepeatedLayout15 (repeated)
open private N S from Deficit85
open private full_repeat from FiveTripleClasses15
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Every ten-edge transversal in the fifteen-type stratum admits the required cut. -/
theorem ten_edge_cut_85 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (N G)).card=15) (p : V) (dp : G.degree p=5)
    (R : Finset V) (cover : R.image (N G)=(repeated G).image (N G)) (inj : Set.InjOn (N G) (↑R))
    (ten : edgesOn G R=10) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let P := repeated G
  let T := S G
  have ⟨seven,noTriples⟩ := SixRepeatedCut15.seven_doubletons G sat order mass cap types dp bad
  have many : 14≤(univ.image (N G)).card := by omega
  obtain ⟨sizes,big|small⟩ := SmallerProfiles85.remaining_profiles_85 G sat order mass cap many p dp bad
  case inr => have wrong : (univ.image (N G)).card=14 := small.1; omega
  have pc : P.card=14 := by
    have q := big.2.2.2.1; change P.card=((repeated G).image (N G)).card+7 at q; omega
  have tc : T.card=8 := by
    have q := card_compl_add_card T; change P.card+T.card=Fintype.card V at q; omega
  have pairs (Y) (hy : Y∈P.image (N G)) : (P.filter fun v => N G v=Y).card=2 := by
    apply (sizes Y hy).resolve_right; intro t
    exact notMem_empty Y (card_eq_zero.mp noTriples ▸ (mem_filter.mpr ⟨hy,t⟩ : Y∈TripleProfileFrontier85.tripleTypes G))
  have sub (x : V) (hx : x∈R) : x∈P := by
    obtain ⟨z,zp,eq⟩ := mem_image.mp (cover ▸ mem_image_of_mem (N G) hx : N G x∈P.image (N G))
    apply mem_compl.mpr; intro sx
    exact (mem_compl.mp zp) (((mem_filter.mp sx).2 z eq).symm ▸ sx)
  let H := G.induce (R : Set V)
  have rc : Fintype.card R=7 := (Fintype.card_coe R).trans
    (SixRepeatedCut15.fifteen_frontier G sat order mass cap types dp bad R cover inj).1
  obtain ⟨u,shape⟩ := NamedPairCore15.label H rc (TenPairCut15.ten_shape G sat order mass cap types dp bad R cover inj ten)
  let f (i : PairWords15.Lab) := (u i).val
  have near (i) : f i∈P := sub _ (u i).property
  have found (x) (hx : x∈P) : ∃ i,N G x=N G (f i) := by
    obtain ⟨z,zr,eq⟩ := mem_image.mp (cover ▸ mem_image_of_mem (N G) hx : N G x∈R.image (N G))
    exact ⟨u.symm ⟨z,zr⟩,by simpa only [f,u.apply_symm_apply] using eq.symm⟩
  let lab (x : V) := if hx : x∈P then (found x hx).choose else 0
  have row (x) (hx : x∈P) : N G x=N G (f (lab x)) := by
    simpa only [lab,dif_pos hx] using (found x hx).choose_spec
  have fi : Function.Injective (fun i => N G (f i)) := fun i j eq =>
    u.injective (Subtype.ext (inj (u i).property (u j).property eq))
  have fibres (i) : P.filter (fun x => lab x=i)=P.filter (fun x => N G x=N G (f i)) := by
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨hx,eq⟩; exact ⟨hx,(row x hx).trans (congrArg (fun j => N G (f j)) eq)⟩
    · rintro ⟨hx,eq⟩; exact ⟨hx,fi ((row x hx).symm.trans eq)⟩
  let M : PairModel15.Model G := ⟨f,lab,row,fun i => (congrArg card (fibres i)).trans
    (pairs _ (mem_image_of_mem _ (near i))),fun i => full_repeat G sat order mass cap many p dp bad _ (near i),
    shape,tc⟩
  exact bad (PairPosCut15.model_cut G M sat.prop)

/-- A counterexample in this stratum has nine edges in each induced block. -/
theorem exactly_nine {p : V} (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (N G)).card=15) (dp : G.degree p=5)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    (R : Finset V) (cover : R.image (N G)=(repeated G).image (N G)) (inj : Set.InjOn (N G) (↑R)) :
    R.card=7 ∧ edgesOn G R=9 ∧ edgesOn G (S G)=9 := by
  obtain ⟨seven,small|large⟩ := SixRepeatedCut15.fifteen_frontier G sat order mass cap types dp bad R cover inj
  · exact ⟨seven,small⟩
  · exact (bad (ten_edge_cut_85 G sat order mass cap types p dp R cover inj large.1)).elim

#print axioms ten_edge_cut_85
#print axioms exactly_nine
end Erdos23AdjacentNine.NinePairsOnly15
