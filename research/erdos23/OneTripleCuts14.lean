import SevenVertexCut14

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.OneTripleCuts14
open OneTriple14
open RepeatedLayout15 (repeated)
open TwinRegion85 (twins)
open FiveTotals16 (edgesOn)
open private N S from Deficit85
open private mask Independent from AdjacentNine
open private same_adj from FourCycleExcluded15
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- If the seven singletons span at least nine edges and the repeated
vertices split into two independent colour classes, flip an eight-edge
singleton cut to obtain the required cut of the whole graph. -/
theorem dense_bipartite_cut_85 {p : V} (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (many : 14≤(univ.image (N G)).card) (dp : G.degree p=5) (dense : 9≤edgesOn G (S G))
    (col : V → Bool) (proper : ∀ x∈repeated G,∀ y∈repeated G,G.Adj x y → col x≠col y) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let K : Case G p := ⟨sat,order,mass,cap,many,dp,bad⟩
  let P := repeated G
  let A := P.filter (fun x => col x=true)
  let B := P.filter (fun x => col x=false)
  have dis : Disjoint A B := Finset.disjoint_left.mpr (fun _ ha hb => Bool.noConfusion ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2))
  have cov : A∪B=P := by ext x; simp only [A,B,mem_union,mem_filter]; cases col x <;> simp
  have ind (t : Bool) : Independent G (P.filter fun x => col x=t) := fun x hx y hy xy =>
    proper x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 xy ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have pc : P.card=15 := (counts G K).1
  have seven := (counts G K).2.1
  obtain ⟨T,sub,eight⟩ := SevenVertexCut14.eight_crossing G (S G) seven sat.prop dense
  have comp : S G=(A∪B)ᶜ := by rw [cov]; exact (compl_compl _).symm
  obtain ⟨c,bound⟩ := WingCut15.flip G A B (S G) T dis comp sub (ind true) (ind false)
  have degree := sum_compl_add_sum (S G) (fun v => G.degree v)
  change (∑ x∈P,G.degree x)+(∑ x∈S G,G.degree x)=_ at degree
  rw [G.sum_degrees_eq_twice_card_edges,mass,sum_congr (s₁:=P) rfl (fun x xm => repeated_full G K xm),
      sum_const,Nat.nsmul_eq_mul,pc] at degree
  exact bad ⟨c,by omega⟩

/-- It suffices to give a proper two-colouring on one representative of
each repeated open neighbourhood. -/
theorem quotient_cut_85 {p : V} (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (many : 14≤(univ.image (N G)).card) (dp : G.degree p=5) (dense : 9≤edgesOn G (S G)) (R : Finset V)
    (cover : R.image (N G)=(repeated G).image (N G)) (side : V → Bool)
    (proper : ∀ x∈R,∀ y∈R,G.Adj x y → side x≠side y) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  have choose (x) (xm : x∈repeated G) : ∃ r∈R,N G r=N G x := mem_image.mp (cover ▸ mem_image_of_mem _ xm)
  let f (x) := if h : x∈repeated G then (choose x h).choose else x
  have rep {x} (h : x∈repeated G) : f x∈R ∧ N G (f x)=N G x := by
    simpa only [f,dif_pos h] using (choose x h).choose_spec
  apply dense_bipartite_cut_85 G sat order mass cap many dp dense (fun x => side (f x))
  intro x xm y ym xy
  exact proper _ (rep xm).1 _ (rep ym).1 ((same_adj G (rep xm).2 (rep ym).2).mpr xy)

#print axioms dense_bipartite_cut_85
#print axioms quotient_cut_85
end Erdos23AdjacentNine.OneTripleCuts14
