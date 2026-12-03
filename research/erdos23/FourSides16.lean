import FourModel16

open Finset SimpleGraph
namespace Erdos23AdjacentNine.FourSides16
open FourCatalog16 FourModel16 LowPairs16
open SixteenExchange (lows uniques fullRows)
open private double_rows from LowPairs16
open private allOn_iff from FourCatalog16
open private same_traces from NineteenPairs85
open private N from Deficit85

def pairAt : Fin 6 → Trace := ![{0,1},{2,3},{0,2},{1,3},{0,3},{1,2}]
def opposite : Fin 6 → Fin 6 := ![1,0,3,2,5,4]
private theorem distinctPairs : ∀ i j,pairAt i=pairAt j → i=j := by decide +kernel
private theorem complementaryPairs : ∀ i,(pairAt i).card=2 ∧ Disjoint (pairAt i) (pairAt (opposite i)) := by decide +kernel

open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

structure Sides (M : Labels G) where
  side : Fin 6 → Side
  isolated : ℕ
  distribute : ∀ f : Trace → ℕ,(∑ x∈fullRows G,f (M.trace x))=
    isolated*f triples+∑ i : Fin 6,∑ t∈side i,f t
  active_rows : ∀ i,side i⊆active M.edges
  degrees : ∀ i,exactDegrees (side i) (side (opposite i))=true

/-- Group the active singletons by their actual low pair. Every neighbour
within the eight singletons is determined by its opposite side and trace. -/
theorem four_sides_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (fun v => G.neighborFinset v)).card=16) (p : V) (dp : G.degree p=5)
    (jc : (((uniques G)ᶜ).image (fun v => G.neighborFinset v)).card=4)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (M : Labels G) : Nonempty (Sides G M) := by
  classical
  let L := lows G
  let U := fullRows G
  obtain ⟨lc,_,_,two⟩ := double_rows G sat order mass cap types p dp jc bad
  change L.card=4 at lc
  let enum := Fintype.equivFinOfCardEq (α:=↥L) (show Fintype.card ↥L=4 by simpa using lc)
  let emb : Label ↪ V := enum.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let pair (i : Fin 6) := (pairAt i).map emb
  have ps (i) : pair i⊆L := by
    intro v m; obtain ⟨j,_,rfl⟩ := mem_map.mp m
    exact (enum.symm j).property
  have pc (i) : (pair i).card=2 := (card_map _).trans (complementaryPairs i).1
  have pi : Function.Injective pair := fun i j eq => distinctPairs i j (map_inj.mp eq)
  have pairs : univ.image pair=L.powersetCard 2 := by
    apply eq_of_subset_of_card_le
    · intro t m; obtain ⟨i,_,rfl⟩ := mem_image.mp m
      exact mem_powersetCard.mpr ⟨ps i,pc i⟩
    · rw [card_powersetCard,lc,card_image_of_injective _ pi,card_univ,Fintype.card_fin]; decide
  have cmp (i) : pair (opposite i)=L\pair i := by
    apply eq_of_subset_of_card_le _ (by rw [card_sdiff_of_subset (ps i),lc,pc,pc])
    intro x xm
    apply mem_sdiff.mpr
    refine ⟨ps _ xm,?_⟩
    intro xi
    obtain ⟨j,jm,eq⟩ := mem_map.mp xm
    obtain ⟨k,km,eq'⟩ := mem_map.mp xi
    have same := emb.injective (eq'.trans eq.symm)
    exact Finset.disjoint_left.mp (complementaryPairs i).2 (same ▸ km) jm
  let key (x : V) := Function.invFun pair (lowPair G x)
  have low (x) (xu : x∈U) : pair (key x)=lowPair G x := by
    have m : lowPair G x∈univ.image pair := pairs ▸ mem_powersetCard.mpr ⟨inter_subset_right,two x xu⟩
    obtain ⟨j,_,eq⟩ := mem_image.mp m
    simp only [key,←eq,Function.leftInverse_invFun pi _]
  let A := U.filter fun x => 0 < inside G x
  let I := U\A
  let sector (i : Fin 6) := A.filter fun x => key x=i
  let side (i : Fin 6) := (sector i).image M.trace
  have inU {i v} (vm : v∈sector i) : v∈U := (mem_filter.mp (mem_filter.mp vm).1).1
  have inj (i) : Set.InjOn M.trace (sector i) := by
    intro x xm y ym eq
    have eqLow := congrArg pair ((mem_filter.mp xm).2.trans (mem_filter.mp ym).2.symm)
    rw [low x (inU xm),low y (inU ym)] at eqLow
    exact same_traces G sat (uniques G) L lc two (fun v h => (mem_filter.mp h).2)
      (inU xm) (inU ym) eqLow (congrArg (Finset.image (N G)) ((M.same x y).mp eq))
  have isolatedQ (x) (xm : x∈I) : M.trace x=triples := by
    obtain ⟨xu,off⟩ := mem_sdiff.mp xm
    have zero : inside G x=0 := Nat.eq_zero_of_not_pos (fun h => off (mem_filter.mpr ⟨xu,h⟩))
    exact isolated_trace _ (by have h := M.singleton_degree x xu; omega)
  refine ⟨⟨side,I.card,?_,?_,?_⟩⟩
  · intro f
    have cuts := sum_sdiff (f:=fun x => f (M.trace x)) (filter_subset (fun x => 0 < inside G x) U)
    change (∑ x∈I,f (M.trace x))+(∑ x∈A,f (M.trace x))=_ at cuts
    rw [sum_congr rfl (fun x xm => congrArg f (isolatedQ x xm)),sum_const,Nat.nsmul_eq_mul,
      ←sum_fiberwise A key (fun x => f (M.trace x))] at cuts
    rw [sum_congr (s₁:=univ) rfl (fun i _ => show (∑ t∈side i,f t)=_ from sum_image (inj i))]
    exact cuts.symm
  · intro i t tm; obtain ⟨x,xm,rfl⟩ := mem_image.mp tm
    have pos := (mem_filter.mp (mem_filter.mp xm).1).2
    have deg := M.singleton_degree x (inU xm)
    apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
    simp only [M.independent x,Bool.true_and,decide_eq_true_eq]; omega
  · intro i; apply allOn_iff.mpr
    intro t tm; obtain ⟨x,xm,rfl⟩ := mem_image.mp tm
    have xu := inU xm
    have ix := (mem_filter.mp xm).2
    have lowX : pair i=lowPair G x := ix ▸ low x xu
    have exactN : (sector (opposite i)).filter (fun v => Disjoint (M.trace x) (M.trace v))=G.neighborFinset x∩U := by
      ext v; constructor
      · intro vm
        obtain ⟨vs,dis⟩ := mem_filter.mp vm
        have vu := inU vs
        have vk := (mem_filter.mp vs).2
        have adj := (LowPairs16.adjacency_iff_85 G sat order mass cap types p dp jc bad x v xu vu).2
          ⟨by rw [←low v vu,vk,cmp,lowX],(M.disjoint x v).1 dis⟩
        exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr adj,vu⟩
      · intro vm
        obtain ⟨vx,vu⟩ := mem_inter.mp vm
        have adj := (G.mem_neighborFinset _ _).mp vx
        obtain ⟨op,dis⟩ := (LowPairs16.adjacency_iff_85 G sat order mass cap types p dp jc bad x v xu vu).1 adj
        have pos : 0 < inside G v := card_pos.mpr ⟨x,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr adj.symm,xu⟩⟩
        have kv : key v=opposite i := pi (by rw [low v vu,cmp,lowX,op])
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨vu,pos⟩,kv⟩,(M.disjoint x v).2 dis⟩
    apply beq_iff_eq.mpr
    change 6-weight (M.trace x)=((sector (opposite i)).image M.trace |>.filter _).card
    rw [filter_image,card_image_of_injOn ((inj _).mono (filter_subset _ _)),exactN]
    have h := M.singleton_degree x xu
    change 6-weight (M.trace x)=inside G x
    omega

#print axioms four_sides_85
end Erdos23AdjacentNine.FourSides16
