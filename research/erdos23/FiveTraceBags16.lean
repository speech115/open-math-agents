import FiveTraceLayout16
import FiveIndependent16

/-! An unordered multiset interface to the two graph obstructions. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FiveTraceBags16
open FiveBlock16 (Trace)
open FiveLowModel16 (Labels trace)
open SixteenExchange (uniques fullRows)
open FiveCross16 (rowTrace)
open FiveIndependent16 (secondTrace)

private theorem fibre_count {A : Type*} [Fintype A] (f : A → Trace) (t : Trace) :
    Fintype.card {x // f x=t}=((univ : Finset A).val.map f).count t := by
  classical
  rw [Fintype.card_subtype,Multiset.count_map]
  change (univ.filter fun x => f x=t).card=(univ.filter fun x => t=f x).card
  exact congrArg card (filter_congr (fun _ _ => eq_comm))

private theorem order_rows {V : Type*} (U : Finset V) (f : V → Trace) (T : Fin 7 → Trace)
    (bag : U.val.map f=(univ : Finset (Fin 7)).val.map T) :
    ∃ row : Fin 7 ↪ V,(∀ a,row a∈U) ∧ ∀ a,f (row a)=T a := by
  classical
  let g (x : ↥U) := f x.val
  have data : (univ : Finset ↥U).val.map g=U.val.map f := by
    have cover : (univ : Finset ↥U).map (Function.Embedding.subtype (·∈U))=U :=
      attach_eq_univ (s:=U) ▸ attach_map_val
    calc
      _ = ((univ : Finset ↥U).map (Function.Embedding.subtype (·∈U))).val.map f := by
        rw [map_val,Multiset.map_map]; rfl
      _ = _ := congrArg (fun S : Finset V => S.val.map f) cover
  let fibers (t : Trace) : {a // T a=t} ≃ {x // g x=t} := Fintype.equivOfCardEq (by
    rw [fibre_count,fibre_count,data,bag])
  let e := (Equiv.sigmaFiberEquiv T).symm.trans ((Equiv.sigmaCongrRight fibers).trans (Equiv.sigmaFiberEquiv g))
  exact ⟨e.toEmbedding.trans (Function.Embedding.subtype _),fun a => (e a).property,
    fun a => (fibers (T a) ⟨a,rfl⟩).2⟩

/-- Either multiset of seven singleton traces yields the H3 cut in the
85-edge, degree-five, sixteen-neighbourhood branch. -/
theorem two_trace_multisets_cut_85 {V : Type*} [Fintype V] (G : SimpleGraph V)
    (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (fun v => G.neighborFinset v)).card=16)
    (p : V) (dp : G.degree p=5) (jc : (((uniques G)ᶜ).image (fun v => G.neighborFinset v)).card=5)
    (M : Labels G)
    (bag : (fullRows G).val.map (trace G M)=univ.val.map rowTrace ∨
      (fullRows G).val.map (trace G M)=univ.val.map secondTrace) : ∃ c : V → Bool,lossOn G univ c≤34 := by
  rcases bag with h|h
  · obtain ⟨row,full,tr⟩ := order_rows _ _ _ h
    exact FiveTraceLayout16.seven_trace_cut_85 G sat order mass cap types p dp jc M row full tr
  · obtain ⟨row,full,tr⟩ := order_rows _ _ _ h
    exact FiveIndependent16.second_trace_cut_85 G sat order mass cap types p dp jc M row full tr

#print axioms two_trace_multisets_cut_85
end Erdos23AdjacentNine.FiveTraceBags16
