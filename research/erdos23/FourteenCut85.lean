import FarFourShape14
import LastTraceTables14
import SevenCut14
open SimpleGraph Finset
open scoped Classical
namespace Erdos23AdjacentNine.FourteenCut85
open RepeatedLayout15 (repeated)
open TwinRegion85 (twins)
open private N totalDeficit from Deficit85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- A degree-five vertex gives the desired cut from fourteen distinct open neighbourhoods onwards. -/
theorem degree_five_cut_85 {p : V} (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (many : 14≤(univ.image (N G)).card) (dp : G.degree p=5) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let K : OneTriple14.Case G p := ⟨sat,order,mass,cap,many,dp,bad⟩
  obtain ⟨a,ar,ta⟩ := OneTriple14.triple_exists G K
  obtain ⟨R,sub,cover,inj⟩ := SixQuotientCycle15.transversal G (repeated G\twins G a)
  obtain ⟨two,seven,_⟩ := SevenCut14.last_budget G K ar ta R sub cover inj
  obtain ⟨k,f,⟨M⟩,adj⟩ := FarFourShape14.labelled G K ar ta R sub cover inj two seven
  exact bad (TripleColour14.model_cut (LastPalettes14.model k) G f M adj sat.prop
    (OneTriple14.counts G K).2.1 (LastTraceTables14.all_profiles k))

/-- Every obstruction left in the 85-edge, degree-at-most-eight part of H3
has minimum degree six. The handshaking identity fixes the possible numbers
of degree-six and degree-seven vertices. -/
theorem remaining_degrees_85 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (many : 14≤(univ.image (N G)).card) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    (∀ x,6≤G.degree x) ∧
      let n := (univ.filter fun x => G.degree x=6).card
      let m := (univ.filter fun x => G.degree x=7).card
      (n=1 ∧ m=4) ∨ (n=2 ∧ m=2) ∨ (n=3 ∧ m=0) := by
  classical
  obtain ⟨low,x,dx⟩ := FourFinish85.remaining_five_six_85 G sat order mass cap many bad
  have floor (v : V) : 6≤G.degree v := by
    have lo := low v
    have ne : G.degree v≠5 := fun e => bad (degree_five_cut_85 G sat order mass cap many e)
    omega
  refine ⟨floor,?_⟩
  have eq := sum_congr (s₁:=(univ : Finset V)) rfl (fun v _ => show
    8-G.degree v=(if G.degree v=6 then 1 else 0)+(if G.degree v=6 then 1 else 0)+
      (if G.degree v=7 then 1 else 0) by
      have hi := cap v
      have lo := floor v
      split <;> split <;> omega)
  rw [totalDeficit G order mass cap] at eq
  simp only [sum_add_distrib,sum_boole,Nat.cast_id] at eq
  have pos := card_pos.mpr (show (univ.filter fun v => G.degree v=6).Nonempty from
    ⟨x,mem_filter.mpr ⟨mem_univ _,le_antisymm dx (floor x)⟩⟩)
  dsimp only
  omega

#print axioms degree_five_cut_85
#print axioms remaining_degrees_85
end Erdos23AdjacentNine.FourteenCut85
