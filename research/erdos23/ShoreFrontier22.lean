import SmallContact22

open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.ShoreFrontier22
open FiveTotals16 (edgesOn)
open TripleExteriorFrame85 (Frame exterior)
open TwentyThreeShores85 (Shores swap)
open BalancedHoles85 (extra)
open ExteriorBalance22 (high shortfall)
open private mask Independent neighbor_independent from AdjacentNine
open private N from Deficit85
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private theorem pairs {u v k n : ℕ} (sorted : u≤v) (bound : v≤5)
    (area : k+u*v=3+u+v) (left : u≤1 → v=1 ∨ v=2)
    (zero : u=0 → v=1) (right : v≤1 → u=1 ∨ u=2)
    (unequal : ¬(u=1 ∧ v=1)) (floor : 6≤n)
    (degree : 2≤u → 2≤v → k≤3 → n≤1+u+v)
    (sparse : 2≤u → 3≤v → k≤1 → False) :
    (u=1 ∧ v=2) ∨ (u=2 ∧ v=3 ∧ n=6) := by
  have bu : u≤5 := sorted.trans bound
  interval_cases u <;> interval_cases v <;> simp_all <;> omega

private theorem contacts (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G) (a : V)
    (F : Frame G (N G a) (exterior G a)) (cap : ∀ x,G.degree x≤8)
    (many : 14≤(univ.image (N G)).card) (floor : ∀ x,6≤G.degree x)
    (mass : edgesOn G (exterior G a)=22) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    {X Y : Finset V} {z t s} (L : Shores G (exterior G a) X Y z)
    (tx : t∈X) (sy : s∈Y) (atX : mask G (exterior G a) s=X) (atY : mask G (exterior G a) t=Y)
    (sorted : (mask G X z).card≤(mask G Y z).card) :
    ((mask G X z).card=1 ∧ (mask G Y z).card=2) ∨
    ((mask G X z).card=2 ∧ (mask G Y z).card=3 ∧ G.degree z=6) := by
  have ia : Independent G (N G a) := fun x hx y hy => neighbor_independent G sat.prop a x y hx hy
  have dom : SingleContact23.Dominates G (N G a) (exterior G a) := fun _ h _ k o => ExteriorTypes85.dominates G sat h k o
  have left := ContactLedger22.few G sat.prop F (swap G L) ia cap dom mass bad sy atX
  have right := ContactLedger22.few G sat.prop F L ia cap dom mass bad tx atY
  have bound := card_le_card (show mask G Y z⊆Y from inter_subset_right)
  rw [L.ys] at bound
  apply pairs sorted bound (ContactLedger22.area G sat.prop L mass) (fun h => (left h).1)
    (fun h => (left (by omega)).2 h) (fun h => (right h).1)
    (fun h => bad (SmallContact22.cut G sat.prop F L ia cap mass h.1 h.2)) (floor z)
    (MarkedRemainder22.root_degree G sat.prop F L cap mass tx sy atX atY)
  intro u v k
  have lim := SparseContact22.at_most_thirteen G sat a F cap mass L u v k
  omega

/-- In the 22-edge exterior of a full degree-eight triple, an obstruction
has either independent vertices of exterior degree at least five and
shortfall one or two, or adjacent centres with five neighbours apiece.
In the latter case the eleventh vertex has contacts (1,2) or (2,3);
in the second case its global degree is exactly six. -/
theorem remaining (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (many : 14≤(univ.image (N G)).card) (a : V) (deg : G.degree a=8)
    (three : (TwinRegion85.twins G a).card=3) (m : edgesOn G (exterior G a)=22)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let B := exterior G a
    (Independent G (high G B) ∧ 1≤shortfall G B ∧ shortfall G B≤2) ∨
    ∃ s∈B,∃ t∈B,G.Adj s t ∧ ∃ z,Shores G B (mask G B s) (mask G B t) z ∧
      (((mask G (mask G B s) z).card=1 ∧ (mask G (mask G B t) z).card=2) ∨
       ((mask G (mask G B s) z).card=2 ∧ (mask G (mask G B t) z).card=3 ∧ G.degree z=6)) := by
  classical
  let B := exterior G a
  have F := TripleExteriorFrame85.frame G sat.prop order mass a deg three
  have ia : Independent G (N G a) := fun x hx y hy => neighbor_independent G sat.prop a x y hx hy
  have dom : SingleContact23.Dominates G (N G a) B := fun _ h _ k o => ExteriorTypes85.dominates G sat h k o
  have floor := (FourteenCut85.remaining_degrees_85 G sat order mass cap many bad).1
  rcases ExteriorBalance22.remaining G sat.prop F cap ia dom m bad with done|layout
  · exact Or.inl done
  obtain ⟨s,sb,t,tb,st,z,L⟩ := layout
  have tx : t∈mask G B s := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr st,tb⟩
  have sy : s∈mask G B t := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr st.symm,sb⟩
  by_cases h : (mask G (mask G B s) z).card≤(mask G (mask G B t) z).card
  · exact Or.inr ⟨s,sb,t,tb,st,z,L,contacts G sat a F cap many floor m bad L tx sy rfl rfl h⟩
  · exact Or.inr ⟨t,tb,s,sb,st.symm,z,swap G L,contacts G sat a F cap many floor m bad (swap G L) sy tx rfl rfl (Nat.le_of_lt (Nat.lt_of_not_ge h))⟩

#print axioms remaining
end Erdos23AdjacentNine.ShoreFrontier22
