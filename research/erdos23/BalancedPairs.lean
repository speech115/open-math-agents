import BalancedPaths
open Finset SimpleGraph
namespace Erdos23AdjacentNine
namespace ElevenBalanced
open private mask neighbor_independent from AdjacentNine
open private ResidualSupports.row_card from Support13
open private PairCharge.profile PairCharge.possible from PairCharge
open private SquareHoles.noNarrow SquareHoles.table from SquareHoles
open private ElevenBalanced.exclude_path ElevenBalanced.pathIndex from BalancedPaths
private def pairIndex (k : Fin 10) : Fin 13 := ⟨3+k.val,by omega⟩
private def g (k : Fin 10) := shape (pairIndex k)
private def leftPin : Fin 10 → Fin 8 := ![0,0,0,0,0,0,0,0,0,0]
private def rightPin : Fin 10 → Fin 8 := ![6,5,5,5,5,5,5,5,4,4]
private def leftRoom : Fin 10 → ℕ := ![6,6,6,6,6,6,5,5,6,6]
private def rightRoom : Fin 10 → ℕ := ![6,5,5,5,5,5,5,5,5,5]
private def jointWidth : Fin 10 → ℕ := ![3,3,3,3,3,3,2,2,3,3]
private theorem pins : ∀ k,(leftPin k).val<4 ∧ 4≤(rightPin k).val ∧ g k (leftPin k) (rightPin k)=false := by decide
private theorem room_eq : ∀ k,
    (univ.filter (fun j => g k (leftPin k) j)).card+leftRoom k=8 ∧
    (univ.filter (fun j => g k (rightPin k) j)).card+rightRoom k=8 := by decide
set_option maxHeartbeats 2500000 in
private theorem widths : ∀ (k : Fin 10) (S : Finset (Fin 8)),
    (∀ i∈S,∀ j∈S,g k i j=false) →
    S.card≤4 ∧ (leftPin k∈S → rightPin k∈S → S.card≤jointWidth k) := by
  intro k; fin_cases k <;> decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem sixFive : ∀ (dp dq : Fin 3) (a c k l : Fin 7),
    PairCharge.possible dp.val dq.val 6 5 4 4 3 a.val c.val k.val l.val=false := by
  intro dp dq; fin_cases dp <;> fin_cases dq <;> decide +kernel
private theorem impossible (i : Fin 10) (dp dq : Fin 3) (a c k l : Fin 7) :
    PairCharge.possible dp.val dq.val (leftRoom i) (rightRoom i) 4 4 (jointWidth i) a.val c.val k.val l.val=false := by
  fin_cases i
  · exact SquareHoles.noNarrow dp dq a c k l
  · exact sixFive dp dq a c k l
  · exact sixFive dp dq a c k l
  · exact sixFive dp dq a c k l
  · exact sixFive dp dq a c k l
  · exact sixFive dp dq a c k l
  · exact SquareHoles.table 0 dp dq a c k l
  · exact SquareHoles.table 0 dp dq a c k l
  · exact sixFive dp dq a c k l
  · exact sixFive dp dq a c k l
open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)
private theorem exclude_pair (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=11 →
    ∀ k : Fin 10,¬∃ e : Fin 8 ≃ ↥F,∀ i j,G.Adj (e i).1 (e j).1 ↔ shape (pairIndex k) i j=true := by
  classical
  intro F _ k ⟨e,rel⟩
  let v (i : Fin 8) := (e i).1
  have inj : Function.Injective v := fun _ _ h => e.injective (Subtype.ext h)
  let P := F.filter (fun x => ∃ i : Fin 8,i.val<4 ∧ v i=x)
  let Q := F\P
  have hP (i) : v i∈P ↔ i.val<4 := by
    constructor
    · intro h
      obtain ⟨j,jm,eq⟩ := (mem_filter.mp h).2
      exact inj eq ▸ jm
    · exact fun h => mem_filter.mpr ⟨(e i).2,i,h,rfl⟩
  have hQ (i : Fin 8) : v i∈Q ↔ ¬i.val<4 := by
    simp only [Q,mem_sdiff,show v i∈F from (e i).2,hP,true_and]
  have join : P∪Q=F := by rw [union_comm]; exact sdiff_union_of_subset (filter_subset ..)
  have apart : Disjoint P Q := disjoint_sdiff
  have lift (H : Finset V) (small : Fin 8 → Prop) (hh : ∀ i,v i∈H ↔ small i) (sub : H⊆F)
      (off : ∀ i j,small i → small j → g k i j=false) : ∀ x∈H,∀ y∈H,¬G.Adj x y := by
    intro x xm y ym xy
    obtain ⟨i,ix⟩ := e.surjective ⟨x,sub xm⟩
    obtain ⟨j,jy⟩ := e.surjective ⟨y,sub ym⟩
    have ie : v i=x := congrArg Subtype.val ix
    have je : v j=y := congrArg Subtype.val jy
    have no := off i j ((hh i).mp (ie.symm ▸ xm)) ((hh j).mp (je.symm ▸ ym))
    have edge : G.Adj (v i) (v j) := by rw [ie,je]; exact xy
    exact Bool.noConfusion (no.symm.trans ((rel i j).mp edge))
  have bip : ∀ (m : Fin 10) (i j : Fin 8), (i.val<4 ↔ j.val<4) → g m i j=false := by decide
  have ip := lift P _ hP (filter_subset ..) (fun i j hi hj => bip k i j (iff_of_true hi hj))
  have iq := lift Q _ hQ sdiff_subset (fun i j hi hj => bip k i j (iff_of_false hi hj))
  let a := leftPin k
  let b := rightPin k
  obtain ⟨ai,bi,miss⟩ := pins k
  have gap : ¬G.Adj (v a) (v b) := fun xy => Bool.noConfusion (miss.symm.trans ((rel a b).mp xy))
  let row (x : V) := univ.filter (fun i => G.Adj x (v i))
  have count (x) : (row x).card=(mask G F x).card := ResidualSupports.row_card G e x
  have w (x) := widths k (row x) (by
    intro i im j jm
    exact Bool.eq_false_iff.mpr (fun edge => neighbor_independent G sat.prop x _ _
      ((G.mem_neighborFinset _ _).mpr (mem_filter.mp im).2) ((G.mem_neighborFinset _ _).mpr (mem_filter.mp jm).2) ((rel ..).mpr edge)))
  have width (x) : (mask G F x).card≤4 := (count x) ▸ (w x).1
  have joint (x) (xa : G.Adj x (v a)) (xb : G.Adj x (v b)) : (mask G F x).card≤jointWidth k :=
    (count x) ▸ (w x).2 (mem_filter.mpr ⟨mem_univ _,xa⟩) (mem_filter.mpr ⟨mem_univ _,xb⟩)
  have degree (i) : (mask G F (v i)).card=(univ.filter (fun j => g k i j)).card := by
    rw [←count]; exact congrArg card (filter_congr (s:=univ) (fun j _ => rel i j))
  obtain ⟨dp,dq,r,s,t,l,ok⟩ := PairCharge.profile G sat order mass cap uv du dv F rfl
    P Q join apart ip iq ((hP a).mpr ai) ((hQ b).mpr (Nat.not_lt.mpr bi)) gap 4 4 (jointWidth k)
    (fun x _ => width x) (fun x _ => width x) joint
  obtain ⟨ra,rb⟩ := room_eq k
  have da := degree a
  have db := degree b
  change (univ.filter (fun j => g k a j)).card+leftRoom k=8 at ra
  rw [←da] at ra
  change (univ.filter (fun j => g k b j)).card+rightRoom k=8 at rb
  rw [←db] at rb
  rw [show 8-(mask G F (v a)).card=leftRoom k by omega,
      show 8-(mask G F (v b)).card=rightRoom k by omega,
      impossible k dp dq r s t l] at ok
  contradiction

/-- Among the thirteen balanced eleven-edge models, only the one with an isolated vertex can occur. -/
theorem adjacent_sevens_eleven_balanced_model_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=11 →
    ∀ m : Fin 13,(∃ e : Fin 8 ≃ ↥F,∀ i j,G.Adj (e i).1 (e j).1 ↔ shape m i j=true) → m=0 := by
  intro F size m witness
  by_cases zero : m=0
  · exact zero
  exfalso
  by_cases path : m.val<3
  · let k : Fin 2 := ⟨m.val-1,by omega⟩
    have eq : ElevenBalanced.pathIndex k=m := by apply Fin.ext; dsimp [ElevenBalanced.pathIndex,k]; omega
    exact ElevenBalanced.exclude_path G sat order mass cap uv du dv size k (eq.symm ▸ witness)
  · let k : Fin 10 := ⟨m.val-3,by omega⟩
    have eq : pairIndex k=m := by apply Fin.ext; dsimp [pairIndex,k]; omega
    exact exclude_pair G sat order mass cap uv du dv size k (eq.symm ▸ witness)
#print axioms adjacent_sevens_eleven_balanced_model_86
end ElevenBalanced
end Erdos23AdjacentNine
