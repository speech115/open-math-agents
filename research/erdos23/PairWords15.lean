import TenPairCut15
open Finset SimpleGraph
namespace Erdos23AdjacentNine.PairWords15
abbrev Lab := Fin 7
abbrev Pos := Fin 8
abbrev Trace := Finset Lab

def edge (i j : Lab) := (![56,56,88,7,7,67,36] : Lab → ℕ) i |>.testBit j.val
def digit (i : Lab) : ℕ := 16^i.val
def code (t : Trace) : ℕ := ∑ i : Lab,if i∈t then digit i else 0
def decode (n : ℕ) : Trace := univ.filter fun i => n.testBit (4*i.val)
def alphabet : List ℕ := [16846848, 16842752, 16781312, 16777233, 16777232, 16777217, 16777216, 1118208, 1114112, 1052672, 1048832, 1048576, 69632, 65536, 4096, 273, 272, 257, 256, 17, 16, 1, 0]
def target : ℕ := 69345826

theorem inverse : ∀ t : Trace,decode (code t)=t := by decide +kernel
theorem alphabet_sorted : alphabet.Pairwise (·≥·) := by decide +kernel
set_option maxHeartbeats 1800000 in
theorem allowed : ∀ t : Trace,(∀ i∈t,∀ j∈t,edge i j=false) → code t∈alphabet := by decide +kernel
theorem disj : ∀ n∈alphabet,∀ m∈alphabet,Disjoint (decode n) (decode m) → n &&& m=0 := by decide +kernel

def entry (L : List ℕ) (i : Pos) := L[i.val]?.getD 0
def key (i j : Pos) :=
  let a := min i.val j.val
  let b := max i.val j.val
  a*(15-a)/2+b-a-1
def permits (g : ℕ) (i j : Pos) := decide (i≠j) && g.testBit (key i j)
def core (h : ℕ) := ∑ i : Lab,2*∑ j : Lab,if edge i j && (h.testBit i.val == h.testBit j.val) then 2 else 0
def spoke (t : Trace) (h : ℕ) (s : Bool) := ∑ i : Lab,if i∈t ∧ h.testBit i.val=s then 2 else 0
def cost (L : List ℕ) (h s g : ℕ) := core h+2*∑ i : Pos,spoke (decode (entry L i)) h (s.testBit i.val) +
  ∑ i : Pos,∑ j : Pos,if permits g i j && (s.testBit i.val == s.testBit j.val) then 1 else 0
def Starts (L : List ℕ) (g : ℕ) := ∀ i j : Pos,i≠j → entry L i &&& entry L j=0 → permits g i j=true
instance (L g) : Decidable (Starts L g) := by unfold Starts; infer_instance

def Covers (A : SimpleGraph Pos) (g : ℕ) := ∀ i j,A.Adj i j → permits g i j=true
def Certified (L : List ℕ) (g : ℕ) := ∀ A : SimpleGraph Pos,A.CliqueFree 3 → Covers A g →
    ∃ m h s,Covers A m ∧ cost L h s m≤34
def Good (L : List ℕ) := ∃ g,Starts L g ∧ Certified L g

def toggle (g : ℕ) (i j : Pos) := g ^^^ (2^key i j)
private theorem same_pair : ∀ (i j u v : Pos),i≠j → u≠v → key i j=key u v →
    (i=u ∧ j=v) ∨ (i=v ∧ j=u) := by decide +kernel

private theorem remove {A : SimpleGraph Pos} {g : ℕ} (covered : Covers A g)
    {u v : Pos} (sep : u≠v) (absent : ¬A.Adj u v) : Covers A (toggle g u v) := by
  intro i j edge
  have old := covered i j edge
  have ne : key u v≠key i j := by
    intro h
    rcases same_pair i j u v edge.ne sep h.symm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact absent edge
    · exact absent edge.symm
  simpa only [permits,toggle,Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_false ne,Bool.xor_false] using old

theorem leaf {L g} (core single : ℕ) (ok : cost L core single g≤34) : Certified L g :=
  fun _ _ h => ⟨g,core,single,h,ok⟩

theorem split {L g} (u v w : Pos) (neq : u≠v ∧ v≠w ∧ u≠w)
    (a : Certified L (toggle g u v)) (d : Certified L (toggle g u w))
    (f : Certified L (toggle g v w)) : Certified L g := by
  intro A tri cov
  by_cases uv : A.Adj u v
  · by_cases uw : A.Adj u w
    · have miss : ¬ A.Adj v w := fun vw => tri _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨uv,uw,vw⟩)
      exact f A tri (remove cov neq.2.1 miss)
    · exact d A tri (remove cov neq.2.2 uw)
  · exact a A tri (remove cov neq.1 uv)


#print axioms split
end Erdos23AdjacentNine.PairWords15
