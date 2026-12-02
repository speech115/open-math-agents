import TwoBlocks86

/-! The last residual cores for five degree-nine vertices at 86 edges. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.FiveCut86
open FiveHighParts
open TwoBlocks86 (Profile)
open private FiveHighParts.induced_volume from AdjacentNine

private structure Row where
  f : ℕ
  p : ℕ
  q : ℕ
  d : ℕ

private def bit (b : Bool) : ℕ := if b then 1 else 0

/-- The first residual vertex is adjacent to the next two, which are nonadjacent.
The three flags record the neighbours of the fourth vertex. -/
private def internal (u v w i j k l : Bool) : ℕ :=
  bit (i==j)+bit (i==k)+bit (u && (i==l))+bit (v && (j==l))+bit (w && (k==l))

private def charge (f k : Bool) (a : Row) : ℕ :=
  (if f=k then a.f else 0)+(if k then a.q else a.p)

private def cost (u v w : Bool) (a b c l : Row) (f i j k z : Bool) : ℕ :=
  (if f then 12 else 8)+charge f i a+charge f j b+charge f k c+charge f z l+internal u v w i j k z

private def colors := [false,true]

private def good (u v w : Bool) (a b c l : Row) :=
  colors.any fun f => colors.any fun i => colors.any fun j => colors.any fun k =>
    colors.any fun z => decide (cost u v w a b c l f i j k z≤17)

private def rows (e d degree : ℕ) : List Row := do
  let p ← List.range 5
  let q ← List.range 5
  let δ ← List.range (d+1)
  let used := p+q+δ+degree
  if used≤8 ∧ 8-used≤5 ∧ e+p*q≤16 then return ⟨8-used,p,q,δ⟩ else failure

private abbrev disjointRows (e : ℕ) (a b : Row) : Prop :=
  a.f+b.f≤5 ∧ a.p+b.p≤4 ∧ a.q+b.q≤4 ∧ e+a.p*a.q+b.p*b.q≤16

private abbrev fits (e d f p q h : ℕ) : Prop := f≤15 ∧ e+p≤20 ∧ e+q≤24 ∧ h≤d

private abbrev complete (e d : ℕ) (a b c l : Row) : Prop :=
  let f := a.f+b.f+c.f+l.f
  let p := e+(a.p+b.p+c.p+l.p)
  let q := e+(a.q+b.q+c.q+l.q)
  f≤15 ∧ p≤20 ∧ q≤24 ∧ a.d+b.d+c.d+l.d=d ∧
    15-f+(20-p)+(24-q)+d=9 ∧ 20-p+d≤5 ∧ 24-q+d≤5

private def afterFirst (u v w : Bool) (e d : ℕ) (bs cs ls : List Row) (a : Row) :=
  let bs' := bs.filter fun b => decide (disjointRows e a b ∧ fits e d (a.f+b.f) (a.p+b.p) (a.q+b.q) (a.d+b.d))
  let cs' := cs.filter fun c => decide (disjointRows e a c)
  let ls' := ls.filter fun l => decide (u=true → disjointRows e a l)
  bs'.all fun b =>
    let ls'' := ls'.filter fun l => decide (v=true → disjointRows e b l)
    cs'.all fun c =>
      if fits e d (a.f+b.f+c.f) (a.p+b.p+c.p) (a.q+b.q+c.q) (a.d+b.d+c.d) then
        ls''.all fun l => !(decide (complete e d a b c l ∧ (w=true → disjointRows e c l))) ||
          good u v w a b c l
      else true

private def checkGraph (u v w : Bool) (d : ℕ) : Bool :=
  let e := 11+bit u+bit v+bit w+d
  (rows e d (2+bit u)).all (afterFirst u v w e d (rows e d (1+bit v))
    (rows e d (1+bit w)) (rows e d (bit u+bit v+bit w)))

private theorem all_cons_of {α : Type} {f : α → Bool} {x : α} {xs : List α}
    (hx : f x=true) (ht : xs.all f=true) : (x::xs).all f=true := by simp [hx,ht]

private def R14_1_2 : List Row := [
  ⟨5,0,0,1⟩, ⟨5,0,1,0⟩, ⟨4,0,1,1⟩, ⟨4,0,2,0⟩, ⟨3,0,2,1⟩, ⟨3,0,3,0⟩,
  ⟨2,0,3,1⟩, ⟨2,0,4,0⟩, ⟨1,0,4,1⟩, ⟨5,1,0,0⟩, ⟨4,1,0,1⟩, ⟨4,1,1,0⟩,
  ⟨3,1,1,1⟩, ⟨3,1,2,0⟩, ⟨2,1,2,1⟩, ⟨4,2,0,0⟩, ⟨3,2,0,1⟩, ⟨3,2,1,0⟩,
  ⟨2,2,1,1⟩, ⟨3,3,0,0⟩, ⟨2,3,0,1⟩, ⟨2,4,0,0⟩, ⟨1,4,0,1⟩]
private theorem tab14_1_2 : rows 14 1 2=R14_1_2 := by rfl

private def R15_2_2 : List Row := [
  ⟨5,0,0,1⟩, ⟨4,0,0,2⟩, ⟨5,0,1,0⟩, ⟨4,0,1,1⟩, ⟨3,0,1,2⟩, ⟨4,0,2,0⟩,
  ⟨3,0,2,1⟩, ⟨2,0,2,2⟩, ⟨3,0,3,0⟩, ⟨2,0,3,1⟩, ⟨1,0,3,2⟩, ⟨2,0,4,0⟩,
  ⟨1,0,4,1⟩, ⟨0,0,4,2⟩, ⟨5,1,0,0⟩, ⟨4,1,0,1⟩, ⟨3,1,0,2⟩, ⟨4,1,1,0⟩,
  ⟨3,1,1,1⟩, ⟨2,1,1,2⟩, ⟨4,2,0,0⟩, ⟨3,2,0,1⟩, ⟨2,2,0,2⟩, ⟨3,3,0,0⟩,
  ⟨2,3,0,1⟩, ⟨1,3,0,2⟩, ⟨2,4,0,0⟩, ⟨1,4,0,1⟩, ⟨0,4,0,2⟩]
private theorem tab15_2_2 : rows 15 2 2=R15_2_2 := by rfl

private def R15_3_1 : List Row := [
  ⟨5,0,0,2⟩, ⟨4,0,0,3⟩, ⟨5,0,1,1⟩, ⟨4,0,1,2⟩, ⟨3,0,1,3⟩, ⟨5,0,2,0⟩,
  ⟨4,0,2,1⟩, ⟨3,0,2,2⟩, ⟨2,0,2,3⟩, ⟨4,0,3,0⟩, ⟨3,0,3,1⟩, ⟨2,0,3,2⟩,
  ⟨1,0,3,3⟩, ⟨3,0,4,0⟩, ⟨2,0,4,1⟩, ⟨1,0,4,2⟩, ⟨0,0,4,3⟩, ⟨5,1,0,1⟩,
  ⟨4,1,0,2⟩, ⟨3,1,0,3⟩, ⟨5,1,1,0⟩, ⟨4,1,1,1⟩, ⟨3,1,1,2⟩, ⟨2,1,1,3⟩,
  ⟨5,2,0,0⟩, ⟨4,2,0,1⟩, ⟨3,2,0,2⟩, ⟨2,2,0,3⟩, ⟨4,3,0,0⟩, ⟨3,3,0,1⟩,
  ⟨2,3,0,2⟩, ⟨1,3,0,3⟩, ⟨3,4,0,0⟩, ⟨2,4,0,1⟩, ⟨1,4,0,2⟩, ⟨0,4,0,3⟩]
private theorem tab15_3_1 : rows 15 3 1=R15_3_1 := by rfl

private def R15_3_2 : List Row := [
  ⟨5,0,0,1⟩, ⟨4,0,0,2⟩, ⟨3,0,0,3⟩, ⟨5,0,1,0⟩, ⟨4,0,1,1⟩, ⟨3,0,1,2⟩,
  ⟨2,0,1,3⟩, ⟨4,0,2,0⟩, ⟨3,0,2,1⟩, ⟨2,0,2,2⟩, ⟨1,0,2,3⟩, ⟨3,0,3,0⟩,
  ⟨2,0,3,1⟩, ⟨1,0,3,2⟩, ⟨0,0,3,3⟩, ⟨2,0,4,0⟩, ⟨1,0,4,1⟩, ⟨0,0,4,2⟩,
  ⟨5,1,0,0⟩, ⟨4,1,0,1⟩, ⟨3,1,0,2⟩, ⟨2,1,0,3⟩, ⟨4,1,1,0⟩, ⟨3,1,1,1⟩,
  ⟨2,1,1,2⟩, ⟨1,1,1,3⟩, ⟨4,2,0,0⟩, ⟨3,2,0,1⟩, ⟨2,2,0,2⟩, ⟨1,2,0,3⟩,
  ⟨3,3,0,0⟩, ⟨2,3,0,1⟩, ⟨1,3,0,2⟩, ⟨0,3,0,3⟩, ⟨2,4,0,0⟩, ⟨1,4,0,1⟩,
  ⟨0,4,0,2⟩]
private theorem tab15_3_2 : rows 15 3 2=R15_3_2 := by rfl

private def R15_3_3 : List Row := [
  ⟨5,0,0,0⟩, ⟨4,0,0,1⟩, ⟨3,0,0,2⟩, ⟨2,0,0,3⟩, ⟨4,0,1,0⟩, ⟨3,0,1,1⟩,
  ⟨2,0,1,2⟩, ⟨1,0,1,3⟩, ⟨3,0,2,0⟩, ⟨2,0,2,1⟩, ⟨1,0,2,2⟩, ⟨0,0,2,3⟩,
  ⟨2,0,3,0⟩, ⟨1,0,3,1⟩, ⟨0,0,3,2⟩, ⟨1,0,4,0⟩, ⟨0,0,4,1⟩, ⟨4,1,0,0⟩,
  ⟨3,1,0,1⟩, ⟨2,1,0,2⟩, ⟨1,1,0,3⟩, ⟨3,1,1,0⟩, ⟨2,1,1,1⟩, ⟨1,1,1,2⟩,
  ⟨0,1,1,3⟩, ⟨3,2,0,0⟩, ⟨2,2,0,1⟩, ⟨1,2,0,2⟩, ⟨0,2,0,3⟩, ⟨2,3,0,0⟩,
  ⟨1,3,0,1⟩, ⟨0,3,0,2⟩, ⟨1,4,0,0⟩, ⟨0,4,0,1⟩]
private theorem tab15_3_3 : rows 15 3 3=R15_3_3 := by rfl

private def R16_3_2 : List Row := [
  ⟨5,0,0,1⟩, ⟨4,0,0,2⟩, ⟨3,0,0,3⟩, ⟨5,0,1,0⟩, ⟨4,0,1,1⟩, ⟨3,0,1,2⟩,
  ⟨2,0,1,3⟩, ⟨4,0,2,0⟩, ⟨3,0,2,1⟩, ⟨2,0,2,2⟩, ⟨1,0,2,3⟩, ⟨3,0,3,0⟩,
  ⟨2,0,3,1⟩, ⟨1,0,3,2⟩, ⟨0,0,3,3⟩, ⟨2,0,4,0⟩, ⟨1,0,4,1⟩, ⟨0,0,4,2⟩,
  ⟨5,1,0,0⟩, ⟨4,1,0,1⟩, ⟨3,1,0,2⟩, ⟨2,1,0,3⟩, ⟨4,2,0,0⟩, ⟨3,2,0,1⟩,
  ⟨2,2,0,2⟩, ⟨1,2,0,3⟩, ⟨3,3,0,0⟩, ⟨2,3,0,1⟩, ⟨1,3,0,2⟩, ⟨0,3,0,3⟩,
  ⟨2,4,0,0⟩, ⟨1,4,0,1⟩, ⟨0,4,0,2⟩]
private theorem tab16_3_2 : rows 16 3 2=R16_3_2 := by rfl

private def R16_4_1 : List Row := [
  ⟨5,0,0,2⟩, ⟨4,0,0,3⟩, ⟨3,0,0,4⟩, ⟨5,0,1,1⟩, ⟨4,0,1,2⟩, ⟨3,0,1,3⟩,
  ⟨2,0,1,4⟩, ⟨5,0,2,0⟩, ⟨4,0,2,1⟩, ⟨3,0,2,2⟩, ⟨2,0,2,3⟩, ⟨1,0,2,4⟩,
  ⟨4,0,3,0⟩, ⟨3,0,3,1⟩, ⟨2,0,3,2⟩, ⟨1,0,3,3⟩, ⟨0,0,3,4⟩, ⟨3,0,4,0⟩,
  ⟨2,0,4,1⟩, ⟨1,0,4,2⟩, ⟨0,0,4,3⟩, ⟨5,1,0,1⟩, ⟨4,1,0,2⟩, ⟨3,1,0,3⟩,
  ⟨2,1,0,4⟩, ⟨5,2,0,0⟩, ⟨4,2,0,1⟩, ⟨3,2,0,2⟩, ⟨2,2,0,3⟩, ⟨1,2,0,4⟩,
  ⟨4,3,0,0⟩, ⟨3,3,0,1⟩, ⟨2,3,0,2⟩, ⟨1,3,0,3⟩, ⟨0,3,0,4⟩, ⟨3,4,0,0⟩,
  ⟨2,4,0,1⟩, ⟨1,4,0,2⟩, ⟨0,4,0,3⟩]
private theorem tab16_4_1 : rows 16 4 1=R16_4_1 := by rfl

private def R16_4_2 : List Row := [
  ⟨5,0,0,1⟩, ⟨4,0,0,2⟩, ⟨3,0,0,3⟩, ⟨2,0,0,4⟩, ⟨5,0,1,0⟩, ⟨4,0,1,1⟩,
  ⟨3,0,1,2⟩, ⟨2,0,1,3⟩, ⟨1,0,1,4⟩, ⟨4,0,2,0⟩, ⟨3,0,2,1⟩, ⟨2,0,2,2⟩,
  ⟨1,0,2,3⟩, ⟨0,0,2,4⟩, ⟨3,0,3,0⟩, ⟨2,0,3,1⟩, ⟨1,0,3,2⟩, ⟨0,0,3,3⟩,
  ⟨2,0,4,0⟩, ⟨1,0,4,1⟩, ⟨0,0,4,2⟩, ⟨5,1,0,0⟩, ⟨4,1,0,1⟩, ⟨3,1,0,2⟩,
  ⟨2,1,0,3⟩, ⟨1,1,0,4⟩, ⟨4,2,0,0⟩, ⟨3,2,0,1⟩, ⟨2,2,0,2⟩, ⟨1,2,0,3⟩,
  ⟨0,2,0,4⟩, ⟨3,3,0,0⟩, ⟨2,3,0,1⟩, ⟨1,3,0,2⟩, ⟨0,3,0,3⟩, ⟨2,4,0,0⟩,
  ⟨1,4,0,1⟩, ⟨0,4,0,2⟩]
private theorem tab16_4_2 : rows 16 4 2=R16_4_2 := by rfl

private def R16_4_3 : List Row := [
  ⟨5,0,0,0⟩, ⟨4,0,0,1⟩, ⟨3,0,0,2⟩, ⟨2,0,0,3⟩, ⟨1,0,0,4⟩, ⟨4,0,1,0⟩,
  ⟨3,0,1,1⟩, ⟨2,0,1,2⟩, ⟨1,0,1,3⟩, ⟨0,0,1,4⟩, ⟨3,0,2,0⟩, ⟨2,0,2,1⟩,
  ⟨1,0,2,2⟩, ⟨0,0,2,3⟩, ⟨2,0,3,0⟩, ⟨1,0,3,1⟩, ⟨0,0,3,2⟩, ⟨1,0,4,0⟩,
  ⟨0,0,4,1⟩, ⟨4,1,0,0⟩, ⟨3,1,0,1⟩, ⟨2,1,0,2⟩, ⟨1,1,0,3⟩, ⟨0,1,0,4⟩,
  ⟨3,2,0,0⟩, ⟨2,2,0,1⟩, ⟨1,2,0,2⟩, ⟨0,2,0,3⟩, ⟨2,3,0,0⟩, ⟨1,3,0,1⟩,
  ⟨0,3,0,2⟩, ⟨1,4,0,0⟩, ⟨0,4,0,1⟩]
private theorem tab16_4_3 : rows 16 4 3=R16_4_3 := by rfl

private theorem cert100_3 : checkGraph true false false 3=true := by
  change (rows 15 3 3).all (afterFirst true false false 15 3 (rows 15 3 1) (rows 15 3 1) (rows 15 3 1))=true
  simp only [tab15_3_1, tab15_3_3]
  unfold R15_3_3
  repeat' (apply all_cons_of; · as_aux_lemma => decide +kernel)
  rfl

private theorem cert100_4 : checkGraph true false false 4=true := by
  change (rows 16 4 3).all (afterFirst true false false 16 4 (rows 16 4 1) (rows 16 4 1) (rows 16 4 1))=true
  simp only [tab16_4_1, tab16_4_3]
  unfold R16_4_3
  repeat' (apply all_cons_of; · as_aux_lemma => decide +kernel)
  rfl

private theorem cert010_3 : checkGraph false true false 3=true := by
  change (rows 15 3 2).all (afterFirst false true false 15 3 (rows 15 3 2) (rows 15 3 1) (rows 15 3 1))=true
  simp only [tab15_3_1, tab15_3_2]
  unfold R15_3_2
  repeat' (apply all_cons_of; · as_aux_lemma => decide +kernel)
  rfl

private theorem cert010_4 : checkGraph false true false 4=true := by
  change (rows 16 4 2).all (afterFirst false true false 16 4 (rows 16 4 2) (rows 16 4 1) (rows 16 4 1))=true
  simp only [tab16_4_1, tab16_4_2]
  unfold R16_4_2
  repeat' (apply all_cons_of; · as_aux_lemma => decide +kernel)
  rfl

private theorem cert001_3 : checkGraph false false true 3=true := by
  change (rows 15 3 2).all (afterFirst false false true 15 3 (rows 15 3 1) (rows 15 3 2) (rows 15 3 1))=true
  simp only [tab15_3_1, tab15_3_2]
  unfold R15_3_2
  repeat' (apply all_cons_of; · as_aux_lemma => decide +kernel)
  rfl

private theorem cert001_4 : checkGraph false false true 4=true := by
  change (rows 16 4 2).all (afterFirst false false true 16 4 (rows 16 4 1) (rows 16 4 2) (rows 16 4 1))=true
  simp only [tab16_4_1, tab16_4_2]
  unfold R16_4_2
  repeat' (apply all_cons_of; · as_aux_lemma => decide +kernel)
  rfl

private theorem cert011_1 : checkGraph false true true 1=true := by
  change (rows 14 1 2).all (afterFirst false true true 14 1 (rows 14 1 2) (rows 14 1 2) (rows 14 1 2))=true
  simp only [tab14_1_2]
  unfold R14_1_2
  repeat' (apply all_cons_of; · as_aux_lemma => decide +kernel)
  rfl

private theorem cert011_2 : checkGraph false true true 2=true := by
  change (rows 15 2 2).all (afterFirst false true true 15 2 (rows 15 2 2) (rows 15 2 2) (rows 15 2 2))=true
  simp only [tab15_2_2]
  unfold R15_2_2
  repeat' (apply all_cons_of; · as_aux_lemma => decide +kernel)
  rfl

private theorem cert011_3 : checkGraph false true true 3=true := by
  change (rows 16 3 2).all (afterFirst false true true 16 3 (rows 16 3 2) (rows 16 3 2) (rows 16 3 2))=true
  simp only [tab16_3_2]
  unfold R16_3_2
  repeat' (apply all_cons_of; · as_aux_lemma => decide +kernel)
  rfl

private theorem checked (u v w : Bool) (d : ℕ) (triangle : u=true → v=false ∧ w=false)
    (range : (bit u+bit v+bit w=1 ∧ 3≤d ∧ d≤4) ∨ (bit u+bit v+bit w=2 ∧ 1≤d ∧ d≤3)) :
    checkGraph u v w d=true := by
  cases u <;> cases v <;> cases w
  · simp [bit] at range
  · simp [bit] at range
    have ds : d=3 ∨ d=4 := by omega
    rcases ds with rfl|rfl
    · exact cert001_3
    · exact cert001_4
  · simp [bit] at range
    have ds : d=3 ∨ d=4 := by omega
    rcases ds with rfl|rfl
    · exact cert010_3
    · exact cert010_4
  · simp [bit] at range
    have ds : d=1 ∨ d=2 ∨ d=3 := by omega
    rcases ds with rfl|rfl|rfl
    · exact cert011_1
    · exact cert011_2
    · exact cert011_3
  · simp [bit] at range
    have ds : d=3 ∨ d=4 := by omega
    rcases ds with rfl|rfl
    · exact cert100_3
    · exact cert100_4
  · simp at triangle
  · simp at triangle
  · simp at triangle

private theorem row_mem (e d degree : ℕ) (r : Row) (p : r.p≤4) (q : r.q≤4) (hd : r.d≤d)
    (f : r.f≤5) (sum : r.f+r.p+r.q+r.d+degree=8) (rectangle : e+r.p*r.q≤16) :
    r∈rows e d degree := by
  have used : r.p+r.q+r.d+degree≤8 := by omega
  have rem : 8-(r.p+r.q+r.d+degree)=r.f := by omega
  unfold rows
  apply List.mem_flatMap.mpr; refine ⟨r.p,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_flatMap.mpr; refine ⟨r.q,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_flatMap.mpr; refine ⟨r.d,List.mem_range.mpr (by omega),?_⟩
  dsimp only; rw [if_pos ⟨used,rem ▸ f,rectangle⟩,rem]; exact List.mem_singleton.mpr rfl

private theorem find_cut (u v w : Bool) (e d : ℕ) (a b c l : Row)
    (cert : checkGraph u v w d=true) (edges : e=11+bit u+bit v+bit w+d)
    (ra : a∈rows e d (2+bit u)) (rb : b∈rows e d (1+bit v))
    (rc : c∈rows e d (1+bit w)) (rl : l∈rows e d (bit u+bit v+bit w))
    (ab : disjointRows e a b) (ac : disjointRows e a c)
    (al : u=true → disjointRows e a l) (bl : v=true → disjointRows e b l)
    (cl : w=true → disjointRows e c l) (region : complete e d a b c l) :
    ∃ f i j k z, cost u v w a b c l f i j k z≤17 := by
  unfold checkGraph at cert; dsimp only at cert; rw [←edges] at cert
  have ha := List.all_eq_true.mp cert a ra
  have counts := region
  dsimp only [complete] at counts
  have fit2 : fits e d (a.f+b.f) (a.p+b.p) (a.q+b.q) (a.d+b.d) := ⟨by omega,by omega,by omega,by omega⟩
  have fit3 : fits e d (a.f+b.f+c.f) (a.p+b.p+c.p) (a.q+b.q+c.q) (a.d+b.d+c.d) :=
    ⟨by omega,by omega,by omega,by omega⟩
  unfold afterFirst at ha; dsimp only at ha
  have hb := List.all_eq_true.mp ha b (List.mem_filter.mpr ⟨rb,decide_eq_true ⟨ab,fit2⟩⟩)
  have hc := List.all_eq_true.mp hb c (List.mem_filter.mpr ⟨rc,decide_eq_true ac⟩)
  rw [if_pos fit3] at hc
  have hl := List.all_eq_true.mp hc l (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨rl,decide_eq_true al⟩,decide_eq_true bl⟩)
  simp only [decide_eq_true (show complete e d a b c l ∧ (w=true → disjointRows e c l) from ⟨region,cl⟩),
    Bool.not_true,Bool.false_or] at hl
  unfold good at hl
  obtain ⟨f,_,hf⟩ := List.any_eq_true.mp hl
  obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hf
  obtain ⟨j,_,hj⟩ := List.any_eq_true.mp hi
  obtain ⟨k,_,hk⟩ := List.any_eq_true.mp hj
  obtain ⟨z,_,hz⟩ := List.any_eq_true.mp hk
  exact ⟨f,i,j,k,z,of_decide_eq_true hz⟩

variable {V : Type*} [Fintype V] (G : SimpleGraph V) (B : FiveHighParts V)

private structure Core (G : SimpleGraph V) (T : Finset V) where
  a : V
  b : V
  c : V
  l : V
  vertices : T={a,b,c,l}
  ab : a≠b
  ac : a≠c
  al : a≠l
  bc : b≠c
  bl : b≠l
  cl : c≠l
  hitB : G.Adj a b
  hitC : G.Adj a c
  miss : ¬G.Adj b c

private theorem chooseCore (T : Finset V) (ht : G.CliqueFree 3) (size : T.card=4)
    (many : 3≤(G.induce (T : Set V)).edgeFinset.card) : Nonempty (Core G T) := by
  classical
  have hub : ∃ a∈T,2≤attachments G T a := by
    by_contra! h
    have bound := sum_le_sum (g:=fun _ => (1:ℕ)) (fun x (hx : x∈T) => Nat.le_of_lt_succ (h x hx))
    rw [FiveHighParts.induced_volume,sum_const,Nat.nsmul_eq_mul,size] at bound
    omega
  obtain ⟨a,ha,deg⟩ := hub
  obtain ⟨N,sub,sz⟩ := exists_subset_card_eq (show 2≤(G.neighborFinset a∩T).card from deg)
  obtain ⟨b,c,bc,parts⟩ := card_eq_two.mp sz
  rw [parts] at sub
  obtain ⟨nb,hb⟩ := mem_inter.mp (sub (show b∈({b,c}:Finset V) by simp))
  obtain ⟨nc,hc⟩ := mem_inter.mp (sub (show c∈({b,c}:Finset V) by simp))
  have ab := (G.mem_neighborFinset _ _).mp nb
  have ac := (G.mem_neighborFinset _ _).mp nc
  have triple : ({a,b,c}:Finset V).card=3 := by simp [ab.ne,ac.ne,bc]
  have outside : ∃ l∈T,l∉({a,b,c}:Finset V) := by
    by_contra! h
    have := card_le_card (show T⊆{a,b,c} from h)
    omega
  obtain ⟨l,hl,out⟩ := outside
  simp only [mem_insert,mem_singleton,not_or] at out
  have al : a≠l := Ne.symm out.1; have bl : b≠l := Ne.symm out.2.1; have cl : c≠l := Ne.symm out.2.2
  have full : ({a,b,c,l}:Finset V)=T := by
    apply eq_of_subset_of_card_le (insert_subset ha (insert_subset hb (insert_subset hc (singleton_subset_iff.mpr hl))))
    simp [size,ab.ne,ac.ne,al,bc,bl,cl]
  exact ⟨⟨a,b,c,l,full.symm,ab.ne,ac.ne,al,bc,bl,cl,ab,ac,
    fun e => ht _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨ab,ac,e⟩)⟩⟩

omit [Fintype V] in
private theorem Core.sum4 {T : Finset V} (S : Core G T) (h : V → ℕ) :
    (∑ x∈T,h x)=h S.a+h S.b+h S.c+h S.l := by
  calc
    _ = ∑ x∈{S.a,S.b,S.c,S.l},h x := congrArg (fun T : Finset V => ∑ x∈T,h x) S.vertices
    _ = _ := by simp [S.ab,S.ac,S.al,S.bc,S.bl,S.cl,Nat.add_assoc]

private noncomputable def linked (x y : V) : Bool := decide (G.Adj x y)
private noncomputable def row (x : V) : Row :=
  ⟨attachments G B.F x,attachments G B.P x,attachments G B.Q x,8-G.degree x⟩

private theorem degree_sum (T : Finset V) (x : V) :
    attachments G T x=∑ y∈T,bit (linked G x y) := by
  classical
  have fs : T.filter (G.Adj x)=G.neighborFinset x∩T := by ext; simp [and_comm]
  simp [attachments,bit,linked,fs]

private theorem realize (ok : B.Valid G) (m : B.F.card=5) (p4 : B.P.card=4) (q4 : B.Q.card=4)
    (S : Core G B.K) (f i j k z : Bool) :
    ∃ color : V → Bool, lossOn G univ color=2*cost
      (linked G S.a S.l) (linked G S.b S.l) (linked G S.c S.l)
      (row G B S.a) (row G B S.b) (row G B S.c) (row G B S.l) f i j k z := by
  classical
  let paint (x : V) := if x=S.a then i else if x=S.b then j else if x=S.c then k else z
  have pa : paint S.a=i := by simp [paint]
  have pb : paint S.b=j := by simp [paint,S.ab.symm]
  have pc : paint S.c=k := by simp [paint,S.ac.symm,S.bc.symm]
  have pl : paint S.l=z := by simp [paint,S.al.symm,S.bl.symm,S.cl.symm]
  let edge (x y : V) : ℕ := if G.Adj x y ∧ paint x=paint y then 1 else 0
  have diag (x) : edge x x=0 := by simp [edge]
  have rev (x y) : edge y x=edge x y := by simp only [edge,G.adj_comm y x,show (paint y=paint x) ↔ (paint x=paint y) from eq_comm]
  have value (x y) : edge x y=bit (linked G x y && (paint x==paint y)) := by simp [edge,bit,linked]
  have inside : lossOn G B.K paint=2*internal (linked G S.a S.l) (linked G S.b S.l) (linked G S.c S.l) i j k z := by
    change (∑ x∈B.K,∑ y∈B.K,edge x y)=_
    simp only [S.sum4 G]
    rw [diag S.a,diag S.b,diag S.c,diag S.l,rev S.a S.b,rev S.a S.c,rev S.a S.l,rev S.b S.c,rev S.b S.l,rev S.c S.l]
    simp only [value,pa,pb,pc,pl,internal,show linked G S.a S.b=true from decide_eq_true S.hitB,
      show linked G S.a S.c=true from decide_eq_true S.hitC,show linked G S.b S.c=false from decide_eq_false S.miss,
      Bool.true_and,Bool.false_and,show bit false=0 from rfl]
    omega
  have term (x : V) :
      (if paint x=f then 1 else 0)*(G.neighborFinset x∩B.F).card+
      (if paint x=false then 1 else 0)*(G.neighborFinset x∩B.P).card+
      (if paint x=true then 1 else 0)*(G.neighborFinset x∩B.Q).card=charge f (paint x) (row G B x) := by
    cases f <;> cases paint x <;> simp [charge,row,attachments]
  obtain ⟨color,h⟩ := B.realize G ok f true (!f) (!f) paint
  refine ⟨color,h.trans ?_⟩
  have fixed : (3*((if (!f)=f then 1 else 0)*B.F.card+(if (!f)=false then 1 else 0)*B.P.card)+
      2*((if (!f)=f then 1 else 0)*B.F.card+(if (!f)=true then 1 else 0)*B.Q.card))=
      (if f then 12 else 8) := by cases f <;> simp [m,p4,q4]
  simp only [score,Bool.true_eq_false,if_false,zero_mul,zero_add,term,fixed,inside,S.sum4 G,pa,pb,pc,pl,cost]
  omega

/-- At 86 edges every maximal triangle-free graph on 22 vertices of maximum
degree at most nine with exactly five degree-nine vertices admits a cut
with at most seventeen monochromatic edges. -/
theorem five_high_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (five : (univ.filter fun x => G.degree x=9).card=5) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  obtain ⟨T,ok,profile,m,frontier⟩ := TwoBlocks86.residual_frontier G sat order mass cap five bad
  let g := (G.induce (T.K : Set V)).edgeFinset.card
  let d := deficit G T.K
  let e := T.crossEdges G
  change e=9+g+d ∧ ((g=3 ∧ 3≤d ∧ d≤4) ∨ (g=4 ∧ 1≤d ∧ d≤3)) at frontier
  have ps : T.P.card=4 := by have := profile.side; omega
  have qs : T.Q.card=4 := profile.otherSide.trans ps
  have sz : T.K.card=4 := by have := profile.remainder; omega
  obtain ⟨S⟩ := chooseCore G T.K sat.prop sz (by change 3≤g; omega)
  let u := linked G S.a S.l
  let v := linked G S.b S.l
  let w := linked G S.c S.l
  let r := row G T
  have atA : S.a∈T.K := (congrArg (fun T : Finset V => S.a∈T) S.vertices).mpr (by simp)
  have atB : S.b∈T.K := (congrArg (fun T : Finset V => S.b∈T) S.vertices).mpr (by simp)
  have atC : S.c∈T.K := (congrArg (fun T : Finset V => S.c∈T) S.vertices).mpr (by simp)
  have atL : S.l∈T.K := (congrArg (fun T : Finset V => S.l∈T) S.vertices).mpr (by simp)
  have diag (x : V) : bit (linked G x x)=0 := by simp [bit,linked]
  have symm (x y : V) : linked G y x=linked G x y := by simp only [linked,G.adj_comm y x]
  have ab : bit (linked G S.a S.b)=1 := by simp [bit,linked,S.hitB]
  have ac : bit (linked G S.a S.c)=1 := by simp [bit,linked,S.hitC]
  have bc : bit (linked G S.b S.c)=0 := by simp [bit,linked,S.miss]
  have degA : attachments G T.K S.a=2+bit u := by rw [degree_sum,S.sum4 G,diag,ab,ac]
  have degB : attachments G T.K S.b=1+bit v := by rw [degree_sum,S.sum4 G,diag,symm S.a S.b,ab,bc]
  have degC : attachments G T.K S.c=1+bit w := by rw [degree_sum,S.sum4 G,diag,symm S.a S.c,symm S.b S.c,ac,bc]
  have degL : attachments G T.K S.l=bit u+bit v+bit w := by
    rw [degree_sum,S.sum4 G,diag,symm S.a S.l,symm S.b S.l,symm S.c S.l,add_zero]
  have volume := FiveHighParts.induced_volume G T.K
  rw [S.sum4 G,degA,degB,degC,degL] at volume
  change 2+bit u+(1+bit v)+(1+bit w)+(bit u+bit v+bit w)=2*g at volume
  have triangle : u=true → v=false ∧ w=false := by
    intro hit
    have al : G.Adj S.a S.l := of_decide_eq_true hit
    exact ⟨decide_eq_false (fun bl => sat.prop _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨S.hitB,al,bl⟩)),
      decide_eq_false (fun cl => sat.prop _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨S.hitC,al,cl⟩))⟩
  have cert := checked u v w d triangle (by rcases frontier.2 with h|h <;> omega)
  have ds : (r S.a).d+(r S.b).d+(r S.c).d+(r S.l).d=d := (S.sum4 G (fun x => 8-G.degree x)).symm
  have ins (x : V) (hx : x∈T.K) (dx : (r x).d≤d) : r x∈rows e d (attachments G T.K x) := by
    have bound (U : Finset V) : attachments G U x≤U.card := card_le_card inter_subset_right
    have deg := profile.localDegree x hx
    change (r x).d+(r x).f+(r x).p+(r x).q+attachments G T.K x=8 at deg
    have rect := profile.missing x
    rw [ps,qs] at rect
    exact row_mem _ _ _ _ ((bound T.P).trans_eq ps) ((bound T.Q).trans_eq qs) dx ((bound T.F).trans_eq m) (by omega) rect
  have ra := ins S.a atA (by omega)
  have rb := ins S.b atB (by omega)
  have rc := ins S.c atC (by omega)
  have rl := ins S.l atL (by omega)
  rw [degA] at ra; rw [degB] at rb; rw [degC] at rc; rw [degL] at rl
  have pair (x y : V) (xy : G.Adj x y) : disjointRows e (r x) (r y) := by
    have h := profile.alongEdge x y xy
    rw [m,ps,qs] at h; exact h
  have reg : complete e d (r S.a) (r S.b) (r S.c) (r S.l) := by
    have f := profile.commonDegree; rw [S.sum4 G,m] at f
    change deficit G T.F+((r S.a).f+(r S.b).f+(r S.c).f+(r S.l).f)=3*5 at f
    have p := profile.leftDegree; rw [S.sum4 G,ps] at p
    change deficit G T.P+e+((r S.a).p+(r S.b).p+(r S.c).p+(r S.l).p)=5*4 at p
    have q := profile.rightDegree; rw [S.sum4 G,qs] at q
    change deficit G T.Q+e+((r S.a).q+(r S.b).q+(r S.c).q+(r S.l).q)=6*4 at q
    have left := profile.leftBudget; have right := profile.rightBudget; rw [m] at left right
    change deficit G T.P+d+0≤5 at left; change deficit G T.Q+d+0≤5 at right
    have total := profile.totalDeficit; change deficit G T.F+deficit G T.P+deficit G T.Q+d=9 at total
    dsimp only [complete]; exact ⟨by omega,by omega,by omega,ds,by omega,by omega,by omega⟩
  obtain ⟨f,i,j,k,z,small⟩ := find_cut u v w e d _ _ _ _ cert (by omega) ra rb rc rl
    (pair _ _ S.hitB) (pair _ _ S.hitC) (fun h => pair _ _ (of_decide_eq_true h))
    (fun h => pair _ _ (of_decide_eq_true h)) (fun h => pair _ _ (of_decide_eq_true h)) reg
  obtain ⟨color,h⟩ := realize G T ok m ps qs S f i j k z
  exact bad ⟨color,h.trans_le (Nat.mul_le_mul_left 2 small)⟩

/-- All cases up to five degree-nine vertices give the required cut. -/
theorem at_most_five (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (few : (univ.filter fun x => G.degree x=9).card≤5) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  by_cases h : (univ.filter fun x => G.degree x=9).card≤4
  · exact ThreeIso86.at_most_four G sat order mass cap h
  · exact five_high_cut G sat order mass cap (by omega)

/-- In this stratum a counterexample must have six or seven degree-nine
vertices, and those vertices form an independent set. -/
theorem remaining_counts (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤9)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let A := univ.filter fun x => G.degree x=9
    (A.card=6 ∨ A.card=7) ∧ (∀ x∈A,∀ y∈A,¬G.Adj x y) := by
  intro A
  have lo : ¬A.card≤5 := fun h => bad (at_most_five G sat order mass cap h)
  obtain ⟨_,hi,ind⟩ := ThreeIso86.remaining_counts G sat order mass cap bad
  change A.card≤7 at hi
  exact ⟨by omega,ind⟩

#print axioms five_high_cut
#print axioms at_most_five
#print axioms remaining_counts

end Erdos23AdjacentNine.FiveCut86
