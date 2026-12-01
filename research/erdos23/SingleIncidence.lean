import FullCycle
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.NatAntidiagonal

/-! A residual pentagon with one unit of degree deficit. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine
open private neighbor_independent residual_edge_frame from AdjacentNine
namespace FullCycle
open private around incidence apart flip nonroot_budget from FullCycle
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The row indexed by k-j gives cyclic class sizes, starting at the unique
representative j met by the exceptional vertex. -/
def profile (j k i : Fin 5) : ℕ :=
  let rows : Fin 5 → Fin 5 → ℕ := ![![3,3,5,5,3],![3,3,4,5,4],![4,3,4,4,4],
    ![4,4,4,4,3],![3,4,5,4,3]]
  rows (k-j) (i-j)

private theorem table : ∀ j k i : Fin 5,
    profile j k (i-1)+profile j k (i+1)+(if i=j then 1 else 0)+(if i=k then 1 else 0)=8 := by decide

private theorem invert (a b : Fin 5 → ℕ) (eqs : ∀ i,a (i-1)+a (i+1)=b (i-1)+b (i+1)) :
    ∀ i,a i=b i := by
  have h0 := eqs 0
  have h1 := eqs 1
  have h2 := eqs 2
  have h3 := eqs 3
  have h4 := eqs 4
  change a 4+a 1=b 4+b 1 at h0
  change a 0+a 2=b 0+b 2 at h1
  change a 1+a 3=b 1+b 3 at h2
  change a 2+a 4=b 2+b 4 at h3
  change a 3+a 0=b 3+b 0 at h4
  intro i
  fin_cases i
  · change a 0=b 0; omega
  · change a 1=b 1; omega
  · change a 2=b 2; omega
  · change a 3=b 3; omega
  · change a 4=b 4; omega

private theorem unit {W : Type*} (S : Finset W) (w : W → ℕ) (h : (∑ x∈S,w x)=1) :
    ∃ a∈S,∀ x∈S,w x=if x=a then 1 else 0 := by
  classical
  obtain ⟨a,am,ha⟩ : ∃ a∈S,w a≠0 := by
    by_contra! z
    have := sum_eq_zero z
    omega
  have split := sum_erase_add (s:=S) w am
  rw [h] at split
  have hz : (∑ x∈S.erase a,w x)=0 := by omega
  refine ⟨a,am,?_⟩
  intro x xm
  split
  · next e => subst x; omega
  · next ne => exact (sum_eq_zero_iff.mp hz) x (mem_erase.mpr ⟨ne,xm⟩)

private theorem sides : ∀ i j : Fin 5,step i j=true ↔ j=i-1 ∨ j=i+1 := by decide
private theorem distinct_sides : ∀ i : Fin 5,i-1≠i+1 := by decide

/-- The two roots and the exceptional vertex account for every missing edge
between consecutive regular classes. There are exactly nineteen regular
vertices, with the explicit cyclic class sizes in profile. -/
theorem single_incidence_model (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (f : Fin 5 → V) (inj : Function.Injective f)
    (away : ∀ i, ¬G.Adj u (f i) ∧ ¬G.Adj v (f i))
    (cycle : ∀ i j,step i j=true → G.Adj (f i) (f j))
    (one : (∑ i, (8-G.degree (f i)))=1) :
    let K := ({u,v}:Finset V)ᶜ
    ∃ e∈K,∃ j k : Fin 5,∃ tag : V → Fin 5,
      let Q := K.erase e
      Q.card=19 ∧ (∀ i,G.Adj (f i) e ↔ i=j) ∧
      (∀ i,G.degree (f i)+(if i=k then 1 else 0)=8) ∧
      (∀ i,∀ x∈Q,G.Adj (f i) x ↔ step i (tag x)=true) ∧
      (∀ i,(Q.filter (fun x => tag x=i)).card=profile j k i) ∧
      (∀ x∈Q,∀ y∈Q,G.Adj x y ↔ step (tag x) (tag y)=true ∧
        ¬(G.Adj u x ∧ G.Adj u y) ∧ ¬(G.Adj v x ∧ G.Adj v y) ∧ ¬(G.Adj e x ∧ G.Adj e y)) := by
  classical
  intro K
  let T (x : V) := univ.filter fun i => G.Adj (f i) x
  obtain ⟨shapes,_⟩ := incidence G sat.prop (u:=u) (v:=v) f away cycle
  have sum := (near_full_pentagon G sat order mass cap uv du dv f inj away cycle).1.trans one
  obtain ⟨e,em,counts⟩ := unit K (fun x => 2-(T x).card) sum
  obtain ⟨k,_,degrees⟩ := unit univ (fun i => 8-G.degree (f i)) one
  have deg (i) : G.degree (f i)+(if i=k then 1 else 0)=8 := by
    have h := degrees i (mem_univ _)
    have := cap (f i)
    by_cases ik : i=k <;> simp [ik] at h ⊢ <;> omega
  let Q := K.erase e
  have cc : K.card=20 := by simp [K,card_compl,uv.ne,order]
  have qc : Q.card=19 := by simp [Q,card_erase_of_mem em,cc]
  have ec := counts e em
  change 2-(T e).card=(if e=e then 1 else 0) at ec
  rw [if_pos rfl] at ec
  obtain ⟨j,hj⟩ := card_eq_one.mp (show (T e).card=1 by omega)
  have exc (i) : G.Adj (f i) e ↔ i=j := calc
    _ ↔ i∈T e := by simp [T]
    _ ↔ _ := by rw [hj,mem_singleton]
  have two (x) (xm : x∈Q) : (T x).card=2 := by
    obtain ⟨ne,h⟩ := mem_erase.mp xm
    have c := counts x h
    rw [if_neg ne] at c
    have bound : (T x).card≤2 := (shapes x).1
    omega
  have chooseTag (x : V) : ∃ t,x∈Q → T x=around t := by
    by_cases h : x∈Q
    · obtain ⟨t,p⟩ := (shapes x).2 (two x h)
      exact ⟨t,fun _ => p⟩
    · exact ⟨0,fun p => (h p).elim⟩
  choose tag tagged using chooseTag
  have rep (i) (x) (xm : x∈Q) : G.Adj (f i) x ↔ step i (tag x)=true := calc
    _ ↔ i∈T x := by simp [T]
    _ ↔ i∈around (tag x) := by rw [tagged x xm]
    _ ↔ _ := by simp [around,flip (tag x) i]
  let B (i : Fin 5) := Q.filter fun x => tag x=i
  have recur (i : Fin 5) : (B (i-1)).card+(B (i+1)).card+(if i=j then 1 else 0)=G.degree (f i) := by
    have dis : Disjoint (B (i-1)) (B (i+1)) := Finset.disjoint_left.mpr
      fun _ a b => distinct_sides i ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)
    have regular : Q.filter (G.Adj (f i))=B (i-1) ∪ B (i+1) := by
      ext x
      by_cases h : x∈Q
      · simp [B,h,rep i x h,sides]
      · simp [B,h]
    have neighbors : K.filter (G.Adj (f i))=G.neighborFinset (f i) := by
      ext x
      simp only [mem_filter,G.mem_neighborFinset,and_iff_right_iff_imp]
      intro a
      exact mem_compl.mpr (by
        simp only [mem_insert,mem_singleton]
        rintro (rfl|rfl)
        · exact (away i).1 a.symm
        · exact (away i).2 a.symm)
    have det : ({e}:Finset V).filter (G.Adj (f i))=(if i=j then {e} else ∅) := by
      by_cases h : i=j <;> simp [filter_singleton,exc,h]
    have ksplit : K=Q∪{e} := by simp [Q,em]
    have ne : Disjoint Q {e} := by simp [Q]
    calc
      _ = (Q.filter (G.Adj (f i))).card+(({e}:Finset V).filter (G.Adj (f i))).card := by
        rw [regular,card_union_of_disjoint dis,det]; split <;> simp_all
      _ = (K.filter (G.Adj (f i))).card := by
        conv_rhs => rw [ksplit,filter_union,card_union_of_disjoint (ne.mono (filter_subset ..) (filter_subset ..))]
      _ = _ := by rw [neighbors,G.card_neighborFinset_eq_degree]
  have sizes := invert (fun i => (B i).card) (profile j k) (fun i => by
    have a := recur i
    have b := deg i
    have c := table j k i
    omega)
  have forward (x) (xm : x∈Q) (y) (ym : y∈Q) (xy : G.Adj x y) : step (tag x) (tag y)=true := by
    apply (apart ..).mp
    rw [←tagged x xm,←tagged y ym]
    exact Finset.disjoint_left.mpr fun i im jm => neighbor_independent G sat.prop (f i) x y
      ((G.mem_neighborFinset _ _).mpr (mem_filter.mp im).2)
      ((G.mem_neighborFinset _ _).mpr (mem_filter.mp jm).2) xy
  refine ⟨e,em,j,k,tag,qc,exc,deg,rep,sizes,?_⟩
  intro x xm y ym
  have blocker (w : V) (xy : G.Adj x y) : ¬(G.Adj w x ∧ G.Adj w y) := fun h => neighbor_independent G sat.prop w x y
    ((G.mem_neighborFinset _ _).mpr h.1) ((G.mem_neighborFinset _ _).mpr h.2) xy
  constructor
  · intro xy
    exact ⟨forward x xm y ym xy,blocker u xy,blocker v xy,blocker e xy⟩
  · rintro ⟨xy,hu,hv,he⟩
    by_contra miss
    have ne : x≠y := by
      rintro rfl
      have impossible : ∀ t : Fin 5,step t t=false := by decide
      rw [impossible] at xy
      contradiction
    obtain ⟨s,hi,hj,ci,cj⟩ := exists_of_maximal_cliqueFree_not_adj (n:=2) sat ne miss
    have one' : s.card=1 := by have h := ci.2; rw [card_insert_of_notMem hi] at h; omega
    obtain ⟨w,rfl⟩ := card_eq_one.mp one'
    have xw : G.Adj x w := ci.1 (by simp) (by simp) (by simpa using hi)
    have yw : G.Adj y w := cj.1 (by simp) (by simp) (by simpa using hj)
    by_cases hw : w∈Q
    · exact Finset.disjoint_left.mp ((apart ..).mpr xy)
        (mem_filter.mpr ⟨mem_univ _,forward x xm w hw xw⟩)
        (mem_filter.mpr ⟨mem_univ _,forward y ym w hw yw⟩)
    · by_cases we : w=e
      · exact he ⟨we ▸ xw.symm,we ▸ yw.symm⟩
      have wk : w∉K := fun k => hw (mem_erase.mpr ⟨we,k⟩)
      simp only [K,mem_compl,mem_insert,mem_singleton,not_not] at wk
      rcases wk with rfl|rfl
      · exact hu ⟨xw.symm,yw.symm⟩
      · exact hv ⟨xw.symm,yw.symm⟩

#print axioms single_incidence_model

private def viable (a t : ℕ) : Prop := 0<a → 1≤t ∧ t≤2 ∧ (2≤a → t=1)

private theorem five_rows (a b c d e : ℕ) (sum : a+b+c+d+e=5)
    (h0 : viable a (e+b+2)) (h1 : viable b (a+c))
    (h2 : viable c (b+d)) (h3 : viable d (c+e)) (h4 : viable e (d+a)) : False := by
  unfold viable at *
  omega

private theorem row_impossible (a : Fin 5 → ℕ) (j : Fin 5) (sum : ∑ i,a i=5)
    (h : ∀ i,viable (a i) (a (i-1)+a (i+1)+(if i=j then 2 else 0))) : False := by
  let b (i : Fin 5) := a (j+i)
  have sb : ∑ i,b i=5 := (Equiv.sum_comp (Equiv.addLeft j) a).trans sum
  have rel : ∀ (x y : Fin 5), (x+y)-1=x+(y-1) ∧ (x+y)+1=x+(y+1) ∧ (x+y=x ↔ y=0) := by decide
  have eq (i : Fin 5) := h (j+i)
  simp only [(rel _ _).1,(rel _ _).2.1,(rel _ _).2.2] at eq
  have hb (i : Fin 5) : viable (b i) (b (i-1)+b (i+1)+(if i=0 then 2 else 0)) := eq i
  have h0 := hb 0
  have h1 := hb 1
  have h2 := hb 2
  have h3 := hb 3
  have h4 := hb 4
  rw [if_neg (by decide : (1:Fin 5)≠0),Nat.add_zero] at h1
  rw [if_neg (by decide : (2:Fin 5)≠0),Nat.add_zero] at h2
  rw [if_neg (by decide : (3:Fin 5)≠0),Nat.add_zero] at h3
  rw [if_neg (by decide : (4:Fin 5)≠0),Nat.add_zero] at h4
  apply five_rows (b 0) (b 1) (b 2) (b 3) (b 4) _ h0 h1 h2 h3 h4
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,←add_assoc] at sb
  exact sb

private theorem exclude_root (order : Fintype.card V=22) (mass : G.edgeFinset.card=86)
    (cap : ∀ x,G.degree x≤8) (ht : G.CliqueFree 3) {r s e : V} (rs : G.Adj r s) (dr : G.degree r=7)
    (ds : G.degree s=7) (re : G.Adj r e) (em : e∈({r,s}:Finset V)ᶜ)
    (f : Fin 5 → V) (away : ∀ i, ¬G.Adj r (f i) ∧ ¬G.Adj s (f i))
    (j : Fin 5) (tag : V → Fin 5) (exc : ∀ i,G.Adj (f i) e ↔ i=j)
    (deg : ∀ i,G.degree (f i)+(if i=j then 1 else 0)=8)
    (Q : Finset V) (hq : Q=({r,s}:Finset V)ᶜ.erase e)
    (rep : ∀ i,∀ x∈Q,G.Adj (f i) x ↔ step i (tag x)=true)
    (rel : ∀ x∈Q,∀ y∈Q,G.Adj x y ↔ step (tag x) (tag y)=true ∧
      ¬(G.Adj r x ∧ G.Adj r y) ∧ ¬(G.Adj s x ∧ G.Adj s y) ∧ ¬(G.Adj e x ∧ G.Adj e y)) : False := by
  classical
  let P := ((G.neighborFinset r).erase s).erase e
  have es : e≠s := fun eq => mem_compl.mp em (eq ▸ by simp)
  have er : e≠r := re.ne.symm
  have ps : P⊆Q := by
    intro x xm
    obtain ⟨xe,q⟩ := mem_erase.mp xm
    obtain ⟨xs,z⟩ := mem_erase.mp q
    rw [hq]
    exact mem_erase.mpr ⟨xe,by
      simp only [mem_compl,mem_insert,mem_singleton,not_or]
      exact ⟨((G.mem_neighborFinset _ _).mp z).ne.symm,xs⟩⟩
  have pc : P.card=5 := by
    rw [show P=((G.neighborFinset r).erase s).erase e from rfl,
      card_erase_of_mem (mem_erase.mpr ⟨es,(G.mem_neighborFinset _ _).mpr re⟩),
      card_erase_of_mem ((G.mem_neighborFinset _ _).mpr rs),G.card_neighborFinset_eq_degree,dr]
  let B (i : Fin 5) := P.filter fun x => tag x=i
  let a (i : Fin 5) := (B i).card
  have asize : (∑ i, a i)=5 := (card_eq_sum_card_fiberwise (f:=tag) (s:=P) (t:=univ) (by simp)).symm.trans pc
  have rP (x) (h : x∈P) : G.Adj r x := (G.mem_neighborFinset _ _).mp (mem_erase.mp (mem_erase.mp h).2).2
  have pj : f j∉P := fun h => (away j).1 (rP _ h)
  have sep : Disjoint ({r,s}:Finset V) (insert (f j) P) := by
    refine Finset.disjoint_left.mpr fun x xm xp => ?_
    rcases mem_insert.mp xp with y|y
    · subst x
      simp only [mem_insert,mem_singleton] at xm
      rcases xm with h|h
      · exact (away j).2 (h ▸ rs.symm)
      · exact (away j).1 (h ▸ rs)
    · exact (mem_compl.mp ((mem_erase.mp (hq ▸ ps y : x∈({r,s}:Finset V)ᶜ.erase e)).2)) xm
  have bud := nonroot_budget G order mass cap rs dr ds _ sep
  rw [sum_insert pj] at bud
  have dj := deg j
  rw [if_pos rfl] at dj
  have budget : (∑ x∈P,(8-G.degree x))≤1 := by omega
  have ap (x) (xm : x∈P) : G.degree x+a (tag x-1)+a (tag x+1)+(if tag x=j then 2 else 0)=9 := by
    let t := tag x
    let A := Q.filter (G.Adj (f t))
    have rx := rP x xm
    have nx (z) (rz : G.Adj r z) : ¬G.Adj z x :=
      neighbor_independent G ht r z x ((G.mem_neighborFinset _ _).mpr rz) ((G.mem_neighborFinset _ _).mpr rx)
    have ra : r∉A := fun h => (away t).1 (mem_filter.mp h).2.symm
    have sr (z) (zq : z∈Q) : z∈P ↔ G.Adj r z := by
      obtain ⟨ze,zk⟩ := mem_erase.mp (hq ▸ zq : z∈({r,s}:Finset V)ᶜ.erase e)
      have zs : z≠s := fun eq => mem_compl.mp zk (eq ▸ by simp)
      simp [P,ze,zs]
    have neigh : G.neighborFinset x=insert r (A\P) := by
      ext z
      by_cases zr : z=r
      · subst z; simp [rx.symm]
      by_cases zs : z=s
      · subst z; simp [A,hq,zr,show ¬G.Adj x s from fun h => nx _ rs h.symm]
      by_cases ze : z=e
      · subst z; simp [A,hq,zr,show ¬G.Adj x e from fun h => nx _ re h.symm]
      have zq : z∈Q := by simp [hq,zr,zs,ze]
      simpa [zr,A,zq,rep t z zq,sr z zq,rx,nx _ rs,nx _ re,t] using rel x (ps xm) z zq
    have cards := congrArg card neigh
    rw [G.card_neighborFinset_eq_degree,card_insert_of_notMem (fun h => ra (mem_sdiff.mp h).1)] at cards
    have parts : A∩P=B (t-1)∪B (t+1) := by
      ext z
      by_cases zp : z∈P
      · simp [A,B,zp,ps zp,rep t z (ps zp),sides]
      · simp [B,zp]
    have dis : Disjoint (B (t-1)) (B (t+1)) := Finset.disjoint_left.mpr
      fun _ l m => distinct_sides t ((mem_filter.mp l).2.symm.trans (mem_filter.mp m).2)
    have split := card_sdiff_add_card_inter A P
    rw [parts,card_union_of_disjoint dis] at split
    have Qn : A=(G.neighborFinset (f t)).erase e := by
      ext z
      have az (h : G.Adj (f t) z) : z≠r ∧ z≠s :=
        ⟨fun eq => (away t).1 (eq ▸ h.symm),fun eq => (away t).2 (eq ▸ h.symm)⟩
      simp only [A,hq,mem_filter,mem_erase,mem_compl,mem_insert,mem_singleton,G.mem_neighborFinset,not_or]
      grind
    change (A\P).card+(a (t-1)+a (t+1))=A.card at split
    rw [congrArg card Qn] at split
    change G.degree x+a (t-1)+a (t+1)+(if t=j then 2 else 0)=9
    have dt := deg t
    by_cases tj : t=j
    · rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr ((exc t).mpr tj)),G.card_neighborFinset_eq_degree] at split
      rw [if_pos tj] at dt ⊢
      omega
    · rw [erase_eq_of_notMem (fun h => tj ((exc t).mp ((G.mem_neighborFinset _ _).mp h))),G.card_neighborFinset_eq_degree] at split
      rw [if_neg tj] at dt ⊢
      omega
  refine row_impossible a j asize fun i ai => ?_
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<(B i).card from ai)
  have row (z) (zm : z∈B i) := (mem_filter.mp zm).2 ▸ ap z (mem_filter.mp zm).1
  have rx := row x hx
  have cx := cap x
  have dx := single_le_sum (f:=fun x => 8-G.degree x) (fun _ _ => Nat.zero_le _) (mem_filter.mp hx).1
  refine ⟨by omega,by omega,?_⟩
  intro large
  by_contra h
  have every (z) (zm : z∈B i) : 1≤8-G.degree z := by have := row z zm; omega
  have all := sum_le_sum every
  have more := sum_le_sum_of_subset (f:=fun x => 8-G.degree x) (filter_subset (fun x => tag x=i) P)
  change (∑ _z∈B i,1)≤∑ z∈B i,(8-G.degree z) at all
  simp only [sum_const,Nat.nsmul_eq_mul,mul_one] at all
  change 2≤(B i).card at large
  change (∑ z∈B i,(8-G.degree z))≤_ at more
  omega

/-- If every common nonneighbor sees at least two representatives, the
exceptional vertex lies on a root side and its unique neighbor on the
pentagon has degree eight. Only the adjacent-index and distance-two
class profiles survive. This applies to every transversal of a residual
pentagon blow-up. -/
theorem single_incidence_distinct_indices (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7)
    (f : Fin 5 → V) (inj : Function.Injective f)
    (away : ∀ i, ¬G.Adj u (f i) ∧ ¬G.Adj v (f i))
    (cycle : ∀ i j,step i j=true → G.Adj (f i) (f j))
    (one : (∑ i, (8-G.degree (f i)))=1)
    (covered : ∀ x, ¬G.Adj u x → ¬G.Adj v x →
      ∃ a b : Fin 5, a≠b ∧ G.Adj (f a) x ∧ G.Adj (f b) x) :
    let K := ({u,v}:Finset V)ᶜ
    ∃ e∈K,∃ j k : Fin 5,∃ tag : V → Fin 5,
      let Q := K.erase e
      j≠k ∧ G.degree (f j)=8 ∧ (G.Adj u e ∨ G.Adj v e) ∧
      (∀ i,G.Adj (f i) e ↔ i=j) ∧
      (∀ i,G.degree (f i)+(if i=k then 1 else 0)=8) ∧
      (∀ i,∀ x∈Q,G.Adj (f i) x ↔ step i (tag x)=true) ∧
      (∀ i,(Q.filter (fun x => tag x=i)).card=profile j k i) ∧
      (∀ x∈Q,∀ y∈Q,G.Adj x y ↔ step (tag x) (tag y)=true ∧
        ¬(G.Adj u x ∧ G.Adj u y) ∧ ¬(G.Adj v x ∧ G.Adj v y) ∧ ¬(G.Adj e x ∧ G.Adj e y)) := by
  classical
  intro K
  obtain ⟨e,em,j,k,tag,_,exc,deg,rep,width,rel⟩ := single_incidence_model G sat order mass cap uv du dv f inj away cycle one
  have center : G.Adj u e ∨ G.Adj v e := by
    by_contra! no
    obtain ⟨a,b,ab,ai,bi⟩ := covered e no.1 no.2
    exact ab (((exc a).mp ai).trans ((exc b).mp bi).symm)
  have distinct : j≠k := by
    rintro rfl
    rcases center with ue|ve
    · exact exclude_root G order mass cap sat.prop uv du dv ue em f away j tag exc deg _ rfl rep rel
    · have swap : ({v,u}:Finset V)=({u,v}:Finset V) := pair_comm v u
      apply exclude_root G order mass cap sat.prop uv.symm dv du ve (swap ▸ em) f
        (fun i => (away i).symm) j tag exc deg _ (by rw [swap]) rep
      intro x xm y ym
      rw [rel x xm y ym]
      tauto
  refine ⟨e,em,j,k,tag,distinct,?_,center,exc,deg,rep,width,rel⟩
  simpa [distinct] using deg j

#print axioms single_incidence_distinct_indices

/-- In either nonbipartite thirteen-edge residual, every choice of one
representative per cyclic class with total deficit one induces one of the
two noncoincident profiles. -/
theorem thirteen_single_incidence (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    (G.induce (F:Set V)).edgeFinset.card=13 →
    (¬∃ r∈F,∃ s∈F,G.Adj r s ∧ (G.neighborFinset r∩F)∪(G.neighborFinset s∩F)=F) →
    ∃ label : V → Fin 5,
      (∀ x∈F,∀ y∈F,G.Adj x y ↔ step (label x) (label y)=true) ∧
      (∃ f : Fin 5 → V,∀ i,f i∈F ∧ label (f i)=i) ∧
      ∀ f : Fin 5 → V,(∀ i,f i∈F ∧ label (f i)=i) → (∑ i,(8-G.degree (f i)))=1 →
      ∃ e : V,∃ j k : Fin 5,∃ tag : V → Fin 5,
        let Q := ({u,v}:Finset V)ᶜ.erase e
        j≠k ∧ G.degree (f j)=8 ∧ (G.Adj u e ∨ G.Adj v e) ∧
        (∀ i,G.Adj (f i) e ↔ i=j) ∧
        (∀ i,G.degree (f i)+(if i=k then 1 else 0)=8) ∧
        (∀ i,∀ x∈Q,G.Adj (f i) x ↔ step i (tag x)=true) ∧
        (∀ i,(Q.filter (fun x => tag x=i)).card=profile j k i) := by
  classical
  intro F size no
  have fc := (residual_edge_frame G sat.prop order cap uv du dv).1
  obtain ⟨label,shape,t,r,rev,width⟩ := thirteen_two_pentagons G sat.prop F fc size no
  have adj (x) (xm : x∈F) (y) (ym : y∈F) : G.Adj x y ↔ step (label x) (label y)=true := by
    simpa [step] using shape x xm y ym
  have nz : ∀ (b : Bool) (i : Fin 5),
      0<(if b then (![1,1,2,2,2] : Fin 5 → ℕ) else ![1,1,3,2,1]) i := by decide
  have nonempty (i : Fin 5) : ∃ x,x∈F ∧ label x=i := by
    obtain ⟨x,m⟩ := card_pos.mp ((width i) ▸ nz t _)
    exact ⟨x,(mem_filter.mp m)⟩
  choose f0 data0 using nonempty
  refine ⟨label,adj,⟨f0,data0⟩,?_⟩
  intro f data one
  have inj : Function.Injective f := fun {a b} e => (data a).2.symm.trans ((congrArg label e).trans (data b).2)
  have away (i) : ¬G.Adj u (f i) ∧ ¬G.Adj v (f i) := by simpa [F] using (data i).1
  have cycle (i j) (e : step i j=true) : G.Adj (f i) (f j) := (adj _ (data i).1 _ (data j).1).mpr (by simpa only [(data _).2] using e)
  have sides' : ∀ i : Fin 5,step (i-1) i=true ∧ step (i+1) i=true := by decide
  have covered (x) (ux : ¬G.Adj u x) (vx : ¬G.Adj v x) :
      ∃ a b : Fin 5,a≠b ∧ G.Adj (f a) x ∧ G.Adj (f b) x := by
    have xf : x∈F := by simp [F,ux,vx]
    let i := label x
    have touches (k) (p : step k i=true) : G.Adj (f k) x := (adj _ (data k).1 x xf).mpr (by simpa only [(data k).2] using p)
    exact ⟨i-1,i+1,distinct_sides i,touches _ (sides' i).1,touches _ (sides' i).2⟩
  obtain ⟨e,_,j,k,tag,jk,full,center,exc,deg,rep,classes,_⟩ :=
    single_incidence_distinct_indices G sat order mass cap uv du dv f inj away cycle one covered
  exact ⟨e,j,k,tag,jk,full,center,exc,deg,rep,classes⟩

#print axioms thirteen_single_incidence

namespace SideCounts

/-- Number of potential neighbors in the two adjacent cyclic classes. -/
def nextCount (a : Fin 5 → ℕ) (i : Fin 5) := a (i-1)+a (i+1)

/-- Candidate multiplicities in the residual at thirteen edges. -/
def residual (pattern : Bool) (start : Fin 5) (rev : Bool) (i : Fin 5) : ℕ :=
  (if pattern then (![1,1,2,2,2] : Fin 5 → ℕ) else ![1,1,3,2,1]) (if rev then start-i else start+i)

-- The exceptional vertex is on the first root side. The five other vertices
-- there have exact degrees p+1-nextCount a. On the opposite side the upper
-- bound is p+1-nextCount b plus at most one edge to the exceptional vertex.
private def firstOK (n a : Fin 5 → ℕ) : Bool := decide (
  (∀ i,0<a i → nextCount n i+1≤8+nextCount a i) ∧
  (∑ i,a i*(8+nextCount a i-(nextCount n i+1)))≤1)

private def secondOK (n a w : Fin 5 → ℕ) : Bool :=
  let b i := n i-(a i+w i)
  decide ((∀ i,a i+w i≤n i) ∧
    (∀ i,0<b i → step 0 i=true → nextCount n i+1≤8+nextCount b i) ∧
    (∑ i,(a i*(8+nextCount a i-(nextCount n i+1))+
      b i*(8+nextCount b i-(nextCount n i+1+(if step 0 i then 0 else 1)))))≤1)

private def survivor (k : Fin 5) (a w : Fin 5 → ℕ) : Bool := decide
  (k=1 ∧ (∀ i,a i=(![0,2,0,1,2] : Fin 5 → ℕ) i) ∧ (∀ i,w i=(![1,1,2,2,2] : Fin 5 → ℕ) i))

private def inspect (k : Fin 5) (a : Fin 5 → ℕ) : Bool :=
  let n := profile 0 k
  !firstOK n a || decide (∀ pat : Bool,∀ r : Fin 5,∀ back : Bool,
    secondOK n a (residual pat r back)=true → survivor k a (residual pat r back)=true)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
private theorem scan : (List.Nat.antidiagonalTuple 5 5).all (fun a => inspect 1 a && inspect 2 a)=true := by
  decide +kernel

/-- Finite arithmetic pruning for the two remaining normalized index choices.
The degree inequalities are explicit hypotheses of this certificate. -/
theorem thirteen_side_counts {k : Fin 5} (index : k=1 ∨ k=2)
    (a : Fin 5 → ℕ) (five : ∑ i,a i=5) (pat : Bool) (r : Fin 5) (back : Bool) :
    let n := profile 0 k
    let w := residual pat r back
    let b := fun i => n i-(a i+w i)
    (∀ i,0<a i → nextCount n i+1≤8+nextCount a i) →
    (∑ i,a i*(8+nextCount a i-(nextCount n i+1)))≤1 →
    (∀ i,a i+w i≤n i) →
    (∀ i,0<b i → step 0 i=true → nextCount n i+1≤8+nextCount b i) →
    (∑ i,(a i*(8+nextCount a i-(nextCount n i+1))+
      b i*(8+nextCount b i-(nextCount n i+1+(if step 0 i then 0 else 1)))))≤1 →
    k=1 ∧ a=![0,2,0,1,2] ∧ w=![1,1,2,2,2] ∧ b=![2,0,2,2,0] := by
  classical
  intro n w b ac ub fits bc total
  have both := Bool.and_eq_true_iff.mp ((List.all_eq_true.mp scan) a (List.Nat.mem_antidiagonalTuple.mpr five))
  have pass : inspect k a=true := index.elim (fun eq => eq ▸ both.1) (fun eq => eq ▸ both.2)
  have first : firstOK n a=true := decide_eq_true ⟨ac,ub⟩
  have second : secondOK n a w=true := decide_eq_true ⟨fits,bc,total⟩
  change (!firstOK n a || decide _) = true at pass
  rw [first] at pass
  obtain ⟨one,ea,ew⟩ := of_decide_eq_true (show survivor k a w=true from (of_decide_eq_true pass) pat r back second)
  replace ea := funext ea
  replace ew := funext ew
  refine ⟨one,ea,ew,?_⟩
  change (fun i => profile 0 k i-(a i+w i))=_
  rw [one,ea,ew]
  decide

#print axioms thirteen_side_counts
end SideCounts

end FullCycle
end Erdos23AdjacentNine
