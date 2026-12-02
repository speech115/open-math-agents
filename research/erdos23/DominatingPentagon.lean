import PentagonClasses

/-! Dominating pentagons in the 86-edge case of Erdős 23 on 22 vertices. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.DominatingPentagon
open PentagonClasses
open private PathExchange.six_of_full PathExchange.exhaust from PathExchange
open private PentagonClasses.rep PentagonClasses.missed_iff PentagonClasses.shape PentagonClasses.tips_size from PentagonClasses

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The degree deficit of a vertex and those of its neighbours draw on the same
four units. Consequently even the least-degree vertex has four full neighbours. -/
theorem four_full_neighbours (order : Fintype.card V=22) (mass : G.edgeFinset.card=86)
    (cap : ∀ x,G.degree x≤8) (z : V) :
    4≤(G.neighborFinset z∩(univ.filter fun x => G.degree x=8)).card := by
  classical
  let N := G.neighborFinset z
  let F := univ.filter fun x => G.degree x=8
  let M := N\F
  have tot := sum_congr (s₁:=(univ : Finset V)) rfl fun x _ => Nat.sub_add_cancel (cap x)
  rw [sum_add_distrib,G.sum_degrees_eq_twice_card_edges,mass,sum_const,card_univ,order,Nat.nsmul_eq_mul] at tot
  have total : (∑ x,(8-G.degree x))=4 := by omega
  have zm : z∉M := fun m => G.loopless.irrefl z ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp m).1)
  have low (x : V) (m : x∈M) : 1≤8-G.degree x := by
    have ne : G.degree x≠8 := fun h => (mem_sdiff.mp m).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
    have := cap x
    omega
  have count := sum_le_sum low
  simp only [sum_const,Nat.nsmul_eq_mul,mul_one] at count
  have bound := sum_le_sum_of_subset (f:=fun x => 8-G.degree x) (subset_univ (insert z M))
  rw [sum_insert zm,total] at bound
  have split := card_sdiff_add_card_inter N F
  change M.card+(N∩F).card=N.card at split
  have nz : N.card=G.degree z := G.card_neighborFinset_eq_degree _
  change 4≤(N∩F).card
  omega

/-- In the common nonneighbourhood of an edge between degree-eight vertices,
any two edges have a common endpoint. -/
theorem intersecting_residual_edges (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ w,G.degree w≤8)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) {u v : V}
    (uv : G.Adj u v) (du : G.degree u=8) (dv : G.degree v=8) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    ∀ a∈R,∀ b∈R,∀ c∈R,∀ d∈R,G.Adj a b → G.Adj c d → a=c ∨ a=d ∨ b=c ∨ b=d := by
  classical
  intro R a ar b br c cr d dr ab cd
  by_contra off
  let X := G.induce (R:Set V)
  let f (z : V) (zr : z∈R) : (R:Set V) := ⟨z,zr⟩
  let e := s(f a ar,f b br)
  let e' := s(f c cr,f d dr)
  have ne : e≠e' := by
    have different : ¬((a=c ∧ b=d) ∨ (a=d ∧ b=c)) := by tauto
    simpa [e,e',Sym2.eq_iff,f] using different
  have small : 2≤X.edgeFinset.card := by
    have sub : {e,e'}⊆X.edgeFinset := insert_subset (X.mem_edgeFinset.mpr ab) (singleton_subset_iff.mpr (X.mem_edgeFinset.mpr cd))
    simpa [ne] using card_le_card sub
  have six := PathExchange.six_of_full G sat.prop order uv du dv
  obtain ⟨two,h,hr,i,ir,j,jr,ij,hi,hj⟩ := SeparatedEdges.two_edges_force_path G sat order mass cap uv six small bad
  have ex := PathExchange.exhaust G R two.le hr ir jr ij hi hj
  have left := ex a ar b br ab
  have right := ex c cr d dr cd
  grind

private theorem opposite : ∀ i : Fin 5,
    i+2∉tips i ∧ i+3∉tips i ∧ i+2≠i ∧ i+3≠i ∧ (i+2)+1=i+3 := by decide

private theorem in_residual {f : Fin 5 → V} {x : V} {i : Fin 5}
    (left : i+2∉trace G f x) (right : i+3∉trace G f x) :
    x∈(G.neighborFinset (f (i+2))∪G.neighborFinset (f (i+3)))ᶜ := by
  simpa only [trace,mem_compl,mem_union,G.mem_neighborFinset,mem_filter,mem_univ,true_and,not_or] using And.intro left right

/-- If an uncovered vertex has a neighbour of double-attachment type i,
the representative at i has no singly attached vertex to lose in an exchange. -/
theorem empty_single_class (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ w,G.degree w≤8)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (f : Fin 5 → V)
    (edges : ∀ k,G.Adj (f k) (f (k+1))) (full : ∀ k,G.degree (f k)=8)
    {z w : V} (zw : G.Adj z w) (hz : (trace G f z).card=0)
    (i : Fin 5) (tw : trace G f w=tips i) : singleClass G f i=∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr
  intro t tm
  have tt : trace G f t={i} := (mem_filter.mp tm).2
  obtain ⟨l,r,li,ri,edge⟩ := opposite i
  have root := edges (i+2)
  rw [edge] at root
  have tz := card_eq_zero.mp hz
  have tf := PentagonClasses.rep G sat.prop edges i
  have hit : G.Adj (f i) t := (mem_filter.mp (tt ▸ mem_singleton_self i : i∈trace G f t)).2
  have cover := intersecting_residual_edges G sat order mass cap bad root (full _) (full _)
    z (in_residual G (by simp [tz]) (by simp [tz]))
    w (in_residual G (tw ▸ l) (tw ▸ r))
    (f i) (in_residual G (tf ▸ l) (tf ▸ r))
    t (in_residual G (by simpa only [tt,mem_singleton] using li) (by simpa only [tt,mem_singleton] using ri)) zw hit
  have wm : w≠f i := fun eq => (PentagonClasses.missed_iff G).mp hz i (eq ▸ zw.symm)
  have sz := PentagonClasses.tips_size i
  rcases cover with eq|eq|eq|eq
  · rw [eq,tf,sz] at hz
    omega
  · rw [eq,tt,card_singleton] at hz
    omega
  · exact wm eq
  · rw [eq,tt] at tw
    have := congrArg card tw
    simp only [card_singleton,sz] at this
    omega

/-- At most two single attachments can use the same representative.
If two do, at least one has ambient degree below eight. -/
theorem single_attachment_bounds (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ w,G.degree w≤8)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (f : Fin 5 → V)
    (edges : ∀ k,G.Adj (f k) (f (k+1))) (full : ∀ k,G.degree (f k)=8) (i : Fin 5) :
    (singleClass G f i).card≤2 ∧
    ∀ a∈singleClass G f i,∀ b∈singleClass G f i,a≠b → G.degree a<8 ∨ G.degree b<8 := by
  classical
  obtain ⟨l,r,li,ri,edge⟩ := opposite i
  have root := edges (i+2)
  rw [edge] at root
  let R := (G.neighborFinset (f (i+2))∪G.neighborFinset (f (i+3)))ᶜ
  have six := PathExchange.six_of_full G sat.prop order root (full _) (full _)
  have bound := ClawCut.at_most_two_residual_edges G sat order mass cap root six bad
  have tf := PentagonClasses.rep G sat.prop edges i
  have fr : f i∈R := in_residual G (tf ▸ l) (tf ▸ r)
  have member (x : V) (xm : x∈singleClass G f i) : x∈R ∧ G.Adj (f i) x := by
    have tx : trace G f x={i} := (mem_filter.mp xm).2
    exact ⟨in_residual G (by simpa only [tx,mem_singleton] using li)
      (by simpa only [tx,mem_singleton] using ri),(mem_filter.mp (tx ▸ mem_singleton_self i : i∈trace G f x)).2⟩
  constructor
  · by_contra! large
    obtain ⟨a,am,b,bm,c,cm,ab,ac,bc⟩ := two_lt_card.mp large
    obtain ⟨ar,fa⟩ := member a am
    obtain ⟨br,fb⟩ := member b bm
    obtain ⟨cr,fc⟩ := member c cm
    have ex := PathExchange.exhaust G R bound fr ar br ab fa fb (f i) fr c cr fc
    have ne := fc.ne
    grind
  · intro a am b bm ab
    obtain ⟨ar,fa⟩ := member a am
    obtain ⟨br,fb⟩ := member b bm
    by_contra! high
    have same := TwinPathCut.unique_full_partner G sat order mass cap root (full _) (full _) bad
      (f i) fr a ar (f i) fr b br fa fb (full _) (le_antisymm (cap a) high.1)
      (full _) (le_antisymm (cap b) high.2)
    have ne := fa.ne
    grind

/-- Every prescribed vertex can be avoided by a full-degree pentagon that
dominates every vertex. Exactly four vertices have just one neighbour on it. -/
theorem dominating_cycle_avoiding_vertex (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ w,G.degree w≤8)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (q : V) :
    ∃ g : Fin 5 → V,Function.Injective g ∧ (∀ k,g k≠q) ∧ (∀ k,G.Adj (g k) (g (k+1))) ∧
      (∀ k,G.degree (g k)=8) ∧ (∀ x,∃ k,G.Adj (g k) x) ∧
      (univ.filter fun x => (trace G g x).card=1).card=4 := by
  classical
  obtain ⟨f,inj,away,edges,full,atMost⟩ := almost_dominating_cycle_avoiding_vertex G sat order mass cap bad q
  let Z := univ.filter fun x => (trace G f x).card=0
  let S := univ.filter fun x => (trace G f x).card=1
  change Z.card≤1 at atMost
  have finish (g : Fin 5 → V) (ge : ∀ k,G.Adj (g k) (g (k+1))) (gd : ∀ k,G.degree (g k)=8)
      (cover : ∀ x,∃ k,G.Adj (g k) x) : (univ.filter fun x => (trace G g x).card=1).card=4 := by
    have empty : (univ.filter fun x => (trace G g x).card=0)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x xm
      obtain ⟨k,h⟩ := cover x
      exact (PentagonClasses.missed_iff G).mp (mem_filter.mp xm).2 k h
    simpa only [empty,card_empty,mul_zero,zero_add] using (four_missing_incidences G sat.prop order g ge gd).1
  by_cases none : Z.card=0
  · have cover (x : V) : ∃ k,G.Adj (f k) x := by
      by_contra! h
      have xm : x∈Z := mem_filter.mpr ⟨mem_univ _,(PentagonClasses.missed_iff G).mpr h⟩
      exact notMem_empty x (card_eq_zero.mp none ▸ xm)
    exact ⟨f,inj,away,edges,full,cover,finish f edges full cover⟩
  obtain ⟨z,onlyZ⟩ := card_eq_one.mp (show Z.card=1 by omega)
  have zm : z∈Z := onlyZ ▸ mem_singleton_self z
  have hz : (trace G f z).card=0 := (mem_filter.mp zm).2
  have miss := (PentagonClasses.missed_iff G).mp hz
  have eq := (four_missing_incidences G sat.prop order f edges full).1
  change 2*Z.card+S.card=4 at eq
  have sc : S.card=2 := by omega
  let N := G.neighborFinset z∩(univ.filter fun x => G.degree x=8)
  have large : 4≤N.card := four_full_neighbours G order mass cap z
  have ns : ¬N⊆insert q S := by
    intro sub
    have bound := (card_le_card sub).trans (card_insert_le q S)
    omega
  obtain ⟨w,wm,off⟩ := not_subset.mp ns
  have wq : w≠q := fun e => off (mem_insert.mpr (.inl e))
  have zw := (G.mem_neighborFinset _ _).mp (mem_inter.mp wm).1
  have dw : G.degree w=8 := (mem_filter.mp (mem_inter.mp wm).2).2
  have regular : (trace G f w).card=2 := by
    have high := (PentagonClasses.shape G sat.prop edges w).1
    have n1 : (trace G f w).card≠1 := fun h => off (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,h⟩))
    have n0 : (trace G f w).card≠0 := by
      intro h
      have inZ : w∈Z := mem_filter.mpr ⟨mem_univ _,h⟩
      exact zw.ne (mem_singleton.mp (onlyZ ▸ inZ)).symm
    omega
  obtain ⟨i,ti⟩ := (PentagonClasses.shape G sat.prop edges w).2.1 regular
  have safe := empty_single_class G sat order mass cap bad f edges full zw hz i ti
  let g := Function.update f i w
  have atI : g i=w := Function.update_self ..
  have other {k : Fin 5} (ki : k≠i) : g k=f k := Function.update_of_ne ki ..
  have distinctW (k : Fin 5) : w≠f k := fun h => miss k (h ▸ zw.symm)
  have gi : Function.Injective g := by
    intro k l h
    by_cases ki : k=i <;> by_cases li : l=i
    · exact ki.trans li.symm
    · exact (distinctW l (by simpa only [ki,atI,other li] using h)).elim
    · exact (distinctW k (by simpa only [li,atI,other ki] using h.symm)).elim
    · exact inj (by simpa only [other ki,other li] using h)
  have adjacent (k : Fin 5) (km : k∈tips i) : G.Adj (f k) w := (mem_filter.mp (ti.symm ▸ km : k∈trace G f w)).2
  have ge (k : Fin 5) : G.Adj (g k) (g (k+1)) := by
    by_cases ki : k=i
    · subst k
      rw [atI,other (show i+1≠i by omega)]
      exact (adjacent _ (mem_insert_of_mem (mem_singleton_self _))).symm
    by_cases li : k+1=i
    · rw [li,atI,other ki]
      exact adjacent k (mem_insert.mpr (.inl (by omega)))
    · rw [other ki,other li]
      exact edges k
  have gd (k : Fin 5) : G.degree (g k)=8 := by
    by_cases h : k=i
    · exact (congrArg (fun x => G.degree x) ((congrArg g h).trans atI)).trans dw
    · exact (congrArg (fun x => G.degree x) (other h)).trans (full k)
  have cover (x : V) : ∃ k,G.Adj (g k) x := by
    by_contra! nx
    have xz : x≠z := fun h => nx i (by simpa only [atI,h] using zw.symm)
    have rows : trace G f x⊆{i} := by
      intro k km
      by_contra off
      have ki : k≠i := fun e => off (e ▸ mem_singleton_self _)
      exact nx k (by simpa only [other ki] using (show G.Adj (f k) x from (mem_filter.mp km).2))
    have size := card_le_card rows
    rw [card_singleton] at size
    by_cases zero : (trace G f x).card=0
    · have xm : x∈Z := mem_filter.mpr ⟨mem_univ _,zero⟩
      exact xz (mem_singleton.mp (onlyZ ▸ xm))
    · have eqt : trace G f x={i} := eq_of_subset_of_card_le rows (by rw [card_singleton]; omega)
      have xm : x∈singleClass G f i := mem_filter.mpr ⟨mem_univ _,eqt⟩
      exact notMem_empty x (safe ▸ xm)
  refine ⟨g,gi,?_,ge,gd,cover,finish g ge gd cover⟩
  intro k
  by_cases h : k=i
  · simpa only [h,atI] using wq
  · simpa only [other h] using away k

#print axioms four_full_neighbours
#print axioms intersecting_residual_edges
#print axioms empty_single_class
#print axioms single_attachment_bounds
#print axioms dominating_cycle_avoiding_vertex
end Erdos23AdjacentNine.DominatingPentagon
