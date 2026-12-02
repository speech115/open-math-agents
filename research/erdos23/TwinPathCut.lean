import PathSquares

/-! Compare two cuts on the same three isolated vertices by exchanging the two paths. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.TwinPathCut
open private mask mask_disjoint from AdjacentNine
open private PathExchange.exhaust PathExchange.six_of_full from PathExchange
open private PathSquares.five_rectangles from PathSquares
open private HubStar.root_sizes from HubStar
open private SixIsolateCut.holes_sum from SixIsolateCut
open private ComponentCut.orientation_lower from ComponentCut

private def core (a b d : ℕ) := min (a+2*d) (b+2*b)
private theorem arithmetic : ∀ a : Fin 7, ∀ l r x y : Fin 8,
    let b := 6-a.val
    let d := a.val+1
    l.val≤a.val → r.val≤d → x.val≤b → y.val≤b → l.val+r.val+x.val+y.val≤8 →
    a.val*b+b*d+l.val*r.val+x.val*y.val≤24 →
    2*core a.val b d+3*(min (l.val+x.val) (y.val+r.val)+min (l.val+y.val) (x.val+r.val))≤31 := by
  intro a
  fin_cases a <;> decide +kernel

variable {V : Type*} [Fintype V] (G : SimpleGraph V)
private noncomputable def width (A B : Finset V) (z : V) := min (mask G A z).card (mask G B z).card

-- A path and an anticomplete set. Choose the cheaper orientation of the
-- path and then colour each remaining vertex independently.
private theorem price (ht : G.CliqueFree 3) {u v : V} (uv : G.Adj u v)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    (I : Finset V) {h i j : V} (ij : i≠j) (hi : G.Adj h i) (hj : G.Adj h j)
    (twins : G.neighborFinset i=G.neighborFinset j) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let R := (A∪B)ᶜ
    let F : Finset V := {h,i,j}
    Disjoint I F → I∪F=R → (∀ w∈I,∀ k∈R,¬G.Adj w k) →
    18≤min ((mask G A h).card+2*(mask G B i).card) ((mask G B h).card+2*(mask G A i).card)+
      ∑ w∈I,width G A B w := by
  classical
  intro A B R F sep cover iso
  let L := mask G A
  let T := mask G B
  let m := (L h).card+2*(T i).card
  let n := (T h).card+2*(L i).card
  let g (w : V) := if w=h then decide (m≤n) else if w=i ∨ w=j then !decide (m≤n)
    else decide ((L w).card≤(T w).card)
  have gh : g h=decide (m≤n) := by simp [g]
  have gi : g i=(!decide (m≤n)) := by simp [g,hi.ne.symm]
  have gj : g j=(!decide (m≤n)) := by simp [g,hj.ne.symm]
  have separate (w : V) (wr : w∈R) (k : V) (kr : k∈R) (e : G.Adj w k) : g w≠g k := by
    have memF (x y : V) (xr : x∈R) (yr : y∈R) (adj : G.Adj x y) : x=h ∨ x=i ∨ x=j := by
      have wf := (mem_union.mp (cover.symm ▸ xr)).resolve_left fun m => iso x m y yr adj
      simpa [F] using wf
    have no : ¬G.Adj i j := fun a => G.loopless.irrefl j ((G.mem_neighborFinset _ _).mp
      (twins ▸ ((G.mem_neighborFinset _ _).mpr a) : j∈G.neighborFinset j))
    rcases memF w k wr kr e with rfl|rfl|rfl <;> rcases memF k w kr wr e.symm with rfl|rfl|rfl <;>
      first | exact (e.ne rfl).elim | exact (no e).elim | exact (no e.symm).elim | simp [gh,gi,gj]
  let C (w : V) := if g w then (L w).card else (T w).card
  have lj : L j=L i := congrArg (·∩A) twins.symm
  have tj : T j=T i := congrArg (·∩B) twins.symm
  have fs : (∑ w∈F,C w)=min m n := by
    have f : (∑ w∈F,C w)=C h+C i+C j := by simp [F,hi.ne,hj.ne,ij,add_assoc]
    rw [f]
    by_cases cmp : m≤n
    · rw [min_eq_left cmp]; simp only [C,gh,gi,gj,decide_eq_true cmp,Bool.not_true,if_true,Bool.false_eq_true,if_false,tj]; dsimp only [m]; omega
    · rw [min_eq_right (Nat.le_of_not_ge cmp)]; simp only [C,gh,gi,gj,decide_eq_false cmp,Bool.not_false,if_true,Bool.false_eq_true,if_false,lj]; dsimp only [n]; omega
  have isum : (∑ w∈I,C w)=∑ w∈I,width G A B w := by
    apply sum_congr rfl
    intro w wm
    have out : w≠h ∧ w≠i ∧ w≠j := by simpa [F] using (disjoint_left.mp sep wm)
    change C w=min (L w).card (T w).card
    by_cases c : (L w).card≤(T w).card <;> simp [C,g,out.1,out.2.1,out.2.2,c,min_def]
  have low := ComponentCut.orientation_lower G ht uv bad g separate
  change 18≤∑ w∈R,C w at low
  rw [←cover,sum_union sep,isum,fs,add_comm] at low
  exact low

-- Split one row into its two intersections, once all its entries lie on
-- the two sides. This will be used in both root systems.
omit [Fintype V] in
private theorem splitRow {J P Q : Finset V} (sep : Disjoint P Q) (cov : J⊆P∪Q) :
    (J∩P).card+(J∩Q).card=J.card := by
  rw [←card_union_of_disjoint (sep.mono inter_subset_right inter_subset_right),
    ←inter_union_distrib_left,inter_eq_left.mpr cov]

open private mask_add from AdjacentNine
private theorem path_rows (ht : G.CliqueFree 3) {u v h i j : V} (uv : G.Adj u v)
    (hi : G.Adj h i) (hj : G.Adj h j) (ij : i≠j) (dh : G.degree h=8) (di : G.degree i=8) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let R := (A∪B)ᶜ
    h∈R → i∈R → j∈R → (G.induce (R:Set V)).edgeFinset.card≤2 →
    (mask G A h).card+(mask G B h).card=6 ∧ (mask G A i).card+(mask G B i).card=7 := by
  classical
  intro A B R hr ir jr small
  have path := PathExchange.exhaust G R small hr ir jr ij hi hj
  have split (w : V) : (mask G A w).card+(mask G B w).card+(mask G R w).card=G.degree w := by
    have sep : Disjoint A B := by simpa [mask,A,B] using mask_disjoint G ht univ uv
    rw [←mask_add G w A B sep,←mask_add G w (A∪B) R (show Disjoint (A∪B) R from disjoint_compl_right),
      show A∪B∪R=univ from union_compl _]; simp [mask]
  have hub : mask G R h={i,j} := by
    ext x
    simp only [mask,mem_inter,G.mem_neighborFinset,mem_insert,mem_singleton]
    constructor
    · rintro ⟨e,xr⟩; exact ((path h hr x xr e).resolve_right (fun c => e.ne c.1.symm)).2
    · rintro (rfl|rfl); exacts [⟨hi,ir⟩,⟨hj,jr⟩]
  have leaf : mask G R i={h} := by
    ext x
    simp only [mask,mem_inter,G.mem_neighborFinset,mem_singleton]
    constructor
    · rintro ⟨e,xr⟩; exact ((path i ir x xr e).resolve_left (fun c => hi.ne c.1.symm)).1
    · rintro rfl; exact ⟨hi.symm,hr⟩
  have ch := split h
  have ci := split i
  rw [hub,card_pair ij,dh] at ch
  rw [leaf,card_singleton,di] at ci
  omega

set_option maxHeartbeats 1200000 in
private theorem oriented (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ w,G.degree w≤8)
    {u v : V} (uv : G.Adj u v) :
    let A := G.neighborFinset u
    let B := G.neighborFinset v
    let R := (A∪B)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=2 →
    ∀ h∈R,∀ i∈R,∀ j∈R,i≠j → G.Adj h i → G.Adj h j →
    G.degree h=8 → G.degree i=8 → G.neighborFinset i=G.neighborFinset j →
    ∀ t∉R,t≠u → t≠v → G.neighborFinset t=B → ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro A B R six two h hr i ir j jr ij hi hj dh di same t tr tu tv twin
  by_contra bad
  let H := G.neighborFinset h
  let K := G.neighborFinset i
  let S := (H∪K)ᶜ
  let F : Finset V := {h,i,j}
  let U : Finset V := {u,v,t}
  let I := R\F
  have fs : F⊆R := insert_subset hr (insert_subset ir (singleton_subset_iff.mpr jr))
  have fc : F.card=3 := by simp [F,hi.ne,hj.ne,ij]
  have ic : I.card=3 := by rw [show I=R\F from rfl,card_sdiff_of_subset fs,six,fc]
  have ifs : Disjoint I F := sdiff_disjoint
  have rc : I∪F=R := sdiff_union_of_subset fs
  have far (w : V) (wr : w∈R) : ¬G.Adj u w ∧ ¬G.Adj v w := by simpa [R,A,B] using wr
  have ur : u∉R := fun m => (far u m).2 uv.symm
  have vr : v∉R := fun m => (far v m).1 uv
  have tt (w : V) : G.Adj t w ↔ G.Adj v w := by
    rw [←G.mem_neighborFinset,←G.mem_neighborFinset]; exact Iff.of_eq (congrArg (w∈·) twin)
  have ut := ((tt u).mpr uv.symm).symm
  have iu : Disjoint I U := disjoint_left.mpr (by
    intro w wm um
    have wr := (mem_sdiff.mp wm).1
    rcases (show w=u ∨ w=v ∨ w=t by simpa [U] using um) with rfl|rfl|rfl
    exacts [ur wr,vr wr,tr wr])
  have path := PathExchange.exhaust G R two.le hr ir jr ij hi hj
  have isolated (w : V) (wm : w∈I) (k : V) (kr : k∈R) : ¬G.Adj w k := by
    have : w≠h ∧ w≠i ∧ w≠j := by simpa [F] using (mem_sdiff.mp wm).2
    intro e; have ex := path w (mem_sdiff.mp wm).1 k kr e; tauto
  have sis (w : V) (wm : w∈I) : w∈S := by
    simpa [S,H,K,G.adj_comm h w,G.adj_comm i w] using And.intro (isolated w wm h hr) (isolated w wm i ir)
  have us : u∈S := by simpa [S,H,K,G.adj_comm h u,G.adj_comm i u] using And.intro (far h hr).1 (far i ir).1
  have vs : v∈S := by simpa [S,H,K,G.adj_comm h v,G.adj_comm i v] using And.intro (far h hr).2 (far i ir).2
  have ts : t∈S := by simpa [S,H,K,G.adj_comm h t,G.adj_comm i t,tt] using And.intro (far h hr).2 (far i ir).2
  have sc : S.card=6 := PathExchange.six_of_full G sat.prop order hi dh di
  have uc : U.card=3 := by simp [U,uv.ne,tu.symm,tv.symm]
  have coverS : I∪U=S := eq_of_subset_of_card_le
    (union_subset (fun w wm => sis w wm) (insert_subset us (insert_subset vs (singleton_subset_iff.mpr ts))))
    (by rw [sc,card_union_of_disjoint iu,ic,uc])
  have small := ClawCut.at_most_two_residual_edges G sat order mass cap hi sc bad
  have other := PathExchange.exhaust G S small us vs ts tv.symm uv ut
  have isolated' (w : V) (wm : w∈I) (k : V) (ks : k∈S) : ¬G.Adj w k := by
    have : w≠u ∧ w≠v ∧ w≠t := by simpa [U] using (disjoint_left.mp iu wm)
    intro e; have ex := other w (sis w wm) k ks e; tauto
  obtain ⟨du,dv⟩ := HubStar.root_sizes G sat.prop order cap uv six
  let a := (H∩A).card
  let b := (H∩B).card
  let c := (K∩A).card
  let d := (K∩B).card
  obtain ⟨hrow,irow⟩ := path_rows G sat.prop uv hi hj ij dh di hr ir jr two.le
  obtain ⟨urow,vrow⟩ := path_rows G sat.prop hi uv ut tv.symm du dv us vs ts small
  change a+b=6 at hrow
  change c+d=7 at irow
  simp only [mask,inter_comm (G.neighborFinset u),inter_comm (G.neighborFinset v)] at urow vrow
  change a+c=6 at urow
  change b+d=7 at vrow
  have ca : c=b := by omega
  have db : d=a+1 := by omega
  have ba : b=6-a := by omega
  have p := price G sat.prop uv bad I ij hi hj same ifs rc isolated
  have q := price G sat.prop hi bad I tv.symm uv ut twin.symm iu coverS isolated'
  change 18≤min (a+2*d) (b+2*c)+∑ w∈I,width G A B w at p
  simp only [mask,inter_comm (G.neighborFinset u),inter_comm (G.neighborFinset v)] at q
  change 18≤min (a+2*d) (c+2*b)+∑ w∈I,width G H K w at q
  rw [ca] at p q
  change 18≤core a b d+∑ w∈I,width G A B w at p
  change 18≤core a b d+∑ w∈I,width G H K w at q
  have ab : Disjoint A B := by simpa [mask,A,B] using mask_disjoint G sat.prop univ uv
  have hk : Disjoint H K := by simpa [mask,H,K] using mask_disjoint G sat.prop univ hi
  have holes := SixFringe.root_pair_accounting G sat.prop cap uv
  change (∑ w∈A,(B\G.neighborFinset w).card)+_+G.edgeFinset.card+
      (G.induce (R:Set V)).edgeFinset.card=A.card*B.card+8*R.card at holes
  rw [←SixIsolateCut.holes_sum,show A.card=8 from (G.card_neighborFinset_eq_degree u).trans du,
    show B.card=8 from (G.card_neighborFinset_eq_degree v).trans dv,six,two,mass] at holes
  have one (z : V) (zm : z∈I) :
      2*core a b d+3*(width G A B z+width G H K z)≤31 := by
    let Z := G.neighborFinset z
    let l := ((Z∩A)∩H).card
    let r := ((Z∩B)∩K).card
    let x := ((Z∩A)∩K).card
    let y := ((Z∩B)∩H).card
    have zab : Z⊆A∪B := by
      intro w wm; by_contra n
      exact isolated z zm w (mem_compl.mpr n) ((G.mem_neighborFinset _ _).mp wm)
    have zhk : Z⊆H∪K := by
      intro w wm; by_contra n
      exact isolated' z zm w (mem_compl.mpr n) ((G.mem_neighborFinset _ _).mp wm)
    have rowA := splitRow hk (show Z∩A⊆H∪K from inter_subset_left.trans zhk)
    have rowB := splitRow hk (show Z∩B⊆H∪K from inter_subset_left.trans zhk)
    have rowH := splitRow ab (show Z∩H⊆A∪B from inter_subset_left.trans zab)
    have rowK := splitRow ab (show Z∩K⊆A∪B from inter_subset_left.trans zab)
    rw [inter_right_comm Z H A,inter_right_comm Z H B] at rowH
    rw [inter_right_comm Z K A,inter_right_comm Z K B] at rowK
    change l+x=(Z∩A).card at rowA
    change y+r=(Z∩B).card at rowB
    change l+y=(Z∩H).card at rowH
    change x+r=(Z∩K).card at rowK
    have total := splitRow ab zab
    have sz : Z.card≤8 := (G.card_neighborFinset_eq_degree z).trans_le (cap z)
    have size : l+r+x+y≤8 := by omega
    have cell (P Q : Finset V) : ((Z∩P)∩Q).card≤(Q∩P).card := card_le_card
      (fun w wm => mem_inter.mpr ⟨(mem_inter.mp wm).2,(mem_inter.mp (mem_inter.mp wm).1).2⟩)
    have hl : l≤a := cell A H
    have hr' : r≤d := cell B K
    have hx : x≤c := cell A K
    have hy : y≤b := cell B H
    have samecell (P Q : Finset V) : (Z∩P)∩(Q∩P)=(Z∩P)∩Q := by ext; simp [and_assoc,and_comm]
    have hist := PathSquares.five_rectangles G sat.prop A B hi hi z (Subset.rfl)
    simp only [mask,Nat.sub_self,Nat.mul_zero,Nat.add_zero] at hist
    change a*b+c*d+((Z∩A)∩(H∩A)).card*((Z∩B)∩(K∩B)).card+
      ((Z∩A)∩(K∩A)).card*((Z∩B)∩(H∩B)).card≤_ at hist
    rw [samecell,samecell,samecell,samecell] at hist
    change a*b+c*d+l*r+x*y≤_ at hist
    have h24 : a*b+c*d+l*r+x*y≤24 := by omega
    have cert := arithmetic ⟨a,by omega⟩ ⟨l,by omega⟩ ⟨r,by omega⟩ ⟨x,by omega⟩ ⟨y,by omega⟩
      hl (db ▸ hr') (by omega : x≤6-a) (ba ▸ hy) size
      (by simpa only [←ba,←db] using (show a*b+b*d+l*r+x*y≤24 from ca ▸ h24))
    change 2*core a b d+3*(min (Z∩A).card (Z∩B).card+min (Z∩H).card (Z∩K).card)≤31
    rw [←rowA,←rowB,←rowH,←rowK,ba,db]
    exact cert
  have sum := sum_le_sum (s:=I) (g:=fun _ => 31) one
  simp only [sum_add_distrib,←mul_sum,sum_const,ic,Nat.nsmul_eq_mul] at sum
  omega

/-- With six common nonneighbours and a two-edge path, degree eight at
all three path vertices suffices to produce the seventeen-edge cut. -/
theorem full_path_cut (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ w,G.degree w≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 → (G.induce (R:Set V)).edgeFinset.card=2 →
    ∀ h∈R,∀ i∈R,∀ j∈R,i≠j → G.Adj h i → G.Adj h j →
    G.degree h=8 → G.degree i=8 → G.degree j=8 → ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  intro R six two h hr i ir j jr ij hi hj dh di dj
  by_contra bad
  obtain ⟨same,t,tr,tu,tv,twin|twin⟩ := PathSquares.full_path_forces_twins G sat order mass cap uv
    six two h hr i ir j jr ij hi hj dh di dj bad
  · have rev : (G.neighborFinset v∪G.neighborFinset u)ᶜ=R := by rw [union_comm]
    have o := oriented G sat order mass cap uv.symm
    dsimp only at o
    rw [rev] at o
    exact bad (o six two h hr i ir j jr ij hi hj dh di same t tr tv tu twin)
  · exact bad (oriented G sat order mass cap uv six two h hr i ir j jr ij hi hj dh di same t tr tu tv twin)

#print axioms full_path_cut


/-- A two-edge obstruction must use a degree deficit on the path itself. -/
theorem two_edges_force_low_path (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ w,G.degree w≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    R.card=6 → 2≤(G.induce (R:Set V)).edgeFinset.card → (¬∃ c : V → Bool,lossOn G univ c≤34) →
    (G.induce (R:Set V)).edgeFinset.card=2 ∧
      ∃ h∈R,∃ i∈R,∃ j∈R,i≠j ∧ G.Adj h i ∧ G.Adj h j ∧
        (G.degree h≤7 ∨ G.degree i≤7 ∨ G.degree j≤7) := by
  classical
  intro R six lo bad
  obtain ⟨two,h,hr,i,ir,j,jr,ij,hi,hj⟩ := SeparatedEdges.two_edges_force_path G sat order mass cap uv six lo bad
  refine ⟨two,h,hr,i,ir,j,jr,ij,hi,hj,?_⟩
  by_contra! none
  exact bad (full_path_cut G sat order mass cap uv six two h hr i ir j jr ij hi hj
    (le_antisymm (cap h) (by omega)) (le_antisymm (cap i) (by omega)) (le_antisymm (cap j) (by omega)))

#print axioms two_edges_force_low_path

/-- For each edge with both endpoints of degree eight, at most one other
edge between degree-eight vertices can form an induced matching with it. -/
theorem unique_full_partner (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ w,G.degree w≤8)
    {u v : V} (uv : G.Adj u v) :
    let R := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    G.degree u=8 → G.degree v=8 → (¬∃ c : V → Bool,lossOn G univ c≤34) →
    ∀ a∈R,∀ b∈R,∀ c∈R,∀ d∈R,G.Adj a b → G.Adj c d →
    G.degree a=8 → G.degree b=8 → G.degree c=8 → G.degree d=8 →
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  classical
  intro R du dv bad a ar b br c cr d dr ab cd da db dc dd
  have six := PathExchange.six_of_full G sat.prop order uv du dv
  by_contra different
  let X := G.induce (R:Set V)
  let f (z : V) (zr : z∈R) : (R:Set V) := ⟨z,zr⟩
  let e := s(f a ar,f b br)
  let e' := s(f c cr,f d dr)
  have ne : e≠e' := by simpa [e,e',Sym2.eq_iff,f] using different
  have small : 2≤X.edgeFinset.card := by
    have sub : {e,e'}⊆X.edgeFinset := insert_subset (X.mem_edgeFinset.mpr ab) (singleton_subset_iff.mpr (X.mem_edgeFinset.mpr cd))
    simpa [ne] using card_le_card sub
  obtain ⟨two,h,hr,i,ir,j,jr,ij,hi,hj,low⟩ := two_edges_force_low_path G sat order mass cap uv six small bad
  have ex := PathExchange.exhaust G R two.le hr ir jr ij hi hj
  have left := ex a ar b br ab
  have right := ex c cr d dr cd
  grind

#print axioms unique_full_partner
end Erdos23AdjacentNine.TwinPathCut
