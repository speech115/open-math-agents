import TenFiveSet
open SimpleGraph Finset
namespace Erdos23AdjacentNine
namespace TenRows
open scoped Classical
open private mask mask_disjoint Independent neighbor_independent residual_edge_frame
  FiveHighParts.induced_volume internal_sum from AdjacentNine
open private root_sides from BicliqueRoot
open private TwelveResidual.central_pairs from CubicResidual
open private FullCycle.nonroot_budget from FullCycle
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

-- Six rows of width at most four and total width at least 21 have at
-- least three rows of width four. In the equality case all other rows have width three.
omit [Fintype V] in
private theorem count_rows (S : Finset V) (width : V → ℕ) (six : S.card=6)
    (cap : ∀ x∈S,width x≤4) (total : 21≤∑ x∈S,width x) :
    let A := S.filter (fun x => width x=4)
    3≤A.card ∧ (A.card=3 → ∀ x∈S\A,width x=3) := by
  classical
  intro A
  let B := S\A
  have sub : A⊆S := filter_subset ..
  have cover : B∪A=S := sdiff_union_of_subset sub
  have sep : Disjoint B A := disjoint_sdiff.symm
  have size := card_union_of_disjoint sep
  rw [cover,six] at size
  have wa : ∀ x∈A,width x=4 := fun _ m => (mem_filter.mp m).2
  have wb (x) (m : x∈B) : width x≤3 := by
    have sm := (mem_sdiff.mp m).1
    have no : width x≠4 := fun eq => (mem_sdiff.mp m).2 (mem_filter.mpr ⟨sm,eq⟩)
    have := cap x sm
    omega
  have sw := sum_congr (s₁:=A) rfl wa
  have bw := sum_le_sum wb
  rw [sum_const,Nat.nsmul_eq_mul] at sw bw
  rw [←cover,sum_union sep,sw] at total
  refine ⟨by omega,?_⟩
  intro k
  apply (sum_eq_sum_iff_of_le wb).mp
  rw [sum_const,Nat.nsmul_eq_mul]
  omega

set_option maxHeartbeats 1600000 in
/-- For a nonbipartite ten-edge residual,
the two six-vertex sides both split into three width-four and three width-three rows.
Every central vertex has full degree. A width-four row sees exactly the three
width-three vertices of the opposite side; a width-three row sees all three
opposite width-four vertices and one opposite width-three vertex. -/
theorem adjacent_sevens_ten_nonbipartite_structure_86 (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=86) (cap : ∀ x,G.degree x≤8)
    {u v : V} (uv : G.Adj u v) (du : G.degree u=7) (dv : G.degree v=7) :
    let F := (G.neighborFinset u∪G.neighborFinset v)ᶜ
    let U := (G.neighborFinset u).erase v
    let D := (G.neighborFinset v).erase u
    let J := fun x => G.neighborFinset x∩F
    (G.induce (F:Set V)).edgeFinset.card=10 →
    (¬∃ c : V → Bool,∀ a∈F,∀ b∈F,G.Adj a b → c a≠c b) →
    ∀ S T : Finset V,(S=U ∧ T=D) ∨ (S=D ∧ T=U) →
      let A := S.filter (fun x => (J x).card=4)
      let B := T.filter (fun x => (J x).card=4)
      A.card=3 ∧ (∀ x∈S,G.degree x=8) ∧
        (∀ x∈A,G.neighborFinset x∩T=T\B) ∧
        (∀ x∈S\A,(J x).card=3 ∧ B⊆G.neighborFinset x ∧ (G.neighborFinset x∩(T\B)).card=1) := by
  classical
  intro F U D J size nonbip S T dir A B
  have alpha (I : Finset V) (sub : I⊆F) (ind : Independent G I) : I.card≤4 := by
    by_contra! high
    obtain ⟨H,hs,sz⟩ := exists_subset_card_eq (show 5≤I.card by omega)
    exact nonbip (TenFive.adjacent_sevens_ten_independent_five_86 G sat order mass cap uv du dv size H (hs.trans sub) sz
      (fun x xm y ym => ind x (hs xm) y (hs ym)))
  let C := (G.neighborFinset u∪G.neighborFinset v)\{u,v}
  let K := ({u,v}:Finset V)ᶜ
  let d (x : V) := 8-G.degree x
  have fc : F.card=8 := (residual_edge_frame G sat.prop order cap uv du dv).1
  obtain ⟨jc,sep,uc,dc,_,_⟩ := root_sides G sat.prop uv du dv
  change U∪D=C at jc
  obtain ⟨rowU,rowD⟩ := TwelveResidual.central_pairs G sat cap uv du dv
  have st : S∪T=C := dir.elim (fun h => h.1 ▸ h.2 ▸ jc) (fun h => h.1 ▸ h.2 ▸ ((union_comm ..).trans jc))
  have sc : S.card=6 := dir.elim (fun h => h.1 ▸ uc) (fun h => h.1 ▸ dc)
  have tc : T.card=6 := dir.elim (fun h => h.2 ▸ dc) (fun h => h.2 ▸ uc)
  have row (X Y : Finset V) (h : (X=U ∧ Y=D) ∨ (X=D ∧ Y=U)) (x) (xm : x∈X) :
      (Y\G.neighborFinset x).card+1=(J x).card+d x := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact rowU x xm
    · exact rowD x xm
  have flip : (T=U ∧ S=D) ∨ (T=D ∧ S=U) := dir.elim (fun h => Or.inr ⟨h.2,h.1⟩) (fun h => Or.inl ⟨h.2,h.1⟩)
  have sub (x) : J x⊆F := inter_subset_right
  have free (x) : Independent G (J x) := fun i im j jm => neighbor_independent G sat.prop x i j
    (mem_inter.mp im).1 (mem_inter.mp jm).1
  have lim (x) : (J x).card≤4 := alpha (J x) (sub x) (free x)
  have cuts (x y) (cx : (J x).card=4) (cy : (J y).card=4) : ¬G.Adj x y := by
    intro xy
    have dis := mask_disjoint G sat.prop F xy
    change Disjoint (J x) (J y) at dis
    have eq : J x∪J y=F := eq_of_subset_of_card_le (union_subset (sub x) (sub y))
      (by rw [card_union_of_disjoint dis,cx,cy,fc])
    apply nonbip
    refine ⟨fun i => decide (i∈J x),fun i im j jm ij same => ?_⟩
    by_cases h : i∈J x
    · have h' : j∈J x := by simpa [h] using same.symm
      exact free x _ h _ h' ij
    · have h' : j∉J x := by simpa [h] using same.symm
      exact free y _ ((mem_union.mp (eq.symm ▸ im)).resolve_left h) _ ((mem_union.mp (eq.symm ▸ jm)).resolve_left h') ij
  have stats (X : Finset V) (m : X∈({U,D}:Finset (Finset V))) (c : X.card=6) := by
    have lo := (TwelveResidual.adjacent_sevens_wide_rows_86 G sat order mass cap uv du dv X m).1
    change 31≤(G.induce (F:Set V)).edgeFinset.card+∑ i∈X,(J i).card at lo
    rw [size] at lo
    exact count_rows X (fun i => (J i).card) c (fun i _ => lim i) (by omega)
  have ss := stats S (by rcases dir with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp) sc
  have ts := stats T (by rcases dir with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp) tc
  have budget := FullCycle.nonroot_budget G order mass cap uv du dv K disjoint_compl_right
  change (∑ x∈K,d x)≤2 at budget
  have remaining : C⊆K := fun x m => mem_compl.mpr (mem_sdiff.mp m).2
  have count (X Y : Finset V) (h : (X=U ∧ Y=D) ∨ (X=D ∧ Y=U)) (cx : X∪Y=C)
      (H L : Finset V) (hx : H=X.filter (fun x => (J x).card=4)) (ly : L=Y.filter (fun x => (J x).card=4))
      (lh : 3≤H.card) (ll : 3≤L.card) : L.card=3 := by
    by_contra! ne
    have subK : H⊆K := hx ▸ (filter_subset ..).trans (show X⊆C from cx ▸ subset_union_left) |>.trans remaining
    have dmin (x) (m : x∈H) : 1≤d x := by
      obtain ⟨xm,wx⟩ := mem_filter.mp (hx ▸ m)
      have blocked : L⊆Y\G.neighborFinset x := by
        intro y ym
        obtain ⟨yt,wy⟩ := mem_filter.mp (ly ▸ ym)
        exact mem_sdiff.mpr ⟨yt,fun edge => cuts x y wx wy ((G.mem_neighborFinset _ _).mp edge)⟩
      have c := card_le_card blocked
      have j := row X Y h x xm
      omega
    have low := sum_le_sum dmin
    have high := sum_le_sum_of_subset (f:=d) subK
    rw [sum_const,Nat.nsmul_eq_mul] at low
    omega
  have ac : A.card=3 := count T S flip ((union_comm ..).trans st) B A rfl rfl ts.1 ss.1
  have bc : B.card=3 := count S T dir st A B rfl rfl ss.1 ts.1
  have vsum (X H : Finset V) (subH : H⊆X) (six : X.card=6) (three : H.card=3)
      (four : ∀ x∈H,(J x).card=4) (lo : ∀ x∈X\H,(J x).card=3) : (∑ x∈X,(J x).card)=21 := by
    rw [←sdiff_union_of_subset subH,sum_union disjoint_sdiff.symm,sum_congr rfl lo,sum_congr rfl four,
      sum_const,sum_const,card_sdiff_of_subset subH,six,three]; decide
  have aSum := vsum S A (filter_subset ..) sc ac (fun _ h => (mem_filter.mp h).2) (ss.2 ac)
  have bSum := vsum T B (filter_subset ..) tc bc (fun _ h => (mem_filter.mp h).2) (ts.2 bc)
  have disjointSides : Disjoint S T := dir.elim (fun h => h.1 ▸ h.2 ▸ sep) (fun h => h.1 ▸ h.2 ▸ sep.symm)
  have cSum : (∑ x∈C,(J x).card)=42 := by rw [←st,sum_union disjointSides,aSum,bSum]
  have full (x) (xm : x∈C) : G.degree x=8 := by
    have incidence := (residual_edge_frame G sat.prop order cap uv du dv).2.2.2.1
    have z := sum_congr (s₁:=F) rfl incidence
    change (∑ y∈F,((mask G C y).card+((J y).card+d y)))=(∑ _y∈F,8) at z
    have volume : (∑ y∈F,(J y).card)=2*(G.induce (F:Set V)).edgeFinset.card := FiveHighParts.induced_volume G F
    rw [sum_add_distrib,sum_add_distrib,internal_sum G F C,volume,size,sum_const,fc] at z
    change (∑ y∈C,(J y).card)+(2*10+∑ y∈F,d y)=8 • 8 at z
    rw [cSum] at z
    have xf : x∉F := fun m => mem_compl.mp m (mem_sdiff.mp xm).1
    have fk : F⊆K := by
      intro y yf
      have roots : ¬G.Adj u y ∧ ¬G.Adj v y := by simpa [F] using yf
      apply mem_compl.mpr
      simp only [mem_insert,mem_singleton]; rintro (rfl|rfl)
      · exact roots.2 uv.symm
      · exact roots.1 uv
    have q := sum_le_sum_of_subset (f:=d) (insert_subset (remaining xm) fk)
    rw [sum_insert xf] at q
    have cp := cap x
    dsimp [d] at q budget z
    omega
  have neigh (X Y H L : Finset V) (h : (X=U ∧ Y=D) ∨ (X=D ∧ Y=U)) (j : X∪Y=C)
      (hh : H=X.filter (fun x => (J x).card=4)) (lh : L=Y.filter (fun x => (J x).card=4))
      (three : L.card=3) (x) (xm : x∈H) : G.neighborFinset x∩Y=Y\L := by
    obtain ⟨xx,wx⟩ := mem_filter.mp (hh ▸ xm)
    have budget' := row X Y h x xx
    have dx : d x=0 := by simp [d,full x (j ▸ mem_union_left Y xx)]
    rw [wx,dx] at budget'
    have absent : L=Y\G.neighborFinset x := eq_of_subset_of_card_le (fun y ym => by
      obtain ⟨yy,wy⟩ := mem_filter.mp (lh ▸ ym)
      exact mem_sdiff.mpr ⟨yy,fun edge => cuts x y wx wy ((G.mem_neighborFinset _ _).mp edge)⟩) (by omega)
    rw [absent]; ext y; simp only [mem_sdiff,mem_inter]; tauto
  refine ⟨ac,fun x xm => full x (st ▸ mem_union_left T xm),neigh S T A B dir st rfl rfl bc,?_⟩
  intro x xm
  obtain ⟨xs,xa⟩ := mem_sdiff.mp xm
  have allB : B⊆G.neighborFinset x := by
    intro b bm
    have hd := neigh T S B A flip ((union_comm ..).trans st) rfl rfl ac b bm
    have h : x∈G.neighborFinset b∩S := hd ▸ xm
    exact (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1).symm
  have wx := ss.2 ac x xm
  refine ⟨wx,allB,?_⟩
  have ix := row S T dir x xs
  have dx : d x=0 := by simp [d,full x (st ▸ mem_union_left T xs)]
  rw [wx,dx] at ix
  have clean : (G.neighborFinset x∩T).card=4 := by
    rw [card_sdiff,tc] at ix
    omega
  have eq : G.neighborFinset x∩(T\B)=(G.neighborFinset x∩T)\B := by ext y; simp; tauto
  rw [eq,card_sdiff_of_subset (subset_inter allB (filter_subset ..)),clean,bc]
#print axioms adjacent_sevens_ten_nonbipartite_structure_86
end TenRows
end Erdos23AdjacentNine
