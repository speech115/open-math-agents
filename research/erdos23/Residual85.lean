import Singleton85

/-! The ten-vertex remainder of a single attachment at 85 edges. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.Residual85
open private Independent mask mask_add mask_disjoint neighbor_independent equal_of_neighbor_subset
  transfer shift_into internal_sum volume_union independent_zero loss_by_sides
  FiveHighParts.induced_volume from AdjacentNine

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- At a cut losing eighteen undirected edges, moving any one exterior
vertex of degree at least seven forces at least four crossing neighbours. -/
private theorem stable (S : Finset V) (cost : lossOn G univ (fun v => decide (v∈S))=36)
    (bad : ¬∃ c : V → Bool, lossOn G univ c≤34) {r : V} (out : r∉S)
    (degree : 7≤G.degree r) : 4≤(mask G S r).card := by
  classical
  have dis : Disjoint S {r} := Finset.disjoint_left.mpr fun _ h m => out (mem_singleton.mp m ▸ h)
  have ind : Independent G {r} := fun a ha b hb => by
    rw [mem_singleton.mp ha,mem_singleton.mp hb]; exact G.loopless.irrefl _
  have shift := shift_into G S {r} dis ind
  have fail : 34<lossOn G univ (fun v => decide (v∈S∪{r})) := Nat.lt_of_not_ge fun h => bad ⟨_,h⟩
  rw [cost,sum_singleton,sum_singleton] at shift
  omega

/-- In the single-attachment case the two alternate rows are the only
copies. Together with the singleton root they have no neighbours in the
ten-vertex remainder. Its seventeen edges account for all residual loss
except the single attachment edge. Three residual vertices see five
vertices of the nine-set, and the other seven see four. -/
theorem single_attachment_residual_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (floor : ∀ v, 7≤G.degree v)
    (x z a : V) (dx : G.degree x=8) (dz : G.degree z=7)
    (za : z∉G.neighborFinset x) (common : G.neighborFinset z∩G.neighborFinset x={a})
    (score : (∑ j∈G.neighborFinset x,G.degree j)=62)
    (many : 2≤(univ.filter fun v => G.neighborFinset v=insert z ((G.neighborFinset x).erase a)).card)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let A := G.neighborFinset x
    let S := A∪{z}
    let Y := univ.filter fun v => G.neighborFinset v=insert z (A.erase a)
    let R := Sᶜ \ insert x Y
    Y.card=2 ∧ R.card=10 ∧ (G.induce (R : Set V)).edgeFinset.card=17 ∧
      (∀ r∈R, (G.neighborFinset r∩S).card=4 ∨ (G.neighborFinset r∩S).card=5) ∧
      (R.filter fun r => (G.neighborFinset r∩S).card=5).card=3 := by
  classical
  intro A S Y
  let N (v : V) := G.neighborFinset v
  let T := insert z (A.erase a)
  obtain ⟨Y₀,sy₀,two⟩ := exists_subset_card_eq (show 2≤Y.card from many)
  let C := insert x Y₀
  let R := Sᶜ \ C
  let w (v : V) := (mask G S v).card
  have sym {v u : V} (h : v∈N u) : u∈N v :=
    (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp h).symm
  have loop (v) : v∉N v := fun h => G.loopless.irrefl _ ((G.mem_neighborFinset _ _).mp h)
  have ax : a∈A := (mem_inter.mp (common.symm ▸ mem_singleton_self a)).2
  have az : a∈N z := (mem_inter.mp (common.symm ▸ mem_singleton_self a)).1
  have ia : Independent G A := fun i hi j hj => neighbor_independent G sat.prop x i j hi hj
  have dn : Disjoint A {z} := Finset.disjoint_left.mpr fun _ h m => za (mem_singleton.mp m ▸ h)
  have iz : Independent G {z} := fun i hi j hj => by
    rw [mem_singleton.mp hi,mem_singleton.mp hj]; exact G.loopless.irrefl _
  have small : (mask G A z).card=1 := congrArg Finset.card common |>.trans (card_singleton _)
  have sA : A.card=8 := (G.card_neighborFinset_eq_degree x).trans dx
  have sS : S.card=9 := by change (A∪{z}).card=9; rw [card_union_of_disjoint dn,sA,card_singleton]
  have sT : T.card=8 := by
    change (insert z (A.erase a)).card=8
    rw [card_insert_of_notMem (fun m => za (mem_of_mem_erase m)),card_erase_of_mem ax,sA]
  have subS : T⊆S := by
    intro j jm
    exact (mem_insert.mp jm).elim (fun e => mem_union_right _ (mem_singleton.mpr e))
      (fun m => mem_union_left _ (mem_of_mem_erase m))
  have ny {y} (hy : y∈Y) : N y=T := (mem_filter.mp hy).2
  have xy : x∉Y := by
    intro hx; apply za; change z∈N x; rw [ny hx]; exact mem_insert_self _ _
  have xp : x≠z := fun e => by have h := e ▸ dz; omega
  have outside (y) (hy : y∈Y) : y∈Sᶜ := by
    have yz : y∈N z := sym ((ny hy).symm ▸ mem_insert_self _ _)
    apply mem_compl.mpr; intro m
    rcases mem_union.mp m with ya|yz'
    · have pos : 0<(A.erase a).card := by rw [card_erase_of_mem ax,sA]; decide
      obtain ⟨b,hb⟩ := card_pos.mp pos
      have by' : b∈N y := (ny hy).symm ▸ mem_insert_of_mem hb
      exact ia y ya b (mem_of_mem_erase hb) ((G.mem_neighborFinset _ _).mp by')
    · exact loop z (mem_singleton.mp yz' ▸ yz)
  have cs : C⊆Sᶜ := insert_subset
    (mem_compl.mpr fun h => (mem_union.mp h).elim (loop x) (fun m => xp (mem_singleton.mp m)))
    (fun y hy => outside y (sy₀ hy))
  have sizeC : C.card=3 := by change (insert x Y₀).card=3; rw [card_insert_of_notMem (fun h => xy (sy₀ h)),two]
  have sizeR : R.card=10 := by change (Sᶜ\C).card=10; rw [card_sdiff_of_subset cs,card_compl,order,sS,sizeC]
  have root (v) (vc : v∈C) : N v⊆S ∧ w v=8 := by
    change N v⊆S ∧ (N v∩S).card=8
    rcases mem_insert.mp vc with rfl|vy
    · have sub : N v⊆S := subset_union_left
      exact ⟨sub,by rw [inter_eq_left.mpr sub]; exact sA⟩
    · rw [ny (sy₀ vy),inter_eq_left.mpr subS]; exact ⟨subS,sT⟩
  change (∑ j∈A,G.degree j)=62 at score
  have cost : lossOn G univ (fun v => decide (v∈S))=36 := by
    have k := transfer G A {z} dn ia iz
    simp only [sum_singleton,small,dz,score,mass] at k
    change lossOn G univ (fun v => decide (v∈A∪{z}))=36; omega
  have internalS : (∑ j∈S,(mask G S j).card)=2 := by
    have k := volume_union G A {z} dn
    rw [independent_zero G A ia,independent_zero G {z} iz,sum_singleton,small] at k
    exact k
  have cross : (∑ j∈Sᶜ,w j)=67 := by
    have all := volume_union G S Sᶜ disjoint_compl_right
    rw [union_compl,← loss_by_sides,cost] at all
    simp only [mask,inter_univ,G.card_neighborFinset_eq_degree,G.sum_degrees_eq_twice_card_edges,mass] at all
    change _ = 36+2*(∑ j∈Sᶜ,w j) at all; omega
  have sumR : (∑ r∈R,w r)=43 := by
    have eq := sum_sdiff cs (f:=w)
    rw [sum_congr (s₁:=C) rfl (fun v m => (root v m).2),sum_const,Nat.nsmul_eq_mul,sizeC,cross] at eq
    change (∑ r∈R,w r)+_=67 at eq; omega
  have basic {v} (m : v∈Sᶜ) : 4≤w v := stable G S cost bad (mem_compl.mp m) (floor v)
  have max {r} (hr : r∈R) : w r≤7 := by
    have sum := sum_erase_add R w hr
    have bound := sum_le_sum (s:=R.erase r) (fun i hi => basic (mem_sdiff.mp (mem_of_mem_erase hi : i∈R)).1)
    rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem hr,sizeR] at bound
    omega
  have residualNeigh {r} (hr : r∈R) : ∃ t ∈ Sᶜ,G.Adj r t := by
    by_contra! no
    have ns : N r⊆S := by
      intro j jr
      by_contra js
      exact no j (mem_compl.mpr js) ((G.mem_neighborFinset _ _).mp jr)
    have seven := max hr
    change (N r ∩ S).card≤7 at seven
    rw [inter_eq_left.mpr ns] at seven
    by_cases zr : z∈N r
    · have sub : N r⊆T := by
        intro j hj
        rcases mem_union.mp (ns hj) with ja|jz
        · have ar : a∉N r := fun m => neighbor_independent G sat.prop r z a zr m ((G.mem_neighborFinset _ _).mp az)
          exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => ar (e ▸ hj),ja⟩)
        · exact mem_insert.mpr (.inl (mem_singleton.mp jz))
      obtain ⟨y,hy⟩ := card_pos.mp (show 0<Y₀.card by omega)
      have same := equal_of_neighbor_subset G sat (show N r⊆N y from (ny (sy₀ hy)).symm ▸ sub)
      change N r=N y at same
      rw [same,ny (sy₀ hy),sT] at seven; omega
    · have sub : N r⊆A := fun j hj => (mem_union.mp (ns hj)).resolve_right (fun m => zr (mem_singleton.mp m ▸ hj))
      have same := equal_of_neighbor_subset G sat sub
      have eq : N r=A := same
      rw [eq,sA] at seven; omega
  have range (r) (hr : r∈R) : w r=4 ∨ w r=5 := by
    obtain ⟨t,ts,rt⟩ := residualNeigh hr
    have upper := card_le_card (show mask G S r ∪ mask G S t ⊆ S from union_subset inter_subset_right inter_subset_right)
    rw [card_union_of_disjoint (mask_disjoint G sat.prop S rt),sS] at upper
    change w r+w t≤9 at upper
    have h := basic ts; have l := basic (mem_sdiff.mp hr).1; omega
  have eqY : Y=Y₀ := by
    apply Subset.antisymm _ sy₀
    intro y hy
    by_contra hn
    have r : y∈R := mem_sdiff.mpr ⟨outside y hy,fun m => (mem_insert.mp m).elim (fun e => xy (e ▸ hy)) hn⟩
    have h := max r
    change (N y∩S).card≤7 at h
    rw [ny hy,inter_eq_left.mpr subS,sT] at h; omega
  have noRoot (c) (hc : c∈C) (r) (hr : r∈Sᶜ) : ¬G.Adj c r :=
    fun e => mem_compl.mp hr ((root c hc).1 ((G.mem_neighborFinset _ _).mpr e))
  have sides := loss_by_sides G S
  rw [cost,internalS] at sides
  have dis : Disjoint C R := Finset.disjoint_left.mpr fun _ hc hr => (mem_sdiff.mp hr).2 hc
  have cover : C∪R=Sᶜ := by change C∪(Sᶜ\C)=Sᶜ; exact union_sdiff_of_subset cs
  have eR : (G.induce (R : Set V)).edgeFinset.card=17 := by
    have cut := volume_union G C R dis
    rw [cover,independent_zero G C (fun i hi j hj => noRoot i hi j (cs hj))] at cut
    have emptyCross (r) (hr : r∈R) : (mask G C r).card=0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr
      fun c h => noRoot c (mem_inter.mp h).2 r (mem_sdiff.mp hr).1 ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1).symm)
    rw [sum_eq_zero emptyCross,zero_add] at cut
    have vol := FiveHighParts.induced_volume G R
    change (∑ j∈R,(mask G R j).card)=_ at vol
    omega
  have tall : (R.filter fun r => w r=5).card=3 := by
    have total := sum_congr (s₁:=R) rfl (fun i hi => show w i=4+(if w i=5 then (1 : ℕ) else 0) by
      rcases range i hi with h|h <;> simp [h])
    simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,sizeR,sum_boole] at total
    change (∑ r∈R,w r)=10*4+(R.filter fun r => w r=5).card at total
    omega
  rw [eqY]
  exact ⟨two,sizeR,eR,range,tall⟩

private theorem no_pentagon (tri : G.CliqueFree 3) (B : Finset V) (size : B.card=7)
    {e u v t w : V} (eu : G.Adj e u) (uv : G.Adj u v) (vt : G.Adj v t)
    (tw : G.Adj t w) (we : G.Adj w e)
    (he : 3≤(mask G B e).card) (hu : 3≤(mask G B u).card) (hv : 3≤(mask G B v).card)
    (ht : 3≤(mask G B t).card) (hw : 3≤(mask G B w).card) : False := by
  classical
  let f (i j : V) := if G.Adj i j then (1 : ℕ) else 0
  have each (i j k : V) (ij : G.Adj i j) : f i k+f j k≤1 := by
    by_cases h : G.Adj i k
    · have no : ¬ G.Adj j k := neighbor_independent G tri i j k ((G.mem_neighborFinset _ _).mpr ij)
        ((G.mem_neighborFinset _ _).mpr h)
      simp [f,h,no]
    · by_cases h' : G.Adj j k <;> simp [f,h,h']
  have bound := sum_le_sum (s:=B) (fun k _ => show f e k+f u k+f v k+f t k+f w k≤2 by
    have h1 := each _ _ k eu; have h2 := each _ _ k uv; have h3 := each _ _ k vt
    have h4 := each _ _ k tw; have h5 := each _ _ k we; omega)
  have vol (i) : (∑ k∈B,f i k)=(mask G B i).card := by
    change (∑ k∈B,if G.Adj i k then (1 : ℕ) else 0)=_
    simp only [sum_boole,Nat.cast_id]; congr 1; ext k; simp [mask,and_comm]
  simp only [sum_add_distrib,vol,sum_const,Nat.nsmul_eq_mul,size] at bound
  omega

/-- Removing a row and a column of a five-by-four board leaves twelve
cells. The neighbours of the row and column exclude a whole rectangle
inside those twelve cells. -/
private theorem rectangle (U W : Finset V) (uc : U.card=5) (wc : W.card=4)
    {u w : V} (um : u∈U) (wm : w∈W) (uw : ¬G.Adj u w)
    (smin : 2≤(mask G W u).card) (tmin : 2≤(mask G U w).card)
    (empty : ∀ v∈mask G W u,∀ t∈mask G U w,¬G.Adj t v) :
    (∑ t∈U,(mask G W t).card)≤12 := by
  classical
  let X := mask G U w
  let Y := mask G W u
  let d (j : V) := 4-(mask G W j).card
  have le4 (j) : (mask G W j).card≤4 := (card_le_card (show mask G W j⊆W from inter_subset_right)).trans_eq wc
  have ux : u∉X := fun m => uw ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1).symm
  have setSub : insert u X⊆U := insert_subset um inter_subset_right
  have xcost (t) (tx : t∈X) : Y.card≤d t := by
    have dis : Disjoint Y (mask G W t) := Finset.disjoint_left.mpr fun v vy vt =>
      empty v vy t tx ((G.mem_neighborFinset _ _).mp (mem_inter.mp vt).1)
    have h := card_le_card (show Y ∪ mask G W t⊆W from union_subset inter_subset_right inter_subset_right)
    rw [card_union_of_disjoint dis,wc] at h; dsimp [d]; omega
  have other (t) (tm : t∈U\insert u X) : 1≤d t := by
    have no : w∉mask G W t := fun m => (mem_sdiff.mp tm).2 (mem_insert_of_mem (mem_inter.mpr
      ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp m).1).symm,(mem_sdiff.mp tm).1⟩))
    have h := card_le_card (show mask G W t⊆W.erase w from fun j h =>
      mem_erase.mpr ⟨fun e => no (e ▸ h),(mem_inter.mp h).2⟩)
    rw [card_erase_of_mem wm,wc] at h; dsimp [d]; omega
  have rows := sum_le_sum xcost; have rest := sum_le_sum other
  rw [sum_const,Nat.nsmul_eq_mul] at rows
  rw [sum_const,Nat.nsmul_eq_mul,card_sdiff_of_subset setSub,uc,card_insert_of_notMem ux] at rest
  have sum := sum_sdiff setSub (f:=d); rw [sum_insert ux] at sum
  have total := sum_congr (s₁:=U) rfl (fun j _ => show d j+(mask G W j).card=4 from Nat.sub_add_cancel (le4 j))
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,uc] at total
  have xs : 2≤X.card := tmin; have ys : 2≤Y.card := smin
  have yt : Y.card≤4 := le4 u
  have xt := card_le_card setSub; rw [card_insert_of_notMem ux,uc] at xt
  have mul : X.card+Y.card≤X.card*Y.card := by nlinarith [Nat.zero_le ((X.card-2)*(Y.card-2)),Nat.sub_add_cancel xs,Nat.sub_add_cancel ys]
  have du : d u=4-Y.card := rfl
  omega


/-- A singleton attachment to the root neighbourhood forces a cut
with at most seventeen monochromatic edges. -/
theorem single_attachment_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (floor : ∀ v,7≤G.degree v) (x z a : V) (dx : G.degree x=8) (dz : G.degree z=7)
    (da : G.degree a=7) (za : z∉G.neighborFinset x)
    (common : G.neighborFinset z∩G.neighborFinset x={a}) (score : (∑ j∈G.neighborFinset x,G.degree j)=62)
    (many : 2≤(univ.filter fun v => G.neighborFinset v=insert z ((G.neighborFinset x).erase a)).card) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let N (v : V) := G.neighborFinset v
  let A := N x
  let Y := univ.filter fun y => N y = insert z (A.erase a)
  let C := insert x Y
  let U := N a \ {x,z}
  let W := N z \ insert a Y
  let S := A ∪ {z}
  let R := Sᶜ \ C
  let B := A.erase a
  obtain ⟨sy,rc,er,range,_⟩ := single_attachment_residual_85 G sat order mass floor x z a dx dz za common score many bad
  change Y.card=2 at sy
  change R.card=10 at rc
  change (G.induce (R : Set V)).edgeFinset.card=17 at er
  change ∀ r∈R,(mask G S r).card=4 ∨ (mask G S r).card=5 at range
  have sym {v w : V} (h : v ∈ N w) : w ∈ N v :=
    (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp h).symm
  have loop (v) : v ∉ N v := fun h => G.loopless.irrefl v ((G.mem_neighborFinset _ _).mp h)
  have ni (v) : Independent G (N v) := fun i hi j hj => neighbor_independent G sat.prop v i j hi hj
  have ia : Independent G A := ni x
  have ax : a∈A := (mem_inter.mp (common.symm ▸ mem_singleton_self a)).2
  have az : a ∈ N z := (mem_inter.mp (common.symm ▸ mem_singleton_self a)).1
  have xz : x ≠ z := by
    intro e
    have h : N z ∩ A = A := by change N z ∩ N x = N x; simp only [←e,inter_self]
    have ct := congrArg Finset.card (h.symm.trans common)
    rw [card_singleton] at ct
    change (G.neighborFinset x).card=1 at ct
    rw [G.card_neighborFinset_eq_degree,dx] at ct; omega
  have ny {y} (m : y ∈ Y) : N y=insert z (A.erase a) := (mem_filter.mp m).2
  have yz {y} (m : y ∈ Y) : y ∈ N z := sym ((ny m).symm ▸ mem_insert_self _ _)
  have noY : a ∉ Y := by
    intro h
    have n := congrArg Finset.card (ny h)
    rw [card_insert_of_notMem (fun j => za (mem_of_mem_erase j)),card_erase_of_mem ax] at n
    change (G.neighborFinset a).card = (G.neighborFinset x).card - 1 + 1 at n
    rw [G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree,dx,da] at n; omega
  have yiA {y} (hy : y ∈ Y) : y ∉ A := by
    intro ya
    exact noY ((mem_singleton.mp (common ▸ mem_inter.mpr ⟨yz hy,ya⟩)) ▸ hy)
  have xy : x ∉ Y := fun m => za (sym (yz m))
  have xn : x ∈ N a := sym ax
  have zn : z ∈ N a := sym az
  have size (v) : (N v).card=G.degree v := G.card_neighborFinset_eq_degree v
  have sizeA : A.card=8 := (size x).trans dx
  have uc : U.card=5 := by
    change (N a\{x,z}).card=5
    rw [card_sdiff_of_subset (insert_subset xn (singleton_subset_iff.mpr zn)),card_pair xz,size,da]
  have wc : W.card=4 := by
    change (N z\insert a Y).card=4
    rw [card_sdiff_of_subset (insert_subset az (fun _ hy => yz hy)),card_insert_of_notMem noY,sy,size,dz]
  have wy {w} (m : w∈W) : w∉Y := fun y => (mem_sdiff.mp m).2 (mem_insert_of_mem y)
  have wa {w} (m : w∈W) : w∉A := fun h => (mem_sdiff.mp m).2 (mem_insert.mpr (Or.inl
    (mem_singleton.mp (common ▸ mem_inter.mpr ⟨(mem_sdiff.mp m).1,h⟩))))
  have wz {w} (m : w∈W) : w≠z := fun e => loop z (e ▸ (mem_sdiff.mp m).1)
  have wx {w} (m : w∈W) : w≠x := fun e => za (sym (e ▸ (mem_sdiff.mp m).1))
  have ua {u} (m : u∈U) : u∉A := fun h => ia a ax u h ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp m).1)
  have ux {u} (m : u∈U) : u≠x := fun e => (mem_sdiff.mp m).2 (mem_insert.mpr (Or.inl e))
  have uz {u} (m : u∈U) : u≠z := fun e => (mem_sdiff.mp m).2 (mem_insert_of_mem (mem_singleton.mpr e))
  have unz {u} (m : u∈U) : u∉N z := fun h => ni a z zn u (mem_sdiff.mp m).1 ((G.mem_neighborFinset _ _).mp h)
  have cn {c} (hc : c∈C) {v} (nv : v ∉ A) (vz : v ≠ z) : ¬G.Adj c v := by
    rcases mem_insert.mp hc with e|y
    · subst c; exact fun h => nv ((G.mem_neighborFinset _ _).mpr h)
    · intro h
      have m : v ∈ N c := (G.mem_neighborFinset _ _).mpr h
      rw [ny y] at m
      exact (mem_insert.mp m).elim vz (fun t => nv (mem_of_mem_erase t))
  have hS {v} (na : v∉A) (ne : v≠z) : v∈Sᶜ := mem_compl.mpr fun s =>
    (mem_union.mp s).elim na (fun h => ne (mem_singleton.mp h))
  have ur : U⊆R := fun _ hu => mem_sdiff.mpr ⟨hS (ua hu) (uz hu),fun m =>
    (mem_insert.mp m).elim (ux hu) (fun y => unz hu (yz y))⟩
  have wr : W⊆R := fun _ hw => mem_sdiff.mpr ⟨hS (wa hw) (wz hw),fun m =>
    (mem_insert.mp m).elim (wx hw) (wy hw)⟩
  have sep : Disjoint U W := Finset.disjoint_left.mpr fun _ hu hw => unz hu (mem_sdiff.mp hw).1
  let D := U∪W
  have sub : D⊆R := union_subset ur wr
  have dc : D.card=9 := by change (U∪W).card=9; rw [card_union_of_disjoint sep,uc,wc]
  obtain ⟨e,exc⟩ := card_eq_one.mp (show (R\D).card=1 by rw [card_sdiff_of_subset sub,rc,dc])
  obtain ⟨re,ed⟩ := mem_sdiff.mp (show e∈R\D from exc.symm ▸ mem_singleton_self e)
  have cover : D∪{e}=R := by rw [←exc,union_sdiff_of_subset sub]
  have de : Disjoint D {e} := Finset.disjoint_left.mpr fun _ hm he => ed (mem_singleton.mp he ▸ hm)
  have rA {v} (vr : v∈R) : v∉A := fun m => mem_compl.mp (mem_sdiff.mp vr).1 (mem_union_left _ m)
  have rz {v} (vr : v∈R) : v≠z := fun m => mem_compl.mp (mem_sdiff.mp vr).1 (mem_union_right _ (mem_singleton.mpr m))
  have rx {v} (vr : v∈R) : v≠x := fun m => (mem_sdiff.mp vr).2 (mem_insert.mpr (.inl m))
  have rY {v} (vr : v∈R) : v∉Y := fun m => (mem_sdiff.mp vr).2 (mem_insert_of_mem m)
  have ea : ¬G.Adj a e := by
    intro h
    apply ed (mem_union_left _ (mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr h,?_⟩))
    exact fun m => (mem_insert.mp m).elim (rx re) (fun h => rz re (mem_singleton.mp h))
  have ez : ¬G.Adj z e := by
    intro h
    apply ed (mem_union_right _ (mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr h,?_⟩))
    exact fun m => (mem_insert.mp m).elim (fun eq => rA re (eq ▸ ax)) (rY re)
  have witness {i j : V} (ne : i≠j) (no : ¬G.Adj i j) : ∃ t,G.Adj i t ∧ G.Adj j t := by
    obtain ⟨K,ik,jk,ci,cj⟩ := exists_of_maximal_cliqueFree_not_adj (n:=2) sat ne no
    have one : K.card=1 := by have h := ci.2; rw [card_insert_of_notMem ik] at h; omega
    obtain ⟨t,rfl⟩ := card_eq_one.mp one
    exact ⟨t,ci.1 (by simp) (by simp) (by simpa using ik),cj.1 (by simp) (by simp) (by simpa using jk)⟩
  obtain ⟨u,au,eu⟩ := witness (i:=a) (j:=e) (fun eq => rA re (eq ▸ ax)) ea
  obtain ⟨w,zw,ew⟩ := witness (rz re).symm ez
  have um : u∈U := by
    refine mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr au,?_⟩
    intro m
    rcases mem_insert.mp m with eq|m
    · subst u; exact rA re ((G.mem_neighborFinset _ _).mpr eu.symm)
    · have eq := mem_singleton.mp m; subst u; exact ez eu.symm
  have wm : w∈W := by
    refine mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr zw,?_⟩
    intro m
    rcases mem_insert.mp m with eq|h
    · subst w; exact ea ew.symm
    · exact cn (mem_insert_of_mem h) (rA re) (rz re) ew.symm
  have bc : B.card=7 := by change (A.erase a).card=7; rw [card_erase_of_mem ax,sizeA]
  have ss : B∪{a,z}=S := by
    change (A.erase a)∪{a,z}=A∪{z}
    ext v
    simp only [mem_union,mem_insert,mem_singleton,mem_erase]
    by_cases eq : v=a
    · subst v; simp [ax]
    · tauto
  have bp : Disjoint B {a,z} := Finset.disjoint_left.mpr fun i ib m =>
    (mem_insert.mp m).elim (mem_erase.mp ib).1 (fun eq => za (mem_singleton.mp eq ▸ mem_of_mem_erase ib))
  have ab : a≠z := fun eq => za (eq ▸ ax)
  have atMostOne (i) : (mask G {a,z} i).card≤1 := by
    have ds : mask G {a,z} i⊆{a,z} := inter_subset_right
    have ne : mask G {a,z} i≠{a,z} := by
      intro eq
      have l := (mem_inter.mp (show a∈mask G {a,z} i from eq.symm ▸ mem_insert_self _ _)).1
      have h := (mem_inter.mp (show z∈mask G {a,z} i from eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
      exact ni i z h a l ((G.mem_neighborFinset _ _).mp az)
    have k := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨ds,ne⟩)
    rw [card_pair ab] at k; omega
  have pieces (i) : (mask G S i).card=(mask G B i).card+(mask G {a,z} i).card :=
    ss ▸ mask_add G i B {a,z} bp
  have lower {i} (ir : i∈R) : 3≤(mask G B i).card := by
    have h := range i ir; have p := pieces i; have t := atMostOne i; omega
  have ecore : 4≤(mask G B e).card := by
    have h : mask G {a,z} e=∅ := eq_empty_iff_forall_notMem.mpr fun i hi => by
      have adj := ((G.mem_neighborFinset _ _).mp (mem_inter.mp hi).1).symm
      rcases mem_insert.mp (mem_inter.mp hi).2 with eq|m
      · subst i; exact ea adj
      · have eq := mem_singleton.mp m; subst i; exact ez adj
    have count := pieces e
    rw [h,card_empty,add_zero] at count
    have v := range e re; omega
  have crossFour {i} (ei : G.Adj e i) : (mask G S i).card≤4 := by
    have k := card_le_card (show mask G B e∪mask G B i⊆B from union_subset inter_subset_right inter_subset_right)
    rw [card_union_of_disjoint (mask_disjoint G sat.prop B ei),bc] at k
    have p := pieces i; have t := atMostOne i; omega
  have split (i) (ir : i∈R) : G.degree i=(mask G S i).card+(mask G R i).card := by
    have eq : mask G Sᶜ i=mask G R i := by
      ext j
      constructor
      · intro jm; obtain ⟨ji,js⟩ := mem_inter.mp jm
        exact mem_inter.mpr ⟨ji,mem_sdiff.mpr ⟨js,fun jc => cn jc (rA ir) (rz ir) ((G.mem_neighborFinset _ _).mp ji).symm⟩⟩
      · intro jm; exact mem_inter.mpr ⟨(mem_inter.mp jm).1,(mem_sdiff.mp (mem_inter.mp jm).2).1⟩
    have k := mask_add G i S Sᶜ disjoint_compl_right
    rw [union_compl,eq] at k
    simpa only [mask,inter_univ,G.card_neighborFinset_eq_degree] using k
  have iu : Independent G U := fun i hi j hj => ni a i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).1
  have iw : Independent G W := fun i hi j hj => ni z i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).1
  have ir (K : Finset V) (ik : Independent G K) (i) (hi : i∈K) : (mask G K i).card=0 :=
    card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun j h =>
      ik i hi j (mem_inter.mp h).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1))
  have bound (i) (hi : i∈R) (ei : G.Adj e i) : 2≤(mask G U i).card+(mask G W i).card := by
    have k := split i hi
    rw [←cover,mask_add G i D {e} de,show D=U∪W from rfl,mask_add G i U W sep] at k
    have t := card_le_card (show mask G {e} i⊆{e} from inter_subset_right)
    rw [card_singleton] at t
    have h := crossFour ei; have f := floor i; omega
  have un := bound u (ur um) eu; rw [ir U iu u um,zero_add] at un
  have wn := bound w (wr wm) ew; rw [ir W iw w wm,add_zero] at wn
  have hole (v) (vm : v∈mask G W u) (t) (tm : t∈mask G U w) : ¬G.Adj t v := fun tv =>
    no_pentagon G sat.prop B bc eu ((G.mem_neighborFinset _ _).mp (mem_inter.mp vm).1)
      tv.symm ((G.mem_neighborFinset _ _).mp (mem_inter.mp tm).1).symm ew.symm
      (lower re) (lower (ur um)) (lower (wr (mem_inter.mp vm).2)) (lower (ur (mem_inter.mp tm).2)) (lower (wr wm))
  have max := rectangle G U W uc wc um wm (ni e u ((G.mem_neighborFinset _ _).mpr eu) w ((G.mem_neighborFinset _ _).mpr ew)) un wn hole
  have vD := volume_union G U W sep
  rw [independent_zero G U iu,independent_zero G W iw,←internal_sum G U W] at vD
  have vR := volume_union G D {e} de
  have ie : Independent G {e} := fun i hi j hj => by rw [mem_singleton.mp hi,mem_singleton.mp hj]; exact G.loopless.irrefl _
  rw [cover,independent_zero G {e} ie,sum_singleton] at vR
  have vol := FiveHighParts.induced_volume G R
  rw [er] at vol
  change (∑ j∈R,(mask G R j).card)=2*17 at vol
  change (∑ j∈D,(mask G D j).card)=_ at vD
  have deg := split e re; have high := cap e; have ran := range e re
  have sm := card_le_card (show mask G D e⊆mask G R e from inter_subset_inter_left sub)
  omega


/-- With exactly two degree-seven neighbours at a singleton root, the
only possible obstruction has a double attachment. Both low neighbours
are twins, and the exterior degree-seven vertex has at least four
neighbours of degree seven. -/
theorem forced_double_attachment_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (floor : ∀ v,7≤G.degree v) (x : V) (dx : G.degree x=8)
    (unique : ∀ v,G.neighborFinset v=G.neighborFinset x → v=x)
    (P : Finset V) (inside : P⊆G.neighborFinset x) (two : P.card=2)
    (low : ∀ l∈P,G.degree l=7) (full : ∀ j∈G.neighborFinset x\P,G.degree j=8)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    let A := G.neighborFinset x
    ∃ z∉A, G.degree z=7 ∧ G.neighborFinset z∩A=P ∧
      (∀ a∈P,∀ b∈P,G.neighborFinset a=G.neighborFinset b) ∧
      2≤(univ.filter fun y => G.neighborFinset y=insert z (A\P)).card ∧
      4≤((G.neighborFinset z).filter fun v => G.degree v=7).card := by
  classical
  intro A
  let N (v : V) := G.neighborFinset v
  let Q := A\P
  obtain ⟨z,za,dz,hit,dis,_,many⟩ := Singleton85.deficient_exchange_85 G sat order mass cap floor dx unique P inside two low full bad
  have size : A.card=8 := (G.card_neighborFinset_eq_degree x).trans dx
  have six : Q.card=6 := by change (A\P).card=6; rw [card_sdiff_of_subset inside,size,two]
  have score : (∑ i∈A,G.degree i)=62 := by
    have s := sum_sdiff inside (f:=fun j => G.degree j)
    rw [sum_congr rfl full,sum_congr (s₁:=P) rfl low] at s
    simp only [sum_const,Nat.nsmul_eq_mul,two] at s
    change Q.card*8+2*7=∑ j∈A,G.degree j at s; omega
  have sub : N z∩A⊆P := by
    intro j jm
    by_contra jp
    exact Finset.disjoint_left.mp dis (mem_inter.mp jm).1 (mem_sdiff.mpr ⟨(mem_inter.mp jm).2,jp⟩)
  have nz : (N z∩A).Nonempty := by
    obtain ⟨p,hp⟩ := hit
    exact ⟨p,mem_inter.mpr ⟨(mem_inter.mp hp).1,inside (mem_inter.mp hp).2⟩⟩
  have diff : A\N z=A\(N z∩A) := by ext j; simp only [mem_sdiff,mem_inter]; tauto
  change 2≤(univ.filter fun v => N v=insert z (A\N z)).card at many
  rw [diff] at many
  have both : N z∩A=P := by
    by_contra ne
    have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩)
    have pos := card_pos.mpr nz
    obtain ⟨a,one⟩ := card_eq_one.mp (show (N z∩A).card=1 by omega)
    have ap := sub (show a∈N z∩A from one.symm ▸ mem_singleton_self a)
    rw [one,sdiff_singleton_eq_erase] at many
    exact bad (single_attachment_cut_85 G sat order mass cap floor x z a dx dz (low a ap) za one score many)
  rw [both] at many
  have sym {v w : V} (h : v∈N w) : w∈N v := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp h).symm
  have xz : x≠z := by intro e; have k := e ▸ dz; omega
  have same (a) (ha : a∈P) (b) (hb : b∈P) : N a=N b := by
    by_contra no
    exact bad (Singleton85.distinct_double_attachment_cut_85 G sat.prop order mass cap floor dx xz za P
      ((inter_comm A (N z)).trans both) two low many b a hb ha no)
  let Y := univ.filter fun y => N y=insert z Q
  have sizeY : 2≤Y.card := many
  have neigh (y) (hy : y∈Y) : N y=insert z Q := (mem_filter.mp hy).2
  have py : Disjoint P Y := by
    apply Finset.disjoint_left.mpr
    intro y yp yy
    obtain ⟨q,hq⟩ := card_pos.mp (show 0<Q.card by omega)
    have qy : q∈N y := (neigh y yy).symm ▸ mem_insert_of_mem hq
    exact neighbor_independent G sat.prop x y q (inside yp) (mem_sdiff.mp hq).1 ((G.mem_neighborFinset _ _).mp qy)
  have cy : P∪Y⊆(N z).filter fun v => G.degree v=7 := by
    intro j jm
    rcases mem_union.mp jm with jp|jy
    · exact mem_filter.mpr ⟨(mem_inter.mp (both.symm ▸ jp)).1,low j jp⟩
    · refine mem_filter.mpr ⟨sym ((neigh j jy).symm ▸ mem_insert_self z Q),?_⟩
      rw [← G.card_neighborFinset_eq_degree]; change (N j).card=7
      rw [neigh j jy,card_insert_of_notMem (fun h => za (mem_sdiff.mp h).1),six]
  have count := card_le_card cy
  rw [card_union_of_disjoint py,two] at count
  exact ⟨z,za,dz,both,same,many,by change 4≤((N z).filter fun v => G.degree v=7).card; omega⟩

#print axioms single_attachment_residual_85
#print axioms single_attachment_cut_85
#print axioms forced_double_attachment_85
end Erdos23AdjacentNine.Residual85
