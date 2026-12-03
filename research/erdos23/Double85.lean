import Residual85

/-! Double attachments in the 85-edge layer of Erdős 23. -/
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.Double85
open private mask mask_add mask_disjoint arc arc_sum mono internal_sum neighbor_independent
  FiveHighParts.induced_volume from AdjacentNine

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private noncomputable def part (f : V → Fin 8) (i : Fin 8) : Finset V := univ.filter fun v => f v=i
private noncomputable def edges (f : V → Fin 8) (i j : Fin 8) : ℕ := ∑ v∈part f i,(mask G (part f j) v).card

private theorem eight (h : Fin 8 → ℕ) :
    (∑ i,h i)=h 0+h 1+h 2+h 3+h 4+h 5+h 6+h 7 := by
  have eq : (univ : Finset (Fin 8))={0,1,2,3,4,5,6,7} := by decide
  rw [eq]; simp (config := {decide := true}) [add_assoc]

private theorem pieces (f : V → Fin 8) (h : V → ℕ) :
    (∑ i,∑ v∈part f i,h v)=∑ v,h v :=
  sum_fiberwise_of_maps_to (s:=univ) (t:=univ) (g:=f) (fun _ _ => mem_univ _) h

private theorem row (f : V → Fin 8) (i : Fin 8) : (∑ j,edges G f i j)=∑ v∈part f i,G.degree v := by
  classical
  have vol (v) (T : Finset V) : (mask G T v).card=∑ w∈T,arc G v w := by
    simp only [arc,sum_boole,Nat.cast_id]; congr 1; ext w; simp [mask,and_comm]
  simp only [edges,vol]
  rw [sum_comm]
  exact sum_congr rfl fun v _ => (pieces f (arc G v)).trans (arc_sum G v)

private theorem colour_loss (f : V → Fin 8) (d : Fin 8 → Bool) :
    lossOn G univ (d ∘ f)=∑ i,∑ j,if d i=d j then edges G f i j else 0 := by
  classical
  have block (i j : Fin 8) :
      (∑ v∈part f i,∑ w∈part f j,mono G (d ∘ f) v w)=if d i=d j then edges G f i j else 0 := by
    by_cases eq : d i=d j
    · rw [if_pos eq]; unfold edges
      apply sum_congr rfl; intro v hv
      have k := (mem_filter.mp hv).2
      have each (w) (hw : w∈part f j) : mono G (d ∘ f) v w=arc G v w := by
        simp [mono,arc,Function.comp_apply,k,(mem_filter.mp hw).2,eq]
      calc
        _ = ∑ w∈part f j,arc G v w := sum_congr rfl each
        _ = (mask G (part f j) v).card := by
          simp only [arc,sum_boole,Nat.cast_id]; congr 1; ext w; simp [mask,and_comm]
    · rw [if_neg eq]; apply sum_eq_zero; intro v hv; apply sum_eq_zero; intro w hw
      simp [mono,Function.comp_apply,(mem_filter.mp hv).2,(mem_filter.mp hw).2,eq]
  change (∑ v,∑ w,mono G (d ∘ f) v w)=_
  rw [← pieces f]
  apply sum_congr rfl; intro i _
  simp_rw [← block i]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun v _ => (pieces f (mono G (d ∘ f) v)).symm

/-- The classes are P, Y, the singleton x, the singleton z, Q, W, C and R, in that order.
The first four have prescribed adjacencies to every class. -/
private def coreLink (i j : Fin 8) : Prop :=
  match i.val with
  | 0 => j=2 ∨ j=3 ∨ j=5
  | 1 => j=3 ∨ j=4
  | 2 => j=0 ∨ j=4
  | 3 => j=0 ∨ j=1 ∨ j=6
  | _ => False

private instance (i j : Fin 8) : Decidable (coreLink i j) := by
  unfold coreLink; split <;> infer_instance

private theorem core_weight (f : V → Fin 8)
    (link : ∀ v, (f v).val<4 → ∀ w, G.Adj v w ↔ coreLink (f v) (f w))
    (i j : Fin 8) (small : i.val<4) :
    edges G f i j=if coreLink i j then (part f i).card*(part f j).card else 0 := by
  classical
  have step (v) (hv : v∈part f i) : mask G (part f j) v=(if coreLink i j then part f j else ∅) := by
    have vi : f v=i := (mem_filter.mp hv).2
    ext w
    by_cases wj : w∈part f j
    · have e : f w=j := (mem_filter.mp wj).2
      have h := link v (vi.symm ▸ small) w
      rw [vi,e] at h
      by_cases ij : coreLink i j <;> simp [mask,wj,ij,h]
    · by_cases ij : coreLink i j <;> simp [mask,wj,ij]
  unfold edges
  rw [sum_congr rfl (fun v hv => congrArg Finset.card (step v hv)),sum_const,Nat.nsmul_eq_mul]
  split_ifs <;> simp

private def colours (k : Fin 3) : Fin 8 → Bool :=
  match k.val with
  | 0 => ![true,false,false,false,true,false,true,false]
  | 1 => ![false,true,true,false,false,true,true,false]
  | _ => ![false,false,false,true,true,true,false,false]

/-- Ordered incidence counts. The last diagonal entry counts each internal edge of R twice. -/
private def matrix (qw qc wc qr wr cr rr : ℕ) : Fin 8 → Fin 8 → ℕ :=
  ![![0,0,2,2,0,10,0,0], ![0,0,0,2,12,0,0,0],
    ![2,0,0,0,6,0,0,0], ![2,2,0,0,0,0,3,0],
    ![0,12,6,0,0,qw,qc,qr], ![10,0,0,0,qw,0,wc,wr],
    ![0,0,0,3,qc,wc,0,cr], ![0,0,0,0,qr,wr,cr,rr]]

set_option maxHeartbeats 2000000 in
private theorem matrix_eq (f : V → Fin 8)
    (link : ∀ v,(f v).val<4 → ∀ w,G.Adj v w ↔ coreLink (f v) (f w))
    (sizes : ∀ i,(part f i).card=(![2,2,1,1,6,5,3,2] : Fin 8 → ℕ) i)
    (ind : ∀ (i : Fin 8), 4 ≤ i.val → i.val ≤ 6 → edges G f i i=0) :
    edges G f=matrix (edges G f 4 5) (edges G f 4 6) (edges G f 5 6)
      (edges G f 4 7) (edges G f 5 7) (edges G f 6 7) (edges G f 7 7) := by
  classical
  have sy (i j) : edges G f i j=edges G f j i := internal_sum G _ _
  have top (i j : Fin 8) (small : i.val<4) := core_weight G f link i j small
  simp only [sizes] at top
  funext i j
  fin_cases i <;> fin_cases j
  all_goals first
    | rfl
    | exact sy _ _
    | exact ind _ (by decide) (by decide)
    | refine (top _ _ (by decide)).trans ?_
      first | rw [if_pos (by decide)]; rfl | rw [if_neg (by decide)]; rfl
    | refine (sy _ _).trans ((top _ _ (by decide)).trans ?_)
      first | rw [if_pos (by decide)]; rfl | rw [if_neg (by decide)]; rfl


private theorem forced_counts (f : V → Fin 8)
    (link : ∀ v,(f v).val<4 → ∀ w,G.Adj v w ↔ coreLink (f v) (f w))
    (sizes : ∀ i,(part f i).card=(![2,2,1,1,6,5,3,2] : Fin 8 → ℕ) i)
    (ind : ∀ (i : Fin 8), 4 ≤ i.val → i.val ≤ 6 → edges G f i i=0)
    (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (rare : edges G f 7 7=0 ∨ (edges G f 7 7=2 ∧ edges G f 5 7≤5))
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    edges G f 7 7=0 ∧ edges G f 4 7=7 ∧ edges G f 5 7=7 ∧ edges G f 6 7=2 ∧
    (∑ v∈part f 6,G.degree v)=23 ∧ (∑ v∈part f 7,G.degree v)=16 := by
  classical
  let E := edges G f
  let M := matrix (E 4 5) (E 4 6) (E 5 6) (E 4 7) (E 5 7) (E 6 7) (E 7 7)
  have table : edges G f=M := matrix_eq G f link sizes ind
  let vol (i : Fin 8) := ∑ v∈part f i,G.degree v
  have r (i : Fin 8) : M i 0+M i 1+M i 2+M i 3+M i 4+M i 5+M i 6+M i 7=vol i := by
    rw [←eight,←table]; exact row G f i
  have total := pieces f (fun v => G.degree v)
  rw [G.sum_degrees_eq_twice_card_edges,mass,eight] at total
  change vol 0+vol 1+vol 2+vol 3+vol 4+vol 5+vol 6+vol 7=2*85 at total
  have v0 := r 0; have v1 := r 1; have v2 := r 2; have v3 := r 3
  have v4 := r 4; have v5 := r 5; have v6 := r 6; have v7 := r 7
  change 14=vol 0 at v0
  change 14=vol 1 at v1
  change 8=vol 2 at v2
  change 7=vol 3 at v3
  change 18+E 4 5+E 4 6+E 4 7=vol 4 at v4
  change 10+E 4 5+E 5 6+E 5 7=vol 5 at v5
  change 3+E 4 6+E 5 6+E 6 7=vol 6 at v6
  change 0+E 4 7+E 5 7+E 6 7+E 7 7=vol 7 at v7
  have upper (i : Fin 8) : vol i≤(part f i).card*8 := by
    simpa only [sum_const,Nat.nsmul_eq_mul] using sum_le_sum (s:=part f i) (fun v _ => cap v)
  have a := upper 5; have b := upper 6; have c := upper 7
  rw [sizes] at a b c
  change vol 5≤5*8 at a; change vol 6≤3*8 at b; change vol 7≤2*8 at c
  have d := upper 4
  rw [sizes] at d
  change vol 4≤6*8 at d
  have fail (k : Fin 3) : 34<(∑ i,∑ j,if colours k i=colours k j then M i j else 0) := by
    rw [←table,←colour_loss]
    exact Nat.lt_of_not_ge fun h => bad ⟨_,h⟩
  have h0 := fail 0; have h1 := fail 1; have h2 := fail 2
  simp only [eight] at h0 h1 h2
  -- The three cuts lose two core edges each and two pairs of outer classes.
  change 34 < 4+(0+E 4 6)+(0+E 5 7)+(0+E 4 6)+(0+E 5 7+E 7 7) at h0
  change 34 < 4+(0+E 4 7)+(0+E 5 6)+(0+E 5 6)+(0+E 4 7+E 7 7) at h1
  change 34 < 4+(0+E 4 5)+(0+E 4 5)+(0+E 6 7)+(0+E 6 7+E 7 7) at h2
  change E 7 7=0 ∨ (E 7 7=2 ∧ E 5 7≤5) at rare
  change E 7 7=0 ∧ E 4 7=7 ∧ E 5 7=7 ∧ E 6 7=2 ∧ vol 6=23 ∧ vol 7=16
  omega

/-- The exceptional counts require seven edges from R to Q. If both members of R
meet C once, their Q-neighbourhoods coincide. If one meets C twice, two vertices
of C have degree at most seven, violating the degree sum. -/
private theorem no_last_profile (tri : G.CliqueFree 3) (cap : ∀ v,G.degree v≤8)
    (floor : ∀ v,7≤G.degree v) (B Q C R : Finset V) (qb : Q⊆B)
    (bc : B.card=11) (cc : C.card=3) (rc : R.card=2)
    (cvol : (∑ i∈C,G.degree i)=23)
    (cross : (∑ i∈R,(mask G C i).card)=2) (oddQ : (∑ i∈R,(mask G Q i).card)=7)
    (rv : ∀ i∈R,(mask G B i).card+(mask G C i).card=8)
    (cv : ∀ i∈C,(mask G B i).card+(mask G R i).card+1=G.degree i) : False := by
  classical
  have bound {i j} (ij : G.Adj i j) : (mask G B i).card+(mask G B j).card≤11 := by
    have k := card_le_card (show mask G B i∪mask G B j⊆B from union_subset inter_subset_right inter_subset_right)
    rwa [card_union_of_disjoint (mask_disjoint G tri B ij),bc] at k
  obtain ⟨a,b,ab,form⟩ := card_eq_two.mp rc
  have am : a∈R := form.symm ▸ mem_insert_self _ _
  have bm : b∈R := form.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  rw [form,sum_pair ab] at cross oddQ
  have oneCase (r s : V) (rs : r≠s) (hr : R={r,s}) (one : (mask G C r).card=1)
      (other : (mask G C s).card=1) : (mask G Q r).card=(mask G Q s).card := by
    have rm : r∈R := hr.symm ▸ mem_insert_self _ _
    have sm : s∈R := hr.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    obtain ⟨k,km⟩ := card_pos.mp (show 0<(mask G C r).card by omega)
    obtain ⟨kr,kc⟩ := mem_inter.mp km
    have rk := (G.mem_neighborFinset _ _).mp kr
    have rsize := rv r rm; have ssize := rv s sm
    have kl := floor k; have split := cv k kc; have pair := bound rk
    have lim := card_le_card (show mask G R k⊆R from inter_subset_right)
    have all : mask G R k=R := eq_of_subset_of_card_le inter_subset_right (by omega)
    have sk := ((G.mem_neighborFinset _ _).mp (mem_inter.mp (show s∈mask G R k from all.symm ▸ sm)).1).symm
    have fill (v) (vk : G.Adj v k) (sz : (mask G B v).card=7) : mask G B v=B\mask G B k := by
      apply eq_of_subset_of_card_le
      · exact fun j h => mem_sdiff.mpr ⟨(mem_inter.mp h).2,fun m => Finset.disjoint_left.mp (mask_disjoint G tri B vk) h m⟩
      · rw [card_sdiff_of_subset (show mask G B k⊆B from inter_subset_right),bc,sz]; omega
    have eq := (fill r rk (by omega)).trans (fill s sk (by omega)).symm
    have restrict (v) : mask G Q v=mask G B v∩Q := by
      ext j; simp only [mask,mem_inter]; exact ⟨fun ⟨n,q⟩ => ⟨⟨n,qb q⟩,q⟩,fun ⟨⟨n,_⟩,q⟩ => ⟨n,q⟩⟩
    rw [restrict r,restrict s,eq]
  have twoCase (r s : V) (rs : r≠s) (hr : R={r,s}) (two : (mask G C r).card=2)
      (zero : (mask G C s).card=0) : False := by
    have rm : r∈R := hr.symm ▸ mem_insert_self _ _
    have rsum := rv r rm
    obtain ⟨j,k,jk,eq⟩ := card_eq_two.mp two
    have low (v) (vm : v∈mask G C r) : G.degree v≤7 := by
      obtain ⟨vr,vc⟩ := mem_inter.mp vm
      have vt := cv v vc
      have h := bound ((G.mem_neighborFinset _ _).mp vr)
      have c : mask G R v⊆{r} := by
        intro w hw
        rw [hr] at hw
        rcases mem_insert.mp (mem_inter.mp hw).2 with e|e
        · exact mem_singleton.mpr e
        · have ws := mem_singleton.mp e
          have vs : v∈mask G C s := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr
            ((G.mem_neighborFinset _ _).mp (ws ▸ (mem_inter.mp hw).1)).symm,vc⟩
          exact False.elim (notMem_empty _ (card_eq_zero.mp zero ▸ vs))
      have lim := card_le_card c; rw [card_singleton] at lim; omega
    have jm : j∈mask G C r := eq.symm ▸ mem_insert_self _ _
    have km : k∈mask G C r := eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    have sub : ({j,k} : Finset V)⊆C := eq ▸ inter_subset_right
    have res := sum_sdiff sub (f:=fun v => G.degree v)
    have lim := sum_le_sum (s:=C\{j,k}) (fun v _ => cap v)
    rw [sum_const,Nat.nsmul_eq_mul,card_sdiff_of_subset sub,cc,card_pair jk] at lim
    rw [sum_pair jk,cvol] at res
    have a := low _ jm; have b := low _ km; omega
  by_cases h : (mask G C a).card=1
  · have eq := oneCase a b ab form h (by omega); omega
  by_cases z : (mask G C a).card=0
  · exact twoCase b a ab.symm (form.trans (pair_comm _ _)) (by omega) z
  · exact twoCase a b ab form (by omega) (by omega)

private theorem partition_cut (tri : G.CliqueFree 3) (f : V → Fin 8)
    (link : ∀ v,(f v).val<4 → ∀ w,G.Adj v w ↔ coreLink (f v) (f w))
    (sizes : ∀ i,(part f i).card=(![2,2,1,1,6,5,3,2] : Fin 8 → ℕ) i)
    (ind : ∀ (i : Fin 8), 4 ≤ i.val → i.val ≤ 6 → ∀ x∈part f i,∀ y∈part f i,¬G.Adj x y)
    (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8) (floor : ∀ v,7≤G.degree v) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  let Q := part f 4
  let W := part f 5
  let C := part f 6
  let R := part f 7
  let B := Q∪W
  have dis : Disjoint Q W := Finset.disjoint_left.mpr fun v h j => by
    have a : f v=4 := (mem_filter.mp h).2; have b : f v=5 := (mem_filter.mp j).2; omega
  have bc : B.card=11 := by change (Q∪W).card=11; rw [card_union_of_disjoint dis,show Q.card=6 from sizes 4,show W.card=5 from sizes 5]
  have two : R.card=2 := sizes 7
  obtain ⟨r,s,rs,form⟩ := card_eq_two.mp two
  have rare : edges G f 7 7=0 ∨ (edges G f 7 7=2 ∧ edges G f 5 7≤5) := by
    have value (a b : V) : mask G {a,b} a=(if G.Adj a b then {b} else ∅) := by
      ext i; by_cases e : i=a
      · subst i; by_cases ab : G.Adj a b <;> simp_all [mask,ne_of_adj G]
      · by_cases g : i=b
        · subst i; by_cases ab : G.Adj a b <;> simp [mask,ab]
        · by_cases ab : G.Adj a b <;> simp [mask,g,ab]
    have inter : edges G f 7 7=(mask G {r,s} r).card+(mask G {s,r} s).card := by
      change (∑ v∈R,(mask G R v).card)=_
      rw [form,sum_pair rs,pair_comm s r]
    rw [value,value] at inter
    by_cases adj : G.Adj r s
    · refine Or.inr ⟨by simpa [adj,adj.symm] using inter,?_⟩
      have k := card_le_card (show mask G W r∪mask G W s⊆W from union_subset inter_subset_right inter_subset_right)
      rw [card_union_of_disjoint (mask_disjoint G tri W adj),show W.card=5 from sizes 5] at k
      change (∑ v∈W,(mask G R v).card)≤5
      rw [internal_sum G W R,form,sum_pair rs]; exact k
    · have no : ¬G.Adj s r := fun h => adj h.symm
      exact Or.inl (by simpa [adj,no] using inter)
  have isolated {i : Fin 8} (l : 4 ≤ i.val) (u : i.val ≤ 6) {v} (m : v∈part f i) :
      (mask G (part f i) v).card=0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun w h =>
        ind i l u v m w (mem_inter.mp h).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1))
  have diag (i : Fin 8) (l : 4 ≤ i.val) (u : i.val ≤ 6) : edges G f i i=0 :=
    sum_eq_zero fun _ h => isolated l u h
  obtain ⟨noR,qr,_,cr,cv,rv⟩ := forced_counts G f link sizes diag mass cap rare bad
  have degR (v) (hm : v∈R) : G.degree v=8 := by
    have k := sum_erase_add R (fun i => G.degree i) hm
    have u := sum_le_sum (s:=R.erase v) (fun i _ => cap i)
    rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem hm,two] at u
    change (∑ i∈R,G.degree i)=16 at rv; have hi := cap v; omega
  have zeroR (v) (hm : v∈R) : (mask G R v).card=0 := by
    have h := single_le_sum (f:=fun i => (mask G R i).card) (fun _ _ => Nat.zero_le _) hm
    change (∑ i∈R,(mask G R i).card)=0 at noR; omega
  have sumParts (v) : (∑ j,(mask G (part f j) v).card)=G.degree v := by
    have vol (j) : (mask G (part f j) v).card=∑ w∈part f j,arc G v w := by
      simp only [arc,sum_boole,Nat.cast_id]; congr 1; ext w; simp [mask,and_comm]
    simp_rw [vol]; exact (pieces f (arc G v)).trans (arc_sum G v)
  have corePoint (v) (i : Fin 8) (h : i.val<4) :
      (mask G (part f i) v).card=if coreLink i (f v) then (part f i).card else 0 := by
    have eq : mask G (part f i) v=(if coreLink i (f v) then part f i else ∅) := by
      ext w
      by_cases wi : w∈part f i
      · have m : f w=i := (mem_filter.mp wi).2
        have l := link w (m.symm ▸ h) v
        rw [m] at l
        by_cases yes : coreLink i (f v) <;> simp [mask,wi,G.adj_comm v w,l,yes]
      · by_cases yes : coreLink i (f v) <;> simp [mask,wi,yes]
    rw [eq]; split_ifs <;> rfl
  have split (v) : (mask G B v).card=(mask G Q v).card+(mask G W v).card := mask_add G v Q W dis
  apply no_last_profile G tri cap floor B Q C R subset_union_left bc (sizes 6) two cv
    ((internal_sum G C R).symm.trans cr) ((internal_sum G Q R).symm.trans qr)
  · intro v vr
    have k := sumParts v
    rw [eight,corePoint v 0 (by decide),corePoint v 1 (by decide),corePoint v 2 (by decide),corePoint v 3 (by decide),
      show f v=7 from (mem_filter.mp vr).2,if_neg (show ¬coreLink 0 7 by decide),if_neg (show ¬coreLink 1 7 by decide),
      if_neg (show ¬coreLink 2 7 by decide),if_neg (show ¬coreLink 3 7 by decide),degR v vr] at k
    change 0+0+0+0+(mask G Q v).card+(mask G W v).card+(mask G C v).card+(mask G R v).card=8 at k
    rw [split]; have h := zeroR v vr; omega
  · intro v vc
    have k := sumParts v
    rw [eight,corePoint v 0 (by decide),corePoint v 1 (by decide),corePoint v 2 (by decide),corePoint v 3 (by decide),
      show f v=6 from (mem_filter.mp vc).2,if_neg (show ¬coreLink 0 6 by decide),if_neg (show ¬coreLink 1 6 by decide),
      if_neg (show ¬coreLink 2 6 by decide),if_pos (show coreLink 3 6 by decide),sizes 3] at k
    change 0+0+0+1+(mask G Q v).card+(mask G W v).card+(mask G C v).card+(mask G R v).card=G.degree v at k
    have z : (mask G C v).card=0 := isolated (i:=6) (by decide) (by decide) vc
    rw [split]; omega


/-- The two attachment neighbours and two alternate common neighbours
force a cut with at most seventeen monochromatic edges when the
attachment neighbours have the same neighbourhood. -/
theorem double_attachment_general_cut_85 (tri : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8) (floor : ∀ v,7≤G.degree v)
    (x z : V) (dx : G.degree x=8) (dz : G.degree z=7) (za : z∉G.neighborFinset x)
    (P : Finset V) (common : G.neighborFinset z∩G.neighborFinset x=P) (two : P.card=2)
    (low : ∀ p∈P,G.degree p=7)
    (same : ∀ a∈P,∀ b∈P,G.neighborFinset a=G.neighborFinset b)
    (many : 2≤(univ.filter fun y => G.neighborFinset y=insert z (G.neighborFinset x\P)).card) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  let N (v : V) := G.neighborFinset v
  let A := N x
  let Z := N z
  let Q := A\P
  have inA : P⊆A := common ▸ inter_subset_right
  have inZ : P⊆Z := common ▸ inter_subset_left
  have sizeA : A.card=8 := (G.card_neighborFinset_eq_degree x).trans dx
  have sizeZ : Z.card=7 := (G.card_neighborFinset_eq_degree z).trans dz
  have six : Q.card=6 := by change (A\P).card=6; rw [card_sdiff_of_subset inA,sizeA,two]
  have symm {a b : V} (h : a∈N b) : b∈N a := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp h).symm
  have loop (i) : i∉N i := fun h => G.loopless.irrefl _ ((G.mem_neighborFinset _ _).mp h)
  obtain ⟨p,pm⟩ := card_pos.mp (show 0<P.card by omega)
  obtain ⟨Y,ys,sy⟩ := exists_subset_card_eq many
  have ny {v} (vy : v∈Y) : N v=insert z Q := (mem_filter.mp (ys vy)).2
  have yz {v} (vy : v∈Y) : v∈Z := symm ((ny vy).symm ▸ mem_insert_self z Q)
  have out {v} (vy : v∈Y) : v∉A := by
    intro va
    obtain ⟨q,hq⟩ := card_pos.mp (show 0<Q.card by omega)
    have adj : q∈N v := (ny vy).symm ▸ mem_insert_of_mem hq
    exact neighbor_independent G tri x v q va (mem_sdiff.mp hq).1 ((G.mem_neighborFinset _ _).mp adj)
  have pd : Disjoint P Y := Finset.disjoint_left.mpr fun _ hp hy => out hy (inA hp)
  let W := N p
  have noA {v} (vw : v∈W) : v∉A := fun va =>
    neighbor_independent G tri x p v (inA pm) va ((G.mem_neighborFinset _ _).mp vw)
  have noZ {v} (vw : v∈W) : v∉Z := fun vz =>
    neighbor_independent G tri z p v (inZ pm) vz ((G.mem_neighborFinset _ _).mp vw)
  have xz : x≠z := by intro e; have h := e ▸ dz; omega
  have xa : x∉A := loop x
  have xzz : x∉Z := fun m => za (symm m)
  have zz : z∉Z := loop z
  have xp : x∉P := fun m => xa (inA m)
  have zp : z∉P := fun m => za (inA m)
  have xy : x∉Y := fun m => xzz (yz m)
  have zy : z∉Y := fun m => zz (yz m)
  have xw : x∈W := symm (inA pm)
  have zw : z∈W := symm (inZ pm)
  let f (v : V) : Fin 8 := if v=x then 2 else if v=z then 3 else if v∈P then 0 else if v∈Y then 1
    else if v∈A then 4 else if v∈W then 5 else if v∈Z then 6 else 7
  change z∉A at za
  have flags (v) :
      (f v=0 ↔ v∈P) ∧ (f v=1 ↔ v∈Y) ∧ (f v=2 ↔ v=x) ∧ (f v=3 ↔ v=z) ∧
      (v∈A ↔ f v=0 ∨ f v=4) ∧ (v∈Z ↔ f v=0 ∨ f v=1 ∨ f v=6) ∧
      (v∈W ↔ f v=2 ∨ f v=3 ∨ f v=5) := by
    by_cases vx : v=x
    · subst v; simp (config := {decide := true}) [f,xp,xy,xz,xa,xzz,xw]
    by_cases vz : v=z
    · subst v; simp (config := {decide := true}) [f,xz.symm,zp,zy,za,zz,zw]
    by_cases vp : v∈P
    · have h : v∉Y := fun vy => Finset.disjoint_left.mp pd vp vy
      have w : v∉W := fun m => noA m (inA vp)
      simp (config := {decide := true}) [f,vx,vz,vp,h,inA vp,inZ vp,w]
    by_cases vy : v∈Y
    · have w : v∉W := fun m => noZ m (yz vy)
      simp (config := {decide := true}) [f,vx,vz,vp,vy,out vy,yz vy,w]
    by_cases va : v∈A
    · have vZ : v∉Z := fun m => vp (common ▸ mem_inter.mpr ⟨m,va⟩)
      have vw : v∉W := fun m => noA m va
      simp (config := {decide := true}) [f,vx,vz,vp,vy,va,vw,vZ]
    by_cases vw : v∈W
    · simp (config := {decide := true}) [f,vx,vz,vp,vy,va,vw,noZ vw]
    by_cases vz' : v∈Z <;> simp (config := {decide := true}) [f,vx,vz,vp,vy,va,vw,vz']
  have memPart (v i) : v∈part f i ↔ f v=i := by simp [part]
  have px : part f 0=P := by ext v; exact (memPart _ _).trans (flags v).1
  have py : part f 1=Y := by ext v; exact (memPart _ _).trans (flags v).2.1
  have bx : part f 2={x} := by ext v; rw [memPart,mem_singleton]; exact (flags v).2.2.1
  have bz : part f 3={z} := by ext v; rw [memPart,mem_singleton]; exact (flags v).2.2.2.1
  have bq : part f 4=Q := by
    ext v; obtain ⟨v0,_,_,_,vA,_,_⟩ := flags v
    change v∈part f 4 ↔ v∈A\P
    rw [memPart,mem_sdiff,vA,←v0]; omega
  have bw : part f 5=W\{x,z} := by
    ext v; obtain ⟨_,_,v2,v3,_,_,vW⟩ := flags v
    rw [memPart,mem_sdiff,vW,mem_insert,mem_singleton,←v2,←v3]; omega
  have bZ : part f 6=Z\(P∪Y) := by
    ext v; obtain ⟨v0,v1,_,_,_,vZ,_⟩ := flags v
    rw [memPart,mem_sdiff,vZ,mem_union,←v0,←v1]; omega
  have n0 : (part f 0).card=2 := px ▸ two
  have n1 : (part f 1).card=2 := py ▸ sy
  have n2 : (part f 2).card=1 := bx ▸ card_singleton x
  have n3 : (part f 3).card=1 := bz ▸ card_singleton z
  have n4 : (part f 4).card=6 := bq ▸ six
  have n5 : (part f 5).card=5 := by
    rw [bw,card_sdiff_of_subset (insert_subset xw (singleton_subset_iff.mpr zw)),card_pair xz,
      show W.card=7 from (G.card_neighborFinset_eq_degree p).trans (low p pm)]
  have n6 : (part f 6).card=3 := by
    rw [bZ,card_sdiff_of_subset (union_subset inZ (fun _ h => yz h)),card_union_of_disjoint pd,sizeZ,two,sy]
  have n7 : (part f 7).card=2 := by
    have count := pieces f (fun _ => 1)
    simp only [sum_const,Nat.nsmul_eq_mul,mul_one,card_univ,order,eight,n0,n1,n2,n3,n4,n5,n6] at count
    omega
  have sizes (i : Fin 8) : (part f i).card=(![2,2,1,1,6,5,3,2] : Fin 8 → ℕ) i := by
    fin_cases i <;> assumption
  have link (v) (h : (f v).val<4) (w) : G.Adj v w ↔ coreLink (f v) (f w) := by
    obtain ⟨vp,vy,vx,vz,_,_,_⟩ := flags v
    obtain ⟨wp,wy,wx,wz,wa,wZ,wW⟩ := flags w
    have cs : f v=0 ∨ f v=1 ∨ f v=2 ∨ f v=3 := by omega
    rw [← G.mem_neighborFinset]
    change w∈N v ↔ _
    rcases cs with e|e|e|e
    · have n : N v=W := same v (vp.mp e) p pm
      rw [n,e]; exact wW
    · rw [ny (vy.mp e),e,mem_insert]
      change (w=z ∨ w∈A\P) ↔ (f w=3 ∨ f w=4)
      rw [←wz,mem_sdiff,wa,←wp]; omega
    · have m := vx.mp e; rw [e,m]; exact wa
    · have m := vz.mp e; rw [e,m]; exact wZ
  have indep (i : Fin 8) (l : 4 ≤ i.val) (u : i.val ≤ 6) (a) (am : a∈part f i) (b) (bm : b∈part f i) : ¬G.Adj a b := by
    have cs : i=4 ∨ i=5 ∨ i=6 := by omega
    rcases cs with eq|eq|eq
    · subst i; rw [bq] at am bm
      exact neighbor_independent G tri x a b (mem_sdiff.mp am).1 (mem_sdiff.mp bm).1
    · subst i; rw [bw] at am bm
      exact neighbor_independent G tri p a b (mem_sdiff.mp am).1 (mem_sdiff.mp bm).1
    · subst i; rw [bZ] at am bm
      exact neighbor_independent G tri z a b (mem_sdiff.mp am).1 (mem_sdiff.mp bm).1
  exact partition_cut G tri f link sizes indep mass cap floor

set_option linter.unusedVariables false in
/-- The specialization with six full neighbours at the root. -/
theorem double_attachment_cut_85 (tri : G.CliqueFree 3) (order : Fintype.card V=22)
    (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8) (floor : ∀ v,7≤G.degree v)
    (x z : V) (dx : G.degree x=8) (dz : G.degree z=7) (za : z∉G.neighborFinset x)
    (P : Finset V) (common : G.neighborFinset z∩G.neighborFinset x=P) (two : P.card=2)
    (low : ∀ p∈P,G.degree p=7) (full : ∀ q∈G.neighborFinset x\P,G.degree q=8)
    (same : ∀ a∈P,∀ b∈P,G.neighborFinset a=G.neighborFinset b)
    (many : 2≤(univ.filter fun y => G.neighborFinset y=insert z (G.neighborFinset x\P)).card) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  exact double_attachment_general_cut_85 G tri order mass cap floor x z dx dz za P common two low same many


/-- The entire two-low, six-high neighbourhood case at a singleton
degree-eight root admits a seventeen-deletion cut at 85 edges. -/
theorem two_seven_cut_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (floor : ∀ v,7≤G.degree v) (x : V) (dx : G.degree x=8)
    (unique : ∀ v,G.neighborFinset v=G.neighborFinset x → v=x)
    (P : Finset V) (inside : P⊆G.neighborFinset x) (two : P.card=2)
    (low : ∀ l∈P,G.degree l=7) (full : ∀ j∈G.neighborFinset x\P,G.degree j=8) :
    ∃ c : V → Bool,lossOn G univ c≤34 := by
  classical
  by_contra bad
  obtain ⟨z,za,dz,common,same,many,_⟩ :=
    Residual85.forced_double_attachment_85 G sat order mass cap floor x dx unique P inside two low full bad
  exact bad (double_attachment_cut_85 G sat.prop order mass cap floor x z dx dz za P common two low full same many)

/-- Every degree-eight vertex with a unique neighbourhood in a
minimum-seven obstruction has at least three degree-seven neighbours. -/
theorem singleton_three_seven_85 (sat : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ v,G.degree v≤8)
    (floor : ∀ v,7≤G.degree v) (x : V) (dx : G.degree x=8)
    (unique : ∀ v,G.neighborFinset v=G.neighborFinset x → v=x)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) :
    3≤((G.neighborFinset x).filter fun y => G.degree y=7).card := by
  classical
  let P := (G.neighborFinset x).filter fun y => G.degree y=7
  change 3≤P.card
  have bound := Paired85.singleton_seven_neighbors_85 G sat order mass cap floor x dx unique bad
  change 2≤P.card at bound
  by_contra h
  have two : P.card=2 := by omega
  apply bad (two_seven_cut_85 G sat order mass cap floor x dx unique P (filter_subset _ _) two
    (fun _ m => (mem_filter.mp m).2) ?_)
  intro j jm
  have ne : G.degree j≠7 := fun e => (mem_sdiff.mp jm).2 (mem_filter.mpr ⟨(mem_sdiff.mp jm).1,e⟩)
  have a := cap j; have b := floor j; omega

#print axioms double_attachment_general_cut_85
#print axioms double_attachment_cut_85
#print axioms two_seven_cut_85
#print axioms singleton_three_seven_85
end Erdos23AdjacentNine.Double85
