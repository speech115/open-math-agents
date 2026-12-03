import EightPairBudget14
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.PairFrame14
open RepeatedLayout15 (repeated)
open private N S from Deficit85
open private mask Independent from AdjacentNine
open private full_repeat from FiveTripleClasses15
open private same_adj from FourCycleExcluded15
abbrev Lab := Fin 8
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

structure Frame (f : Lab ↪ V) where
  idx : V → Lab
  row : ∀ x∈repeated G,N G x=N G (f (idx x))
  count : ∀ i,((repeated G).filter fun x => idx x=i).card=2
  near : ∀ i,f i∈repeated G
  section_eq : ∀ i,idx (f i)=i
  full : ∀ x∈repeated G,G.degree x=8

theorem exists_frame {p : V} (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (N G)).card=14) (dp : G.degree p=5) (eight : ((repeated G).image (N G)).card=8) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    (R : Finset V) (cover : R.image (N G)=(repeated G).image (N G)) (inj : Set.InjOn (N G) (↑R))
    (f : Lab ↪ V) (image : univ.map f=R) : Nonempty (Frame G f) := by
  classical
  let P := repeated G
  have many : 14≤(univ.image (N G)).card := by omega
  obtain ⟨_,h⟩ := FifteenCut85.fourteen_only G sat order mass cap many dp bad
  have zero : (TripleProfileFrontier85.tripleTypes G).card=0 := by omega
  have sizes := (SmallerProfiles85.remaining_profiles_85 G sat order mass cap many p dp bad).1
  have pairs (Y) (hy : Y∈P.image (N G)) : (P.filter fun v => N G v=Y).card=2 := by
    apply (sizes Y hy).resolve_right; intro t
    exact notMem_empty Y (card_eq_zero.mp zero ▸ (mem_filter.mpr ⟨hy,t⟩ : Y∈TripleProfileFrontier85.tripleTypes G))
  have fr (i) : f i∈R := image ▸ mem_map_of_mem f (mem_univ i)
  have near (i) : f i∈P := by
    obtain ⟨z,zp,eq⟩ := mem_image.mp (cover ▸ mem_image_of_mem (N G) (fr i) : N G (f i)∈P.image (N G))
    apply mem_compl.mpr; intro sx
    exact (mem_compl.mp zp) (((mem_filter.mp sx).2 z eq).symm ▸ sx)
  have found (x) (hx : x∈P) : ∃ i,N G x=N G (f i) := by
    obtain ⟨z,zr,eq⟩ := mem_image.mp (cover ▸ mem_image_of_mem (N G) hx : N G x∈R.image (N G))
    obtain ⟨i,_,rfl⟩ := mem_map.mp (image.symm ▸ zr)
    exact ⟨i,eq.symm⟩
  let idx (x) := if hx : x∈P then (found x hx).choose else 0
  have row (x) (hx : x∈P) : N G x=N G (f (idx x)) := by
    simpa only [idx,dif_pos hx] using (found x hx).choose_spec
  have fi : Function.Injective (fun i => N G (f i)) := fun i j eq => f.injective (inj (fr i) (fr j) eq)
  refine ⟨⟨idx,row,?_,near,fun i => fi (row _ (near i)).symm,full_repeat G sat order mass cap many p dp bad⟩⟩
  intro i
  have eq : P.filter (fun x => idx x=i)=P.filter (fun x => N G x=N G (f i)) := by
    ext x; simp only [mem_filter]
    exact ⟨fun ⟨hx,h⟩ => ⟨hx,(row x hx).trans (congrArg (fun j => N G (f j)) h)⟩,
      fun ⟨hx,h⟩ => ⟨hx,fi ((row x hx).symm.trans h)⟩⟩
  exact (congrArg card eq).trans (pairs _ (mem_image_of_mem _ (near i)))

variable {f : Lab ↪ V} (M : Frame G f)
noncomputable def block (q : Finset Lab) := (repeated G).filter fun x => M.idx x∈q

theorem block_size (q : Finset Lab) : (block G M q).card=2*q.card := by
  classical
  let a (i : Lab) : ℕ := if i∈q then 1 else 0
  have h := sum_fiberwise (repeated G) M.idx (fun x => a (M.idx x))
  have cell (i : Lab) : (∑ x∈(repeated G).filter (fun x => M.idx x=i),a (M.idx x))=2*a i := by
    rw [sum_congr rfl (fun x xm => congrArg a (mem_filter.mp xm).2),sum_const,Nat.nsmul_eq_mul,M.count]
  rw [sum_congr rfl (fun i _ => cell i),←mul_sum] at h
  simpa only [a,sum_boole,Nat.cast_id,filter_mem_eq_inter,univ_inter,block] using h.symm

theorem mask_size (q : Finset Lab) (x : V) :
    (mask G (block G M q) x).card=2*(q.filter fun j => G.Adj x (f j)).card := by
  classical
  rw [←block_size G M]
  congr 1; ext y
  simp only [block,mask,mem_inter,G.mem_neighborFinset,mem_filter]
  constructor
  · rintro ⟨e,h,m⟩; exact ⟨h,m,(same_adj G rfl (M.row y h)).mp e⟩
  · rintro ⟨h,m,e⟩; exact ⟨(same_adj G rfl (M.row y h)).mpr e,h,m⟩

/-- Every independent quartet of pair representatives has a common
representative neighbour; every other representative meets at least two. -/
theorem four {f : Lab ↪ V} (M : Frame G f) (tri : G.CliqueFree 3)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (bad : ¬∃ c : V → Bool,lossOn G univ c≤34) (q : Finset Lab) (qc : q.card=4)
    (ii : ∀ i∈q,∀ j∈q,¬G.Adj (f i) (f j)) :
    (∃ k,∀ i∈q,G.Adj (f k) (f i)) ∧ (∀ i∉q,2≤(q.filter fun j => G.Adj (f i) (f j)).card) := by
  classical
  let A := block G M q
  have ac : A.card=8 := by rw [show A=block G M q from rfl,block_size,qc]
  have ia : Independent G A := by
    intro x hx y hy e
    obtain ⟨xp,xi⟩ := mem_filter.mp hx
    obtain ⟨yp,yi⟩ := mem_filter.mp hy
    exact ii _ xi _ yi ((same_adj G (M.row x xp) (M.row y yp)).mp e)
  have full (x) (m : x∈A) := M.full x (mem_filter.mp m).1
  obtain ⟨⟨y,yp,row⟩,hit⟩ := FullQuartet15.eight_full G tri order mass cap bad A ac ia full
  constructor
  · refine ⟨M.idx y,fun i im => ?_⟩
    apply (same_adj G (M.row y yp) rfl).mp
    apply (G.mem_neighborFinset _ _).mp; rw [show G.neighborFinset y=A from row]
    exact mem_filter.mpr ⟨M.near i,by simpa only [M.section_eq] using im⟩
  · intro i im
    have xa : f i∉A := fun m => im (M.section_eq i ▸ (mem_filter.mp m).2)
    have n := hit _ xa (M.full _ (M.near i))
    rw [show A=block G M q from rfl,mask_size] at n
    omega

#print axioms exists_frame
#print axioms mask_size
#print axioms four
end Erdos23AdjacentNine.PairFrame14
