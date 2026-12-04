import NinePairsOnly15
open Finset SimpleGraph
open scoped Classical
namespace Erdos23AdjacentNine.PairFrame15
open RepeatedLayout15 (repeated)
open private N S from Deficit85
open private mask from AdjacentNine
open private full_repeat from FiveTripleClasses15
open private same_adj from FourCycleExcluded15
abbrev Lab := Fin 7
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The complement of the residual set consists of seven full-degree
pairs. A residual vertex may have the same open neighbourhood as a pair. -/
structure FrameOn (f : Lab ↪ V) (B : Finset V) where
  idx : V → Lab
  row : ∀ x∈Bᶜ,N G x=N G (f (idx x))
  count : ∀ i,((Bᶜ).filter fun x => idx x=i).card=2
  near : ∀ i,f i∈Bᶜ
  section_eq : ∀ i,idx (f i)=i
  full : ∀ x∈Bᶜ,G.degree x=8

structure Frame (f : Lab ↪ V) where
  idx : V → Lab
  row : ∀ x∈repeated G,N G x=N G (f (idx x))
  count : ∀ i,((repeated G).filter fun x => idx x=i).card=2
  near : ∀ i,f i∈repeated G
  section_eq : ∀ i,idx (f i)=i
  full : ∀ x∈repeated G,G.degree x=8

def Frame.onPairs {f : Lab ↪ V} (M : Frame G f) : FrameOn G f (S G) :=
  ⟨M.idx,M.row,M.count,M.near,M.section_eq,M.full⟩

theorem frame_on (B R : Finset V) (sub : R⊆Bᶜ)
    (cover : R.image (N G)=Bᶜ.image (N G)) (inj : Set.InjOn (N G) (↑R))
    (pairs : ∀ Y∈Bᶜ.image (N G),(Bᶜ.filter fun x => N G x=Y).card=2)
    (full : ∀ x∈Bᶜ,G.degree x=8) (f : Lab ↪ V) (image : univ.map f=R) : Nonempty (FrameOn G f B) := by
  classical
  let P := Bᶜ
  have fr (i) : f i∈R := image ▸ mem_map_of_mem f (mem_univ i)
  have near (i) : f i∈P := sub (fr i)
  have found (x) (hx : x∈P) : ∃ i,N G x=N G (f i) := by
    obtain ⟨z,zr,eq⟩ := mem_image.mp (cover ▸ mem_image_of_mem (N G) hx : N G x∈R.image (N G))
    obtain ⟨i,_,rfl⟩ := mem_map.mp (image.symm ▸ zr)
    exact ⟨i,eq.symm⟩
  let idx (x) := if hx : x∈P then (found x hx).choose else 0
  have row (x) (hx : x∈P) : N G x=N G (f (idx x)) := by
    simpa only [idx,dif_pos hx] using (found x hx).choose_spec
  have fi : Function.Injective (fun i => N G (f i)) := fun i j eq => f.injective (inj (fr i) (fr j) eq)
  refine ⟨⟨idx,row,?_,near,fun i => fi (row _ (near i)).symm,full⟩⟩
  intro i
  have eq : P.filter (fun x => idx x=i)=P.filter (fun x => N G x=N G (f i)) := by
    ext x; simp only [mem_filter]
    exact ⟨fun ⟨hx,h⟩ => ⟨hx,(row x hx).trans (congrArg (fun j => N G (f j)) h)⟩,
      fun ⟨hx,h⟩ => ⟨hx,fi ((row x hx).symm.trans h)⟩⟩
  exact (congrArg card eq).trans (pairs _ (mem_image_of_mem _ (near i)))

theorem exists_frame {p : V} (sat : Maximal (fun H : SimpleGraph V => H.CliqueFree 3) G)
    (order : Fintype.card V=22) (mass : G.edgeFinset.card=85) (cap : ∀ x,G.degree x≤8)
    (types : (univ.image (N G)).card=15) (dp : G.degree p=5) (bad : ¬∃ c : V → Bool,lossOn G univ c≤34)
    (R : Finset V) (cover : R.image (N G)=(repeated G).image (N G)) (inj : Set.InjOn (N G) (↑R))
    (f : Lab ↪ V) (image : univ.map f=R) : Nonempty (Frame G f) := by
  classical
  let P := repeated G
  have many : 14≤(univ.image (N G)).card := by omega
  obtain ⟨_,zero⟩ := SixRepeatedCut15.seven_doubletons G sat order mass cap types dp bad
  have sizes := (SmallerProfiles85.remaining_profiles_85 G sat order mass cap many p dp bad).1
  have pairs (Y) (hy : Y∈P.image (N G)) : (P.filter fun v => N G v=Y).card=2 := by
    apply (sizes Y hy).resolve_right; intro t
    exact notMem_empty Y (card_eq_zero.mp zero ▸ (mem_filter.mpr ⟨hy,t⟩ : Y∈TripleProfileFrontier85.tripleTypes G))
  have fr (i) : f i∈R := image ▸ mem_map_of_mem f (mem_univ i)
  have near (i) : f i∈P := by
    obtain ⟨z,zp,eq⟩ := mem_image.mp (cover ▸ mem_image_of_mem (N G) (fr i) : N G (f i)∈P.image (N G))
    apply mem_compl.mpr; intro sx
    exact (mem_compl.mp zp) (((mem_filter.mp sx).2 z eq).symm ▸ sx)
  have sub : R⊆P := by
    intro x xr
    obtain ⟨i,_,rfl⟩ := mem_map.mp (image.symm ▸ xr)
    exact near i
  obtain ⟨M⟩ := frame_on G (S G) R sub cover inj pairs (full_repeat G sat order mass cap many p dp bad) f image
  exact ⟨⟨M.idx,M.row,M.count,M.near,M.section_eq,M.full⟩⟩

variable {f : Lab ↪ V} {B : Finset V} (M : FrameOn G f B)
noncomputable def onBlock (q : Finset Lab) := (Bᶜ).filter fun x => M.idx x∈q

theorem on_block_size (q : Finset Lab) : (onBlock G M q).card=2*q.card := by
  classical
  let a (i : Lab) : ℕ := if i∈q then 1 else 0
  have h := sum_fiberwise (Bᶜ) M.idx (fun x => a (M.idx x))
  have cell (i : Lab) : (∑ x∈(Bᶜ).filter (fun x => M.idx x=i),a (M.idx x))=2*a i := by
    rw [sum_congr rfl (fun x xm => congrArg a (mem_filter.mp xm).2),sum_const,Nat.nsmul_eq_mul,M.count]
  rw [sum_congr rfl (fun i _ => cell i),←mul_sum] at h
  simpa only [a,sum_boole,Nat.cast_id,filter_mem_eq_inter,univ_inter,onBlock] using h.symm

theorem on_mask_size (q : Finset Lab) (x : V) :
    (mask G (onBlock G M q) x).card=2*(q.filter fun j => G.Adj x (f j)).card := by
  classical
  rw [←on_block_size G M]
  congr 1; ext y
  simp only [onBlock,mask,mem_inter,G.mem_neighborFinset,mem_filter]
  constructor
  · rintro ⟨e,h,m⟩; exact ⟨h,m,(same_adj G rfl (M.row y h)).mp e⟩
  · rintro ⟨h,m,e⟩; exact ⟨(same_adj G rfl (M.row y h)).mpr e,h,m⟩

variable {f : Lab ↪ V} (M : Frame G f)
noncomputable def block (q : Finset Lab) := (repeated G).filter fun x => M.idx x∈q

theorem block_size (q : Finset Lab) : (block G M q).card=2*q.card := on_block_size G (M.onPairs G) q

theorem mask_size (q : Finset Lab) (x : V) :
    (mask G (block G M q) x).card=2*(q.filter fun j => G.Adj x (f j)).card := on_mask_size G (M.onPairs G) q x

#print axioms frame_on
#print axioms exists_frame
#print axioms mask_size
end Erdos23AdjacentNine.PairFrame15
