import ElevenLayout14
open Finset
namespace Erdos23AdjacentNine.FarFourWords14
open SingleTripleFrame14 (Lab)
abbrev D := ElevenCatalogue14.D
def A : Finset Lab := {0,1}
def F : Finset Lab := {2,3,4,5}
abbrev Cross := Fin 16
abbrev Inner := Fin 64
def bit {n : ℕ} (x : Fin n) (i : ℕ) := x.val.testBit i
def pop4 (x : Cross) := (bit x 0).toNat+(bit x 1).toNat+(bit x 2).toNat+(bit x 3).toNat
def pop6 (x : Inner) := (bit x 0).toNat+(bit x 1).toNat+(bit x 2).toNat+(bit x 3).toNat+(bit x 4).toNat+(bit x 5).toNat
def edge (x y : Cross) (w : Inner) : Lab → Lab → Bool := ![
  ![false,false,bit x 0,bit x 1,bit x 2,bit x 3,true],
  ![false,false,bit y 0,bit y 1,bit y 2,bit y 3,true],
  ![bit x 0,bit y 0,false,bit w 0,bit w 1,bit w 2,false],
  ![bit x 1,bit y 1,bit w 0,false,bit w 3,bit w 4,false],
  ![bit x 2,bit y 2,bit w 1,bit w 3,false,bit w 5,false],
  ![bit x 3,bit y 3,bit w 2,bit w 4,bit w 5,false,false],
  ![true,true,false,false,false,false,false]]
def volume (x y : Cross) (w : Inner) := ∑ i∈D,(D.filter fun j => edge x y w i j=true).card
theorem volume_eq (x y : Cross) (w : Inner) : volume x y w=2*(pop4 x+pop4 y+pop6 w) := by
  have indicator (b : Bool) : b.toNat=(if b then 1 else 0 : ℕ) := by cases b <;> rfl
  have rows (i : Lab) : (Finset.filter (fun j => edge x y w i j=true) D).card=
      ∑ j∈D,(edge x y w i j).toNat := by
    simp only [indicator]
    rw [sum_boole,Nat.cast_id]
  unfold volume
  rw [sum_congr rfl (fun i _ => rows i)]
  have sumD (t : Lab → ℕ) : (∑ i∈D,t i)=t 0+(t 1+(t 2+(t 3+(t 4+t 5)))) := by
    simp [D,ElevenCatalogue14.D]
  simp only [sumD,pop4,pop6]
  change
    (0+(0+((bit x 0).toNat+((bit x 1).toNat+((bit x 2).toNat+(bit x 3).toNat)))))+(
    (0+(0+((bit y 0).toNat+((bit y 1).toNat+((bit y 2).toNat+(bit y 3).toNat)))))+(
    ((bit x 0).toNat+((bit y 0).toNat+(0+((bit w 0).toNat+((bit w 1).toNat+(bit w 2).toNat)))))+(
    ((bit x 1).toNat+((bit y 1).toNat+((bit w 0).toNat+(0+((bit w 3).toNat+(bit w 4).toNat)))))+(
    ((bit x 2).toNat+((bit y 2).toNat+((bit w 1).toNat+((bit w 3).toNat+(0+(bit w 5).toNat)))))+(
    ((bit x 3).toNat+((bit y 3).toNat+((bit w 2).toNat+((bit w 4).toNat+((bit w 5).toNat+0)))))))))) = _
  omega
#print axioms volume_eq
end Erdos23AdjacentNine.FarFourWords14
