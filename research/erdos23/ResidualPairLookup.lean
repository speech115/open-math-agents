import ResidualIsolatedData
namespace Erdos23DegreeTwo
open Erdos23Isolated Erdos23Puncture21
private def cores : Array (Fin 418) := #[21,22,40,49,62,67,74,90,91,95,96,98,104,105,111,112,113,116,172,173,206,228,285,312,313,386,387,394,399]
def core (r : Fin 29) := cores[r.val]?.getD 0
private def indices : Array (Fin 29) := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,5,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,8,0,0,0,9,10,0,11,0,0,0,0,0,12,13,0,0,0,0,0,14,15,16,0,0,17,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,18,19,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,20,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,21,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,22,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,23,24,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,25,26,0,0,0,0,0,0,27,0,0,0,0,28,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def index (t : Fin 418) := indices[t.val]?.getD 0

private def lookupOK (i : Nat) :=
  let t := Fin.ofNat 418 i
  decide (15 < budget t → core (index t) = t)
private def lookupBlock (b : Nat) := run (fun i => lookupOK (4*b+i)) 4
private theorem lookup0 : lookupBlock 0 = true := by decide +kernel
private theorem lookup1 : lookupBlock 1 = true := by decide +kernel
private theorem lookup2 : lookupBlock 2 = true := by decide +kernel
private theorem lookup3 : lookupBlock 3 = true := by decide +kernel
private theorem lookup4 : lookupBlock 4 = true := by decide +kernel
private theorem lookup5 : lookupBlock 5 = true := by decide +kernel
private theorem lookup6 : lookupBlock 6 = true := by decide +kernel
private theorem lookup7 : lookupBlock 7 = true := by decide +kernel
private theorem lookup8 : lookupBlock 8 = true := by decide +kernel
private theorem lookup9 : lookupBlock 9 = true := by decide +kernel
private theorem lookup10 : lookupBlock 10 = true := by decide +kernel
private theorem lookup11 : lookupBlock 11 = true := by decide +kernel
private theorem lookup12 : lookupBlock 12 = true := by decide +kernel
private theorem lookup13 : lookupBlock 13 = true := by decide +kernel
private theorem lookup14 : lookupBlock 14 = true := by decide +kernel
private theorem lookup15 : lookupBlock 15 = true := by decide +kernel
private theorem lookup16 : lookupBlock 16 = true := by decide +kernel
private theorem lookup17 : lookupBlock 17 = true := by decide +kernel
private theorem lookup18 : lookupBlock 18 = true := by decide +kernel
private theorem lookup19 : lookupBlock 19 = true := by decide +kernel
private theorem lookup20 : lookupBlock 20 = true := by decide +kernel
private theorem lookup21 : lookupBlock 21 = true := by decide +kernel
private theorem lookup22 : lookupBlock 22 = true := by decide +kernel
private theorem lookup23 : lookupBlock 23 = true := by decide +kernel
private theorem lookup24 : lookupBlock 24 = true := by decide +kernel
private theorem lookup25 : lookupBlock 25 = true := by decide +kernel
private theorem lookup26 : lookupBlock 26 = true := by decide +kernel
private theorem lookup27 : lookupBlock 27 = true := by decide +kernel
private theorem lookup28 : lookupBlock 28 = true := by decide +kernel
private theorem lookup29 : lookupBlock 29 = true := by decide +kernel
private theorem lookup30 : lookupBlock 30 = true := by decide +kernel
private theorem lookup31 : lookupBlock 31 = true := by decide +kernel
private theorem lookup32 : lookupBlock 32 = true := by decide +kernel
private theorem lookup33 : lookupBlock 33 = true := by decide +kernel
private theorem lookup34 : lookupBlock 34 = true := by decide +kernel
private theorem lookup35 : lookupBlock 35 = true := by decide +kernel
private theorem lookup36 : lookupBlock 36 = true := by decide +kernel
private theorem lookup37 : lookupBlock 37 = true := by decide +kernel
private theorem lookup38 : lookupBlock 38 = true := by decide +kernel
private theorem lookup39 : lookupBlock 39 = true := by decide +kernel
private theorem lookup40 : lookupBlock 40 = true := by decide +kernel
private theorem lookup41 : lookupBlock 41 = true := by decide +kernel
private theorem lookup42 : lookupBlock 42 = true := by decide +kernel
private theorem lookup43 : lookupBlock 43 = true := by decide +kernel
private theorem lookup44 : lookupBlock 44 = true := by decide +kernel
private theorem lookup45 : lookupBlock 45 = true := by decide +kernel
private theorem lookup46 : lookupBlock 46 = true := by decide +kernel
private theorem lookup47 : lookupBlock 47 = true := by decide +kernel
private theorem lookup48 : lookupBlock 48 = true := by decide +kernel
private theorem lookup49 : lookupBlock 49 = true := by decide +kernel
private theorem lookup50 : lookupBlock 50 = true := by decide +kernel
private theorem lookup51 : lookupBlock 51 = true := by decide +kernel
private theorem lookup52 : lookupBlock 52 = true := by decide +kernel
private theorem lookup53 : lookupBlock 53 = true := by decide +kernel
private theorem lookup54 : lookupBlock 54 = true := by decide +kernel
private theorem lookup55 : lookupBlock 55 = true := by decide +kernel
private theorem lookup56 : lookupBlock 56 = true := by decide +kernel
private theorem lookup57 : lookupBlock 57 = true := by decide +kernel
private theorem lookup58 : lookupBlock 58 = true := by decide +kernel
private theorem lookup59 : lookupBlock 59 = true := by decide +kernel
private theorem lookup60 : lookupBlock 60 = true := by decide +kernel
private theorem lookup61 : lookupBlock 61 = true := by decide +kernel
private theorem lookup62 : lookupBlock 62 = true := by decide +kernel
private theorem lookup63 : lookupBlock 63 = true := by decide +kernel
private theorem lookup64 : lookupBlock 64 = true := by decide +kernel
private theorem lookup65 : lookupBlock 65 = true := by decide +kernel
private theorem lookup66 : lookupBlock 66 = true := by decide +kernel
private theorem lookup67 : lookupBlock 67 = true := by decide +kernel
private theorem lookup68 : lookupBlock 68 = true := by decide +kernel
private theorem lookup69 : lookupBlock 69 = true := by decide +kernel
private theorem lookup70 : lookupBlock 70 = true := by decide +kernel
private theorem lookup71 : lookupBlock 71 = true := by decide +kernel
private theorem lookup72 : lookupBlock 72 = true := by decide +kernel
private theorem lookup73 : lookupBlock 73 = true := by decide +kernel
private theorem lookup74 : lookupBlock 74 = true := by decide +kernel
private theorem lookup75 : lookupBlock 75 = true := by decide +kernel
private theorem lookup76 : lookupBlock 76 = true := by decide +kernel
private theorem lookup77 : lookupBlock 77 = true := by decide +kernel
private theorem lookup78 : lookupBlock 78 = true := by decide +kernel
private theorem lookup79 : lookupBlock 79 = true := by decide +kernel
private theorem lookup80 : lookupBlock 80 = true := by decide +kernel
private theorem lookup81 : lookupBlock 81 = true := by decide +kernel
private theorem lookup82 : lookupBlock 82 = true := by decide +kernel
private theorem lookup83 : lookupBlock 83 = true := by decide +kernel
private theorem lookup84 : lookupBlock 84 = true := by decide +kernel
private theorem lookup85 : lookupBlock 85 = true := by decide +kernel
private theorem lookup86 : lookupBlock 86 = true := by decide +kernel
private theorem lookup87 : lookupBlock 87 = true := by decide +kernel
private theorem lookup88 : lookupBlock 88 = true := by decide +kernel
private theorem lookup89 : lookupBlock 89 = true := by decide +kernel
private theorem lookup90 : lookupBlock 90 = true := by decide +kernel
private theorem lookup91 : lookupBlock 91 = true := by decide +kernel
private theorem lookup92 : lookupBlock 92 = true := by decide +kernel
private theorem lookup93 : lookupBlock 93 = true := by decide +kernel
private theorem lookup94 : lookupBlock 94 = true := by decide +kernel
private theorem lookup95 : lookupBlock 95 = true := by decide +kernel
private theorem lookup96 : lookupBlock 96 = true := by decide +kernel
private theorem lookup97 : lookupBlock 97 = true := by decide +kernel
private theorem lookup98 : lookupBlock 98 = true := by decide +kernel
private theorem lookup99 : lookupBlock 99 = true := by decide +kernel
private theorem lookup100 : lookupBlock 100 = true := by decide +kernel
private theorem lookup101 : lookupBlock 101 = true := by decide +kernel
private theorem lookup102 : lookupBlock 102 = true := by decide +kernel
private theorem lookup103 : lookupBlock 103 = true := by decide +kernel
private theorem lookup104 : lookupBlock 104 = true := by decide +kernel
private theorem lookup_all : run lookupBlock 105 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨lookup104,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup103,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup102,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup101,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup100,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup99,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup98,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup97,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup96,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup95,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup94,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup93,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup92,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup91,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup90,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup89,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup88,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup87,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup86,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup85,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup84,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup83,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup82,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup81,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup80,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup79,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup78,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup77,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup76,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup75,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup74,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup73,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup72,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup71,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup70,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup69,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup68,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup67,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup66,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup65,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup64,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup63,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup62,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup61,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup60,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup59,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup58,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup57,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup56,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup55,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup54,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup53,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup52,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup51,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup50,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup49,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup48,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup47,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup46,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup45,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup44,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup43,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup42,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup41,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup40,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup39,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup38,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup37,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup36,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup35,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup34,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup33,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup32,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup31,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup30,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup29,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup28,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup27,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup26,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup25,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup24,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup23,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup22,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup21,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup20,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup19,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup18,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup17,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup16,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup15,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup14,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup13,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup12,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup11,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup10,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup9,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup8,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup7,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup6,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup5,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup4,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup3,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup2,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup1,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨lookup0,?_⟩
  rfl

theorem find_core (t : Fin 418) : 15 < budget t → core (index t) = t := by
  have group := run_get (i := t.val/4) lookup_all (by omega)
  have flag := run_get (i := t.val%4) group (by omega)
  have eq : 4*(t.val/4)+t.val%4 = t.val := by omega
  intro hard
  have either : budget t ≤ 15 ∨ core (index t) = t := by simpa [lookupOK,eq] using flag
  exact either.resolve_left (by omega)

#print axioms find_core
end Erdos23DegreeTwo
