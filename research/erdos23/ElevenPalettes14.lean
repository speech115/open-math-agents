import TripleModel14
open Finset
namespace Erdos23AdjacentNine.ElevenPalettes14
open TripleModel14 (Palette)
set_option maxHeartbeats 4000000
def first : Palette where
  rows := ![88, 88, 104, 7, 35, 20, 7]
  alphabet := [17829888, 17825792, 16846848, 16842752, 16781312, 16777216, 1052672, 1048593, 1048592, 1048577, 1048576, 69632, 65792, 65536, 4096, 273, 272, 257, 256, 17, 16, 1, 0]
  target := 37888273
  sorted := by decide +kernel
  allowed := by decide +kernel
  disj := by decide +kernel
  packed := by decide +kernel

def second : Palette where
  rows := ![88, 88, 96, 35, 35, 28, 7]
  alphabet := [17825792, 16846848, 16842752, 16781312, 16777216, 1048593, 1048592, 1048577, 1048576, 69888, 69632, 65792, 65536, 4352, 4096, 273, 272, 257, 256, 17, 16, 1, 0]
  target := 35791633
  sorted := by decide +kernel
  allowed := by decide +kernel
  disj := by decide +kernel
  packed := by decide +kernel

/-- Required numbers of singleton neighbours of each repeated class, in
the two non-bipartite quotients. -/
theorem residual_degrees : ∀ i : SingleTripleFrame14.Lab,
    (8-∑ j : SingleTripleFrame14.Lab,if (first.rows i).testBit j.val then SingleTripleFrame14.weight j else 0)=![1, 1, 1, 2, 2, 4, 2] i ∧
    (8-∑ j : SingleTripleFrame14.Lab,if (second.rows i).testBit j.val then SingleTripleFrame14.weight j else 0)=![1, 1, 3, 2, 2, 2, 2] i := by
  decide +kernel

#print axioms residual_degrees
end Erdos23AdjacentNine.ElevenPalettes14
