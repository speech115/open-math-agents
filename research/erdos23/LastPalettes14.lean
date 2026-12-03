import TripleModel14
namespace Erdos23AdjacentNine.LastPalettes14
open TripleModel14 (Palette)
set_option maxHeartbeats 6000000
def shape0 : Palette where
  rows := ![76, 76, 51, 19, 12, 4, 3]
  alphabet := [17891328, 17829888, 17825792, 16842752, 16781568, 16781312, 16777472, 16777216, 1114129, 1114128, 1114113, 1114112, 1052672, 1048593, 1048592, 1048577, 1048576, 65553, 65552, 65537, 65536, 4352, 4096, 256, 17, 16, 1, 0]
  target := 73670673
  sorted := by decide +kernel
  allowed := by decide +kernel
  disj := by decide +kernel
  packed := by decide +kernel

def shape1 : Palette where
  rows := ![76, 76, 19, 35, 36, 24, 3]
  alphabet := [17826048, 17825792, 16846848, 16842752, 16781568, 16781312, 16777472, 16777216, 1048832, 1048593, 1048592, 1048577, 1048576, 69632, 65553, 65552, 65537, 65536, 4352, 4096, 256, 17, 16, 1, 0]
  target := 71574033
  sorted := by decide +kernel
  allowed := by decide +kernel
  disj := by decide +kernel
  packed := by decide +kernel

def shape2 : Palette where
  rows := ![76, 84, 35, 49, 10, 12, 3]
  alphabet := [17891328, 17825792, 16843008, 16842752, 16781568, 16781312, 16777472, 16777216, 1114113, 1114112, 1048593, 1048592, 1048577, 1048576, 65792, 65537, 65536, 4352, 4112, 4096, 256, 17, 16, 1, 0]
  target := 71574033
  sorted := by decide +kernel
  allowed := by decide +kernel
  disj := by decide +kernel
  packed := by decide +kernel

def shape3 : Palette where
  rows := ![76, 68, 51, 49, 12, 12, 3]
  alphabet := [17891328, 17825792, 16842752, 16781568, 16781312, 16777472, 16777216, 1114129, 1114128, 1114113, 1114112, 1048593, 1048592, 1048577, 1048576, 65553, 65552, 65537, 65536, 4352, 4112, 4096, 256, 17, 16, 1, 0]
  target := 71573553
  sorted := by decide +kernel
  allowed := by decide +kernel
  disj := by decide +kernel
  packed := by decide +kernel

def shape4 : Palette where
  rows := ![76, 112, 49, 17, 14, 6, 3]
  alphabet := [17891328, 17829888, 17825792, 16842752, 16781568, 16781312, 16777472, 16777216, 1114113, 1114112, 1052672, 1048577, 1048576, 65537, 65536, 4368, 4352, 4112, 4096, 272, 256, 17, 16, 1, 0]
  target := 71451153
  sorted := by decide +kernel
  allowed := by decide +kernel
  disj := by decide +kernel
  packed := by decide +kernel

def shape5 : Palette where
  rows := ![76, 80, 49, 49, 14, 12, 3]
  alphabet := [17891328, 17825792, 16842752, 16781568, 16781312, 16777472, 16777216, 1114113, 1114112, 1048593, 1048592, 1048577, 1048576, 65537, 65536, 4368, 4352, 4112, 4096, 272, 256, 17, 16, 1, 0]
  target := 71442993
  sorted := by decide +kernel
  allowed := by decide +kernel
  disj := by decide +kernel
  packed := by decide +kernel

def model : Fin 6 → Palette := ![shape0,shape1,shape2,shape3,shape4,shape5]
theorem ordered (i : Fin 6) : (model i).alphabet.Pairwise (·≥·) := (model i).sorted
#print axioms ordered
end Erdos23AdjacentNine.LastPalettes14
