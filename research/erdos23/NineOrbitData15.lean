import NinePairsOnly15

/-! Witnesses for adjoining one vertex at a time. A rejected prefix records
a triangle, or, at size seven only, a wrong edge count. The next module
verifies every entry against the adjacency relation. Row bits are ordered
by the existing vertex indices, starting with zero. -/
namespace Erdos23AdjacentNine.NineOrbitData15
abbrev Label := Fin 7
set_option maxRecDepth 6000
inductive Ticket where
  | good (next permIndex : Nat)
  | tri (i j k : Label)
  | count

def wordBook : Array (Array Nat) := #[
  #[0],
  #[0],
  #[0,1],
  #[0,1,3],
  #[0,1,3,11,12,13,30],
  #[0,1,3,11,12,13,30,75,76,77,86,94,222,236],
  #[0,1,3,11,12,13,30,75,76,77,86,94,222,236,1099,1100,1101,1108,1109,1110,1118,1182,1184,1185,1187,1196,1197,1246,1260,1456,1457,1459,3294,3308,3440,3448,3576,7672],
  #[211019,604235,1841227,792971,1190283,984139,96331,1587275,15243,269195,403851]]

def rename : Nat → Equiv.Perm Label
  | 0 => Equiv.refl _
  | 1 => (Equiv.swap 1 2)
  | 2 => ((Equiv.swap 1 2).trans (Equiv.swap 0 1))
  | 3 => ((Equiv.swap 1 2).trans (Equiv.swap 0 2))
  | 4 => (Equiv.swap 0 1)
  | 5 => ((Equiv.swap 2 3).trans (Equiv.swap 1 3))
  | 6 => ((Equiv.swap 2 3).trans ((Equiv.swap 1 3).trans (Equiv.swap 0 1)))
  | 7 => ((Equiv.swap 2 3).trans ((Equiv.swap 1 3).trans (Equiv.swap 0 3)))
  | 8 => ((Equiv.swap 1 3).trans (Equiv.swap 0 2))
  | 9 => ((Equiv.swap 1 3).trans (Equiv.swap 0 3))
  | 10 => (Equiv.swap 0 3)
  | 11 => (Equiv.swap 2 3)
  | 12 => ((Equiv.swap 2 3).trans (Equiv.swap 0 1))
  | 13 => ((Equiv.swap 2 3).trans (Equiv.swap 1 2))
  | 14 => (Equiv.swap 1 3)
  | 15 => ((Equiv.swap 2 3).trans (Equiv.swap 0 3))
  | 16 => ((Equiv.swap 3 4).trans ((Equiv.swap 2 4).trans (Equiv.swap 1 4)))
  | 17 => ((Equiv.swap 3 4).trans ((Equiv.swap 2 4).trans ((Equiv.swap 1 4).trans (Equiv.swap 0 1))))
  | 18 => ((Equiv.swap 3 4).trans ((Equiv.swap 2 4).trans ((Equiv.swap 1 4).trans (Equiv.swap 0 4))))
  | 19 => ((Equiv.swap 3 4).trans ((Equiv.swap 1 4).trans (Equiv.swap 0 2)))
  | 20 => ((Equiv.swap 3 4).trans ((Equiv.swap 1 4).trans (Equiv.swap 0 4)))
  | 21 => ((Equiv.swap 3 4).trans (Equiv.swap 0 4))
  | 22 => ((Equiv.swap 3 4).trans ((Equiv.swap 2 3).trans ((Equiv.swap 1 4).trans (Equiv.swap 0 3))))
  | 23 => ((Equiv.swap 3 4).trans ((Equiv.swap 2 3).trans ((Equiv.swap 1 4).trans (Equiv.swap 0 4))))
  | 24 => ((Equiv.swap 3 4).trans ((Equiv.swap 2 3).trans (Equiv.swap 0 4)))
  | 25 => ((Equiv.swap 2 4).trans ((Equiv.swap 1 4).trans (Equiv.swap 0 4)))
  | 26 => ((Equiv.swap 3 4).trans ((Equiv.swap 2 3).trans ((Equiv.swap 1 2).trans (Equiv.swap 0 4))))
  | 27 => ((Equiv.swap 1 4).trans (Equiv.swap 0 4))
  | 28 => (Equiv.swap 0 4)
  | 29 => ((Equiv.swap 3 4).trans (Equiv.swap 2 4))
  | 30 => ((Equiv.swap 3 4).trans ((Equiv.swap 2 4).trans (Equiv.swap 0 1)))
  | 31 => ((Equiv.swap 3 4).trans ((Equiv.swap 2 4).trans (Equiv.swap 1 2)))
  | 32 => ((Equiv.swap 3 4).trans (Equiv.swap 1 4))
  | 33 => ((Equiv.swap 3 4).trans ((Equiv.swap 2 4).trans (Equiv.swap 0 4)))
  | 34 => ((Equiv.swap 2 4).trans (Equiv.swap 1 3))
  | 35 => ((Equiv.swap 3 4).trans ((Equiv.swap 2 3).trans (Equiv.swap 1 4)))
  | 36 => ((Equiv.swap 2 4).trans (Equiv.swap 0 4))
  | 37 => (Equiv.swap 3 4)
  | 38 => ((Equiv.swap 2 4).trans (Equiv.swap 1 4))
  | 39 => (Equiv.swap 1 4)
  | 40 => ((Equiv.swap 2 3).trans ((Equiv.swap 1 2).trans (Equiv.swap 0 2)))
  | 41 => ((Equiv.swap 2 4).trans ((Equiv.swap 1 3).trans (Equiv.swap 0 1)))
  | 42 => ((Equiv.swap 3 4).trans ((Equiv.swap 2 4).trans ((Equiv.swap 1 3).trans (Equiv.swap 0 2))))
  | 43 => ((Equiv.swap 3 4).trans (Equiv.swap 1 2))
  | 44 => ((Equiv.swap 3 4).trans ((Equiv.swap 2 3).trans ((Equiv.swap 1 3).trans (Equiv.swap 0 1))))
  | 45 => ((Equiv.swap 2 3).trans ((Equiv.swap 1 2).trans (Equiv.swap 0 3)))
  | 46 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 5).trans ((Equiv.swap 2 5).trans (Equiv.swap 1 5))))
  | 47 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 5).trans ((Equiv.swap 2 5).trans ((Equiv.swap 1 5).trans (Equiv.swap 0 1)))))
  | 48 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 5).trans ((Equiv.swap 2 5).trans ((Equiv.swap 1 5).trans (Equiv.swap 0 5)))))
  | 49 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 5).trans ((Equiv.swap 1 5).trans (Equiv.swap 0 2))))
  | 50 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 5).trans ((Equiv.swap 1 5).trans (Equiv.swap 0 5))))
  | 51 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 5).trans (Equiv.swap 0 5)))
  | 52 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 5).trans ((Equiv.swap 2 3).trans ((Equiv.swap 1 5).trans (Equiv.swap 0 3)))))
  | 53 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 5).trans ((Equiv.swap 2 3).trans ((Equiv.swap 1 5).trans (Equiv.swap 0 5)))))
  | 54 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 5).trans ((Equiv.swap 2 3).trans (Equiv.swap 0 5))))
  | 55 => ((Equiv.swap 4 5).trans ((Equiv.swap 2 5).trans ((Equiv.swap 1 5).trans (Equiv.swap 0 5))))
  | 56 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 5).trans ((Equiv.swap 2 3).trans ((Equiv.swap 1 2).trans (Equiv.swap 0 5)))))
  | 57 => ((Equiv.swap 4 5).trans ((Equiv.swap 1 5).trans (Equiv.swap 0 5)))
  | 58 => ((Equiv.swap 4 5).trans (Equiv.swap 0 5))
  | 59 => ((Equiv.swap 3 5).trans ((Equiv.swap 2 4).trans ((Equiv.swap 1 5).trans (Equiv.swap 0 4))))
  | 60 => ((Equiv.swap 3 5).trans ((Equiv.swap 2 4).trans ((Equiv.swap 1 5).trans (Equiv.swap 0 5))))
  | 61 => ((Equiv.swap 3 5).trans ((Equiv.swap 2 4).trans (Equiv.swap 0 5)))
  | 62 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 4).trans ((Equiv.swap 2 5).trans ((Equiv.swap 1 5).trans (Equiv.swap 0 5)))))
  | 63 => ((Equiv.swap 3 5).trans ((Equiv.swap 2 4).trans ((Equiv.swap 1 2).trans (Equiv.swap 0 5))))
  | 64 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 4).trans ((Equiv.swap 1 5).trans (Equiv.swap 0 5))))
  | 65 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 4).trans (Equiv.swap 0 5)))
  | 66 => ((Equiv.swap 3 5).trans ((Equiv.swap 2 5).trans ((Equiv.swap 1 5).trans (Equiv.swap 0 5))))
  | 67 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 5).trans ((Equiv.swap 2 4).trans ((Equiv.swap 1 3).trans (Equiv.swap 0 5)))))
  | 68 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 4).trans ((Equiv.swap 2 3).trans ((Equiv.swap 1 5).trans (Equiv.swap 0 5)))))
  | 69 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 4).trans ((Equiv.swap 2 3).trans (Equiv.swap 0 5))))
  | 70 => ((Equiv.swap 2 5).trans ((Equiv.swap 1 5).trans (Equiv.swap 0 5)))
  | 71 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 4).trans ((Equiv.swap 2 3).trans ((Equiv.swap 1 2).trans (Equiv.swap 0 5)))))
  | 72 => ((Equiv.swap 1 5).trans (Equiv.swap 0 5))
  | 73 => (Equiv.swap 0 5)
  | 74 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 5).trans (Equiv.swap 2 5)))
  | 75 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 5).trans ((Equiv.swap 2 5).trans (Equiv.swap 0 1))))
  | 76 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 5).trans ((Equiv.swap 2 5).trans (Equiv.swap 1 2))))
  | 77 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 5).trans (Equiv.swap 1 5)))
  | 78 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 5).trans ((Equiv.swap 2 5).trans (Equiv.swap 0 5))))
  | 79 => ((Equiv.swap 4 5).trans ((Equiv.swap 2 5).trans (Equiv.swap 1 3)))
  | 80 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 5).trans ((Equiv.swap 2 3).trans (Equiv.swap 1 5))))
  | 81 => ((Equiv.swap 4 5).trans ((Equiv.swap 2 5).trans (Equiv.swap 0 5)))
  | 82 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 4).trans ((Equiv.swap 2 5).trans (Equiv.swap 1 4))))
  | 83 => ((Equiv.swap 3 5).trans ((Equiv.swap 2 4).trans (Equiv.swap 1 5)))
  | 84 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 4).trans ((Equiv.swap 2 5).trans (Equiv.swap 0 5))))
  | 85 => ((Equiv.swap 3 5).trans ((Equiv.swap 2 5).trans (Equiv.swap 0 5)))
  | 86 => ((Equiv.swap 2 5).trans (Equiv.swap 0 5))
  | 87 => ((Equiv.swap 4 5).trans (Equiv.swap 3 5))
  | 88 => ((Equiv.swap 4 5).trans ((Equiv.swap 2 5).trans (Equiv.swap 1 5)))
  | 89 => ((Equiv.swap 4 5).trans (Equiv.swap 1 5))
  | 90 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 4).trans ((Equiv.swap 2 5).trans (Equiv.swap 1 5))))
  | 91 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 4).trans (Equiv.swap 1 5)))
  | 92 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 4).trans ((Equiv.swap 2 3).trans (Equiv.swap 1 5))))
  | 93 => (Equiv.swap 4 5)
  | 94 => ((Equiv.swap 3 5).trans ((Equiv.swap 2 5).trans (Equiv.swap 1 5)))
  | 95 => ((Equiv.swap 2 5).trans (Equiv.swap 1 5))
  | 96 => (Equiv.swap 1 5)
  | 97 => ((Equiv.swap 4 5).trans ((Equiv.swap 2 3).trans (Equiv.swap 0 1)))
  | 98 => ((Equiv.swap 4 5).trans ((Equiv.swap 2 3).trans ((Equiv.swap 1 2).trans (Equiv.swap 0 2))))
  | 99 => ((Equiv.swap 4 5).trans (Equiv.swap 0 3))
  | 100 => ((Equiv.swap 4 5).trans ((Equiv.swap 2 5).trans ((Equiv.swap 1 3).trans (Equiv.swap 0 1))))
  | 101 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 5).trans ((Equiv.swap 2 5).trans ((Equiv.swap 1 3).trans (Equiv.swap 0 2)))))
  | 102 => ((Equiv.swap 3 5).trans (Equiv.swap 2 4))
  | 103 => ((Equiv.swap 2 5).trans ((Equiv.swap 1 5).trans (Equiv.swap 0 1)))
  | 104 => ((Equiv.swap 4 5).trans ((Equiv.swap 2 5).trans ((Equiv.swap 1 2).trans (Equiv.swap 0 5))))
  | 105 => ((Equiv.swap 4 5).trans ((Equiv.swap 2 3).trans ((Equiv.swap 1 3).trans (Equiv.swap 0 5))))
  | 106 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 5).trans (Equiv.swap 1 2)))
  | 107 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 5).trans ((Equiv.swap 2 3).trans ((Equiv.swap 1 3).trans (Equiv.swap 0 1)))))
  | 108 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 4).trans (Equiv.swap 2 5)))
  | 109 => ((Equiv.swap 3 4).trans ((Equiv.swap 2 5).trans (Equiv.swap 0 1)))
  | 110 => ((Equiv.swap 3 5).trans (Equiv.swap 1 5))
  | 111 => ((Equiv.swap 4 5).trans (Equiv.swap 0 1))
  | 112 => ((Equiv.swap 4 5).trans ((Equiv.swap 1 3).trans (Equiv.swap 0 2)))
  | 113 => ((Equiv.swap 4 5).trans ((Equiv.swap 2 3).trans ((Equiv.swap 1 2).trans (Equiv.swap 0 3))))
  | 114 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 5).trans ((Equiv.swap 1 3).trans (Equiv.swap 0 5))))
  | 115 => ((Equiv.swap 4 5).trans ((Equiv.swap 2 3).trans (Equiv.swap 1 3)))
  | 116 => ((Equiv.swap 4 5).trans (Equiv.swap 2 5))
  | 117 => ((Equiv.swap 4 5).trans ((Equiv.swap 2 5).trans (Equiv.swap 1 2)))
  | 118 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 4).trans ((Equiv.swap 2 4).trans (Equiv.swap 1 4))))
  | 119 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 4).trans ((Equiv.swap 2 5).trans (Equiv.swap 1 2))))
  | 120 => ((Equiv.swap 2 5).trans (Equiv.swap 0 1))
  | 121 => ((Equiv.swap 1 5).trans (Equiv.swap 0 2))
  | 122 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 5).trans (Equiv.swap 2 3)))
  | 123 => ((Equiv.swap 3 4).trans (Equiv.swap 0 1))
  | 124 => ((Equiv.swap 4 5).trans ((Equiv.swap 2 3).trans (Equiv.swap 1 2)))
  | 125 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 4).trans ((Equiv.swap 2 4).trans ((Equiv.swap 1 4).trans (Equiv.swap 0 1)))))
  | 126 => ((Equiv.swap 3 5).trans ((Equiv.swap 2 4).trans (Equiv.swap 0 1)))
  | 127 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 4).trans ((Equiv.swap 2 4).trans ((Equiv.swap 1 2).trans (Equiv.swap 0 1)))))
  | 128 => (Equiv.swap 2 5)
  | 129 => ((Equiv.swap 4 5).trans (Equiv.swap 1 2))
  | 130 => ((Equiv.swap 3 5).trans (Equiv.swap 2 5))
  | 131 => ((Equiv.swap 3 4).trans ((Equiv.swap 2 4).trans ((Equiv.swap 1 2).trans (Equiv.swap 0 2))))
  | 132 => ((Equiv.swap 2 4).trans (Equiv.swap 0 3))
  | 133 => ((Equiv.swap 1 4).trans (Equiv.swap 0 2))
  | 134 => ((Equiv.swap 3 4).trans ((Equiv.swap 2 4).trans ((Equiv.swap 1 4).trans (Equiv.swap 0 3))))
  | 135 => (Equiv.swap 0 6)
  | 136 => ((Equiv.swap 5 6).trans ((Equiv.swap 4 5).trans ((Equiv.swap 3 4).trans ((Equiv.swap 2 3).trans ((Equiv.swap 1 2).trans (Equiv.swap 0 6))))))
  | 137 => ((Equiv.swap 5 6).trans ((Equiv.swap 3 4).trans ((Equiv.swap 2 3).trans (Equiv.swap 1 2))))
  | 138 => ((Equiv.swap 5 6).trans (Equiv.swap 1 6))
  | 139 => ((Equiv.swap 5 6).trans ((Equiv.swap 4 6).trans ((Equiv.swap 3 6).trans ((Equiv.swap 1 2).trans (Equiv.swap 0 2)))))
  | 140 => ((Equiv.swap 5 6).trans ((Equiv.swap 3 6).trans ((Equiv.swap 1 2).trans (Equiv.swap 0 2))))
  | 141 => ((Equiv.swap 5 6).trans ((Equiv.swap 3 6).trans ((Equiv.swap 2 3).trans ((Equiv.swap 1 3).trans (Equiv.swap 0 3)))))
  | 142 => ((Equiv.swap 4 5).trans (Equiv.swap 3 4))
  | 143 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 4).trans (Equiv.swap 2 3)))
  | 144 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 4).trans ((Equiv.swap 2 3).trans (Equiv.swap 1 2))))
  | 145 => ((Equiv.swap 5 6).trans ((Equiv.swap 4 5).trans ((Equiv.swap 3 4).trans (Equiv.swap 2 3))))
  | 146 => ((Equiv.swap 5 6).trans ((Equiv.swap 4 5).trans ((Equiv.swap 3 5).trans ((Equiv.swap 2 4).trans (Equiv.swap 1 3)))))
  | 147 => ((Equiv.swap 5 6).trans ((Equiv.swap 4 5).trans ((Equiv.swap 3 5).trans ((Equiv.swap 2 5).trans ((Equiv.swap 1 4).trans (Equiv.swap 0 6))))))
  | 148 => ((Equiv.swap 5 6).trans ((Equiv.swap 4 5).trans ((Equiv.swap 3 5).trans ((Equiv.swap 2 4).trans ((Equiv.swap 1 2).trans (Equiv.swap 0 6))))))
  | 149 => ((Equiv.swap 5 6).trans ((Equiv.swap 4 5).trans ((Equiv.swap 3 4).trans ((Equiv.swap 2 3).trans (Equiv.swap 1 2)))))
  | 150 => ((Equiv.swap 5 6).trans ((Equiv.swap 3 5).trans ((Equiv.swap 2 3).trans (Equiv.swap 1 2))))
  | 151 => ((Equiv.swap 5 6).trans ((Equiv.swap 4 5).trans ((Equiv.swap 3 5).trans ((Equiv.swap 2 4).trans (Equiv.swap 1 2)))))
  | 152 => ((Equiv.swap 5 6).trans ((Equiv.swap 3 5).trans ((Equiv.swap 2 4).trans (Equiv.swap 1 3))))
  | 153 => ((Equiv.swap 5 6).trans ((Equiv.swap 4 6).trans ((Equiv.swap 3 6).trans ((Equiv.swap 2 6).trans (Equiv.swap 0 2)))))
  | 154 => ((Equiv.swap 4 6).trans ((Equiv.swap 3 6).trans ((Equiv.swap 2 6).trans ((Equiv.swap 1 2).trans (Equiv.swap 0 2)))))
  | 155 => ((Equiv.swap 4 6).trans ((Equiv.swap 3 6).trans ((Equiv.swap 1 2).trans (Equiv.swap 0 2))))
  | 156 => ((Equiv.swap 4 6).trans ((Equiv.swap 3 6).trans ((Equiv.swap 2 3).trans ((Equiv.swap 1 3).trans (Equiv.swap 0 3)))))
  | 157 => ((Equiv.swap 5 6).trans ((Equiv.swap 4 5).trans (Equiv.swap 2 6)))
  | 158 => ((Equiv.swap 5 6).trans ((Equiv.swap 3 6).trans ((Equiv.swap 2 6).trans (Equiv.swap 0 1))))
  | 159 => ((Equiv.swap 5 6).trans ((Equiv.swap 3 4).trans ((Equiv.swap 1 2).trans (Equiv.swap 0 1))))
  | 160 => ((Equiv.swap 5 6).trans ((Equiv.swap 4 5).trans ((Equiv.swap 3 5).trans ((Equiv.swap 2 3).trans (Equiv.swap 1 3)))))
  | 161 => ((Equiv.swap 4 6).trans ((Equiv.swap 3 4).trans ((Equiv.swap 2 3).trans (Equiv.swap 1 2))))
  | 162 => ((Equiv.swap 4 5).trans ((Equiv.swap 2 4).trans (Equiv.swap 1 2)))
  | 163 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 4).trans ((Equiv.swap 2 4).trans (Equiv.swap 1 3))))
  | 164 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 4).trans (Equiv.swap 1 3)))
  | 165 => ((Equiv.swap 4 5).trans (Equiv.swap 1 4))
  | 166 => ((Equiv.swap 5 6).trans ((Equiv.swap 4 5).trans ((Equiv.swap 2 3).trans ((Equiv.swap 1 6).trans (Equiv.swap 0 3)))))
  | 167 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 6).trans ((Equiv.swap 2 4).trans ((Equiv.swap 1 6).trans (Equiv.swap 0 4)))))
  | 168 => ((Equiv.swap 3 4).trans ((Equiv.swap 2 6).trans ((Equiv.swap 1 4).trans (Equiv.swap 0 4))))
  | 169 => ((Equiv.swap 5 6).trans ((Equiv.swap 4 6).trans ((Equiv.swap 2 4).trans ((Equiv.swap 1 3).trans (Equiv.swap 0 1)))))
  | 170 => ((Equiv.swap 5 6).trans ((Equiv.swap 4 6).trans ((Equiv.swap 3 4).trans ((Equiv.swap 2 3).trans ((Equiv.swap 1 6).trans (Equiv.swap 0 1))))))
  | 171 => ((Equiv.swap 5 6).trans ((Equiv.swap 4 6).trans ((Equiv.swap 3 4).trans ((Equiv.swap 2 3).trans (Equiv.swap 0 1)))))
  | 172 => ((Equiv.swap 5 6).trans ((Equiv.swap 4 5).trans (Equiv.swap 3 6)))
  | 173 => ((Equiv.swap 4 5).trans (Equiv.swap 3 6))
  | 174 => ((Equiv.swap 5 6).trans ((Equiv.swap 2 4).trans ((Equiv.swap 1 3).trans (Equiv.swap 0 1))))
  | 175 => ((Equiv.swap 5 6).trans ((Equiv.swap 4 6).trans ((Equiv.swap 3 4).trans ((Equiv.swap 2 3).trans ((Equiv.swap 1 2).trans (Equiv.swap 0 2))))))
  | 176 => (Equiv.swap 3 5)
  | 177 => ((Equiv.swap 5 6).trans ((Equiv.swap 4 5).trans ((Equiv.swap 3 4).trans ((Equiv.swap 2 3).trans ((Equiv.swap 1 2).trans (Equiv.swap 0 1))))))
  | 178 => ((Equiv.swap 5 6).trans ((Equiv.swap 4 6).trans ((Equiv.swap 3 6).trans ((Equiv.swap 2 5).trans (Equiv.swap 1 4)))))
  | 179 => ((Equiv.swap 5 6).trans ((Equiv.swap 4 6).trans ((Equiv.swap 2 5).trans (Equiv.swap 1 4))))
  | 180 => ((Equiv.swap 5 6).trans ((Equiv.swap 4 6).trans ((Equiv.swap 3 5).trans ((Equiv.swap 2 5).trans ((Equiv.swap 1 4).trans (Equiv.swap 0 1))))))
  | 181 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 6).trans ((Equiv.swap 2 4).trans (Equiv.swap 0 4))))
  | 182 => ((Equiv.swap 5 6).trans ((Equiv.swap 4 6).trans ((Equiv.swap 3 5).trans ((Equiv.swap 2 3).trans (Equiv.swap 1 4)))))
  | 183 => ((Equiv.swap 3 6).trans ((Equiv.swap 2 5).trans (Equiv.swap 0 5)))
  | 184 => ((Equiv.swap 4 6).trans ((Equiv.swap 3 4).trans ((Equiv.swap 2 3).trans (Equiv.swap 1 5))))
  | 185 => ((Equiv.swap 5 6).trans ((Equiv.swap 2 5).trans (Equiv.swap 1 4)))
  | 186 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 6).trans ((Equiv.swap 2 6).trans ((Equiv.swap 1 6).trans (Equiv.swap 0 6)))))
  | 187 => ((Equiv.swap 4 6).trans ((Equiv.swap 2 4).trans ((Equiv.swap 1 5).trans (Equiv.swap 0 6))))
  | 188 => ((Equiv.swap 5 6).trans ((Equiv.swap 3 6).trans ((Equiv.swap 2 5).trans (Equiv.swap 1 3))))
  | 189 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 6).trans ((Equiv.swap 2 4).trans (Equiv.swap 1 3))))
  | 190 => ((Equiv.swap 4 5).trans ((Equiv.swap 2 3).trans ((Equiv.swap 1 3).trans (Equiv.swap 0 3))))
  | 191 => ((Equiv.swap 3 5).trans ((Equiv.swap 2 4).trans (Equiv.swap 1 3)))
  | 192 => ((Equiv.swap 5 6).trans ((Equiv.swap 4 6).trans ((Equiv.swap 3 6).trans ((Equiv.swap 1 3).trans (Equiv.swap 0 3)))))
  | 193 => ((Equiv.swap 3 4).trans ((Equiv.swap 2 5).trans (Equiv.swap 1 3)))
  | 194 => ((Equiv.swap 4 6).trans ((Equiv.swap 3 5).trans ((Equiv.swap 2 4).trans (Equiv.swap 1 3))))
  | 195 => ((Equiv.swap 4 6).trans ((Equiv.swap 3 5).trans ((Equiv.swap 2 4).trans ((Equiv.swap 1 3).trans (Equiv.swap 0 1)))))
  | 196 => ((Equiv.swap 5 6).trans ((Equiv.swap 4 6).trans ((Equiv.swap 2 3).trans ((Equiv.swap 1 3).trans (Equiv.swap 0 3)))))
  | 197 => ((Equiv.swap 5 6).trans ((Equiv.swap 4 6).trans ((Equiv.swap 3 4).trans ((Equiv.swap 2 4).trans ((Equiv.swap 1 4).trans (Equiv.swap 0 4))))))
  | 198 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 5).trans ((Equiv.swap 2 4).trans (Equiv.swap 1 3))))
  | _ => Equiv.refl _

def tickets : Array (Array (Array Ticket)) := #[
  #[
    #[.good 0 0]],
  #[
    #[.good 0 0,.good 1 0]],
  #[
    #[.good 0 0,.good 1 1,.good 1 2,.good 2 3],
    #[.good 1 0,.good 2 0,.good 2 4,.tri 0 1 2]],
  #[
    #[.good 0 0,.good 1 5,.good 1 6,.good 2 7,.good 1 8,.good 2 9,.good 2 10,.good 3 7],
    #[.good 1 0,.good 2 11,.good 2 12,.tri 0 1 3,.good 4 13,.good 5 14,.good 5 15,.tri 0 1 3],
    #[.good 2 0,.good 3 0,.good 5 11,.tri 0 1 3,.good 5 13,.tri 0 2 3,.good 6 5,.tri 0 1 3]],
  #[
    #[.good 0 0,.good 1 16,.good 1 17,.good 2 18,.good 1 19,.good 2 20,.good 2 21,.good 3 18,.good 1 22,.good 2 23,.good 2 24,.good 3 25,.good 2 26,.good 3 27,.good 3 28,.good 7 18],
    #[.good 1 0,.good 2 29,.good 2 30,.tri 0 1 4,.good 4 31,.good 5 32,.good 5 33,.tri 0 1 4,.good 4 34,.good 5 35,.good 5 36,.tri 0 1 4,.good 8 18,.good 9 18,.good 9 33,.tri 0 1 4],
    #[.good 2 0,.good 3 37,.good 5 29,.tri 0 1 4,.good 5 31,.tri 0 2 4,.good 6 16,.tri 0 1 4,.good 8 34,.good 9 35,.good 10 38,.tri 0 1 4,.good 10 39,.tri 0 2 4,.good 11 18,.tri 0 1 4],
    #[.good 3 0,.good 7 0,.good 9 29,.tri 0 1 4,.good 9 31,.tri 0 2 4,.good 11 16,.tri 0 1 4,.good 9 34,.tri 0 3 4,.good 11 38,.tri 0 1 4,.good 11 39,.tri 0 2 4,.good 12 16,.tri 0 1 4],
    #[.good 4 0,.good 8 0,.good 8 12,.good 10 29,.good 8 40,.good 10 31,.tri 1 2 4,.tri 1 2 4,.good 8 10,.tri 0 3 4,.good 10 41,.tri 0 3 4,.good 10 42,.tri 0 3 4,.tri 1 2 4,.tri 0 3 4],
    #[.good 5 0,.good 9 0,.good 9 12,.tri 0 1 4,.good 10 43,.good 11 43,.tri 1 2 4,.tri 0 1 4,.good 10 44,.tri 0 3 4,.good 11 44,.tri 0 1 4,.good 13 32,.tri 0 3 4,.tri 1 2 4,.tri 0 1 4],
    #[.good 6 0,.good 11 0,.good 11 4,.good 12 0,.good 11 8,.tri 0 2 4,.tri 1 2 4,.tri 0 2 4,.good 11 45,.tri 0 3 4,.tri 1 3 4,.tri 0 3 4,.good 12 8,.tri 0 2 4,.tri 1 2 4,.tri 0 2 4]],
  #[
    #[.good 0 0,.good 1 46,.good 1 47,.good 2 48,.good 1 49,.good 2 50,.good 2 51,.good 3 48,.good 1 52,.good 2 53,.good 2 54,.good 3 55,.good 2 56,.good 3 57,.good 3 58,.good 7 48,.good 1 59,.good 2 60,.good 2 61,.good 3 62,.good 2 63,.good 3 64,.good 3 65,.good 7 66,.good 2 67,.good 3 68,.good 3 69,.good 7 70,.good 3 71,.good 7 72,.good 7 73,.good 14 48],
    #[.good 1 0,.good 2 74,.good 2 75,.tri 0 1 5,.good 4 76,.good 5 77,.good 5 78,.tri 0 1 5,.good 4 79,.good 5 80,.good 5 81,.tri 0 1 5,.good 8 48,.good 9 48,.good 9 78,.tri 0 1 5,.good 4 82,.good 5 83,.good 5 84,.tri 0 1 5,.good 8 66,.good 9 66,.good 9 85,.tri 0 1 5,.good 8 70,.good 9 70,.good 9 86,.tri 0 1 5,.good 15 48,.good 16 48,.good 16 78,.tri 0 1 5],
    #[.good 2 0,.good 3 87,.good 5 74,.tri 0 1 5,.good 5 76,.tri 0 2 5,.good 6 46,.tri 0 1 5,.good 8 79,.good 9 80,.good 10 88,.tri 0 1 5,.good 10 89,.tri 0 2 5,.good 11 48,.tri 0 1 5,.good 8 82,.good 9 83,.good 10 90,.tri 0 1 5,.good 10 91,.tri 0 2 5,.good 11 66,.tri 0 1 5,.good 17 92,.good 18 92,.good 19 48,.tri 0 1 5,.good 19 50,.tri 0 2 5,.good 20 48,.tri 0 1 5],
    #[.good 3 0,.good 7 93,.good 9 74,.tri 0 1 5,.good 9 76,.tri 0 2 5,.good 11 46,.tri 0 1 5,.good 9 79,.tri 0 3 5,.good 11 88,.tri 0 1 5,.good 11 89,.tri 0 2 5,.good 12 46,.tri 0 1 5,.good 15 82,.good 16 83,.good 19 90,.tri 0 1 5,.good 19 91,.tri 0 2 5,.good 21 94,.tri 0 1 5,.good 19 92,.tri 0 3 5,.good 21 95,.tri 0 1 5,.good 21 96,.tri 0 2 5,.good 27 48,.tri 0 1 5],
    #[.good 4 0,.good 8 93,.good 8 97,.good 10 74,.good 8 98,.good 10 76,.tri 1 2 5,.tri 1 2 5,.good 8 99,.tri 0 3 5,.good 10 100,.tri 0 3 5,.good 10 101,.tri 0 3 5,.tri 1 2 5,.tri 0 3 5,.good 22 102,.good 23 94,.good 23 103,.good 24 48,.good 23 104,.good 24 50,.tri 1 2 5,.tri 1 2 5,.good 23 105,.tri 0 3 5,.good 24 54,.tri 0 3 5,.good 24 56,.tri 0 3 5,.tri 1 2 5,.tri 0 3 5],
    #[.good 5 0,.good 9 93,.good 9 97,.tri 0 1 5,.good 10 106,.good 11 106,.tri 1 2 5,.tri 0 1 5,.good 10 107,.tri 0 3 5,.good 11 107,.tri 0 1 5,.good 13 77,.tri 0 3 5,.tri 1 2 5,.tri 0 1 5,.good 23 102,.good 24 108,.good 24 109,.tri 0 1 5,.good 25 110,.good 26 110,.tri 1 2 5,.tri 0 1 5,.good 25 81,.tri 0 3 5,.good 26 81,.tri 0 1 5,.good 28 48,.tri 0 3 5,.tri 1 2 5,.tri 0 1 5],
    #[.good 6 0,.good 11 93,.good 11 111,.good 12 93,.good 11 112,.tri 0 2 5,.tri 1 2 5,.tri 0 2 5,.good 11 113,.tri 0 3 5,.tri 1 3 5,.tri 0 3 5,.good 12 112,.tri 0 2 5,.tri 1 2 5,.tri 0 2 5,.good 29 18,.good 30 48,.good 30 78,.good 31 48,.good 30 56,.tri 0 2 5,.tri 1 2 5,.tri 0 2 5,.good 30 114,.tri 0 3 5,.tri 1 3 5,.tri 0 3 5,.good 31 56,.tri 0 2 5,.tri 1 2 5,.tri 0 2 5],
    #[.good 7 0,.good 14 0,.good 16 74,.tri 0 1 5,.good 16 76,.tri 0 2 5,.good 20 46,.tri 0 1 5,.good 16 79,.tri 0 3 5,.good 20 88,.tri 0 1 5,.good 20 89,.tri 0 2 5,.good 27 46,.tri 0 1 5,.good 16 82,.tri 0 4 5,.good 20 90,.tri 0 1 5,.good 20 91,.tri 0 2 5,.good 27 94,.tri 0 1 5,.good 20 92,.tri 0 3 5,.good 27 95,.tri 0 1 5,.good 27 96,.tri 0 2 5,.good 32 46,.tri 0 1 5],
    #[.good 8 0,.good 15 0,.good 17 87,.good 19 74,.good 17 106,.good 19 76,.tri 1 2 5,.tri 1 2 5,.good 23 115,.tri 0 3 5,.good 25 116,.tri 0 3 5,.good 25 117,.tri 0 3 5,.tri 1 2 5,.tri 0 3 5,.good 23 118,.tri 0 4 5,.good 25 108,.tri 0 4 5,.good 25 119,.tri 0 4 5,.tri 1 2 5,.tri 0 4 5,.good 29 120,.tri 0 3 5,.good 30 103,.tri 0 3 5,.good 30 121,.tri 0 3 5,.tri 1 2 5,.tri 0 3 5],
    #[.good 9 0,.good 16 0,.good 18 87,.tri 0 1 5,.good 19 106,.good 20 106,.tri 1 2 5,.tri 0 1 5,.good 24 122,.tri 0 3 5,.good 26 116,.tri 0 1 5,.good 28 77,.tri 0 3 5,.tri 1 2 5,.tri 0 1 5,.good 24 102,.tri 0 4 5,.good 26 108,.tri 0 1 5,.good 28 110,.tri 0 4 5,.tri 1 2 5,.tri 0 1 5,.good 30 120,.tri 0 3 5,.good 31 120,.tri 0 1 5,.good 33 77,.tri 0 3 5,.tri 1 2 5,.tri 0 1 5],
    #[.good 10 0,.good 19 0,.good 19 123,.good 21 87,.good 24 3,.tri 0 2 5,.tri 1 2 5,.tri 0 2 5,.good 25 115,.good 28 122,.tri 1 3 5,.tri 1 3 5,.good 30 124,.tri 0 2 5,.tri 1 2 5,.tri 0 2 5,.good 25 125,.tri 0 4 5,.good 28 126,.tri 0 4 5,.good 30 127,.tri 0 2 5,.tri 1 2 5,.tri 0 2 5,.good 34 128,.tri 0 4 5,.tri 1 3 5,.tri 0 4 5,.good 35 48,.tri 0 2 5,.tri 1 2 5,.tri 0 2 5],
    #[.good 11 0,.good 20 0,.good 21 93,.good 27 93,.good 26 129,.tri 0 2 5,.tri 1 2 5,.tri 0 2 5,.good 26 115,.tri 0 3 5,.tri 1 3 5,.tri 0 3 5,.good 31 124,.tri 0 2 5,.tri 1 2 5,.tri 0 2 5,.good 30 18,.tri 0 4 5,.good 33 108,.tri 0 4 5,.good 35 130,.tri 0 2 5,.tri 1 2 5,.tri 0 2 5,.good 35 128,.tri 0 3 5,.tri 1 3 5,.tri 0 3 5,.good 36 46,.tri 0 2 5,.tri 1 2 5,.tri 0 2 5],
    #[.good 12 0,.good 27 0,.good 27 4,.good 32 0,.good 31 3,.tri 0 2 5,.tri 1 2 5,.tri 0 2 5,.good 31 7,.tri 0 3 5,.tri 1 3 5,.tri 0 3 5,.good 36 74,.tri 0 2 5,.tri 1 2 5,.tri 0 2 5,.good 31 18,.tri 0 4 5,.tri 1 4 5,.tri 0 4 5,.good 36 130,.tri 0 2 5,.tri 1 2 5,.tri 0 2 5,.good 36 128,.tri 0 3 5,.tri 1 3 5,.tri 0 3 5,.good 37 74,.tri 0 2 5,.tri 1 2 5,.tri 0 2 5],
    #[.good 13 0,.good 28 0,.good 28 12,.good 33 0,.good 28 131,.good 33 43,.tri 1 2 5,.tri 1 2 5,.good 28 132,.tri 0 3 5,.good 33 44,.tri 0 3 5,.tri 2 3 5,.tri 0 3 5,.tri 1 2 5,.tri 0 3 5,.good 28 26,.tri 0 4 5,.tri 1 4 5,.tri 0 4 5,.good 33 133,.tri 0 4 5,.tri 1 2 5,.tri 0 4 5,.good 33 134,.tri 0 3 5,.tri 1 4 5,.tri 0 3 5,.tri 2 3 5,.tri 0 3 5,.tri 1 2 5,.tri 0 3 5]],
  #[
    #[.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count],
    #[.count,.count,.count,.tri 0 1 6,.count,.count,.count,.tri 0 1 6,.count,.count,.count,.tri 0 1 6,.count,.count,.count,.tri 0 1 6,.count,.count,.count,.tri 0 1 6,.count,.count,.count,.tri 0 1 6,.count,.count,.count,.tri 0 1 6,.count,.count,.count,.tri 0 1 6,.count,.count,.count,.tri 0 1 6,.count,.count,.count,.tri 0 1 6,.count,.count,.count,.tri 0 1 6,.count,.count,.count,.tri 0 1 6,.count,.count,.count,.tri 0 1 6,.count,.count,.count,.tri 0 1 6,.count,.count,.count,.tri 0 1 6,.count,.count,.count,.tri 0 1 6],
    #[.count,.count,.count,.tri 0 1 6,.count,.tri 0 2 6,.count,.tri 0 1 6,.count,.count,.count,.tri 0 1 6,.count,.tri 0 2 6,.count,.tri 0 1 6,.count,.count,.count,.tri 0 1 6,.count,.tri 0 2 6,.count,.tri 0 1 6,.count,.count,.count,.tri 0 1 6,.count,.tri 0 2 6,.count,.tri 0 1 6,.count,.count,.count,.tri 0 1 6,.count,.tri 0 2 6,.count,.tri 0 1 6,.count,.count,.count,.tri 0 1 6,.count,.tri 0 2 6,.count,.tri 0 1 6,.count,.count,.count,.tri 0 1 6,.count,.tri 0 2 6,.count,.tri 0 1 6,.count,.count,.count,.tri 0 1 6,.count,.tri 0 2 6,.count,.tri 0 1 6],
    #[.count,.count,.count,.tri 0 1 6,.count,.tri 0 2 6,.count,.tri 0 1 6,.count,.tri 0 3 6,.count,.tri 0 1 6,.count,.tri 0 2 6,.count,.tri 0 1 6,.count,.count,.count,.tri 0 1 6,.count,.tri 0 2 6,.count,.tri 0 1 6,.count,.tri 0 3 6,.count,.tri 0 1 6,.count,.tri 0 2 6,.count,.tri 0 1 6,.count,.count,.count,.tri 0 1 6,.count,.tri 0 2 6,.count,.tri 0 1 6,.count,.tri 0 3 6,.count,.tri 0 1 6,.count,.tri 0 2 6,.count,.tri 0 1 6,.count,.count,.count,.tri 0 1 6,.count,.tri 0 2 6,.count,.tri 0 1 6,.count,.tri 0 3 6,.count,.tri 0 1 6,.count,.tri 0 2 6,.count,.tri 0 1 6],
    #[.count,.count,.count,.count,.count,.count,.tri 1 2 6,.tri 1 2 6,.count,.tri 0 3 6,.count,.tri 0 3 6,.count,.tri 0 3 6,.tri 1 2 6,.tri 0 3 6,.count,.count,.count,.count,.count,.count,.tri 1 2 6,.tri 1 2 6,.count,.tri 0 3 6,.count,.tri 0 3 6,.count,.tri 0 3 6,.tri 1 2 6,.tri 0 3 6,.count,.count,.count,.count,.count,.count,.tri 1 2 6,.tri 1 2 6,.count,.tri 0 3 6,.count,.tri 0 3 6,.count,.tri 0 3 6,.tri 1 2 6,.tri 0 3 6,.count,.count,.count,.count,.count,.count,.tri 1 2 6,.tri 1 2 6,.count,.tri 0 3 6,.count,.tri 0 3 6,.count,.tri 0 3 6,.tri 1 2 6,.tri 0 3 6],
    #[.count,.count,.count,.tri 0 1 6,.count,.count,.tri 1 2 6,.tri 0 1 6,.count,.tri 0 3 6,.count,.tri 0 1 6,.count,.tri 0 3 6,.tri 1 2 6,.tri 0 1 6,.count,.count,.count,.tri 0 1 6,.count,.count,.tri 1 2 6,.tri 0 1 6,.count,.tri 0 3 6,.count,.tri 0 1 6,.count,.tri 0 3 6,.tri 1 2 6,.tri 0 1 6,.count,.count,.count,.tri 0 1 6,.count,.count,.tri 1 2 6,.tri 0 1 6,.count,.tri 0 3 6,.count,.tri 0 1 6,.count,.tri 0 3 6,.tri 1 2 6,.tri 0 1 6,.count,.count,.count,.tri 0 1 6,.count,.count,.tri 1 2 6,.tri 0 1 6,.count,.tri 0 3 6,.count,.tri 0 1 6,.count,.tri 0 3 6,.tri 1 2 6,.tri 0 1 6],
    #[.count,.count,.count,.count,.count,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.count,.tri 0 3 6,.tri 1 3 6,.tri 0 3 6,.count,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.count,.count,.count,.count,.count,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.count,.tri 0 3 6,.tri 1 3 6,.tri 0 3 6,.count,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.count,.count,.count,.count,.count,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.count,.tri 0 3 6,.tri 1 3 6,.tri 0 3 6,.count,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.count,.count,.count,.count,.count,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.count,.tri 0 3 6,.tri 1 3 6,.tri 0 3 6,.count,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6],
    #[.count,.count,.count,.tri 0 1 6,.count,.tri 0 2 6,.count,.tri 0 1 6,.count,.tri 0 3 6,.count,.tri 0 1 6,.count,.tri 0 2 6,.count,.tri 0 1 6,.count,.tri 0 4 6,.count,.tri 0 1 6,.count,.tri 0 2 6,.count,.tri 0 1 6,.count,.tri 0 3 6,.count,.tri 0 1 6,.count,.tri 0 2 6,.count,.tri 0 1 6,.count,.count,.count,.tri 0 1 6,.count,.tri 0 2 6,.count,.tri 0 1 6,.count,.tri 0 3 6,.count,.tri 0 1 6,.count,.tri 0 2 6,.count,.tri 0 1 6,.count,.tri 0 4 6,.count,.tri 0 1 6,.count,.tri 0 2 6,.count,.tri 0 1 6,.count,.tri 0 3 6,.count,.tri 0 1 6,.count,.tri 0 2 6,.good 5 135,.tri 0 1 6],
    #[.count,.count,.count,.count,.count,.count,.tri 1 2 6,.tri 1 2 6,.count,.tri 0 3 6,.count,.tri 0 3 6,.count,.tri 0 3 6,.tri 1 2 6,.tri 0 3 6,.count,.tri 0 4 6,.count,.tri 0 4 6,.count,.tri 0 4 6,.tri 1 2 6,.tri 0 4 6,.count,.tri 0 3 6,.count,.tri 0 3 6,.count,.tri 0 3 6,.tri 1 2 6,.tri 0 3 6,.count,.count,.count,.count,.count,.count,.tri 1 2 6,.tri 1 2 6,.count,.tri 0 3 6,.count,.tri 0 3 6,.count,.tri 0 3 6,.tri 1 2 6,.tri 0 3 6,.count,.tri 0 4 6,.count,.tri 0 4 6,.count,.tri 0 4 6,.tri 1 2 6,.tri 0 4 6,.count,.tri 0 3 6,.count,.tri 0 3 6,.count,.tri 0 3 6,.tri 1 2 6,.tri 0 3 6],
    #[.count,.count,.count,.tri 0 1 6,.count,.count,.tri 1 2 6,.tri 0 1 6,.count,.tri 0 3 6,.count,.tri 0 1 6,.count,.tri 0 3 6,.tri 1 2 6,.tri 0 1 6,.count,.tri 0 4 6,.count,.tri 0 1 6,.count,.tri 0 4 6,.tri 1 2 6,.tri 0 1 6,.count,.tri 0 3 6,.count,.tri 0 1 6,.count,.tri 0 3 6,.tri 1 2 6,.tri 0 1 6,.count,.count,.count,.tri 0 1 6,.count,.count,.tri 1 2 6,.tri 0 1 6,.count,.tri 0 3 6,.count,.tri 0 1 6,.count,.tri 0 3 6,.tri 1 2 6,.tri 0 1 6,.count,.tri 0 4 6,.count,.tri 0 1 6,.count,.tri 0 4 6,.tri 1 2 6,.tri 0 1 6,.count,.tri 0 3 6,.count,.tri 0 1 6,.count,.tri 0 3 6,.tri 1 2 6,.tri 0 1 6],
    #[.count,.count,.count,.count,.count,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.count,.count,.tri 1 3 6,.tri 1 3 6,.count,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.count,.tri 0 4 6,.count,.tri 0 4 6,.count,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.count,.tri 0 4 6,.tri 1 3 6,.tri 0 4 6,.count,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.count,.count,.count,.count,.count,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.count,.count,.tri 1 3 6,.tri 1 3 6,.count,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.count,.tri 0 4 6,.count,.tri 0 4 6,.count,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.count,.tri 0 4 6,.tri 1 3 6,.tri 0 4 6,.count,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6],
    #[.count,.count,.count,.count,.count,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.count,.tri 0 3 6,.tri 1 3 6,.tri 0 3 6,.count,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.count,.tri 0 4 6,.count,.tri 0 4 6,.count,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.count,.tri 0 3 6,.tri 1 3 6,.tri 0 3 6,.count,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.count,.count,.count,.count,.count,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.count,.tri 0 3 6,.tri 1 3 6,.tri 0 3 6,.count,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.count,.tri 0 4 6,.count,.tri 0 4 6,.count,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.count,.tri 0 3 6,.tri 1 3 6,.tri 0 3 6,.good 0 136,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6],
    #[.count,.count,.count,.count,.count,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.count,.tri 0 3 6,.tri 1 3 6,.tri 0 3 6,.count,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.count,.tri 0 4 6,.tri 1 4 6,.tri 0 4 6,.count,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.count,.tri 0 3 6,.tri 1 3 6,.tri 0 3 6,.good 8 137,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.count,.count,.count,.good 6 138,.count,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.count,.tri 0 3 6,.tri 1 3 6,.tri 0 3 6,.good 9 139,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.count,.tri 0 4 6,.tri 1 4 6,.tri 0 4 6,.good 9 140,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.good 9 141,.tri 0 3 6,.tri 1 3 6,.tri 0 3 6,.count,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6],
    #[.count,.count,.count,.count,.count,.count,.tri 1 2 6,.tri 1 2 6,.count,.tri 0 3 6,.count,.tri 0 3 6,.tri 2 3 6,.tri 0 3 6,.tri 1 2 6,.tri 0 3 6,.count,.tri 0 4 6,.tri 1 4 6,.tri 0 4 6,.count,.tri 0 4 6,.tri 1 2 6,.tri 0 4 6,.count,.tri 0 3 6,.tri 1 4 6,.tri 0 3 6,.tri 2 3 6,.tri 0 3 6,.tri 1 2 6,.tri 0 3 6,.count,.count,.count,.count,.count,.count,.tri 1 2 6,.tri 1 2 6,.count,.tri 0 3 6,.count,.tri 0 3 6,.tri 2 3 6,.tri 0 3 6,.tri 1 2 6,.tri 0 3 6,.count,.tri 0 4 6,.tri 1 4 6,.tri 0 4 6,.count,.tri 0 4 6,.tri 1 2 6,.tri 0 4 6,.count,.tri 0 3 6,.tri 1 4 6,.tri 0 3 6,.tri 2 3 6,.tri 0 3 6,.tri 1 2 6,.tri 0 3 6],
    #[.count,.count,.count,.tri 0 1 6,.count,.tri 0 2 6,.count,.tri 0 1 6,.count,.tri 0 3 6,.count,.tri 0 1 6,.count,.tri 0 2 6,.count,.tri 0 1 6,.count,.tri 0 4 6,.count,.tri 0 1 6,.count,.tri 0 2 6,.count,.tri 0 1 6,.count,.tri 0 3 6,.count,.tri 0 1 6,.count,.tri 0 2 6,.good 5 0,.tri 0 1 6,.count,.tri 0 5 6,.count,.tri 0 1 6,.count,.tri 0 2 6,.count,.tri 0 1 6,.count,.tri 0 3 6,.count,.tri 0 1 6,.count,.tri 0 2 6,.good 5 93,.tri 0 1 6,.count,.tri 0 4 6,.count,.tri 0 1 6,.count,.tri 0 2 6,.good 5 142,.tri 0 1 6,.count,.tri 0 3 6,.good 5 143,.tri 0 1 6,.good 5 144,.tri 0 2 6,.count,.tri 0 1 6],
    #[.count,.count,.count,.count,.count,.count,.tri 1 2 6,.tri 1 2 6,.count,.tri 0 3 6,.count,.tri 0 3 6,.count,.tri 0 3 6,.tri 1 2 6,.tri 0 3 6,.count,.tri 0 4 6,.count,.tri 0 4 6,.count,.tri 0 4 6,.tri 1 2 6,.tri 0 4 6,.count,.tri 0 3 6,.count,.tri 0 3 6,.count,.tri 0 3 6,.tri 1 2 6,.tri 0 3 6,.count,.tri 0 5 6,.count,.tri 0 5 6,.count,.tri 0 5 6,.tri 1 2 6,.tri 0 5 6,.count,.tri 0 3 6,.count,.tri 0 3 6,.count,.tri 0 3 6,.tri 1 2 6,.tri 0 3 6,.count,.tri 0 4 6,.count,.tri 0 4 6,.count,.tri 0 4 6,.tri 1 2 6,.tri 0 4 6,.count,.tri 0 3 6,.count,.tri 0 3 6,.count,.tri 0 3 6,.tri 1 2 6,.tri 0 3 6],
    #[.count,.count,.count,.tri 0 1 6,.count,.count,.tri 1 2 6,.tri 0 1 6,.count,.tri 0 3 6,.count,.tri 0 1 6,.count,.tri 0 3 6,.tri 1 2 6,.tri 0 1 6,.count,.tri 0 4 6,.count,.tri 0 1 6,.count,.tri 0 4 6,.tri 1 2 6,.tri 0 1 6,.count,.tri 0 3 6,.count,.tri 0 1 6,.count,.tri 0 3 6,.tri 1 2 6,.tri 0 1 6,.count,.tri 0 5 6,.count,.tri 0 1 6,.count,.tri 0 5 6,.tri 1 2 6,.tri 0 1 6,.count,.tri 0 3 6,.count,.tri 0 1 6,.count,.tri 0 3 6,.tri 1 2 6,.tri 0 1 6,.count,.tri 0 4 6,.count,.tri 0 1 6,.count,.tri 0 4 6,.tri 1 2 6,.tri 0 1 6,.count,.tri 0 3 6,.good 6 145,.tri 0 1 6,.good 7 146,.tri 0 3 6,.tri 1 2 6,.tri 0 1 6],
    #[.count,.count,.count,.count,.count,.count,.tri 1 2 6,.tri 1 2 6,.count,.count,.tri 1 3 6,.tri 1 3 6,.count,.count,.tri 1 2 6,.tri 1 2 6,.count,.tri 0 4 6,.count,.tri 0 4 6,.count,.tri 0 4 6,.tri 1 2 6,.tri 0 4 6,.count,.tri 0 4 6,.tri 1 3 6,.tri 0 4 6,.count,.tri 0 4 6,.tri 1 2 6,.tri 0 4 6,.count,.tri 0 5 6,.count,.tri 0 5 6,.count,.tri 0 5 6,.tri 1 2 6,.tri 0 5 6,.count,.tri 0 5 6,.tri 1 3 6,.tri 0 5 6,.count,.tri 0 5 6,.tri 1 2 6,.tri 0 5 6,.count,.tri 0 4 6,.count,.tri 0 4 6,.count,.tri 0 4 6,.tri 1 2 6,.tri 0 4 6,.count,.tri 0 4 6,.tri 1 3 6,.tri 0 4 6,.count,.tri 0 4 6,.tri 1 2 6,.tri 0 4 6],
    #[.count,.count,.count,.tri 0 1 6,.count,.count,.tri 1 2 6,.tri 0 1 6,.count,.count,.tri 1 3 6,.tri 0 1 6,.count,.count,.tri 1 2 6,.tri 0 1 6,.count,.tri 0 4 6,.count,.tri 0 1 6,.count,.tri 0 4 6,.tri 1 2 6,.tri 0 1 6,.count,.tri 0 4 6,.tri 1 3 6,.tri 0 1 6,.count,.tri 0 4 6,.tri 1 2 6,.tri 0 1 6,.count,.tri 0 5 6,.count,.tri 0 1 6,.count,.tri 0 5 6,.tri 1 2 6,.tri 0 1 6,.count,.tri 0 5 6,.tri 1 3 6,.tri 0 1 6,.count,.tri 0 5 6,.tri 1 2 6,.tri 0 1 6,.count,.tri 0 4 6,.count,.tri 0 1 6,.count,.tri 0 4 6,.tri 1 2 6,.tri 0 1 6,.count,.tri 0 4 6,.tri 1 3 6,.tri 0 1 6,.good 2 147,.tri 0 4 6,.tri 1 2 6,.tri 0 1 6],
    #[.count,.count,.count,.count,.count,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.count,.count,.tri 1 3 6,.tri 1 3 6,.count,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.count,.tri 0 4 6,.count,.tri 0 4 6,.count,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.count,.tri 0 4 6,.tri 1 3 6,.tri 0 4 6,.count,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.count,.tri 0 5 6,.count,.tri 0 5 6,.count,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.count,.tri 0 5 6,.tri 1 3 6,.tri 0 5 6,.count,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.count,.tri 0 4 6,.count,.tri 0 4 6,.count,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.count,.tri 0 4 6,.tri 1 3 6,.tri 0 4 6,.good 1 148,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6],
    #[.count,.count,.count,.count,.count,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.count,.tri 0 3 6,.tri 1 3 6,.tri 0 3 6,.count,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.count,.tri 0 4 6,.count,.tri 0 4 6,.count,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.count,.tri 0 3 6,.tri 1 3 6,.tri 0 3 6,.good 0 149,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.count,.tri 0 5 6,.count,.tri 0 5 6,.count,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.count,.tri 0 3 6,.tri 1 3 6,.tri 0 3 6,.good 0 150,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.count,.tri 0 4 6,.good 2 144,.tri 0 4 6,.good 1 151,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.good 1 152,.tri 0 3 6,.tri 1 3 6,.tri 0 3 6,.count,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6],
    #[.count,.count,.count,.count,.count,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.count,.tri 0 3 6,.tri 1 3 6,.tri 0 3 6,.count,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.count,.count,.tri 1 4 6,.tri 1 4 6,.count,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.count,.tri 0 3 6,.tri 1 3 6,.tri 0 3 6,.good 9 153,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.count,.tri 0 5 6,.count,.tri 0 5 6,.count,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.count,.tri 0 3 6,.tri 1 3 6,.tri 0 3 6,.good 9 154,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.count,.tri 0 5 6,.tri 1 4 6,.tri 0 5 6,.good 10 155,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.good 10 156,.tri 0 3 6,.tri 1 3 6,.tri 0 3 6,.count,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6],
    #[.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.tri 2 3 6,.tri 2 3 6,.tri 2 3 6,.tri 2 3 6,.count,.count,.tri 1 4 6,.tri 1 4 6,.count,.count,.tri 1 4 6,.tri 1 4 6,.count,.count,.tri 1 4 6,.tri 1 4 6,.tri 2 3 6,.tri 2 3 6,.tri 1 4 6,.tri 1 4 6,.count,.tri 0 5 6,.count,.tri 0 5 6,.count,.tri 0 5 6,.count,.tri 0 5 6,.count,.tri 0 5 6,.count,.tri 0 5 6,.tri 2 3 6,.tri 0 5 6,.tri 2 3 6,.tri 0 5 6,.count,.tri 0 5 6,.tri 1 4 6,.tri 0 5 6,.count,.tri 0 5 6,.tri 1 4 6,.tri 0 5 6,.count,.tri 0 5 6,.tri 1 4 6,.tri 0 5 6,.tri 2 3 6,.tri 0 5 6,.tri 1 4 6,.tri 0 5 6],
    #[.count,.count,.count,.tri 0 1 6,.count,.count,.count,.tri 0 1 6,.count,.count,.count,.tri 0 1 6,.tri 2 3 6,.tri 2 3 6,.tri 2 3 6,.tri 0 1 6,.count,.count,.tri 1 4 6,.tri 0 1 6,.count,.count,.tri 1 4 6,.tri 0 1 6,.count,.count,.tri 1 4 6,.tri 0 1 6,.tri 2 3 6,.tri 2 3 6,.tri 1 4 6,.tri 0 1 6,.count,.tri 0 5 6,.count,.tri 0 1 6,.count,.tri 0 5 6,.count,.tri 0 1 6,.count,.tri 0 5 6,.count,.tri 0 1 6,.tri 2 3 6,.tri 0 5 6,.tri 2 3 6,.tri 0 1 6,.count,.tri 0 5 6,.tri 1 4 6,.tri 0 1 6,.count,.tri 0 5 6,.tri 1 4 6,.tri 0 1 6,.count,.tri 0 5 6,.tri 1 4 6,.tri 0 1 6,.tri 2 3 6,.tri 0 5 6,.tri 1 4 6,.tri 0 1 6],
    #[.count,.count,.count,.tri 0 1 6,.count,.tri 0 2 6,.count,.tri 0 1 6,.count,.count,.count,.tri 0 1 6,.tri 2 3 6,.tri 0 2 6,.tri 2 3 6,.tri 0 1 6,.count,.count,.tri 1 4 6,.tri 0 1 6,.count,.tri 0 2 6,.tri 1 4 6,.tri 0 1 6,.count,.count,.tri 1 4 6,.tri 0 1 6,.tri 2 3 6,.tri 0 2 6,.tri 1 4 6,.tri 0 1 6,.count,.tri 0 5 6,.count,.tri 0 1 6,.count,.tri 0 2 6,.count,.tri 0 1 6,.count,.tri 0 5 6,.count,.tri 0 1 6,.tri 2 3 6,.tri 0 2 6,.tri 2 3 6,.tri 0 1 6,.count,.tri 0 5 6,.tri 1 4 6,.tri 0 1 6,.count,.tri 0 2 6,.tri 1 4 6,.tri 0 1 6,.count,.tri 0 5 6,.tri 1 4 6,.tri 0 1 6,.tri 2 3 6,.tri 0 2 6,.tri 1 4 6,.tri 0 1 6],
    #[.count,.count,.count,.count,.count,.count,.tri 1 2 6,.tri 1 2 6,.count,.tri 0 3 6,.count,.tri 0 3 6,.tri 2 3 6,.tri 0 3 6,.tri 1 2 6,.tri 0 3 6,.count,.count,.tri 1 4 6,.tri 1 4 6,.count,.count,.tri 1 2 6,.tri 1 2 6,.count,.tri 0 3 6,.tri 1 4 6,.tri 0 3 6,.tri 2 3 6,.tri 0 3 6,.tri 1 2 6,.tri 0 3 6,.count,.tri 0 5 6,.count,.tri 0 5 6,.count,.tri 0 5 6,.tri 1 2 6,.tri 0 5 6,.count,.tri 0 3 6,.count,.tri 0 3 6,.tri 2 3 6,.tri 0 3 6,.tri 1 2 6,.tri 0 3 6,.count,.tri 0 5 6,.tri 1 4 6,.tri 0 5 6,.count,.tri 0 5 6,.tri 1 2 6,.tri 0 5 6,.count,.tri 0 3 6,.tri 1 4 6,.tri 0 3 6,.tri 2 3 6,.tri 0 3 6,.tri 1 2 6,.tri 0 3 6],
    #[.count,.count,.count,.tri 0 1 6,.count,.count,.tri 1 2 6,.tri 0 1 6,.count,.tri 0 3 6,.count,.tri 0 1 6,.tri 2 3 6,.tri 0 3 6,.tri 1 2 6,.tri 0 1 6,.count,.count,.tri 1 4 6,.tri 0 1 6,.count,.good 0 157,.tri 1 2 6,.tri 0 1 6,.count,.tri 0 3 6,.tri 1 4 6,.tri 0 1 6,.tri 2 3 6,.tri 0 3 6,.tri 1 2 6,.tri 0 1 6,.count,.tri 0 5 6,.count,.tri 0 1 6,.count,.tri 0 5 6,.tri 1 2 6,.tri 0 1 6,.count,.tri 0 3 6,.good 0 158,.tri 0 1 6,.tri 2 3 6,.tri 0 3 6,.tri 1 2 6,.tri 0 1 6,.count,.tri 0 5 6,.tri 1 4 6,.tri 0 1 6,.good 4 159,.tri 0 5 6,.tri 1 2 6,.tri 0 1 6,.good 4 160,.tri 0 3 6,.tri 1 4 6,.tri 0 1 6,.tri 2 3 6,.tri 0 3 6,.tri 1 2 6,.tri 0 1 6],
    #[.count,.count,.count,.good 5 161,.count,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.count,.tri 0 3 6,.tri 1 3 6,.tri 0 3 6,.good 0 144,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.count,.tri 0 4 6,.tri 1 4 6,.tri 0 4 6,.good 0 162,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.good 0 163,.tri 0 3 6,.tri 1 3 6,.tri 0 3 6,.count,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.count,.tri 0 5 6,.good 7 144,.tri 0 5 6,.good 1 144,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.good 1 164,.tri 0 3 6,.tri 1 3 6,.tri 0 3 6,.count,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.good 1 165,.tri 0 4 6,.tri 1 4 6,.tri 0 4 6,.count,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.count,.tri 0 3 6,.tri 1 3 6,.tri 0 3 6,.count,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6],
    #[.count,.count,.count,.count,.count,.count,.tri 1 2 6,.tri 1 2 6,.count,.tri 0 3 6,.count,.tri 0 3 6,.tri 2 3 6,.tri 0 3 6,.tri 1 2 6,.tri 0 3 6,.count,.tri 0 4 6,.tri 1 4 6,.tri 0 4 6,.count,.tri 0 4 6,.tri 1 2 6,.tri 0 4 6,.count,.tri 0 3 6,.tri 1 4 6,.tri 0 3 6,.tri 2 3 6,.tri 0 3 6,.tri 1 2 6,.tri 0 3 6,.count,.tri 0 5 6,.count,.tri 0 5 6,.count,.tri 0 5 6,.tri 1 2 6,.tri 0 5 6,.count,.tri 0 3 6,.good 4 166,.tri 0 3 6,.tri 2 3 6,.tri 0 3 6,.tri 1 2 6,.tri 0 3 6,.count,.tri 0 4 6,.tri 1 4 6,.tri 0 4 6,.good 4 167,.tri 0 4 6,.tri 1 2 6,.tri 0 4 6,.good 3 168,.tri 0 3 6,.tri 1 4 6,.tri 0 3 6,.tri 2 3 6,.tri 0 3 6,.tri 1 2 6,.tri 0 3 6],
    #[.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.tri 1 3 6,.tri 1 3 6,.tri 2 3 6,.tri 2 3 6,.tri 1 3 6,.tri 1 3 6,.count,.count,.tri 1 4 6,.tri 1 4 6,.tri 2 4 6,.tri 2 4 6,.tri 1 4 6,.tri 1 4 6,.count,.count,.tri 1 3 6,.tri 1 3 6,.tri 2 3 6,.tri 2 3 6,.tri 1 3 6,.tri 1 3 6,.count,.tri 0 5 6,.count,.tri 0 5 6,.count,.tri 0 5 6,.count,.tri 0 5 6,.count,.tri 0 5 6,.tri 1 3 6,.tri 0 5 6,.tri 2 3 6,.tri 0 5 6,.tri 1 3 6,.tri 0 5 6,.count,.tri 0 5 6,.tri 1 4 6,.tri 0 5 6,.tri 2 4 6,.tri 0 5 6,.tri 1 4 6,.tri 0 5 6,.count,.tri 0 5 6,.tri 1 3 6,.tri 0 5 6,.tri 2 3 6,.tri 0 5 6,.tri 1 3 6,.tri 0 5 6],
    #[.count,.count,.count,.tri 0 1 6,.count,.count,.count,.tri 0 1 6,.count,.count,.tri 1 3 6,.tri 0 1 6,.tri 2 3 6,.tri 2 3 6,.tri 1 3 6,.tri 0 1 6,.count,.count,.tri 1 4 6,.tri 0 1 6,.tri 2 4 6,.tri 2 4 6,.tri 1 4 6,.tri 0 1 6,.count,.good 9 169,.tri 1 3 6,.tri 0 1 6,.tri 2 3 6,.tri 2 3 6,.tri 1 3 6,.tri 0 1 6,.count,.tri 0 5 6,.count,.tri 0 1 6,.count,.tri 0 5 6,.good 1 170,.tri 0 1 6,.count,.tri 0 5 6,.tri 1 3 6,.tri 0 1 6,.tri 2 3 6,.tri 0 5 6,.tri 1 3 6,.tri 0 1 6,.count,.tri 0 5 6,.tri 1 4 6,.tri 0 1 6,.tri 2 4 6,.tri 0 5 6,.tri 1 4 6,.tri 0 1 6,.good 3 169,.tri 0 5 6,.tri 1 3 6,.tri 0 1 6,.tri 2 3 6,.tri 0 5 6,.tri 1 3 6,.tri 0 1 6],
    #[.count,.count,.count,.tri 0 1 6,.count,.tri 0 2 6,.good 6 171,.tri 0 1 6,.count,.good 0 172,.tri 1 3 6,.tri 0 1 6,.tri 2 3 6,.tri 0 2 6,.tri 1 3 6,.tri 0 1 6,.count,.good 0 173,.tri 1 4 6,.tri 0 1 6,.tri 2 4 6,.tri 0 2 6,.tri 1 4 6,.tri 0 1 6,.good 9 174,.count,.tri 1 3 6,.tri 0 1 6,.tri 2 3 6,.tri 0 2 6,.tri 1 3 6,.tri 0 1 6,.count,.tri 0 5 6,.good 1 171,.tri 0 1 6,.good 1 175,.tri 0 2 6,.count,.tri 0 1 6,.good 3 87,.tri 0 5 6,.tri 1 3 6,.tri 0 1 6,.tri 2 3 6,.tri 0 2 6,.tri 1 3 6,.tri 0 1 6,.good 3 176,.tri 0 5 6,.tri 1 4 6,.tri 0 1 6,.tri 2 4 6,.tri 0 2 6,.tri 1 4 6,.tri 0 1 6,.count,.tri 0 5 6,.tri 1 3 6,.tri 0 1 6,.tri 2 3 6,.tri 0 2 6,.tri 1 3 6,.tri 0 1 6],
    #[.count,.good 5 149,.good 5 177,.count,.good 6 144,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.good 6 164,.tri 0 3 6,.tri 1 3 6,.tri 0 3 6,.count,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.good 6 165,.tri 0 4 6,.tri 1 4 6,.tri 0 4 6,.count,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.count,.tri 0 3 6,.tri 1 3 6,.tri 0 3 6,.count,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.good 6 96,.tri 0 5 6,.tri 1 5 6,.tri 0 5 6,.count,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.count,.tri 0 3 6,.tri 1 3 6,.tri 0 3 6,.count,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.count,.tri 0 4 6,.tri 1 4 6,.tri 0 4 6,.count,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6,.count,.tri 0 3 6,.tri 1 3 6,.tri 0 3 6,.count,.tri 0 2 6,.tri 1 2 6,.tri 0 2 6],
    #[.count,.count,.count,.good 7 178,.count,.good 2 179,.tri 1 2 6,.tri 1 2 6,.count,.tri 0 3 6,.good 2 180,.tri 0 3 6,.tri 2 3 6,.tri 0 3 6,.tri 1 2 6,.tri 0 3 6,.count,.tri 0 4 6,.tri 1 4 6,.tri 0 4 6,.good 4 181,.tri 0 4 6,.tri 1 2 6,.tri 0 4 6,.good 4 182,.tri 0 3 6,.tri 1 4 6,.tri 0 3 6,.tri 2 3 6,.tri 0 3 6,.tri 1 2 6,.tri 0 3 6,.count,.tri 0 5 6,.tri 1 5 6,.tri 0 5 6,.good 4 183,.tri 0 5 6,.tri 1 2 6,.tri 0 5 6,.good 4 184,.tri 0 3 6,.tri 1 5 6,.tri 0 3 6,.tri 2 3 6,.tri 0 3 6,.tri 1 2 6,.tri 0 3 6,.good 3 185,.tri 0 4 6,.tri 1 4 6,.tri 0 4 6,.count,.tri 0 4 6,.tri 1 2 6,.tri 0 4 6,.count,.tri 0 3 6,.tri 1 4 6,.tri 0 3 6,.tri 2 3 6,.tri 0 3 6,.tri 1 2 6,.tri 0 3 6],
    #[.count,.count,.count,.count,.count,.count,.count,.good 10 186,.count,.count,.tri 1 3 6,.tri 1 3 6,.tri 2 3 6,.tri 2 3 6,.tri 1 3 6,.tri 1 3 6,.count,.tri 0 4 6,.count,.tri 0 4 6,.tri 2 4 6,.tri 0 4 6,.tri 2 4 6,.tri 0 4 6,.count,.tri 0 4 6,.tri 1 3 6,.tri 0 4 6,.tri 2 3 6,.tri 0 4 6,.tri 1 3 6,.tri 0 4 6,.count,.tri 0 5 6,.tri 1 5 6,.tri 0 5 6,.count,.tri 0 5 6,.tri 1 5 6,.tri 0 5 6,.count,.tri 0 5 6,.tri 1 3 6,.tri 0 5 6,.tri 2 3 6,.tri 0 5 6,.tri 1 3 6,.tri 0 5 6,.count,.tri 0 4 6,.tri 1 5 6,.tri 0 4 6,.tri 2 4 6,.tri 0 4 6,.tri 1 5 6,.tri 0 4 6,.good 10 187,.tri 0 4 6,.tri 1 3 6,.tri 0 4 6,.tri 2 3 6,.tri 0 4 6,.tri 1 3 6,.tri 0 4 6],
    #[.count,.count,.count,.good 1 188,.count,.good 1 189,.good 10 190,.count,.count,.tri 0 3 6,.tri 1 3 6,.tri 0 3 6,.tri 2 3 6,.tri 0 3 6,.tri 1 3 6,.tri 0 3 6,.count,.tri 0 4 6,.good 4 191,.tri 0 4 6,.tri 2 4 6,.tri 0 4 6,.tri 2 4 6,.tri 0 4 6,.good 1 192,.tri 0 3 6,.tri 1 3 6,.tri 0 3 6,.tri 2 3 6,.tri 0 3 6,.tri 1 3 6,.tri 0 3 6,.count,.tri 0 5 6,.tri 1 5 6,.tri 0 5 6,.good 4 193,.tri 0 5 6,.tri 1 5 6,.tri 0 5 6,.good 1 156,.tri 0 3 6,.tri 1 3 6,.tri 0 3 6,.tri 2 3 6,.tri 0 3 6,.tri 1 3 6,.tri 0 3 6,.good 10 193,.tri 0 4 6,.tri 1 5 6,.tri 0 4 6,.tri 2 4 6,.tri 0 4 6,.tri 1 5 6,.tri 0 4 6,.count,.tri 0 3 6,.tri 1 3 6,.tri 0 3 6,.tri 2 3 6,.tri 0 3 6,.tri 1 3 6,.tri 0 3 6],
    #[.count,.good 0 194,.good 0 195,.count,.good 9 7,.count,.count,.count,.good 0 196,.tri 0 3 6,.tri 1 3 6,.tri 0 3 6,.tri 2 3 6,.tri 0 3 6,.tri 1 3 6,.tri 0 3 6,.good 0 197,.tri 0 4 6,.tri 1 4 6,.tri 0 4 6,.tri 2 4 6,.tri 0 4 6,.tri 1 4 6,.tri 0 4 6,.count,.tri 0 3 6,.tri 1 3 6,.tri 0 3 6,.tri 2 3 6,.tri 0 3 6,.tri 1 3 6,.tri 0 3 6,.good 9 198,.tri 0 5 6,.tri 1 5 6,.tri 0 5 6,.count,.tri 0 5 6,.tri 1 5 6,.tri 0 5 6,.count,.tri 0 3 6,.tri 1 3 6,.tri 0 3 6,.tri 2 3 6,.tri 0 3 6,.tri 1 3 6,.tri 0 3 6,.count,.tri 0 4 6,.tri 1 4 6,.tri 0 4 6,.tri 2 4 6,.tri 0 4 6,.tri 1 4 6,.tri 0 4 6,.count,.tri 0 3 6,.tri 1 3 6,.tri 0 3 6,.tri 2 3 6,.tri 0 3 6,.tri 1 3 6,.tri 0 3 6],
    #[.good 8 198,.count,.count,.count,.count,.count,.count,.count,.count,.tri 0 3 6,.tri 1 3 6,.tri 0 3 6,.tri 2 3 6,.tri 0 3 6,.tri 1 3 6,.tri 0 3 6,.count,.tri 0 4 6,.tri 1 4 6,.tri 0 4 6,.tri 2 4 6,.tri 0 4 6,.tri 1 4 6,.tri 0 4 6,.count,.tri 0 3 6,.tri 1 3 6,.tri 0 3 6,.tri 2 3 6,.tri 0 3 6,.tri 1 3 6,.tri 0 3 6,.count,.tri 0 5 6,.tri 1 5 6,.tri 0 5 6,.tri 2 5 6,.tri 0 5 6,.tri 1 5 6,.tri 0 5 6,.count,.tri 0 3 6,.tri 1 3 6,.tri 0 3 6,.tri 2 3 6,.tri 0 3 6,.tri 1 3 6,.tri 0 3 6,.count,.tri 0 4 6,.tri 1 4 6,.tri 0 4 6,.tri 2 4 6,.tri 0 4 6,.tri 1 4 6,.tri 0 4 6,.count,.tri 0 3 6,.tri 1 3 6,.tri 0 3 6,.tri 2 3 6,.tri 0 3 6,.tri 1 3 6,.tri 0 3 6]]]
end Erdos23AdjacentNine.NineOrbitData15
