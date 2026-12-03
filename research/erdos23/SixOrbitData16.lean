import SixCoreShapes16

/-! Witnesses for adjoining one vertex at a time. A rejected prefix records
a triangle, or, at size six only, a wrong edge count. The next module
verifies every entry against the adjacency relation. Row bits are ordered
by the existing vertex indices, starting with zero. -/
namespace Erdos23AdjacentNine.SixOrbitData16
open SixCoreShapes16 (Label)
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
  #[6219,2443,907,8587,16779,20619,24851]]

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
  | 46 => (Equiv.swap 0 5)
  | 47 => (Equiv.swap 4 5)
  | 48 => ((Equiv.swap 4 5).trans (Equiv.swap 2 3))
  | 49 => ((Equiv.swap 4 5).trans ((Equiv.swap 2 3).trans (Equiv.swap 1 2)))
  | 50 => ((Equiv.swap 4 5).trans ((Equiv.swap 2 5).trans (Equiv.swap 1 5)))
  | 51 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 5).trans ((Equiv.swap 2 5).trans ((Equiv.swap 1 5).trans (Equiv.swap 0 1)))))
  | 52 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 4).trans ((Equiv.swap 1 3).trans (Equiv.swap 0 5))))
  | 53 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 5).trans ((Equiv.swap 2 3).trans (Equiv.swap 1 2))))
  | 54 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 5).trans ((Equiv.swap 1 2).trans (Equiv.swap 0 2))))
  | 55 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 5).trans ((Equiv.swap 2 3).trans ((Equiv.swap 1 2).trans (Equiv.swap 0 1)))))
  | 56 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 5).trans ((Equiv.swap 2 3).trans ((Equiv.swap 1 3).trans (Equiv.swap 0 3)))))
  | 57 => ((Equiv.swap 4 5).trans ((Equiv.swap 2 4).trans ((Equiv.swap 1 3).trans (Equiv.swap 0 5))))
  | 58 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 4).trans ((Equiv.swap 2 4).trans ((Equiv.swap 1 3).trans (Equiv.swap 0 5)))))
  | 59 => (Equiv.swap 2 5)
  | 60 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 4).trans (Equiv.swap 2 3)))
  | 61 => ((Equiv.swap 3 4).trans (Equiv.swap 2 3))
  | 62 => ((Equiv.swap 4 5).trans (Equiv.swap 2 4))
  | 63 => (Equiv.swap 2 4)
  | 64 => ((Equiv.swap 4 5).trans ((Equiv.swap 2 4).trans (Equiv.swap 1 3)))
  | 65 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 4).trans ((Equiv.swap 2 5).trans (Equiv.swap 1 2))))
  | 66 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 5).trans ((Equiv.swap 2 5).trans (Equiv.swap 0 2))))
  | 67 => ((Equiv.swap 4 5).trans ((Equiv.swap 2 5).trans ((Equiv.swap 1 2).trans (Equiv.swap 0 1))))
  | 68 => ((Equiv.swap 3 5).trans ((Equiv.swap 2 5).trans ((Equiv.swap 1 2).trans (Equiv.swap 0 2))))
  | 69 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 4).trans ((Equiv.swap 2 4).trans (Equiv.swap 1 2))))
  | 70 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 4).trans ((Equiv.swap 2 3).trans (Equiv.swap 1 2))))
  | 71 => ((Equiv.swap 3 4).trans ((Equiv.swap 2 3).trans (Equiv.swap 1 2)))
  | 72 => ((Equiv.swap 3 4).trans (Equiv.swap 1 3))
  | 73 => ((Equiv.swap 3 5).trans ((Equiv.swap 2 3).trans (Equiv.swap 1 4)))
  | 74 => ((Equiv.swap 3 5).trans ((Equiv.swap 1 4).trans (Equiv.swap 0 1)))
  | 75 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 5).trans ((Equiv.swap 2 3).trans ((Equiv.swap 1 3).trans (Equiv.swap 0 2)))))
  | 76 => ((Equiv.swap 3 5).trans ((Equiv.swap 1 3).trans (Equiv.swap 0 3)))
  | 77 => ((Equiv.swap 4 5).trans ((Equiv.swap 3 5).trans ((Equiv.swap 2 4).trans ((Equiv.swap 1 4).trans (Equiv.swap 0 4)))))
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
    #[.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count,.count],
    #[.count,.count,.count,.tri 0 1 5,.count,.count,.count,.tri 0 1 5,.count,.count,.count,.tri 0 1 5,.count,.count,.count,.tri 0 1 5,.count,.count,.count,.tri 0 1 5,.count,.count,.count,.tri 0 1 5,.count,.count,.count,.tri 0 1 5,.count,.count,.count,.tri 0 1 5],
    #[.count,.count,.count,.tri 0 1 5,.count,.tri 0 2 5,.count,.tri 0 1 5,.count,.count,.count,.tri 0 1 5,.count,.tri 0 2 5,.count,.tri 0 1 5,.count,.count,.count,.tri 0 1 5,.count,.tri 0 2 5,.count,.tri 0 1 5,.count,.count,.count,.tri 0 1 5,.count,.tri 0 2 5,.good 0 46,.tri 0 1 5],
    #[.count,.count,.count,.tri 0 1 5,.count,.tri 0 2 5,.count,.tri 0 1 5,.count,.tri 0 3 5,.count,.tri 0 1 5,.count,.tri 0 2 5,.good 2 47,.tri 0 1 5,.count,.count,.count,.tri 0 1 5,.count,.tri 0 2 5,.good 4 47,.tri 0 1 5,.count,.tri 0 3 5,.good 4 48,.tri 0 1 5,.good 4 49,.tri 0 2 5,.count,.tri 0 1 5],
    #[.count,.count,.count,.count,.count,.count,.tri 1 2 5,.tri 1 2 5,.count,.tri 0 3 5,.count,.tri 0 3 5,.count,.tri 0 3 5,.tri 1 2 5,.tri 0 3 5,.count,.count,.count,.count,.count,.count,.tri 1 2 5,.tri 1 2 5,.count,.tri 0 3 5,.count,.tri 0 3 5,.count,.tri 0 3 5,.tri 1 2 5,.tri 0 3 5],
    #[.count,.count,.count,.tri 0 1 5,.count,.count,.tri 1 2 5,.tri 0 1 5,.count,.tri 0 3 5,.count,.tri 0 1 5,.count,.tri 0 3 5,.tri 1 2 5,.tri 0 1 5,.count,.count,.count,.tri 0 1 5,.count,.good 1 50,.tri 1 2 5,.tri 0 1 5,.count,.tri 0 3 5,.good 1 51,.tri 0 1 5,.good 5 52,.tri 0 3 5,.tri 1 2 5,.tri 0 1 5],
    #[.count,.count,.count,.good 2 53,.count,.tri 0 2 5,.tri 1 2 5,.tri 0 2 5,.count,.tri 0 3 5,.tri 1 3 5,.tri 0 3 5,.good 2 54,.tri 0 2 5,.tri 1 2 5,.tri 0 2 5,.count,.good 3 53,.good 3 55,.count,.good 3 54,.tri 0 2 5,.tri 1 2 5,.tri 0 2 5,.good 3 56,.tri 0 3 5,.tri 1 3 5,.tri 0 3 5,.count,.tri 0 2 5,.tri 1 2 5,.tri 0 2 5],
    #[.count,.count,.count,.tri 0 1 5,.count,.tri 0 2 5,.good 0 0,.tri 0 1 5,.count,.tri 0 3 5,.good 0 11,.tri 0 1 5,.good 0 13,.tri 0 2 5,.count,.tri 0 1 5,.count,.tri 0 4 5,.good 0 29,.tri 0 1 5,.good 0 31,.tri 0 2 5,.count,.tri 0 1 5,.good 0 34,.tri 0 3 5,.count,.tri 0 1 5,.count,.tri 0 2 5,.count,.tri 0 1 5],
    #[.count,.count,.count,.count,.count,.count,.tri 1 2 5,.tri 1 2 5,.count,.tri 0 3 5,.count,.tri 0 3 5,.count,.tri 0 3 5,.tri 1 2 5,.tri 0 3 5,.count,.tri 0 4 5,.count,.tri 0 4 5,.count,.tri 0 4 5,.tri 1 2 5,.tri 0 4 5,.count,.tri 0 3 5,.good 3 57,.tri 0 3 5,.good 3 58,.tri 0 3 5,.tri 1 2 5,.tri 0 3 5],
    #[.count,.count,.count,.tri 0 1 5,.count,.good 0 59,.tri 1 2 5,.tri 0 1 5,.count,.tri 0 3 5,.good 1 60,.tri 0 1 5,.good 5 61,.tri 0 3 5,.tri 1 2 5,.tri 0 1 5,.count,.tri 0 4 5,.good 1 62,.tri 0 1 5,.good 5 63,.tri 0 4 5,.tri 1 2 5,.tri 0 1 5,.good 3 64,.tri 0 3 5,.count,.tri 0 1 5,.count,.tri 0 3 5,.tri 1 2 5,.tri 0 1 5],
    #[.count,.count,.count,.good 4 65,.count,.tri 0 2 5,.tri 1 2 5,.tri 0 2 5,.count,.good 5 65,.tri 1 3 5,.tri 1 3 5,.good 3 66,.tri 0 2 5,.tri 1 2 5,.tri 0 2 5,.count,.tri 0 4 5,.good 5 67,.tri 0 4 5,.good 3 68,.tri 0 2 5,.tri 1 2 5,.tri 0 2 5,.good 6 69,.tri 0 4 5,.tri 1 3 5,.tri 0 4 5,.count,.tri 0 2 5,.tri 1 2 5,.tri 0 2 5],
    #[.count,.good 0 70,.good 4 71,.count,.good 1 71,.tri 0 2 5,.tri 1 2 5,.tri 0 2 5,.good 1 72,.tri 0 3 5,.tri 1 3 5,.tri 0 3 5,.count,.tri 0 2 5,.tri 1 2 5,.tri 0 2 5,.good 3 71,.tri 0 4 5,.count,.tri 0 4 5,.count,.tri 0 2 5,.tri 1 2 5,.tri 0 2 5,.count,.tri 0 3 5,.tri 1 3 5,.tri 0 3 5,.count,.tri 0 2 5,.tri 1 2 5,.tri 0 2 5],
    #[.good 2 71,.count,.count,.count,.count,.tri 0 2 5,.tri 1 2 5,.tri 0 2 5,.count,.tri 0 3 5,.tri 1 3 5,.tri 0 3 5,.count,.tri 0 2 5,.tri 1 2 5,.tri 0 2 5,.count,.tri 0 4 5,.tri 1 4 5,.tri 0 4 5,.count,.tri 0 2 5,.tri 1 2 5,.tri 0 2 5,.count,.tri 0 3 5,.tri 1 3 5,.tri 0 3 5,.count,.tri 0 2 5,.tri 1 2 5,.tri 0 2 5],
    #[.count,.good 5 73,.good 5 74,.count,.good 5 75,.count,.tri 1 2 5,.tri 1 2 5,.good 5 76,.tri 0 3 5,.count,.tri 0 3 5,.tri 2 3 5,.tri 0 3 5,.tri 1 2 5,.tri 0 3 5,.good 5 77,.tri 0 4 5,.tri 1 4 5,.tri 0 4 5,.count,.tri 0 4 5,.tri 1 2 5,.tri 0 4 5,.count,.tri 0 3 5,.tri 1 4 5,.tri 0 3 5,.tri 2 3 5,.tri 0 3 5,.tri 1 2 5,.tri 0 3 5]]]
end Erdos23AdjacentNine.SixOrbitData16
