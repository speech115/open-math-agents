import Residual18SpokeData
namespace Erdos23Spoke18
open Erdos23Puncture21 TriangleFreeNeighborhoodCut
def checkRule (r : Index) := decide (CutCertificate (compactGraph r) (cuts r) (charge r) 10 (15+(mode r).val))
def checkMatrix (r : Index) := (List.finRange 11).all fun i =>
  (List.finRange 11).all fun j => compactGraph r i j == ruleGraph r i j

end Erdos23Spoke18
