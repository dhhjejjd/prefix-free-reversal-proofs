import ReversalFormal.BalancedBoundary

namespace ReversalFormal.ShortestCircular

-- The two-bit column is encoded by 0,1,2,3. Across the join, swap
-- the low and high bits. An edge uses the preceding/current/next columns.
def colBit (x j : Nat) := (x / 2^j) % 2
def swapCol (x : Nat) := (x%2)*2 + x/2
def swapPair (x : Nat) := 4*swapCol (x/4) + swapCol (x%4)

def permitted (x y z j : Nat) : Bool :=
  colBit y j == 0 || colBit z j + colBit x (1-j) == 1

def traceEdge (p r : Nat) : Bool :=
  p%4 == r/4 && permitted (p/4) (p%4) (r%4) 0 &&
    permitted (p/4) (p%4) (r%4) 1

def traceAdvance (v : Array Nat) : Array Nat :=
  ((List.range 16).map fun r =>
    ((List.range 16).map fun p =>
      if traceEdge p r then v[p]! else 0).sum).toArray

def initialVector (start : Nat) : Array Nat :=
  ((List.range 16).map fun q => if q=start then 1 else 0).toArray

def traceVector (q start : Nat) : Array Nat :=
  (List.range q).foldl (fun acc _ => traceAdvance acc) (initialVector start)

def twistedDiagonal (q : Nat) : List Nat :=
  (List.range 16).map fun a => (traceVector q a)[swapPair a]!

def twistedTrace (q : Nat) := (twistedDiagonal q).sum

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem twistedTrace_five : twistedTrace 5=38 := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem twistedTrace_nine : twistedTrace 9=699 := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem twistedTrace_ten : twistedTrace 10=1446 := by decide

end ReversalFormal.ShortestCircular
