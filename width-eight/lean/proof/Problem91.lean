module
public import Engine91
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Unit-cost edit distance of independent uniform binary strings

At length $n$ every ordered pair of words has weight $2^{-2n}$. We count only
insertions, deletions and substitutions. The first claim identifies the limit,
and the second gives a strict lower bound for that same number.
-/
@[expose] public section
open Filter Set Topology

namespace BinaryInput

/-- Alignments of cost exactly $r$. A diagonal matches two equal letters
for free or substitutes one unequal letter for one unit. -/
inductive Align : Bits → Bits → Nat → Prop where
  | empty : Align [] [] 0
  | delete {x y : Bits} {r : Nat} (b : Bool) : Align x y r → Align (b::x) y (r+1)
  | insert {x y : Bits} {r : Nat} (b : Bool) : Align x y r → Align x (b::y) (r+1)
  | diag {x y : Bits} {r : Nat} (a b : Bool) :
      Align x y r → Align (a::x) (b::y) (r + if a=b then 0 else 1)

/-- Minimum cost over all alignments. A deletion of all letters followed by
insertion of the target word always gives an alignment. -/
noncomputable def edit (x y : Bits) : ℕ := sInf {r | Align x y r}

/-- The Cartesian square of the length-$n$ words, with order and diagonal retained. -/
def pairs (n : ℕ) := (cube n).flatMap fun x => (cube n).map fun y => (x,y)

/-- Sum of the unit edit distances of all ordered pairs. -/
noncomputable def sumDistances (n : ℕ) := ((pairs n).map fun r => edit r.1 r.2).sum
end BinaryInput

namespace Edit91
noncomputable section

/-- Expected distance under the product of two uniform distributions. -/
def mean (n : ℕ) : ℝ := (BinaryInput.sumDistances n : ℝ) / 2^(2*n)

/-- Mean distance per letter. Its value at zero does not affect the limit. -/
def rate (n : ℕ) : ℝ := mean n / n

/-- Infimum over positive lengths, identified with the limit by `converges`. -/
def C91 : ℝ := sInf (rate '' Ioi 0)

end
end Edit91
