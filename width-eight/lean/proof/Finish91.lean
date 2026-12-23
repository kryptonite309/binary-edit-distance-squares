module
public import Packed91
public import Theory91
@[expose] public section
namespace Grid91.Tail.Sheet
set_option autoImplicit false
variable (k : Sheet)

theorem conclusion (m : Colour.Mirrored k.d) {n} (start : k.ready n) (span : k.Span 0 n)
    (posD : 0 < k.D) (posT : 0 < k.T) (le : k.T ≤ k.D) {p q : Nat} (hq : 0 < q)
    (price : k.D^(2*q)*k.D^p < k.X^(2*q)*k.T^p) : (p:ℝ)/q < Edit91.C91 :=
  (k.complete m start span).conclusion ⟨posD,posT,le⟩ hq price

#print axioms conclusion
end Grid91.Tail.Sheet
