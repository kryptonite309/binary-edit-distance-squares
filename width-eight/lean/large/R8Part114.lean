import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked114 : k.sectionOK 448000000 333724 := by native_decide
theorem part114 : k.Span 448000000 448333724 := k.section_sound checked114
#print axioms part114
end Grid91.R8
