import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked86 : k.sectionOK 336000000 4000000 := by native_decide
theorem part86 : k.Span 336000000 340000000 := k.section_sound checked86
#print axioms part86
end Grid91.R8
