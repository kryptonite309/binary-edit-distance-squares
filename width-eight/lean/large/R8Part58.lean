import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked58 : k.sectionOK 224000000 4000000 := by native_decide
theorem part58 : k.Span 224000000 228000000 := k.section_sound checked58
#print axioms part58
end Grid91.R8
