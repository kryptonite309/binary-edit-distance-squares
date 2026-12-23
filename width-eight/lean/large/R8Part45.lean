import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked45 : k.sectionOK 172000000 4000000 := by native_decide
theorem part45 : k.Span 172000000 176000000 := k.section_sound checked45
#print axioms part45
end Grid91.R8
