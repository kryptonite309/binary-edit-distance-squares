import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked14 : k.sectionOK 48000000 4000000 := by native_decide
theorem part14 : k.Span 48000000 52000000 := k.section_sound checked14
#print axioms part14
end Grid91.R8
