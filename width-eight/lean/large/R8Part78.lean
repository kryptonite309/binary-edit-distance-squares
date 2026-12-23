import R8Data


namespace Grid91.R8
open Tail
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option pp.fullNames true
set_option pp.privateNames true
theorem checked78 : k.sectionOK 304000000 4000000 := by native_decide
theorem part78 : k.Span 304000000 308000000 := k.section_sound checked78
#print axioms part78
end Grid91.R8
