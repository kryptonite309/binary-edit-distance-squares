module
public import Cover91
@[expose] public section
/- Untrusted hints. A bad page or address cannot bypass Data.lookup:
   acceptance still requires the entire state to equal the selected row. -/
namespace Grid91.Pages
set_option autoImplicit false









end Grid91.Pages

namespace Grid91.Colour
set_option autoImplicit false
theorem pages (w n len) (prices) (p d : Pages.Blocks) :
    Mirrored (Pages.make w n len prices p d) := by
  let un := (Array.range (6^w)).map fun i => (decode false w i,decode true w i)
  let arm := fun (b : Bool) (i : Nat) =>
    let pair := un.getD i ([],[])
    if b then pair.2 else pair.1
  have e (i : Nat) (b : Bool) : arm (!b) i = inv (arm b i) := by
    have eq : (un.getD i ([],[])).2 = inv (un.getD i ([],[])).1 := by
      unfold Array.getD
      split
      · rename_i h
        change un[i].2 = inv un[i].1
        unfold un
        rw [Array.getElem_map]
        exact reflected_decode _ _ false
      · rfl
    cases b
    · exact eq
    · change (un.getD i ([],[])).1 = inv (un.getD i ([],[])).2
      rw [eq]
      exact (congrArg Prod.fst (twice ((un.getD i ([],[])).1,[]))).symm
  constructor
  · intro i r
    let k := Pages.key p len i
    let t := k/6^w
    exact Prod.ext (e (t/3*6+t%3) r) (e (k%6^w) r)
  · intro s h
    have head : ((flip s).1.headD (false,0)).1 = !((s.1.headD (false,0)).1) := by
      rcases s with ⟨a,c⟩
      cases a
      · exact False.elim (h rfl)
      · rfl
    dsimp only [Pages.make]
    rw [head]
    simp only [flip,reflected]

#print axioms pages
end Grid91.Colour

namespace Grid91.Pages
open Tail
set_option autoImplicit false




theorem mirror (w n X T D B M : Nat) (prices : Array (Nat × Nat)) (p d : Blocks) :
    Colour.Mirrored (sheet w n X T D B M prices p d).d :=
  Colour.pages w n 31 prices p d

end Grid91.Pages
