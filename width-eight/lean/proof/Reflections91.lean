module
public import Margin91

/- The extra bit is interpreted relative to the leading bit of the
   opposite core. Reversing both colours preserves the entire table. -/
@[expose] public section
namespace Grid91.Tail
open Colour
set_option autoImplicit false

def bar (a : Letter) : Letter := (!a.1,a.2)

theorem bar_bar (a) : bar (bar a) = a := by simp [bar]
theorem flip_join (s u v) : Colour.flip (join s u v) = join (Colour.flip s) (bar u) (bar v) := by
  simp [Colour.flip,join,bar,inv]

theorem front_flip (n s) : front n (Colour.flip s) = Colour.flip (front n s) := by
  simp [front,Colour.flip,inv,List.map_take]

theorem digit_flip {a : Arm} {n} (ha : a.length = n+1) :
    digit n (inv a) = bar (digit n a) := by
  have h : (a.drop n).length = 1 := by simp [ha]
  unfold digit inv
  rw [← List.map_drop]
  cases e : a.drop n with
  | nil => rw [e] at h; contradiction
  | cons => rfl

theorem shape_flip {n s} (h : shape n s) : shape n (Colour.flip s) := by
  have hs : fits (n+1) (Colour.flip s) := by simp [fits,Colour.flip,inv,h.1.1,h.1.2]
  refine ⟨hs,?_⟩
  change valid (digit n (inv s.1)) ∧ valid (digit n (inv s.2))
  rw [digit_flip h.1.1,digit_flip h.1.2]
  exact h.2

theorem tint_flip {a} (h : a ≠ []) : tint (inv a) = !tint a := by
  cases a
  · contradiction
  · rfl

theorem bits (v b : Bool) : ((!v) != (!b)) = (v != b) := by cases v <;> cases b <;> rfl

namespace Sheet
variable (k : Sheet)

theorem get_flip (m : Mirrored k.d) {s} (a : s.1 ≠ []) (b : s.2 ≠ []) (u) :
    k.get (Colour.flip s) (bar u) = k.get s u := by
  unfold get
  rw [m.lookup s a]
  simp only [Colour.flip,bar,tint_flip b,bits]

theorem read_flip (m : Mirrored k.d) (p : 0 < k.d.w) (s) :
    k.read (Colour.flip s) = k.read s := by
  unfold read
  by_cases h : shape k.d.w s
  · rw [ite_eq_left h,ite_eq_left (shape_flip h),front_flip]
    have a {l : Arm} (hl : l.length = k.d.w+1) : l.take k.d.w ≠ [] := by
      intro he
      have : (l.take k.d.w).length = 0 := by rw [he]; rfl
      rw [List.length_take,hl] at this
      omega
    change k.get (Colour.flip (front k.d.w s)) (digit k.d.w (inv s.1)) = _
    rw [digit_flip h.1.1,k.get_flip m (a h.1.1) (a h.1.2)]
  · have no : ¬shape k.d.w (Colour.flip s) := fun e =>
      h (by simpa only [twice] using shape_flip e)
    rw [ite_eq_right no,ite_eq_right h]

theorem respects (m : Mirrored k.d) (p : 0 < k.d.w) (q : priceOK k.book) : Respect k.book :=
  ⟨Nat.succ_pos _,q,fun s _ => k.read_flip m p s⟩

theorem covers_flip {s} (res : Respect k.book) (a : fits k.d.w s) (h : k.Covers s) :
    k.Covers (Colour.flip s) := by
  intro u v hu hv
  let t := join s (bar u) (bar v)
  have ht : fits k.book.w t := by simp [fits,t,join,book,a.1,a.2]
  have b := Colour.pair res t ht.1 ht.2 (h (bar u) (bar v) hu hv)
  simpa only [t,flip_join,bar_bar] using b

#print axioms respects
#print axioms covers_flip
end Sheet
end Grid91.Tail
