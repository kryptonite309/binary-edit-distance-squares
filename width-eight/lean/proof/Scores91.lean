module
public import Extend91

/- At a fixed tail the matching letter sees exactly the old slope.
   For the other letter two adjacent slopes give an upper bound, even
   if the constraints on the two outside increments are forgotten. -/
@[expose] public section
namespace Grid91.Tail
open BinaryInput
set_option autoImplicit false


theorem listed {v} (hv : valid v) : v ∈ options := by
  obtain ⟨a,b⟩ := v
  cases a <;> simp [options,valid] at * <;> omega

namespace Sheet
variable (k : Sheet)


theorem good_fetch {t} (ok : sound t) (c) : (Book.fetch t c).1 = true := by
  simp only [sound,Bool.and_eq_true] at ok
  unfold Book.fetch
  split
  · exact ok.1.1
  · split
    · exact ok.1.2
    · exact ok.2



theorem match_eq {v} (hv : valid v) {c} (hc : -1 ≤ c ∧ c ≤ (1:Int)) :
    enter v.1 v c = v.2 := by
  simp [valid,enter,cost] at hv ⊢
  omega

theorem other {v : Letter} (hv : valid v) {c} (hc : -1 ≤ c ∧ c ≤ (1:Int))
    {h} (ne : h ≠ v.1) (t) : score t (enter h v c) ≤ higher t v.2 := by
  have e : enter h v c = v.2 ∨ enter h v c = min 1 (v.2+1) := by
    simp only [enter,cost,ite_eq_right ne,valid] at hv ⊢
    omega
  unfold higher
  rcases e with a | a <;> rw [a]
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem cap_bound (f g) {v} (hv : valid v) {a b}
    (ha : -1 ≤ a ∧ a ≤ (1:Int)) (hb : -1 ≤ b ∧ b ≤ (1:Int)) :
    score f (enter false v a) + score g (enter true v b) ≤ cap f g v := by
  apply le_trans _ (le_max_right _ _)
  cases e : v.1
  · have hm := match_eq hv ha
    rw [e] at hm
    simp only [hm,Bool.false_eq_true,↓reduceIte]
    exact add_le_add le_rfl (other hv hb (by simp [e]) g)
  · have hm := match_eq hv hb
    rw [e] at hm
    simp only [hm,↓reduceIte]
    exact add_le_add (other hv ha (by simp [e]) f) le_rfl

theorem cached_eq {s v c} (hs : fits k.d.w s) (p : 0 < k.d.w) (hr : valid (k.rim s))
    (u) (hv : valid v) (h) (hc : -1 ≤ c ∧ c ≤ 1) :
    k.book.cached (join s u v) h c = Book.fetch (k.trio s h) (enter h v c) := by
  have e : k.book.cached (join s u v) h c = k.book.step (join s u v) h c := by
    have : c = -1 ∨ c = 0 ∨ c = 1 := by omega
    rcases this with rfl | rfl | rfl <;> rfl
  rw [e,k.step_eq hs p hr u hv h hc]
  have := (range hv hc h).1
  have z : enter h v c = -1 ∨ enter h v c = 0 ∨ enter h v c = 1 := by omega
  rcases z with z | z | z <;> rw [z] <;> rfl

theorem scenarios_range {z} (hz : z ∈ scenarios) :
    (-1 ≤ z.1 ∧ z.1 ≤ 1) ∧ (-1 ≤ z.2 ∧ z.2 ≤ 1) := by
  simp only [scenarios,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem scores_ok {s v} (hs : fits k.d.w s) (p : 0 < k.d.w) (hr : valid (k.rim s))
    (u) (hv : valid v) (f : sound (k.trio s false)) (g : sound (k.trio s true)) :
    (k.book.shared (join s u v)).all Prod.fst ∧
    Book.top (k.book.shared (join s u v)) ≤ cap (k.trio s false) (k.trio s true) v := by
  rw [Book.shared_eq]
  let bound := cap (k.trio s false) (k.trio s true) v
  have eq : ∀ z ∈ k.book.scores (join s u v), z.1 ∧ z.2 ≤ bound := by
    intro z hz
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hz
    obtain ⟨a,b⟩ := scenarios_range hc
    dsimp only
    rw [k.cached_eq hs p hr u hv false a,k.cached_eq hs p hr u hv true b]
    exact ⟨(Bool.and_eq_true _ _).mpr ⟨good_fetch f _,good_fetch g _⟩,cap_bound _ _ hv a b⟩
  have bot : -(10^100) ≤ bound := le_max_left _ _
  generalize k.book.scores (join s u v) = l at *
  induction l with
  | nil => exact ⟨rfl,bot⟩
  | cons x xs ih =>
    have hx := eq x (List.mem_cons_self ..)
    have hx' := ih fun y hy => eq y (List.mem_cons_of_mem _ hy)
    exact ⟨(Bool.and_eq_true _ _).mpr ⟨hx.1,hx'.1⟩,max_le hx.2 hx'.2⟩

#print axioms scores_ok
end Sheet
end Grid91.Tail
