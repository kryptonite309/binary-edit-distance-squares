module
public import Mirror91

/- Extend a checked core by one letter on each arm. The table may depend
   on the extra letter of the first arm, but not on that of the second. -/
@[expose] public section
namespace Grid91.Tail
open BinaryInput
set_option autoImplicit false





namespace Sheet
variable (k : Sheet)

/- The address is always checked by Data.lookup, which compares both arms.
   The amount function is total. A malformed address cannot certify a row. -/



theorem take_last {a : Arm} {n} (h : a.length = n) (u : Letter) :
    (a ++ [u]).take n = a := by subst n; simp

theorem digit_last {a : Arm} {n} (h : a.length = n) (u : Letter) :
    digit n (a ++ [u]) = u := by subst n; simp [digit]

theorem read_join {s u v} (hs : fits k.d.w s) (hu : valid u) (hv : valid v) :
    k.book.lookup (join s u v) = k.get s u := by
  change k.read (join s u v) = _
  simp [read,shape,join,front,fits,hs.1,hs.2,take_last hs.1,take_last hs.2,
    digit_last hs.1,digit_last hs.2,hu,hv]

theorem split_arm (a : Arm) {n} (ha : a.length = n+1) :
    a.take n ++ [digit n a] = a := by
  have h : (a.drop n).length = 1 := by simp [ha]
  have e : [digit n a] = a.drop n := by
    unfold digit
    cases he : a.drop n with
    | nil => rw [he] at h; contradiction
    | cons x xs =>
      rw [he] at h
      have : xs = [] := List.length_eq_zero_iff.mp (by simpa using h)
      rw [this]; rfl
  rw [e,List.take_append_drop]

theorem known {t} (h : k.book.known t) :
    ∃ s u v, t = join s u v ∧ valid u ∧ valid v ∧ (k.d.lookup s).isSome := by
  change (k.read t).isSome = true at h
  unfold read at h
  split at h
  · rename_i e
    exact ⟨front k.d.w t,digit k.d.w t.1,digit k.d.w t.2,
      Prod.ext (split_arm _ e.1.1).symm (split_arm _ e.1.2).symm,
      e.2.1,e.2.2,by simpa only [get,Option.isSome_map] using h⟩
  · contradiction



theorem range {v : Letter} (hv : valid v) {c : Int} (hc : -1 ≤ c ∧ c ≤ 1) (h) :
    (-1 ≤ enter h v c ∧ enter h v c ≤ 1) ∧ valid (carry h v c) := by
  simp only [valid,carry,enter,cost] at hv ⊢
  split <;> omega

theorem slide_join (a : Arm) (v : Letter) (h c) :
    slide h c (a ++ [v]) =
      ((slide h (enter h v c) a).1,(slide h (enter h v c) a).2 ++ [carry h v c]) := by
  induction a with
  | nil => rfl
  | cons x a ih => simp only [List.cons_append,slide,ih]

theorem line_length (a : Arm) (h c) : (slide h c a).2.length = a.length := by
  induction a with
  | nil => rfl
  | cons x a ih => simp only [slide,List.length_cons,ih]


theorem tip {s : State} (a : s.1.length = k.d.w) (p : 0 < k.d.w) (h : Letter) :
    ((h::s.1).take k.d.w) ++ [k.rim s] = h::s.1 := by
  have eq : digit k.d.w (h::s.1) = k.rim s := by
    unfold rim digit
    generalize k.d.w = w at *
    cases w with
    | zero => omega
    | succ w => rfl
  rw [← eq]
  exact split_arm _ (by simp [a])

theorem move {s : State} (hs : fits k.d.w s) (p : 0 < k.d.w) (u v : Letter) (h c) :
    advance k.book.w (join s u v) h c =
      ((advance k.d.w s h (enter h v c)).1,
       join (advance k.d.w s h (enter h v c)).2 (k.rim s) (carry h v c)) := by
  change advance (k.d.w+1) _ _ _ = _
  simp only [advance,join,slide_join,List.take_succ_cons,take_last hs.1]
  have aux (x : Letter) : x::s.1 = (x::s.1).take k.d.w ++ [k.rim s] :=
    (k.tip hs.1 p x).symm
  exact congrArg (fun a => (_,a,_)) (aux _)

theorem core_fits {s} (hs : fits k.d.w s) (h c) :
    fits k.d.w (advance k.d.w s h c).2 := by
  simp [advance,fits,hs.1,hs.2,line_length]


theorem price {s} (hs : fits k.d.w s) (u v h) :
    k.book.price ((join s u v).1.map Prod.fst) h = k.book.price (s.1.map Prod.fst) h := by
  have eq : k.book.quote ((join s u v).1.map Prod.fst) = k.book.quote (s.1.map Prod.fst) := by
    have ha : s.1.take k.d.w = s.1 := List.take_of_length_le hs.1.le
    simp only [book,join,← List.map_take,take_last hs.1,ha]
  unfold Book.price
  rw [eq]

theorem step_eq {s v c} (hs : fits k.d.w s) (p : 0 < k.d.w) (hr : valid (k.rim s))
    (u) (hv : valid v) (h) (hc : -1 ≤ c ∧ c ≤ 1) :
    k.book.step (join s u v) h c = k.step s h (enter h v c) := by
  unfold Book.step
  rw [k.move hs p,k.price hs]
  simp only [Book.charge,Book.P,Book.known,step,
    k.read_join (k.core_fits hs h (enter h v c)) hr (range hv hc h).2]

end Sheet
end Grid91.Tail
