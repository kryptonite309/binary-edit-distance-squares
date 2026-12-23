module
public import Problem91
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace BinaryInput
set_option autoImplicit false
theorem append {x y u v : Bits} {r s : Nat}
    (f : Align x y r) (g : Align u v s) : Align (x++u) (y++v) (r+s) := by
  induction f with
  | empty => simpa
  | delete b _ ih =>
    rw [List.cons_append,Nat.add_right_comm]
    exact Align.delete b ih
  | insert b _ ih =>
    rw [List.cons_append,Nat.add_right_comm]
    exact Align.insert b ih
  | diag a b _ ih =>
    rw [List.cons_append,List.cons_append,Nat.add_right_comm]
    exact Align.diag a b ih

private theorem possible (x y : Bits) : ∃ r, Align x y r := by
  induction x with
  | nil =>
    induction y with
    | nil => exact ⟨0,Align.empty⟩
    | cons b y ih => obtain ⟨r,h⟩ := ih; exact ⟨_,Align.insert b h⟩
  | cons b x ih => obtain ⟨r,h⟩ := ih; exact ⟨_,Align.delete b h⟩


theorem minimum (x y : Bits) : Align x y (edit x y) :=
  Nat.sInf_mem (s := {r | Align x y r}) (possible x y)
theorem minimal {x y : Bits} {r : ℕ} (h : Align x y r) : edit x y ≤ r :=
  Nat.sInf_le (s := {d | Align x y d}) h
theorem edit_append (x y u v : Bits) : edit (x++u) (y++v) ≤ edit x y + edit u v :=
  minimal (append (minimum x y) (minimum u v))

def split : Bits → Bits × Bits
  | a::b::w => ((split w).1 ++ [a],(split w).2 ++ [b])
  | _ => ([],[])

theorem splitting (n : Nat) (w z : Bits) (len : w.length = 2*n) :
    split (w++z) = ((split z).1 ++ (split w).1,(split z).2 ++ (split w).2) := by
  induction n generalizing w with
  | zero =>
    have em : w = [] := List.length_eq_zero_iff.mp (by simpa using len)
    simp [em,split]
  | succ n ih =>
    match w with
    | [] => simp at len
    | [_] => simp at len; omega
    | a::b::w =>
      simp only [List.length_cons] at len
      simp [split,ih w (by omega)]

noncomputable def distance (w : Bits) := edit (split w).1 (split w).2

theorem distance_append (n : Nat) (w z : Bits) (len : w.length = 2*n) :
    distance (w++z) ≤ distance w + distance z := by
  unfold distance
  rw [splitting n w z len,Nat.add_comm]
  exact edit_append _ _ _ _

theorem size (n : Nat) : (cube n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cube,ih,Nat.pow_succ,Nat.mul_two]

theorem width (n : Nat) (w : Bits) (h : w ∈ cube n) : w.length = n := by
  induction n generalizing w with
  | zero => simp [cube] at h; simp [h]
  | succ n ih =>
    simp only [cube,List.mem_append,List.mem_map] at h
    rcases h with ⟨z,hz,rfl⟩ | ⟨z,hz,rfl⟩ <;> simp [ih z hz]

theorem sizes (n : Nat) (w : Bits) (len : w.length = 2*n) :
    (split w).1.length = n ∧ (split w).2.length = n := by
  induction n generalizing w with
  | zero =>
    have em : w=[] := List.length_eq_zero_iff.mp (by simpa using len)
    simp [em,split]
  | succ n ih =>
    match w with
    | [] => simp at len
    | [_] => simp at len; omega
    | a::b::w =>
      simp only [List.length_cons] at len
      obtain ⟨i,j⟩ := ih w (by omega)
      simp [split,i,j]


theorem split_cube (n m : Nat) :
    cube (n+m) = (cube n).flatMap (fun w => (cube m).map (fun z => w ++ z)) := by
  induction n with
  | zero => simp [cube]
  | succ n ih =>
    rw [Nat.succ_add,cube,ih,cube]
    simp only [List.flatMap_append,List.map_flatMap,List.flatMap_map,
      List.map_map,Function.comp_def,List.cons_append]

noncomputable def totalCost (n : Nat) := ((cube (2*n)).map distance).sum

private theorem sum_one {n : Nat} (w : Bits) (len : w.length = 2*n) (zs : List Bits) :
    ((zs.map (w ++ ·)).map distance).sum ≤ distance w * zs.length + (zs.map distance).sum := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    have hx := distance_append n w z len
    omega

private theorem sum_two {n : Nat} (ws : List Bits) (all : ∀ w ∈ ws, w.length = 2*n)
    (zs : List Bits) :
    ((ws.flatMap (fun w => zs.map (w ++ ·))).map distance).sum ≤
       (ws.map distance).sum * zs.length + (zs.map distance).sum * ws.length := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,
      List.sum_cons,List.length_cons,Nat.add_mul,Nat.mul_succ]
    have hx := sum_one w (all w (by simp)) zs
    have hy := ih (fun v hv => all v (by simp [hv]))
    omega

theorem subadd : ∀ n m, totalCost (n+m) ≤ totalCost n*2^(2*m) + totalCost m*2^(2*n) := by
  intro n m
  unfold totalCost
  rw [Nat.mul_add, split_cube]
  simpa only [size] using sum_two (cube (2*n)) (width (2*n)) (cube (2*m))

theorem in_cube (n : Nat) (w : Bits) (h : w.length=n) : w ∈ cube n := by
  subst n
  induction w with
  | nil => simp [cube]
  | cons b w ih =>
    cases b
    · rw [List.length_cons,cube]
      exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,ih,rfl⟩))
    · rw [List.length_cons,cube]
      exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,ih,rfl⟩))

theorem nodup_map {A B : Type} (l : List A) (f : A → B)
    (inj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y)
    (no : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x l ih =>
    obtain ⟨out,rest⟩ := List.nodup_cons.mp no
    apply List.nodup_cons.mpr
    constructor
    · intro hx
      obtain ⟨y,hy,eq⟩ := List.mem_map.mp hx
      have eq' := inj x (by simp) y (by simp [hy]) eq.symm
      exact out (eq' ▸ hy)
    · exact ih (fun u hu v hv => inj u (by simp [hu]) v (by simp [hv])) rest

theorem distinct (n : Nat) : (cube n).Nodup := by
  induction n with
  | zero => simp [cube]
  | succ n ih =>
    rw [cube,List.nodup_append]
    refine ⟨nodup_map _ _ (by simp) ih,nodup_map _ _ (by simp) ih,?_⟩
    intro a ha b hb
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
    simp

theorem unique (n : Nat) (w z : Bits) (hw : w.length=2*n) (hz : z.length=2*n)
    (same : split w = split z) : w=z := by
  induction n generalizing w z with
  | zero => simp at hw hz; simp [hw,hz]
  | succ n ih =>
    match w,z with
    | [],_ => simp at hw
    | [_],_ => simp at hw; omega
    | _,[] => simp at hz
    | _,[_] => simp at hz; omega
    | a::b::w,c::d::z =>
      simp only [List.length_cons] at hw hz
      have hw' : w.length=2*n := by omega
      have hz' : z.length=2*n := by omega
      obtain ⟨h1,h2⟩ := sizes n w hw'
      obtain ⟨h3,h4⟩ := sizes n z hz'
      simp only [split, Prod.mk.injEq] at same
      obtain ⟨hu,ha⟩ := List.append_inj same.1 (h1.trans h3.symm)
      obtain ⟨hv,hb⟩ := List.append_inj same.2 (h2.trans h4.symm)
      have hz0 := ih w z hw' hz' (Prod.ext hu hv)
      simp at ha hb
      simp [ha,hb,hz0]

theorem rearrange {A : Type} [BEq A] [LawfulBEq A] (u v : List A)
    (nd : u.Nodup) (sub : u ⊆ v) (len : u.length=v.length) : u.Perm v := by
  induction u generalizing v with
  | nil =>
    have em : v=[] := List.length_eq_zero_iff.mp len.symm
    rw [em]
  | cons a u ih =>
    have av : a ∈ v := sub (by simp)
    obtain ⟨au,nu⟩ := List.nodup_cons.mp nd
    apply List.cons_perm_iff_perm_erase.mpr
    refine ⟨av,ih (v.erase a) nu ?_ ?_⟩
    · intro x hx
      have ne : x ≠ a := by intro e; subst x; exact au hx
      exact (List.mem_erase_of_ne ne).mpr (sub (by simp [hx]))
    · rw [List.length_erase_of_mem av,← len,List.length_cons]; omega

theorem all_pairs (n : Nat) : ((cube (2*n)).map split).Perm (pairs n) := by
  apply rearrange
  · exact nodup_map _ _ (fun w hw z hz => unique n w z (width _ _ hw) (width _ _ hz)) (distinct _)
  · intro x hx
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    obtain ⟨hw1,hw2⟩ := sizes n w (width _ _ hw)
    exact List.mem_flatMap.mpr ⟨_,in_cube _ _ hw1,List.mem_map.mpr ⟨_,in_cube _ _ hw2,rfl⟩⟩
  · simp only [pairs,List.length_map,List.length_flatMap,size]
    rw [show 2*n=n+n by omega,Nat.pow_add]
    change _ = ((cube n).map (Function.const _ (2^n))).sum
    rw [List.map_const,List.sum_replicate_nat,size]

theorem double_sum (n : Nat) : totalCost n = sumDistances n := by
  have h := ((all_pairs n).map (fun r => edit r.1 r.2)).sum_nat
  rw [List.map_map] at h
  exact h

theorem uniform (n : ℕ) :
    (cube n).Nodup ∧ (∀ x, x ∈ cube n ↔ x.length = n) ∧ (pairs n).length = 2^(2*n) :=
  ⟨distinct n, fun x => ⟨width n x, in_cube n x⟩, by
    rw [← (all_pairs n).length_eq, List.length_map, size]⟩
end BinaryInput

namespace Edit91
open Filter Set Topology BinaryInput
noncomputable section
theorem mean_nonneg (n : ℕ) : 0 ≤ mean n :=
  div_nonneg (Nat.cast_nonneg _) (pow_pos (by norm_num : (0:ℝ) < 2) _).le

theorem mean_subadd (n m : ℕ) : mean (n+m) ≤ mean n + mean m := by
  have h := BinaryInput.subadd n m
  simp only [double_sum] at h
  have hn : 0 < (2:ℝ)^(2*n) := pow_pos (by norm_num) _
  have hm : 0 < (2:ℝ)^(2*m) := pow_pos (by norm_num) _
  unfold mean
  rw [div_add_div _ _ hn.ne' hm.ne', Nat.mul_add, pow_add, mul_comm _ (sumDistances m : ℝ)]
  apply div_le_div_of_nonneg_right _ (mul_pos hn hm).le
  exact_mod_cast h

/-- The arithmetic progression with remainder r is bounded by k blocks and one remainder. -/
private theorem blocks (u : ℕ → ℝ) (sub : ∀ n m, u (n+m) ≤ u n + u m)
    (d r k : ℕ) : u (d*k+r) ≤ (k:ℝ)*u d + u r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_right_comm, Nat.cast_succ]
    exact (sub _ _).trans (by linarith)

/-- Fekete's lemma in the nonnegative case, with the infimum over positive indices. -/
theorem limit_of_blocks (u : ℕ → ℝ) (pos : ∀ n, 0 ≤ u n)
    (sub : ∀ n m, u (n+m) ≤ u n + u m) :
    Tendsto (fun n : ℕ => u n / n) atTop (𝓝 (sInf ((fun n : ℕ => u n / n) '' Ioi 0))) := by
  have bounded : BddBelow ((fun n : ℕ => u n / n) '' Ioi 0) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨i, _, rfl⟩
    exact div_nonneg (pos _) (Nat.cast_nonneg _)
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
  · exact (eventually_gt_atTop 0).mono fun n hn =>
      ha.trans_le (csInf_le bounded ⟨n, hn, rfl⟩)
  · obtain ⟨_, ⟨d, hd, rfl⟩, hd'⟩ := exists_lt_of_csInf_lt
      (image_nonempty.mpr (show (Ioi (0:ℕ)).Nonempty from ⟨1, Nat.zero_lt_one⟩)) hb
    change 0 < d at hd
    have gap : 0 < b * (d:ℝ) - u d :=
      sub_pos.mpr ((div_lt_iff₀ (Nat.cast_pos.mpr hd)).mp hd')
    refine Eventually.atTop_of_arithmetic hd.ne' (fun r _ => ?_)
    obtain ⟨N, hN⟩ := exists_nat_gt ((u r - b * (r:ℝ)) / (b * (d:ℝ) - u d))
    refine (eventually_gt_atTop N).mono fun k hk => ?_
    have err := (div_lt_iff₀ gap).mp (hN.trans (Nat.cast_lt.mpr hk))
    have hk' : 0 < d*k+r := by have := Nat.mul_pos hd (Nat.zero_lt_of_lt hk); omega
    apply (div_lt_iff₀ (Nat.cast_pos.mpr hk')).mpr
    refine (blocks u sub d r k).trans_lt ?_
    rw [Nat.cast_add, Nat.cast_mul]
    linarith

theorem converges : Tendsto rate atTop (𝓝 C91) :=
  limit_of_blocks mean mean_nonneg mean_subadd

/-- This is an equivalence only for positive length and denominator. -/
theorem normalize {n p q : ℕ} (hn : 0 < n) (hq : 0 < q) :
    (p:ℝ) / q < rate n ↔ p*n*2^(2*n) < sumDistances n*q := by
  unfold rate mean
  rw [div_div, div_lt_div_iff₀ (Nat.cast_pos.mpr hq)
    (mul_pos (pow_pos (by norm_num) _) (Nat.cast_pos.mpr hn)),
    mul_comm ((2:ℝ)^(2*n)), ← mul_assoc]
  norm_cast

theorem lower {p q : ℕ} (hq : 0 < q)
    (bound : ∀ᶠ n in atTop, p*n*2^(2*n) < sumDistances n*q) :
    (p:ℝ) / q ≤ C91 := by
  apply ge_of_tendsto converges
  exact (bound.and (eventually_gt_atTop 0)).mono fun _ h => ((normalize h.2 hq).mpr h.1).le

end
end Edit91

namespace Grid91
open BinaryInput
set_option autoImplicit false

theorem attains (x y : Bits) : Align x y (edit x y) :=
  BinaryInput.minimum _ _
theorem best {x y : Bits} {k : Nat} (h : Align x y k) : edit x y ≤ k :=
  BinaryInput.minimal h

theorem swapAlign {x y : Bits} {k : Nat} (h : Align x y k) : Align y x k := by
  induction h with
  | empty => exact .empty
  | delete a _ ih => exact .insert a ih
  | insert b _ ih => exact .delete b ih
  | diag a b _ ih => simpa only [eq_comm (a:=a) (b:=b)] using Align.diag b a ih

theorem symm (x y : Bits) : edit x y = edit y x :=
  Nat.le_antisymm (best (swapAlign (attains _ _))) (best (swapAlign (attains _ _)))

theorem bellman (x y : Bits) (a b : Bool) :
    edit (a::x) (b::y) = min (edit x (b::y)+1)
      (min (edit (a::x) y+1) (edit x y+cost a b)) := by
  apply Nat.le_antisymm
  · exact Nat.le_min.mpr ⟨best (.delete a (attains _ _)),Nat.le_min.mpr
      ⟨best (.insert b (attains _ _)),best (.diag a b (attains _ _))⟩⟩
  · have aux (k) (h : Align (a::x) (b::y) k) :
        min (edit x (b::y)+1) (min (edit (a::x) y+1) (edit x y+cost a b)) ≤ k := by
      cases h with
      | delete _ t => have := best t; omega
      | insert _ t => have := best t; omega
      | diag _ _ t => have := best t; unfold cost; omega
    exact aux _ (attains _ _)

theorem lenLower {x y : Bits} {k : Nat} (h : Align x y k) :
    x.length ≤ y.length+k ∧ y.length ≤ x.length+k := by
  induction h <;> simp only [List.length_cons,List.length_nil] <;> omega

theorem diagonal (x : Bits) : Align x x 0 := by
  induction x with
  | nil => exact .empty
  | cons a x ih => simpa using Align.diag a a ih

private theorem removeOrChange (x y : Bits) (a b : Bool) (k : Nat)
    (h : Align (a::x) y k) : edit x y ≤ k+1 ∧ edit (b::x) y ≤ k+1 := by
  induction y generalizing k with
  | nil =>
    cases h with
    | delete _ t =>
      have := best t
      have := best (Align.delete b t)
      omega
  | cons d y ih =>
    cases h with
    | delete _ t =>
      have := best t
      have := best (Align.delete b t)
      omega
    | insert _ t =>
      have := ih _ t
      have := best (Align.insert d (attains x y))
      have := best (Align.insert d (attains (b::x) y))
      omega
    | diag _ _ t =>
      have := best (Align.insert d t)
      have := best (Align.diag b d t)
      have z : (if b=d then 0 else 1 : Nat) ≤ 1 := by split <;> decide
      split <;> omega

noncomputable def delta (x y : Bits) (a : Bool) : Int :=
  (edit (a::x) y : Int) - edit x y

theorem lipschitz (x y : Bits) (a : Bool) :
    -1 ≤ delta x y a ∧ delta x y a ≤ 1 := by
  have := (removeOrChange x y a a _ (attains _ _)).1
  have := best (Align.delete a (attains x y))
  unfold delta; omega

theorem admissible (x y : Bits) :
    (delta x y false,delta x y true) ∈ scenarios := by
  have := lipschitz x y false
  have := lipschitz x y true
  have := (removeOrChange x y false true _ (attains _ _)).2
  have := (removeOrChange x y true false _ (attains _ _)).2
  simp [scenarios,delta]
  unfold delta at *
  omega

noncomputable def arm : Nat → Bits → Bits → Arm
  | 0, _, _ | _+1, [], _ => []
  | w+1, a::x, y => (a, -delta x y a) :: arm w x y

noncomputable def state (w : Nat) (x y : Bits) : State := (arm w x y,arm w y x)

theorem update (w : Nat) (x y : Bits) (h : Bool) :
    slide h (delta x (y.drop w) h) (arm w y x) =
      (delta x y h,arm w y (h::x)) := by
  induction w generalizing y with
  | zero => rfl
  | succ w ih =>
    cases y with
    | nil => rfl
    | cons b y =>
      rw [arm,arm,slide,List.drop_succ_cons,ih]
      have be := bellman x y h b
      have sy := symm (b::y) x
      have sy' := symm (b::y) (h::x)
      have sx := symm y x
      have sx' := symm y (h::x)
      unfold delta
      simp only [Prod.mk.injEq,List.cons.injEq,and_true,true_and]
      omega

theorem cut (w : Nat) (x y : Bits) :
    (arm (w+1) x y).take w = arm w x y := by
  induction w generalizing x with
  | zero => rfl
  | succ w ih =>
    cases x with
    | nil => rfl
    | cons a x => rw [arm,arm,List.take_succ_cons,ih]

theorem actual (w : Nat) (x y : Bits) (h : Bool) :
    advance w (state w x y) h (delta x (y.drop w) h) =
      (delta x y h,state w (h::x) y) := by
  unfold advance state
  rw [update]
  cases w with
  | zero => rfl
  | succ w =>
    dsimp only
    rw [List.take_succ_cons,cut,arm]

theorem letters (w : Nat) (x y : Bits) :
    (arm w x y).map Prod.fst = x.take w := by
  induction w generalizing x with
  | zero => rfl
  | succ w ih =>
    cases x with
    | nil => rfl
    | cons a x => simp [arm,ih]

def pad (w : Nat) := List.replicate w false

theorem pad_cost {n m : Nat} (h : n ≤ m) : edit (pad n) (pad m) = m-n := by
  have up : Align (pad n) (pad m) (m-n) := by
    have aux (k) : Align (pad n) (pad (n+k)) k := by
      induction k with
      | zero => exact diagonal _
      | succ k ih => exact Align.insert false ih
    simpa only [Nat.add_sub_of_le h] using aux (m-n)
  have t := best up
  have z := lenLower (attains (pad n) (pad m))
  have len (i) : (pad i).length = i := List.length_replicate
  rw [len,len] at z
  omega

theorem start (w : Nat) : state w (pad w) (pad w) = seed w := by
  have aux (n : Nat) (le : n ≤ w) :
      arm n (pad n) (pad w) = List.replicate n (false,1) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change arm (n+1) (false :: pad n) (pad w) = _
      rw [arm,List.replicate_succ,ih (by omega)]
      have eq : delta (pad n) (pad w) false = -1 := by
        unfold delta
        change (edit (pad (n+1)) (pad w) : Int) - edit (pad n) (pad w) = -1
        rw [pad_cost le,pad_cost (by omega)]
        omega
      rw [eq]; rfl
  exact Prod.ext (aux w (Nat.le_refl _)) (aux w (Nat.le_refl _))

end Grid91

namespace Grid91
open BinaryInput
set_option autoImplicit false

namespace Book
variable (b : Book)
structure Valid : Prop where
  init : b.known (seed b.w)
  check : ∀ s, b.known s → b.row s

theorem Valid.unpack {b : Book} (v : b.Valid) {s} (hs : b.known s) :
    b.known s.swap ∧ (b.scores s).all Prod.fst ∧
    b.P s ≤ (b.M : Int) ∧ 0 < b.P s + b.P s.swap ∧
    b.worst s + b.worst s.swap < (b.B : Int)*(b.P s + b.P s.swap) := by
  simpa only [row,Bool.and_eq_true,decide_eq_true_eq,and_assoc,worst] using v.check _ hs

theorem coveredScore {a : Bool × Int} {l} (h : a ∈ l) : a.2 ≤ top l := by
  induction l with
  | nil => contradiction
  | cons c l ih =>
    rw [top]
    rcases List.mem_cons.mp h with h | h
    · subst a; exact Int.le_max_left _ _
    · exact Int.le_trans (ih h) (Int.le_max_right _ _)

theorem Valid.scenario {b : Book} (v : b.Valid) {s} (hs : b.known s)
    {u t : Int} (hc : (u,t) ∈ scenarios) :
    (b.step s false u).1 ∧ (b.step s true t).1 ∧
    (b.step s false u).2 + (b.step s true t).2 ≤ b.worst s := by
  have mem : ((b.cached s false u).1 && (b.cached s true t).1,
     (b.cached s false u).2 + (b.cached s true t).2) ∈ b.scores s :=
    List.mem_map.mpr ⟨(u,t),hc,rfl⟩
  have ok := List.all_eq_true.mp (v.unpack hs).2.1 _ mem
  have ub := coveredScore mem
  have e (h : Bool) (c : Int) (bound : -1 ≤ c ∧ c ≤ 1) :
      b.cached s h c = b.step s h c := by
    have : c = -1 ∨ c = 0 ∨ c = 1 := by omega
    rcases this with rfl|rfl|rfl <;> rfl
  simp [scenarios] at hc
  dsimp only at ok ub
  rw [e false u (by omega),e true t (by omega),Bool.and_eq_true] at ok
  rw [e false u (by omega),e true t (by omega)] at ub
  exact ⟨ok.1,ok.2,ub⟩

def word (x : Bits) := x ++ pad b.w
noncomputable def S (x y : Bits) := state b.w (b.word x) (b.word y)
noncomputable def change (x y : Bits) (h : Bool) := delta (b.word x) (b.word y) h
noncomputable def Z (x : Bits) (h : Bool) := b.price ((b.word x).take b.w) h
noncomputable def pay (x y : Bits) (h : Bool) :=
  b.charge (b.Z x h) (b.change x y h) (b.S (h::x) y)

theorem paid (x y : Bits) (h : Bool) :
    b.step (b.S x y) h (delta (b.word x) ((b.word y).drop b.w) h) = b.pay x y h := by
  unfold step S
  rw [actual]
  dsimp only [state]
  rw [letters]
  rfl

variable {b}
theorem Valid.both (v : b.Valid) {x y : Bits} (hs : b.known (b.S x y)) :
    (b.pay x y false).1 ∧ (b.pay x y true).1 ∧
    (b.pay x y false).2 + (b.pay x y true).2 ≤ b.worst (b.S x y) := by
  simpa only [paid] using v.scenario hs (admissible (b.word x) ((b.word y).drop b.w))

theorem Valid.forward (v : b.Valid) {x y : Bits} (hs : b.known (b.S x y)) (h : Bool) :
    b.known (b.S (h::x) y) ∧ b.good (b.Z x h) ∧
    (b.num (b.Z x h) (b.change x y h) : Int)*b.P (b.S (h::x) y) ≤
      (b.pay x y h).2 * (b.den (b.Z x h) (b.change x y h) : Int) := by
  have k : (b.pay x y h).1 := by
    cases h
    · exact (v.both hs).1
    · exact (v.both hs).2.1
  simpa only [pay,charge,Bool.and_eq_true,decide_eq_true_eq] using k

theorem Valid.cover (v : b.Valid) (x y : Bits) : b.known (b.S x y) := by
  induction x with
  | nil =>
    suffices b.known (b.S y []) from (v.unpack this).1
    induction y with
    | nil => simpa only [S,word,List.nil_append,start] using v.init
    | cons a y ih => exact (v.forward ih a).1
  | cons a x ih => exact (v.forward ih a).1

end Book
end Grid91

namespace Grid91
open BinaryInput
set_option autoImplicit false

namespace Data
variable (d : Data)
def book (X T D B M : Nat) : Book :=
  ⟨d.w,X,T,D,B,M,fun xs => d.prices[bitsId xs]?.getD (0,0),d.lookup⟩

end Data
end Grid91

namespace Grid91
set_option autoImplicit false

namespace Book
variable (b : Book)

/- Share the lookup before testing the sign-sensitive rounded inequality. -/
theorem shared_eq (s) : b.shared s = b.scores s := rfl

theorem pair_ok {s} (h : b.pair s) : b.row s ∧ b.row s.swap := by
  simp only [pair,Bool.and_eq_true,decide_eq_true_eq] at h
  simp only [row,Prod.swap_swap,Bool.and_eq_true,decide_eq_true_eq]
  obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5,h6,h7,h8⟩ := h
  exact ⟨⟨⟨h2,h3⟩,h5,h7,h8⟩,⟨h1,h4⟩,h6,by rw [Int.add_comm]; exact h7,by
    rw [Int.add_comm,Int.add_comm (b.P s.swap)]; exact h8⟩
end Book

namespace Data
variable (d : Data) (b : Book)

/- A skipped pair must be the exact swap of a strictly earlier pair. -/
def needed (i : Nat) (inv : Bool) : Bool :=
  let s := d.stateAt i inv
  let (j,rev) := d.index s.swap
  if j < i ∧ d.stateAt j rev = s.swap then true else b.pair s

def check2 (i : Nat) := d.needed b i false && d.needed b i true

def part (lo len : Nat) := (List.range len).all fun j => d.check2 b (lo+j)
def sectionOK (lo len : Nat) := (List.range ((len+1023)/1024)).all fun k =>
  d.part b (lo+k*1024) (min 1024 (len-k*1024))

def Span (lo hi : Nat) := ∀ i, lo ≤ i → i < hi → d.check2 b i

theorem section_sound {lo len} (h : d.sectionOK b lo len) : d.Span b lo (lo+len) := by
  intro i l r
  have hk : (i-lo)/1024 < (len+1023)/1024 := by omega
  have blk := List.all_eq_true.mp h _ (List.mem_range.mpr hk)
  have hj : (i-lo)%1024 < min 1024 (len - (i-lo)/1024*1024) := by omega
  have hh := List.all_eq_true.mp blk _ (List.mem_range.mpr hj)
  rwa [show lo + (i-lo)/1024*1024 + (i-lo)%1024 = i by omega] at hh

theorem merge {lo mid hi} (a : d.Span b lo mid) (c : d.Span b mid hi) : d.Span b lo hi := by
  intro i l r
  by_cases e : i < mid
  · exact a i l e
  · exact c i (by omega) r

theorem rows (h : d.Span b 0 d.size) (i) (hi : i < d.size) (inv) :
    b.row (d.stateAt i inv) ∧ b.row (d.stateAt i inv).swap := by
  induction i using Nat.strongRecOn generalizing inv with
  | ind i ih =>
    have c : d.needed b i inv := by
      have k := Bool.and_eq_true _ _ |>.mp (h i (Nat.zero_le i) hi)
      cases inv
      · exact k.1
      · exact k.2
    simp only [needed] at c
    split at c
    · rename_i e
      have earlier := ih _ e.1 (Nat.lt_trans e.1 hi) (d.index (d.stateAt i inv).swap).2
      rw [e.2,Prod.swap_swap] at earlier
      exact earlier.symm
    · exact b.pair_ok c

theorem complete {X T D B M : Nat} (init : d.lookup (seed d.w) |>.isSome)
    (h : d.Span (d.book X T D B M) 0 d.size) : (d.book X T D B M).Valid := by
  refine ⟨init,?_⟩
  intro s hs
  change (d.lookup s).isSome = true at hs
  simp only [lookup] at hs
  split at hs
  · rename_i hp
    rw [hp.2]
    exact (d.rows _ h _ hp.1 _).1
  · contradiction

end Data
end Grid91

