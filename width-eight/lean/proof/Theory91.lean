module
public import Base91
@[expose] public section
namespace Grid91
noncomputable section
open BinaryInput
set_option autoImplicit false

abbrev Plane := ℕ → ℕ → ℝ
abbrev Field2 := Bits → Bits → ℝ
def rho : ℝ := 99/100
theorem rho_pos : 0 < rho := by norm_num [rho]

def avg : ℕ → (Bits → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => avg n (fun x => (f (false::x) + f (true::x))/2)

theorem avg_mono (n : ℕ) {f g : Bits → ℝ}
    (h : ∀ x : Bits, x.length = n → f x ≤ g x) : avg n f ≤ avg n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    rw [avg,avg]
    apply ih
    intro x hx
    exact div_le_div_of_nonneg_right
      (add_le_add (h _ (by simp [hx])) (h _ (by simp [hx]))) (by norm_num)

theorem avg_const (n : ℕ) (c : ℝ) : avg n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [avg,show (c+c)/2 = c by ring,ih]

theorem avg_add (n : ℕ) (f g : Bits → ℝ) :
    avg n (fun x => f x + g x) = avg n f + avg n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [avg,avg.eq_2,avg.eq_2,← ih]
    congr 1; funext x; ring

theorem avg_mid (n : ℕ) (f g : Bits → ℝ) :
    avg n (fun x => (f x + g x)/2) = (avg n f + avg n g)/2 := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [avg,avg.eq_2,avg.eq_2,← ih]
    congr 1; funext x; ring

theorem avg_nonneg (n : ℕ) {f : Bits → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ avg n f :=
  (avg_const n 0).symm.le.trans (avg_mono n fun x _ => h x)

def E (f : Field2) (i j : ℕ) := avg i fun x => avg j (f x)

theorem E_add (f g : Field2) (i j) :
    E (fun x y => f x y + g x y) i j = E f i j + E g i j := by
  simp only [E,avg_add]

theorem E_nonneg {f : Field2} (h : ∀ x y, 0 ≤ f x y) (i j) : 0 ≤ E f i j :=
  avg_nonneg _ fun x => avg_nonneg _ (h x)

def layer (F : Plane) : ℕ → ℝ
  | 0 => F 0 0
  | n+1 => F 0 (n+1) + layer (fun i j => F (i+1) j) n

theorem layer_right (F : Plane) (n : ℕ) :
    layer F (n+1) = layer (fun i j => F i (j+1)) n + F (n+1) 0 := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih => rw [layer,ih,layer.eq_2,add_assoc (F 0 _)]

theorem layer_add (F G : Plane) (n) :
    layer (fun i j => F i j + G i j) n = layer F n + layer G n := by
  induction n generalizing F G with
  | zero => rfl
  | succ n ih => rw [layer,ih,layer.eq_2,layer.eq_2]; ring

theorem layer_mono {F G : Plane} (h : ∀ i j, F i j ≤ G i j) (n) :
    layer F n ≤ layer G n := by
  induction n generalizing F G with
  | zero => exact h _ _
  | succ n ih =>
    rw [layer,layer]
    exact add_le_add (h _ _) (ih fun i j => h (i+1) j)

theorem layer_nonneg {F : Plane} (h : ∀ i j, 0 ≤ F i j) (n) : 0 ≤ layer F n := by
  induction n generalizing F with
  | zero => exact h _ _
  | succ n ih => exact add_nonneg (h _ _) (ih fun i j => h (i+1) j)

theorem entry {F : Plane} (h : ∀ i j, 0 ≤ F i j) (i j) : F i j ≤ layer F (i+j) := by
  induction i generalizing F with
  | zero =>
    rw [zero_add]
    cases j with
    | zero => exact le_rfl
    | succ j => exact le_add_of_nonneg_right (layer_nonneg (fun i k => h (i+1) k) j)
  | succ i ih =>
    rw [Nat.succ_add,layer]
    exact le_add_of_nonneg_of_le (h _ _) (ih fun i k => h (i+1) k)

/- L and R individually can be negative. Move both sums before using a sign. -/
theorem signed {A L R : Plane} {K : ℝ}
    (k : 0 ≤ K) (a : ∀ i j, 0 ≤ A i j) (p : ∀ i j, 0 ≤ L i j + R i j)
    (step : ∀ i j, A i j + L (i+1) j + R i (j+1) ≤ L i j + R i j)
    (left : ∀ n, L 0 n ≤ K*rho^n) (right : ∀ n, R n 0 ≤ K*rho^n) (n) :
    A n n ≤ 200*K := by
  let H : Plane := fun i j => L i j + R i j
  have move (m) : layer A m + layer H (m+1) ≤ layer H m + 2*K*rho^(m+1) := by
    have t := layer_mono step m
    rw [layer_add,layer_add,layer_add] at t
    unfold H
    rw [layer_add,layer_add,layer.eq_2,layer_right R]
    linarith only [t,left (m+1),right (m+1)]
  have limit (m) : layer H m ≤ 200*K - 198*K*rho^m := by
    induction m with
    | zero =>
      change L 0 0 + R 0 0 ≤ _
      have l := left 0
      have r := right 0
      rw [pow_zero] at l r ⊢
      linarith
    | succ m ih =>
      have t := move m
      rw [pow_succ] at t ⊢
      have e : 200*K*rho^m*rho = 198*K*rho^m := by unfold rho; ring
      linarith only [ih,t,e,layer_nonneg a m]
  have t := move (n+n)
  have g : 0 ≤ 198*K*rho^(n+n) - 2*K*rho^(n+n+1) := by
    rw [pow_succ]
    have nn := mul_nonneg k (pow_nonneg rho_pos.le (n+n))
    unfold rho at *
    linarith only [nn]
  have hn : 0 ≤ layer H (n+n+1) := layer_nonneg p _
  linarith only [entry a n n,t,hn,g,limit (n+n)]

theorem bounded {A L R : Field2} {K : ℝ}
    (k : 0 ≤ K) (a : ∀ x y, 0 ≤ A x y) (p : ∀ x y, 0 ≤ L x y + R x y)
    (step : ∀ x y, A x y + (L (false::x) y+L (true::x) y)/2 +
      (R x (false::y)+R x (true::y))/2 ≤ L x y + R x y)
    (left : ∀ y, L [] y ≤ K*rho^y.length) (right : ∀ x, R x [] ≤ K*rho^x.length)
    (n) : E A n n ≤ 200*K := by
  apply signed (L:=E L) (R:=E R) k (E_nonneg a) _ _ _ _ n
  · intro i j; rw [← E_add]; exact E_nonneg p _ _
  · intro i j
    have h : E (fun x y => A x y + (L (false::x) y+L (true::x) y)/2 +
        (R x (false::y)+R x (true::y))/2) i j ≤ E (fun x y => L x y + R x y) i j :=
      avg_mono i fun x _ => avg_mono j fun y _ => step x y
    rw [E_add,E_add,E_add] at h
    simpa only [E,avg,avg_mid] using h
  · intro j
    exact (avg_mono j (g:=fun _ => K*rho^j) (f:=L []) fun y h =>
      by simpa [h] using left y).trans (avg_const _ _).le
  · intro i
    change avg i (fun x => R x []) ≤ _
    exact (avg_mono i (g:=fun _ => K*rho^i) fun x h =>
      by simpa [h] using right x).trans (avg_const _ _).le

end
end Grid91

namespace Grid91
open BinaryInput
noncomputable section
set_option autoImplicit false

def mult (n : ℕ) (f : Bits → ℝ) := ((cube n).map f).prod

theorem mult0 (f) : mult 0 f = f [] := by simp [mult,cube]
theorem mult_next (n : ℕ) (f) :
    mult (n+1) f = mult n (fun x => f (false::x)*f (true::x)) := by
  simp only [mult,cube,List.map_append,List.map_map,List.prod_append,List.prod_map_mul]
  rfl

theorem mult_const (n : ℕ) (a : ℝ) : mult n (fun _ => a) = a^(2^n) := by
  simp [mult,List.map_const',size]

theorem mult_mul (n) (f g : Bits → ℝ) :
    mult n (fun x => f x * g x) = mult n f * mult n g := List.prod_map_mul

theorem mult_pow (n) (f : Bits → ℝ) (k : ℕ) :
    mult n (fun x => f x ^ k) = mult n f ^ k := by
  induction k with
  | zero => simp [mult_const]
  | succ k ih => simp only [pow_succ,mult_mul,ih]

theorem mult_mono (n) {f g : Bits → ℝ} (a : ∀ x, 0 ≤ f x)
    (h : ∀ x : Bits, x.length = n → f x ≤ g x) : mult n f ≤ mult n g := by
  induction n generalizing f g with
  | zero => rw [mult0,mult0]; exact h [] rfl
  | succ n ih =>
    rw [mult_next,mult_next]
    apply ih (fun _ => mul_nonneg (a _) (a _))
    intro x hx
    have h0 := h (false::x) (by simp [hx])
    exact mul_le_mul h0 (h _ (by simp [hx])) (a _) ((a _).trans h0)

theorem mult_nn (n) {f : Bits → ℝ} (a : ∀ x, 0 ≤ f x) : 0 ≤ mult n f := by
  induction n generalizing f with
  | zero => rw [mult0]; exact a []
  | succ n ih => rw [mult_next]; exact ih fun _ => mul_nonneg (a _) (a _)

theorem amgm (n) {f : Bits → ℝ} (a : ∀ x, 0 ≤ f x) :
    mult n f ≤ avg n f ^ (2^n) := by
  induction n generalizing f with
  | zero => simp [mult0,avg]
  | succ n ih =>
    let g := fun x => (f (false::x) + f (true::x))/2
    have nn (x) : 0 ≤ g x := div_nonneg (add_nonneg (a _) (a _)) (by norm_num)
    rw [mult_next,avg,pow_succ (2:ℕ),pow_mul]
    refine le_trans (b:=mult n (fun x => g x ^ 2)) ?_ ?_
    · apply mult_mono _ (fun _ => mul_nonneg (a _) (a _))
      intro x _
      unfold g
      linarith only [sq_nonneg (f (false::x) - f (true::x))]
    · rw [mult_pow]
      exact pow_le_pow_left₀ (mult_nn _ nn) (ih nn) _

def bothProd (n : ℕ) (f : Field2) := mult n fun x => mult n (f x)

theorem amgm2 (n) {f : Field2} (a : ∀ x y, 0 ≤ f x y) :
    bothProd n f ≤ E f n n ^ (2^(2*n)) := by
  let g := fun x => avg n (f x)
  have nn (x) : 0 ≤ g x := avg_nonneg _ (a x)
  refine le_trans (b:=mult n (fun x => g x ^ (2^n))) ?_ ?_
  · exact mult_mono _ (fun x => mult_nn _ (a x)) fun x _ => amgm n (a x)
  · rw [mult_pow,two_mul,pow_add,pow_mul]
    exact pow_le_pow_left₀ (mult_nn _ nn) (amgm _ nn) _

theorem both_mul (n) (f g : Field2) :
    bothProd n (fun x y => f x y * g x y) = bothProd n f * bothProd n g := by
  simp only [bothProd,mult_mul]

theorem both_const (n) (u : ℝ) :
    bothProd n (fun _ _ => u) = u^(2^(2*n)) := by
  simp only [bothProd,mult_const,← pow_mul,← pow_add,two_mul]

theorem distance_prod (n) (t : ℝ) :
    bothProd n (fun x y => t ^ edit x y) = t ^ sumDistances n := by
  have flat (xs : List Bits) :
      (xs.map (fun x => mult n (fun y => t ^ edit x y))).prod =
      ((xs.flatMap (fun x => (cube n).map (fun y => (x,y)))).map
        (fun r => t ^ edit r.1 r.2)).prod := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons,List.prod_cons,ih,List.flatMap_cons,
        List.map_append,List.map_map,List.prod_append]
      rfl
  have eq (l : List (Bits × Bits)) :
      (l.map (fun r => t ^ edit r.1 r.2)).prod =
        t ^ (l.map (fun r => edit r.1 r.2)).sum := by
    induction l with
    | nil => simp
    | cons p l ih => simp only [List.map_cons,List.sum_cons,List.prod_cons,pow_add,ih]
  exact (flat (cube n)).trans (eq (pairs n))

theorem cancel (z : Bits → Bool → ℝ) (r : ∀ x, z x false * z x true = 1)
    (f : Bits → ℝ) (a : f [] = 1) (s : ∀ x h, f (h::x) = z x h * f x) (n) :
    mult n f = 1 := by
  induction n with
  | zero => exact (mult0 f).trans a
  | succ n ih =>
    rw [mult_next]
    have h : (fun x => f (false::x)*f (true::x)) = fun x => f x * f x := by
      funext x
      rw [s,s,mul_mul_mul_comm,r,one_mul]
    rw [h,mult_mul,ih,one_mul]

theorem squeeze {A : Field2} {x t U : ℝ} (f : Bits → ℝ)
    (hx : 0 ≤ x) (ht : 0 ≤ t) (hf : ∀ a, 0 ≤ f a) (hu : ∀ n, mult n f = 1)
    (ha : ∀ a b, 0 ≤ A a b) (ub : ∀ n, E A n n ≤ U)
    (dom : ∀ (n : ℕ) (a b : Bits), a.length = n → b.length = n →
      x^(2*n)*t^(edit a b)*f a*f b ≤ A a b)
    (n) : x^(2*n*2^(2*n))*t^sumDistances n ≤ U^(2^(2*n)) := by
  let F : Field2 := fun a b => x^(2*n)*t^(edit a b)*f a*f b
  have nn (a b) : 0 ≤ F a b := mul_nonneg (mul_nonneg
    (mul_nonneg (pow_nonneg hx _) (pow_nonneg ht _)) (hf a)) (hf b)
  have e : bothProd n F = x^(2*n*2^(2*n))*t^sumDistances n := by
    unfold F
    rw [both_mul,both_mul,both_mul,both_const,distance_prod,← pow_mul]
    simp only [bothProd,mult_const,mult_pow,hu,one_pow,mul_one]
  rw [← e]
  refine le_trans (b:=bothProd n A) ?_
    ((amgm2 n ha).trans (pow_le_pow_left₀ (E_nonneg ha _ _) (ub n) _))
  exact mult_mono n (fun a => mult_nn _ (nn a))
    fun a la => mult_mono _ (nn a) fun b lb => dom n a b la lb
end
end Grid91

namespace Grid91
open BinaryInput Edit91 Filter
noncomputable section
set_option autoImplicit false

theorem rational_bound {x t U : ℝ} (hx : 0 ≤ x) (ht : 0 < t) (ht' : t ≤ 1)
    (hU : 0 ≤ U) (ub : ∀ n, x^(2*n*2^(2*n))*t^sumDistances n ≤ U^(2^(2*n)))
    {p q : ℕ} (hq : 0 < q) (power : 1 < x^(2*q)*t^p) : (p:ℝ)/q ≤ C91 := by
  apply lower hq
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (U^q) power
  filter_upwards [eventually_ge_atTop m] with n hn
  by_contra! h
  have e := pow_le_pow_left₀
    (mul_nonneg (pow_nonneg hx _) (pow_nonneg ht.le _)) (ub n) q
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul] at e
  have weak := pow_le_pow_of_le_one ht.le ht' h
  have z : ((x^(2*q)*t^p)^n)^(2^(2*n)) ≤ (U^q)^(2^(2*n)) := by
    rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul,← pow_mul,
      ← Nat.mul_assoc p,show 2*q*(n*2^(2*n)) = 2*n*2^(2*n)*q by ring,Nat.mul_comm q (2^(2*n))]
    exact (mul_le_mul_of_nonneg_left weak (pow_nonneg hx _)).trans e
  exact (not_le_of_gt (hm.trans_le (pow_le_pow_right₀ power.le hn)))
    ((pow_le_pow_iff_left₀ (pow_nonneg (le_trans zero_le_one power.le) _)
      (pow_nonneg hU _) (by positivity)).mp z)

theorem strict {x t U : ℝ} (hx : 0 ≤ x) (ht : 0 < t) (ht' : t ≤ 1)
    (hU : 0 ≤ U) (ub : ∀ n, x^(2*n*2^(2*n))*t^sumDistances n ≤ U^(2^(2*n)))
    {p q : ℕ} (hq : 0 < q) (power : 1 < x^(2*q)*t^p) : (p:ℝ)/q < C91 := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1/t) power
  have kp : 0 < k := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,pow_zero] at hk
    exact (not_lt_of_ge ht') (by simpa using (div_lt_iff₀ ht).mp hk)
  have h : 1 < x^(2*(q*k))*t^(p*k+1) := by
    rw [← mul_assoc,pow_mul,pow_succ,pow_mul t,← mul_assoc,← mul_pow]
    exact (div_lt_iff₀ ht).mp hk
  refine lt_of_lt_of_le ?_ (rational_bound hx ht ht' hU ub (Nat.mul_pos hq kp) h)
  have r : 0 < (q:ℝ) := by exact_mod_cast hq
  have j : 0 < (k:ℝ) := by exact_mod_cast kp
  push_cast
  rw [div_lt_div_iff₀ r (mul_pos r j)]
  linarith only [r]

theorem from_nat {X T D p q : ℕ} (hd : 0 < D)
    (h : D^(2*q)*D^p < X^(2*q)*T^p) :
    1 < ((X:ℝ)/D)^(2*q)*((T:ℝ)/D)^p := by
  have d : 0 < (D:ℝ) := by exact_mod_cast hd
  rw [div_pow,div_pow,div_mul_div_comm,one_lt_div (mul_pos (pow_pos d _) (pow_pos d _))]
  exact_mod_cast h

end
end Grid91

namespace Grid91.Book
open BinaryInput
noncomputable section
set_option autoImplicit false
variable (b : Book)

def x : ℝ := (b.X:ℝ)/b.D
def t : ℝ := (b.T:ℝ)/b.D
def z (a : Bits) (h : Bool) : ℝ := ((b.Z a h).1:ℝ)/(b.Z a h).2
def F : Bits → ℝ
  | [] => 1
  | h::a => b.z a h * F a

def mass (a c : Bits) : ℝ :=
  b.x^(a.length+c.length)*b.t^edit (b.word a) (b.word c)*b.F a*b.F c
def L (a c : Bits) := b.mass a c * b.B * (b.P (b.S a c) : ℝ)
def R (a c : Bits) := b.L c a

theorem mass_symm (a c : Bits) : b.mass a c = b.mass c a := by
  unfold mass
  rw [Nat.add_comm,Grid91.symm]; ring

structure Params : Prop where
  posD : 0 < b.D
  posT : 0 < b.T
  small : b.T ≤ b.D

variable {b}
theorem Params.hd (p : b.Params) : 0 < (b.D:ℝ) := by exact_mod_cast p.posD
theorem Params.ht (p : b.Params) : 0 < b.t :=
  div_pos (by exact_mod_cast p.posT) p.hd
theorem Params.ht' (p : b.Params) : b.t ≤ 1 :=
  (div_le_one p.hd).mpr (by exact_mod_cast p.small)
theorem x_nn (b : Book) : 0 ≤ b.x := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
theorem F_nn (b : Book) (a : Bits) : 0 ≤ b.F a := by
  induction a with
  | nil => exact zero_le_one
  | cons h a ih =>
    rw [F]
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ih

theorem Params.nn (p : b.Params) (a c) : 0 ≤ b.mass a c :=
  mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg b.x_nn _) (pow_nonneg p.ht.le _))
    (b.F_nn _)) (b.F_nn _)

theorem Valid.price_ok (v : b.Valid) (a : Bits) (h : Bool) : b.good (b.Z a h) :=
  (v.forward (v.cover a []) h).2.1

theorem Valid.unit (v : b.Valid) (n) : mult n b.F = 1 := by
  apply cancel b.z _ b.F rfl (fun _ _ => rfl)
  intro a
  have z0 : 0 < ((b.Z a false).1:ℝ) := by exact_mod_cast (v.price_ok a false).1
  have z1 : 0 < ((b.Z a false).2:ℝ) := by exact_mod_cast (v.price_ok a false).2.1
  change ((b.Z a false).1:ℝ)/(b.Z a false).2 *
    (((b.Z a false).2:ℝ)/(b.Z a false).1) = _
  field_simp

theorem Valid.discount (v : b.Valid) (p : b.Params) (a : Bits) (h : Bool) :
    b.x*b.t*b.z a h ≤ rho := by
  have hi := v.price_ok a h
  have zd : 0 < ((b.Z a h).2:ℝ) := by exact_mod_cast hi.2.1
  have c : (100:ℝ)*b.X*b.T*(b.Z a h).1 ≤ 99*b.D*b.D*(b.Z a h).2 := by
    exact_mod_cast hi.2.2
  have := p.hd
  unfold x t z rho
  field_simp
  linarith only [c]

theorem axis (b : Book) (a : Bits) :
    edit (b.word a) (b.word []) = a.length := by
  have lo := (lenLower (attains (b.word a) (b.word []))).1
  have len (u) : (b.word u).length = u.length + (pad b.w).length := List.length_append
  rw [len,len,List.length_nil] at lo
  have up : Align (b.word a) (b.word []) a.length := by
    clear lo
    induction a with
    | nil => exact diagonal _
    | cons h a ih => exact Align.delete h ih
  have := best up
  omega

theorem Valid.boundary (v : b.Valid) (p : b.Params) (a : Bits) :
    b.mass a [] ≤ rho^a.length := by
  induction a with
  | nil => simp [mass,axis,F]
  | cons h a ih =>
    have eq : b.mass (h::a) [] = b.mass a [] * (b.x*b.t*b.z a h) := by
      simp only [mass,axis,List.length_cons,List.length_nil,Nat.add_zero,F,pow_succ]; ring
    rw [eq,List.length_cons,pow_succ]
    exact (mul_le_mul_of_nonneg_left (v.discount p a h) (p.nn _ _)).trans
      (mul_le_mul_of_nonneg_right ih rho_pos.le)

theorem Valid.side (v : b.Valid) (p : b.Params) (a : Bits) :
    b.L [] a ≤ (b.B:ℝ)*b.M*rho^a.length := by
  have h : (b.P (b.S [] a) : ℝ) ≤ b.M := by exact_mod_cast (v.unpack (v.cover [] a)).2.2.1
  unfold L
  rw [mass_symm]
  calc
    _ ≤ b.mass a [] * b.B * (b.M:ℝ) :=
      mul_le_mul_of_nonneg_left h (mul_nonneg (p.nn _ _) (Nat.cast_nonneg _))
    _ ≤ rho^a.length * b.B * b.M :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (v.boundary p _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    _ = _ := by ring

theorem Params.adjust (p : b.Params) (a c : Bits) (h : Bool) :
    (↑(if b.change a c h = -1 then b.T else if b.change a c h = 0 then 1 else b.D) : ℝ) *
        b.t^edit (b.word (h::a)) (b.word c) =
    (↑(if b.change a c h = -1 then b.D else if b.change a c h = 0 then 1 else b.T) : ℝ) *
        b.t^edit (b.word a) (b.word c) := by
  have q := lipschitz (b.word a) (b.word c) h
  have eq : b.change a c h = (edit (b.word (h::a)) (b.word c) : ℤ) -
      edit (b.word a) (b.word c) := rfl
  change -1 ≤ b.change a c h ∧ b.change a c h ≤ 1 at q
  have r : b.change a c h = -1 ∨ b.change a c h = 0 ∨ b.change a c h = 1 := by omega
  have hd := p.hd
  rcases r with r|r|r
  · have e : edit (b.word a) (b.word c) = edit (b.word (h::a)) (b.word c)+1 := by omega
    rw [ite_eq_left r,ite_eq_left r,e,pow_succ]; unfold t; field_simp
  · have e : edit (b.word a) (b.word c) = edit (b.word (h::a)) (b.word c) := by omega
    simp [e,r]
  · have e : edit (b.word (h::a)) (b.word c) = edit (b.word a) (b.word c)+1 := by omega
    rw [e,pow_succ]
    norm_num [r]
    unfold t; field_simp

theorem Valid.balance (v : b.Valid) (p : b.Params) (a c : Bits) (h : Bool) :
    (b.den (b.Z a h) (b.change a c h) : ℝ) * b.mass (h::a) c * b.B =
      2 * b.num (b.Z a h) (b.change a c h) * b.mass a c := by
  have hd := p.hd
  have zd : 0 < ((b.Z a h).2:ℝ) := by exact_mod_cast (v.price_ok a h).2.1
  have ht := p.adjust a c h
  unfold mass num den
  rw [List.length_cons,Nat.succ_add,pow_succ,F]
  simp only [Nat.cast_mul,Nat.cast_ofNat]
  unfold x z
  field_simp
  exact by
    generalize (if b.change a c h = -1 then b.T else if b.change a c h = 0 then 1 else b.D) = m at *
    generalize (if b.change a c h = -1 then b.D else if b.change a c h = 0 then 1 else b.T) = n at *

    calc
      _ = (b.X:ℝ)*((b.X:ℝ)/b.D)^(a.length+c.length)*(b.Z a h).1*b.F a*b.F c*b.B *
          (m*b.t^edit (b.word (h::a)) (b.word c)) := by ring
      _ = _ := by rw [ht]; ring

theorem Valid.one (v : b.Valid) (p : b.Params) (a c : Bits) (h : Bool) :
    b.L (h::a) c ≤ 2*(b.pay a c h).2*b.mass a c := by
  have ok := v.forward (v.cover a c) h
  let d := b.den (b.Z a h) (b.change a c h)
  have hd : 0 < (d:ℝ) := by
    suffices 0 < d by exact_mod_cast this
    have z := ok.2.1.2.1
    have dpos := p.posD
    have tpos := p.posT
    unfold d den
    split_ifs <;> positivity
  have hcast : (b.num (b.Z a h) (b.change a c h) : ℝ)*b.P (b.S (h::a) c) ≤
      (b.pay a c h).2 * (d:ℝ) := by exact_mod_cast ok.2.2
  apply le_of_mul_le_mul_left _ hd
  unfold L d
  rw [← mul_assoc,← mul_assoc,v.balance p]
  linarith only [mul_le_mul_of_nonneg_right hcast (p.nn a c)]

theorem Valid.direction (v : b.Valid) (p : b.Params) (a c : Bits) :
    (b.L (false::a) c + b.L (true::a) c)/2 ≤ b.worst (b.S a c)*b.mass a c := by
  have h : ((b.pay a c false).2:ℝ) + (b.pay a c true).2 ≤ b.worst (b.S a c) := by
    exact_mod_cast (v.both (v.cover a c)).2.2
  linarith only [v.one p a c false,v.one p a c true,mul_le_mul_of_nonneg_right h (p.nn a c)]

theorem Valid.total (v : b.Valid) (p : b.Params) (a c : Bits) :
    0 ≤ b.L a c + b.R a c := by
  have h : 0 < (b.P (b.S a c):ℝ) + b.P (b.S c a) := by
    exact_mod_cast (v.unpack (v.cover a c)).2.2.2.1
  unfold R L
  rw [mass_symm b c a,← mul_add]
  exact mul_nonneg (mul_nonneg (p.nn _ _) (Nat.cast_nonneg _)) h.le

theorem Valid.local_bound (v : b.Valid) (p : b.Params) (a c : Bits) :
    b.mass a c + (b.L (false::a) c + b.L (true::a) c)/2 +
    (b.R a (false::c) + b.R a (true::c))/2 ≤ b.L a c + b.R a c := by
  have h : (1:ℝ) + b.worst (b.S a c) + b.worst (b.S c a) ≤
      b.B * ((b.P (b.S a c):ℝ) + b.P (b.S c a)) := by
    have hi : (1:ℤ) + b.worst (b.S a c) + b.worst (b.S c a) ≤
        b.B * (b.P (b.S a c) + b.P (b.S c a)) := by
      have hh := (v.unpack (v.cover a c)).2.2.2.2
      change b.worst (b.S a c) + b.worst (b.S c a) <
        (b.B:ℤ) * (b.P (b.S a c) + b.P (b.S c a)) at hh
      omega
    exact_mod_cast hi
  have u := v.direction p c a
  rw [mass_symm b c a] at u
  unfold R
  have e : b.L a c + b.L c a =
      b.B * ((b.P (b.S a c):ℝ) + b.P (b.S c a)) * b.mass a c := by
    unfold L
    rw [mass_symm b c a]; ring
  rw [e]
  linarith only [u,v.direction p a c,mul_le_mul_of_nonneg_right h (p.nn a c)]

theorem Valid.estimate (v : b.Valid) (p : b.Params) (n) :
    b.x^(2*n*2^(2*n))*b.t^sumDistances n ≤ (200*((b.B:ℝ)*b.M))^(2^(2*n)) := by
  have ub := bounded (K:=(b.B:ℝ)*b.M) (by positivity) p.nn (v.total p)
    (v.local_bound p) (v.side p) (v.side p)
  apply squeeze b.F b.x_nn p.ht.le b.F_nn v.unit p.nn ub _ n
  intro k a c ha hc
  have he : edit (b.word a) (b.word c) ≤ edit a c := by
    have h := edit_append a c (pad b.w) (pad b.w)
    have t := best (diagonal (pad b.w))
    unfold word
    omega
  unfold mass
  rw [ha,hc,two_mul k]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one p.ht.le p.ht' he)
      (pow_nonneg b.x_nn _)) (b.F_nn _)) (b.F_nn _)

theorem Valid.conclusion (v : b.Valid) (p : b.Params) {u q : ℕ} (hq : 0 < q)
    (power : b.D^(2*q)*b.D^u < b.X^(2*q)*b.T^u) : (u:ℝ)/q < Edit91.C91 :=
  strict b.x_nn p.ht p.ht' (by positivity) (v.estimate p) hq (from_nat p.posD power)

end
end Grid91.Book

#print axioms BinaryInput.uniform
#print axioms Edit91.converges
#print axioms Grid91.Data.complete
#print axioms Grid91.Book.Valid.conclusion
