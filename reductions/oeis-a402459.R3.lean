import OMAStatements.S_oeis_a402459

/-!
# A402459 — the carry between the two halves

Credit: @mn4wdrvvbk-concorde. Original statement by @rodolfoquint.
Source: https://oeis.org/A402459 . The repunit identity is also used in
the first reduction by @jiyongparkphysics. Liuning Peng (@Magicalliuning)
previously proved the ternary rigidity and the scaled odd overlap bound,
independently proved below in the quotient and remainder formulation.
See odd_lead_rigidity and odd_lead_scaled in
https://gist.github.com/Magicalliuning/0cfaeb13480c40a73a6a8f9fc1922da9 .

Let T = 3^n. For length 2n+1 write x = T + u. The high and low blocks
of x² after the leading 1 are 2u+c and b, where u² = Tc+b. The carry c
is at least every power of three dividing u. This leaves H1.

For length 2n put y = T - u and complement every input bit. The resulting
integer has high and low blocks 2u-1-c and T-1-b, where u² = Tc+b.
Its two blocks must also use only 0 and 1. H2 treats the no-carry
boundary independently of H3, where the blocks interact through c.
All three problems involve only integers and modular digit tests.
-/

namespace OMA.R_oeis_a402459_R3

private theorem to_digits (m : ℕ) (hm : 2 ∉ Nat.digits 3 m) :
    ∀ i : ℕ, m / 3^i % 3 ≤ 1 := by
  intro i
  induction i generalizing m with
  | zero =>
    by_cases h : m = 0
    · simp [h]
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 3) h, List.mem_cons] at hm
    simp only [pow_zero, Nat.div_one]
    omega
  | succ i ih =>
    by_cases h : m = 0
    · simp [h]
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 3) h, List.mem_cons] at hm
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    exact ih _ (fun g => hm (Or.inr g))

private theorem upper {z : ℕ} (h : ∀ i : ℕ, z / 3^i % 3 ≤ 1) (k : ℕ) :
    ∀ i : ℕ, z / 3^k / 3^i % 3 ≤ 1 := by
  intro i
  rw [Nat.div_div_eq_div_mul, ← pow_add]
  exact h _

private theorem lower {z : ℕ} (h : ∀ i : ℕ, z / 3^i % 3 ≤ 1) (k : ℕ) :
    ∀ i : ℕ, z % 3^k / 3^i % 3 ≤ 1 := by
  intro i
  by_cases ik : i < k
  · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ k from ik)
    rw [show k = i + (1+j) by omega, pow_add, Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd _ (show 3 ∣ 3^(1+j) by rw [pow_add, pow_one]; exact dvd_mul_right _ _)]
    exact h _
  · have H := Nat.mod_lt z (show 0 < 3^k by positivity)
    rw [Nat.div_eq_of_lt (lt_of_lt_of_le H (Nat.pow_le_pow_right (by decide) (by omega)))]
    decide

/-- Once u agrees with 2 to two ternary places, the first nonzero
    deviation would put a 2 into either 2u or the square of u. -/
private theorem freeze (b : ℕ) : ∀ j : ℕ, 4 < 3^j →
    (∀ i : ℕ, 2 * (2 + 3^j * b) / 3^i % 3 ≤ 1) →
    (∀ i : ℕ, (2 + 3^j * b)^2 / 3^i % 3 ≤ 1) → b = 0 := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro j lt hd hs
    have d := hd j
    have s := hs j
    rw [show 2 * (2 + 3^j * b) = 4 + 3^j * (2*b) by ring,
      Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt lt] at d
    rw [show (2 + 3^j * b)^2 = 4 + 3^j * (4*b + 3^j * b^2) by ring,
      Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt lt, zero_add,
      Nat.add_mod, Nat.mod_eq_zero_of_dvd (show 3 ∣ 3^j * b^2 from
        dvd_mul_of_dvd_left (dvd_pow_self _ (by intro h; simp [h] at lt)) _)] at s
    by_cases h : b = 0
    · exact h
    simp only [zero_add] at d
    simp only [add_zero, Nat.mod_mod] at s
    have rb : b%3=0 := by
      rw [show (2*b)%3 = (2*(b%3))%3 by rw [Nat.mul_mod, Nat.mod_eq_of_lt (by decide : 2<3)]] at d
      rw [show (4*b)%3 = b%3 by rw [Nat.mul_mod]; norm_num] at s
      omega
    have eq : b = 3 * (b/3) := by omega
    have e : 2 + 3^(j+1) * (b/3) = 2 + 3^j * b := by
      rw [pow_succ, mul_assoc, ← eq]
    have w := ih (b/3) (by omega) (j+1) (by rw [pow_succ]; omega)
      (by rw [e]; exact hd) (by rw [e]; exact hs)
    omega

/-- In fact the only nonzero possibilities are 2 times a power of 3. -/
theorem rigidity (u : ℕ) (hd : ∀ i : ℕ, 2*u / 3^i % 3 ≤ 1)
    (hs : ∀ i : ℕ, u^2 / 3^i % 3 ≤ 1) : u = 0 ∨ ∃ k : ℕ, u = 2 * 3^k := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    by_cases z : u = 0
    · exact Or.inl z
    by_cases v : u % 3 = 0
    · have eq : u = 3 * (u/3) := by omega
      have d := upper hd 1
      have s := upper hs 2
      rw [show 2*u = 3 * (2*(u/3)) by omega, pow_one, Nat.mul_div_cancel_left _ (by decide)] at d
      rw [show u^2 = 3^2 * (u/3)^2 by rw [← mul_pow, ← eq],
        Nat.mul_div_cancel_left _ (by decide)] at s
      rcases ih (u/3) (by omega) d s with h|⟨k,h⟩
      · omega
      · exact Or.inr ⟨k+1, by rw [pow_succ]; omega⟩
    have h0 := hd 0
    have h1 := hd 1
    have h2 := hs 1
    simp only [pow_zero, pow_one, Nat.div_one] at h0 h1 h2
    have seed : ∀ r ∈ List.range 9, r % 3 ≠ 0 → 2*r%3 ≤ 1 → 2*r/3%3 ≤ 1 →
        r^2%9/3 ≤ 1 → r = 2 := by decide
    have sn : u^2%9/3 ≤ 1 := by
      rw [show (9:ℕ) = 3*3 by decide, Nat.mod_mul_right_div_self]
      exact h2
    rw [Nat.pow_mod] at sn
    have t : 2*(u%9)/3%3 ≤ 1 := by
      rw [← Nat.mod_mul_right_div_self, show 3*3 = 9 by decide,
        show 2*(u%9)%9 = 2*u%9 by rw [Nat.mul_mod 2 u],
        show (9:ℕ) = 3*3 by decide, Nat.mod_mul_right_div_self]
      exact h1
    have hu := seed (u%9) (List.mem_range.mpr (by omega)) (by omega) (by omega) t sn
    have e : 2 + 3^2 * (u/9) = u := by norm_num; omega
    have b := freeze (u/9) 2 (by decide) (by rw [e]; exact hd) (by rw [e]; exact hs)
    exact Or.inr ⟨0, by simp; omega⟩

private theorem split {m a b n : ℕ} (h : ∀ i : ℕ, m / 3^i % 3 ≤ 1)
    (e : m = b + 3^n * a) (lt : b < 3^n) :
    (∀ i : ℕ, a / 3^i % 3 ≤ 1) ∧ (∀ i : ℕ, b / 3^i % 3 ≤ 1) := by
  have H := upper h n
  have K := lower h n
  rw [e, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt lt, zero_add] at H
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt] at K
  exact ⟨H,K⟩

private theorem carry_large {n u c b : ℕ} (hu : u % 2 = 1)
    (hs : u^2 = b + 3^n*c) (lt : b < 3^n)
    (hd : ∀ i : ℕ, (2*u+c) / 3^i % 3 ≤ 1)
    (hb : ∀ i : ℕ, b / 3^i % 3 ≤ 1) (k : ℕ) (hk : 3^k ∣ u) : 3^k ≤ c := by
  by_contra! h
  obtain ⟨v,hv⟩ := hk
  have ha : 2*u+c = c + 3^k * (2*v) := by rw [hv]; ring
  obtain ⟨h2,hc⟩ := split hd ha h
  have join : ∀ a d j : ℕ, d < 3^j → (∀ i : ℕ, a / 3^i % 3 ≤ 1) →
      (∀ i : ℕ, d / 3^i % 3 ≤ 1) → ∀ i : ℕ, (d + 3^j*a) / 3^i % 3 ≤ 1 := by
    intro a d j dj A D i
    by_cases ij : i < j
    · have hmod : (d + 3^j*a) % (3^i*3) = d % (3^i*3) := by
        have dvd : 3^i*3 ∣ 3^j*a := by
          rw [← pow_succ]
          exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow _ ij) _
        obtain ⟨z,hz⟩ := dvd
        rw [hz, Nat.add_mul_mod_self_left]
      rw [← Nat.mod_mul_right_div_self, hmod, Nat.mod_mul_right_div_self]
      exact D _
    · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show j ≤ i by omega)
      rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt dj, zero_add]
      exact A _
  have E : ∀ i : ℕ, 2*u / 3^i % 3 ≤ 1 := by
    rw [show 2*u = 0 + 3^k*(2*v) by rw [hv]; ring]
    exact join _ _ _ (by positivity) h2 (by simp)
  have S : ∀ i : ℕ, u^2 / 3^i % 3 ≤ 1 := by
    rw [hs]
    exact join _ _ _ lt hc hb
  rcases rigidity u E S with z | ⟨r,z⟩ <;> omega

private theorem sq4 (z : ℕ) : z^2 % 4 = 0 ∨ z^2 % 4 = 1 := by
  rw [Nat.pow_mod]
  have h : ∀ i ∈ List.range 4, i^2%4=0 ∨ i^2%4=1 := by decide
  exact h _ (List.mem_range.mpr (by omega))

private theorem odd_pow (n : ℕ) : 3^n % 2 = 1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ, Nat.mul_mod, ih]

private theorem root_mod {x y L : ℕ} (len : 0 < L)
    (eq : 2*y^2 + 1 = 2*x^2 + 3^L) : 3 ∣ x := by
  have P (z : ℕ) : (z%3=0 ∧ z^2%3=0) ∨ (z%3≠0 ∧ z^2%3=1) := by
    rw [Nat.pow_mod]
    rcases (show z%3=0 ∨ z%3=1 ∨ z%3=2 by omega) with w|w|w <;> rw [w] <;> decide
  have X := P x
  have Y := P y
  have h : 3 ∣ 3^L := dvd_pow_self _ len.ne'
  omega

private theorem bounded (v n : ℕ) (h : ∀ i : ℕ, v / 3^i % 3 ≤ 1)
    (lt : v < 3^n) : 2*v < 3^n := by
  induction n generalizing v with
  | zero => simp at lt; simp [lt]
  | succ n ih =>
    rw [pow_succ'] at lt ⊢
    have d := h 0
    simp only [pow_zero,Nat.div_one] at d
    have t := upper h 1
    rw [pow_one] at t
    have r := ih (v/3) t (by omega)
    omega

/-- All remaining odd lengths have a carry at least as large as the
    full power of three dividing the root displacement. -/
def H1 : Prop := ∀ n u c b y : ℕ, 0 < n → 4*u < 3^n → u%2 = 1 → 3 ∣ u →
    (∀ k : ℕ, 3^k ∣ u → 3^k ≤ c) →
    2*b < 3^n → 2*(2*u+c) < 3^n → u^2 = b + 3^n*c →
    (∀ i : ℕ, b / 3^i % 3 ≤ 1) → (∀ i : ℕ, (2*u+c) / 3^i % 3 ≤ 1) →
    2*y^2 + 1 ≠ 5*(3^n)^2 + 2*(b + 3^n*(2*u+c))

/-- The even case with no carry from the square of the displacement.
    The two blocks of the complement are 2u-1 and 3^n-1-u². -/
def H2 : Prop := ∀ n u x : ℕ, 2 ≤ n → 0 < u → 10*u < 3^n → 3 ∣ x →
    u^2 < 3^n → 3^n ≤ 2*u^2+1 →
    (∀ i : ℕ, (2*u-1) / 3^i % 3 ≤ 1) →
    (∀ i : ℕ, (3^n-1-u^2) / 3^i % 3 ≤ 1) →
    2*x^2 + 4*u*3^n ≠ (3^n)^2 + 2*u^2 + 1

/-- The even case with a positive carry c. Here a and b are the
    high and low blocks of the complement. -/
def H3 : Prop := ∀ n u a b c x : ℕ, 2 ≤ n → 0 < u → 10*u < 3^n → 3 ∣ x →
    0 < c → a+c+1 = 2*u → u^2+b+1 = 3^n*(c+1) →
    2*a < 3^n → 2*b < 3^n →
    (∀ i : ℕ, a / 3^i % 3 ≤ 1) → (∀ i : ℕ, b / 3^i % 3 ≤ 1) →
    2*x^2 + 2*(b+3^n*a) + 1 ≠ (3^n)^2

theorem odd_case (step : H1) (x y n : ℕ) (hx : 3 ∣ x)
    (low : (3^n)^2 ≤ x^2) (high : 2*x^2 < 3*(3^n)^2)
    (dig : ∀ i : ℕ, x^2 / 3^i % 3 ≤ 1)
    (eq : 2*y^2 + 1 = 2*x^2 + 3*(3^n)^2) : False := by
  have xge : 3^n ≤ x := by nlinarith
  obtain ⟨u,xu⟩ := Nat.exists_eq_add_of_le xge
  have limit : 4*u < 3^n := by
    by_contra! h
    have t : 5*3^n ≤ 4*x := by omega
    nlinarith [Nat.mul_self_le_mul_self t]
  have hp := odd_pow n
  have odd : u % 2 = 1 := by
    have t : (3^n)^2 % 8 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, Nat.pow_mod]
      norm_num
    have tx := sq4 x
    have ty := sq4 y
    have parity (z : ℕ) : z^2%2 = z%2 := by
      rw [Nat.pow_mod]; rcases (show z%2=0 ∨ z%2=1 by omega) with w|w <;> rw [w]
    have b := parity x
    omega
  have pos : 0 < n := by
    by_contra! h
    rw [show n=0 by omega, pow_zero] at limit
    omega
  have ht : 3 ∣ 3^n := dvd_pow_self _ pos.ne'
  have hu : 3 ∣ u := by omega
  let c := u^2 / 3^n
  let b := u^2 % 3^n
  have sub : u^2 = b + 3^n * c := (Nat.mod_add_div _ _).symm
  have lt : b < 3^n := Nat.mod_lt _ (by positivity)
  have ex : x^2 = (b + 3^n*(2*u+c)) + 3^(n+n)*1 := by
    rw [pow_add]; nlinarith
  have ll : b + 3^n*(2*u+c) < 3^(n+n) := by
    rw [pow_add] at ex ⊢
    nlinarith
  have small := (split dig ex ll).2
  obtain ⟨da,db⟩ := split small (a:=2*u+c) rfl lt
  have al : 2*u+c < 3^n := by
    rw [pow_add] at ll
    exact Nat.lt_of_mul_lt_mul_left (show 3^n * (2*u+c) < 3^n * 3^n by omega)
  apply step n u c b y pos limit odd hu (carry_large odd sub lt da db)
    (bounded b n db lt) (bounded _ n da al) sub db da
  rw [pow_add] at ex
  nlinarith

theorem even_case (zero : H2) (pos : H3) (x y n D : ℕ) (hx : 3 ∣ x)
    (xp : 0 < x^2) (low : (3^n)^2 ≤ 3*x^2)
    (dig : ∀ i : ℕ, D / 3^i % 3 ≤ 1)
    (ec : 2*x^2 + 2*D + 1 = (3^n)^2)
    (eq : 2*y^2 + 1 = 2*x^2 + (3^n)^2) : False := by
  have xg : 3 ≤ x := by
    have h : 0 < x := by by_contra! h; simp [show x=0 by omega] at xp
    omega
  have nn : 2 ≤ n := by
    by_contra! h
    have t : 3^n ≤ 3^1 := Nat.pow_le_pow_right (by decide) (by omega)
    nlinarith [Nat.mul_self_le_mul_self t, Nat.mul_self_le_mul_self xg]
  have big : 9 ≤ 3^n := Nat.pow_le_pow_right (n:=3) (i:=2) (by decide) nn
  have yl : y < 3^n := by nlinarith
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le yl.le
  have up : 0 < u := by omega
  have us : 10*u < 3^n := by
    by_contra! h
    have t : 10*y ≤ 9 * 3^n := by omega
    nlinarith [Nat.mul_self_le_mul_self t, Nat.mul_self_le_mul_self big]
  let a := D / 3^n
  let b := D % 3^n
  have dec : D = b + 3^n*a := (Nat.mod_add_div _ _).symm
  have bl : b < 3^n := Nat.mod_lt _ (by positivity)
  have al : a < 3^n := by
    apply Nat.lt_of_mul_lt_mul_left (a:=3^n)
    nlinarith
  obtain ⟨da,db⟩ := split dig dec bl
  have ba := bounded _ _ da al
  have bb := bounded _ _ db bl
  have sub : u^2+b+1+3^n*a = 3^n*(2*u) := by
    have h : (3^n)^2 + u^2 = y^2 + 3^n*(2*u) := by rw [hu]; ring
    nlinarith
  have small : a < 2*u :=
    Nat.lt_of_mul_lt_mul_left (show 3^n*a < 3^n*(2*u) by omega)
  obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le (show a+1 ≤ 2*u from small)
  have card : u^2+b+1 = 3^n*(c+1) := by nlinarith [congrArg (fun z => 3^n*z) hc]
  by_cases z : c=0
  · have atag : 2*u-1 = a := by omega
    rw [z, zero_add, mul_one] at card
    have btag : 3^n-1-u^2 = b := by omega
    apply zero n u x nn up us hx (by omega) (by omega)
      (by rw [atag]; exact da) (by rw [btag]; exact db)
    nlinarith [congrArg (fun z => 3^n*z) hc]
  · apply pos n u a b c x nn up us hx (by omega) (by omega) card ba bb da db
    rw [← dec]
    exact ec

private theorem blocks (ds : List ℕ) (h : ∀ d ∈ ds, d ≤ 1) :
    (∀ i : ℕ, Nat.ofDigits 3 ds / 3^i % 3 ≤ 1) ∧
    2*Nat.ofDigits 3 ds < 3^ds.length := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have hd := h d (List.mem_cons_self ..)
    obtain ⟨di,bd⟩ := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    simp only [Nat.ofDigits_cons, List.length_cons, pow_succ]
    constructor
    · intro i
      cases i with
      | zero => rw [pow_zero,Nat.div_one,Nat.add_mul_mod_self_left]; omega
      | succ i =>
        rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide),
          Nat.div_eq_of_lt (by omega : d < 3), zero_add]
        exact di _
    · omega

private theorem identity (ds : List ℕ) (h : ∀ d ∈ ds, d ≤ 1) :
    2*Nat.ofDigits 3 (ds.map (fun d => d+1)) + 1 = 2*Nat.ofDigits 3 ds + 3^ds.length ∧
    2*Nat.ofDigits 3 ds + 2*Nat.ofDigits 3 (ds.map (fun d => 1-d)) + 1 = 3^ds.length := by
  induction ds with
  | nil => decide
  | cons d ds ih =>
    have hd := h d (List.mem_cons_self ..)
    obtain ⟨e,f⟩ := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    simp only [List.map_cons, Nat.ofDigits_cons, List.length_cons, pow_succ]
    omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a402459.main := by
  intro odd zero pos
  rintro ⟨m,hm,⟨x,hx⟩,hd,⟨y,hy⟩⟩
  let L := (Nat.digits 3 m).length
  let D := Nat.ofDigits 3 ((Nat.digits 3 m).map (fun d => 1-d))
  have clean : ∀ d ∈ Nat.digits 3 m, d ≤ 1 := by
    intro d h
    have hl := Nat.digits_lt_base (by decide : 1 < 3) h
    have ne : d ≠ 2 := fun e => hd (e ▸ h)
    omega
  have E := identity _ clean
  rw [Nat.ofDigits_digits, hy] at E
  have xx : m = x^2 := by rw [pow_two]; exact hx
  have p : 0 < x^2 := xx ▸ hm
  obtain ⟨eq,ec⟩ := E
  change 2*(y*y) + 1 = 2*m + 3^L at eq
  change 2*m + 2*D + 1 = 3^L at ec
  rw [xx, ← pow_two] at eq
  rw [xx] at ec
  have len : 0 < L := by
    by_contra! h
    rw [show L=0 by omega, pow_zero] at ec
    omega
  have mod3 := root_mod len eq
  have low := Nat.base_pow_length_digits_le 3 m (by decide) hm.ne'
  change 3^L ≤ 3*m at low
  rw [xx] at low
  let n := L/2
  rcases (show L = n+n+1 ∨ L = n+n by dsimp [n]; omega) with oddL | evenL
  · have hL : 3^L = 3*(3^n)^2 := by rw [oddL, pow_succ', pow_add, pow_two]
    rw [hL] at eq ec low
    have h := to_digits m hd
    rw [xx] at h
    exact odd_case odd x y n mod3 (by omega) (by omega) h eq
  · have hL : 3^L = (3^n)^2 := by rw [evenL, pow_add, pow_two]
    rw [hL] at eq ec low
    have h : ∀ i : ℕ, D / 3^i % 3 ≤ 1 := by
      apply (blocks ((Nat.digits 3 m).map (fun d => 1-d)) ?_).1
      intro d hd'
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hd'
      omega
    exact even_case zero pos x y n D mod3 p low h ec eq

end OMA.R_oeis_a402459_R3
