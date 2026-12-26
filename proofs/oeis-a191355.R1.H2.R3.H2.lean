import OMAReductions.R_oeis_a191355_R1_H2_R3

-- Step oeis-a191355.R1.H2.R3.H2: hypothesis H2 of reduction oeis-a191355.R1.H2.R3
-- Credit: @huurou
-- H2 := ∀ t : ℕ, IsPal (1000000000000*t+920000000007) →   ¬ IsPal ((1000000000000*t+920000000007)^3)

/-!
A palindrome ending in 920000000007 and its cube must have the leading
blocks specified by the reversed suffixes. The interval test leaves a
finite tree of admissible extensions. None can end at a palindrome.

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/206840
-- The digit and interval lemmas, state transition, and tree test adapt
-- @bdharris26's PalindromeCubes72 in reductions/oeis-a191355.R1.H2.R3.lean.
-/
namespace PalindromeCubesSuffix920

private abbrev Pal (n : ℕ) := (Nat.digits 10 n).reverse = Nat.digits 10 n
private abbrev len (n : ℕ) := (Nat.digits 10 n).length

-- Read the low d digits of a natural in reverse order, with zeros padded.
private def reversedLow (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => 10*reversedLow n d + n/10^d%10

private theorem mirror {n d : ℕ} (h : Pal n) (hd : d < len n) :
    n/10^d%10 = n/10^(len n-1-d)%10 := by
  have hv : (Nat.digits 10 n)[d]? = (Nat.digits 10 n)[len n-1-d]? := by
    calc
      _ = (Nat.digits 10 n).reverse[d]? := congrArg (fun l : List ℕ => l[d]?) h.symm
      _ = _ := List.getElem?_reverse hd
  have hr : len n-1-d < len n := by omega
  rw [List.getElem?_eq_getElem hd, List.getElem?_eq_getElem hr] at hv
  rw [← Nat.getD_digits n d (by decide : 2≤10),
    ← Nat.getD_digits n (len n-1-d) (by decide : 2≤10),
    List.getD_eq_getElem _ _ hd, List.getD_eq_getElem _ _ hr]
  exact Option.some.inj hv

private theorem prefix_eq {n d : ℕ} (h : Pal n) (hd : d ≤ len n) :
    reversedLow n d = n/10^(len n-d) := by
  induction d with
  | zero => simp [reversedLow, Nat.div_eq_of_lt (Nat.lt_base_pow_length_digits (b:=10) (by decide))]
  | succ d ih =>
    have hi := ih (by omega)
    rw [reversedLow, hi, mirror h (by omega : d < len n)]
    let e := len n-(d+1)
    have he : len n - d = e+1 := by dsimp [e]; omega
    have hr : len n - 1 - d = e := by dsimp [e]; omega
    rw [he,hr,pow_succ,← Nat.div_div_eq_div_mul]
    exact Nat.div_add_mod (n/10^e) 10

private theorem cube_length {n : ℕ} (hn : n%10=7) (hp : Pal n) :
    len (n^3) = 3*len n := by
  have hl : 1 ≤ len n := by
    by_contra! z
    have hz := Nat.lt_base_pow_length_digits (m:=n) (b:=10) (by decide)
    change n < 10^len n at hz
    rw [show len n = 0 by omega] at hz
    norm_num at hz; omega
  let e := len n-1
  have he : len n=e+1 := by dsimp [e]; omega
  have seven : n/10^e=7 := by simpa [reversedLow,hn,e] using (prefix_eq hp hl).symm
  have low : 7*10^e ≤ n := seven ▸ Nat.div_mul_le_self n (10^e)
  have high : n < 10^(e+1) := he ▸ Nat.lt_base_pow_length_digits (m:=n) (b:=10) (by decide)
  have lc : 10^(3*e+2) ≤ n^3 := calc
    _ ≤ (7*10^e)^3 := by rw [pow_add,pow_mul']; ring_nf; omega
    _ ≤ _ := Nat.pow_le_pow_left low _
  have hc : n^3 < 10^(3*(e+1)) := by
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_lt_pow_left high (by decide)
  have hu := (Nat.digits_length_le_iff (by decide : 1<10) _).mpr hc
  have hl' := (Nat.lt_digits_length_iff (by decide : 1<10) _).mpr lc
  change len (n^3) ≤ _ at hu
  change _ < len (n^3) at hl'
  omega

private structure State where
  suffix : ℕ
  root : ℕ
  cube : ℕ
  deriving DecidableEq

private def state (n d : ℕ) : State := ⟨n%10^d, reversedLow n d, reversedLow (n^3) d⟩

private def good (v : ℕ) (z : State) : Prop :=
  z.root^3 < (z.cube+1)*v^2 ∧ z.cube*v^2 < (z.root+1)^3

private instance (v : ℕ) (z : State) : Decidable (good v z) := by unfold good; infer_instance

private theorem good_state {n d : ℕ} (hn : n%10=7) (hp : Pal n) (hc : Pal (n^3))
    (hd : d ≤ len n) : good (10^d) (state n d) := by
  let T := 10^(len n-d)
  let v := 10^d
  let a := reversedLow n d
  let b := reversedLow (n^3) d
  have lc := cube_length hn hp
  have ht : 0<T := by dsimp [T]; positivity
  have hv : 0<v := by dsimp [v]; positivity
  have hq : a=n/T := prefix_eq hp hd
  have hb : b=n^3/(T^3*v^2) := by
    rw [show b= n^3 / 10^(len (n^3)-d) from prefix_eq hc (by omega)]
    have he : len (n^3)-d = (len n-d)*3+d*2 := by omega
    rw [he,pow_add,pow_mul,pow_mul]
  have lo : a*T≤n := hq ▸ Nat.div_mul_le_self n T
  have hi : n<(a+1)*T := (Nat.div_lt_iff_lt_mul ht).mp (by omega)
  have lb : b*(T^3*v^2) ≤ n^3 := hb ▸ Nat.div_mul_le_self (n^3) _
  have ub : n^3 < (b+1)*(T^3*v^2) := (Nat.div_lt_iff_lt_mul (by positivity)).mp (by omega)
  change a^3 < (b+1)*v^2 ∧ b*v^2 < (a+1)^3
  constructor
  · have hz := (Nat.pow_le_pow_left lo 3).trans_lt ub
    rw [mul_pow] at hz
    exact Nat.lt_of_mul_lt_mul_right (by simpa only [mul_comm,mul_left_comm,mul_assoc] using hz : a^3*T^3 < ((b+1)*v^2)*T^3)
  · have hz := lb.trans_lt (Nat.pow_lt_pow_left hi (by decide : 3≠0))
    rw [mul_pow] at hz
    exact Nat.lt_of_mul_lt_mul_right (by simpa only [mul_comm,mul_left_comm,mul_assoc] using hz : (b*v^2)*T^3 < (a+1)^3*T^3)

private def child (v : ℕ) (z : State) (j : ℕ) : State :=
  let s := z.suffix + v*j
  ⟨s, 10*z.root+j, 10*z.cube + s^3/v%10⟩

private theorem next_state (n d : ℕ) :
    state n (d+1) = child (10^d) (state n d) (n/10^d%10) := by
  have em := Nat.mod_pow_succ (x:=n) (b:=10) (k:=d)
  have co : n^3 ≡ (n % 10^(d+1))^3 [MOD 10^(d+1)] := ((Nat.mod_modEq n _).symm.pow 3)
  have digit : n^3/10^d%10 = (n % 10^(d+1))^3/10^d%10 := by
    have hh := congrArg (fun t : ℕ => t /10^d) co
    change n^3%10^(d+1)/10^d = (n%10^(d+1))^3%10^(d+1)/10^d at hh
    simpa only [pow_succ, Nat.mod_mul_right_div_self] using hh
  simp only [child, state, reversedLow, ← em, digit]

private def excludesLast (z : State) : Bool :=
  decide (z.suffix ≠ z.root)

private theorem at_end (n : ℕ) (hp : Pal n) :
    (state n (len n)).suffix=n ∧ (state n (len n)).root=n := by
  constructor
  · exact Nat.mod_eq_of_lt (Nat.lt_base_pow_length_digits (by decide))
  · simpa only [state, Nat.sub_self, pow_zero, Nat.div_one] using (prefix_eq hp (le_refl (len n)))


private theorem last_not_excluded (n : ℕ) (hp : Pal n) :
    excludesLast (state n (len n)) = false := by
  have ⟨hs, hr⟩ := at_end n hp
  simp [excludesLast, hs, hr]

-- Test a bounded tree of prefixes below a particular state. A nonempty
-- branch must survive the interval test and must allow the palindrome to
-- finish at some depth or to reach the bottom of the tree.
private def dies : ℕ → ℕ → State → Bool
  | 0, _, _ => false
  | k+1, v, z => excludesLast z && (List.range 10).all (fun j =>
      let y := child v z j
      !decide (good (v*10) y) || dies k (v*10) y)

private theorem cannot_die {n : ℕ} (hn : n%10=7) (hp : Pal n) (hc : Pal (n^3))
    (fuel d : ℕ) (hd : d≤len n) : dies fuel (10^d) (state n d) ≠ true := by
  induction fuel generalizing d with
  | zero => simp [dies]
  | succ k ih =>
    intro h
    obtain ⟨last,allnext⟩ := Bool.and_eq_true_iff.mp h
    by_cases atEnd : d=len n
    · subst d
      rw [last_not_excluded n hp] at last
      contradiction
    let j := n/10^d%10
    have hj : j<10 := Nat.mod_lt _ (by decide)
    have next := List.all_eq_true.mp allnext j (List.mem_range.mpr hj)
    change (!decide (good (10^d*10) (child (10^d) (state n d) j)) ||
      dies k (10^d*10) (child (10^d) (state n d) j))=true at next
    have es : state n (d+1) = child (10^d) (state n d) j := next_state n d
    rw [← es, ← pow_succ] at next
    have hg := good_state hn hp hc (by omega : d+1≤len n)
    simp [hg] at next
    exact ih (d+1) (by omega) next

private theorem reversedLow_congr {a b d : ℕ} (h : a ≡ b [MOD 10^d]) :
    reversedLow a d = reversedLow b d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have h' : a ≡ b [MOD 10^d] := h.of_dvd (by simp [pow_succ])
    have digit := congrArg (fun t : ℕ => t / 10^d) h
    change a % 10^(d+1) / 10^d = b % 10^(d+1) / 10^d at digit
    rw [pow_succ, Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self] at digit
    simp only [reversedLow, ih h', digit]

private theorem initial_state {n : ℕ} (h : n ≡ 920000000007 [MOD 10^12]) :
    state n 12 = ⟨920000000007, 700000000029, 343000000042⟩ := by
  have hs : n % 10^12 = 920000000007 := calc
    _ = 920000000007 % 10^12 := h
    _ = _ := by decide
  simp only [state, hs, reversedLow_congr h, reversedLow_congr (h.pow 3)]
  decide

set_option maxRecDepth 32768 in
private theorem exhausted :
    dies 225 (10^12) ⟨920000000007, 700000000029, 343000000042⟩ = true := by
  decide +kernel

theorem impossible (t : ℕ) :
    let n := 1000000000000*t+920000000007
    Pal n → ¬ Pal (n^3) := by
  let n := 1000000000000*t+920000000007
  change Pal n → ¬ Pal (n^3)
  intro hp hc
  have hm : n ≡ 920000000007 [MOD 10^12] := Nat.ModEq.modulus_mul_add
  have hn : n % 10 = 7 := calc
    _ = 920000000007 % 10 := hm.of_dvd (by decide)
    _ = _ := by decide
  have hd : 11 < len n := (Nat.lt_digits_length_iff (by decide : 1 < 10) _).mpr (by dsimp [n]; omega)
  have hnd := cannot_die hn hp hc 225 12 (by omega)
  rw [initial_state hm] at hnd
  exact hnd exhausted

end PalindromeCubesSuffix920

theorem OMA.solution : OMA.R_oeis_a191355_R1_H2_R3.H2 :=
  PalindromeCubesSuffix920.impossible
