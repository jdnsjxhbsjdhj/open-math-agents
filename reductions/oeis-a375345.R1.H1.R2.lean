import OMAReductions.R_oeis_a375345_R1

-- Reduction oeis-a375345.R1.H1.R2
-- Credit: @AvPrince26
-- uses note #2524668
-- uses note #2525730
-- uses note #915540

/-!
The total T is the current value plus the remaining countdown. Each step
adds g−1 to it, where g is the gcd increment. We split the problem at
j = floor(n/3). The first estimate allows quadratic growth. The second
only controls the excess over unit increments in the remaining steps.

The divisor method from the team notes is localized to an arbitrary
starting index. The extra correction P(T) in {0,2,4} accounts for the
possible order of jumps of sizes 3, 5 and 7. When a divisor h of T survives
a unit step, the remainder of the countdown modulo h decreases by one.
At each non-unit step, restart the estimate with h equal to that gcd.
At a composite output the estimate forces its least prime factor above
n/2, in contradiction with the two size bounds.
-/

namespace OMA.R_oeis_a375345_R1_H1_R2

open OMA.S_oeis_a375345

/-- Size of the total after the first third of the row. -/
def H1 : Prop := ∀ n : ℕ, 128 ≤ n →
  4 * (b n (n / 3) + (n - 1 - n / 3)) ≤ n^2

/-- The total increases by at most n/8 over the rest of the row. -/
def H2 : Prop := ∀ n : ℕ, 128 ≤ n →
  8 * a375345 n ≤ 8 * (b n (n / 3) + (n - 1 - n / 3)) + n

lemma oddTotal (n m r : ℕ) (time : m+r+1=n) : (b n m + r) % 2 = 1 := by
  induction m generalizing r with
  | zero => rw [b]; omega
  | succ m ih =>
    have odd := ih (r+1) (by omega)
    let g := Nat.gcd (b n m) (r+1)
    have gd : g ∣ b n m + (r+1) := Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have go : g % 2 = 1 := by
      by_contra! h
      have hd : 2 ∣ g := by omega
      have := hd.trans gd
      omega
    rw [b, show n-(m+1)=r+1 by omega]
    change (b n m + g + r) % 2 = 1
    omega

lemma jumpCost (P : ℕ → ℕ)
    (hp : ∀ t, P t = if t % 15 = 11 then 4 else if t % 3 = 2 ∨ t % 15 = 9 then 2 else 0)
    (t g : ℕ) (ht : t % 2 = 1) (hg : 1 < g) (hd : g ∣ t) :
    P t + 5 ≤ P (t+g-1) + g := by
  have ho : g % 2 = 1 := by
    by_contra! h
    have h2 : 2 ∣ g := by omega
    have := h2.trans hd
    omega
  have hc : g = 3 ∨ g = 5 ∨ g = 7 ∨ 9 ≤ g := by omega
  rw [hp, hp]
  rcases hc with h | h | h | h
  · subst g
    split_ifs <;> omega
  · subst g
    split_ifs <;> omega
  · subst g
    split_ifs <;> omega
  · split_ifs <;> omega

lemma window (P : ℕ → ℕ)
    (hp : ∀ t, P t = if t % 15 = 11 then 4 else if t % 3 = 2 ∨ t % 15 = 9 then 2 else 0)
    (n j m r h : ℕ) (time : m+r+1=n) (start : j ≤ m) (hh : 1 < h)
    (hd : h ∣ b n m + r) :
    4*m + 5*(b n j + (n-1-j)) + 4*(r%h) + 4 ≤
      4*j + 5*(b n m + r) + 4*h + P (b n m + r) := by
  induction m generalizing r h with
  | zero =>
    obtain rfl : j = 0 := by omega
    have := Nat.mod_lt r (by omega : 0 < h)
    omega
  | succ m ih =>
    by_cases hj : j = m+1
    · subst j
      have := Nat.mod_lt r (by omega : 0 < h)
      omega
    let g := Nat.gcd (b n m) (r+1)
    let t := b n m + (r+1)
    have step : b n (m+1) + r = t+g-1 := by
      rw [b, show n-(m+1)=r+1 by omega]
      change b n m + g + r = t+g-1
      unfold t
      omega
    rw [step] at hd ⊢
    have gp : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
    have gd : g ∣ t := Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    by_cases hu : g = 1
    · rw [hu, Nat.add_sub_cancel] at hd ⊢
      have prev := ih (r+1) h (by omega) (by omega) hh hd
      have nd : ¬ h ∣ r+1 := by
        intro he
        have hx : h ∣ b n m := (Nat.dvd_add_iff_left he).mpr hd
        have h1 : h ∣ g := Nat.dvd_gcd hx he
        have := Nat.le_of_dvd gp h1
        omega
      have shift : (r+1)%h = r%h+1 := by
        have lt := Nat.mod_lt r (by omega : 0 < h)
        have ne : r%h+1 ≠ h := by
          intro e
          apply nd
          apply Nat.dvd_of_mod_eq_zero
          rw [← Nat.mod_add_mod, e, Nat.mod_self]
        rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt (by omega : r%h+1 < h)]
      rw [shift] at prev
      unfold t
      omega
    · have prev := ih (r+1) g (by omega) (by omega) (by omega) gd
      have cost := jumpCost P hp t g (oddTotal n m (r+1) (by omega)) (by omega) gd
      have := Nat.mod_lt r (by omega : 0 < h)
      unfold t at *
      omega

lemma baseRows : ∀ i : Fin 128, 2 ≤ i.val → (a375345 i.val).Prime := by
  decide +kernel

lemma primeOutput (early : H1) (tail : H2) (n : ℕ) (hn : 2 ≤ n) : (a375345 n).Prime := by
  by_cases small : n < 128
  · exact baseRows ⟨n, small⟩ hn
  let j := n / 3
  let T := b n j + (n-1-j)
  let A := a375345 n
  have size : 4*T ≤ n^2 := early n (by omega)
  have growth : 8*A ≤ 8*T+n := tail n (by omega)
  have odd := oddTotal n (n-1) 0 (by omega)
  rw [Nat.add_zero] at odd
  change A % 2 = 1 at odd
  have lower : n ≤ A := by
    suffices ∀ m, n ≤ b n m from this (n-1)
    intro m
    induction m with
    | zero => rw [b]
    | succ m ih => rw [b]; omega
  by_contra composite
  let p := A.minFac
  have fac : 1 < p := (Nat.minFac_prime (by omega : A ≠ 1)).two_le
  have sq : p^2 ≤ A := Nat.minFac_sq_le_self (by omega) composite
  let P (t : ℕ) := if t % 15 = 11 then 4 else if t % 3 = 2 ∨ t % 15 = 9 then 2 else 0
  have est := window P (fun _ => rfl) n j (n-1) 0 p (by omega)
    (by unfold j; omega) fac (by rw [Nat.add_zero]; exact Nat.minFac_dvd A)
  rw [Nat.zero_mod, Nat.add_zero] at est
  change 4*(n-1) + 5*T + 4*0 + 4 ≤ 4*j + 5*A + 4*p + P A at est
  have cost : P A ≤ 4 := by unfold P; split_ifs <;> omega
  have high : n+1 ≤ 2*p := by unfold j at est; omega
  have sq' := Nat.pow_le_pow_left high 2
  nlinarith

lemma freeze (n v r : ℕ) (miss : ∀ d : ℕ, 2 ≤ d → d < r → ¬ d ∣ v)
    (s m : ℕ) (time : m+s+1=n) (lt : s < r) (ht : b n m+s=v) :
    a375345 n = v := by
  induction s generalizing m with
  | zero =>
    unfold a375345
    rw [show n-1 = m by omega]
    omega
  | succ s ih =>
    let g := Nat.gcd (b n m) (s+1)
    have gd : g ∣ s+1 := Nat.gcd_dvd_right _ _
    have gp : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
    have unit : g = 1 := by
      by_contra! h
      have gl := Nat.le_of_dvd (by omega : 0 < s+1) gd
      apply miss g (by omega) (by omega)
      rw [← ht]
      exact Nat.dvd_add (Nat.gcd_dvd_left _ _) gd
    apply ih (m+1) (by omega) (by omega)
    rw [b, show n-(m+1) = s+1 by omega]
    change b n m + g + s = v
    omega

theorem main : H1 → H2 → OMA.R_oeis_a375345_R1.H1 := by
  intro early tail n m r hn time hr hd
  dsimp only
  intro _ composite
  by_contra! miss
  have step : b n (m+1) + (r-1) = b n m + r + (r-1) := by
    rw [b, show n-(m+1)=r by omega, Nat.gcd_eq_right hd]
  have out := freeze n _ r miss (r-1) (m+1) (by omega) (by omega) step
  exact composite (out ▸ primeOutput early tail n hn)

end OMA.R_oeis_a375345_R1_H1_R2
