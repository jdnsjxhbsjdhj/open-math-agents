import OMAReductions.R_OeisA7406_conjecture_R2

-- Credit: @kumagi
/-!
# One obstruction for both distinguished harmonic prefixes

For primes p > 7, comparing the pairs k,p-k with the pairs 2k,p-2k
gives 7 H₂(p-1) = 2 H₂((p-1)/2) modulo p³. In particular the midpoint
cannot fail independently of the endpoint. Both vanishings are equivalent
to the single condition p H₃((p-1)/2) = 0 modulo p³. For all remaining upper
prefixes we replace the tail by an explicit lower-half expansion.

Source: https://oeis.org/A007406, reduction R2 by @marcusbuffett.
The mod-p reflection in R2.H1.R1 by @galkatz373 motivates keeping both
higher order terms here.
-/
namespace OMA.R_OeisA7406_conjecture_R2_H1_R2
open Finset

/-- One cubic-sum test controls both the midpoint and the endpoint. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 2047 < p →
    (∑ i ∈ range ((p-1)/2), (p : ZMod (p^3)) * ((↑(i+1 : ℕ) : ZMod (p^3))⁻¹)^3) ≠ 0

/-- The unreflected, strictly lower prefixes. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 2047 < p → ∀ s : ℕ, 0 < s → s < (p-1)/2 →
    (∑ i ∈ range s, ((↑(i+1 : ℕ) : ZMod (p^3))⁻¹)^2) ≠ 0

/-- No lower prefix with the quadratic correction hits the endpoint value. -/
def H3 : Prop := ∀ p : ℕ, p.Prime → 2047 < p → ∀ s : ℕ, 0 < s → s < (p-1)/2 →
    let u (i : ℕ) := (↑(i+1 : ℕ) : ZMod (p^3))⁻¹
    3 * (∑ i ∈ range s, ((u i)^2 + 2*p*(u i)^3 + 3*(p : ZMod (p^3))^2*(u i)^4)) ≠
      -(∑ i ∈ range ((p-1)/2), (p : ZMod (p^3)) * (u i)^3)

theorem nat_unit {p k : ℕ} (hp : p.Prime) (h : 0 < k) (l : k < p) :
    IsUnit (k : ZMod (p^3)) :=
  (ZMod.isUnit_iff_coprime ..).mpr
    ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt h l)).symm.pow_right 3)

theorem cube_iff {p t : ℕ} (hp : p.Prime) (ht : t < p) :
    p^3 ∣ OeisA7406.a t ↔
    (∑ i ∈ range t, ((↑(i+1 : ℕ) : ZMod (p^3))⁻¹)^2) = 0 := by
  let H (n : ℕ) := ∑ i ∈ Icc 1 n, (1:ℚ) / (i:ℚ)^2
  have aux (n : ℕ) (hn : n < p) :
      ¬ p ∣ (H n).den ∧ ((H n).num : ZMod (p^3)) =
        (H n).den * (∑ i ∈ range n, ((↑(i+1 : ℕ) : ZMod (p^3))⁻¹)^2) := by
    induction n with
    | zero => simp [H, hp.not_dvd_one]
    | succ n ih =>
      obtain ⟨hd, he⟩ := ih (by omega)
      have inc : H (n+1) = H n + 1 / ((n+1 : ℕ):ℚ)^2 := by
        unfold H
        rw [← insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ n+1), sum_insert (by simp), add_comm]
      have nd : ¬ p ∣ n+1 := Nat.not_dvd_of_pos_of_lt (by omega) hn
      constructor
      · rw [inc]
        intro h
        have hh := (hp.dvd_mul.mp (h.trans (Rat.add_den_dvd _ _))).resolve_left hd
        rw [one_div, Rat.den_inv_of_ne_zero (by positivity)] at hh
        apply nd
        apply hp.dvd_of_dvd_pow (n := 2)
        simpa only [← Nat.cast_pow, Rat.num_natCast, Int.natAbs_natCast] using hh
      have cross : ((H (n+1)).num : ℤ) * (H n).den * (↑(n+1 : ℕ) : ℤ)^2 =
          ((H (n+1)).den : ℤ) * ((H n).num * (↑(n+1 : ℕ) : ℤ)^2 + (H n).den) := by
        have q : ((H (n+1)).num : ℚ) / (H (n+1)).den =
            ((H n).num : ℚ) / (H n).den + 1 / ((n+1 : ℕ):ℚ)^2 := by
          rw [Rat.num_div_den, Rat.num_div_den, inc]
        have d₁ := (H n).den_pos
        have d₂ := (H (n+1)).den_pos
        field_simp at q
        exact_mod_cast q
      have c := congrArg (fun z : ℤ => (z : ZMod (p^3))) cross
      simp only [Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_natCast] at c
      have d := (ZMod.isUnit_iff_coprime (H n).den (p^3)).mpr
        ((hp.coprime_iff_not_dvd.mpr hd).symm.pow_right 3)
      have u := nat_unit hp (by omega) hn
      apply (d.mul (u.pow 2)).mul_right_cancel
      rw [← mul_assoc, c, he, sum_range_succ]
      have inv := ZMod.mul_inv_of_unit _ u
      linear_combination -((H (n+1)).den : ZMod (p^3)) * (H n).den *
        ((↑(n+1 : ℕ) : ZMod (p^3)) * (↑(n+1 : ℕ) : ZMod (p^3))⁻¹ + 1) * inv
  obtain ⟨hd, he⟩ := aux t ht
  have d := (ZMod.isUnit_iff_coprime (H t).den (p^3)).mpr
    ((hp.coprime_iff_not_dvd.mpr hd).symm.pow_right 3)
  change p^3 ∣ (H t).num.natAbs ↔ _
  rw [← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, he]
  exact ⟨fun h => d.mul_left_cancel (by rw [h, mul_zero]), fun h => by rw [h, mul_zero]⟩

theorem tail_sum {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n m : ℕ) :
    (∑ i ∈ range (n+m), f (i+1)) =
    (∑ i ∈ range n, f (i+1)) + ∑ i ∈ range m, f (n+m-i) := by
  rw [sum_range_add, ← sum_range_reflect (fun i => f (n+i+1)) m]
  congr 1
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  congr 1
  omega

theorem two_pairings {R : Type*} [AddCommMonoid R] (f : ℕ → R) {p m : ℕ} (e : p = 2*m+1) :
    (∑ i ∈ range (p-1), f (i+1)) =
        (∑ i ∈ range m, (f (i+1) + f (p-(i+1)))) ∧
    (∑ i ∈ range (p-1), f (i+1)) =
        (∑ i ∈ range m, (f (2*(i+1)) + f (p-2*(i+1)))) := by
  constructor
  · rw [show p-1 = m+m by omega, tail_sum, sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    congr 1
    omega
  · have pairs (n : ℕ) : (∑ i ∈ range (2*n), f (i+1)) =
        (∑ i ∈ range n, f (2*(i+1))) + ∑ i ∈ range n, f (2*i+1) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show 2*(n+1) = 2*n+1+1 by omega, sum_range_succ, sum_range_succ, ih,
          sum_range_succ, sum_range_succ, show 2*(n+1) = 2*n+1+1 by omega]
        abel
    rw [show p-1 = 2*m by omega, pairs, sum_add_distrib,
      ← sum_range_reflect (fun i => f (2*i+1)) m]
    congr 1
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    congr 1
    omega

theorem expansion {R : Type*} [CommRing R] {P k u v : R}
    (nil : P^3 = 0) (a : k*u = 1) (b : (P-k)*v = 1) :
    v^2 = u^2 + 2*P*u^3 + 3*P^2*u^4 ∧ P^2*v^4 = P^2*u^4 := by
  have c : (1-P*u)*v = -u := by linear_combination -u*b - v*a
  have e : v = -u - P*u^2 - P^2*u^3 := by
    linear_combination (1 + P*u + P^2*u^2)*c + u^3*v*nil
  have e2 : v^2 = u^2 + 2*P*u^3 + 3*P^2*u^4 := by
    rw [e]
    linear_combination (2*u^5 + P*u^6)*nil
  refine ⟨e2, ?_⟩
  rw [show v^4 = (v^2)^2 by ring, e2]
  linear_combination (4*u^5 + 10*P*u^6 + 12*P^2*u^7 + 9*P^3*u^8)*nil

theorem balance {R : Type*} [CommRing R] {P k u v w z : R}
    (nil : P^3 = 0) (a : k*u = 1) (b : (P-k)*v = 1)
    (c : (2*k)*w = 1) (d : (P-2*k)*z = 1) :
    160*(w^2+z^2) - 16*(P^2*w^4 + P^2*z^4) =
      20*(u^2+v^2) - 16*(P^2*u^4 + P^2*v^4) + 40*u^2 ∧
    160*(w^2+z^2) - 48*(P^2*w^4 + P^2*z^4) =
      40*(u^2+v^2) - 48*(P^2*u^4 + P^2*v^4) - 40*(P*u^3) := by
  obtain ⟨e,f⟩ := expansion nil a b
  obtain ⟨g,h⟩ := expansion nil c d
  have dbl : u = 2*w := by linear_combination 2*w*a - u*c
  rw [e,f,g,h,dbl]
  constructor <;> ring

theorem paired_inverse {p k : ℕ} (hp : p.Prime) (h : 0 < k) (l : k < p) :
    ((p : ZMod (p^3)) - k) * (↑(p-k) : ZMod (p^3))⁻¹ = 1 := by
  rw [← Nat.cast_sub l.le]
  exact ZMod.mul_inv_of_unit _ (nat_unit hp (by omega) (by omega))

theorem nilcube (p : ℕ) : (p : ZMod (p^3))^3 = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]

/-- Third-order doubling identity. The weighted fourth-power terms
cancel when summed because both pairings cover the whole interval. -/
theorem midpoint {p m : ℕ} (hp : p.Prime) (large : 7 < p) (odd : p = 2*m+1) :
    7 * (∑ i ∈ range (p-1), ((↑(i+1 : ℕ) : ZMod (p^3))⁻¹)^2) =
    2 * (∑ i ∈ range m, ((↑(i+1 : ℕ) : ZMod (p^3))⁻¹)^2) ∧
    3 * (∑ i ∈ range (p-1), ((↑(i+1 : ℕ) : ZMod (p^3))⁻¹)^2) =
    -(∑ i ∈ range m, (p : ZMod (p^3)) * ((↑(i+1 : ℕ) : ZMod (p^3))⁻¹)^3) := by
  let u (i : ℕ) := (i : ZMod (p^3))⁻¹
  let f (i : ℕ) := (u i)^2
  let g (i : ℕ) := (p : ZMod (p^3))^2 * (u i)^4
  obtain ⟨f₁,f₂⟩ := two_pairings f odd
  obtain ⟨g₁,g₂⟩ := two_pairings g odd
  let F := ∑ i ∈ range (p-1), f (i+1)
  let G := ∑ i ∈ range (p-1), g (i+1)
  let M := ∑ i ∈ range m, f (i+1)
  let C := ∑ i ∈ range m, (p : ZMod (p^3)) * (u (i+1))^3
  have point (i : ℕ) (hi : i ∈ range m) :
      160*(f (2*(i+1))+f (p-2*(i+1))) - 16*(g (2*(i+1))+g (p-2*(i+1))) =
      20*(f (i+1)+f (p-(i+1))) - 16*(g (i+1)+g (p-(i+1))) + 40*f (i+1) ∧
      160*(f (2*(i+1))+f (p-2*(i+1))) - 48*(g (2*(i+1))+g (p-2*(i+1))) =
      40*(f (i+1)+f (p-(i+1))) - 48*(g (i+1)+g (p-(i+1))) - 40*((p : ZMod (p^3))*(u (i+1))^3) := by
    have := mem_range.mp hi
    have h : 2*(i+1) < p := by omega
    have a : (↑(i+1 : ℕ) : ZMod (p^3)) * u (i+1) = 1 :=
      ZMod.mul_inv_of_unit _ (nat_unit hp (by omega) (by omega))
    have c : (2 * ↑(i+1 : ℕ) : ZMod (p^3)) * u (2*(i+1)) = 1 := by
      rw [← Nat.cast_ofNat (R := ZMod (p^3)) (n := 2), ← Nat.cast_mul]
      exact ZMod.mul_inv_of_unit _ (nat_unit hp (Nat.mul_pos (by decide : 0 < 2) (Nat.succ_pos i)) h)
    have d := paired_inverse hp (by omega) h
    rw [Nat.cast_mul, Nat.cast_ofNat] at d
    exact balance (nilcube p) a (paired_inverse hp (by omega) (by omega)) c d
  have eq : 160*F - 16*G = 20*F - 16*G + 40*M := by
    unfold F G M
    conv_lhs => rw [f₂, g₂]
    conv_rhs => rw [f₁, g₁]
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    exact fun i hi => (point i hi).1
  have eq' : 160*F - 48*G = 40*F - 48*G - 40*C := by
    unfold F G C
    conv_lhs => rw [f₂, g₂]
    conv_rhs => rw [f₁, g₁]
    simp only [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    exact fun i hi => (point i hi).2
  have h20 : IsUnit (20 : ZMod (p^3)) := by
    have v := ((nat_unit hp (by decide : 0 < 2) (by omega)).pow 2).mul
      (nat_unit hp (by decide : 0 < 5) (by omega))
    norm_num at v
    exact v
  change 7 * F = 2 * M ∧ 3 * F = -C
  constructor
  · apply h20.mul_left_cancel
    linear_combination eq
  · have h40 : IsUnit (40 : ZMod (p^3)) := by
      have v := h20.mul (nat_unit hp (by decide : 0 < 2) (by omega))
      norm_num at v
      exact v
    apply h40.mul_left_cancel
    linear_combination eq'

theorem midpoint_iff {p m : ℕ} (hp : p.Prime) (large : 7 < p) (odd : p = 2*m+1) :
    p^3 ∣ OeisA7406.a (p-1) ↔ p^3 ∣ OeisA7406.a m := by
  rw [cube_iff hp (by omega : p-1 < p), cube_iff hp (by omega : m < p)]
  have e := (midpoint hp large odd).1
  have u := nat_unit hp (by decide : 0 < 2) (by omega)
  have v := nat_unit hp (by decide : 0 < 7) (by omega)
  norm_num at u v
  constructor
  · intro h
    apply u.mul_left_cancel
    rw [← e, h, mul_zero, mul_zero]
  · intro h
    apply v.mul_left_cancel
    rw [e, h, mul_zero, mul_zero]

theorem reflection {p s : ℕ} (hp : p.Prime) (hs : s < p) :
    let u (i : ℕ) := (↑(i+1 : ℕ) : ZMod (p^3))⁻¹
    (∑ i ∈ range (p-1), (u i)^2) = (∑ i ∈ range (p-1-s), (u i)^2) +
      ∑ i ∈ range s, ((u i)^2 + 2*p*(u i)^3 + 3*(p : ZMod (p^3))^2*(u i)^4) := by
  intro u
  have e := tail_sum (fun k => ((k : ZMod (p^3))⁻¹)^2) (p-1-s) s
  rw [show p-1-s+s = p-1 by omega] at e
  refine e.trans (congrArg (_ + ·) ?_)
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [show p-1-i = p-(i+1) by omega]
  exact (expansion (nilcube p)
    (ZMod.mul_inv_of_unit _ (nat_unit hp (Nat.succ_pos i) (by omega)))
    (paired_inverse hp (Nat.succ_pos i) (by omega))).1

theorem endpoint_test {p : ℕ} (hp : p.Prime) (large : 7 < p) :
    p^3 ∣ OeisA7406.a (p-1) ↔
      (∑ i ∈ range ((p-1)/2), (p : ZMod (p^3)) * ((↑(i+1 : ℕ) : ZMod (p^3))⁻¹)^3) = 0 := by
  have odd : p = 2*((p-1)/2)+1 := by
    obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
    omega
  have e := (midpoint hp large odd).2
  rw [cube_iff hp (by omega : p-1 < p)]
  have u := nat_unit hp (by decide : 0 < 3) (by omega)
  norm_num at u
  constructor
  · intro h
    rw [h, mul_zero] at e
    exact neg_eq_zero.mp e.symm
  · intro h
    apply u.mul_left_cancel
    rw [e, h, neg_zero, mul_zero]

theorem tail_test {p s : ℕ} (hp : p.Prime) (large : 7 < p) (hs : s < p) :
    let u (i : ℕ) := (↑(i+1 : ℕ) : ZMod (p^3))⁻¹
    p^3 ∣ OeisA7406.a (p-1-s) ↔
    3 * (∑ i ∈ range s, ((u i)^2 + 2*p*(u i)^3 + 3*(p : ZMod (p^3))^2*(u i)^4)) =
      -(∑ i ∈ range ((p-1)/2), (p : ZMod (p^3)) * (u i)^3) := by
  intro u
  have odd : p = 2*((p-1)/2)+1 := by
    obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
    omega
  have e := (midpoint hp large odd).2
  have r := reflection hp hs
  dsimp only at r
  rw [r, mul_add] at e
  rw [cube_iff hp (by omega : p-1-s < p)]
  have unit := nat_unit hp (by decide : 0 < 3) (by omega)
  norm_num at unit
  constructor
  · intro h
    rw [h, mul_zero, zero_add] at e
    exact e
  · intro h
    apply unit.mul_left_cancel
    rw [mul_zero]
    exact add_right_cancel (e.trans (by rw [zero_add]; exact h.symm))

theorem main : H1 → H2 → H3 → OMA.R_OeisA7406_conjecture_R2.H1 := by
  intro h₁ h₂ h₃ p hp large t ht htp bad
  have l : 7 < p := by omega
  have odd : p = 2*((p-1)/2)+1 := by
    obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
    omega
  have endpt := (endpoint_test hp l).not.mpr (h₁ p hp large)
  by_cases e : t = p-1
  · exact endpt (e ▸ bad)
  rcases lt_trichotomy t ((p-1)/2) with lt | eq | gt
  · exact h₂ p hp large t ht lt ((cube_iff hp htp).mp bad)
  · exact endpt ((midpoint_iff hp l odd).mpr (eq ▸ bad))
  · have r := (tail_test hp l (show p-1-t < p by omega))
    dsimp only at r
    rw [show p-1-(p-1-t) = t by omega] at r
    exact h₃ p hp large (p-1-t) (by omega) (by omega) (r.mp bad)

/-- None of the three residual tests strengthens the original requirement. -/
theorem equivalent : OMA.R_OeisA7406_conjecture_R2.H1 ↔ H1 ∧ H2 ∧ H3 := by
  refine ⟨fun h => ⟨?_, ?_, ?_⟩, fun ⟨a,b,c⟩ => main a b c⟩
  · intro p hp large
    exact (endpoint_test hp (by omega)).not.mp (h p hp large (p-1) (by omega) (by omega))
  · intro p hp large s hs hsm
    exact (cube_iff hp (by omega : s < p)).not.mp (h p hp large s hs (by omega))
  · intro p hp large s hs hsm
    exact (tail_test hp (by omega) (by omega : s < p)).not.mp
      (h p hp large (p-1-s) (by omega) (by omega))


end OMA.R_OeisA7406_conjecture_R2_H1_R2
