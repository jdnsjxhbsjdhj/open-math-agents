import OMAStatements.S_mo_342622

open OMA.S_mo_342622
open Polynomial

namespace OMA.P342622

theorem der_pow {A : Type} [CommRing A] {D : A → A} (hD : IsDer D) (a : A) (n : ℕ) :
    D (a ^ (n + 1)) = ((n : A) + 1) * a ^ n * D a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ a (n + 1), hD.2, ih]
    push_cast
    ring

theorem der_pow_p {p : ℕ} {A : Type} [CommRing A] [CharP A p] (hp : p.Prime) {D : A → A} (hD : IsDer D)
    (a : A) : D (a ^ p) = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.one_le).symm⟩
  rw [der_pow hD]
  have h0 : (n : A) + 1 = 0 := by
    have h1 := CharP.cast_eq_zero A (n + 1)
    push_cast at h1
    exact h1
  rw [h0, zero_mul, zero_mul]

theorem fix_all {p : ℕ} {A : Type} [CommRing A] [CharP A p] [IsReduced A] (hp : p.Prime) {D : A → A}
    (hD : IsDer D) (φ : A →+* A) (h : ∀ a, D a = 0 → φ a = a) (a : A) : φ a = a := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h1 : φ a ^ p = a ^ p := by
    rw [← map_pow]
    exact h _ (der_pow_p hp hD a)
  have h2 : (φ a - a) ^ p = 0 := by rw [sub_pow_char, h1, sub_self]
  exact sub_eq_zero.1 (eq_zero_of_pow_eq_zero h2)

theorem lift_obstruction {p : ℕ} {B : Type} [CommRing B] (hp : p.Prime)
    (hred : ∀ b : B, (p : B) ∣ b ^ p → (p : B) ∣ b) {D : B → B} (hD : IsDer D) (φ : B →+* B)
    (h : ∀ b, (p : B) ∣ φ b - b ↔ (p : B) ∣ D b) (b : B) : (p : B) ∣ D b := by
  have h0 : (p : B) ∣ D (b ^ p) := by
    obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.one_le).symm⟩
    rw [der_pow hD]
    exact Dvd.intro (b ^ n * D b) (by push_cast; ring)
  have h1 : (p : B) ∣ φ b ^ p - b ^ p := by
    have h3 := (h (b ^ p)).2 h0
    rwa [map_pow] at h3
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp (φ b - b) b
  rw [sub_add_cancel] at hr
  have h2 : (p : B) ∣ (φ b - b) ^ p := by
    have e : (φ b - b) ^ p = (φ b ^ p - b ^ p) - (p : B) * ((φ b - b) * b * r) := by
      rw [hr]
      ring
    rw [e]
    exact dvd_sub h1 (dvd_mul_right _ _)
  exact (h b).1 (hred _ h2)

theorem line (p : ℕ) (hp : p.Prime) : ¬ ∃ φ : ℤ[X] →+* ℤ[X],
    ∀ f : ℤ[X], (p : ℤ[X]) ∣ φ f - f ↔ (p : ℤ[X]) ∣ derivative f := by
  rintro ⟨φ, h⟩
  have hpr : Prime (p : ℤ[X]) := by
    have e : (p : ℤ[X]) = C (p : ℤ) := (map_natCast C p).symm
    rw [e, Polynomial.prime_C_iff]
    exact Nat.prime_iff_prime_int.1 hp
  have hD : IsDer (fun f : ℤ[X] => derivative f) :=
    ⟨fun a b => derivative_add, fun a b => by
      show derivative (a * b) = a * derivative b + b * derivative a
      rw [derivative_mul]
      ring⟩
  have h1 : (p : ℤ[X]) ∣ derivative (X : ℤ[X]) :=
    lift_obstruction hp (fun b hb => hpr.dvd_of_dvd_pow hb) hD φ h X
  rw [derivative_X] at h1
  exact hpr.not_dvd_one h1

end OMA.P342622

open OMA.P342622 in
theorem OMA.solution : type_of% @OMA.S_mo_342622.main := by
  refine ⟨fun p A _ _ hp D hD a => der_pow_p hp hD a,
    fun p A _ _ _ hp D φ hD h a => fix_all hp hD φ h a,
    fun p A _ _ _ hp D φ hD h a => (h a).1 (fix_all hp hD φ (fun x hx => (h x).2 hx) a),
    fun p B _ hp hred D φ hD h b => lift_obstruction hp hred hD φ h b,
    line⟩
