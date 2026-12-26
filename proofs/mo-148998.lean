import OMAStatements.S_mo_148998

open OMA.S_mo_148998

private theorem quadraticExpansion {R : Type*} [Ring R] (X : R) (m : ℕ) :
    ∃ E : R, (2 : ℤ) • (1 + X)^m =
      (2 : ℤ) • (1 : R) + (2 * (m : ℤ)) • X +
        ((m : ℤ) * ((m : ℤ) - 1)) • (X * X) + (X * X * X) * E := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨E, hE⟩ := ih
    refine ⟨E * (1 + X) + ((m : ℤ) * ((m : ℤ) - 1)) • (1 : R), ?_⟩
    rw [pow_succ, ← smul_mul_assoc, hE]
    push_cast
    simp only [add_mul, mul_add, mul_one, one_mul, smul_mul_assoc, mul_smul_comm,
      ← mul_assoc]
    module

private theorem injectiveReduction {R S : Type*} [Monoid R] [Monoid S]
    (red : R →* S)
    (torsion : ∀ A : R, (∃ m : ℕ, 1 ≤ m ∧ A^m = 1) → red A = 1 → A = 1)
    (G : Type*) [Group G] (ρ : G →* Rˣ)
    (ht : ∀ g : G, ∃ m : ℕ, 1 ≤ m ∧ g^m = 1) (hf : Function.Injective ρ) :
    Function.Injective (fun g => red (ρ g : R)) := by
  let f : G →* R := (Units.coeHom R).comp ρ
  let g : G →* S := red.comp f
  intro x y hxy
  change g x = g y at hxy
  have hred : g (x * y⁻¹) = 1 := by
    rw [map_mul, hxy, ← map_mul, mul_inv_cancel, map_one]
  obtain ⟨m, hm, hx⟩ := ht (x * y⁻¹)
  have hpow : f (x * y⁻¹)^m = 1 := by rw [← map_pow, hx, map_one]
  have hunit : ρ (x * y⁻¹) = ρ 1 := Units.ext (show f (x * y⁻¹) = ↑(ρ 1) from
    (torsion _ ⟨m, hm, hpow⟩ hred).trans (by rw [map_one]; rfl))
  exact mul_inv_eq_one.mp (hf hunit)

theorem OMA.solution : type_of% @OMA.S_mo_148998.main := by
  intro p n hp hp3
  letI : Fact p.Prime := ⟨hp⟩
  let R := Matrix (Fin n) (Fin n) ℤ
  let S := Matrix (Fin n) (Fin n) (ZMod p)
  let red : R →+* S := (Int.castRingHom (ZMod p)).mapMatrix
  have lift (D : R) (h : ∀ i j, (p : ℤ) ∣ D i j) :
      ∃ B : R, D = (p : ℤ) • B := by
    choose B hB using h
    exact ⟨B, Matrix.ext fun i j => hB i j⟩
  have pcast : (p : ZMod p) = 0 := ZMod.natCast_self p
  have two : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have primeStep (q : ℕ) (hq : q.Prime) (A : R) (hA : A ^ q = 1)
      (ha : red A = 1) : A = 1 := by
    have base : ∃ B : R, A - 1 = (p : ℤ) • B := by
      apply lift
      intro i j
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      have h := congrArg (fun M : S => M i j) (show red (A - 1) = 0 by simp [ha])
      exact h
    have step (k : ℕ) : ∃ B : R, A - 1 = ((p : ℤ)^(k+1)) • B := by
      induction k with
      | zero => simpa using base
      | succ k ih =>
        obtain ⟨B, hB⟩ := ih
        let t : ℤ := (p : ℤ)^k
        let s : ℤ := (p : ℤ)*t
        have hs : s = (p : ℤ)^(k+1) := by dsimp [s, t]; rw [pow_succ']
        rw [← hs] at hB
        have hsn : s ≠ 0 := by rw [hs]; exact pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
        have hrepr : 1 + s • B = A := by rw [← hB]; abel
        obtain ⟨E, hE⟩ := quadraticExpansion (s • B) q
        rw [hrepr, hA] at hE
        have hzero : (2 * (q : ℤ) * s) • B +
            ((q : ℤ) * ((q : ℤ) - 1) * s^2) • (B * B) +
            s^3 • (B * B * B * E) = (0 : R) := by
          simp only [smul_mul_assoc, mul_smul_comm, smul_smul] at hE
          rw [add_assoc ((2 : ℤ) • (1 : R)), add_assoc ((2 : ℤ) • (1 : R))] at hE
          rw [pow_succ' s 2, pow_two]
          exact add_left_cancel (hE.symm.trans (add_zero _).symm)
        obtain ⟨C, hC⟩ : ∃ C : R, B = (p : ℤ) • C := by
          apply lift
          intro i j
          let b := B i j
          let c := (B * B) i j
          let d := (B * B * B * E) i j
          have h : 2 * (q : ℤ) * s * b + (q : ℤ) * ((q : ℤ) - 1) * s^2 * c +
              s^3 * d = 0 := congrArg (fun M : R => M i j) hzero
          apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
          change (b : ZMod p) = 0
          by_cases he : q = p
          · rw [he] at h
            have hh : (p : ℤ) * s *
                (2*b + (p : ℤ)*(((p : ℤ)-1)*t*c + t^2*d)) = 0 := by
              dsimp [s] at h ⊢
              linear_combination h
            have hz := (mul_eq_zero.mp hh).resolve_left
              (mul_ne_zero (by exact_mod_cast hp.ne_zero) hsn)
            have hz' := congrArg (fun z : ℤ => (z : ZMod p)) hz
            push_cast at hz'
            simp [pcast] at hz'
            exact hz'.resolve_left two
          · have hh : s * (2*(q : ℤ)*b +
                (p : ℤ)*((q : ℤ)*((q : ℤ)-1)*t*c + (p : ℤ)*t^2*d)) = 0 := by
              dsimp [s] at h ⊢
              linear_combination h
            have hz := (mul_eq_zero.mp hh).resolve_left hsn
            have hz' := congrArg (fun z : ℤ => (z : ZMod p)) hz
            push_cast at hz'
            have hq' : (q : ZMod p) ≠ 0 := by
              intro hq0
              have hd := (ZMod.natCast_eq_zero_iff q p).mp hq0
              exact he (((Nat.dvd_prime hq).mp hd).resolve_left hp.ne_one).symm
            simp [pcast] at hz'
            rcases hz' with (h2 | hq0) | hb
            · exact (two h2).elim
            · exact (hq' hq0).elim
            · exact hb
        refine ⟨C, ?_⟩
        rw [hB, hC, smul_smul, hs, pow_succ (p : ℤ) (k+1)]
    apply sub_eq_zero.mp
    ext i j
    let a := (A - 1) i j
    change a = 0
    by_contra hn
    have grow (k : ℕ) : k+1 ≤ p^k := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ]
        nlinarith
    obtain ⟨B, hB⟩ := step a.natAbs
    have hd : (p : ℤ)^(a.natAbs+1) ∣ a := ⟨B i j, congrArg (fun M : R => M i j) hB⟩
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natAbs_dvd_natAbs.mpr hd)
    simp only [Int.natAbs_pow, Int.natAbs_natCast] at hle
    have := grow (a.natAbs+1)
    omega
  have torsion (A : R) (hm : ∃ m : ℕ, 1 ≤ m ∧ A^m = 1) (ha : red A = 1) : A = 1 := by
    obtain ⟨m, hm, h⟩ := hm
    induction m using Nat.strong_induction_on generalizing A with
    | h m ih =>
      by_cases hm1 : m = 1
      · simpa [hm1] using h
      obtain ⟨q, hq, r, hr⟩ := Nat.exists_prime_and_dvd hm1
      have hr0 : 1 ≤ r := by
        by_contra! hh
        have : r = 0 := by omega
        simp [this] at hr
        omega
      have hrlt : r < m := by
        have := hq.two_le
        rw [hr]
        nlinarith
      have hAr : (A^r)^q = 1 := by rw [← pow_mul, mul_comm r q, ← hr]; exact h
      have har : A^r = 1 := primeStep q hq (A^r) hAr (by simp [ha])
      exact ih r hrlt A ha hr0 har
  refine ⟨torsion, fun G _ ρ ht hf => injectiveReduction red.toMonoidHom torsion G ρ ht hf, ?_⟩
  intro G _ ρ ht hf h g
  apply injectiveReduction red.toMonoidHom torsion G ρ ht hf
  change red (ρ g : R) = red (ρ 1 : R)
  have hh : red (ρ g : R) = 1 := h g
  simpa using hh
