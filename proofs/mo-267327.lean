import OMAStatements.S_mo_267327
import Mathlib

open OMA.S_mo_267327

private lemma eval_snoc_rename {k : Type*} [CommRing k] {n : ℕ}
    (f : MvPolynomial (Fin n) k) (p : Fin n → k) (c : k) :
    MvPolynomial.eval (Fin.snoc p c) (MvPolynomial.rename Fin.castSucc f) =
      MvPolynomial.eval p f := by
  rw [MvPolynomial.eval_rename,
    show Fin.snoc p c ∘ Fin.castSucc = p from funext fun i => by simp [Fin.snoc_castSucc]]

private lemma pderiv_castSucc_rename {k : Type*} [CommRing k] {n : ℕ}
    (i : Fin n) (f : MvPolynomial (Fin n) k) :
    MvPolynomial.pderiv i.castSucc (MvPolynomial.rename Fin.castSucc f) =
      MvPolynomial.rename Fin.castSucc (MvPolynomial.pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p j ihp =>
    simp only [map_mul, MvPolynomial.rename_X, Derivation.leibniz, ihp, MvPolynomial.pderiv_X,
      smul_eq_mul, map_add]
    congr 1
    by_cases hij : j = i
    · subst hij; simp
    · have hne : j.castSucc ≠ i.castSucc := fun h => hij (Fin.castSucc_injective _ h)
      simp [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hne]

private lemma pderiv_last_rename {k : Type*} [CommRing k] {n : ℕ}
    (f : MvPolynomial (Fin n) k) :
    MvPolynomial.pderiv (Fin.last n) (MvPolynomial.rename Fin.castSucc f) = 0 := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p j ihp =>
    simp only [map_mul, MvPolynomial.rename_X, Derivation.leibniz, ihp, MvPolynomial.pderiv_X,
      smul_eq_mul]
    have hne : j.castSucc ≠ Fin.last n := Fin.castSucc_ne_last j
    simp

private lemma dc_sing_iff {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) {n : ℕ}
    (f : MvPolynomial (Fin n) k) (p : Fin n → k) (c : k) :
    IsHypSing (doubleCoverPoly f) (Fin.snoc p c) ↔ c = 0 ∧ IsHypSing f p := by
  have hevalF : MvPolynomial.eval (Fin.snoc p c) (doubleCoverPoly f) =
      c ^ 2 - MvPolynomial.eval p f := by
    simp [doubleCoverPoly, map_sub, map_pow, eval_snoc_rename]
  have hpLast : MvPolynomial.eval (Fin.snoc p c)
      (MvPolynomial.pderiv (Fin.last n) (doubleCoverPoly f)) = 2 * c := by
    simp [doubleCoverPoly, map_sub, MvPolynomial.pderiv_X, pderiv_last_rename,
      pow_two, Derivation.leibniz, smul_eq_mul]; ring
  have hpCast : ∀ i : Fin n, MvPolynomial.eval (Fin.snoc p c)
      (MvPolynomial.pderiv i.castSucc (doubleCoverPoly f)) =
      -MvPolynomial.eval p (MvPolynomial.pderiv i f) := by
    intro i
    have hne : Fin.last n ≠ i.castSucc := (Fin.castSucc_ne_last i).symm
    simp [doubleCoverPoly, map_sub, MvPolynomial.pderiv_X,
      pderiv_castSucc_rename, eval_snoc_rename, pow_two, Derivation.leibniz, smul_eq_mul]
  constructor
  · rintro ⟨hF0, hpd⟩
    have h2c : 2 * c = 0 := by rw [← hpLast]; exact hpd (Fin.last n)
    have hc0 : c = 0 := (mul_eq_zero.mp h2c).resolve_left h2
    rw [hevalF, hc0] at hF0
    have hf0 : MvPolynomial.eval p f = 0 := by simpa using hF0
    refine ⟨hc0, hf0, fun i => ?_⟩
    have hi := hpd i.castSucc
    rw [hpCast i] at hi
    exact neg_eq_zero.mp hi
  · rintro ⟨hc0, hf0, hpdf⟩
    refine ⟨by rw [hevalF, hc0, hf0]; ring, fun j => ?_⟩
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [hpLast, hc0, mul_zero]
    · rw [hpCast i, hpdf i, neg_zero]

theorem OMA.solution : type_of% @OMA.S_mo_267327.main := by
  refine ⟨fun k _ h2 n f p c => dc_sing_iff h2 f p c, ?_, ?_, ?_, ?_⟩
  · intro k _ h2 n g h p hg
    rw [dc_sing_iff h2]
    refine ⟨rfl, by simp [map_mul, map_pow, hg], fun i => ?_⟩
    simp [Derivation.leibniz, pow_two, smul_eq_mul, map_add, map_mul, hg]
  · intro k _ h2 n g h p hg hh
    rw [dc_sing_iff h2]
    refine ⟨rfl, by simp [map_mul, hg], fun i => ?_⟩
    simp [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hg, hh]
  · intro k _ h2
    have hsnoc : ∀ q : Fin 3 → k, q = Fin.snoc (fun i : Fin 2 => q i.castSucc) (q 2) := by
      intro q; funext j; fin_cases j <;> rfl
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      rw [hsnoc q, dc_sing_iff h2] at hq
      have h0 := hq.2.2 0
      simp [MvPolynomial.pderiv_X] at h0
    · intro q
      rw [hsnoc q, dc_sing_iff h2]
      constructor
      · rintro ⟨h20, _, hpd⟩
        have h0 := hpd 0
        have h1 := hpd 1
        simp [Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_X] at h0 h1
        rw [← hsnoc q]
        funext j; fin_cases j <;> simp [h1, h0, h20]
      · intro hq0
        rw [← hsnoc q] at hq0; subst hq0
        refine ⟨rfl, by simp, fun i => ?_⟩
        fin_cases i <;> simp [Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_X]
    · intro q
      rw [hsnoc q, dc_sing_iff h2]
      constructor
      · rintro ⟨h20, hf0, _⟩
        simp [map_pow] at hf0
        exact ⟨hf0, h20⟩
      · rintro ⟨h00, h20⟩
        have hq0 : q 0 = 0 := by simpa [Fin.snoc] using h00
        have hq2 : q 2 = 0 := by simpa [Fin.snoc] using h20
        refine ⟨hq2, by simp [map_pow, hq0], fun i => ?_⟩
        fin_cases i <;>
          simp [pow_two, Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_X, hq0]
  · intro k _ _ m hm q
    have h2 : (2 : k) ≠ 0 := by norm_num
    have hsnoc : q = Fin.snoc (fun i : Fin 2 => q i.castSucc) (q 2) := by
      funext j; fin_cases j <;> rfl
    rw [hsnoc, dc_sing_iff h2]
    have hpd_pow : ∀ (j : Fin 2) (r : ℕ),
        MvPolynomial.pderiv j (MvPolynomial.X j ^ (r + 1) : MvPolynomial (Fin 2) k) =
          ((r + 1 : ℕ) : k) • MvPolynomial.X j ^ r := by
      intro j r; induction r with
      | zero => simp [MvPolynomial.pderiv_X]
      | succ r ih =>
        rw [pow_succ, Derivation.leibniz, ih, MvPolynomial.pderiv_X]
        simp only [Pi.single_eq_same, smul_eq_mul, mul_one, Algebra.smul_def, map_natCast]
        push_cast; ring
    constructor
    · rintro ⟨h20, _, hpd⟩
      have h0 := hpd 0
      have h1 := hpd 1
      have h0_val : MvPolynomial.eval (fun i : Fin 2 => q i.castSucc)
          (MvPolynomial.pderiv 0 (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ (m + 1))) =
          2 * q 0 := by
        simp [map_add, pow_two, Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_X]; ring
      have h1_val : MvPolynomial.eval (fun i : Fin 2 => q i.castSucc)
          (MvPolynomial.pderiv 1 (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ (m + 1))) =
          ((m + 1 : ℕ) : k) * q 1 ^ m := by
        rw [map_add, show MvPolynomial.pderiv 1 (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) k) = 0 by
          simp [pow_two, Derivation.leibniz, MvPolynomial.pderiv_X], zero_add, hpd_pow 1 m]
        simp [Algebra.smul_def]
      rw [h0_val] at h0
      rw [h1_val] at h1
      have hq0 : q 0 = 0 := (mul_eq_zero.mp h0).resolve_left h2
      have hq1_pow : q 1 ^ m = 0 :=
        (mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr (by omega))
      have hq1 : q 1 = 0 := eq_zero_of_pow_eq_zero hq1_pow
      rw [← hsnoc]
      funext j; fin_cases j <;> simp [hq0, hq1, h20]
    · intro hq0
      rw [← hsnoc] at hq0; subst hq0
      refine ⟨rfl, by simp [zero_pow (by omega : m + 1 ≠ 0)], fun i => ?_⟩
      fin_cases i
      · simp [map_add, pow_two, Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_X]
      · change MvPolynomial.eval (fun _ : Fin 2 => (0 : k))
          (MvPolynomial.pderiv 1 (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ (m + 1))) = 0
        rw [map_add, show MvPolynomial.pderiv 1 (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) k) = 0 by
          simp [pow_two, Derivation.leibniz, MvPolynomial.pderiv_X], zero_add, hpd_pow 1 m]
        simp [Algebra.smul_def, zero_pow (by omega : m ≠ 0)]
