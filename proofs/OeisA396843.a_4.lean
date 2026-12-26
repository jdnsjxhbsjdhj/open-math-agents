import FormalConjectures.OEIS.«396843»

open PowerSeries OeisA396843 Finset.Nat

noncomputable section
def u (f : ℤ⟦X⟧) := X * f - 3 * X * f ^ 2
def o (f : ℤ⟦X⟧) := f.subst (u f)
lemma hs (f) : HasSubst (u f) := .of_constantCoeff_zero' (by simp [u])

lemma K (h : ℤ⟦X⟧) {a b : ℤ⟦X⟧} {e} (ha : HasSubst a) (hb : HasSubst b)
    (H : X ^ e ∣ a - b) : X ^ e ∣ h.subst a - h.subst b := by
  refine X_pow_dvd_iff.2 fun n hn => ?_
  rw [map_sub, coeff_subst' ha, coeff_subst' hb, sub_eq_zero]
  refine finsum_congr fun k => ?_
  obtain ⟨q, hq⟩ := H.trans (sub_dvd_pow_sub_pow a b k)
  rw [sub_eq_iff_eq_add.1 hq]
  simp [coeff_X_pow_mul', hn.not_ge]

lemma L {f g : ℤ⟦X⟧} {k} (hg : constantCoeff g = 0) (hg1 : coeff 1 g = 1)
    (H : X ^ (k + 2) ∣ f - g) : X ^ (k + 4) ∣ o f - o g - X * (f - g) := by
  obtain ⟨q, hq⟩ := H
  obtain ⟨g, rfl⟩ := X_dvd_iff.2 hg
  obtain ⟨r, hr⟩ : X ^ 2 ∣ X * g - X := X_pow_dvd_iff.2 fun n hn => by
    interval_cases n <;> simp_all [coeff_succ_X_mul]
  obtain rfl := eq_add_of_sub_eq hq
  let p := X ^ (k + 2) * q + X * g
  let w := X ^ (k + 1) * q + g - 3 * X * (X ^ (k + 1) * q + g) ^ 2
  obtain ⟨E, hE⟩ := K r (hs p) (hs (X * g)) (e := k + 3) ⟨q * (1 - 3 * (p + X * g)),
    by dsimp [u, p]; ring⟩
  have e1 := congrArg (fun s => s.subst (u p)) hr
  have e2 := congrArg (fun s => s.subst (u (X * g))) hr
  simp only [o, subst_mul (hs _), subst_sub (hs _), subst_pow (hs _), subst_X (hs _),
    subst_add (hs _)] at e1 e2 ⊢
  generalize subst (u p) r = A at *
  generalize subst (u (X * g)) r = B at *
  refine ⟨X ^ k * w ^ (k + 2) * subst (u p) q - 3 * q * (X ^ (k + 1) * q + 2 * g) +
      q * (1 - 3 * (p + X * g)) * X * (w + g - 3 * X * g ^ 2) * A +
      X ^ 3 * (g - 3 * X * g ^ 2) ^ 2 * E, ?_⟩
  have hp : u p ^ (k + 2) = X ^ (2 * (k + 2)) * w ^ (k + 2) := by
    rw [pow_mul, ← mul_pow]; dsimp [u, p, w]; ring
  linear_combination (norm := (dsimp [u]; ring))
    e1 - e2 + u (X * g) ^ 2 * hE + subst (u p) q * hp

def st : ℕ → ℤ⟦X⟧
  | 0 => X
  | n + 1 => st n - C (coeff (n + 3) (o (st n))) * X ^ (n + 2)

lemma s0 (n) : constantCoeff (st n) = 0 ∧ coeff 1 (st n) = 1 := by
  induction n <;> simp_all [st, coeff_mul_X_pow']

lemma sc (n) : X ^ (n + 3) ∣ o (st n) - X ^ 2 := by
  induction n with
  | zero => exact ⟨-3, by rw [st, o, subst_X (hs _)]; dsimp [u]; ring⟩
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih
    obtain ⟨W, hW⟩ := L (f := st (n + 1)) (s0 n).1 (s0 n).2 ⟨-C (coeff (n + 3) (o (st n))), by rw [st]; ring⟩
    have : coeff (n + 3) (o (st n)) = constantCoeff q := by
      simpa [coeff_X_pow, coeff_X_pow_mul'] using congrArg (coeff (n + 3)) hq
    obtain ⟨V, hV⟩ := X_dvd_iff.2 (show constantCoeff (q - C (constantCoeff q)) = 0 by simp)
    exact ⟨W + V, by rw [← this] at hV; rw [st] at *; linear_combination hW + hq + X ^ (n + 3) * hV⟩

lemma sb {n m} (h : n ≤ m) : X ^ (n + 2) ∣ st m - st n := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m _ ih => rw [st, sub_right_comm]; exact dvd_sub ih ((pow_dvd_pow X (by omega)).mul_left _)

def se : ℤ⟦X⟧ := mk fun n => coeff n (st n)

lemma sa (n) : X ^ (n + 2) ∣ se - st n := X_pow_dvd_iff.2 fun k hk => by
  rw [map_sub, se, coeff_mk]
  rcases le_total k n with h | h <;> have := X_pow_dvd_iff.1 (sb h) k (by omega) <;>
    simp at this <;> linarith

lemma so : o se = X ^ 2 := by
  ext n
  obtain ⟨W, hW⟩ := L (s0 n).1 (s0 n).2 (sa n)
  obtain ⟨q, hq⟩ := sc n
  obtain ⟨p, hp⟩ := sa n
  have : o se - X ^ 2 = X ^ (n + 3) * (X * W + p + q) := by linear_combination hW + hq + X * hp
  simpa [sub_eq_zero, coeff_X_pow_mul'] using congrArg (coeff n) this
end

theorem OMA.solution : type_of% @OeisA396843.a_4 := by
  have hS : SourceEquation series :=
    Classical.epsilon_spec ⟨se, by simp [se, st], by simpa [se] using (s0 1).2, so⟩
  have hu : X ^ 2 ∣ u series := by
    obtain ⟨w, hw⟩ := X_dvd_iff.2 hS.1
    exact ⟨w - 3 * X * w ^ 2, by rw [u, hw]; ring⟩
  have H (n) (hn : n ≤ 5) : coeff n (X ^ 2 : ℤ⟦X⟧) =
      ∑ d ∈ ({1, 2} : Finset ℕ), coeff d series * coeff n (u series ^ d) := by
    rw [← hS.2.2, ← u, coeff_subst' (hs _), finsum_eq_sum_of_support_subset (s := {1, 2})]
    · rfl
    · rintro (_|_|_|d) h <;> try simp [hS.1] at h ⊢
      have h1 : (X : ℤ⟦X⟧) ^ (2 * (d + 3)) ∣ u series ^ (d + 3) := by
        rw [pow_mul]; exact pow_dvd_pow_of_dvd hu _
      simp [X_pow_dvd_iff.1 h1 n (by omega)] at h
  have h3 := H 3 (by omega)
  have h4 := H 4 (by omega)
  have h5 := H 5 (by omega)
  simp [u, pow_succ, coeff_mul, antidiagonal_succ, coeff_X, hS.1, hS.2.1] at h3 h4 h5
  rw [← map_ofNat C 3] at h3 h4 h5
  simp only [constantCoeff_C, coeff_C] at h3 h4 h5
  norm_num at h3 h4 h5
  rw [a]; nlinarith
