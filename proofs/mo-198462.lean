import OMAStatements.S_mo_198462

/-!
Source: https://mathoverflow.net/questions/198462
Credit: @Kay0k1

Iterating the divisor equation gives ⟨D^n l⟩ = ∑ (n choose j) deg^(n-j) ⟨∂^j l⟩, where ∂ lowers one
descendant index. The operator ∂ is nilpotent on every fixed set of insertions.
-/

open scoped PowerSeries

namespace OMA.S_mo_198462

variable {H Γ : Type*} [CommRing H] [AddCommMonoid Γ]

/-- The iterated lowering operator. -/
noncomputable def low (D : H) (c : Multiset (ℕ × H) → ℚ) : ℕ → Multiset (ℕ × H) → ℚ
  | 0 => c
  | j + 1 => lowered D (low D c j)

lemma lowered_congr {D : H} {c c' : Multiset (ℕ × H) → ℚ} {l : Multiset (ℕ × H)}
    (h : ∀ l', l'.card = l.card → psiDegree l' + 1 = psiDegree l → c l' = c' l') :
    lowered D c l = lowered D c' l := by
  classical
  unfold lowered
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun x hx => ?_)
  split_ifs with h0
  · rfl
  · have h1 := Multiset.cons_erase hx
    have h2 : psiDegree l = x.1 + psiDegree (l.erase x) := by
      conv_lhs => rw [← h1]
      simp [psiDegree]
    have h3 : l.card = (l.erase x).card + 1 := by
      conv_lhs => rw [← h1]
      simp
    have key := h ((x.1 - 1, D * x.2) ::ₘ l.erase x) (by simp [h3])
      (by
        have h4 : psiDegree ((x.1 - 1, D * x.2) ::ₘ l.erase x) = (x.1 - 1) + psiDegree (l.erase x) := by
          simp [psiDegree]
        omega)
    convert key

lemma lowered_zero {D : H} {c : Multiset (ℕ × H) → ℚ} {l : Multiset (ℕ × H)}
    (h : ∀ l', l'.card = l.card → psiDegree l' + 1 = psiDegree l → c l' = 0) :
    lowered D c l = 0 := by
  rw [lowered_congr (c' := fun _ => 0) h]
  unfold lowered
  simp

lemma low_zero (D : H) (c : Multiset (ℕ × H) → ℚ) : ∀ j l, psiDegree l < j → low D c j l = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | j + 1, l, h => lowered_zero fun l' _ h' => low_zero D c j l' (by omega)

lemma lowered_sum (D : H) (s : Finset ℕ) (a : ℕ → ℚ) (c : ℕ → Multiset (ℕ × H) → ℚ)
    (l : Multiset (ℕ × H)) :
    lowered D (fun l' => ∑ j ∈ s, a j * c j l') l = ∑ j ∈ s, a j * lowered D (c j) l := by
  classical
  unfold lowered
  have key : ∀ (m : Multiset (ℕ × H)) (q : ℕ → ℕ × H → ℚ),
      (m.map fun x => ∑ j ∈ s, a j * q j x).sum = ∑ j ∈ s, a j * (m.map (q j)).sum := by
    intro m q
    induction m using Multiset.induction with
    | empty => simp
    | cons x m ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, ih, mul_add, Finset.sum_add_distrib]
  rw [← key]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun x _ => ?_)
  split_ifs with h0
  · simp
  · rfl

/-- Insertions of `D` are not changed by the lowering operator. -/
lemma lowered_replicate (D : H) (c : Multiset (ℕ × H) → ℚ) (n : ℕ) (l : Multiset (ℕ × H)) :
    lowered D c (Multiset.replicate n (0, D) + l) =
      lowered D (fun l' => c (Multiset.replicate n (0, D) + l')) l := by
  classical
  unfold lowered
  rw [Multiset.map_add, Multiset.sum_add]
  have h1 : ((Multiset.replicate n ((0 : ℕ), D)).map fun x => if x.1 = 0 then (0 : ℚ) else
      c ((x.1 - 1, D * x.2) ::ₘ (Multiset.replicate n (0, D) + l).erase x)).sum = 0 := by
    rw [Multiset.map_replicate]
    simp
  rw [h1, zero_add]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun x hx => ?_)
  split_ifs with h0
  · rfl
  · rw [Multiset.erase_add_right_pos _ hx]
    change _ = c (Multiset.replicate n (0, D) + (x.1 - 1, D * x.2) ::ₘ l.erase x)
    rw [Multiset.add_cons]

section

variable {corr : ℕ → Γ → Multiset (ℕ × H) → ℚ} {D : H} {deg : Γ → ℚ}

lemma expand (hD : DivisorEquation corr D deg) (g : ℕ) (β : Γ) (n : ℕ) :
    ∀ l : Multiset (ℕ × H), Stable g β l.card → corr g β (Multiset.replicate n (0, D) + l) =
      ∑ j ∈ Finset.range (n + 1), (n.choose j * deg β ^ (n - j)) * low D (corr g β) j l := by
  induction n with
  | zero =>
    intro l _
    simp [low]
  | succ n ih =>
    intro l hl
    have hst : Stable g β (Multiset.replicate n (0, D) + l).card := by
      rcases hl with h | h
      · exact Or.inl h
      · refine Or.inr ?_
        rw [Multiset.card_add]
        omega
    rw [Multiset.replicate_succ, Multiset.cons_add, hD g β _ hst, lowered_replicate, ih l hl,
      lowered_congr (fun l' h1 _ => ih l' (by rw [h1]; exact hl)), lowered_sum]
    change _ + ∑ j ∈ Finset.range (n + 1), (n.choose j * deg β ^ (n - j)) *
      low D (corr g β) (j + 1) l = _
    rw [Finset.sum_range_succ' _ (n + 1), Finset.mul_sum, Finset.sum_range_succ' _ n,
      Finset.sum_range_succ _ n, Finset.sum_range_succ _ n]
    simp only [Nat.choose_succ_succ, Nat.cast_add, Nat.choose_zero_right, Nat.choose_self,
      Nat.sub_zero, Nat.sub_self, Nat.choose_succ_self, Nat.add_sub_add_right, Nat.cast_one,
      Nat.cast_zero]
    have h1 : ∀ j ∈ Finset.range n, deg β * ((n.choose (j + 1) * deg β ^ (n - (j + 1))) *
        low D (corr g β) (j + 1) l) =
        (n.choose (j + 1) * deg β ^ (n - j)) * low D (corr g β) (j + 1) l := by
      intro j hj
      have h2 : n - j = (n - (j + 1)) + 1 := by
        have := Finset.mem_range.1 hj
        omega
      rw [h2, pow_succ]
      ring
    rw [Finset.sum_congr rfl h1]
    simp only [add_mul, Finset.sum_add_distrib]
    ring

lemma key (hD : DivisorEquation corr D deg) (g : ℕ) (β : Γ) (l : Multiset (ℕ × H))
    (hl : Stable g β l.card) : ∃ P : Polynomial ℚ, P.natDegree ≤ psiDegree l ∧
      P.eval 0 = corr g β l ∧
      potential corr D g β l = (P : ℚ⟦X⟧) * PowerSeries.rescale (deg β) (PowerSeries.exp ℚ) := by
  let P : Polynomial ℚ := ∑ j ∈ Finset.range (psiDegree l + 1),
    Polynomial.monomial j (low D (corr g β) j l / j.factorial)
  have hP : ∀ j, P.coeff j = low D (corr g β) j l / j.factorial := by
    intro j
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_ite_eq' (Finset.range (psiDegree l + 1)) j]
    split_ifs with h
    · rfl
    · rw [low_zero D _ j l (by
        rw [Finset.mem_range] at h
        omega), zero_div]
  refine ⟨P, ?_, ?_, ?_⟩
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [hP, low_zero D _ j l hj, zero_div]
  · rw [← Polynomial.coeff_zero_eq_eval_zero, hP]
    simp [low]
  · ext n
    rw [potential, PowerSeries.coeff_mk, expand hD g β n l hl, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i (P : ℚ⟦X⟧) *
          PowerSeries.coeff j (PowerSeries.rescale (deg β) (PowerSeries.exp ℚ))) n, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [Polynomial.coeff_coe, hP, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
    have h1 : (n.choose j : ℚ) * j.factorial * (n - j).factorial = n.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj'
    have h2 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 j.factorial_ne_zero
    have h3 : ((n - j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (n - j).factorial_ne_zero
    have h4 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
    have h5 : (n.choose j : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hj').ne'
    rw [← h1] at h4 ⊢
    simp only [eq_ratCast, Rat.cast_eq_id, id_eq]
    field_simp

end

end OMA.S_mo_198462

open OMA.S_mo_198462

theorem OMA.solution : type_of% @OMA.S_mo_198462.main := by
  intro H Γ _ _ corr D deg h0 hD
  have hprim : ∀ g β l, Stable g β l.card → psiDegree l = 0 → potential corr D g β l =
      PowerSeries.C (corr g β l) * PowerSeries.rescale (deg β) (PowerSeries.exp ℚ) := by
    intro g β l hl hpsi
    obtain ⟨P, h1, h2, h3⟩ := key hD g β l hl
    rw [hpsi, Nat.le_zero] at h1
    have h4 := Polynomial.eq_C_of_natDegree_eq_zero h1
    rw [h3, h4, ← h2, Polynomial.coeff_zero_eq_eval_zero, Polynomial.coe_C]
  have hresc : PowerSeries.rescale (0 : ℚ) (PowerSeries.exp ℚ) = 1 := by
    rw [PowerSeries.rescale_zero_apply]
    simp
  have hvan : ∀ g l n, Stable g (0 : Γ) l.card → psiDegree l < n →
      corr g 0 (Multiset.replicate n (0, D) + l) = 0 := by
    intro g l n hl hn
    rw [expand hD g 0 n l hl]
    refine Finset.sum_eq_zero fun j hj => ?_
    rcases (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)).eq_or_lt with h | h
    · rw [h, low_zero D _ n l hn, mul_zero]
    · rw [h0, zero_pow (by omega), mul_zero, zero_mul]
  refine ⟨key hD, hprim, fun g l => ?_, fun g n hn => ?_⟩
  · let u : ℕ → ℚ := fun n => corr g 0 (Multiset.replicate n (0, D) + l) / n.factorial
    let P : Polynomial ℚ := ∑ j ∈ Finset.range (psiDegree l + 4), Polynomial.monomial j (u j)
    have hP : ∀ j, P.coeff j = u j := by
      intro j
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      rw [Finset.sum_ite_eq' (Finset.range (psiDegree l + 4)) j]
      split_ifs with h
      · rfl
      · rw [Finset.mem_range] at h
        have h1 := hvan g (Multiset.replicate 3 (0, D) + l) (j - 3)
          (Or.inr (by rw [Multiset.card_add, Multiset.card_replicate]; omega))
          (by
            have : psiDegree (Multiset.replicate 3 ((0 : ℕ), D) + l) = psiDegree l := by
              simp [psiDegree, Multiset.map_replicate]
            omega)
        rw [← add_assoc, ← Multiset.replicate_add, show j - 3 + 3 = j by omega] at h1
        change 0 = corr g 0 (Multiset.replicate j (0, D) + l) / j.factorial
        rw [h1, zero_div]
    refine ⟨P, ?_, ?_⟩
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro j hj
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      rw [Finset.sum_ite_eq' (Finset.range (psiDegree l + 4)) j, if_neg]
      rw [Finset.mem_range]
      omega
    · ext n
      rw [Polynomial.coeff_coe, hP, potential, PowerSeries.coeff_mk]
  · have h1 := hvan g (Multiset.replicate n (0, D)) 1
      (Or.inr (by rwa [Multiset.card_replicate])) (by simp [psiDegree, Multiset.map_replicate])
    rwa [← Multiset.replicate_add, add_comm 1 n] at h1
