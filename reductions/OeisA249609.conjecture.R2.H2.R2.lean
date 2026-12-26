import OMAReductions.R_OeisA249609_conjecture_R2

-- Reduction OeisA249609.conjecture.R2.H2.R2 of step OeisA249609.conjecture.R2.H2
-- Credit: @Wineondili

/-
# Binary-weight transfer and a signed central column in Pascal rows

Work with n = a + b times a sum of r powers of two. A positive
polynomial expansion valid up to K determines the first K tests
from a, b and the low bits of r, independent of the exponents.
At a dyadic column h the next multiplicity bit acts by adding the
weight of b^h modulo two. The adjacent columns a and a+1 have
opposite parities when a is a power of two dividing r.

For double shifts about the seed a, a different argument pairs the
signed terms and counts the borrows in column 2a+1.

The first remaining task concerns rows with neither expansion.
The second asks only for a tail in the surviving parameter classes
at the maximal admissible degree. The proof uses strong induction
to eliminate the case of a small seed when the prefix is inherited.
-/

namespace OMA.R_OeisA249609_conjecture_R2_H2_R2

/-- Residual rows without an admissible positive expansion through degree nine.
The last exclusion removes a signed family by an explicit coefficient bound. -/
def H1 : Prop :=
  let w (x : ℕ) := (Nat.digits 2 x).count 1
  ∀ n : ℕ, 18 ≤ n →
    (∀ k : ℕ, 1 ≤ k → k ≤ 9 → w (n.choose k) % 2 = 1) →
    (∀ a b r : ℕ, ∀ e : Fin r → ℕ, 8 ≤ a → 3 ≤ b → 0 < r →
      (∃ t : ℕ, (9 : ℕ).factorial ∣ b * 2^t) →
      (∃ L : ℕ, 0 < L ∧ (a+b*9)^9 < 2^L ∧
        ∀ f g : Fin r → ℕ, (∑ i, f i) ≤ 9 → (∑ i, g i) ≤ 9 → f ≠ g →
          (∑ i, e i * f i) + L ≤ (∑ i, e i * g i) ∨
          (∑ i, e i * g i) + L ≤ (∑ i, e i * f i)) →
      n ≠ a + b * ∑ i, 2^e i) →
    (∀ a b D z E L : ℕ, 4 ≤ a → 0 < b → 0 < D → D ∣ b →
      (2*a+1).factorial = D * 2^z →
      (a+1).factorial^2 * (2*b)^(2*a+1) < 2^(2*E) →
      0 < E → (2*a+4)*E ≤ L → n ≠ a + b * (2^E * (2^L+1))) →
    ∃ k : ℕ, 10 ≤ k ∧ k ≤ n/2 ∧ w (n.choose k) % 2 = 0

/-- Tail for the maximal degree K. All tests in the premises use the seed,
the multiplier and residues of the multiplicity. None uses the actual row. -/
def H2 : Prop :=
  let w (x : ℕ) := (Nat.digits 2 x).count 1
  ∀ a b r : ℕ, ∀ e : Fin r → ℕ, ∀ K : ℕ,
    let valid (j : ℕ) :=
      (∃ t : ℕ, j.factorial ∣ b * 2^t) ∧
      (∃ L : ℕ, 0 < L ∧ (a+b*j)^j < 2^L ∧
        ∀ f g : Fin r → ℕ, (∑ i, f i) ≤ j → (∑ i, g i) ≤ j → f ≠ g →
          (∑ i, e i * f i) + L ≤ (∑ i, e i * g i) ∨
          (∑ i, e i * g i) + L ≤ (∑ i, e i * f i))
    let W := Nat.log 2 ((a+b*K)^K) + 1
    let test (s k : ℕ) :=
      w ((a+b*(∑ i : Fin s, 2^(W*(K+1)^i.val))).choose k) % 2
    let n := a + b * ∑ i, 2^e i
    8 ≤ a → 3 ≤ b → 0 < r → 9 ≤ K → K ≤ a+1 →
    valid K → (∀ j, K < j → j ≤ a+1 → ¬ valid j) →
    (2^(Nat.log 2 K + 1) ∣ r → 2*K+1 < a) →
    (∀ m : ℕ, a = 2^m → a ∣ r → K ≤ a) →
    (∀ k : ℕ, 1 ≤ k → k ≤ K →
      let h := 2 ^ Nat.log 2 k
      (if k = h then (test (r % h) k + r / h * w (b^h)) % 2
       else test (r % (2*h)) k) = 1) →
    ∃ k : ℕ, K+1 ≤ k ∧ k ≤ n/2 ∧ w (n.choose k) % 2 = 0

open Finset

/-- Weight of a concatenation, invariance under a left shift, and exact
addition across an unordered finite family of disjoint binary windows. -/
theorem window_laws :
    let weight (n : ℕ) := (Nat.digits 2 n).count 1
    (∀ (high k low : ℕ), low < 2 ^ k →
      weight (high * 2 ^ k + low) = weight high + weight low) ∧
    (∀ z t : ℕ, weight (t*2^z) = weight t) ∧
    (∀ {ι : Type} (I : Finset ι) (c e : ι → ℕ) (L : ℕ),
      0 < L → (∀ i ∈ I, c i < 2^L) →
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → e i + L ≤ e j ∨ e j + L ≤ e i) →
      weight (∑ i ∈ I, c i * 2 ^ e i) = ∑ i ∈ I, weight (c i) ∧
        ∀ M, (∀ i ∈ I, e i + L ≤ M) → (∑ i ∈ I, c i * 2 ^ e i) < 2 ^ M) := by
  intro weight

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/96964a4129bebf34072e63422f1798be5b036f9e/reductions/OeisA249609.conjecture.R2.lean#L16-L26 (via LTS Wiki)
  -- The R2 concatenation proof, restated for the local weight function.
  have weight_pack (high k low : ℕ) (hlow : low < 2 ^ k) :
      weight (high * 2 ^ k + low) = weight high + weight low := by
    unfold weight
    by_cases hhigh : high = 0
    · simp [hhigh]
    have hlen := (Nat.digits_length_le_iff (by decide : 1 < (2 : ℕ)) low).mpr hlow
    have h := Nat.digits_append_zeroes_append_digits (b := 2) (m := high) (n := low)
      (k := k - (Nat.digits 2 low).length) (by decide) (Nat.pos_of_ne_zero hhigh)
    rw [Nat.add_sub_of_le hlen] at h
    rw [show high * 2 ^ k + low = low + 2 ^ k * high by ac_rfl, ← h]
    simp [List.count_replicate, Nat.add_comm]

  /- Disjoint windows suffice. Their starting positions need not be aligned. -/
  have disjoint_windows {ι : Type} (I : Finset ι) (c e : ι → ℕ) (L : ℕ)
      (_hL : 0 < L) (hc : ∀ i ∈ I, c i < 2^L)
      (he : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → e i + L ≤ e j ∨ e j + L ≤ e i) :
      weight (∑ i ∈ I, c i * 2 ^ e i) = ∑ i ∈ I, weight (c i) ∧
      ∀ M, (∀ i ∈ I, e i + L ≤ M) → (∑ i ∈ I, c i * 2 ^ e i) < 2 ^ M := by
    classical
    induction I using Finset.strongInductionOn with
    | _ I ih =>
      rcases I.eq_empty_or_nonempty with h0 | hn
      · subst I
        simp [weight]
      obtain ⟨a, ha, hmax⟩ := I.exists_max_image e hn
      have hm (i : ι) (hi : i ∈ I.erase a) := (mem_erase.mp hi).2
      obtain ⟨hw, hb⟩ := ih (I.erase a) (erase_ssubset ha)
        (fun i hi => hc i (hm i hi))
        (fun i hi j hj => he i (hm i hi) j (hm j hj))
      have hbound := hb (e a) (by
        intro i hi
        have := hmax i (hm i hi)
        have hs := he i (hm i hi) a ha (mem_erase.mp hi).1
        omega)
      rw [← add_sum_erase I (fun i => c i * 2 ^ e i) ha,
          ← add_sum_erase I (fun i => weight (c i)) ha]
      refine ⟨by rw [weight_pack _ _ _ hbound, hw], ?_⟩
      intro M hM
      calc
        _ < c a * 2 ^ e a + 2 ^ e a := Nat.add_lt_add_left hbound _
        _ = (c a + 1) * 2 ^ e a := (Nat.succ_mul _ _).symm
        _ ≤ 2^L * 2 ^ e a := Nat.mul_le_mul_right _ (hc a ha)
        _ = 2 ^ (e a + L) := by rw [pow_add, mul_comm]
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (hM a ha)

  have wt_shift (z t : ℕ) : weight (t * 2^z) = weight t := by
    simpa [weight] using weight_pack t z 0 (Nat.two_pow_pos _)

  exact ⟨weight_pack, wt_shift, @disjoint_windows⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/96964a4129bebf34072e63422f1798be5b036f9e/proofs/oeis-a230495.lean#L235-L265 (via LTS Wiki)
-- Related result for unscaled multinomials and a power-of-two number of slots.
-- Here a first-moment identity gives exact divisibility for every symmetric weight.
theorem weighted_moment (r k n : ℕ) (H : ℕ → ℕ) (hr : 0 < r) (F : (Fin r → ℕ) → ℕ)
    (hd : ∀ f : Fin r → ℕ, (∑ j, f j) = k → (∑ j, H (f j)) * F f = n * F f)
    (hF : ∀ (f : Fin r → ℕ) (σ : Equiv.Perm (Fin r)), F (f ∘ σ) = F f) :
    r ∣ n * (∑ f ∈ (univ : Finset (Fin r)).piAntidiag k, F f) := by
  classical
  let I := (univ : Finset (Fin r)).piAntidiag k
  let p : Fin r := ⟨0, hr⟩
  have perm (σ : Equiv.Perm (Fin r)) (f : Fin r → ℕ) (hf : f ∈ I) :
      f ∘ σ ∈ I := by
    apply mem_piAntidiag.mpr
    exact ⟨(Equiv.sum_comp σ f).trans (mem_piAntidiag.mp hf).1, fun i _ => mem_univ i⟩
  have same (j : Fin r) : (∑ f ∈ I, H (f j) * F f) = ∑ f ∈ I, H (f p) * F f := by
    let σ := Equiv.swap p j
    refine sum_bij' (fun f _ => f ∘ σ) (fun f _ => f ∘ σ.symm)
      (fun f hf => perm σ f hf) (fun f hf => perm σ.symm f hf) ?_ ?_ ?_
    · intro f _
      funext i
      simp
    · intro f _
      funext i
      simp
    · intro f _
      rw [hF]
      simp [σ]
  refine ⟨∑ f ∈ I, H (f p) * F f, ?_⟩
  calc
    _ = ∑ f ∈ I, ∑ j, H (f j) * F f := by
      rw [mul_sum]
      apply sum_congr rfl
      intro f hf
      rw [← sum_mul, hd f (mem_piAntidiag.mp hf).1]
    _ = ∑ _j : Fin r, ∑ f ∈ I, H (f p) * F f := by
      rw [sum_comm]
      exact sum_congr rfl (fun j _ => same j)
    _ = _ := by simp

theorem moment_dvd (r k : ℕ) (hr : 0 < r) (F : (Fin r → ℕ) → ℕ)
    (hF : ∀ (f : Fin r → ℕ) (σ : Equiv.Perm (Fin r)), F (f ∘ σ) = F f) :
    r ∣ k * (∑ f ∈ (univ : Finset (Fin r)).piAntidiag k, F f) := by
  apply weighted_moment r k k (fun i => i) hr F _ hF
  intro f hf
  exact congrArg (fun n => n * F f) hf

theorem even_of_moment {m k v : ℕ} (hk : 0 < k) (h : k < 2^m) (hd : 2^m ∣ k * v) :
    Even v := by
  rcases Nat.even_or_odd v with hv | hv
  · exact hv
  · have hc : Nat.Coprime (2^m) v := hv.coprime_two_left.pow_left m
    exact False.elim ((not_le.mpr h) (Nat.le_of_dvd hk (hc.dvd_mul_right.mp hd)))

theorem multinomial_append {r s k d : ℕ} {u : Fin r → ℕ} {v : Fin s → ℕ}
    (hu : ∑ j, u j = d) (hv : ∑ j, v j = k - d) (hd : d ≤ k) :
    Nat.multinomial univ (Fin.append u v) =
      k.choose d * Nat.multinomial univ v * Nat.multinomial univ u := by
  apply Nat.eq_of_mul_eq_mul_left
    (prod_pos (s:=univ) (f:=fun j => (Fin.append u v j).factorial)
      (fun _ _ => Nat.factorial_pos _))
  rw [Nat.multinomial_spec, Fin.sum_univ_add, Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, hu, hv, Nat.add_sub_of_le hd]
  calc
    _ = k.choose d * d.factorial * (k-d).factorial :=
      (Nat.choose_mul_factorial_mul_factorial hd).symm
    _ = k.choose d * ((∏ i, (u i).factorial) * Nat.multinomial univ u) *
        ((∏ i, (v i).factorial) * Nat.multinomial univ v) := by
      rw [Nat.multinomial_spec, Nat.multinomial_spec, hu, hv]
    _ = _ := by ac_rfl

/- A degree-j layer is the sum of the weights of the scaled
multinomial coefficients in r slots. A power of two exceeding j is
a period modulo two. At j = 2^m, one extra bit may contribute. -/
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 4000 in
theorem layer_laws :
    let weight (n : ℕ) := (Nat.digits 2 n).count 1
    let layer (r j c : ℕ) := ∑ f ∈ (univ : Finset (Fin r)).piAntidiag j,
        weight (c * Nat.multinomial univ f)
    (∀ r c, layer r 0 c = weight c) ∧
    (∀ r k c, 0 < r → r ∣ k * layer r k c) ∧
    (∀ {m k : ℕ}, k < 2^m → ∀ r c,
      layer r k c % 2 = layer (r % 2^m) k c % 2) ∧
    (∀ r m c, layer r (2^m) c % 2 = (layer (r % 2^m) (2^m) c +
      r / 2^m * weight (c * (2^m).factorial)) % 2) ∧
    (∀ {m r : ℕ}, 0 < r → 2^m ∣ r → ∀ c,
      layer r (2^m) c % 2 = ((r / 2^m) * weight (c * (2^m).factorial)) % 2) := by
  intro weight layer
  have weight_dvd (r k c : ℕ) (hr : 0 < r) :
      r ∣ k * (∑ f ∈ (univ : Finset (Fin r)).piAntidiag k,
        weight (c * Nat.multinomial univ f)) := by
    apply moment_dvd r k hr
    intro f σ
    have hp : (∏ i, (f (σ i)).factorial) = ∏ i, (f i).factorial :=
      Equiv.prod_comp σ (fun i => (f i).factorial)
    simp only [Nat.multinomial, Function.comp_apply, Equiv.sum_comp, hp]

  have layer_zero (r c : ℕ) : layer r 0 c = weight c := by
    simp [layer, Nat.multinomial]

  let occupied {r : ℕ} (f : Fin r → ℕ) := univ.filter (fun i => f i ≠ 0)

  have occupied_size {r : ℕ} (f : Fin r → ℕ) :
      (occupied f).card = ∑ i, if f i = 0 then 0 else 1 := by
    simp [occupied, card_filter, ite_not]

  have occupied_comp {r : ℕ} (f : Fin r → ℕ) (σ : Equiv.Perm (Fin r)) :
      (occupied (f ∘ σ)).card = (occupied f).card := by
    rw [occupied_size, occupied_size]
    exact Equiv.sum_comp σ (fun j => if f j = 0 then 0 else 1)

  let slice (r k t c : ℕ) :=
    ∑ f ∈ (univ : Finset (Fin r)).piAntidiag k,
      if (occupied f).card = t then weight (c * Nat.multinomial univ f) else 0

  have slice_dvd {r : ℕ} (hr : 0 < r) (k t c : ℕ) :
      r ∣ t * slice r k t c := by
    apply weighted_moment r k t (fun v => if v = 0 then 0 else 1) hr
    · intro f _
      rw [← occupied_size]
      split
      · next h => rw [h]
      · simp
    · intro f σ
      have hp : (∏ i, (f (σ i)).factorial) = ∏ i, (f i).factorial :=
        Equiv.prod_comp σ (fun i => (f i).factorial)
      rw [occupied_comp]
      simp only [Nat.multinomial, Function.comp_apply, Equiv.sum_comp, hp]

  have occupied_le {r : ℕ} (f : Fin r → ℕ) : (occupied f).card ≤ ∑ i, f i := by
    rw [occupied_size]
    apply sum_le_sum
    intro i _
    split <;> omega

  have occupied_zero {r : ℕ} (f : Fin r → ℕ) (h : (occupied f).card = 0) :
      ∑ i, f i = 0 := by
    rw [card_eq_zero] at h
    apply sum_eq_zero
    intro i _
    by_contra hi
    have hm : i ∈ occupied f := mem_filter.mpr ⟨mem_univ _, hi⟩
    simp [h] at hm

  have by_size (r k c : ℕ) : layer r k c = ∑ t ∈ range (k+1), slice r k t c := by
    unfold slice layer
    rw [sum_comm]
    apply sum_congr rfl
    intro f hf
    have hh := (occupied_le f).trans (mem_piAntidiag.mp hf).1.le
    have hs := mem_range.mpr (Nat.lt_succ_of_le hh)
    simp [hs]

  have slice_zero {r k : ℕ} (hk : 0 < k) (c : ℕ) : slice r k 0 c = 0 := by
    apply sum_eq_zero
    intro f hf
    have h : (occupied f).card ≠ 0 := by
      intro hx
      exact hk.ne' ((mem_piAntidiag.mp hf).1.symm.trans (occupied_zero f hx))
    exact if_neg h

  have last_slice {r k m : ℕ} (hr : 0 < r) (hdiv : 2^m ∣ r)
      (hk : 0 < k) (hkm : k ≤ 2^m) (c : ℕ) :
      layer r k c % 2 = slice r k k c % 2 := by
    rw [by_size, sum_range_succ]
    have h : 2 ∣ ∑ t ∈ range k, slice r k t c := by
      apply dvd_sum
      intro t ht
      by_cases ht0 : t = 0
      · rw [ht0, slice_zero hk]
        exact dvd_zero _
      exact (even_of_moment (Nat.pos_of_ne_zero ht0) ((mem_range.mp ht).trans_le hkm)
          (hdiv.trans (slice_dvd hr k t c))).two_dvd
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h, zero_add, Nat.mod_mod]

  let marked {r : ℕ} (s : Finset (Fin r)) (i : Fin r) : ℕ := if i ∈ s then 1 else 0

  have occupied_marked {r : ℕ} (s : Finset (Fin r)) : occupied (marked s) = s := by
    ext i
    by_cases hi : i ∈ s <;> simp [occupied, marked, hi]

  have marked_sum {r : ℕ} (s : Finset (Fin r)) : ∑ i, marked s i = s.card := by
    unfold marked
    rw [← sum_filter]
    simp

  have marked_unique {r : ℕ} (f : Fin r → ℕ) (h : (occupied f).card = ∑ i, f i) :
      marked (occupied f) = f := by
    have hle (i : Fin r) : marked (occupied f) i ≤ f i := by
      by_cases hi : f i = 0
      · simp [marked, occupied, hi]
      · simpa [marked, occupied, hi] using Nat.succ_le_of_lt (Nat.pos_of_ne_zero hi)
    funext i
    by_contra hne
    have hx := Finset.sum_lt_sum (s := (univ : Finset (Fin r))) (fun j _ => hle j)
      ⟨i,mem_univ i,lt_of_le_of_ne (hle i) hne⟩
    rw [marked_sum, h] at hx
    exact (lt_irrefl _) hx

  have marked_coeff {r : ℕ} (s : Finset (Fin r)) :
      Nat.multinomial univ (marked s) = s.card.factorial := by
    have hp : ∏ i, (marked s i).factorial = 1 := by
      apply prod_eq_one
      intro i _
      by_cases hi : i ∈ s <;> simp [marked, hi]
    rw [Nat.multinomial, hp, marked_sum, Nat.div_one]

  have slice_eq (r k c : ℕ) :
      slice r k k c = r.choose k * weight (c * k.factorial) := by
    classical
    let A := (univ : Finset (Fin r)).piAntidiag k
    let J := A.filter (fun f => (occupied f).card = k)
    let S := powersetCard k (univ : Finset (Fin r))
    have cs (s : Finset (Fin r)) (hs : s ∈ S) := (mem_powersetCard.mp hs).2
    have hJ (s : Finset (Fin r)) (hs : s ∈ S) : marked s ∈ J := by
      exact mem_filter.mpr ⟨mem_piAntidiag.mpr ⟨(marked_sum s).trans (cs _ hs),
        fun i _ => mem_univ i⟩, by rw [occupied_marked, cs _ hs]⟩
    unfold slice
    rw [← sum_filter]
    calc
      _ = ∑ _s ∈ S, weight (c * k.factorial) := by
        refine sum_bij' (fun f _ => occupied f) (fun s _ => marked s) ?_ hJ ?_ ?_ ?_
        · intro f hf
          exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hf).2⟩
        · intro f hf
          obtain ⟨h1,h2⟩ := mem_filter.mp hf
          exact marked_unique f (h2.trans (mem_piAntidiag.mp h1).1.symm)
        · exact fun s _ => occupied_marked s
        · intro f hf
          obtain ⟨h1,h2⟩ := mem_filter.mp hf
          have hfg := marked_unique f (h2.trans (mem_piAntidiag.mp h1).1.symm)
          have hc := marked_coeff (occupied f)
          rw [hfg, h2] at hc
          rw [hc]
      _ = _ := by simp [S, card_powersetCard]

  have critical_layer {m r : ℕ} (hr : 0 < r) (h : 2^m ∣ r) (c : ℕ) :
      layer r (2^m) c % 2 = ((r / 2^m) * weight (c * (2^m).factorial)) % 2 := by
    rw [last_slice hr h (Nat.two_pow_pos m) le_rfl, slice_eq]
    have hl : r.choose (2^m) % 2 = (r / 2^m) % 2 := by
      have he := Choose.choose_pow_mul_pow_mul_modEq_choose_nat (p:=2) (k:=m)
        (a:=r / 2^m) (b:=1)
      rw [Nat.mul_div_cancel' h, mul_one, Nat.choose_one_right] at he
      exact he
    rw [Nat.mul_mod, hl, ← Nat.mul_mod]

  /- Convolution in the number of slots. The outer index is the total
  degree assigned to the first group. No parity is lost here. -/
  have layer_concat (r s k c : ℕ) :
      layer (r+s) k c = ∑ d ∈ range (k+1),
        ∑ v ∈ (univ : Finset (Fin s)).piAntidiag (k-d),
          layer r d (c * k.choose d * Nat.multinomial univ v) := by
    classical
    let B := fun d : ℕ =>
      ((univ : Finset (Fin s)).piAntidiag (k-d)) ×ˢ ((univ : Finset (Fin r)).piAntidiag d)
    let I := (range (k+1)).sigma B
    let G := fun z : (Σ _ : ℕ, (Fin s → ℕ) × (Fin r → ℕ)) =>
      weight (c * k.choose z.1 * Nat.multinomial univ z.2.1 * Nat.multinomial univ z.2.2)
    symm
    have left : (∑ d ∈ range (k+1),
        ∑ v ∈ (univ : Finset (Fin s)).piAntidiag (k-d),
          layer r d (c * k.choose d * Nat.multinomial univ v)) = ∑ z ∈ I, G z := by
      dsimp only [I]
      rw [sum_sigma]
      apply sum_congr rfl
      intro d _
      dsimp only [B]
      rw [sum_product]
    rw [left]
    apply sum_bij (fun z _ => Fin.append z.2.2 z.2.1)
    · rintro ⟨d,v,u⟩ hz
      obtain ⟨hd, hu⟩ := mem_sigma.mp hz
      obtain ⟨hv,hu⟩ := mem_product.mp hu
      refine mem_piAntidiag.mpr ⟨?_, fun i _ => mem_univ i⟩
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      rw [(mem_piAntidiag.mp hu).1, (mem_piAntidiag.mp hv).1,
        Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hd))]
    · rintro ⟨d,v,u⟩ hz ⟨d',v',u'⟩ hz' he
      change Fin.append u v = Fin.append u' v' at he
      have le : u = u' := by
        funext i
        simpa only [Fin.append_left] using congrFun he (Fin.castAdd s i)
      have ri : v = v' := by
        funext i
        simpa only [Fin.append_right] using congrFun he (Fin.natAdd r i)
      subst u' v'
      have hd : ∑ i, u i = d :=
        (mem_piAntidiag.mp (mem_product.mp (mem_sigma.mp hz).2).2).1
      have hd' : ∑ i, u i = d' :=
        (mem_piAntidiag.mp (mem_product.mp (mem_sigma.mp hz').2).2).1
      rw [hd.symm, hd'.symm]
    · intro w hw
      let u := fun i : Fin r => w (Fin.castAdd s i)
      let v := fun i : Fin s => w (Fin.natAdd r i)
      have hm : (∑ i, u i) + (∑ i, v i) = k :=
        (Fin.sum_univ_add w).symm.trans (mem_piAntidiag.mp hw).1
      refine ⟨⟨∑ i, u i, v, u⟩, ?_, Fin.append_castAdd_natAdd⟩
      apply mem_sigma.mpr
      refine ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le.intro hm)), mem_product.mpr ⟨?_,?_⟩⟩
      · exact mem_piAntidiag.mpr ⟨show ∑ i, v i = k - ∑ i, u i by omega, fun i _ => mem_univ i⟩
      · exact mem_piAntidiag.mpr ⟨rfl, fun i _ => mem_univ i⟩
    · rintro ⟨d,v,u⟩ hz
      obtain ⟨hd,hu⟩ := mem_sigma.mp hz
      obtain ⟨hv,hu⟩ := mem_product.mp hu
      change weight (c * k.choose d * Nat.multinomial univ v * Nat.multinomial univ u) =
        weight (c * Nat.multinomial univ (Fin.append u v))
      rw [multinomial_append (mem_piAntidiag.mp hu).1 (mem_piAntidiag.mp hv).1
        (Nat.le_of_lt_succ (mem_range.mp hd)), ← mul_assoc, ← mul_assoc]

  /- For degree at most the first nonzero bit of r, only the two end
  terms of the convolution can survive reduction modulo two. -/
  have two_ends {m r s k : ℕ} (hr : 0 < r) (hd : 2^m ∣ r) (hk : 0 < k)
      (hlt : k ≤ 2^m) (c : ℕ) :
      layer (r+s) k c % 2 = (layer s k c + layer r k c) % 2 := by
    let A (d : ℕ) := ∑ v ∈ (univ : Finset (Fin s)).piAntidiag (k-d),
      layer r d (c * k.choose d * Nat.multinomial univ v)
    have h0 : A 0 = layer s k c := by simp [A, layer, Nat.multinomial]
    have h1 : A k = layer r k c := by simp [A, Nat.multinomial]
    have hsum : (∑ d ∈ range k, A d) % 2 = layer s k c % 2 := by
      obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      rw [hu, sum_range_succ', h0]
      have hp : 2 ∣ ∑ d ∈ range u, A (d+1) := by
        apply dvd_sum
        intro d h
        apply dvd_sum
        intro v _
        have hl : d+1 < 2^m := by have := mem_range.mp h; omega
        exact (even_of_moment (Nat.succ_pos d) hl
          (hd.trans (weight_dvd r (d+1) _ hr))).two_dvd
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hp, zero_add, Nat.mod_mod, ← hu]
    rw [layer_concat]
    change (∑ d ∈ range (k+1), A d) % 2 = _
    rw [sum_range_succ, Nat.add_mod, hsum, h1, ← Nat.add_mod]

  have layer_period {m r s k : ℕ} (hd : 2^m ∣ r) (hlt : k < 2^m) (c : ℕ) :
      layer (r+s) k c % 2 = layer s k c % 2 := by
    by_cases hr : r = 0
    · simp [hr]
    by_cases hk : k = 0
    · simp [hk, layer_zero]
    have hp : 2 ∣ layer r k c :=
      (even_of_moment (Nat.pos_of_ne_zero hk) hlt
        (hd.trans (weight_dvd r k c (Nat.pos_of_ne_zero hr)))).two_dvd
    rw [two_ends (Nat.pos_of_ne_zero hr) hd (Nat.pos_of_ne_zero hk) hlt.le,
      Nat.add_mod, Nat.mod_eq_zero_of_dvd hp, add_zero, Nat.mod_mod]

  have layer_compress {m k : ℕ} (hlt : k < 2^m) (r c : ℕ) :
      layer r k c % 2 = layer (r % 2^m) k c % 2 := by
    have h := layer_period (s:=r%2^m) (dvd_mul_right (2^m) (r/2^m)) hlt c
    rwa [add_comm, Nat.mod_add_div] at h

  have dyadic_layer (r m c : ℕ) :
      layer r (2^m) c % 2 = (layer (r % 2^m) (2^m) c +
        r / 2^m * weight (c * (2^m).factorial)) % 2 := by
    let s := r % 2^m
    let u := 2^m * (r / 2^m)
    have hu : u + s = r := (add_comm _ _).trans (Nat.mod_add_div r _)
    have hdiv : 2^m ∣ u := dvd_mul_right _ _
    have hx : u / 2^m = r / 2^m := Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)
    by_cases hp : u = 0
    · have hq : r / 2^m = 0 := by rw [← hx,hp,Nat.zero_div]
      have h : r = s := by rw [hp,zero_add] at hu; exact hu.symm
      rw [hq, zero_mul, add_zero]
      exact congrArg (fun t => layer t (2^m) c % 2) h
    · have hh := two_ends (s:=s) (Nat.pos_of_ne_zero hp) hdiv
        (Nat.two_pow_pos _) le_rfl c
      rw [hu, Nat.add_mod, critical_layer (Nat.pos_of_ne_zero hp) hdiv, hx, ← Nat.add_mod] at hh
      exact hh
  exact ⟨layer_zero, weight_dvd, @layer_compress, dyadic_layer, @critical_layer⟩

theorem falling (a k : ℕ) (ha : k ≤ a + 1) :
    ∃ c : ℕ → ℕ, c k = 1 ∧ ∀ x : ℕ, (a+x).descFactorial k =
      ∑ j ∈ range (k+1), c j * x^j := by
  induction k with
  | zero =>
    exact ⟨fun _ => 1, rfl, fun x => by simp⟩
  | succ k ih =>
    obtain ⟨c, hk, he⟩ := ih (by omega)
    let l := fun j => if j ≤ k then (a-k) * c j else 0
    let u := fun j : ℕ => if j = 0 then 0 else c (j-1)
    refine ⟨fun j => l j + u j, by simp [l,u,hk], ?_⟩
    intro x
    have hl : (∑ j ∈ range (k+1+1), l j * x^j) =
        (a-k) * ∑ j ∈ range (k+1), c j * x^j := by
      rw [sum_range_succ, mul_sum]
      have hz : l (k+1) = 0 := by simp [l]
      rw [hz, zero_mul, add_zero]
      apply sum_congr rfl
      intro j hj
      have h := Nat.le_of_lt_succ (mem_range.mp hj)
      simp only [l, if_pos h, mul_assoc]
    have hu : (∑ j ∈ range (k+1+1), u j * x^j) =
        x * ∑ j ∈ range (k+1), c j * x^j := by
      rw [sum_range_succ', mul_sum, show u 0 = 0 by rfl, zero_mul, add_zero]
      apply sum_congr rfl
      intro j _
      rw [show u (j+1) = c j by simp [u], pow_succ]
      ac_rfl
    rw [Nat.descFactorial_succ, show a + x - k = (a-k)+x by omega, he, add_mul]
    simp only [add_mul, sum_add_distrib, hl, hu]

theorem eval_zero (p : ℕ → ℕ) (k : ℕ) :
    (∑ j ∈ range (k+1), p j * (0:ℕ)^j) = p 0 := by
  rw [sum_range_succ']
  simp

/-- Removing the odd part of the factorial preserves integrality because
the step is a multiple of that odd part. -/
theorem choose_poly (a b k D z : ℕ) (ha : k ≤ a+1)
    (hd : 0 < D) (hf : k.factorial = D * 2^z) (hb : D ∣ b) :
    ∃ p : ℕ → ℕ, p 0 = a.choose k * 2^z ∧ p k * D = b^k ∧
      ∀ x : ℕ, (a+b*x).choose k * 2^z = ∑ j ∈ range (k+1), p j * x^j := by
  obtain ⟨c, hk, h⟩ := falling a k ha
  let p (j : ℕ) := (c j * b^j) / D
  have hpc (j : ℕ) : p j * D = c j * b^j := by
    apply Nat.div_mul_cancel
    by_cases hj : j = 0
    · subst j
      have hx := h 0
      rw [add_zero, Nat.descFactorial_eq_factorial_mul_choose, hf, eval_zero] at hx
      rw [pow_zero, mul_one, ← hx]
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    · exact dvd_mul_of_dvd_right (dvd_pow hb hj) _
  have eval (x : ℕ) :
      (a+b*x).choose k * 2^z = ∑ j ∈ range (k+1), p j * x^j := by
    apply Nat.eq_of_mul_eq_mul_right hd
    calc
      _ = (a+b*x).descFactorial k := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, hf]
        ac_rfl
      _ = _ := by
        rw [h, sum_mul]
        apply sum_congr rfl
        intro j _
        rw [mul_pow, mul_right_comm (p j) (x^j) D, hpc, mul_assoc]
  refine ⟨p, ?_, by rw [hpc, hk, one_mul], eval⟩
  have hz := eval 0
  rw [mul_zero, add_zero, eval_zero] at hz
  exact hz.symm

theorem rising (k : ℕ) :
    ∃ c : ℕ → ℕ, c (k+1) = 1 ∧ 2*c k = (k+1)*k ∧
      ∀ x : ℕ, (k+x).descFactorial (k+1) =
        ∑ j ∈ range (k+1+1), c j * x^j := by
  induction k with
  | zero =>
    refine ⟨fun i => i, rfl, rfl, ?_⟩
    intro x
    simp [sum_range_succ]
  | succ k ih =>
    obtain ⟨c, hk, hs, he⟩ := ih
    let l := fun j => if j ≤ k+1 then (k+1) * c j else 0
    let u := fun j : ℕ => if j = 0 then 0 else c (j-1)
    refine ⟨fun j => l j + u j, by simp [l,u,hk], ?_, ?_⟩
    · simp only [l,u, le_refl, if_true, hk, mul_one, Nat.succ_ne_zero,
        if_false, Nat.add_sub_cancel, mul_add, hs]
      ring
    intro x
    have hl : (∑ j ∈ range (k+1+1+1), l j * x^j) =
        (k+1) * ∑ j ∈ range (k+1+1), c j * x^j := by
      rw [sum_range_succ, mul_sum]
      rw [show l (k+1+1) = 0 by simp [l], zero_mul, add_zero]
      apply sum_congr rfl
      intro j hj
      have h := Nat.le_of_lt_succ (mem_range.mp hj)
      simp only [l, if_pos h, mul_assoc]
    have hu : (∑ j ∈ range (k+1+1+1), u j * x^j) =
        x * ∑ j ∈ range (k+1+1), c j * x^j := by
      rw [sum_range_succ', mul_sum, show u 0 = 0 by rfl, zero_mul, add_zero]
      apply sum_congr rfl
      intro j _
      rw [show u (j+1) = c j by simp [u], pow_succ]
      ac_rfl
    rw [Nat.succ_add, Nat.succ_descFactorial_succ, Nat.add_right_comm k x 1, he, add_mul]
    simp only [add_mul, sum_add_distrib, hl, hu]

theorem next_poly (b k D z : ℕ) (hd : 0 < D)
    (hf : (k+1).factorial = D * 2^z) (hb : D ∣ b) :
    ∃ p : ℕ → ℕ, p 0 = 0 ∧ 2 * (p k * k.factorial) = b^k * 2^z * k ∧
      ∀ x : ℕ, (k+b*x).choose (k+1) * 2^z = ∑ j ∈ range (k+1+1), p j * x^j := by
  obtain ⟨c, _, hs, h⟩ := rising k
  let p (j : ℕ) := (c j * b^j) / D
  have hpc (j : ℕ) : p j * D = c j * b^j := by
    apply Nat.div_mul_cancel
    by_cases hj : j = 0
    · subst j
      have hx := h 0
      rw [add_zero, Nat.descFactorial_eq_factorial_mul_choose, hf, eval_zero] at hx
      rw [pow_zero, mul_one, ← hx]
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    · exact dvd_mul_of_dvd_right (dvd_pow hb hj) _
  have eval (x : ℕ) :
      (k+b*x).choose (k+1) * 2^z = ∑ j ∈ range (k+1+1), p j * x^j := by
    apply Nat.eq_of_mul_eq_mul_right hd
    calc
      _ = (k+b*x).descFactorial (k+1) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, hf]
        ac_rfl
      _ = _ := by
        rw [h, sum_mul]
        apply sum_congr rfl
        intro j _
        rw [mul_pow, mul_right_comm (p j) (x^j) D, hpc, mul_assoc]
  refine ⟨p, ?_, ?_, eval⟩
  · have hz := eval 0
    rw [mul_zero, add_zero, eval_zero, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self _), zero_mul] at hz
    exact hz.symm
  · apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k)
    calc
      _ = 2 * p k * (k+1).factorial := by rw [Nat.factorial_succ, Nat.succ_eq_add_one]; ac_rfl
      _ = 2 * (p k * D) * 2^z := by rw [hf]; ac_rfl
      _ = (2*c k) * b^k * 2^z := by rw [hpc]; ac_rfl
      _ = _ := by rw [hs]; ac_rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/96964a4129bebf34072e63422f1798be5b036f9e/proofs/oeis-a230495.lean#L97-L124 (via LTS Wiki)
-- The digit-code argument now compares monomials of different degrees too.
private lemma digits_code {s : ℕ} (b : ℕ) (f : Fin s → ℕ) :
    Nat.ofDigits b (List.ofFn f) = ∑ j, f j * b ^ j.val := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [List.ofFn_succ, Nat.ofDigits_cons, Fin.sum_univ_succ, ih, mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
    congr 1
    apply sum_congr rfl
    intro j _
    ring

theorem weight_limit {k K a b L : ℕ} (ha : 0 < a) (hk : k ≤ K)
    (hw : (a+b*K)^K < 2^L) : (a+b*k)^k < 2^L := by
  have hbase : a+b*k ≤ a+b*K := Nat.add_le_add_left (Nat.mul_le_mul_left _ hk) _
  exact ((Nat.pow_le_pow_left hbase k).trans
    (Nat.pow_le_pow_right (show 0 < a+b*K by omega) hk)).trans_lt hw

/- The full tests, the bit-by-bit form of the tests and the
adjacent-column obstruction. The restriction on exponents refers
to sums with multiplicities, not just to the individual exponents. -/
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem separated_columns :
    let weight (n : ℕ) := (Nat.digits 2 n).count 1

    let exponent {r : ℕ} (e f : Fin r → ℕ) := ∑ i, e i * f i

    /- The multiset sums of at most k exponents have disjoint binary windows. -/
    let Spaced {r : ℕ} (k L : ℕ) (e : Fin r → ℕ) : Prop :=
      ∀ f g : Fin r → ℕ, (∑ i, f i) ≤ k → (∑ i, g i) ≤ k → f ≠ g →
        exponent e f + L ≤ exponent e g ∨ exponent e g + L ≤ exponent e f

    let bits {r : ℕ} (e : Fin r → ℕ) := ∑ i, 2 ^ e i

    let test (a b K s k : ℕ) : ℕ :=
      let w := Nat.log 2 ((a+b*K)^K) + 1
      weight ((a+b*bits (fun i : Fin s => w*(K+1)^i.val)).choose k) % 2
    ∀ {a b K t L r : ℕ} (e : Fin r → ℕ), 0 < K → K ≤ a+1 → 0 < a →
      K.factorial ∣ b * 2^t → 0 < r → 0 < L → Spaced K L e → (a+b*K)^K < 2^L →
    (∀ {m : ℕ}, K < 2^m → ∀ k ≤ K,
      weight ((a+b*bits e).choose k) % 2 = test a b K (r%2^m) k) ∧
    (∀ k, 1 ≤ k → k ≤ K →
      let h := 2 ^ Nat.log 2 k
      weight ((a+b*bits e).choose k) % 2 =
        if k = h then (test a b K (r % h) k + r / h * weight (b^h)) % 2
        else test a b K (r % (2*h)) k) ∧
    (∀ m : ℕ, 0 < m → a = 2^m → a ∣ r → K = a+1 →
      weight ((a+b*bits e).choose a) % 2 ≠ weight ((a+b*bits e).choose (a+1)) % 2) := by
  intro weight exponent Spaced bits test
  let layer (r j c : ℕ) := ∑ f ∈ (univ : Finset (Fin r)).piAntidiag j,
      weight (c * Nat.multinomial univ f)
  have wprops :
    (∀ (high k low : ℕ), low < 2 ^ k →
      weight (high * 2 ^ k + low) = weight high + weight low) ∧
    (∀ z t : ℕ, weight (t*2^z) = weight t) ∧
    (∀ {ι : Type} (I : Finset ι) (c e : ι → ℕ) (L : ℕ),
      0 < L → (∀ i ∈ I, c i < 2^L) →
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → e i + L ≤ e j ∨ e j + L ≤ e i) →
      weight (∑ i ∈ I, c i * 2 ^ e i) = ∑ i ∈ I, weight (c i) ∧
        ∀ M, (∀ i ∈ I, e i + L ≤ M) → (∑ i ∈ I, c i * 2 ^ e i) < 2 ^ M) := window_laws
  obtain ⟨weight_pack, wt_shift, disjoint_windows⟩ := wprops
  have lprops :
    (∀ r c, layer r 0 c = weight c) ∧
    (∀ r k c, 0 < r → r ∣ k * layer r k c) ∧
    (∀ {m k : ℕ}, k < 2^m → ∀ r c,
      layer r k c % 2 = layer (r % 2^m) k c % 2) ∧
    (∀ r m c, layer r (2^m) c % 2 = (layer (r % 2^m) (2^m) c +
      r / 2^m * weight (c * (2^m).factorial)) % 2) ∧
    (∀ {m r : ℕ}, 0 < r → 2^m ∣ r → ∀ c,
      layer r (2^m) c % 2 = ((r / 2^m) * weight (c * (2^m).factorial)) % 2) := layer_laws
  obtain ⟨layer_zero, weight_dvd, layer_compress, dyadic_layer, critical_layer⟩ := lprops
  have power_terms {r : ℕ} (e : Fin r → ℕ) (j : ℕ) :
      bits e ^ j = ∑ f ∈ (univ : Finset (Fin r)).piAntidiag j,
        Nat.multinomial univ f * 2 ^ exponent e f := by
    unfold bits
    rw [sum_pow_eq_sum_piAntidiag]
    apply sum_congr rfl
    intro f _
    simp only [Nat.cast_id, ← pow_mul, prod_pow_eq_pow_sum, exponent]

  /- The exact weight depends on the coefficient list and number of slots,
  but no longer on their possibly nonuniform spacings. -/
  have spectrum {r k L : ℕ} (e : Fin r → ℕ) (c : ℕ → ℕ) (hL : 0 < L)
      (hs : Spaced k L e) (hc : ∀ j ≤ k, c j * j.factorial < 2 ^ L) :
      weight (∑ j ∈ range (k+1), c j * bits e ^ j) =
        ∑ j ∈ range (k+1), layer r j (c j) := by
    classical
    let A := fun j : ℕ => (univ : Finset (Fin r)).piAntidiag j
    let I := (range (k+1)).sigma A
    let C := fun p : (Σ _ : ℕ, Fin r → ℕ) => c p.1 * Nat.multinomial univ p.2
    let E := fun p : (Σ _ : ℕ, Fin r → ℕ) => exponent e p.2
    have expand (u : Fin r → ℕ) :
        (∑ j ∈ range (k+1), c j * bits u ^ j) =
        ∑ p ∈ I, C p * 2 ^ exponent u p.2 := by
      dsimp only [I]
      rw [sum_sigma]
      apply sum_congr rfl
      intro j _
      rw [power_terms, mul_sum]
      exact sum_congr rfl (fun f _ => (mul_assoc _ _ _).symm)
    have hsep : ∀ p ∈ I, ∀ q ∈ I, p ≠ q → E p + L ≤ E q ∨ E q + L ≤ E p := by
      rintro ⟨i,f⟩ hp ⟨j,g⟩ hq hne
      obtain ⟨hi, hfi⟩ := mem_sigma.mp hp
      obtain ⟨hj, hgj⟩ := mem_sigma.mp hq
      have hf : ∑ t, f t = i := (mem_piAntidiag.mp hfi).1
      have hg : ∑ t, g t = j := (mem_piAntidiag.mp hgj).1
      have hfg : f ≠ g := by
        intro h
        subst g
        exact hne (by rw [hf.symm, hg.symm])
      exact hs f g (hf.le.trans (Nat.le_of_lt_succ (mem_range.mp hi)))
        (hg.le.trans (Nat.le_of_lt_succ (mem_range.mp hj))) hfg
    have low (p) (hp : p ∈ I) : C p < 2 ^ L := by
      obtain ⟨hi, hf⟩ := mem_sigma.mp hp
      have hj := Nat.le_of_lt_succ (mem_range.mp hi)
      have hu : Nat.multinomial univ p.2 ≤ p.1.factorial := by
        unfold Nat.multinomial
        rw [(mem_piAntidiag.mp hf).1]
        exact Nat.div_le_self _ _
      exact lt_of_le_of_lt (Nat.mul_le_mul_left (c p.1) hu) (hc p.1 hj)
    rw [expand, (disjoint_windows I C E L hL low hsep).1]
    exact sum_sigma _ _ _

  have spaced_geometric {k r b L : ℕ} (hb : 1 < b) (hk : k < b) (_hL : 0 < L) :
      Spaced k L (fun i : Fin r => L * b ^ i.val) := by
    intro f g hf hg hne
    have small (u : Fin r → ℕ) (hu : (∑ i, u i) ≤ k) :
        ∀ a ∈ List.ofFn u, a < b := by
      rw [List.forall_mem_ofFn_iff]
      intro j
      have hj := single_le_sum (f := u) (fun _ _ => Nat.zero_le _) (mem_univ j)
      exact lt_of_le_of_lt (hj.trans hu) hk
    have different : Nat.ofDigits b (List.ofFn f) ≠ Nat.ofDigits b (List.ofFn g) := by
      intro h
      exact hne (List.ofFn_injective (Nat.ofDigits_inj_of_len_eq hb (by simp) (small f hf) (small g hg) h))
    have hj (w : Fin r → ℕ) : exponent (fun i : Fin r => L * b ^ i.val) w =
        L * Nat.ofDigits b (List.ofFn w) := by
      rw [digits_code, mul_sum]
      unfold exponent
      apply sum_congr rfl
      intro i _
      change L * b ^ i.val * w i = L * (w i * b ^ i.val)
      ac_rfl
    rw [hj, hj]
    rcases lt_or_gt_of_ne different with h | h
    · left
      simpa only [Nat.mul_succ] using Nat.mul_le_mul_left L h
    · right
      simpa only [Nat.mul_succ] using Nat.mul_le_mul_left L h

  /- Each Pascal column has a single coefficient list for all admissible
  spacings and all multiplicities, including the seed with zero slots. -/
  have column_list {a b k t : ℕ} (ha : k ≤ a+1) (hb : k.factorial ∣ b * 2^t) :
      ∃ p : ℕ → ℕ, weight (p 0) = weight (a.choose k) ∧
        weight (p k * k.factorial) = weight (b^k) ∧
        ∀ {r L : ℕ} (e : Fin r → ℕ), 0 < L → Spaced k L e → (a+b*k)^k < 2^L →
          weight ((a+b*bits e).choose k) = ∑ j ∈ range (k+1), layer r j (p j) := by
    obtain ⟨z,D,hD,hf⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.factorial_ne_zero k)
    have hd : 0 < D := by obtain ⟨j,hj⟩ := hD; omega
    have hfk : k.factorial = D * 2^z := hf.trans (mul_comm _ _)
    have hDb : D ∣ b := by
      have hdk : D ∣ k.factorial := ⟨_, hfk⟩
      have hcp : Nat.Coprime D (2^t) := hD.coprime_two_right.pow_right t
      exact hcp.dvd_mul_right.mp (hdk.trans hb)
    obtain ⟨p,hp,htop,he⟩ := choose_poly a b k D z ha hd hfk hDb
    refine ⟨p, by rw [hp, wt_shift], by rw [hfk, ← mul_assoc, htop, wt_shift], ?_⟩
    intro r L e hL hs hw
    have hval : (∑ j ∈ range (k+1), p j * k^j) < 2^L := by
      rw [← he k]
      calc
        _ ≤ (a+b*k).choose k * k.factorial := by
          apply Nat.mul_le_mul_left
          rw [hf]
          exact Nat.le_mul_of_pos_right _ hd
        _ = (a+b*k).descFactorial k := by
          rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
        _ < 2^L := (Nat.descFactorial_le_pow _ _).trans_lt hw
    have hc : ∀ j ≤ k, p j * j.factorial < 2 ^ L := by
      intro j hj
      have h := single_le_sum (f := fun i => p i * k^i) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr (Nat.lt_succ_of_le hj))
      have hj' := (Nat.factorial_le_pow j).trans (Nat.pow_le_pow_left hj j)
      exact ((Nat.mul_le_mul_left _ hj').trans h).trans_lt hval
    rw [← wt_shift z ((a+b*bits e).choose k), he, spectrum e p hL hs hc]

  /- The first K tests use only r mod the next power of two. The
  canonical realization uses at most 2K slots, independent of n. -/
  have compress {m a b K t L r : ℕ} (e : Fin r → ℕ)
      (hK : 0 < K) (ha : K ≤ a+1) (ha0 : 0 < a)
      (hb : K.factorial ∣ b * 2^t) (hm : K < 2^m)
      (hL : 0 < L) (hs : Spaced K L e) (hw : (a+b*K)^K < 2^L) :
      let w := Nat.log 2 ((a+b*K)^K) + 1
      ∀ k ≤ K, weight ((a+b*bits e).choose k) % 2 =
        weight ((a+b*bits (fun i : Fin (r%2^m) => w*(K+1)^i.val)).choose k) % 2 := by
    intro w k hk
    have hw' : (a+b*K)^K < 2^w := Nat.lt_pow_succ_log_self (by decide) _
    have hs'' : Spaced K w (fun i : Fin (r%2^m) => w*(K+1)^i.val) := by
      exact spaced_geometric (by omega) (Nat.lt_succ_self K) (Nat.succ_pos _)
    obtain ⟨p,_,_,hp⟩ := column_list (a:=a) (b:=b) (t:=t) (hk.trans ha)
      ((Nat.factorial_dvd_factorial hk).trans hb)
    rw [hp e hL (fun f g hf hg => hs f g (hf.trans hk) (hg.trans hk)) (weight_limit ha0 hk hw),
      hp _ (show 0 < w from Nat.succ_pos _)
        (fun f g hf hg => hs'' f g (hf.trans hk) (hg.trans hk)) (weight_limit ha0 hk hw'),
      sum_nat_mod, sum_nat_mod (range (k+1)) 2 (fun j => layer (r%2^m) j (p j))]
    congr 1
    apply sum_congr rfl
    intro j hj
    exact layer_compress ((Nat.le_of_lt_succ (mem_range.mp hj)).trans_lt (hk.trans_lt hm)) r _

  /- At a dyadic index, the lower bits of the multiplicity determine
  the old value and the bit at that index contributes one explicit weight. -/
  have dyadic_test {m a b K t L r : ℕ} (e : Fin r → ℕ) (ha : K ≤ a+1)
      (ha0 : 0 < a) (hb : K.factorial ∣ b * 2^t) (hL : 0 < L)
      (hs : Spaced K L e) (hw : (a+b*K)^K < 2^L) (hk : 2^m ≤ K) :
      weight ((a + b * bits e).choose (2^m)) % 2 =
        (test a b K (r % 2^m) (2^m) + r / 2^m * weight (b^(2^m))) % 2 := by
    let w := Nat.log 2 ((a+b*K)^K) + 1
    let u := fun i : Fin (r%2^m) => w*(K+1)^i.val
    have hu : Spaced K w u :=
      spaced_geometric (show 1 < K+1 by have := Nat.two_pow_pos m; omega)
        (Nat.lt_succ_self K) (Nat.succ_pos _)
    have hv : (a+b*K)^K < 2^w := Nat.lt_pow_succ_log_self (by decide) _
    obtain ⟨p,_,ht,he⟩ := column_list (a:=a) (b:=b) (t:=t) (hk.trans ha)
      ((Nat.factorial_dvd_factorial hk).trans hb)
    change _ = (weight ((a+b*bits u).choose (2^m)) % 2 + _) % 2
    rw [he e hL (fun f g h₁ h₂ => hs f g (h₁.trans hk) (h₂.trans hk)) (weight_limit ha0 hk hw),
      he u (show 0 < w from Nat.succ_pos _) (fun f g h₁ h₂ => hu f g (h₁.trans hk) (h₂.trans hk))
        (weight_limit ha0 hk hv)]
    have low : (∑ j ∈ range (2^m), layer r j (p j)) % 2 =
        (∑ j ∈ range (2^m), layer (r%2^m) j (p j)) % 2 := by
      rw [sum_nat_mod, sum_nat_mod (range (2^m)) 2 (fun j => layer (r%2^m) j (p j))]
      congr 1
      exact sum_congr rfl (fun j hj => layer_compress (mem_range.mp hj) r _)
    rw [sum_range_succ, sum_range_succ, Nat.add_mod, low, dyadic_layer, ht, ← Nat.add_mod,
        ← add_assoc, Nat.mod_add_mod]

  have read_prefix {a b K t L r : ℕ} (e : Fin r → ℕ) (ha : K ≤ a+1)
      (ha0 : 0 < a) (hb : K.factorial ∣ b * 2^t) (hL : 0 < L)
      (hs : Spaced K L e) (hw : (a+b*K)^K < 2^L)
      (k : ℕ) (h1 : 1 ≤ k) (hk : k ≤ K) :
      let h := 2 ^ Nat.log 2 k
      weight ((a + b * bits e).choose k) % 2 =
        if k = h then (test a b K (r % h) k + r / h * weight (b^h)) % 2
        else test a b K (r % (2*h)) k := by
    intro h
    by_cases he : k=h
    · rw [if_pos he, he]
      exact dyadic_test e ha ha0 hb hL hs hw (he.ge.trans hk)
    · rw [if_neg he]
      have hj : k < 2*h := by
        rw [mul_comm]
        exact (pow_succ 2 (Nat.log 2 k)) ▸ Nat.lt_pow_succ_log_self (by decide) _
      have hw' := weight_limit ha0 hk hw
      let w := Nat.log 2 ((a+b*K)^K) + 1
      let u := fun i : Fin (r%(2*h)) => w*(K+1)^i.val
      have hu : Spaced K w u :=
        spaced_geometric (by omega) (Nat.lt_succ_self K) (Nat.succ_pos _)
      have hv : (a+b*K)^K < 2^w := Nat.lt_pow_succ_log_self (by decide) _
      obtain ⟨p,_,_,hp⟩ := column_list (a:=a) (b:=b) (t:=t) (hk.trans ha)
        ((Nat.factorial_dvd_factorial hk).trans hb)
      change _ = weight ((a+b*bits u).choose k) % 2
      rw [hp e hL (fun f g hf hg => hs f g (hf.trans hk) (hg.trans hk)) hw',
        hp u (show 0 < w from Nat.succ_pos _) (fun f g hf hg => hu f g (hf.trans hk) (hg.trans hk))
          (weight_limit ha0 hk hv), sum_nat_mod,
        sum_nat_mod (range (k+1)) 2 (fun j => layer (r%(2*h)) j (p j))]
      congr 1
      apply sum_congr rfl
      intro j hj'
      have ht : j < 2*h := (Nat.le_of_lt_succ (mem_range.mp hj')).trans_lt hj
      have he' : 2*h = 2^(Nat.log 2 k+1) := (pow_succ' _ _).symm
      rw [he'] at ht ⊢
      exact layer_compress ht r _

  have lower_layers {m k r : ℕ} (hr : 0 < r) (hdiv : 2^m ∣ r)
      (hk : 0 < k) (hbound : k ≤ 2^m) (p : ℕ → ℕ) :
      (∑ j ∈ range k, layer r j (p j)) % 2 = weight (p 0) % 2 := by
    cases k with
    | zero => omega
    | succ k =>
      rw [sum_range_succ', layer_zero]
      have h : 2 ∣ ∑ j ∈ range k, layer r (j+1) (p (j+1)) := by
        apply dvd_sum
        intro j hj
        have hlt : j+1 < 2^m := by have := mem_range.mp hj; omega
        exact (even_of_moment (Nat.succ_pos j) hlt
          (hdiv.trans (weight_dvd r (j+1) (p (j+1)) hr))).two_dvd
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h, zero_add, Nat.mod_mod]

  have critical_column {r m a b k K t L : ℕ} (e : Fin r → ℕ) (ha : K ≤ a+1)
      (hb : K.factorial ∣ b * 2^t) (hdiv : 2^m ∣ r)
      (hL : 0 < L) (hs : Spaced K L e) (hw : (a+b*K)^K < 2^L)
      (ha0 : 0 < a) (hk : k = 2^m) (hl : k ≤ K) :
      weight ((a+b*bits e).choose k) % 2 =
        (weight (a.choose k) + (r/k) * weight (b^k)) % 2 := by
    subst k
    rw [dyadic_test e ha ha0 hb hL hs hw hl, Nat.mod_eq_zero_of_dvd hdiv]
    simp only [test,bits,Finset.univ_eq_empty,Finset.sum_empty,mul_zero,add_zero,
      Nat.mod_add_mod]

  /- In the next column all but the penultimate layer drop out.
  Its scaled coefficient differs from the preceding top one only by a bit shift. -/
  have next_change {r m b k D z L : ℕ} (e : Fin r → ℕ)
      (hd : 0 < D) (hf : (k+1).factorial = D * 2^z) (hb : D ∣ b)
      (hr : 0 < r) (hdiv : 2^m ∣ r) (hk : k = 2^m) (hm : 0 < m)
      (hL : 0 < L) (hs : Spaced (k+1) L e)
      (hw : (k+b*(k+1)).choose (k+1) * 2^z < 2^L) :
      weight ((k+b*bits e).choose (k+1)) % 2 =
        ((r/k) * weight (b^k)) % 2 := by
    obtain ⟨p,hp,htop,he⟩ := next_poly b k D z hd hf hb
    have hc : ∀ j ≤ k+1, p j * j.factorial < 2 ^ L := by
      intro j hj
      have h := single_le_sum (f := fun i => p i * (k+1)^i) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr (Nat.lt_succ_of_le hj))
      rw [he (k+1)] at hw
      have hj' := (Nat.factorial_le_pow j).trans (Nat.pow_le_pow_left hj j)
      exact lt_of_le_of_lt ((Nat.mul_le_mul_left _ hj').trans h) hw
    have hk0 : 0 < k := hk ▸ Nat.two_pow_pos _
    have hk2 : 2 ∣ k := by rw [hk]; exact dvd_pow (dvd_refl _) hm.ne'
    have hodd : (k+1) % 2 = 1 := by omega
    have last : layer r (k+1) (p (k+1)) % 2 = 0 := by
      have hr2 := hk2.trans (show k ∣ r by rw [hk]; exact hdiv)
      have hz := Nat.mod_eq_zero_of_dvd (hr2.trans (weight_dvd r (k+1) (p (k+1)) hr))
      rw [Nat.mul_mod, hodd, one_mul, Nat.mod_mod] at hz
      exact hz
    have hc' : layer r k (p k) % 2 = (r / k * weight (p k * k.factorial)) % 2 := by
      rw [hk]
      exact critical_layer hr hdiv _
    have hw' : weight (p k * k.factorial) = weight (b^k) := by
      have h := congrArg weight htop
      rw [mul_comm 2, show (2:ℕ) = 2^1 by rfl, wt_shift, pow_one] at h
      have hi : b^k * 2^z * k = b^k * 2^(z+m) := by rw [pow_add, ← mul_assoc, hk]
      rw [hi, wt_shift] at h
      exact h
    rw [← wt_shift z ((k+b*bits e).choose (k+1)), he, spectrum e p hL hs hc,
      sum_range_succ, Nat.add_mod, last, add_zero, Nat.mod_mod, sum_range_succ,
      Nat.add_mod, lower_layers hr hdiv hk0 hk.le p, hc', hp, hw']
    simp [weight]

  have adjacent {r m b k t L : ℕ} (e : Fin r → ℕ)
      (hb : (k+1).factorial ∣ b * 2^t)
      (hr : 0 < r) (hdiv : 2^m ∣ r) (hk : k = 2^m) (hm : 0 < m)
      (hL : 0 < L) (hs : Spaced (k+1) L e)
      (hw : (k+b*(k+1))^(k+1) < 2^L) :
      weight ((k+b*bits e).choose k) % 2 ≠ weight ((k+b*bits e).choose (k+1)) % 2 := by
    obtain ⟨z,D,hD,hf⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.factorial_ne_zero (k+1))
    have hd : 0 < D := by obtain ⟨j,hj⟩ := hD; omega
    have hfk : (k+1).factorial = D * 2^z := hf.trans (mul_comm _ _)
    have hDb : D ∣ b := by
      have hdk : D ∣ (k+1).factorial := ⟨_, hfk⟩
      have hcp : Nat.Coprime D (2^t) := hD.coprime_two_right.pow_right t
      exact hcp.dvd_mul_right.mp (hdk.trans hb)
    have hw' : (k+b*(k+1)).choose (k+1) * 2^z < 2^L := by
      calc
        _ ≤ (k+b*(k+1)).choose (k+1) * (k+1).factorial := by
          apply Nat.mul_le_mul_left
          rw [hf]
          exact Nat.le_mul_of_pos_right _ hd
        _ = (k+b*(k+1)).descFactorial (k+1) := by
          rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
        _ < 2^L := (Nat.descFactorial_le_pow _ _).trans_lt hw
    rw [critical_column (a:=k) e le_rfl hb hdiv hL hs hw (hk ▸ Nat.two_pow_pos _) hk (Nat.le_succ _),
      next_change e hd hfk hDb hr hdiv hk hm hL hs hw',
      Nat.choose_self, show weight 1 = 1 by rfl]
    omega

  intro a b K t L r e hK ha ha0 hb hr hL hs hw
  refine ⟨fun {m} hm => compress e hK ha ha0 hb hm hL hs hw,
    read_prefix e ha ha0 hb hL hs hw, ?_⟩
  intro m hm he hd hk
  subst K
  exact adjacent e hb hr (he ▸ hd) he hm hL hs hw

/- A genuine signed case. In column 2a+1 the numerator, centered
at the seed a, is odd as a polynomial in the displacement.
Pair successive signed terms before counting bits. -/
set_option maxHeartbeats 7500000 in
set_option maxRecDepth 4000 in
theorem central_pair :
    let weight (n : ℕ) := (Nat.digits 2 n).count 1
    ∀ {a b D z E L : ℕ}, 0 < D → D ∣ b → 0 < b →
      (2*a+1).factorial = D * 2^z →
      (a+1).factorial^2 * (2*b)^(2*a+1) < 2^(2*E) →
      0 < E → (2*a+4)*E ≤ L →
      2 * (2*a+1) ≤ a + b * (2^E * (2^L+1)) ∧
      weight ((a + b * (2^E * (2^L+1))).choose (2*a+1)) % 2 = 0 := by
  intro weight
  have wprops :
    (∀ (high k low : ℕ), low < 2 ^ k →
      weight (high * 2 ^ k + low) = weight high + weight low) ∧
    (∀ z t : ℕ, weight (t*2^z) = weight t) ∧
    (∀ {ι : Type} (I : Finset ι) (c e : ι → ℕ) (L : ℕ),
      0 < L → (∀ i ∈ I, c i < 2^L) →
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → e i + L ≤ e j ∨ e j + L ≤ e i) →
      weight (∑ i ∈ I, c i * 2 ^ e i) = ∑ i ∈ I, weight (c i) ∧
        ∀ M, (∀ i ∈ I, e i + L ≤ M) → (∑ i ∈ I, c i * 2 ^ e i) < 2 ^ M) := window_laws
  obtain ⟨weight_pack, wt_shift, disjoint_windows⟩ := wprops
  let coeff : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun j : ℕ => if j = 0 then 1 else 0)
    (fun a c j => (a+1)^2 * c j + if j = 0 then 0 else c (j-1))
  have coeff_base (j : ℕ) : coeff 0 j = if j = 0 then 1 else 0 := rfl
  have coeff_step (a j : ℕ) : coeff (a+1) j =
      (a+1)^2 * coeff a j + if j = 0 then 0 else coeff a (j-1) := rfl
  let alt (f : ℕ → ℤ) : ℕ → ℤ := Nat.rec (motive := fun _ => ℤ) (f 0) (fun i v => f (i+1) - v)
  have alt_base (f : ℕ → ℤ) : alt f 0 = f 0 := rfl
  have alt_step (f : ℕ → ℤ) (i : ℕ) : alt f (i+1) = f (i+1) - alt f i := rfl
  have coeff_zero (a j : ℕ) (h : a < j) : coeff a j = 0 := by
    induction a generalizing j with
    | zero => simp [coeff_base, Nat.ne_of_gt h]
    | succ a ih => simp [coeff_step, show j ≠ 0 by omega, ih j (by omega), ih (j-1) (by omega)]

  have coeff_pos (a j : ℕ) (h : j ≤ a) : 0 < coeff a j := by
    induction a generalizing j with
    | zero => simp [show j=0 by omega, coeff_base]
    | succ a ih =>
      rw [coeff_step]
      by_cases hj : j=0
      · exact Nat.add_pos_left (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos a)) (ih _ (by omega))) _
      · rw [if_neg hj]
        exact Nat.add_pos_right _ (ih (j-1) (by omega))

  have alt_add (f g : ℕ → ℤ) (a : ℕ) :
      alt (fun i => f i + g i) a = alt f a + alt g a := by
    induction a with
    | zero => rfl
    | succ n ih => simp only [alt_step, ih]; ring

  have alt_mul (z : ℤ) (f : ℕ → ℤ) (a : ℕ) :
      alt (fun i => z * f i) a = z * alt f a := by
    induction a with
    | zero => rfl
    | succ n ih => simp only [alt_step, ih, mul_sub]

  have alt_move (f : ℕ → ℤ) (a : ℕ) :
      alt (fun i => if i = 0 then 0 else f (i-1)) (a+1) = alt f a := by
    induction a with
    | zero => simp [alt_step, alt_base]
    | succ n ih => exact congrArg (fun x => f (n+1) - x) ih

  let term (a x i : ℕ) : ℤ := Nat.cast (R:=ℤ) (coeff a i) * Nat.cast (R:=ℤ) x^(2*i+1)

  have term_step (a x : ℕ) :
      alt (term (a+1) x) (a+1) = ((x:ℤ)^2 - (a+1:ℤ)^2) * alt (term a x) a := by
    let f := term a x
    have ht : term (a+1) x = fun i => (a+1:ℤ)^2 * f i +
        (if i = 0 then 0 else (x:ℤ)^2 * f (i-1)) := by
      funext i
      cases i with
      | zero => simp [term, f, coeff_step]; ring
      | succ i =>
        simp only [term, f, coeff_step, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel,
          Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one]
        rw [show 2*(i+1)+1 = 2 + (2*i+1) by omega, pow_add]
        ring
    have hz : f (a+1) = 0 := by simp [f, term, coeff_zero a (a+1) (by omega)]
    rw [ht, alt_add (fun i => (a+1:ℤ)^2 * f i)
      (fun i => if i = 0 then 0 else (x:ℤ)^2 * f (i-1)) (a+1),
      alt_mul ((a+1:ℤ)^2) f (a+1), alt_move (fun i => (x:ℤ)^2 * f i) a,
      alt_mul ((x:ℤ)^2) f a, show alt f (a+1) = f (a+1) - alt f a from rfl, hz]
    dsimp only [f]
    ring

  have central (a x : ℕ) (hx : a ≤ x) :
      alt (term a x) a = ((a+x).descFactorial (2*a+1) : ℤ) := by
    induction a with
    | zero => simp [alt_base, term, coeff_base]
    | succ a ih =>
      rw [term_step, ih (by omega)]
      rw [show 2*(a+1)+1 = 2*a+1+1+1 by omega, Nat.descFactorial_succ (a+1+x) (2*a+1+1),
        show a+1+x-(2*a+1+1) = x-(a+1) by omega,
        show a+1+x = a+x+1 by omega, Nat.succ_descFactorial_succ]
      rw [Nat.cast_mul, Nat.cast_sub hx]
      push_cast
      ring

  /- Divide each coefficient exactly by the odd part of the factorial. -/
  have scaled {a b D z : ℕ} (hd : 0 < D) (hb : ∀ i ≤ a, D ∣ coeff a i * b^(2*i+1)) (hb' : 0 < b)
      (hf : (2*a+1).factorial = D * 2^z) :
      ∃ p : ℕ → ℕ, (∀ i ≤ a, 0 < p i) ∧ (∀ i, p i * D = coeff a i * b^(2*i+1)) ∧
        ∀ x : ℕ, a ≤ b*x →
          alt (fun i => (p i:ℤ) * (x:ℤ)^(2*i+1)) a =
            (((a+b*x).choose (2*a+1) * 2^z : ℕ):ℤ) := by
    let p (i : ℕ) := coeff a i * b^(2*i+1) / D
    have hp (i : ℕ) : p i * D = coeff a i * b^(2*i+1) :=
      Nat.div_mul_cancel (by
        by_cases hi : i ≤ a
        · exact hb i hi
        · rw [coeff_zero a i (by omega), zero_mul]
          exact dvd_zero _)
    refine ⟨p, ?_, hp, ?_⟩
    · intro i hi
      have hi' := Nat.mul_pos (coeff_pos a i hi) (Nat.pow_pos hb' : 0 < b^(2*i+1))
      rw [← hp] at hi'
      exact Nat.pos_of_mul_pos_right hi'
    intro x hx
    have he : term a (b*x) = fun i => (D:ℤ) * ((p i:ℤ) * (x:ℤ)^(2*i+1)) := by
      funext i
      unfold term
      rw [Nat.cast_mul, mul_pow, ← mul_assoc, ← Nat.cast_pow, ← Nat.cast_mul, ← hp]
      push_cast
      ac_rfl
    have h := central a (b*x) hx
    rw [he, alt_mul (D:ℤ) (fun i => (p i:ℤ)*(x:ℤ)^(2*i+1)) a, Nat.descFactorial_eq_factorial_mul_choose, hf] at h
    apply mul_left_cancel₀ (show (D:ℤ) ≠ 0 by omega)
    rw [h]
    push_cast
    ac_rfl

  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/96964a4129bebf34072e63422f1798be5b036f9e/reductions/OeisA249609.conjecture.R1.H2.R1.H1.R1.lean#L362-L381 (via LTS Wiki)
  have half (x : ℕ) : weight x = weight (x/2) + x%2 := by
    have h := weight_pack (x/2) 1 (x%2) (by omega)
    rw [pow_one, Nat.div_add_mod'] at h
    rcases (show x%2 = 0 ∨ x%2 = 1 by omega) with h₀|h₁
    · rw [h₀] at h ⊢
      exact h
    · rw [h₁] at h ⊢
      exact h

  have complement (a u v : ℕ) (h : u+v+1 = 2^a) : weight u + weight v = a := by
    induction a generalizing u v with
    | zero =>
      have hu : u = 0 := by omega
      have hv : v = 0 := by omega
      simp [hu,hv,weight]
    | succ a ih =>
      rw [pow_succ] at h
      have hi := ih (u/2) (v/2) (by omega)
      rw [half u,half v]
      omega

  have weight_sub {x y w : ℕ} (hx : 0 < x) (hy : 0 < y) (hle : y ≤ 2^w) :
      weight (x * 2^w - y) + weight (y-1) = weight (x-1) + w := by
    have h := complement w (2^w-y) (y-1) (by omega)
    have hx' : (x-1) * 2^w + 2^w = x * 2^w := by
      rw [← Nat.succ_mul, show (x-1).succ = x by omega]
    rw [show x * 2^w - y = (x-1)*2^w + (2^w-y) by omega, weight_pack _ _ _ (by omega)]
    omega

  have pred_odd (c b : ℕ) (hc : 0 < c) (hb : Odd b) :
      weight (c*b-1) + weight c = weight (c-1) + weight (c*b) := by
    induction c using Nat.strong_induction_on with
    | h c ih =>
      obtain ⟨v,hv⟩ := hb
      rcases Nat.even_or_odd c with he | ho
      · obtain ⟨u,hu⟩ := he
        have hu0 : 0 < u := by omega
        have h := ih u (by omega) hu0
        have hu1 : c*b = u*b+u*b := by rw [hu, add_mul]
        have hu2 : 0 < u*b := Nat.mul_pos hu0 (by omega)
        rw [half (c*b-1),half c,half (c-1),half (c*b)]
        rw [show (c*b-1)/2 = u*b-1 by omega, show (c-1)/2 = u-1 by omega,
            show c/2 = u by omega,show c*b/2 = u*b by omega]
        omega
      · obtain ⟨u,hu⟩ := ho
        have hcb : c*b = 2*(2*u*v+v+u)+1 := by rw [hu,hv]; ring
        rw [half (c*b-1),half c,half (c-1),half (c*b)]
        rw [show (c*b-1)/2 = c*b/2 by omega, show (c-1)/2 = c/2 by omega]
        omega

  have paired_parity (t : ℕ) (h : Odd t) (F : ℕ → ℕ) :
      (∑ j ∈ range (t+1), F (t.choose j)) % 2 = 0 := by
    obtain ⟨s, rfl⟩ := h
    let f := fun j => F ((2*s+1).choose j)
    have hr : (∑ j ∈ range (s+1), f (s+1+j)) = ∑ j ∈ range (s+1), f j := by
      rw [← sum_range_reflect f (s+1)]
      apply sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      exact congrArg F (Nat.choose_symm_of_eq_add (by omega))
    change (∑ j ∈ range (2*s+1+1), f j) % 2 = 0
    rw [show 2*s+1+1 = s+1+(s+1) by omega, sum_range_add, hr]
    omega

  have paired_sub {u v t E : ℕ} (hu : 0 < u) (hv : 0 < v) (ht : Odd t)
      (huB : ∀ j ≤ t, u * t.choose j < 2^(2*E)) :
      (∑ j ∈ range (t+2+1),
        weight (v * (t+2).choose j * 2^(2*E) - u * t.choose j)) % 2 = 0 := by
    let F := fun j => weight (v * (t+2).choose j * 2^(2*E) - u * t.choose j)
    have hs : (∑ j ∈ range (t+1), F j) +
        (∑ j ∈ range (t+1), weight (u*t.choose j-1)) =
        (∑ j ∈ range (t+1), weight (v*(t+2).choose j-1)) + (t+1)*(2*E) := by
      have hc : (t+1)*(2*E) = ∑ _ ∈ range (t+1), 2*E := by simp
      rw [hc, ← sum_add_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro j hj
      have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
      exact weight_sub (Nat.mul_pos hv (Nat.choose_pos (by omega)))
        (Nat.mul_pos hu (Nat.choose_pos hj')) (huB j hj').le
    have ha := paired_parity t ht (fun x => weight (u*x-1))
    have ht' : Odd (t+2) := by obtain ⟨a,h⟩ := ht; exact ⟨a+1, by omega⟩
    have hb := paired_parity (t+2) ht' (fun x => weight (v*x-1))
    have he := pred_odd v (t+2) hv ht'
    have sh (x : ℕ) : weight (x*2^(2*E)) = weight x := by
      simpa [weight] using weight_pack x (2*E) 0 (Nat.two_pow_pos _)
    have last1 : F (t+1) = weight (v*(t+2)) := by
      simp only [F, Nat.choose_succ_self_right, Nat.choose_succ_self, mul_zero, Nat.sub_zero, sh]
    have last2 : F (t+2) = weight v := by
      simp only [F, Nat.choose_self, mul_one, Nat.choose_eq_zero_of_lt
          (show t < t+2 by omega), mul_zero, Nat.sub_zero, sh]
    have last : (t+2).choose (t+1) = t+2 := Nat.choose_succ_self_right _
    change (∑ j ∈ range (t+2+1), F j) % 2 = 0
    rw [sum_range_succ, sum_range_succ, last1, last2]
    rw [sum_range_succ, sum_range_succ, last, Nat.choose_self, mul_one] at hb
    rw [show (t+1)*(2*E) = 2*((t+1)*E) by ring] at hs
    omega

  let upper (p : ℕ → ℕ) (i j : ℕ) := p i * (2*i+1).choose j
  let lower (p : ℕ → ℕ) (i j : ℕ) := if i=0 then 0 else upper p (i-1) j
  let cell (p : ℕ → ℕ) (E i j : ℕ) := upper p i j * 2^(2*E) - lower p i j

  let fits (p : ℕ → ℕ) (a E : ℕ) := ∀ i ≤ a, ∀ j, upper p i j < 2^(2*E)

  have cell_zero {p : ℕ → ℕ} {i j E : ℕ} (hj : 2*i+1 < j) : cell p E i j = 0 := by
    unfold cell upper
    simp [Nat.choose_eq_zero_of_lt hj]

  have cell_long (p : ℕ → ℕ) (E i : ℕ) (hi : 0 < p i)
      (hprev : 0 < i → 0 < p (i-1))
      (hb : 0 < i → ∀ j, upper p (i-1) j < 2^(2*E)) :
      (∑ j ∈ range (2*i+1+1), weight (cell p E i j)) % 2 = 0 := by
    cases i with
    | zero =>
      have h := paired_parity 1 (by decide) (fun x => weight (p 0 * x * 2^(2*E)))
      simpa [cell, lower, upper] using h
    | succ i =>
      have hv : 0 < p i := by simpa using hprev (Nat.succ_pos i)
      have hu (j) (_ : j ≤ 2*i+1) : p i * (2*i+1).choose j < 2^(2*E) := by
        simpa only [upper,Nat.add_sub_cancel] using hb (Nat.succ_pos i) j
      have h := paired_sub hv hi (show Odd (2*i+1) from ⟨i,rfl⟩) hu
      simpa only [cell,upper,lower,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,
        show 2*(i+1)+1=2*i+1+2 by omega] using h

  have cell_row {p : ℕ → ℕ} {a E i : ℕ} (hi : i ≤ a)
      (hp : ∀ u ≤ a, 0 < p u) (hw : fits p a E) :
      (∑ j ∈ range (2*a+1+1), weight (cell p E i j)) % 2 = 0 := by
    have hs : range (2*i+1+1) ⊆ range (2*a+1+1) := range_mono (by omega)
    have h := sum_subset (f := fun j => weight (cell p E i j)) hs (by
      intro j _ hj
      have hj' : 2*i+1 < j := by simp only [mem_range] at hj; omega
      rw [cell_zero hj']
      rfl)
    rw [← h]
    exact cell_long p E i (hp i hi) (fun _ => hp _ (by omega))
      (fun _ => hw _ (by omega))

  have cell_bound {p : ℕ → ℕ} {a E i : ℕ} (hi : i ≤ a) (hw : fits p a E) (j : ℕ) :
      cell p E i j < 2^(4*E) := by
    unfold cell
    rw [show 4*E=2*E+2*E by omega, pow_add]
    exact (Nat.sub_le _ _).trans_lt (Nat.mul_lt_mul_of_pos_right (hw i hi j) (Nat.two_pow_pos _))

  let active (a : ℕ) := (range (a+1)).filter (fun i => i%2 = a%2)

  have active_mem {a i : ℕ} : i ∈ active a ↔ i ≤ a ∧ i%2 = a%2 := by
    simp [active]

  have active_succ (a : ℕ) : active (a+2) = insert (a+2) (active a) := by
    ext i
    rw [mem_insert, active_mem, active_mem]
    omega

  have pack_alt (f : ℕ → ℤ) (a : ℕ) :
      (∑ i ∈ active a, (f i - if i=0 then 0 else f (i-1))) = alt f a := by
    induction a using Nat.strong_induction_on with
    | h a ih =>
      match a with
      | 0 =>
        have h0 : active 0 = {0} := by ext i; rw [active_mem, mem_singleton]; omega
        simp [h0, alt_base]
      | 1 =>
        have h1 : active 1 = {1} := by ext i; rw [active_mem, mem_singleton]; omega
        simp [h1, alt_step, alt_base]
      | a+2 =>
        have h2 : a+2 ∉ active a := by rw [active_mem]; omega
        rw [active_succ, sum_insert h2, ih a (by omega)]
        rw [show alt f (a+2) = f (a+2) - (f (a+1) - alt f a) from rfl,
            if_neg (by omega), show a+2-1=a+1 by omega]
        ring

  let place (E L : ℕ) (u : ℕ × ℕ) := (2*E)*u.1 + L*u.2

  have apart {a E L : ℕ} (hL : (2*a+4)*E ≤ L)
      (u : ℕ × ℕ) (hu : u.1 ∈ active a) (v : ℕ × ℕ) (hv : v.1 ∈ active a)
      (h : u ≠ v) :
      place E L u + 4*E ≤ place E L v ∨ place E L v + 4*E ≤ place E L u := by
    have ha := active_mem.mp hu
    have hb := active_mem.mp hv
    unfold place
    have hgap {x y : ℕ} (hxy : x < y) : L + L*x ≤ L*y := by
      rw [add_comm, ← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ hxy
    have hlim {x : ℕ} (hx : x ≤ a) : 2*E*x + 4*E ≤ L := by
      calc
        _ = (2*x+4)*E := by ring
        _ ≤ (2*a+4)*E := Nat.mul_le_mul_right _ (by omega)
        _ ≤ L := hL
    rcases lt_trichotomy u.2 v.2 with hlt|heq|hgt
    · have := hgap hlt
      have := hlim ha.1
      omega
    · have hn : u.1 ≠ v.1 := fun h' => h (Prod.ext h' heq)
      rw [heq]
      have hfar {x y : ℕ} (hxy : x+2 ≤ y) : 2*E*x + 4*E ≤ 2*E*y := by
        have hn := Nat.mul_le_mul_left (2*E) hxy
        rw [Nat.mul_add] at hn
        omega
      rcases lt_or_gt_of_ne hn with h'|h'
      · have := hfar (show u.1 + 2 ≤ v.1 by omega)
        omega
      · have := hfar (show v.1 + 2 ≤ u.1 by omega)
        omega
    · have := hgap hgt
      have := hlim hb.1
      omega

  let shift (E L : ℕ) : ℕ := 2^E * (2^L+1)

  have lower_le {p : ℕ → ℕ} {a E i : ℕ} (hi : i ≤ a)
      (hp : ∀ u ≤ a, 0 < p u) (hw : fits p a E) (j : ℕ) :
      lower p i j ≤ upper p i j * 2^(2*E) := by
    by_cases hz : i=0
    · simp [lower,hz]
    unfold lower
    rw [if_neg hz]
    by_cases hj : j ≤ 2*i+1
    · have hn : 0 < upper p i j := Nat.mul_pos (hp i hi) (Nat.choose_pos hj)
      exact (hw (i-1) (by omega) j).le.trans (Nat.le_mul_of_pos_left _ hn)
    · simp [upper, Nat.choose_eq_zero_of_lt (show 2*(i-1)+1 < j by omega)]

  have upper_eval {a i : ℕ} (p : ℕ → ℕ) (L : ℕ) (hi : i ≤ a) :
      (∑ j ∈ range (2*a+1+1), upper p i j * 2^(L*j)) =
        p i * (2^L+1)^(2*i+1) := by
    have hs : range (2*i+1+1) ⊆ range (2*a+1+1) := range_mono (by omega)
    rw [← sum_subset (f := fun j => upper p i j * 2^(L*j)) hs (by
      intro j _ hj
      have hj' : 2*i+1 < j := by simp only [mem_range] at hj; omega
      simp [upper,Nat.choose_eq_zero_of_lt hj']), add_pow, mul_sum]
    apply sum_congr rfl
    intro j _
    simp only [upper, one_pow, mul_one, pow_mul]
    ac_rfl

  have scaled_top (p : ℕ → ℕ) (i E L : ℕ) :
      p i * (2^L+1)^(2*i+1) * 2^(2*E) * 2^(2*E*i) =
        2^E * (p i * shift E L ^ (2*i+1)) := by
    unfold shift
    rw [mul_pow, ← pow_mul]
    have hz : 2^(2*E) * 2^(2*E*i) = (2:ℕ)^E * 2^(E*(2*i+1)) := by
      rw [← pow_add, ← pow_add, show 2*E+2*E*i = E+E*(2*i+1) by ring]
    rw [mul_assoc (p i * _), hz]
    ac_rfl

  have scaled_lower {a i : ℕ} (p : ℕ → ℕ) (E L : ℕ) (hi : i ≤ a) :
      (∑ j ∈ range (2*a+1+1), lower p i j * 2^(L*j)) * 2^(2*E*i) =
        if i=0 then 0 else 2^E * (p (i-1) * shift E L ^ (2*(i-1)+1)) := by
    cases i with
    | zero => simp [lower]
    | succ i =>
      simp only [lower, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      rw [upper_eval p L (show i ≤ a by omega), ← scaled_top, Nat.mul_succ, pow_add 2 (2*E*i) (2*E)]
      ac_rfl

  have row_eval {p : ℕ → ℕ} {a E i : ℕ} (L : ℕ) (hi : i ≤ a)
      (hp : ∀ u ≤ a, 0 < p u) (hw : fits p a E) :
      (∑ j ∈ range (2*a+1+1), cell p E i j * 2 ^ place E L (i,j)) +
        (if i=0 then 0 else 2^E * (p (i-1) * shift E L ^ (2*(i-1)+1))) =
          2^E * (p i * shift E L ^ (2*i+1)) := by
    rw [← scaled_lower p E L hi, ← scaled_top,
      ← upper_eval p L hi, sum_mul, sum_mul, sum_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    simp only [place, pow_add]
    have h : cell p E i j + lower p i j = upper p i j * 2^(2*E) :=
      Nat.sub_add_cancel (lower_le hi hp hw j)
    calc
      _ = (cell p E i j + lower p i j) * (2^(2*E*i) * 2^(L*j)) := by
        rw [add_mul]
        ring
      _ = _ := by rw [h]; ac_rfl

  let grid (a : ℕ) := (active a) ×ˢ range (2*a+1+1)
  let packed (p : ℕ → ℕ) (a E L : ℕ) :=
    ∑ u ∈ grid a, cell p E u.1 u.2 * 2 ^ place E L u

  have packed_even {p : ℕ → ℕ} {a E L : ℕ}
      (hp : ∀ i ≤ a, 0 < p i) (hw : fits p a E) (hE : 0 < E)
      (hL : (2*a+4)*E ≤ L) : weight (packed p a E L) % 2 = 0 := by
    have hmem {u : ℕ × ℕ} (h : u ∈ grid a) : u.1 ∈ active a := (mem_product.mp h).1
    have hs := disjoint_windows (grid a) (fun u => cell p E u.1 u.2)
      (place E L) (4*E) (by omega)
      (fun _ hu => cell_bound (active_mem.mp (hmem hu)).1 hw _)
      (fun u hu v hv => apart hL u (hmem hu) v (hmem hv))
    unfold packed
    rw [hs.1]
    unfold grid
    rw [sum_product]
    apply Nat.mod_eq_zero_of_dvd
    apply dvd_sum
    intro i hi
    exact Nat.dvd_of_mod_eq_zero (cell_row (active_mem.mp hi).1 hp hw)

  have packed_eval {p : ℕ → ℕ} {a E : ℕ} (L : ℕ)
      (hp : ∀ i ≤ a, 0 < p i) (hw : fits p a E) :
      (packed p a E L : ℤ) = (2:ℤ)^E *
        alt (fun i => (p i:ℤ) * (shift E L:ℤ)^(2*i+1)) a := by
    let f (i : ℕ) := 2^E * (p i * shift E L ^ (2*i+1))
    have he : (fun i => (f i:ℤ)) =
        fun i => (2:ℤ)^E * ((p i:ℤ) * (shift E L:ℤ)^(2*i+1)) := by
      funext i
      simp [f]
    rw [← alt_mul ((2:ℤ)^E) (fun i => (p i:ℤ) * (shift E L:ℤ)^(2*i+1)) a,
      ← he, ← pack_alt (fun i => (f i:ℤ)) a]
    unfold packed grid
    rw [sum_product, Nat.cast_sum]
    apply sum_congr rfl
    intro i hi
    have h := row_eval L (active_mem.mp hi).1 hp hw
    apply eq_sub_of_add_eq
    rw [← Nat.cast_zero (R:=ℤ), ← Nat.cast_ite, ← Nat.cast_add]
    exact congrArg (fun x : ℕ => (x:ℤ)) h

  have odd_polynomial {p : ℕ → ℕ} {a E L F : ℕ}
      (hp : ∀ i ≤ a, 0 < p i) (hw : fits p a E) (hE : 0 < E)
      (hL : (2*a+4)*E ≤ L)
      (he : alt (fun i => (p i:ℤ) * (shift E L:ℤ)^(2*i+1)) a = (F:ℤ)) :
      weight F % 2 = 0 := by
    have hz := packed_eval L hp hw
    rw [he] at hz
    have hv : packed p a E L = F * 2^E := by
      rw [mul_comm]
      exact_mod_cast hz
    have h := packed_even hp hw hE hL
    have hs : weight (F*2^E) = weight F := by
      simpa [weight] using weight_pack F E 0 (Nat.two_pow_pos _)
    rwa [hv, hs] at h

  have center_column {a b D z E L : ℕ} (hd : 0 < D) (hb : ∀ i ≤ a, D ∣ coeff a i * b^(2*i+1)) (hb' : 0 < b)
      (hf : (2*a+1).factorial = D * 2^z)
      (hx : a ≤ b * shift E L)
      (hw : ∀ i ≤ a, ∀ j, coeff a i * b^(2*i+1) / D * (2*i+1).choose j < 2^(2*E))
      (hE : 0 < E) (hL : (2*a+4)*E ≤ L) :
      weight ((a+b*shift E L).choose (2*a+1)) % 2 = 0 := by
    obtain ⟨p,hp,hpc,hval⟩ := scaled hd hb hb' hf
    have hwp : fits p a E := by
      intro i hi j
      have hc : coeff a i * b^(2*i+1) / D = p i := by
        rw [← hpc, Nat.mul_div_cancel _ hd]
      have h := hw i hi j
      rw [hc] at h
      exact h
    have h := odd_polynomial hp hwp hE hL (hval _ hx)
    have hs (x : ℕ) : weight (x*2^z) = weight x := by
      simpa [weight] using weight_pack x z 0 (Nat.two_pow_pos _)
    rwa [hs] at h

  have shift_large {a E L : ℕ} (hE : 0 < E) (hL : (2*a+4)*E ≤ L) :
      2 * (2*a+1) ≤ shift E L := by
    have hl := (Nat.le_mul_of_pos_right (2*a+4) hE).trans hL
    have hp : L < 2^L := Nat.lt_two_pow_self
    have htwo : 2 ≤ 2^E := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 1 ≤ E from hE)
    have hprod := Nat.mul_le_mul_right (2^L+1) htwo
    unfold shift
    omega

  have center_bound {a b D z E L : ℕ} (hd : 0 < D)
      (hb : ∀ i ≤ a, D ∣ coeff a i * b^(2*i+1)) (hb' : 0 < b)
      (hf : (2*a+1).factorial = D * 2^z)
      (hw : ∀ i ≤ a, coeff a i * b^(2*i+1) / D * 2^(2*i+1) < 2^(2*E))
      (hE : 0 < E) (hL : (2*a+4)*E ≤ L) :
      2 * (2*a+1) ≤ a+b*shift E L ∧
      weight ((a+b*shift E L).choose (2*a+1)) % 2 = 0 := by
    have hx := (shift_large hE hL).trans (Nat.le_mul_of_pos_left _ hb')
    refine ⟨by omega, center_column hd hb hb' hf (by omega) ?_ hE hL⟩
    intro i hi j
    exact (Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ j)).trans_lt (hw _ hi)

  have coeff_le (a i : ℕ) : coeff a i ≤ (a+1).factorial^2 := by
    induction a generalizing i with
    | zero =>
      rw [coeff_base]
      split <;> decide
    | succ a ih =>
      rw [coeff_step]
      have hx : (if i = 0 then 0 else coeff a (i-1)) ≤ (a+1).factorial^2 := by
        split
        · exact Nat.zero_le _
        · exact ih _
      calc
        _ ≤ (a+1)^2 * (a+1).factorial^2 + (a+1).factorial^2 :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (ih i)) hx
        _ = ((a+1)^2+1) * (a+1).factorial^2 := by ring
        _ ≤ (a+1+1)^2 * (a+1).factorial^2 := by
          apply Nat.mul_le_mul_right
          rw [show (a+1+1)^2 = (a+1)^2+1+2*(a+1) by ring]
          omega
        _ = (a+1+1).factorial^2 := by
          rw [Nat.factorial_succ (a+1), mul_pow]
  intro a b D z E L hd hb hb' hf hw hE hL
  refine center_bound hd (fun i _ => dvd_mul_of_dvd_right (dvd_pow hb (by omega)) _)
    hb' hf ?_ hE hL
  intro i hi
  calc
    _ ≤ coeff a i * b^(2*i+1) * 2^(2*i+1) :=
      Nat.mul_le_mul_right _ (Nat.div_le_self _ _)
    _ = coeff a i * (2*b)^(2*i+1) := by rw [mul_pow]; ac_rfl
    _ ≤ (a+1).factorial^2 * (2*b)^(2*a+1) :=
      Nat.mul_le_mul (coeff_le a i) (Nat.pow_le_pow_right (by omega) (by omega))
    _ < _ := hw

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
/-- Use induction on the row. A surviving lift whose multiplicity vanishes
at the current precision must come from a seed beyond twice the cutoff. -/
theorem all_rows (h₁ : H1) (h₂ : H2) :
    let w (x : ℕ) := (Nat.digits 2 x).count 1
    ∀ n : ℕ, 9 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n/2 ∧ w (n.choose k) % 2 = 0 := by
  classical
  intro w n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hsmall : n ≤ 17
    · unfold w
      interval_cases n
      · exact ⟨1, by decide, by decide, by decide⟩
      · exact ⟨1, by decide, by decide, by decide⟩
      · exact ⟨3, by decide, by decide, by decide⟩
      · exact ⟨1, by decide, by decide, by decide⟩
      · exact ⟨2, by decide, by decide, by decide⟩
      · exact ⟨7, by decide, by decide, by decide⟩
      · exact ⟨1, by decide, by decide, by decide⟩
      · exact ⟨2, by decide, by decide, by decide⟩
      · exact ⟨1, by decide, by decide, by decide⟩
    have hn18 : 18 ≤ n := by omega
    by_contra no
    have bad (k : ℕ) (hk : 1 ≤ k) (hl : k < n) : w (n.choose k) % 2 = 1 := by
      have hc : w (n.choose k) % 2 ≠ 0 := by
        intro he
        by_cases hp : k ≤ n/2
        · exact no ⟨k,hk,hp,he⟩
        exact no ⟨n-k,by omega,by omega,by rw [Nat.choose_symm hl.le,he]⟩
      omega
    have reject : ∀ a b r : ℕ, ∀ e : Fin r → ℕ, 8 ≤ a → 3 ≤ b → 0 < r →
        (∃ t : ℕ, (9 : ℕ).factorial ∣ b * 2^t) →
        (∃ L : ℕ, 0 < L ∧ (a+b*9)^9 < 2^L ∧
          ∀ f g : Fin r → ℕ, (∑ i, f i) ≤ 9 → (∑ i, g i) ≤ 9 → f ≠ g →
            (∑ i, e i * f i) + L ≤ (∑ i, e i * g i) ∨
            (∑ i, e i * g i) + L ≤ (∑ i, e i * f i)) →
        n ≠ a + b * ∑ i, 2^e i := by
      intro a b r e ha hb hr hfac hsep he
      let valid (j : ℕ) :=
        (∃ t : ℕ, j.factorial ∣ b * 2^t) ∧
        (∃ L : ℕ, 0 < L ∧ (a+b*j)^j < 2^L ∧
          ∀ f g : Fin r → ℕ, (∑ i, f i) ≤ j → (∑ i, g i) ≤ j → f ≠ g →
            (∑ i, e i * f i) + L ≤ (∑ i, e i * g i) ∨
            (∑ i, e i * g i) + L ≤ (∑ i, e i * f i))
      have h9 : valid 9 := ⟨hfac,hsep⟩
      have ha9 : 9 ≤ a+1 := by omega
      let K := Nat.findGreatest valid (a+1)
      have hK : K ≤ a+1 := Nat.findGreatest_le _
      have h9K : 9 ≤ K := Nat.le_findGreatest ha9 h9
      have hk : valid K := Nat.findGreatest_spec ha9 h9
      have hmax : ∀ j, K < j → j ≤ a+1 → ¬ valid j :=
        fun _ h₃ h₄ => Nat.findGreatest_is_greatest h₃ h₄
      obtain ⟨⟨t,ht⟩,L,hL,hw,hs⟩ := (show valid K from hk)
      have hpos : 1 ≤ ∑ i, 2^e i :=
        (Nat.two_pow_pos (e ⟨0,hr⟩)).trans_le (single_le_sum (f:=fun i => 2^e i)
          (fun _ _ => Nat.zero_le _) (mem_univ (⟨0,hr⟩ : Fin r)))
      have big : a+3 ≤ n := by
        rw [he]
        exact Nat.add_le_add_left (by simpa using Nat.mul_le_mul hb hpos) a
      have hbad (j : ℕ) (h1 : 1 ≤ j) (hj : j ≤ K) :
          w ((a + b * ∑ i, 2^e i).choose j) % 2 = 1 := by
        rw [← he]
        exact bad j h1 (by omega)
      obtain ⟨period,decoded,adjacent⟩ := separated_columns (a:=a) (b:=b) (K:=K)
        (t:=t) (L:=L) e (by omega) hK (by omega) ht hr hL hs hw
      have large : 2^(Nat.log 2 K + 1) ∣ r → 2*K+1 < a := by
        intro hd
        have seed (j : ℕ) (h1 : 1 ≤ j) (hj : j ≤ K) : w (a.choose j)%2 = 1 := by
          have hp := period (m:=Nat.log 2 K + 1)
            (Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) K) j hj
          rw [Nat.mod_eq_zero_of_dvd hd] at hp
          have hx := hp.symm.trans (hbad j h1 hj)
          simpa [w] using hx
        by_contra! hh
        by_cases ht8 : a = 8
        · have hh' := seed 9 (by decide) h9K
          rw [ht8] at hh'
          exact (by decide : (Nat.digits 2 ((8:ℕ).choose 9)).count 1 % 2 ≠ 1) hh'
        obtain ⟨j,hj,hja,hev⟩ := ih a (by omega) (by omega)
        have ho := seed j hj (by omega)
        omega
      have edge : ∀ m : ℕ, a = 2^m → a ∣ r → K ≤ a := by
        intro m hm hd
        by_contra! hlt
        have hx : 0 < m := by
          by_contra! h0
          rw [show m=0 by omega,pow_zero] at hm
          omega
        exact adjacent m hx hm hd (by omega)
          ((hbad a (by omega) (by omega)).trans (hbad (a+1) (by omega) (by omega)).symm)
      obtain ⟨j,hj,hjn,hev⟩ := h₂ a b r e K ha hb hr h9K hK hk hmax large edge
        (fun k h1 hle => (decoded k h1 hle).symm.trans (hbad k h1 hle))
      apply no
      rw [he]
      exact ⟨j,by omega,hjn,hev⟩
    have signed : ∀ a b D z E L : ℕ, 4 ≤ a → 0 < b → 0 < D → D ∣ b →
        (2*a+1).factorial = D * 2^z →
        (a+1).factorial^2 * (2*b)^(2*a+1) < 2^(2*E) →
        0 < E → (2*a+4)*E ≤ L → n ≠ a + b * (2^E * (2^L+1)) := by
      intro a b D z E L ha hb hd hdv hf hw hE hL he
      obtain ⟨hbig,hwt⟩ := central_pair hd hdv hb hf hw hE hL
      apply no
      rw [he]
      exact ⟨2*a+1,by omega,by omega,hwt⟩
    obtain ⟨j,hj,hjn,hev⟩ := h₁ n hn18 (fun k h1 hle => bad k h1 (by omega)) reject signed
    exact no ⟨j,by omega,hjn,hev⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/96964a4129bebf34072e63422f1798be5b036f9e/proofs/OeisA249609.conjecture.R2.H1.lean (via LTS Wiki)
-- Reprove the sibling identity using the doubled coefficient. This avoids
-- importing a proof or assuming any other step of the reduction tree.
theorem second_column (e d : ℕ) (hd : 0 < d) (h₁ : 2*d-1 < 2^e) (h₂ : d*(d-1) < 2^e) :
    let w (x : ℕ) := (Nat.digits 2 x).count 1
    w ((2^e+d).choose 2) = 2 + w (d-1) + w (d.choose 2) := by
  intro w
  have pack : ∀ high k low : ℕ, low < 2^k →
      w (high*2^k+low) = w high + w low := window_laws.1
  have shift : ∀ z t : ℕ, w (t*2^z) = w t := window_laws.2.1
  have twice (x : ℕ) : x.choose 2 * 2^1 = x*(x-1) := by
    calc
      _ = (2:ℕ).factorial * x.choose 2 := by rw [mul_comm]; rfl
      _ = x.descFactorial 2 := (Nat.descFactorial_eq_factorial_mul_choose x 2).symm
      _ = _ := by rw [Nat.descFactorial_succ, Nat.descFactorial_one, mul_comm]
  have split : (2^e+d)*(2^e+d-1) = (1*2^e+(2*d-1))*2^e + d*(d-1) := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    rw [show 2^e+u.succ-1 = 2^e+u by omega, show 2*u.succ-1=2*u+1 by omega,
      Nat.succ_sub_one, Nat.succ_eq_add_one]
    ring
  rw [← shift 1 ((2^e+d).choose 2), twice, split, pack _ _ _ h₂, pack _ _ _ h₁,
    show 2*d-1 = (d-1)*2^1+1 by omega, pack _ 1 1 (by decide), ← twice d, shift,
    show w 1 = 1 by rfl]
  omega

theorem main : H1 → H2 → OMA.R_OeisA249609_conjecture_R2.H2 := by
  intro h₁ h₂ e d hd hn he hsecond hrest
  let w (x : ℕ) := (Nat.digits 2 x).count 1
  have pack : ∀ high k low : ℕ, low < 2^k →
      w (high*2^k+low) = w high + w low := window_laws.1
  obtain ⟨k,hk,hmid,hgood⟩ := all_rows h₁ h₂ (2^e+d) (by omega)
  change w ((2^e+d).choose k) % 2 = 0 at hgood
  have evil : OeisA249609.isEvil ((2^e+d).choose k) = true := beq_iff_eq.mpr hgood
  refine ⟨k,?_,hmid,evil⟩
  by_contra! h8
  by_cases h : k=1
  · subst k
    change (w d % 2 == 0) = true at he
    have hx := beq_iff_eq.mp he
    have hp : w (2^e+d) = 1 + w d := by
      simpa only [one_mul, show w 1=1 by rfl] using pack 1 e d hd
    rw [Nat.choose_one_right, hp] at hgood
    omega
  by_cases h : k=2
  · subst k
    split at hsecond
    · next hg =>
      have hid : w ((2^e+d).choose 2) = 2+w (d-1)+w (d.choose 2) :=
        second_column e d hg.1 hg.2.1 hg.2.2
      change w (d-1)%2 ≠ w (d.choose 2)%2 at hsecond
      omega
    · rw [hsecond] at evil
      contradiction
  rw [hrest k (by omega) (by omega)] at evil
  contradiction

end OMA.R_OeisA249609_conjecture_R2_H2_R2
