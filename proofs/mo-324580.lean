import OMAStatements.S_mo_324580
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_324580 Finset

lemma gcd_left {A B x y : ℕ} (h : Nat.Coprime A B) (hx : x ∣ A) (hy : y ∣ B) :
    Nat.gcd (x * y) A = x := by
  have h1 : Nat.Coprime y A := (Nat.Coprime.coprime_dvd_right hy h).symm
  rw [Nat.Coprime.gcd_mul_right_cancel x h1]
  exact Nat.gcd_eq_left hx

lemma sum_div_mul {M : Type*} [AddCommMonoid M] {A B : ℕ} (hA : 0 < A) (hB : 0 < B)
    (h : Nat.Coprime A B) (g : ℕ → M) :
    ∑ d ∈ (A * B).divisors, g d = ∑ x ∈ A.divisors, ∑ y ∈ B.divisors, g (x * y) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun x => x.1 * x.2) (fun d => (Nat.gcd d A, Nat.gcd d B)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x, y⟩ hx
    simp only [mem_product, Nat.mem_divisors] at hx ⊢
    exact ⟨mul_dvd_mul hx.1.1 hx.2.1, by positivity⟩
  · intro d _
    simp only [mem_product, Nat.mem_divisors]
    exact ⟨⟨Nat.gcd_dvd_right _ _, hA.ne'⟩, ⟨Nat.gcd_dvd_right _ _, hB.ne'⟩⟩
  · rintro ⟨x, y⟩ hx
    simp only [mem_product, Nat.mem_divisors] at hx
    ext
    · exact gcd_left h hx.1.1 hx.2.1
    · change Nat.gcd (x * y) B = y
      rw [mul_comm]
      exact gcd_left h.symm hx.2.1 hx.1.1
  · intro d hd
    have hd := (Nat.mem_divisors.1 hd).1
    change Nat.gcd d A * Nat.gcd d B = d
    rw [← Nat.Coprime.gcd_mul d h]
    exact Nat.gcd_eq_left hd
  · intro x _
    rfl

variable {R : Type*} [CommRing R] (k : ℕ)

lemma hecke_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : Nat.Coprime a b) (f : ℕ → R) :
    hecke R k a (hecke R k b f) = hecke R k (a * b) f := by
  funext m
  unfold hecke
  rw [Nat.gcd_comm (a * b) m, Nat.Coprime.gcd_mul m h, Nat.gcd_comm m a, Nat.gcd_comm m b,
    sum_div_mul (Nat.gcd_pos_of_pos_left _ ha) (Nat.gcd_pos_of_pos_left _ hb)
      (Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left _ _)
        (Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_left _ _) h))]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd := (Nat.mem_divisors.1 hd).1
  obtain ⟨a', rfl⟩ := hd.trans (Nat.gcd_dvd_left _ _)
  obtain ⟨m', rfl⟩ := hd.trans (Nat.gcd_dvd_right _ _)
  have hd0 : 0 < d := Nat.pos_of_mul_pos_right ha
  have e1 : d * a' * (d * m') / d ^ 2 = a' * m' := by
    rw [show d * a' * (d * m') = a' * m' * d ^ 2 by ring]
    exact Nat.mul_div_cancel _ (by positivity)
  have c1 : Nat.Coprime a' b := h.coprime_mul_left
  have c2 : Nat.Coprime d b := h.coprime_mul_right
  have e2 : Nat.gcd b (a' * m') = Nat.gcd b (d * m') := by
    rw [Nat.Coprime.gcd_mul_left_cancel_right m' c1, Nat.Coprime.gcd_mul_left_cancel_right m' c2]
  rw [e1, e2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have e3 : d * a' * b * (d * m') / (d * e) ^ 2 = b * (a' * m') / e ^ 2 := by
    rw [show d * a' * b * (d * m') = d ^ 2 * (b * (a' * m')) by ring, mul_pow]
    exact Nat.mul_div_mul_left _ _ (by positivity)
  rw [e3, Nat.cast_mul, mul_pow, mul_assoc]

lemma hecke_pp {p : ℕ} (hp : p.Prime) (r : ℕ) (f : ℕ → R) (m : ℕ) :
    hecke R k (p ^ r) f m = ∑ i ∈ range (r + 1),
      if p ^ i ∣ m then ((p : R) ^ (k - 1)) ^ i * f (p ^ r * m / (p ^ i) ^ 2) else 0 := by
  unfold hecke
  have h : (Nat.gcd (p ^ r) m).divisors = (p ^ r).divisors.filter (· ∣ m) := by
    ext d
    simp [Nat.dvd_gcd_iff, hp.ne_zero]
  rw [h, Finset.sum_filter, Nat.divisors_prime_pow hp, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.Embedding.coeFn_mk, Nat.cast_pow]
  rw [pow_right_comm (p : R) i (k - 1)]

lemma hecke_p {p : ℕ} (hp : p.Prime) (f : ℕ → R) (m : ℕ) :
    hecke R k p f m = f (p * m) + if p ∣ m then (p : R) ^ (k - 1) * f (m / p) else 0 := by
  have h := hecke_pp k hp 1 f m
  rw [pow_one] at h
  rw [h, Finset.sum_range_succ, Finset.sum_range_one]
  have : p * m / p ^ 2 = m / p := by
    rw [pow_two]; exact Nat.mul_div_mul_left _ _ hp.pos
  simp [this]

lemma hecke_rec {p : ℕ} (hp : p.Prime) (s : ℕ) (f : ℕ → R) (m : ℕ) :
    hecke R k p (hecke R k (p ^ (s + 1)) f) m =
      hecke R k (p ^ (s + 2)) f m + (p : R) ^ (k - 1) * hecke R k (p ^ s) f m := by
  have hp0 := hp.pos
  rw [hecke_p k hp, hecke_pp k hp (s + 1), hecke_pp k hp (s + 2), hecke_pp k hp s,
    Finset.sum_range_succ' _ (s + 1), Finset.sum_range_succ' _ (s + 2)]
  have A : ∑ i ∈ range (s + 1), (if p ^ (i + 1) ∣ p * m then
      ((p : R) ^ (k - 1)) ^ (i + 1) * f (p ^ (s + 1) * (p * m) / (p ^ (i + 1)) ^ 2) else 0) =
      (p : R) ^ (k - 1) * ∑ i ∈ range (s + 1),
        if p ^ i ∣ m then ((p : R) ^ (k - 1)) ^ i * f (p ^ s * m / (p ^ i) ^ 2) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : p ^ (i + 1) ∣ p * m ↔ p ^ i ∣ m := by
      rw [pow_succ']; exact Nat.mul_dvd_mul_iff_left hp0
    have e2 : p ^ (s + 1) * (p * m) / (p ^ (i + 1)) ^ 2 = p ^ s * m / (p ^ i) ^ 2 := by
      rw [show p ^ (s + 1) * (p * m) = p ^ 2 * (p ^ s * m) by ring,
        show (p ^ (i + 1)) ^ 2 = p ^ 2 * (p ^ i) ^ 2 by ring]
      exact Nat.mul_div_mul_left _ _ (by positivity)
    simp only [e1, e2]
    split_ifs
    · ring
    · simp
  have B : (if p ∣ m then (p : R) ^ (k - 1) * hecke R k (p ^ (s + 1)) f (m / p) else 0) =
      ∑ i ∈ range (s + 2), if p ^ (i + 1) ∣ m then
        ((p : R) ^ (k - 1)) ^ (i + 1) * f (p ^ (s + 2) * m / (p ^ (i + 1)) ^ 2) else 0 := by
    split_ifs with hm
    · obtain ⟨m', rfl⟩ := hm
      rw [hecke_pp k hp, Nat.mul_div_cancel_left _ hp0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e1 : p ^ (i + 1) ∣ p * m' ↔ p ^ i ∣ m' := by
        rw [pow_succ']; exact Nat.mul_dvd_mul_iff_left hp0
      have e2 : p ^ (s + 2) * (p * m') / (p ^ (i + 1)) ^ 2 =
          p ^ (s + 1) * m' / (p ^ i) ^ 2 := by
        rw [show p ^ (s + 2) * (p * m') = p ^ 2 * (p ^ (s + 1) * m') by ring,
          show (p ^ (i + 1)) ^ 2 = p ^ 2 * (p ^ i) ^ 2 by ring]
        exact Nat.mul_div_mul_left _ _ (by positivity)
      simp only [e1, e2]
      split_ifs
      · ring
      · simp
    · symm
      refine Finset.sum_eq_zero fun i _ => if_neg fun h => hm ?_
      exact (dvd_pow_self p (Nat.succ_ne_zero i)).trans h
  rw [A, B]
  have e : p ^ (s + 1) * (p * m) = p ^ (s + 2) * m := by ring
  simp only [pow_zero, one_dvd, if_true, e]
  ring

variable (R) in
/-- Hecke operators as linear endomorphisms. -/
def H (n : ℕ) : Module.End R (ℕ → R) where
  toFun := hecke R k n
  map_add' f g := by
    funext m
    simp [hecke, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    funext m
    simp only [hecke, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

lemma H_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : Nat.Coprime a b) :
    H R k (a * b) = H R k a * H R k b :=
  LinearMap.ext fun f => (hecke_mul k ha hb h f).symm

lemma H_one : H R k 1 = 1 := by
  refine LinearMap.ext fun f => ?_
  funext m
  change hecke R k 1 f m = f m
  simp [hecke]

lemma H_rec {p : ℕ} (hp : p.Prime) (s : ℕ) :
    H R k (p ^ (s + 2)) = H R k p * H R k (p ^ (s + 1)) - (p : R) ^ (k - 1) • H R k (p ^ s) := by
  refine LinearMap.ext fun f => ?_
  funext m
  exact eq_sub_of_add_eq (hecke_rec k hp s f m).symm

lemma comm_pow {p : ℕ} (hp : p.Prime) (X : Module.End R (ℕ → R)) (hX : Commute X (H R k p)) :
    ∀ s : ℕ, Commute X (H R k (p ^ s)) ∧ Commute X (H R k (p ^ (s + 1))) := by
  intro s
  induction s with
  | zero =>
    simp only [pow_zero, zero_add, pow_one, H_one]
    exact ⟨Commute.one_right X, hX⟩
  | succ s ih =>
    refine ⟨ih.2, ?_⟩
    rw [H_rec k hp s]
    exact (hX.mul_right ih.2).sub_right (ih.1.smul_right _)

lemma comm_all (X : Module.End R (ℕ → R)) (hX : ∀ p : ℕ, p.Prime → Commute X (H R k p)) (a : ℕ) :
    0 < a → Commute X (H R k a) := by
  induction a using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp hn => exact fun _ => (comm_pow k hp X (hX p hp) n).1
  | zero => exact fun h => absurd h (lt_irrefl 0)
  | one => intro _; rw [H_one]; exact Commute.one_right X
  | coprime a b ha hb hab iha ihb =>
    intro _
    rw [H_mul k (by omega) (by omega) hab]
    exact (iha (by omega)).mul_right (ihb (by omega))

lemma comm_H {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : Commute (H R k a) (H R k b) := by
  refine comm_all k _ (fun p hp => (comm_all k _ (fun q hq => ?_) a ha).symm) b hb
  by_cases h : p = q
  · rw [h]
  · have c := (Nat.coprime_primes hp hq).2 h
    change H R k p * H R k q = H R k q * H R k p
    rw [← H_mul k hp.pos hq.pos c, ← H_mul k hq.pos hp.pos c.symm, mul_comm]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_324580.main := by
  intro R _ k
  refine ⟨fun a b ha hb h f => OMA_Helpers.hecke_mul k ha hb h f, ?_, ?_, ?_⟩
  · intro p r hp hr f m
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    exact eq_sub_of_add_eq (OMA_Helpers.hecke_rec k hp s f m).symm
  · intro a b ha hb f
    exact LinearMap.congr_fun (OMA_Helpers.comm_H (R := R) k ha hb) f
  · intro f lam h1 h n hn
    have := congrFun (h n hn) 1
    simpa [OMA.S_mo_324580.hecke, h1] using this.symm
