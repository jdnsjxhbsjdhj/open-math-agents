import OMAStatements.S_mo_503622
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_503622 Filter

def Approx (f : ℤ → ℤ) (a : ℝ) : Prop := ∃ C : ℝ, ∀ n : ℤ, |(f n : ℝ) - a * n| ≤ C

lemma slope_of_approx {f : ℤ → ℤ} {a : ℝ} : Approx f a → IsSlope f
  | ⟨C, hC⟩ => by
    obtain ⟨N, hN⟩ := exists_nat_ge (3 * C)
    refine ⟨N, fun m n => ?_⟩
    have := abs_le.1 (hC (m + n)); have := abs_le.1 (hC m); have := abs_le.1 (hC n)
    push_cast at *
    exact_mod_cast (abs_le.2 ⟨by linarith, by linarith⟩ : |(f (m + n) : ℝ) - f m - f n| ≤ N)

lemma neg_slope {f : ℤ → ℤ} : IsSlope f → IsSlope fun n => -f n
  | ⟨C, h⟩ => ⟨C, fun m n => by simp only [abs_le] at *; constructor <;> linarith [h m n]⟩

lemma upper {f : ℤ → ℤ} : IsSlope f → ∃ a : ℝ, Tendsto (fun n : ℕ => (f n : ℝ) / n) atTop (nhds a) ∧
    ∃ C : ℕ, ∀ n : ℕ, a * n ≤ f n + C ∧ (f n : ℝ) + f (-n) ≤ 2 * C
  | ⟨C, hC⟩ => by
    have h : ∀ m n : ℤ, |(f (m + n) : ℝ) - f m - f n| ≤ C := fun m n => by exact_mod_cast hC m n
    have h0 : |(f 0 : ℝ)| ≤ C := by simpa using h 0 0
    have g : ∀ n : ℕ, -(|(f 1 : ℝ)| + C) * n ≤ f n + C := fun n => by
      induction n with
      | zero => simp; linarith [neg_abs_le (f 0 : ℝ)]
      | succ k ih => push_cast; linarith [abs_le.1 (h k 1), neg_abs_le (f 1 : ℝ)]
    have hs : Subadditive fun n : ℕ => (f n : ℝ) + C := fun m n => by
      push_cast; linarith [abs_le.1 (h m n)]
    have hb : BddBelow (Set.range fun n : ℕ => ((f n : ℝ) + C) / n) := ⟨-(|(f 1 : ℝ)| + C), by
      rintro _ ⟨n, rfl⟩
      rcases n.eq_zero_or_pos with rfl | hn
      · simp; linarith [abs_nonneg (f 1 : ℝ)]
      · exact (le_div_iff₀ (Nat.cast_pos.2 hn)).2 (g n)⟩
    refine ⟨hs.lim, by simpa [add_div] using (hs.tendsto_lim hb).sub (tendsto_const_div_atTop_nhds_zero_nat (C : ℝ)), C, fun n => ⟨?_, ?_⟩⟩
    · rcases n.eq_zero_or_pos with rfl | hn
      · simpa using g 0
      · exact (le_div_iff₀ (Nat.cast_pos.2 hn)).1 (hs.lim_le_div hb hn.ne')
    · have := h n (-n)
      rw [add_neg_cancel] at this
      linarith [abs_le.1 this, abs_le.1 h0]

lemma approx_of_slope (f : {f : ℤ → ℤ // IsSlope f}) :
    ∃ a, Approx f.1 a ∧ Tendsto (fun n : ℕ => (f.1 n : ℝ) / n) atTop (nhds a) := by
  obtain ⟨a, ha, D, hD⟩ := upper f.2
  obtain ⟨b, hb, E, hE⟩ := upper (neg_slope f.2)
  obtain rfl : b = -a := tendsto_nhds_unique hb (ha.neg.congr fun n => by push_cast; ring)
  refine ⟨a, ⟨3 * (D + E), fun n => ?_⟩, ha⟩
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg <;> have := hD k <;> have := hE k <;>
    push_cast at * <;> rw [abs_le] <;> constructor <;> linarith

lemma approx_add {f g : ℤ → ℤ} {a b : ℝ} :
    Approx f a → Approx g b → Approx (fun n => f n + g n) (a + b)
  | ⟨C, hC⟩, ⟨D, hD⟩ => ⟨C + D, fun n => by
    push_cast; rw [abs_le]; constructor <;> linarith [abs_le.1 (hC n), abs_le.1 (hD n)]⟩

lemma approx_comp {f g : ℤ → ℤ} {a b : ℝ} :
    Approx f a → Approx g b → Approx (fun n => f (g n)) (a * b)
  | ⟨C, hC⟩, ⟨D, hD⟩ => ⟨C + |a| * D, fun n => (abs_sub_le _ (a * g n) _).trans
    (add_le_add (hC _) (by rw [mul_assoc, ← mul_sub, abs_mul]; gcongr; exact hD n))⟩

lemma R (a : ℝ) : Approx (fun n => round (a * n)) a :=
  ⟨_, fun n => (abs_sub_comm _ _).trans_le (abs_sub_round _)⟩

lemma le_iff {f g : ℤ → ℤ} {a b : ℝ} :
    Approx f a → Approx g b → (a ≤ b ↔ ∃ C : ℕ, ∀ n : ℕ, f n - g n ≤ C)
  | ⟨C, hC⟩, ⟨D, hD⟩ => by
    obtain ⟨N, hN⟩ := exists_nat_ge (C + D)
    refine ⟨fun h => ⟨N, fun n => ?_⟩, fun ⟨M, hM⟩ => ?_⟩
    · have := abs_le.1 (hC n); have := abs_le.1 (hD n)
      have : a * (n : ℝ) ≤ b * n := by gcongr
      push_cast at *
      exact_mod_cast (by linarith : (f n : ℝ) - g n ≤ N)
    · by_contra! h
      obtain ⟨n, hn⟩ := exists_nat_gt ((M + C + D) / (a - b))
      rw [div_lt_iff₀ (by linarith)] at hn
      have := abs_le.1 (hC n); have := abs_le.1 (hD n)
      have : ((f n - g n : ℤ) : ℝ) ≤ M := by exact_mod_cast hM n
      push_cast at *
      linarith

lemma eq_iff {f g : ℤ → ℤ} {a b : ℝ} (hf : Approx f a) (hg : Approx g b) :
    a = b ↔ SlopeEq f g := by
  refine ⟨?_, fun ⟨N, hN⟩ => le_antisymm ((le_iff hf hg).2 ⟨N, fun n => (abs_le.1 (hN n)).2⟩)
    ((le_iff hg hf).2 ⟨N, fun n => by linarith [abs_le.1 (hN n)]⟩)⟩
  rintro rfl
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  obtain ⟨N, hN⟩ := exists_nat_ge (C + D)
  refine ⟨N, fun n => ?_⟩
  have := abs_le.1 (hC n); have := abs_le.1 (hD n)
  exact_mod_cast (abs_le.2 ⟨by linarith, by linarith⟩ : |(f n : ℝ) - g n| ≤ N)

lemma U {f g : ℤ → ℤ} {a b : ℝ} (hf : Approx f a) (hg : Approx g b) (H : ∀ n, f n = g n) :
    a = b :=
  (eq_iff hf hg).2 ⟨0, fun n => by simp [H]⟩

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_503622.main := by
  choose φ hφ hφ' using approx_of_slope
  exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩, fun f g hf hg => ⟨slope_of_approx (approx_add (hφ ⟨f, hf⟩)
    (hφ ⟨g, hg⟩)), neg_slope hf, slope_of_approx (approx_comp (hφ ⟨f, hf⟩) (hφ ⟨g, hg⟩))⟩, φ, hφ',
    fun a => ⟨⟨_, slope_of_approx (R a)⟩, U (hφ _) (R a) fun _ => rfl⟩,
    fun f g => eq_iff (hφ f) (hφ g), fun f g h => U (hφ h) (approx_add (hφ f) (hφ g)),
    fun f g h => U (hφ h) (approx_comp (hφ f) (hφ g)), fun f => U (hφ f) ⟨0, by simp⟩,
    fun f => U (hφ f) ⟨0, by simp⟩, fun f g => le_iff (hφ f) (hφ g)⟩
