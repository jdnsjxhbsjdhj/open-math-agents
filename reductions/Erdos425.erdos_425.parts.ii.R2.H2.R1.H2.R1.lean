import OMAReductions.R_Erdos425_erdos_425_parts_ii_R2_H2_R1

namespace OMA.R_Erdos425_erdos_425_parts_ii_R2_H2_R1_H2_R1

open Erdos425 Finset Filter OMA.R_Erdos425_erdos_425_parts_ii_R4
open scoped Classical

def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℕ,
    A ⊆ Icc 1 n → RProductsDistinct 3 A →
    (∀ a ∈ A, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ a = p * q ∧
      2 * (n : ℝ) ^ ((1 : ℝ) / 3) < p ∧ p < q) →
      (A.card : ℝ) ≤ C * (n : ℝ) ^ ((2 : ℝ) / 3)

theorem anchor : H1 := NL4Semi.main_bound

def H2 : Prop :=
  ∀ r : ℕ, 4 ≤ r → ∃ C : ℝ, 0 < C ∧
    H2Transfer.ResidualPred r (fun n a => Squarefree a ∧ (∃ d b : ℕ, d * b = a ∧
        (d : ℝ) ∈ Set.Ioc (2 * (n : ℝ) ^ (H2Transfer.beta r)) ((n : ℝ) ^ (H2Transfer.alpha r)) ∧
        (b : ℝ) ∈ Set.Ioc (2 * (n : ℝ) ^ (H2Transfer.beta r)) ((n : ℝ) ^ (H2Transfer.alpha r)))) C

def H3 : Prop :=
  ∀ r : ℕ, 4 ≤ r → ∃ C : ℝ, 0 < C ∧
    H2Transfer.ResidualPred r (fun n a => Squarefree a ∧ (∃ d b : ℕ, d * b = a ∧
        (d : ℝ) ≤ (n : ℝ) ^ (H2Transfer.alpha r) ∧
        2 * (n : ℝ) ^ (H2Transfer.alpha r) < (b : ℝ) ∧ ¬ b.Prime ∧
        (∀ p : ℕ, p.Prime → p ∣ b → (n : ℝ) ^ (H2Transfer.alpha r) < ((d * p : ℕ) : ℝ)) ∧
        (∀ e : ℕ, e ∣ a → (e : ℝ) ≤ (n : ℝ) ^ (H2Transfer.alpha r) → e ≤ d))) C

lemma split_member {r n a : ℕ} (hr : 4 ≤ r) (ha : 1 ≤ a) (han : a ≤ n)
    (h : H2Transfer.H2Res r n a) : (∃ d b : ℕ, d * b = a ∧
        (d : ℝ) ∈ Set.Ioc (2 * (n : ℝ) ^ (H2Transfer.beta r)) ((n : ℝ) ^ (H2Transfer.alpha r)) ∧
        (b : ℝ) ∈ Set.Ioc (2 * (n : ℝ) ^ (H2Transfer.beta r)) ((n : ℝ) ^ (H2Transfer.alpha r))) ∨
      (∃ d b : ℕ, d * b = a ∧
        (d : ℝ) ≤ (n : ℝ) ^ (H2Transfer.alpha r) ∧
        2 * (n : ℝ) ^ (H2Transfer.alpha r) < (b : ℝ) ∧ ¬ b.Prime ∧
        (∀ p : ℕ, p.Prime → p ∣ b → (n : ℝ) ^ (H2Transfer.alpha r) < ((d * p : ℕ) : ℝ)) ∧
        (∀ e : ℕ, e ∣ a → (e : ℝ) ≤ (n : ℝ) ^ (H2Transfer.alpha r) → e ≤ d)) := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast ha.trans han
  have hy : 1 ≤ (n : ℝ) ^ (H2Transfer.alpha r) :=
    Real.one_le_rpow hn (by unfold H2Transfer.alpha; positivity)
  let S := a.divisors.filter fun d : ℕ => (d : ℝ) ≤ (n : ℝ) ^ (H2Transfer.alpha r)
  have hs : S.Nonempty := ⟨1, mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩, by simpa using hy⟩⟩
  let d := S.max' hs
  obtain ⟨hd, hdy⟩ := mem_filter.mp (show d ∈ S from S.max'_mem hs)
  have hdv := (Nat.mem_divisors.mp hd).1
  have hdpos := Nat.pos_of_dvd_of_pos hdv ha
  have hm : ∀ e : ℕ, e ∣ a → (e : ℝ) ≤ (n : ℝ) ^ (H2Transfer.alpha r) → e ≤ d :=
    fun e he hey => le_max' S e (mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨he, by omega⟩, hey⟩)
  let b := a / d
  have eq : d * b = a := Nat.mul_div_cancel' hdv
  have hb : b ∣ a := ⟨d, by rw [mul_comm]; exact eq.symm⟩
  have hbpos := Nat.pos_of_dvd_of_pos hb ha
  by_cases hby : (b : ℝ) ≤ (n : ℝ) ^ (H2Transfer.alpha r)
  · left
    refine ⟨d, b, eq, ⟨?_, hdy⟩, ⟨?_, hby⟩⟩
    · exact lt_of_not_ge fun hle => h.2.2.1 ⟨d, hdv, hle, show (b : ℝ) ≤ _ by linarith⟩
    · have hab : a / b = d := by rw [← eq, Nat.mul_div_cancel _ hbpos]
      exact lt_of_not_ge fun hle => h.2.2.1 ⟨b, hb, hle, by rw [hab]; linarith⟩
  right
  have hxy : (n : ℝ) ^ (H2Transfer.beta r) * (n : ℝ) ^ (H2Transfer.alpha r) = n := by
    rw [← Real.rpow_add (by linarith : (0 : ℝ) < n)]
    have e : H2Transfer.beta r + H2Transfer.alpha r = 1 := by
      unfold H2Transfer.beta H2Transfer.alpha
      have : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
      field_simp
      <;> ring
    rw [e, Real.rpow_one]
  have hdx : (d : ℝ) ≤ (n : ℝ) ^ (H2Transfer.beta r) := by
    apply le_of_mul_le_mul_right _ (show 0 < (n : ℝ) ^ (H2Transfer.alpha r) by linarith)
    rw [hxy]
    exact (mul_le_mul_of_nonneg_left (le_of_not_ge hby) (Nat.cast_nonneg d)).trans
      (by exact_mod_cast eq.le.trans han)
  refine ⟨d, b, eq, hdy, ?_, fun hp => hby (h.2.1 b hp hb), ?_, hm⟩
  · exact lt_of_not_ge fun hle => h.2.2.1 ⟨d, hdv, by linarith, hle⟩
  · intro p hp hpb
    apply lt_of_not_ge
    intro hle
    have hdp : d * p ∣ a := eq ▸ Nat.mul_dvd_mul_left d hpb
    exact (show d < d * p by simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt hdpos).not_ge
      (hm _ hdp hle)

lemma three (h1 : H1) : ∃ C : ℝ, 0 < C ∧ H2Transfer.SΩ 3 1 C := by
  obtain ⟨C, hc, hev⟩ := h1
  apply H2Transfer.ResidualPred.of_eventual (r := 3)
    (P := fun _ a => Squarefree a ∧ (a / H2Transfer.grande a).primeFactorsList.length = 1) hc
  filter_upwards [hev, eventually_ge_atTop 2] with n hn hn2 A hA hR hspec
  rw [H2Transfer.alpha_three_anchor]
  apply hn A hA hR
  intro a haA
  obtain ⟨hr, _, hk⟩ := hspec a haA
  have ha : 1 < a := by have := hr.1; omega
  have htotal : a.primeFactorsList.length = 2 := by
    rw [H2Transfer.total_primeFactors_eq_cofactor_add_one ha, hk]
  obtain ⟨p, q, hpq⟩ := List.length_eq_two.mp htotal
  have hprime : ∀ x ∈ ([p, q] : List ℕ), x.Prime := by
    intro x hx
    apply Nat.prime_of_mem_primeFactorsList
    rw [hpq]
    exact hx
  have hp : p.Prime := hprime p (by simp)
  have hq : q.Prime := hprime q (by simp)
  have hprod := Nat.prod_primeFactorsList ha.ne_zero
  rw [hpq] at hprod
  have hapq : a = p * q := by simpa using hprod.symm
  subst hapq
  obtain ⟨-, k2, k3, k4⟩ := hr
  rw [H2Transfer.alpha_three_anchor] at k2
  rw [H2Transfer.alpha_three_anchor, H2Transfer.beta_three_anchor] at k3
  have han : p * q ≤ n := (mem_Icc.mp (hA haA)).2
  rcases lt_trichotomy p q with hlt | heq | hgt
  · exact ⟨p, q, hp, hq, rfl, semi_of_cond n p q hp k2 hq k3, hlt⟩
  · exfalso
    rw [← heq] at han k4
    have hps : p ≤ Nat.sqrt n := Nat.le_sqrt.mpr han
    apply k4
    refine ⟨p, dvd_mul_right p p, by omega, ?_⟩
    rw [Nat.mul_div_cancel_left p hp.pos]
    omega
  · have e : p * q = q * p := Nat.mul_comm p q
    rw [e] at k2 k3
    exact ⟨q, p, hq, hp, e, semi_of_cond n q p hq k2 hp k3, hgt⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos425_erdos_425_parts_ii_R2_H2_R1.H2 := by
  intro h1 h2 h3
  have allsq (r : ℕ) (hr : 4 ≤ r) :
      ∃ C : ℝ, 0 < C ∧ H2Transfer.ResidualPred r (fun _ a => Squarefree a) C := by
    obtain ⟨C, hc, bc⟩ := h2 r hr
    obtain ⟨D, hd, bd⟩ := h3 r hr
    refine ⟨C + D, by positivity, ?_⟩
    intro n A hA hR hs
    let P : ℕ → Prop := fun a => (∃ d b : ℕ, d * b = a ∧
        (d : ℝ) ∈ Set.Ioc (2 * (n : ℝ) ^ (H2Transfer.beta r)) ((n : ℝ) ^ (H2Transfer.alpha r)) ∧
        (b : ℝ) ∈ Set.Ioc (2 * (n : ℝ) ^ (H2Transfer.beta r)) ((n : ℝ) ^ (H2Transfer.alpha r)))
    let B := A.filter P
    let F := A.filter (fun a => ¬ P a)
    have hb : B ⊆ A := filter_subset _ _
    have hf : F ⊆ A := filter_subset _ _
    have u := bc n B (hb.trans hA) (rpd_sub hb hR) (by
      intro a ha
      exact ⟨(hs a (hb ha)).1, (hs a (hb ha)).2, (mem_filter.mp ha).2⟩)
    have v := bd n F (hf.trans hA) (rpd_sub hf hR) (by
      intro a ha
      obtain ⟨h, sq⟩ := hs a (hf ha)
      obtain ⟨lo, hi⟩ := mem_Icc.mp (hA (hf ha))
      exact ⟨h, sq, (split_member hr lo hi h).resolve_left (mem_filter.mp ha).2⟩)
    have e : B.card + F.card = A.card := card_filter_add_card_filter_not _
    rw [← e, Nat.cast_add, add_mul]
    exact add_le_add u v
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    by_cases h : r = 3
    · subst r
      exact three h1
    obtain ⟨C, hc, b⟩ := allsq r (by omega)
    exact ⟨C, hc, fun n A s t u => b n A s t fun a ha => ⟨(u a ha).1, (u a ha).2.1⟩⟩
  · intro r hr
    obtain ⟨C, hc, b⟩ := allsq r hr
    exact ⟨C, hc, fun n A s t u => b n A s t fun a ha => ⟨(u a ha).1, (u a ha).2.1⟩⟩
  · intro r hr
    obtain ⟨C, hc, b⟩ := allsq r hr
    exact ⟨C, hc, fun n A s t u => b n A s t fun a ha => ⟨(u a ha).1, (u a ha).2.1⟩⟩
  · intro r hr i
    obtain ⟨C, hc, b⟩ := allsq r hr
    exact ⟨C, hc, fun n A s t u => b n A s t fun a ha => ⟨(u a ha).1, (u a ha).2.1⟩⟩
  · intro r hr
    obtain ⟨C, hc, b⟩ := allsq r hr
    exact ⟨C, hc, fun n A s t u => b n A s t fun a ha => ⟨(u a ha).1, (u a ha).2.1⟩⟩

end OMA.R_Erdos425_erdos_425_parts_ii_R2_H2_R1_H2_R1
