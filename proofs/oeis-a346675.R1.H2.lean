import OMAReductions.R_oeis_a346675_R1
import Mathlib

open Finset

private lemma exists_avoided_mod_large {F : Finset ℕ} {p : ℕ} (hF : F.card < p) :
    ∃ r < p, ∀ f ∈ F, f % p ≠ r := by
  have hlt : (F.image (· % p)).card < (Finset.range p).card := by
    rw [Finset.card_range]
    exact (Finset.card_image_le).trans_lt hF
  obtain ⟨r, hr_mem, hr_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨r, Finset.mem_range.mp hr_mem, fun f hf hmod => hr_not ?_⟩
  exact Finset.mem_image.mpr ⟨f, hf, hmod⟩

private lemma exists_crt_system {F : Finset ℕ} {N : ℕ} (hF_le : ∀ f ∈ F, f ≤ N)
    (B : Finset ℕ) (hB_le : ∀ x ∈ B, x ≤ N) (hB_disj : ∀ x ∈ B, x ∉ F) :
    ∃ M c : ℕ, 0 < M ∧
      (∀ p : ℕ, p.Prime → p ∣ M → ∀ f ∈ F, ¬ p ∣ (c + f)) ∧
      (∀ x ∈ B, ∃ p : ℕ, p.Prime ∧ p ∣ M ∧ p ∣ (c + x)) := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    refine ⟨1, 0, Nat.one_pos, ?_, ?_⟩
    · intro p hp h1
      exact absurd (Nat.le_of_dvd Nat.one_pos h1) (not_le.mpr hp.one_lt)
    · intro x hx
      exact absurd hx (Finset.notMem_empty x)
  | @insert x B hxB ih =>
    have hB_le' : ∀ y ∈ B, y ≤ N := fun y hy => hB_le y (Finset.mem_insert_of_mem hy)
    have hB_disj' : ∀ y ∈ B, y ∉ F := fun y hy => hB_disj y (Finset.mem_insert_of_mem hy)
    obtain ⟨M, c, hMpos, hMavoid, hBhit⟩ := ih hB_le' hB_disj'
    obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max N M + 1)
    have hNp : N < p := by omega
    have hMp : M < p := by omega
    have hxp : x < p := lt_of_le_of_lt (hB_le x (Finset.mem_insert_self x B)) hNp
    have hcop : Nat.Coprime M p := by
      refine (hp_prime.coprime_iff_not_dvd.mpr ?_).symm
      intro hdvd
      exact not_le.mpr hMp (Nat.le_of_dvd hMpos hdvd)
    let cr := Nat.chineseRemainder hcop c (p - x)
    refine ⟨M * p, cr.1, Nat.mul_pos hMpos hp_prime.pos, ?_, ?_⟩
    · intro q hq hdvd f hf
      rcases hq.dvd_mul.mp hdvd with hqM | hqp
      · have hmodM : cr.1 ≡ c [MOD M] := cr.2.1
        have hmodq : cr.1 ≡ c [MOD q] := hmodM.of_dvd hqM
        have hadd : cr.1 + f ≡ c + f [MOD q] := hmodq.add_right f
        intro hqf
        have : q ∣ c + f := (Nat.ModEq.dvd_iff hadd (dvd_refl q)).mp hqf
        exact hMavoid q hq hqM f hf this
      · have hqeq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp_prime).mp hqp
        rw [hqeq]
        have hmodp : cr.1 ≡ p - x [MOD p] := cr.2.2
        have hadd : cr.1 + f ≡ (p - x) + f [MOD p] := hmodp.add_right f
        intro hpf
        have hdvd_sum : p ∣ (p - x) + f := (Nat.ModEq.dvd_iff hadd (dvd_refl p)).mp hpf
        have hfp : f < p := lt_of_le_of_lt (hF_le f hf) hNp
        have hne : x ≠ f := fun h => hB_disj x (Finset.mem_insert_self x B) (h ▸ hf)
        rcases hdvd_sum with ⟨t, ht⟩
        have ht0 : t ≠ 0 := by intro h0; subst h0; omega
        have ht2 : t < 2 := by
          by_contra hge
          have hge2 : 2 ≤ t := by omega
          have hmul : p * 2 ≤ p * t := Nat.mul_le_mul_left p hge2
          omega
        have ht1 : t = 1 := by omega
        rw [ht1, mul_one] at ht
        omega
    · intro y hy
      rcases Finset.mem_insert.mp hy with hyx | hyB
      · rw [hyx]
        refine ⟨p, hp_prime, dvd_mul_left p M, ?_⟩
        have hmodp : cr.1 ≡ p - x [MOD p] := cr.2.2
        have hadd : cr.1 + x ≡ (p - x) + x [MOD p] := hmodp.add_right x
        have hpx : (p - x) + x = p := Nat.sub_add_cancel (le_of_lt hxp)
        rw [hpx] at hadd
        exact (Nat.ModEq.dvd_iff hadd (dvd_refl p)).mpr (dvd_refl p)
      · obtain ⟨q, hq, hqM, hqy⟩ := hBhit y hyB
        refine ⟨q, hq, dvd_mul_of_dvd_left hqM p, ?_⟩
        have hmodM : cr.1 ≡ c [MOD M] := cr.2.1
        have hmodq : cr.1 ≡ c [MOD q] := hmodM.of_dvd hqM
        have hadd : cr.1 + y ≡ c + y [MOD q] := hmodq.add_right y
        exact (Nat.ModEq.dvd_iff hadd (dvd_refl q)).mpr hqy

private lemma exists_k_of_coprime_avoid {M c p r : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime M p) (hr : r < p) {F : Finset ℕ} (havoid : ∀ f ∈ F, f % p ≠ r) :
    ∃ k : ℕ, ∀ f ∈ F, ¬ p ∣ (M * k + c + f) := by
  have : Fact p.Prime := ⟨hp⟩
  have hMne : (M : ZMod p) ≠ 0 := by
    intro h0
    have hpdvd : p ∣ M := (ZMod.natCast_eq_zero_iff M p).mp h0
    exact (hp.coprime_iff_not_dvd.mp hcop.symm) hpdvd
  let z : ZMod p := (-(r : ZMod p) - (c : ZMod p)) * (M : ZMod p)⁻¹
  refine ⟨z.val, fun f hf hdvd => ?_⟩
  have hz0 : ((M * z.val + c + f : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
  push_cast at hz0
  rw [ZMod.natCast_zmod_val] at hz0
  have hMz : (M : ZMod p) * z = -(r : ZMod p) - (c : ZMod p) := by
    dsimp [z]
    rw [mul_comm (M : ZMod p), mul_assoc, inv_mul_cancel₀ hMne, mul_one]
  rw [hMz] at hz0
  have hfr : (f : ZMod p) = (r : ZMod p) := by
    linear_combination hz0
  have hmod : f % p = r % p := (ZMod.natCast_eq_natCast_iff' f r p).mp hfr
  rw [Nat.mod_eq_of_lt hr] at hmod
  exact havoid f hf hmod

theorem OMA.solution : OMA.R_oeis_a346675_R1.H2 := by
  intro d hd6 hdeven
  rcases hdeven with ⟨hd2, rfl⟩
  let q₁ : ℕ :=
    if (hd2 + hd2) % 3 ≠ 1 then
      if (hd2 + hd2) % 5 ≠ 3 then 6 else 12
    else
      if (hd2 + hd2) % 5 ≠ 3 then 8 else 14
  let s : ℕ :=
    if (hd2 + hd2) % 3 ≠ 1 then
      if (hd2 + hd2) % 5 ≠ 3 then 6 else 12
    else
      if (hd2 + hd2) % 5 ≠ 3 then 12 else 18
  let F : Finset ℕ := {0, 2, q₁, s, s + 2, q₁ + (hd2 + hd2)}
  have hq1_ge : 6 ≤ q₁ := by dsimp [q₁]; split_ifs <;> omega
  have hs_cond : s = q₁ ∨ q₁ + 4 ≤ s := by dsimp [q₁, s]; split_ifs <;> omega
  have hs_lt : s + 2 < q₁ + (hd2 + hd2) := by dsimp [q₁, s]; split_ifs <;> omega
  have hF_le : ∀ f ∈ F, f ≤ q₁ + (hd2 + hd2) := by
    intro f hf
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hF_card : F.card ≤ 6 := by
    dsimp [F]
    calc ({0, 2, q₁, s, s + 2, q₁ + (hd2 + hd2)} : Finset ℕ).card
        ≤ ({2, q₁, s, s + 2, q₁ + (hd2 + hd2)} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({q₁, s, s + 2, q₁ + (hd2 + hd2)} : Finset ℕ).card + 1 + 1 := by
          gcongr; exact Finset.card_insert_le _ _
      _ ≤ ({s, s + 2, q₁ + (hd2 + hd2)} : Finset ℕ).card + 1 + 1 + 1 := by
          gcongr; exact Finset.card_insert_le _ _
      _ ≤ ({s + 2, q₁ + (hd2 + hd2)} : Finset ℕ).card + 1 + 1 + 1 + 1 := by
          gcongr; exact Finset.card_insert_le _ _
      _ ≤ ({q₁ + (hd2 + hd2)} : Finset ℕ).card + 1 + 1 + 1 + 1 + 1 := by
          gcongr; exact Finset.card_insert_le _ _
      _ = 6 := by simp
  have hF_avoid : ∀ p : ℕ, p.Prime → ∃ r < p, ∀ f ∈ F, f % p ≠ r := by
    intro p hp
    by_cases hp2 : p = 2
    · subst hp2
      refine ⟨1, by omega, fun f hf => ?_⟩
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
      dsimp [q₁, s] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> (try split_ifs) <;> omega
    · by_cases hp3 : p = 3
      · subst hp3
        refine ⟨1, by omega, fun f hf => ?_⟩
        simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
        dsimp [q₁, s] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> (try split_ifs) <;> omega
      · by_cases hp5 : p = 5
        · subst hp5
          by_cases h3 : (hd2 + hd2) % 3 ≠ 1
          · by_cases h5 : (hd2 + hd2) % 5 ≠ 3
            · refine ⟨4, by omega, fun f hf => ?_⟩
              simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
              have hq : q₁ = 6 := by simp [q₁, h3, h5]
              have hs : s = 6 := by simp [s, h3, h5]
              rw [hq, hs] at hf
              rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
            · refine ⟨1, by omega, fun f hf => ?_⟩
              simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
              have hq : q₁ = 12 := by simp [q₁, h3, h5]
              have hs : s = 12 := by simp [s, h3, h5]
              rw [hq, hs] at hf
              rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          · by_cases h5 : (hd2 + hd2) % 5 ≠ 3
            · refine ⟨1, by omega, fun f hf => ?_⟩
              simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
              have hq : q₁ = 8 := by simp [q₁, h3, h5]
              have hs : s = 12 := by simp [s, h3, h5]
              rw [hq, hs] at hf
              rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
            · refine ⟨1, by omega, fun f hf => ?_⟩
              simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
              have hq : q₁ = 14 := by simp [q₁, h3, h5]
              have hs : s = 18 := by simp [s, h3, h5]
              rw [hq, hs] at hf
              rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        · have hp7 : 7 ≤ p := by
            have hge2 := hp.two_le
            have hp4 : p ≠ 4 := fun h => by subst h; norm_num at hp
            have hp6 : p ≠ 6 := fun h => by subst h; norm_num at hp
            omega
          exact exists_avoided_mod_large (lt_of_le_of_lt hF_card (by omega))
  let B : Finset ℕ := (Finset.Ioo 2 (q₁ + (hd2 + hd2))).filter (· ∉ F)
  have hB_le : ∀ x ∈ B, x ≤ q₁ + (hd2 + hd2) := by
    intro x hx
    simp only [B, Finset.mem_filter, Finset.mem_Ioo] at hx
    omega
  have hB_disj : ∀ x ∈ B, x ∉ F := by
    intro x hx
    simp only [B, Finset.mem_filter] at hx
    exact hx.2
  obtain ⟨M, c, hMpos, hMavoid, hBhit⟩ := exists_crt_system hF_le B hB_le hB_disj
  refine ⟨M, c, q₁, s, hMpos, hq1_ge, hs_cond, hs_lt, ?_, ?_⟩
  · intro p hp
    by_cases hpdvd : p ∣ M
    · refine ⟨0, fun f hf => ?_⟩
      simpa using hMavoid p hp hpdvd f hf
    · have hcop : Nat.Coprime M p := (hp.coprime_iff_not_dvd.mpr hpdvd).symm
      obtain ⟨r, hr, havoid⟩ := hF_avoid p hp
      exact exists_k_of_coprime_avoid hp hcop hr havoid
  · intro x hx2 hxlt hxnotF
    have hxB : x ∈ B := by
      simp only [B, Finset.mem_filter, Finset.mem_Ioo]
      exact ⟨⟨hx2, hxlt⟩, hxnotF⟩
    obtain ⟨p, hp, hpM, hpcx⟩ := hBhit x hxB
    have hpleM : p ≤ M := Nat.le_of_dvd hMpos hpM
    exact ⟨p, hp, hpM, hpcx, by omega⟩
