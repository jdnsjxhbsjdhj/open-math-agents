import OMAStatements.S_mo_191589
import Mathlib

open OMA.S_mo_191589

namespace OMAMo191589Proof

private lemma group_part (G k : Type) [Fintype G] [Group G] [DecidableEq G] [CommRing k] :
    (∀ g h : G, deltaProj (k := k) g * deltaProj h = if g = h then deltaProj g else 0) ∧
    (∑ g : G, deltaProj (k := k) g = 1) ∧
    (∀ g h : G, groupConv (deltaProj (k := k) g) (deltaProj h) = deltaProj (g * h)) ∧
    (∀ f g h : G → k, groupConv (groupConv f g) h = groupConv f (groupConv g h)) ∧
    (∀ f : G → k, groupConv (deltaProj 1) f = f ∧ groupConv f (deltaProj 1) = f) ∧
    (∀ g h x : G,
      ((if g * h = x then (1 : ℕ) else 0) = if g⁻¹ * x = h then 1 else 0) ∧
      ((if g * h = x then (1 : ℕ) else 0) = if x * h⁻¹ = g then 1 else 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g h; funext x
    by_cases hgh : g = h
    · subst hgh; simp [deltaProj]; by_cases hxg : x = g <;> simp [hxg]
    · by_cases hxg : x = g
      · subst hxg; simp [deltaProj, hgh]
      · simp [deltaProj, hgh, hxg]
  · funext x
    rw [Finset.sum_apply, Finset.sum_eq_single x]
    · simp [deltaProj]
    · intro g _ hg; simp [deltaProj, Pi.single_apply, hg.symm]
    · intro h; exact absurd (Finset.mem_univ x) h
  · intro g h; funext x
    change ∑ a : G, (Pi.single g (1 : k) : G → k) a * (Pi.single h (1 : k) : G → k) (a⁻¹ * x) =
      (Pi.single (g * h) (1 : k) : G → k) x
    rw [Finset.sum_eq_single g]
    · by_cases hxeq : x = g * h
      · subst hxeq; simp
      · have hne : g⁻¹ * x ≠ h := fun he => hxeq (by rw [← he, mul_inv_cancel_left])
        simp [Pi.single_apply, hxeq, hne]
    · intro a _ ha; simp [Pi.single_apply, ha]
    · intro h'; exact absurd (Finset.mem_univ g) h'
  · intro f g h; funext x
    change ∑ b : G, (∑ a : G, f a * g (a⁻¹ * b)) * h (b⁻¹ * x) =
      ∑ a : G, f a * (∑ c : G, g c * h (c⁻¹ * (a⁻¹ * x)))
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Fintype.sum_equiv (Equiv.mulLeft a⁻¹) _ _ fun b => ?_
    simp only [Equiv.coe_mulLeft, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
  · intro f; constructor
    · funext x
      change ∑ a : G, (Pi.single (1 : G) (1 : k) : G → k) a * f (a⁻¹ * x) = f x
      rw [Finset.sum_eq_single 1]
      · simp
      · intro a _ ha; simp [Pi.single_apply, ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    · funext x
      change ∑ a : G, f a * (Pi.single (1 : G) (1 : k) : G → k) (a⁻¹ * x) = f x
      rw [Finset.sum_eq_single x]
      · simp
      · intro a _ ha
        have hne : a⁻¹ * x ≠ 1 := fun h => ha (inv_mul_eq_one.mp h)
        simp [Pi.single_apply, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  · intro g h x; constructor
    · by_cases h1 : g * h = x
      · have h2 : g⁻¹ * x = h := by rw [← h1, inv_mul_cancel_left]
        simp [h1, h2]
      · have h2 : g⁻¹ * x ≠ h := fun he => h1 (by rw [← he, mul_inv_cancel_left])
        simp [h1, h2]
    · by_cases h1 : g * h = x
      · have h2 : x * h⁻¹ = g := by rw [← h1, mul_inv_cancel_right]
        simp [h1, h2]
      · have h2 : x * h⁻¹ ≠ g := fun he => h1 (by rw [← he, inv_mul_cancel_right])
        simp [h1, h2]

private lemma chebU_monic_deg (k : ℕ) : (chebU k).Monic ∧ (chebU k).natDegree = k := by
  induction k using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 => simp [chebU]
    | 1 => simp [chebU]
    | r + 2 =>
      obtain ⟨hm1, hd1⟩ := ih (r + 1) (by omega)
      obtain ⟨_, hd0⟩ := ih r (by omega)
      change (Polynomial.X * chebU (r + 1) - chebU r).Monic ∧
        (Polynomial.X * chebU (r + 1) - chebU r).natDegree = r + 2
      have hX1 : (Polynomial.X * chebU (r + 1)).Monic := Polynomial.monic_X.mul hm1
      have hX1d : (Polynomial.X * chebU (r + 1)).natDegree = r + 2 := by
        rw [Polynomial.monic_X.natDegree_mul hm1, Polynomial.natDegree_X, hd1]; omega
      have hlt : (chebU r).degree < (Polynomial.X * chebU (r + 1)).degree :=
        Polynomial.degree_lt_degree (by rw [hd0, hX1d]; omega)
      refine ⟨hX1.sub_of_left hlt, ?_⟩
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt
        (show (chebU r).natDegree < (Polynomial.X * chebU (r + 1)).natDegree by
          rw [hd0, hX1d]; omega), hX1d]

private lemma chebU_X_mul (k : ℕ) :
    Polynomial.X * chebU k =
      if k = 0 then chebU 1 else chebU (k + 1) + chebU (k - 1) := by
  cases k with
  | zero => simp [chebU]
  | succ m =>
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    change Polynomial.X * chebU (m + 1) = (Polynomial.X * chebU (m + 1) - chebU m) + chebU m
    ring

private lemma chebU_mul (i j : ℕ) :
    chebU i * chebU j = ∑ r ∈ Finset.range (min i j + 1), chebU (i + j - 2 * r) := by
  have hgen : ∀ m : ℕ, ∀ i j : ℕ, min i j = m →
      chebU i * chebU j = ∑ r ∈ Finset.range (m + 1), chebU (i + j - 2 * r) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro i j hm
      wlog hle : i ≤ j generalizing i j
      · rw [mul_comm, this j i (by rwa [min_comm]) (by omega)]
        congr 1; funext r; rw [add_comm]
      have hi : i = m := by rw [← hm, min_eq_left hle]
      subst hi
      cases i with
      | zero => simp [chebU]
      | succ k =>
        cases k with
        | zero =>
          change Polynomial.X * chebU j = ∑ r ∈ Finset.range 2, chebU (1 + j - 2 * r)
          rw [chebU_X_mul, if_neg (by omega), Finset.sum_range_succ, Finset.sum_range_one]
          simp [show 1 + j = j + 1 by omega, show 1 + j - 2 = j - 1 by omega]
        | succ t =>
          have hrec : chebU (t + 2) = Polynomial.X * chebU (t + 1) - chebU t := rfl
          rw [hrec, sub_mul, mul_assoc]
          have h1 : chebU (t + 1) * chebU j =
              ∑ r ∈ Finset.range (t + 2), chebU (t + 1 + j - 2 * r) :=
            ih (t + 1) (by omega) (t + 1) j (min_eq_left (by omega))
          have h2 : chebU t * chebU j =
              ∑ r ∈ Finset.range (t + 1), chebU (t + j - 2 * r) :=
            ih t (by omega) t j (min_eq_left (by omega))
          rw [h1, h2, Finset.mul_sum]
          have hstep : ∀ r ∈ Finset.range (t + 2),
              Polynomial.X * chebU (t + 1 + j - 2 * r) =
              chebU (t + 2 + j - 2 * r) + chebU (t + j - 2 * r) := by
            intro r hr
            have hrb : r < t + 2 := Finset.mem_range.mp hr
            have hpos : t + 1 + j - 2 * r ≠ 0 := by
              have : t + 2 ≤ j := hle; omega
            rw [chebU_X_mul, if_neg hpos]
            have : t + 2 ≤ j := hle
            rw [show t + 1 + j - 2 * r + 1 = t + 2 + j - 2 * r by omega,
              show t + 1 + j - 2 * r - 1 = t + j - 2 * r by omega]
          rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
          rw [Finset.sum_range_succ (fun r => chebU (t + j - 2 * r)) (t + 1)]
          have hlast : chebU (t + j - 2 * (t + 1)) = chebU (t + 2 + j - 2 * (t + 2)) := by
            congr 1; omega
          have hcancel : (∑ r ∈ Finset.range (t + 2), chebU (t + 2 + j - 2 * r)) +
              (∑ r ∈ Finset.range (t + 1), chebU (t + j - 2 * r) + chebU (t + j - 2 * (t + 1))) -
              ∑ r ∈ Finset.range (t + 1), chebU (t + j - 2 * r) =
              ∑ r ∈ Finset.range (t + 2), chebU (t + 2 + j - 2 * r) + chebU (t + 2 + j - 2 * (t + 2)) := by
            rw [hlast]; abel
          rw [hcancel, ← Finset.sum_range_succ]
  exact hgen (min i j) i j rfl

private lemma chebU_reflect (n : ℕ) (hn : 1 ≤ n) :
    let q := Ideal.Quotient.mk (Ideal.span ({chebU n} : Set (Polynomial ℤ)))
    ∀ d : ℕ, d ≤ n → q (chebU (n + d)) = -q (chebU (n - d)) ∨ d = 0 := by
  intro q d hd
  by_cases h0 : d = 0
  · exact Or.inr h0
  · left
    induction d using Nat.strongRecOn with
    | ind m ih =>
      match m with
      | 0 => exact absurd rfl h0
      | 1 =>
        have hrel : chebU (n + 1) = Polynomial.X * chebU n - chebU (n - 1) := by
          cases n with
          | zero => omega
          | succ k => rfl
        have hqn : q (chebU n) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
        rw [hrel, map_sub, map_mul, hqn, mul_zero, zero_sub]
      | r + 2 =>
        have hr1 : q (chebU (n + (r + 1))) = -q (chebU (n - (r + 1))) :=
          ih (r + 1) (by omega) (by omega) (by omega)
        have hr0 : q (chebU (n + r)) = -q (chebU (n - r)) := by
          by_cases hrz : r = 0
          · subst hrz
            have hqn : q (chebU n) = 0 :=
              Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
            simp [hqn]
          · exact ih r (by omega) (by omega) hrz
        have hrec1 : chebU (n + (r + 2)) = Polynomial.X * chebU (n + (r + 1)) - chebU (n + r) := by
          change chebU ((n + r) + 2) = Polynomial.X * chebU ((n + r) + 1) - chebU (n + r); rfl
        have hrec2 : chebU (n - r) = Polynomial.X * chebU (n - (r + 1)) - chebU (n - (r + 2)) := by
          have : n - r = (n - (r + 2)) + 2 := by omega
          have : n - (r + 1) = (n - (r + 2)) + 1 := by omega
          rw [show n - r = (n - (r + 2)) + 2 by omega, show n - (r + 1) = (n - (r + 2)) + 1 by omega]
          rfl
        rw [hrec1, map_sub, map_mul, hr1, hr0, hrec2, map_sub, map_mul]; ring

private lemma chebU_basis (n : ℕ) (hn : 1 ≤ n) :
    let q := Ideal.Quotient.mk (Ideal.span ({chebU n} : Set (Polynomial ℤ)))
    ∃ e : AnFusion n ≃ₗ[ℤ] (Fin n → ℤ), ∀ i : Fin n, e.symm (Pi.single i 1) = q (chebU i.val) := by
  intro q
  let I : Ideal (Polynomial ℤ) := Ideal.span ({chebU n} : Set (Polynomial ℤ))
  let fromF : (Fin n → ℤ) →ₗ[ℤ] AnFusion n :=
    { toFun := fun v => q (∑ i : Fin n, v i • chebU i.val)
      map_add' := fun u v => by
        rw [← map_add]; congr 1
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        change q _ = c • q _
        rw [show c • q (∑ i : Fin n, v i • chebU i.val) =
          q (c • ∑ i : Fin n, v i • chebU i.val) from rfl]
        congr 1; rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => by simp [mul_smul] }
  have hfromF_single : ∀ i : Fin n, fromF (Pi.single i 1) = q (chebU i.val) := fun i => by
    change q (∑ j : Fin n, (Pi.single i (1 : ℤ) : Fin n → ℤ) j • chebU j.val) = q (chebU i.val)
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Pi.single_apply, hj]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hdeg_lt : ∀ v : Fin n → ℤ, v ≠ 0 →
      (∑ i : Fin n, v i • chebU i.val).natDegree < n ∧ (∑ i : Fin n, v i • chebU i.val) ≠ 0 := by
    intro v hv
    let S : Finset (Fin n) := Finset.univ.filter fun i => v i ≠ 0
    have hSne : S.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      apply hv; funext i
      by_contra hvi
      have : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi⟩
      rw [h] at this; exact absurd this (Finset.notMem_empty i)
    let m : Fin n := S.max' hSne
    have hvm : v m ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
    have hsum_eq : ∑ i : Fin n, v i • chebU i.val =
        v m • chebU m.val + ∑ i ∈ S.erase m, v i • chebU i.val := by
      rw [← Finset.sum_subset (s₁ := S) (Finset.subset_univ _)]
      · exact (Finset.add_sum_erase S (fun i => v i • chebU i.val) (Finset.max'_mem S hSne)).symm
      · intro i _ hi
        have : v i = 0 := by
          by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
        simp [this]
    have htop_deg : (v m • chebU m.val).natDegree = m.val := by
      rw [Polynomial.natDegree_smul_of_smul_regular _ (fun x y h => mul_left_cancel₀ hvm h)]
      exact (chebU_monic_deg m.val).2
    have htop_ne : v m • chebU m.val ≠ 0 := fun h => by
      have hc := congr_arg (fun p : Polynomial ℤ => p.coeff m.val) h
      rw [Polynomial.coeff_smul,
        show (chebU m.val).coeff m.val = 1 by
          have := (chebU_monic_deg m.val).1.coeff_natDegree
          rwa [(chebU_monic_deg m.val).2] at this,
        Polynomial.coeff_zero, smul_eq_mul, mul_one] at hc
      exact hvm hc
    have hrest_deg : (∑ i ∈ S.erase m, v i • chebU i.val).degree < (v m • chebU m.val).degree := by
      rw [Polynomial.degree_eq_natDegree htop_ne, htop_deg]
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe m.val)).mpr fun i hi => ?_
      have hmem := Finset.mem_erase.mp hi
      have hlt : i.val < m.val :=
        lt_of_le_of_ne (Finset.le_max' S i hmem.2) (fun he => hmem.1 (Fin.ext he))
      by_cases hz : v i • chebU i.val = 0
      · rw [hz, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
      · refine lt_of_le_of_lt (Polynomial.degree_smul_le _ _) ?_
        rw [Polynomial.degree_eq_natDegree (chebU_monic_deg i.val).1.ne_zero,
          (chebU_monic_deg i.val).2]
        exact WithBot.coe_lt_coe.mpr hlt
    rw [hsum_eq]
    have hdeg_sum : (v m • chebU m.val + ∑ i ∈ S.erase m, v i • chebU i.val).degree = m.val := by
      rw [Polynomial.degree_add_eq_left_of_degree_lt hrest_deg,
        Polynomial.degree_eq_natDegree htop_ne, htop_deg]
    refine ⟨?_, ?_⟩
    · have hne : v m • chebU m.val + ∑ i ∈ S.erase m, v i • chebU i.val ≠ 0 := by
        intro h; rw [h, Polynomial.degree_zero] at hdeg_sum; exact WithBot.bot_ne_coe hdeg_sum
      have := Polynomial.degree_eq_natDegree hne
      rw [hdeg_sum] at this
      have hnd : (v m • chebU m.val + ∑ i ∈ S.erase m, v i • chebU i.val).natDegree = m.val :=
        WithBot.coe_injective this.symm
      rw [hnd]; exact m.isLt
    · intro h; rw [h, Polynomial.degree_zero] at hdeg_sum; exact WithBot.bot_ne_coe hdeg_sum
  have hinj : Function.Injective fromF := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hne
    obtain ⟨hlt, hp_ne⟩ := hdeg_lt v hne
    change Ideal.Quotient.mk I (∑ i : Fin n, v i • chebU i.val) = 0 at hv
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hv
    rcases hv with ⟨r, hr⟩
    have hr_ne : r ≠ 0 := fun h => hp_ne (by rw [hr, h, mul_zero])
    have hdeg_eq : (∑ i : Fin n, v i • chebU i.val).natDegree = n + r.natDegree := by
      rw [hr, (chebU_monic_deg n).1.natDegree_mul' hr_ne, (chebU_monic_deg n).2]
    omega
  have hsurj : Function.Surjective fromF := by
    have hpoly : ∀ d : ℕ, ∀ p : Polynomial ℤ, p.natDegree ≤ d →
        ∃ v : Fin n → ℤ, q (∑ i : Fin n, v i • chebU i.val) = q p := by
      intro d
      induction d using Nat.strongRecOn with
      | ind d ih =>
        intro p hp
        by_cases hlt : p.natDegree < n
        · by_cases hz : p = 0
          · exact ⟨0, by simp [hz]⟩
          · let m : Fin n := ⟨p.natDegree, hlt⟩
            let c : ℤ := p.leadingCoeff
            let p' : Polynomial ℤ := p - c • chebU m.val
            have hdeg' : p'.natDegree < p.natDegree ∨ p' = 0 := by
              by_cases h0 : p' = 0
              · exact Or.inr h0
              · left
                have hcoeff : p'.coeff p.natDegree = 0 := by
                  change (p - c • chebU m.val).coeff p.natDegree = 0
                  rw [Polynomial.coeff_sub, Polynomial.coeff_smul, smul_eq_mul,
                    show (chebU m.val).coeff p.natDegree = 1 by
                      have := (chebU_monic_deg m.val).1.coeff_natDegree
                      rwa [(chebU_monic_deg m.val).2] at this,
                    mul_one, Polynomial.coeff_natDegree, sub_self]
                have hle : p'.natDegree ≤ p.natDegree :=
                  le_trans (Polynomial.natDegree_sub_le _ _)
                    (max_le le_rfl (by
                      refine le_trans (Polynomial.natDegree_smul_le _ _) ?_
                      rw [(chebU_monic_deg m.val).2]))
                exact lt_of_le_of_ne hle (fun he => by
                  have hlc : p'.coeff p'.natDegree = 0 := he ▸ hcoeff
                  exact Polynomial.leadingCoeff_ne_zero.mpr h0 hlc)
            rcases hdeg' with hlt' | hz'
            · obtain ⟨v', hv'⟩ := ih p'.natDegree (lt_of_lt_of_le hlt' hp) p' le_rfl
              refine ⟨v' + Pi.single m c, ?_⟩
              have : ∑ i : Fin n, ((v' + Pi.single m c : Fin n → ℤ) i) • chebU i.val =
                  (∑ i : Fin n, v' i • chebU i.val) + c • chebU m.val := by
                simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
                congr 1; rw [Finset.sum_eq_single m]
                · simp
                · intro i _ hi; simp [Pi.single_apply, hi]
                · intro h; exact absurd (Finset.mem_univ m) h
              rw [this, map_add, hv', show p' = p - c • chebU m.val from rfl, map_sub, sub_add_cancel]
            · refine ⟨Pi.single m c, ?_⟩
              have : ∑ i : Fin n, (Pi.single m c : Fin n → ℤ) i • chebU i.val = c • chebU m.val := by
                rw [Finset.sum_eq_single m]
                · simp
                · intro i _ hi; simp [Pi.single_apply, hi]
                · intro h; exact absurd (Finset.mem_univ m) h
              rw [this, (sub_eq_zero.mp hz').symm]
        · have hge : n ≤ p.natDegree := by omega
          let k : ℕ := p.natDegree - n
          let c : ℤ := p.leadingCoeff
          let red : Polynomial ℤ := p - Polynomial.C c * Polynomial.X ^ k * chebU n
          have hqeq : q red = q p := by
            have hqn : q (chebU n) = 0 :=
              Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
            simp [red, map_sub, map_mul, hqn]
          by_cases hred0 : red = 0
          · exact ⟨0, by rw [← hqeq, hred0]; simp⟩
          · have hdeg_sub : (Polynomial.C c * Polynomial.X ^ k * chebU n).natDegree = p.natDegree := by
              have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (fun hz => by
                rw [hz, Polynomial.natDegree_zero] at hge; omega)
              have h1 : (Polynomial.C c * Polynomial.X ^ k).natDegree = k := by
                rw [Polynomial.natDegree_C_mul hc, Polynomial.natDegree_X_pow]
              rw [Polynomial.natDegree_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr hc) (pow_ne_zero k Polynomial.X_ne_zero))
                  (chebU_monic_deg n).1.ne_zero, h1, (chebU_monic_deg n).2]; omega
            have hcoeff : red.coeff p.natDegree = 0 := by
              change (p - Polynomial.C c * Polynomial.X ^ k * chebU n).coeff p.natDegree = 0
              rw [Polynomial.coeff_sub, Polynomial.coeff_natDegree, mul_assoc,
                Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
              rw [if_pos (by omega), show p.natDegree - k = n by omega,
                show (chebU n).coeff n = 1 by
                  have := (chebU_monic_deg n).1.coeff_natDegree
                  rwa [(chebU_monic_deg n).2] at this,
                mul_one, sub_self]
            have hle : red.natDegree ≤ p.natDegree :=
              le_trans (Polynomial.natDegree_sub_le _ _) (max_le le_rfl (le_of_eq hdeg_sub))
            have hlt' : red.natDegree < p.natDegree := lt_of_le_of_ne hle fun he => by
              have hlc : red.leadingCoeff = 0 := by rw [Polynomial.leadingCoeff, he, hcoeff]
              exact Polynomial.leadingCoeff_ne_zero.mpr hred0 hlc
            obtain ⟨v, hv⟩ := ih red.natDegree (lt_of_lt_of_le hlt' hp) red le_rfl
            exact ⟨v, hv.trans hqeq⟩
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact hpoly p.natDegree p le_rfl
  let eqv := LinearEquiv.ofBijective fromF ⟨hinj, hsurj⟩
  exact ⟨eqv.symm, hfromF_single⟩

private lemma chebU_an_fusion (n : ℕ) (hn : 1 ≤ n) :
    let q := Ideal.Quotient.mk (Ideal.span ({chebU n} : Set (Polynomial ℤ)))
    (∃ e : AnFusion n ≃ₗ[ℤ] (Fin n → ℤ), ∀ i : Fin n, e.symm (Pi.single i 1) = q (chebU i.val)) ∧
    (∀ i j : Fin n, q (chebU i.val) * q (chebU j.val) =
      ∑ k : Fin n, (anFusionCoeff n i.val j.val k.val : ℤ) • q (chebU k.val)) ∧
    (∀ i j k : ℕ, anFusionCoeff n i j k = anFusionCoeff n i k j ∧
      anFusionCoeff n i j k = anFusionCoeff n j k i) := by
  intro q
  refine ⟨chebU_basis n hn, ?_, ?_⟩
  · intro i j
    have hqn : q (chebU n) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    have hrefl : ∀ m : ℕ, n ≤ m → m ≤ 2 * n → q (chebU m) = -q (chebU (2 * n - m)) := by
      intro m hnm hm2
      by_cases heq : m = n
      · subst heq; simp [show 2 * m - m = m by omega, hqn]
      · have h := chebU_reflect n hn (m - n) (by omega)
        rcases h with h1 | h0
        · rw [show n + (m - n) = m by omega, show n - (m - n) = 2 * n - m by omega] at h1
          exact h1
        · omega
    rw [← map_mul, chebU_mul, map_sum]
    let S : Finset ℕ := Finset.range (min i.val j.val + 1)
    let keep : Finset ℕ := S.filter fun r => i.val + j.val + (i.val + j.val - 2 * r) < 2 * n - 1
    let drop : Finset ℕ := S.filter fun r => ¬ (i.val + j.val + (i.val + j.val - 2 * r) < 2 * n - 1)
    have hsplit : ∑ r ∈ S, q (chebU (i.val + j.val - 2 * r)) =
        (∑ r ∈ keep, q (chebU (i.val + j.val - 2 * r))) +
        (∑ r ∈ drop, q (chebU (i.val + j.val - 2 * r))) :=
      (Finset.sum_filter_add_sum_filter_not S _ _).symm
    have hdrop0 : ∑ r ∈ drop, q (chebU (i.val + j.val - 2 * r)) = 0 := by
      refine Finset.sum_involution (fun r _ => i.val + j.val - n - r) ?_ ?_ ?_ ?_
      · intro r hr
        have hmem := Finset.mem_filter.mp hr
        have hrb : r ≤ min i.val j.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem.1)
        have hge : 2 * n - 1 ≤ i.val + j.val + (i.val + j.val - 2 * r) := by omega
        by_cases hmid : i.val + j.val - 2 * r = n
        · have heq : i.val + j.val - n - r = r := by omega
          rw [heq, hmid, hqn, add_zero]
        · have hk_le : i.val + j.val - 2 * r ≤ 2 * n := by omega
          have hk'_eq : i.val + j.val - 2 * (i.val + j.val - n - r) = 2 * n - (i.val + j.val - 2 * r) := by omega
          rw [hk'_eq]
          by_cases hlt : n < i.val + j.val - 2 * r
          · rw [hrefl (i.val + j.val - 2 * r) (le_of_lt hlt) hk_le, neg_add_cancel]
          · have hlt' : n < 2 * n - (i.val + j.val - 2 * r) := by omega
            have hle' : 2 * n - (i.val + j.val - 2 * r) ≤ 2 * n := by omega
            have hinv := hrefl (2 * n - (i.val + j.val - 2 * r)) (le_of_lt hlt') hle'
            rw [show 2 * n - (2 * n - (i.val + j.val - 2 * r)) = i.val + j.val - 2 * r by omega] at hinv
            rw [hinv, add_neg_cancel]
      · intro r hr hne
        have hmem := Finset.mem_filter.mp hr
        have hrb : r ≤ min i.val j.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem.1)
        have hge : 2 * n - 1 ≤ i.val + j.val + (i.val + j.val - 2 * r) := by omega
        by_cases hmid : i.val + j.val - 2 * r = n
        · exfalso; exact hne (by rw [hmid, hqn])
        · intro hzero; omega
      · intro r hr
        have hmem := Finset.mem_filter.mp hr
        have hrb : r ≤ min i.val j.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem.1)
        have hge : 2 * n - 1 ≤ i.val + j.val + (i.val + j.val - 2 * r) := by omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        omega
      · intro r hr
        have hmem := Finset.mem_filter.mp hr
        have hrb : r ≤ min i.val j.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem.1)
        have hge : 2 * n - 1 ≤ i.val + j.val + (i.val + j.val - 2 * r) := by omega
        omega
    rw [hsplit, hdrop0, add_zero]
    symm
    let K : Finset (Fin n) := Finset.univ.filter fun k =>
      i.val ≤ j.val + k.val ∧ j.val ≤ i.val + k.val ∧ k.val ≤ i.val + j.val ∧
      i.val + j.val + k.val < 2 * n - 1 ∧ (i.val + j.val + k.val) % 2 = 0
    have hRHS : ∑ k : Fin n, (anFusionCoeff n i.val j.val k.val : ℤ) • q (chebU k.val) =
        ∑ k ∈ K, q (chebU k.val) := by
      rw [← Finset.sum_subset (s₁ := K) (Finset.subset_univ _)]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hcond := (Finset.mem_filter.mp hk).2
        simp [anFusionCoeff, hcond]
      · intro k _ hk
        have hcond : ¬ (i.val ≤ j.val + k.val ∧ j.val ≤ i.val + k.val ∧ k.val ≤ i.val + j.val ∧
            i.val + j.val + k.val < 2 * n - 1 ∧ (i.val + j.val + k.val) % 2 = 0) :=
          fun h => hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
        simp [anFusionCoeff, hcond]
    rw [hRHS]
    refine Finset.sum_bij (fun (k : Fin n) _ => (i.val + j.val - k.val) / 2) ?_ ?_ ?_ ?_
    · intro k hk
      have hcond := (Finset.mem_filter.mp hk).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
    · intro k1 hk1 k2 hk2 heq
      have h1 := (Finset.mem_filter.mp hk1).2
      have h2 := (Finset.mem_filter.mp hk2).2
      exact Fin.ext (by omega)
    · intro r hr
      have hmem := Finset.mem_filter.mp hr
      have hrb : r ≤ min i.val j.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem.1)
      have hlt : i.val + j.val + (i.val + j.val - 2 * r) < 2 * n - 1 := hmem.2
      refine ⟨⟨i.val + j.val - 2 * r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, ?_⟩
      dsimp only; omega
    · intro k hk
      have hcond := (Finset.mem_filter.mp hk).2
      congr 2; omega
  · intro i j k; constructor <;> (unfold anFusionCoeff; split_ifs <;> first | rfl | (exfalso; omega))

private lemma chebU_part :
    (∀ k : ℕ, (chebU k).Monic ∧ (chebU k).natDegree = k) ∧
    (∀ i j : ℕ, chebU i * chebU j = ∑ r ∈ Finset.range (min i j + 1), chebU (i + j - 2 * r)) ∧
    (∀ n : ℕ, 1 ≤ n →
      let q := Ideal.Quotient.mk (Ideal.span ({chebU n} : Set (Polynomial ℤ)))
      (∃ e : AnFusion n ≃ₗ[ℤ] (Fin n → ℤ), ∀ i : Fin n, e.symm (Pi.single i 1) = q (chebU i.val)) ∧
      (∀ i j : Fin n, q (chebU i.val) * q (chebU j.val) =
        ∑ k : Fin n, (anFusionCoeff n i.val j.val k.val : ℤ) • q (chebU k.val)) ∧
      (∀ i j k : ℕ, anFusionCoeff n i j k = anFusionCoeff n i k j ∧
        anFusionCoeff n i j k = anFusionCoeff n j k i)) ∧
    (let q := Ideal.Quotient.mk (Ideal.span ({chebU 4} : Set (Polynomial ℤ)))
     q (chebU 2) * q (chebU 2) = q (chebU 2) + q (chebU 0)) := by
  refine ⟨chebU_monic_deg, chebU_mul, chebU_an_fusion, ?_⟩
  intro q
  have h := (chebU_an_fusion 4 (by omega)).2.1 ⟨2, by omega⟩ ⟨2, by omega⟩
  simpa [Fin.sum_univ_four, anFusionCoeff, add_comm] using h

end OMAMo191589Proof

theorem OMA.solution : type_of% @OMA.S_mo_191589.main :=
  ⟨OMAMo191589Proof.group_part, OMAMo191589Proof.chebU_part⟩
