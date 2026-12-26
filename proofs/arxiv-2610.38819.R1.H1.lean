import OMAReductions.R_arxiv_2610_38819_R1
import Mathlib

-- Credit: @longvvy

namespace OMA.P_arxiv_2610_38819_R1_H1

private lemma sum_zmod_eq_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∑ y : ZMod p, y = 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hp_le : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have hp_ge : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  have hneg : ∑ y : ZMod p, -y = ∑ y : ZMod p, y :=
    Equiv.sum_comp (Equiv.neg (ZMod p)) (fun y => y)
  have htwo : (2 : ZMod p) * ∑ y : ZMod p, y = 0 := by
    rw [two_mul]
    calc
      (∑ y : ZMod p, y) + ∑ y : ZMod p, y
          = (∑ y : ZMod p, y) + ∑ y : ZMod p, -y := by rw [hneg]
      _ = ∑ y : ZMod p, (y + -y) := by rw [← Finset.sum_add_distrib]
      _ = 0 := by simp
  exact (mul_eq_zero.mp htwo).resolve_left h2

private lemma exists_pow_sum_ne_zero {p : ℕ} [Fact p.Prime] (W : Finset (ZMod p))
    (hW_ne : W.Nonempty) (hW_zero : (0 : ZMod p) ∉ W) (hW_lt : W.card < p) :
    ∃ m, 1 ≤ m ∧ m ≤ W.card ∧ ∑ u ∈ W, u ^ m ≠ 0 := by
  by_contra! hall
  let P : Polynomial (ZMod p) := ∏ u ∈ W, (Polynomial.X - Polynomial.C u)
  have hdeg : P.natDegree ≤ W.card := by
    calc
      P.natDegree ≤ ∑ u ∈ W, (Polynomial.X - Polynomial.C u).natDegree :=
        Polynomial.natDegree_prod_le W _
      _ ≤ ∑ _u ∈ W, 1 := by
        apply Finset.sum_le_sum
        intro u _
        exact Polynomial.natDegree_X_sub_C_le u
      _ = W.card := by simp
  have hsum_eval : ∑ u ∈ W, P.eval u = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero hu (by simp)
  have hsum_expand : ∑ u ∈ W, P.eval u =
      (∑ m ∈ Finset.range W.card, P.coeff (m + 1) * ∑ u ∈ W, u ^ (m + 1)) +
        (W.card : ZMod p) * P.coeff 0 := by
    have heval_eq : ∀ u : ZMod p, P.eval u =
        (∑ m ∈ Finset.range W.card, P.coeff (m + 1) * u ^ (m + 1)) + P.coeff 0 := by
      intro u
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
      rw [Finset.sum_range_succ']
      simp
    simp_rw [heval_eq, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
  have hvan : ∑ m ∈ Finset.range W.card, P.coeff (m + 1) * ∑ u ∈ W, u ^ (m + 1) = 0 := by
    apply Finset.sum_eq_zero
    intro m hm
    rw [Finset.mem_range] at hm
    rw [hall (m + 1) (by omega) (by omega), mul_zero]
  rw [hvan, zero_add, hsum_eval] at hsum_expand
  have hcard_ne : (W.card : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ W.card := (ZMod.natCast_eq_zero_iff W.card p).mp h
    exact absurd (Nat.le_of_dvd hW_ne.card_pos hdvd) (not_le.mpr hW_lt)
  have hcoeff0_ne : P.coeff 0 ≠ 0 := by
    have h0 : P.coeff 0 = P.eval 0 := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.sum_range_succ']
      simp
    rw [h0, Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun u hu => ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub,
      neg_ne_zero]
    intro h0
    exact hW_zero (h0 ▸ hu)
  exact mul_ne_zero hcard_ne hcoeff0_ne hsum_expand.symm

private noncomputable def interpPoly {p : ℕ} [Fact p.Prime] (π : Equiv.Perm (ZMod p)) :
    Polynomial (ZMod p) :=
  ∑ a : ZMod p, Polynomial.C (π a) * (1 - (Polynomial.X - Polynomial.C a) ^ (p - 1))

private lemma interpPoly_eval {p : ℕ} [Fact p.Prime] (π : Equiv.Perm (ZMod p)) (x : ZMod p) :
    (interpPoly π).eval x = π x := by
  rw [interpPoly, Polynomial.eval_finsetSum]
  rw [Finset.sum_eq_single x]
  · have hp1 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt
    simp [zero_pow hp1]
  · intro a _ hax
    have hxa : x - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hax)
    simp [ZMod.pow_card_sub_one_eq_one hxa]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

private lemma interpPoly_natDegree_le {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (π : Equiv.Perm (ZMod p)) : (interpPoly π).natDegree ≤ p - 2 := by
  have hp3 : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    omega
  have hdeg_le : (interpPoly π).natDegree ≤ p - 1 := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun a _ => ?_⟩
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    calc
      ((Polynomial.X - Polynomial.C a) ^ (p - 1)).natDegree
          ≤ (p - 1) * (Polynomial.X - Polynomial.C a).natDegree :=
        Polynomial.natDegree_pow_le
      _ = p - 1 := by rw [Polynomial.natDegree_X_sub_C, mul_one]
  have hcoeff_top : (interpPoly π).coeff (p - 1) = 0 := by
    rw [interpPoly, Polynomial.finsetSum_coeff]
    have hterm : ∀ a : ZMod p,
        (Polynomial.C (π a) * (1 - (Polynomial.X - Polynomial.C a) ^ (p - 1))).coeff (p - 1) =
          -(π a) := by
      intro a
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_one]
      have hp1_ne : p - 1 ≠ 0 := by omega
      rw [if_neg hp1_ne]
      have hmon : ((Polynomial.X - Polynomial.C a) ^ (p - 1)).Monic :=
        (Polynomial.monic_X_sub_C a).pow (p - 1)
      have hdeg_pow : ((Polynomial.X - Polynomial.C a) ^ (p - 1)).natDegree = p - 1 := by
        rw [Polynomial.Monic.natDegree_pow (Polynomial.monic_X_sub_C a),
          Polynomial.natDegree_X_sub_C, mul_one]
      have htop : ((Polynomial.X - Polynomial.C a) ^ (p - 1)).coeff (p - 1) = 1 := by
        have h1 := hmon.coeff_natDegree
        rwa [hdeg_pow] at h1
      rw [htop]
      ring
    simp_rw [hterm, Finset.sum_neg_distrib]
    rw [Equiv.sum_comp π (fun y => y), sum_zmod_eq_zero hp2, neg_zero]
  by_contra hlt
  push Not at hlt
  have hdeg_eq : (interpPoly π).natDegree = p - 1 := by omega
  have hlc : (interpPoly π).leadingCoeff = 0 := by
    rw [Polynomial.leadingCoeff, hdeg_eq, hcoeff_top]
  have hzero : interpPoly π = 0 := Polynomial.leadingCoeff_eq_zero.mp hlc
  rw [hzero, Polynomial.natDegree_zero] at hdeg_eq
  omega

private lemma interpPoly_natDegree_pos {p : ℕ} [Fact p.Prime] (π : Equiv.Perm (ZMod p)) :
    1 ≤ (interpPoly π).natDegree := by
  by_contra h
  have h0 : (interpPoly π).natDegree = 0 := by omega
  have hC := Polynomial.eq_C_of_natDegree_eq_zero h0
  have h01 : π 0 = π 1 := by
    rw [← interpPoly_eval π 0, ← interpPoly_eval π 1, hC]
    simp
  exact zero_ne_one (π.injective h01)

private lemma coeff_X_add_C_pow {R : Type*} [CommSemiring R] (u : R) (d t : ℕ) :
    ((Polynomial.X + Polynomial.C u) ^ d).coeff t =
      if t ≤ d then u ^ (d - t) * (d.choose t : R) else 0 := by
  rw [add_pow, Polynomial.finsetSum_coeff]
  have hterm : ∀ i : ℕ,
      (Polynomial.X ^ i * Polynomial.C u ^ (d - i) * (d.choose i : Polynomial R)).coeff t =
        if i = t then u ^ (d - i) * (d.choose i : R) else 0 := by
    intro i
    rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_X_pow_mul']
    by_cases hti : i ≤ t
    · rw [if_pos hti, Polynomial.coeff_C]
      by_cases hit : i = t
      · subst hit; simp
      · have hne : t - i ≠ 0 := by omega
        rw [if_neg hne, if_neg hit]
    · rw [if_neg hti, if_neg (by omega)]
  simp_rw [hterm]
  by_cases htd : t ≤ d
  · rw [if_pos htd, Finset.sum_ite_eq' (Finset.range (d + 1)) t,
      if_pos (Finset.mem_range.mpr (Nat.lt_succ_of_le htd))]
  · rw [if_neg htd, Finset.sum_ite_eq' (Finset.range (d + 1)) t,
      if_neg (by simp [Finset.mem_range]; omega)]

private lemma coeff_comp_X_add_C {R : Type*} [CommSemiring R] (h : Polynomial R) (u : R)
    (D t : ℕ) (hD : h.natDegree ≤ D) :
    (h.comp (Polynomial.X + Polynomial.C u)).coeff t =
      ∑ d ∈ Finset.range (D + 1),
        if t ≤ d then h.coeff d * (d.choose t : R) * u ^ (d - t) else 0 := by
  have hsum : h = ∑ d ∈ Finset.range (D + 1), Polynomial.C (h.coeff d) * Polynomial.X ^ d := by
    ext k
    rw [Polynomial.finsetSum_coeff]
    by_cases hk : k ≤ D
    · rw [Finset.sum_eq_single k]
      · simp
      · intro d _ hdk
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Ne.symm hdk), mul_zero]
      · intro hnk; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnk
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      symm
      apply Finset.sum_eq_zero
      intro d hd
      rw [Finset.mem_range] at hd
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
  conv_lhs => rw [hsum]
  change ((Polynomial.compRingHom (Polynomial.X + Polynomial.C u)) _).coeff t = _
  rw [map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun d _ => ?_
  change ((Polynomial.C (h.coeff d) * Polynomial.X ^ d).comp
    (Polynomial.X + Polynomial.C u)).coeff t = _
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
    Polynomial.coeff_C_mul, coeff_X_add_C_pow]
  split_ifs <;> ring

private lemma poly_eq_of_eval_eq_zmod {p : ℕ} [Fact p.Prime] (P Q : Polynomial (ZMod p))
    (hP : P.natDegree < p) (hQ : Q.natDegree < p)
    (heval : ∀ x : ZMod p, P.eval x = Q.eval x) : P = Q := by
  apply sub_eq_zero.mp
  by_contra hne
  have hdeg : (P - Q).natDegree < p := by
    exact lt_of_le_of_lt (Polynomial.natDegree_sub_le P Q) (max_lt hP hQ)
  have hroots : ∀ x : ZMod p, x ∈ (P - Q).roots := by
    intro x
    rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def, Polynomial.eval_sub, heval x, sub_self]
  have hsub : (Finset.univ : Finset (ZMod p)).val ⊆ (P - Q).roots := by
    intro x _
    exact hroots x
  have hnodup : (Finset.univ : Finset (ZMod p)).val.Nodup := (Finset.univ : Finset (ZMod p)).nodup
  have hcard_le : p ≤ (P - Q).roots.card := by
    calc
      p = Fintype.card (ZMod p) := (ZMod.card p).symm
      _ = (Finset.univ : Finset (ZMod p)).val.card := rfl
      _ ≤ (P - Q).roots.card := Multiset.card_le_card (Multiset.le_iff_subset hnodup |>.mpr hsub)
  have hcard_roots : (P - Q).roots.card ≤ (P - Q).natDegree := Polynomial.card_roots' (P - Q)
  omega

/-- Peter Müller's elementary polynomial lemma (Arch. Math. 2005):
any permutation of `ZMod p` preserving a nonempty proper difference set in `(ZMod p) \ {0}`
is affine linear. -/
private lemma affine_of_preserves_diff_set {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (U : Finset (ZMod p)) (hU_ne : U.Nonempty) (hU_zero : (0 : ZMod p) ∉ U)
    (hU_lt : U.card < p - 1) (π : Equiv.Perm (ZMod p))
    (hπ : ∀ i j : ZMod p, i - j ∈ U → π i - π j ∈ U) :
    ∃ a b : ZMod p, ∀ x : ZMod p, π x = a * x + b := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have himage_U : ∀ x : ZMod p, U.image (fun u => π (x + u) - π x) = U := by
    intro x
    have hinj : Function.Injective (fun u : ZMod p => π (x + u) - π x) := by
      intro u₁ u₂ h
      have h1 : π (x + u₁) = π (x + u₂) := sub_left_inj.mp h
      exact add_left_cancel (π.injective h1)
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      rw [Finset.mem_image] at hv
      obtain ⟨u, hu, rfl⟩ := hv
      have hsub : (x + u) - x ∈ U := by simpa using hu
      exact hπ (x + u) x hsub
    · rw [Finset.card_image_of_injective U hinj]
  have hiff_U : ∀ i j : ZMod p, π i - π j ∈ U ↔ i - j ∈ U := by
    intro i j
    refine ⟨fun h => ?_, hπ i j⟩
    rw [← himage_U j, Finset.mem_image] at h
    obtain ⟨u, hu, heq⟩ := h
    have h1 : π (j + u) = π i := sub_left_inj.mp heq
    have h2 : j + u = i := π.injective h1
    have h3 : i - j = u := by rw [← h2]; ring
    rwa [h3]
  let V : Finset (ZMod p) := (Finset.univ.erase (0 : ZMod p)) \ U
  have hU_sub : U ⊆ Finset.univ.erase (0 : ZMod p) := by
    intro u hu
    rw [Finset.mem_erase]
    exact ⟨fun h => hU_zero (h ▸ hu), Finset.mem_univ u⟩
  have hV_card : V.card = (p - 1) - U.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hU_sub,
      Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card p]
  have hV_ne : V.Nonempty := Finset.card_pos.mp (by omega)
  have hV_zero : (0 : ZMod p) ∉ V := by simp [V]
  have hπ_V : ∀ i j : ZMod p, i - j ∈ V → π i - π j ∈ V := by
    intro i j hij
    simp only [V, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true] at hij ⊢
    refine ⟨?_, fun h => hij.2 ((hiff_U i j).mp h)⟩
    intro h0
    exact hij.1 (sub_eq_zero.mpr (π.injective (sub_eq_zero.mp h0)))
  let W : Finset (ZMod p) := if U.card ≤ V.card then U else V
  have hW_ne : W.Nonempty := by dsimp [W]; split_ifs <;> assumption
  have hW_zero : (0 : ZMod p) ∉ W := by dsimp [W]; split_ifs <;> assumption
  have hW_card_half : 2 * W.card ≤ p - 1 := by
    dsimp [W]
    split_ifs with hle <;> omega
  have hπ_W : ∀ i j : ZMod p, i - j ∈ W → π i - π j ∈ W := by
    dsimp [W]
    split_ifs
    · exact hπ
    · exact hπ_V
  have himage_W : ∀ x : ZMod p, W.image (fun u => π (x + u) - π x) = W := by
    intro x
    have hinj : Function.Injective (fun u : ZMod p => π (x + u) - π x) := by
      intro u₁ u₂ h
      exact add_left_cancel (π.injective (sub_left_inj.mp h))
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      rw [Finset.mem_image] at hv
      obtain ⟨u, hu, rfl⟩ := hv
      exact hπ_W (x + u) x (by simpa using hu)
    · rw [Finset.card_image_of_injective W hinj]
  have hsum_pow : ∀ (x : ZMod p) (w : ℕ),
      ∑ u ∈ W, (π (x + u)) ^ w = ∑ u ∈ W, (π x + u) ^ w := by
    intro x w
    have hinj : Function.Injective (fun u : ZMod p => π (x + u) - π x) := by
      intro u₁ u₂ h
      exact add_left_cancel (π.injective (sub_left_inj.mp h))
    calc
      ∑ u ∈ W, (π (x + u)) ^ w
          = ∑ u ∈ W, (π x + (π (x + u) - π x)) ^ w := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [add_sub_cancel]
      _ = ∑ v ∈ W.image (fun u => π (x + u) - π x), (π x + v) ^ w := by
        rw [Finset.sum_image (fun u₁ _ u₂ _ h => hinj h)]
      _ = ∑ u ∈ W, (π x + u) ^ w := by rw [himage_W x]
  let f := interpPoly π
  have hf_eval : ∀ x : ZMod p, f.eval x = π x := interpPoly_eval π
  have hf_le : f.natDegree ≤ p - 2 := interpPoly_natDegree_le hp2 π
  have hf_pos : 1 ≤ f.natDegree := interpPoly_natDegree_pos π
  by_cases hf1 : f.natDegree ≤ 1
  · refine ⟨f.coeff 1, f.coeff 0, fun x => ?_⟩
    rw [← hf_eval x]
    conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hf1]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  · exfalso
    set n := f.natDegree
    have hn2 : 2 ≤ n := by omega
    have hnp : n ≤ p - 2 := hf_le
    have hex_m := exists_pow_sum_ne_zero W hW_ne hW_zero (by omega)
    classical
    let m := Nat.find (⟨hex_m.choose, hex_m.choose_spec.1, hex_m.choose_spec.2.2⟩ :
      ∃ k, 1 ≤ k ∧ ∑ u ∈ W, u ^ k ≠ 0)
    have hm_spec : 1 ≤ m ∧ ∑ u ∈ W, u ^ m ≠ 0 := Nat.find_spec
      (⟨hex_m.choose, hex_m.choose_spec.1, hex_m.choose_spec.2.2⟩ :
        ∃ k, 1 ≤ k ∧ ∑ u ∈ W, u ^ k ≠ 0)
    have hm_le_W : m ≤ W.card := by
      exact le_trans (Nat.find_min' _ ⟨hex_m.choose_spec.1, hex_m.choose_spec.2.2⟩)
        hex_m.choose_spec.2.1
    have hm_min : ∀ k, 1 ≤ k → k < m → ∑ u ∈ W, u ^ k = 0 := by
      intro k hk1 hkm
      by_contra hne
      exact Nat.find_min _ hkm ⟨hk1, hne⟩
    let w := (p - 1) / n
    have hw_pos : 1 ≤ w := Nat.div_pos (by omega) (by omega)
    have hnw_le : n * w ≤ p - 1 := Nat.mul_div_le (p - 1) n
    have hnw_gt_half : p - 1 < 2 * (n * w) := by
      have h1 : p - 1 < n * (w + 1) := Nat.lt_mul_div_succ (p - 1) (by omega : 0 < n)
      have h2 : n * (w + 1) ≤ n * (2 * w) := Nat.mul_le_mul_left n (by omega)
      have h3 : n * (2 * w) = 2 * (n * w) := by ring
      omega
    have hm_lt_nw : m < n * w := by omega
    let h := f ^ w
    have hf_ne : f ≠ 0 := by
      intro h0
      have : f.natDegree = 0 := by rw [h0, Polynomial.natDegree_zero]
      omega
    have hh_deg : h.natDegree = n * w := by
      rw [Polynomial.natDegree_pow' (pow_ne_zero w (Polynomial.leadingCoeff_ne_zero.mpr hf_ne))]
      ring
    let L : Polynomial (ZMod p) := ∑ u ∈ W, h.comp (Polynomial.X + Polynomial.C u)
    let R : Polynomial (ZMod p) := ∑ u ∈ W, (f + Polynomial.C u) ^ w
    have hL_deg : L.natDegree < p := by
      have hle : L.natDegree ≤ n * w := by
        refine (Polynomial.natDegree_sum_le _ _).trans ?_
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le _, fun u _ => ?_⟩
        calc
          (h.comp (Polynomial.X + Polynomial.C u)).natDegree
              ≤ h.natDegree * (Polynomial.X + Polynomial.C u).natDegree :=
            Polynomial.natDegree_comp_le
          _ ≤ n * w * 1 := by
            rw [hh_deg]
            exact Nat.mul_le_mul_left _
              ((Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (by simp)))
          _ = n * w := mul_one _
      omega
    have hR_deg : R.natDegree < p := by
      have hle : R.natDegree ≤ n * w := by
        refine (Polynomial.natDegree_sum_le _ _).trans ?_
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le _, fun u _ => ?_⟩
        calc
          ((f + Polynomial.C u) ^ w).natDegree
              ≤ w * (f + Polynomial.C u).natDegree := Polynomial.natDegree_pow_le
          _ ≤ w * n := Nat.mul_le_mul_left w
            ((Polynomial.natDegree_add_le f (Polynomial.C u)).trans (max_le le_rfl (by simp)))
          _ = n * w := mul_comm _ _
      omega
    have hLR_eval : ∀ x : ZMod p, L.eval x = R.eval x := by
      intro x
      simp only [L, R, h, Polynomial.eval_finsetSum, Polynomial.eval_comp, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, hf_eval]
      exact hsum_pow x w
    have hLR : L = R := poly_eq_of_eval_eq_zmod L R hL_deg hR_deg hLR_eval
    set t := n * w - m
    have hL_coeff : L.coeff t =
        h.coeff t * (W.card : ZMod p) +
          h.coeff (n * w) * ((n * w).choose t : ZMod p) * ∑ u ∈ W, u ^ m := by
      rw [Polynomial.finsetSum_coeff]
      simp_rw [coeff_comp_X_add_C h _ (n * w) t (le_of_eq hh_deg)]
      rw [Finset.sum_comm]
      have hterm : ∀ d ∈ Finset.range (n * w + 1),
          (∑ u ∈ W, if t ≤ d then h.coeff d * (d.choose t : ZMod p) * u ^ (d - t) else 0) =
            if d = t then h.coeff t * (W.card : ZMod p)
            else if d = n * w then h.coeff (n * w) * ((n * w).choose t : ZMod p) * ∑ u ∈ W, u ^ m
            else 0 := by
        intro d hd
        rw [Finset.mem_range] at hd
        by_cases hdt : d = t
        · subst hdt
          simp only [le_refl, ↓reduceIte, Nat.choose_self, Nat.cast_one, tsub_self,
            pow_zero, Finset.sum_const, nsmul_eq_mul]
          ring
        · by_cases hdnw : d = n * w
          · subst hdnw
            have htd : t ≤ n * w := Nat.sub_le _ _
            have hdsub : n * w - t = m := by omega
            simp only [htd, ↓reduceIte, hdt, hdsub, ← Finset.mul_sum]
          · rw [if_neg hdt, if_neg hdnw]
            by_cases htd : t ≤ d
            · simp only [htd, ↓reduceIte, ← Finset.mul_sum]
              rw [hm_min (d - t) (by omega) (by omega), mul_zero]
            · simp [htd]
      rw [Finset.sum_congr rfl hterm]
      have ht_mem : t ∈ Finset.range (n * w + 1) := Finset.mem_range.mpr (by omega)
      have hnw_mem : n * w ∈ Finset.range (n * w + 1) := Finset.mem_range.mpr (by omega)
      have ht_ne_nw : t ≠ n * w := by omega
      rw [Finset.sum_eq_add t (n * w) ht_ne_nw]
      · simp [ht_ne_nw.symm]
      · intro d _ ⟨hdt, hdnw⟩
        simp [hdt, hdnw]
      · intro hnt; exact absurd ht_mem hnt
      · intro hnnw; exact absurd hnw_mem hnnw
    have hR_coeff : R.coeff t = h.coeff t * (W.card : ZMod p) := by
      have hR_expand : R =
          ∑ k ∈ Finset.range (w + 1),
            Polynomial.C ((w.choose k : ZMod p) * ∑ u ∈ W, u ^ (w - k)) * f ^ k := by
        dsimp [R]
        simp_rw [add_pow]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hstep : ∀ u : ZMod p,
            f ^ k * Polynomial.C u ^ (w - k) * (w.choose k : Polynomial (ZMod p)) =
              Polynomial.C ((w.choose k : ZMod p) * u ^ (w - k)) * f ^ k := by
          intro u
          rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, Polynomial.C_mul]
          ring
        simp_rw [hstep, ← Finset.sum_mul, ← map_sum, ← Finset.mul_sum]
      rw [hR_expand, Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single w]
      · simp only [Nat.choose_self, Nat.cast_one, one_mul, tsub_self, pow_zero,
          Finset.sum_const, nsmul_eq_mul, mul_one, Polynomial.coeff_C_mul]
        change (W.card : ZMod p) * h.coeff t = h.coeff t * (W.card : ZMod p)
        ring
      · intro k hk hkw
        rw [Finset.mem_range] at hk
        rw [Polynomial.coeff_C_mul]
        by_cases hjm : w - k < m
        · rw [hm_min (w - k) (by omega) hjm, mul_zero, zero_mul]
        · have hdeg_fk : (f ^ k).natDegree < t := by
            have h1 : (f ^ k).natDegree ≤ n * k := by
              calc
                (f ^ k).natDegree ≤ k * f.natDegree := Polynomial.natDegree_pow_le
                _ = n * k := mul_comm k n
            have h2 : n * k + m < n * k + n * (w - k) := by
              have : m < n * (w - k) := by
                have hwk : m ≤ w - k := by omega
                have h2m : 2 * m ≤ n * (w - k) := Nat.mul_le_mul hn2 hwk
                omega
              omega
            have h3 : n * k + n * (w - k) = n * w := by
              rw [← Nat.mul_add, Nat.add_sub_of_le (by omega)]
            omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_fk, mul_zero]
      · intro hw_not
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self w)) hw_not
    have hcancel : h.coeff (n * w) * ((n * w).choose t : ZMod p) * ∑ u ∈ W, u ^ m = 0 := by
      have heq : L.coeff t = R.coeff t := congrArg (fun P => P.coeff t) hLR
      rw [hL_coeff, hR_coeff] at heq
      exact add_left_cancel (heq.trans (add_zero _).symm)
    have hcoeff_ne : h.coeff (n * w) ≠ 0 := by
      rw [← hh_deg]
      exact Polynomial.leadingCoeff_ne_zero.mpr (pow_ne_zero w hf_ne)
    have hchoose_ne : ((n * w).choose t : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ (n * w).choose t := (ZMod.natCast_eq_zero_iff _ p).mp h0
      have hfac := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le (n * w) m)
      have hdvd_fac : p ∣ (n * w).factorial := by
        rw [← hfac]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
      have hle : p ≤ n * w := hp.dvd_factorial.mp hdvd_fac
      omega
    exact mul_ne_zero (mul_ne_zero hcoeff_ne hchoose_ne) hm_spec.2 hcancel

private theorem burnside_prime_degree
    (G B : Type) [Group G] [Finite G] [Finite B] (ρ : G →* Equiv.Perm B)
    (hinj : Function.Injective ρ) (hp : (Nat.card B).Prime)
    (htrans : ∀ b c : B, ∃ g : G, ρ g b = c) :
    Nat.card G ≤ Nat.card B * (Nat.card B - 1) ∨
      ∀ a b c d : B, a ≠ b → c ≠ d → ∃ g : G, ρ g a = c ∧ ρ g b = d := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have : Fintype B := Fintype.ofFinite B
  set p := Fintype.card B
  have hp_card : Nat.card B = p := Nat.card_eq_fintype_card
  have hp' : p.Prime := by rwa [hp_card] at hp
  have : Fact p.Prime := ⟨hp'⟩
  by_cases hp2 : p = 2
  · left
    have hle : Nat.card G ≤ Nat.card (Equiv.Perm B) :=
      Nat.card_le_card_of_injective ρ hinj
    rw [Nat.card_eq_fintype_card (α := Equiv.Perm B), Fintype.card_perm] at hle
    change Nat.card G ≤ p.factorial at hle
    rw [hp2] at hle
    rw [hp_card, hp2]
    simpa [Nat.factorial] using hle
  · by_cases h2t : ∀ a b c d : B, a ≠ b → c ≠ d → ∃ g : G, ρ g a = c ∧ ρ g b = d
    · exact Or.inr h2t
    · left
      have hb0_ex : Nonempty B := Fintype.card_pos_iff.mp hp'.pos
      obtain ⟨b₀⟩ := hb0_ex
      let S : Subgroup G :=
        { carrier := {g | ρ g b₀ = b₀}
          mul_mem' := fun {g₁ g₂} h₁ h₂ => by
            simp only [Set.mem_ofPred_eq, map_mul, Equiv.Perm.mul_apply] at h₁ h₂ ⊢
            rw [h₂, h₁]
          one_mem' := by simp
          inv_mem' := fun {g} hg => by
            simp only [Set.mem_ofPred_eq, map_inv] at hg ⊢
            exact (Equiv.symm_apply_eq (ρ g)).mpr hg.symm }
      have hquot_card : Fintype.card (G ⧸ S) = p := by
        let f : G ⧸ S → B := Quotient.lift (fun g => ρ g b₀) fun g₁ g₂ h => by
          have hmem : g₁⁻¹ * g₂ ∈ S := QuotientGroup.leftRel_apply.mp h
          change ρ (g₁⁻¹ * g₂) b₀ = b₀ at hmem
          rw [map_mul, map_inv, Equiv.Perm.mul_apply] at hmem
          have h1 := congrArg (ρ g₁) hmem
          simpa using h1.symm
        have hf_bij : Function.Bijective f := by
          constructor
          · intro q₁ q₂ hq
            refine Quotient.inductionOn₂' q₁ q₂ (fun g₁ g₂ h => ?_) hq
            apply Quotient.sound
            change QuotientGroup.leftRel S g₁ g₂
            rw [QuotientGroup.leftRel_apply]
            change ρ (g₁⁻¹ * g₂) b₀ = b₀
            rw [map_mul, map_inv, Equiv.Perm.mul_apply]
            change ρ g₁ b₀ = ρ g₂ b₀ at h
            rw [← h]
            simp
          · intro b
            obtain ⟨g, hg⟩ := htrans b₀ b
            exact ⟨QuotientGroup.mk g, hg⟩
        exact Fintype.card_of_bijective hf_bij
      have hp_dvd : p ∣ Fintype.card G := by
        have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup S
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
          hquot_card] at hlag
        exact ⟨Fintype.card S, hlag⟩
      obtain ⟨c, hc⟩ := exists_prime_orderOf_dvd_card p hp_dvd
      have hρc_ord : orderOf (ρ c) = p := by
        rw [orderOf_injective ρ hinj c, hc]
      have hρc_ne : ρ c ≠ 1 := by
        intro h1
        rw [h1, orderOf_one] at hρc_ord
        exact absurd hρc_ord.symm (ne_of_gt hp'.one_lt)
      have hb1_ex : ∃ b₁ : B, ρ c b₁ ≠ b₁ := by
        by_contra! hall
        exact hρc_ne (Equiv.ext hall)
      obtain ⟨b₁, hb₁⟩ := hb1_ex
      let φ : ZMod p → B := fun k => ((ρ c) ^ k.val) b₁
      have hpow_mod : ∀ n : ℕ, (ρ c) ^ n = (ρ c) ^ (n % p) := by
        intro n
        rw [← hρc_ord, pow_mod_orderOf]
      have hφ_inj : Function.Injective φ := by
        intro j k hjk
        by_contra hne
        have hval_ne : j.val ≠ k.val := fun h => hne (ZMod.val_injective p h)
        have hfix_diff : ∀ {u v : ℕ}, u < v → v < p → ((ρ c) ^ u) b₁ = ((ρ c) ^ v) b₁ → False := by
          intro u v huv hvp hEq
          have hfix_d : ((ρ c) ^ (v - u)) b₁ = b₁ := by
            have h1 : ((ρ c) ^ u) (((ρ c) ^ (v - u)) b₁) = ((ρ c) ^ u) b₁ := by
              rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt huv), hEq]
            exact ((ρ c) ^ u).injective h1
          have hd_pos : 0 < v - u := by omega
          have hd_lt : v - u < p := by omega
          have hd_ne : ((v - u : ℕ) : ZMod p) ≠ 0 := by
            intro h0
            have hdvd := (ZMod.natCast_eq_zero_iff (v - u) p).mp h0
            exact absurd (Nat.le_of_dvd hd_pos hdvd) (not_le.mpr hd_lt)
          let e := (((v - u : ℕ) : ZMod p)⁻¹).val
          have hfix_mul : ∀ r : ℕ, ((ρ c) ^ ((v - u) * r)) b₁ = b₁ := by
            intro r
            induction r with
            | zero => simp
            | succ r ih =>
              rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hfix_d, ih]
          have hmod1 : ((v - u) * e) % p = 1 := by
            have hz : (((v - u) * e : ℕ) : ZMod p) = 1 := by
              rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_inv_cancel₀ hd_ne]
            have hval := congrArg ZMod.val hz
            rw [ZMod.val_natCast, ZMod.val_one] at hval
            exact hval
          have hfix1 : ρ c b₁ = b₁ := by
            have h1 := hfix_mul e
            rw [hpow_mod, hmod1, pow_one] at h1
            exact h1
          exact hb₁ hfix1
        rcases lt_or_gt_of_ne hval_ne with hlt | hgt
        · exact hfix_diff hlt k.val_lt hjk
        · exact hfix_diff hgt j.val_lt hjk.symm
      have hφ_bij : Function.Bijective φ :=
        (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by rw [ZMod.card p]⟩
      let eB : ZMod p ≃ B := Equiv.ofBijective φ hφ_bij
      let σ : G →* Equiv.Perm (ZMod p) :=
        { toFun := fun g => eB.symm.permCongr (ρ g)
          map_one' := by ext x; simp [Equiv.permCongr_apply]
          map_mul' := fun g₁ g₂ => by simp [Equiv.permCongr_mul] }
      have hσ_inj : Function.Injective σ :=
        (Equiv.permCongr eB.symm).injective.comp hinj
      have hσ_c : ∀ x : ZMod p, σ c x = x + 1 := by
        intro x
        change eB.symm (ρ c (eB x)) = x + 1
        apply eB.injective
        rw [Equiv.apply_symm_apply]
        change ρ c (((ρ c) ^ x.val) b₁) = ((ρ c) ^ (x + 1).val) b₁
        have hstep : ρ c (((ρ c) ^ x.val) b₁) = ((ρ c) ^ (x.val + 1)) b₁ := by
          rw [pow_succ', Equiv.Perm.mul_apply]
        rw [hstep, hpow_mod (x.val + 1)]
        have hval : (x + 1).val = (x.val + 1) % p := by
          rw [ZMod.val_add, ZMod.val_one]
        rw [hval]
      have hσ_pow : ∀ (n : ℕ) (x : ZMod p), σ (c ^ n) x = x + (n : ZMod p) := by
        intro n
        induction n with
        | zero => intro x; simp
        | succ n ih =>
          intro x
          rw [pow_succ', map_mul, Equiv.Perm.mul_apply, ih, hσ_c, Nat.cast_succ]
          ring
      have htrans_add : ∀ t : ZMod p, ∃ τ : G, ∀ x : ZMod p, σ τ x = x + t := by
        intro t
        refine ⟨c ^ t.val, fun x => ?_⟩
        rw [hσ_pow t.val x, ZMod.natCast_zmod_val]
      have hnot2t : ¬ ∀ a b c' d : ZMod p, a ≠ b → c' ≠ d →
          ∃ g : G, σ g a = c' ∧ σ g b = d := by
        intro h
        apply h2t
        intro a b c' d hab hcd
        obtain ⟨g, hg1, hg2⟩ := h (eB.symm a) (eB.symm b) (eB.symm c') (eB.symm d)
          (fun heq => hab (eB.symm.injective heq))
          (fun heq => hcd (eB.symm.injective heq))
        refine ⟨g, ?_, ?_⟩
        · have h1 := congrArg eB hg1
          simpa [σ, Equiv.permCongr_apply] using h1
        · have h2 := congrArg eB hg2
          simpa [σ, Equiv.permCongr_apply] using h2
      push Not at hnot2t
      obtain ⟨a₀, b₀', c₀, d₀, hab₀, hcd₀, hno⟩ := hnot2t
      let U : Finset (ZMod p) := Finset.univ.image (fun g : G => σ g a₀ - σ g b₀')
      have hU_ne : U.Nonempty := ⟨a₀ - b₀', Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, by simp⟩⟩
      have hU_zero : (0 : ZMod p) ∉ U := by
        intro h0
        rw [Finset.mem_image] at h0
        obtain ⟨g, _, hg⟩ := h0
        exact hab₀ ((σ g).injective (sub_eq_zero.mp hg))
      have hcd_not_U : c₀ - d₀ ∉ U := by
        intro hmem
        rw [Finset.mem_image] at hmem
        obtain ⟨h, _, hh⟩ := hmem
        obtain ⟨τ, hτ⟩ := htrans_add (c₀ - σ h a₀)
        have h1 : σ (τ * h) a₀ = c₀ := by
          rw [map_mul, Equiv.Perm.mul_apply, hτ]
          ring
        have h2 : σ (τ * h) b₀' = d₀ := by
          rw [map_mul, Equiv.Perm.mul_apply, hτ]
          have : σ h b₀' + (c₀ - σ h a₀) = d₀ := by
            have := eq_add_of_sub_eq hh
            linear_combination -this
          exact this
        exact hno (τ * h) h1 h2
      have hU_lt : U.card < p - 1 := by
        have hsub : U ⊆ (Finset.univ.erase (0 : ZMod p)).erase (c₀ - d₀) := by
          intro u hu
          rw [Finset.mem_erase, Finset.mem_erase]
          refine ⟨fun h => hcd_not_U (h ▸ hu), fun h => hU_zero (h ▸ hu), Finset.mem_univ u⟩
        have hcard_rhs : ((Finset.univ.erase (0 : ZMod p)).erase (c₀ - d₀)).card = p - 2 := by
          have hmem : c₀ - d₀ ∈ Finset.univ.erase (0 : ZMod p) := by
            rw [Finset.mem_erase]
            exact ⟨sub_ne_zero.mpr hcd₀, Finset.mem_univ _⟩
          rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ 0),
            Finset.card_univ, ZMod.card p]
          omega
        have hle := Finset.card_le_card hsub
        rw [hcard_rhs] at hle
        have := hp'.two_le
        omega
      have hU_pres : ∀ g : G, ∀ i j : ZMod p, i - j ∈ U → σ g i - σ g j ∈ U := by
        intro g i j hij
        rw [Finset.mem_image] at hij ⊢
        obtain ⟨h, _, hh⟩ := hij
        obtain ⟨τ, hτ⟩ := htrans_add (i - σ h a₀)
        refine ⟨g * (τ * h), Finset.mem_univ _, ?_⟩
        have hi : σ (τ * h) a₀ = i := by
          rw [map_mul, Equiv.Perm.mul_apply, hτ]
          ring
        have hj : σ (τ * h) b₀' = j := by
          rw [map_mul, Equiv.Perm.mul_apply, hτ]
          have := eq_add_of_sub_eq hh
          linear_combination -this
        rw [map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hi, hj]
      have haff : ∀ g : G, ∀ x : ZMod p, σ g x = (σ g 1 - σ g 0) * x + σ g 0 := by
        intro g
        obtain ⟨a, b, hab⟩ := affine_of_preserves_diff_set hp2 U hU_ne hU_zero hU_lt (σ g) (hU_pres g)
        have hb : σ g 0 = b := by simpa using hab 0
        have ha : σ g 1 - σ g 0 = a := by
          have h1 := hab 1
          linear_combination h1 - hb
        intro x
        rw [ha, hb]
        exact hab x
      let Φ : G → {a : ZMod p // a ≠ 0} × ZMod p := fun g =>
        (⟨σ g 1 - σ g 0, fun h0 => one_ne_zero ((σ g).injective (sub_eq_zero.mp h0))⟩, σ g 0)
      have hΦ_inj : Function.Injective Φ := by
        intro g₁ g₂ hΦ
        have ha : σ g₁ 1 - σ g₁ 0 = σ g₂ 1 - σ g₂ 0 :=
          congrArg (fun z => z.1.val) hΦ
        have hb : σ g₁ 0 = σ g₂ 0 := congrArg Prod.snd hΦ
        apply hσ_inj
        ext x
        rw [haff g₁ x, haff g₂ x, ha, hb]
      have hcard_le : Nat.card G ≤ Nat.card ({a : ZMod p // a ≠ 0} × ZMod p) :=
        Nat.card_le_card_of_injective Φ hΦ_inj
      have hcard_rhs : Nat.card ({a : ZMod p // a ≠ 0} × ZMod p) = p * (p - 1) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card p]
        have hsub_card : Fintype.card {a : ZMod p // a ≠ 0} = p - 1 := by
          rw [Fintype.card_subtype_compl, ZMod.card p, Fintype.card_unique]
        rw [hsub_card, mul_comm]
      rw [hp_card]
      exact hcard_le.trans_eq hcard_rhs

end OMA.P_arxiv_2610_38819_R1_H1

theorem OMA.solution : OMA.R_arxiv_2610_38819_R1.H1 :=
  OMA.P_arxiv_2610_38819_R1_H1.burnside_prime_degree
