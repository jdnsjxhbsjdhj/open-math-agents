import OMAStatements.S_mo_166303_general

-- Problem: Asymptotic covariance and concentration of power occurrences in random binary words
-- Upstream: statements/mo-166303-general.lean (declaration OMA.S_mo_166303_general.main)
-- Credit: @heitorefernandes

/-! The event that $u^k$ occurs at position $i$ with $|u| = l$ is a linear condition on $w \in \mathbb{F}_2^n$: it cuts
out the subspace `E k n (i, l)`. For subspaces $P(A \cap B)\,P(A + B) = P(A)\,P(B)$, so every pair of
occurrences contributes $P(A \cap B)(1 - P(A + B)) \ge 0$ to the covariance.
Upper bound: the contribution vanishes when the two factors are disjoint, since then $A + B$ is
everything, and is at most $2^{-\max(l, l')}$ otherwise; at most $jl + kl'$ positions $i'$ overlap, and
the sum over $l, l'$ converges. Lower bound: the pairs $(i, 1), (i, 1)$ give at least $2^{-(j+k+1)}$
each. The means are at least $(n - k)2^{-k}$, which gives the second part. Both lower bounds go through
one lemma `low`, which turns a bound on the terms with $l = 1$ into $n = O(\cdot)$. -/

namespace Mo166303
open Filter Asymptotics OMA.S_mo_166303_general

abbrev V (n : ℕ) := Fin n → ZMod 2

variable {j k n i l l' m a b : ℕ} {p q : ℕ × ℕ} {A B : Submodule (ZMod 2) (V n)}

def E (k n : ℕ) (p : ℕ × ℕ) : Submodule (ZMod 2) (V n) where
  carrier := {w | ∀ a b : Fin n, p.1 ≤ a → (b : ℕ) = a + p.2 → (b : ℕ) < p.1 + k * p.2 → w a = w b}
  add_mem' h h' a b x y z := by simp [h a b x y z, h' a b x y z]
  zero_mem' := by simp
  smul_mem' c w h a b x y z := by simp [h a b x y z]

noncomputable def P (A : Submodule (ZMod 2) (V n)) : ℝ := (Nat.card A : ℝ) / 2 ^ n

def S (k n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range n ×ˢ Finset.Icc 1 n).filter fun p => p.1 + k * p.2 ≤ n

lemma P_eq : P A = 2 ^ Module.finrank (ZMod 2) A / 2 ^ n := by
  rw [P, Module.natCard_eq_pow_finrank (K := ZMod 2)]
  simp

lemma P_mul : P (A ⊓ B) * P (A ⊔ B) = P A * P B := by
  simp only [P_eq, div_mul_div_comm, ← pow_add, ← Submodule.finrank_sup_add_finrank_inf_eq A B, add_comm]

lemma P_top : P (⊤ : Submodule (ZMod 2) (V n)) = 1 := by
  simp [P_eq]

lemma P_mono (h : A ≤ B) : P A ≤ P B := by
  rw [P_eq, P_eq]
  gcongr
  · norm_num
  · exact Submodule.finrank_mono h

lemma P_nonneg : 0 ≤ P A := by unfold P; positivity

lemma card_box (h : i + m ≤ n) :
    ((Fintype.piFinset fun a : Fin n => if i ≤ (a : ℕ) ∧ (a : ℕ) < i + m then ({0} : Finset (ZMod 2))
      else Finset.univ).card : ℝ) / 2 ^ n = (1 / 2) ^ m := by
  have h1 : (Finset.univ.filter fun a : Fin n => i ≤ (a : ℕ) ∧ (a : ℕ) < i + m).card = m := by
    rw [Finset.card_filter, Fin.sum_univ_eq_sum_range (fun a => if i ≤ a ∧ a < i + m then 1 else 0) n,
      ← Finset.card_filter]
    rw [show (Finset.range n).filter (fun a => i ≤ a ∧ a < i + m) = Finset.Ico i (i + m) by
      ext; simp; omega]
    simp
  rw [Fintype.card_piFinset, Nat.cast_prod, ← Fin.prod_const n (2 : ℝ), ← Finset.prod_div_distrib]
  simp [apply_ite Finset.card, ite_div, Finset.prod_ite, h1]

lemma P_ge (h : i + m ≤ n)
    (H : ∀ w : V n, (∀ a : Fin n, i ≤ (a : ℕ) → (a : ℕ) < i + m → w a = 0) → w ∈ A) :
    (1 / 2) ^ m ≤ P A := by
  rw [← card_box h, P]
  gcongr
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_le_card_of_injective (fun w => ⟨w.1, H _ fun a h1 h2 => by
    simpa [h1, h2] using Fintype.mem_piFinset.1 w.2 a⟩) fun x y h => Subtype.ext (Subtype.mk.inj h)

lemma P_le (hk : 2 ≤ k) (h : i + k * l ≤ n) (hA : A ≤ E k n (i, l)) : P A ≤ (1 / 2) ^ l := by
  have h0 : 2 * l ≤ k * l := Nat.mul_le_mul_right _ hk
  refine (P_mono hA).trans ?_
  rw [← card_box (show i + l ≤ n by omega), P]
  gcongr
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_le_card_of_injective (fun w => ⟨fun a =>
    if i ≤ (a : ℕ) ∧ (a : ℕ) < i + l then 0 else w.1 a, ?_⟩) fun x y h => ?_
  · rw [Fintype.mem_piFinset]
    intro a
    split_ifs <;> simp
  · have h3 : ∀ a : Fin n, ¬(i ≤ (a : ℕ) ∧ (a : ℕ) < i + l) → x.1 a = y.1 a := fun a ha => by
      simpa [ha] using congrFun (congrArg Subtype.val h) a
    ext a
    by_cases ha : i ≤ (a : ℕ) ∧ (a : ℕ) < i + l
    · rw [x.2 a ⟨a + l, by omega⟩ ha.1 rfl (by simp; omega),
        y.2 a ⟨a + l, by omega⟩ ha.1 rfl (by simp; omega), h3 _ (by simp; omega)]
    · exact h3 a ha

lemma E_anti (h : j ≤ k) : E k n p ≤ E j n p := fun w hw a b x y z =>
  hw a b x y (z.trans_le (by gcongr))

lemma sup_top (h : ¬(p.1 < q.1 + k * q.2 ∧ q.1 < p.1 + j * p.2)) : E j n p ⊔ E k n q = ⊤ :=
  eq_top_iff.2 fun w _ => Submodule.mem_sup.2 ⟨_, fun a b x y z => by
    simp only [Pi.sub_apply]
    rw [if_pos (by omega), if_pos (by omega), sub_self, sub_self],
    fun a => if p.1 ≤ (a : ℕ) ∧ (a : ℕ) < p.1 + j * p.2 then w a else 0, fun a b x y z => by
    simp only
    rw [if_neg (by omega), if_neg (by omega)], sub_add_cancel w _⟩

lemma flat_get (u : List (Fin 2)) (k m : ℕ) (h : m < k * u.length) :
    (List.replicate k u).flatten[m]? = u[m % u.length]? := by
  induction k generalizing m with
  | zero => simp at h
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons]
    by_cases hm : m < u.length
    · rw [List.getElem?_append_left hm, Nat.mod_eq_of_lt hm]
    · rw [List.getElem?_append_right (by omega), ih _ (by rw [Nat.succ_mul] at h; omega),
        ← Nat.mod_eq_sub_mod (by omega)]

lemma bridge (hk : 1 ≤ k) (w : Fin n → Fin 2) (hl : 1 ≤ l) :
    (∃ u : List (Fin 2), u.length = l ∧ (List.replicate k u).flatten <+: (List.ofFn w).drop i) ↔
      i + k * l ≤ n ∧ w ∈ E k n (i, l) := by
  have hkl : 1 ≤ k * l := Nat.mul_pos hk hl
  have get : ∀ a : Fin n, (List.ofFn w)[(a : ℕ)]? = some (w a) := fun a => by simp
  constructor
  · rintro ⟨u, rfl, h⟩
    have hl := h.length_le
    simp only [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul,
      List.length_drop, List.length_ofFn] at hl
    refine ⟨by omega, fun a b x y z => ?_⟩
    simp only at x y z
    have key : ∀ c : Fin n, i ≤ c → (c : ℕ) < i + k * u.length →
        some (w c) = u[(c - i) % u.length]? := by
      intro c h1 h2
      have h3 : (c : ℕ) - i < (List.replicate k u).flatten.length := by simp; omega
      rw [← get c, ← flat_get u k _ (by omega), List.getElem?_eq_getElem h3,
        ← List.prefix_iff_getElem?.1 h _ h3, List.getElem?_drop, Nat.add_sub_cancel' h1]
    apply Option.some_injective
    refine (key a x (by omega)).trans (Eq.trans ?_ (key b (by omega) z).symm)
    rw [y, show (a : ℕ) + u.length - i = a - i + u.length by omega, Nat.add_mod_right]
  · rintro ⟨h, hw⟩
    have h1 : l ≤ k * l := Nat.le_mul_of_pos_left _ hk
    have hu : (((List.ofFn w).drop i).take l).length = l := by simp; omega
    refine ⟨((List.ofFn w).drop i).take l, hu, ?_⟩
    have per : ∀ m (hm : m < k * l), w ⟨i + m, by omega⟩ =
        w ⟨i + m % l, by have := Nat.mod_le m l; omega⟩ := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro hm
        by_cases hml : m < l
        · simp only [Nat.mod_eq_of_lt hml]
        · rw [← hw ⟨i + (m - l), by omega⟩ ⟨i + m, by omega⟩ (by simp) (by simp; omega) (by simp; omega),
            ih (m - l) (by omega) (by omega)]
          simp only [← Nat.mod_eq_sub_mod (not_lt.1 hml)]
    rw [List.prefix_iff_getElem?]
    intro m hm
    have hm' : m < k * l := by
      simpa [hu] using hm
    have hml := Nat.mod_lt m hl
    rw [← List.getElem?_eq_getElem hm, flat_get _ k m (by rwa [hu]), hu, List.getElem?_take_of_lt hml,
      List.getElem?_drop, List.getElem?_drop, get ⟨i + m, by omega⟩, get ⟨i + m % l, by omega⟩, per m hm']

open Classical in
lemma occ_eq (hk : 2 ≤ k) (w : Fin n → Fin 2) :
    (occ k w : ℝ) = ∑ p ∈ S k n, if w ∈ E k n p then (1 : ℝ) else 0 := by
  rw [← Finset.natCast_card_filter, occ, S, Finset.filter_filter]
  congr 2
  refine Finset.filter_congr fun p hp => bridge (by omega) w ?_
  simp at hp
  omega

open Classical BigOperators in
lemma exp_ind : (𝔼 w : Fin n → Fin 2, if w ∈ A then (1 : ℝ) else 0) = P A := by
  rw [Fintype.expect_eq_sum_div_card, ← Finset.natCast_card_filter, P, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  simp
  rfl

open Classical in
lemma ind_mul (w : Fin n → Fin 2) :
    ((if w ∈ A then (1 : ℝ) else 0) * if w ∈ B then (1 : ℝ) else 0) = if w ∈ A ⊓ B then 1 else 0 := by
  have h0 : w ∈ A ⊓ B ↔ w ∈ A ∧ w ∈ B := Submodule.mem_inf (M := V n) (x := w)
  by_cases h1 : w ∈ A <;> by_cases h2 : w ∈ B <;> simp [h0, h1, h2]

lemma mean_eq (hk : 2 ≤ k) : mean k n = ∑ p ∈ S k n, P (E k n p) := by
  simp only [mean, occ_eq hk, Finset.expect_sum_comm, exp_ind]

lemma cov_eq (hj : 2 ≤ j) (hk : 2 ≤ k) : cov j k n =
    ∑ p ∈ S j n, ∑ q ∈ S k n, (P (E j n p ⊓ E k n q) - P (E j n p) * P (E k n q)) := by
  simp only [cov, mean_eq hj, mean_eq hk, occ_eq hj, occ_eq hk, Finset.sum_mul_sum, ind_mul,
    Finset.expect_sum_comm, exp_ind, Finset.sum_sub_distrib]

lemma term_eq : P (A ⊓ B) - P A * P B = P (A ⊓ B) * (1 - P (A ⊔ B)) := by
  rw [← P_mul]; ring

lemma P_le_one : P A ≤ 1 := P_top (n := n) ▸ P_mono le_top

lemma term_nonneg : 0 ≤ P (A ⊓ B) - P A * P B := by
  rw [term_eq]
  exact mul_nonneg P_nonneg (sub_nonneg.2 P_le_one)

lemma E_ge (hm : k ≤ m) (w : V n) (hw : ∀ a : Fin n, i ≤ (a : ℕ) → (a : ℕ) < i + m → w a = 0) :
    w ∈ E k n (i, 1) := fun a b x y z => by
  simp only at x y z
  rw [hw a x (by omega), hw b (by omega) (by omega)]

lemma low (m c : ℕ) (hm : k ≤ m) {F : ℕ → ℕ × ℕ → ℝ} {G : ℕ → ℝ}
    (hG : ∀ n, ∑ p ∈ S k n, F n p ≤ G n) (h0 : ∀ n p, 0 ≤ F n p)
    (h : ∀ n i, i + m < n → (1 / 2) ^ c ≤ F n (i, 1)) : (fun n : ℕ => (n : ℝ)) =O[atTop] G := by
  refine IsBigO.of_bound (2 * 2 ^ c) ((eventually_ge_atTop (2 * m)).mono fun n hn => ?_)
  have := calc ((n - m : ℕ) : ℝ) * (1 / 2) ^ c
      = ∑ i ∈ Finset.range (n - m), (1 / 2 : ℝ) ^ c := by simp
    _ ≤ ∑ i ∈ Finset.range (n - m), F n (i, 1) :=
      Finset.sum_le_sum fun i hi => h n i (by simp at hi; omega)
    _ ≤ G n := by
      rw [← Finset.sum_image (f := F n) (Prod.mk_left_injective 1).injOn]
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.2 fun i hi => by
        simp [S] at hi ⊢; omega) fun p _ _ => h0 n p) (hG n)
  have h2 : (n : ℝ) ≤ 2 * (n - m : ℕ) := by exact_mod_cast (by omega : n ≤ 2 * (n - m))
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at this
  rw [Real.norm_natCast]
  nlinarith [Real.le_norm_self (G n), show (0 : ℝ) < 2 ^ c by positivity]

lemma num_bound : ((j * l + k * l' : ℕ) : ℝ) * (1 / 2) ^ max l l' ≤
    (j + k) * 8 * (3 / 4) ^ l * (3 / 4) ^ l' := by
  set M := max l l'
  have h1 : (l : ℝ) ≤ M := by exact_mod_cast le_max_left _ _
  have h2 : (l' : ℝ) ≤ M := by exact_mod_cast le_max_right _ _
  have h3 : (M : ℝ) ≤ 8 * (9 / 8) ^ M := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / 8 by norm_num) M
    norm_num at this
    linarith
  have h4 : (M : ℝ) * (1 / 2) ^ M ≤ 8 * ((3 / 4) ^ l * (3 / 4) ^ l') := by
    calc (M : ℝ) * (1 / 2) ^ M ≤ 8 * (9 / 8) ^ M * (1 / 2) ^ M := by gcongr
      _ = 8 * ((3 / 4) ^ M * (3 / 4) ^ M) := by
        rw [mul_assoc, ← mul_pow, ← mul_pow]; norm_num
      _ ≤ _ := by
        have a := pow_le_pow_of_le_one (show (0 : ℝ) ≤ 3 / 4 by norm_num) (by norm_num) (le_max_left l l')
        have b := pow_le_pow_of_le_one (show (0 : ℝ) ≤ 3 / 4 by norm_num) (by norm_num) (le_max_right l l')
        gcongr
  calc ((j * l + k * l' : ℕ) : ℝ) * (1 / 2) ^ M ≤ ((j + k) * M) * (1 / 2) ^ M := by
        push_cast
        gcongr
        nlinarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) k]
    _ = (j + k) * (M * (1 / 2) ^ M) := by ring
    _ ≤ (j + k) * (8 * ((3 / 4) ^ l * (3 / 4) ^ l')) := by gcongr
    _ = _ := by ring

lemma geo : ∑ l ∈ Finset.Icc 1 n, (3 / 4 : ℝ) ^ l ≤ 4 := by
  have h := summable_geometric_of_lt_one (show (0 : ℝ) ≤ 3 / 4 by norm_num) (by norm_num)
  refine (h.sum_le_tsum _ fun _ _ => by positivity).trans ?_
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

lemma count : ((Finset.range n).filter fun i' => i < i' + b ∧ i' < i + a).card ≤ a + b := by
  refine (Finset.card_le_card (t := Finset.Ico (i + 1 - b) (i + a)) fun x hx => ?_).trans ?_
  · simp at hx ⊢; omega
  · simp; omega

lemma cov_upper (hj : 2 ≤ j) (hk : 2 ≤ k) : |cov j k n| ≤ (j + k) * 128 * n := by
  rw [cov_eq hj hk, abs_of_nonneg]
  · calc _ ≤ ∑ p ∈ S j n, (j + k) * 32 * (3 / 4 : ℝ) ^ p.2 := Finset.sum_le_sum fun p hp => by
          calc _ ≤ ∑ q ∈ Finset.range n ×ˢ Finset.Icc 1 n,
                if p.1 < q.1 + k * q.2 ∧ q.1 < p.1 + j * p.2 then (1 / 2 : ℝ) ^ max p.2 q.2 else 0 :=
                (Finset.sum_le_sum fun q hq => by
                  split_ifs with h
                  · refine (sub_le_self _ (mul_nonneg P_nonneg P_nonneg)).trans ?_
                    rcases max_choice p.2 q.2 with h | h <;> rw [h]
                    exacts [P_le hj (Finset.mem_filter.1 hp).2 inf_le_left,
                      P_le hk (Finset.mem_filter.1 hq).2 inf_le_right]
                  · rw [term_eq, sup_top h, P_top]; simp).trans
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by
                  split_ifs <;> positivity)
            _ ≤ ∑ l ∈ Finset.Icc 1 n, (j + k) * 8 * (3 / 4 : ℝ) ^ p.2 * (3 / 4) ^ l := by
                rw [Finset.sum_product_right]
                refine Finset.sum_le_sum fun l _ => ?_
                simp only
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
                refine le_trans ?_ num_bound
                gcongr
                exact count
            _ ≤ _ := by
                rw [← Finset.mul_sum]
                exact (mul_le_mul_of_nonneg_left geo (by positivity)).trans_eq (by ring)
      _ ≤ ∑ p ∈ Finset.range n ×ˢ Finset.Icc 1 n, (j + k) * 32 * (3 / 4 : ℝ) ^ p.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ = n * ((j + k) * 32 * ∑ l ∈ Finset.Icc 1 n, (3 / 4 : ℝ) ^ l) := by
          rw [Finset.sum_product]; simp [Finset.mul_sum]
      _ ≤ n * ((j + k) * 32 * 4) := by gcongr; exact geo
      _ = _ := by ring
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => term_nonneg

end Mo166303

open Filter Asymptotics OMA.S_mo_166303_general Mo166303 in
theorem OMA.solution : type_of% @OMA.S_mo_166303_general.main := by
  intro j k hj hk
  have up : (fun n => cov j k n) =O[atTop] fun n => (n : ℝ) :=
    IsBigO.of_bound ((j + k) * 128) (.of_forall fun n => by simpa using cov_upper hj hk)
  have mn : ∀ k, 2 ≤ k → (fun n : ℕ => (n : ℝ)) =O[atTop] fun n => mean k n := fun k hk =>
    low k k le_rfl (fun n => (mean_eq hk).ge) (fun _ _ => P_nonneg) fun n i _ =>
      P_ge (by omega) (E_ge le_rfl)
  refine ⟨⟨up, low (j + k) (j + k + 1) (by omega) (fun n => (cov_eq hj hk).ge)
    (fun _ _ => Finset.sum_nonneg fun _ _ => term_nonneg) fun n i hi => le_trans (by
      rw [term_eq, pow_add]
      exact mul_le_mul (P_ge (by omega) fun w hw =>
        Submodule.mem_inf.2 ⟨E_ge (by omega) w hw, E_ge (by omega) w hw⟩)
        (le_sub_comm.2 ((P_le le_rfl (by omega) (sup_le (E_anti hj) (E_anti hk))).trans
          (by norm_num))) (by norm_num) P_nonneg)
      (Finset.single_le_sum (by intros; exact term_nonneg) (show (i, 1) ∈ S k n by simp [S]; omega))⟩,
    up.trans_isLittleO ?_⟩
  simpa using (mn j hj).mul_isLittleO (((isLittleO_const_id_atTop (1 : ℝ)).comp_tendsto
    tendsto_natCast_atTop_atTop).trans_isBigO (mn k hk))
