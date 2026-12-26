import FormalConjectures.Wikipedia.Singmaster

/-!
# Singmaster's conjecture from a power saving in row gaps
Reduction Singmaster.singmaster.R2
Credit: @Ethant35

Use the left half of Pascal's triangle. If C(n,k) = C(m,l) and k < l,
then m < n. Summing Pascal increments and comparing with C(m,k+1)
gives the unconditional repulsion estimate n ≤ 5k(n-m). Thus ANY fixed
power saving in the row gap places the larger row in a polynomial
window in its own column. Beyond that window at most one large column
can occur. Small columns cost at most one row each before reflection.

H1 is a consequence of Matomäki, Radziwiłł, Shao, Tao and Teräväinen,
Singmaster's conjecture in the interior of Pascal's triangle,
arXiv:2106.03335, Theorem 1.3. For fixed d, k ≥ n^(1/(d+1))/5 lies
in their region for large n. H2 is conjectural. It requires neither
a classification of collisions nor a bound on their number. The
classification in Remark 1.4 of that paper would suffice, since its
nonexceptional family has row gap one.
-/

namespace OMA.R_Singmaster_singmaster_R2

open Singmaster

/-- Uniform multiplicity only inside each fixed polynomial window. -/
def H1 : Prop :=
  ∀ d : ℕ, ∃ C : ℕ, ∀ t : ℕ, 1 < t →
    {p : ℕ × ℕ | p ∈ solutions t ∧ 2 * p.2 ≤ p.1 ∧
      p.1 ≤ (5 * p.2) ^ (d+1)}.ncard ≤ C

/-- Some power saving in the gap between rows once both columns are large. -/
def H2 : Prop :=
  ∃ d K : ℕ, ∀ n m k l : ℕ, K ≤ k → k < l → 2*l ≤ m → m < n →
    n.choose k = m.choose l → (n-m) ^ (d+1) ≤ n ^ d

lemma col_le {n k l : ℕ} (hkl : k ≤ l) (hl : 2*l ≤ n) :
    n.choose k ≤ n.choose l := by
  induction l, hkl using Nat.le_induction with
  | base => exact le_rfl
  | succ l _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

lemma col_lt {n k l : ℕ} (hkl : k < l) (hl : 2*l ≤ n) :
    n.choose k < n.choose l := by
  refine lt_of_lt_of_le ?_ (col_le hkl hl)
  suffices h : n.choose k * (k+1) < n.choose (k+1) * (k+1) from Nat.lt_of_mul_lt_mul_right h
  rw [Nat.choose_succ_right_eq]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.choose_pos (by omega))

lemma row_lt {m n k : ℕ} (hk : 0 < k) (hm : k ≤ m) (hmn : m < n) :
    m.choose k < n.choose k := by
  refine lt_of_lt_of_le ?_ (Nat.choose_le_choose k hmn)
  rw [Nat.choose_succ_left _ _ hk]
  exact Nat.lt_add_of_pos_left (Nat.choose_pos (by omega))

lemma pascal_diff (m n k : ℕ) (h : m ≤ n) (hk : 0 < k) :
    n.choose k ≤ m.choose k + (n-m) * (n-1).choose (k-1) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    have hx := Nat.choose_le_choose (k-1) (Nat.sub_le n 1)
    have hy := Nat.mul_le_mul_left (n-m) hx
    rw [Nat.choose_succ_left _ _ hk, Nat.succ_sub h, Nat.succ_sub_one, Nat.succ_mul]
    omega

lemma row_gap {m n k l : ℕ} (hk : 0 < k) (hkl : k < l) (hl : 2*l ≤ m)
    (he : n.choose k = m.choose l) : m < n ∧ n ≤ 5*k*(n-m) := by
  have hmn : m < n := by
    by_contra! h
    exact (col_lt hkl hl).not_ge (he ▸ Nat.choose_le_choose k h)
  refine ⟨hmn, ?_⟩
  by_cases hb : m < 3*k+2
  · have hmul := Nat.mul_le_mul_right (n-m) (show 1 ≤ k from hk)
    have hmul' := Nat.mul_le_mul_left k (show 1 ≤ n-m by omega)
    rw [one_mul] at hmul
    rw [mul_one] at hmul'
    rw [mul_assoc]
    omega
  have hd : 2 * m.choose k ≤ n.choose k := by
    rw [he]
    refine le_trans ?_ (col_le hkl hl)
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
    rw [Nat.choose_succ_right_eq, mul_comm 2, mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have hinc := pascal_diff m n k hmn.le hk
  have hhalf : n.choose k ≤ 2 * ((n-m) * (n-1).choose (k-1)) := by omega
  have hstep : n * (n-1).choose (k-1) = n.choose k * k := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ n by omega), Nat.sub_add_cancel hk]
      using Nat.add_one_mul_choose_eq (n-1) (k-1)
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos (show k ≤ n by omega))
  calc
    _ ≤ n * (2 * ((n-m) * (n-1).choose (k-1))) := Nat.mul_le_mul_left _ hhalf
    _ = 2 * (n-m) * (n * (n-1).choose (k-1)) := by ring
    _ = 2 * k * (n-m) * n.choose k := by rw [hstep]; ring
    _ ≤ _ := by gcongr; omega

lemma polynomial_window {m n k d : ℕ} (hn : 0 < n) (hgap : n ≤ 5*k*(n-m))
    (hpow : (n-m) ^ (d+1) ≤ n ^ d) : n ≤ (5*k) ^ (d+1) := by
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hn d)
  calc
    n * n ^ d = n ^ (d+1) := by rw [pow_succ, mul_comm]
    _ ≤ (5*k*(n-m)) ^ (d+1) := Nat.pow_le_pow_left hgap _
    _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ hpow

lemma left_finite (t : ℕ) :
    {p : ℕ × ℕ | p ∈ solutions t ∧ 2 * p.2 ≤ p.1}.Finite := by
  apply ((Set.finite_Iic t).prod (Set.finite_Iic t)).subset
  rintro ⟨n, k⟩ ⟨⟨hk, hkn, he⟩, hhalf⟩
  change 2*k ≤ n at hhalf
  have hle : n ≤ t := by
    rw [← he]
    simpa only [Nat.choose_one_right] using col_le hk hhalf
  exact ⟨hle, hkn.le.trans hle⟩

lemma unique_row {t : ℕ} : Set.InjOn Prod.snd (solutions t) := by
  rintro ⟨n,k⟩ ⟨hk, hkn, hn⟩ ⟨m,l⟩ ⟨_, hlm, hm⟩ h
  change k = l at h
  subst l
  rcases lt_trichotomy n m with hlt | rfl | hgt
  · exact False.elim ((row_lt hk hkn.le hlt).ne (hn.trans hm.symm))
  · rfl
  · exact False.elim ((row_lt hk hlm.le hgt).ne (hm.trans hn.symm))

lemma exterior {t d K : ℕ}
    (hg : ∀ n m k l : ℕ, K ≤ k → k < l → 2*l ≤ m → m < n →
      n.choose k = m.choose l → (n-m) ^ (d+1) ≤ n ^ d) :
    {p : ℕ × ℕ | (p ∈ solutions t ∧ 2 * p.2 ≤ p.1) ∧
      K ≤ p.2 ∧ (5*p.2) ^ (d+1) < p.1}.Subsingleton := by
  have no_pair (n m k l : ℕ) (hn : (n,k) ∈ solutions t) (hm : (m,l) ∈ solutions t)
      (hl : 2*l ≤ m) (hk : K ≤ k) (he : (5*k) ^ (d+1) < n) (hkl : k < l) : False := by
    have heq : n.choose k = m.choose l := hn.2.2.trans hm.2.2.symm
    obtain ⟨hmn, hgap⟩ := row_gap hn.1 hkl hl heq
    exact he.not_ge (polynomial_window (by omega) hgap (hg n m k l hk hkl hl hmn heq))
  rintro ⟨n,k⟩ ⟨⟨hn,hn₂⟩,hk,he⟩ ⟨m,l⟩ ⟨⟨hm,hm₂⟩,hl,hf⟩
  rcases lt_trichotomy k l with h | h | h
  · exact (no_pair n m k l hn hm hm₂ hk he h).elim
  · exact unique_row hn hm h
  · exact (no_pair m n l k hm hn hn₂ hl hf h).elim

theorem main : H1 → H2 → type_of% @Singmaster.singmaster := by
  rintro hw ⟨d, K, hg⟩
  obtain ⟨C, hC⟩ := hw d
  refine ⟨2 * (C + K + 1), ?_⟩
  intro t ht
  let L := {p : ℕ × ℕ | p ∈ solutions t ∧ 2 * p.2 ≤ p.1}
  let I := {p : ℕ × ℕ | p ∈ solutions t ∧ 2 * p.2 ≤ p.1 ∧ p.1 ≤ (5*p.2)^(d+1)}
  let S := {p : ℕ × ℕ | p ∈ L ∧ p.2 < K}
  let E := {p : ℕ × ℕ | p ∈ L ∧ K ≤ p.2 ∧ (5*p.2)^(d+1) < p.1}
  have hL : L.Finite := left_finite t
  have hI : I.Finite := hL.subset fun _ hp => ⟨hp.1, hp.2.1⟩
  have hS : S.Finite := hL.subset fun _ hp => hp.1
  have hE : E.Finite := hL.subset fun _ hp => hp.1
  have hsmall : S.ncard ≤ K := by
    calc
      S.ncard ≤ (Set.Iio K).ncard := Set.ncard_le_ncard_of_injOn Prod.snd
        (fun _ hp => hp.2) (unique_row.mono fun _ hp => hp.1.1) (Set.finite_Iio K)
      _ = K := Set.ncard_Iio_nat K
  have hedge : E.ncard ≤ 1 := (Set.ncard_le_one_iff hE).mpr
    (fun ha hb => exterior (t := t) hg ha hb)
  have hcover : L ⊆ I ∪ S ∪ E := by
    intro p hp
    by_cases hc : p.1 ≤ (5*p.2)^(d+1)
    · exact Or.inl (Or.inl ⟨hp.1, hp.2, hc⟩)
    rcases lt_or_ge p.2 K with h | h
    · exact Or.inl (Or.inr ⟨hp, h⟩)
    · exact Or.inr ⟨hp, h, lt_of_not_ge hc⟩
  have hcard : L.ncard ≤ C + K + 1 := by
    calc
      _ ≤ (I ∪ S ∪ E).ncard := Set.ncard_le_ncard hcover ((hI.union hS).union hE)
      _ ≤ (I ∪ S).ncard + E.ncard := Set.ncard_union_le _ _
      _ ≤ _ := Nat.add_le_add ((Set.ncard_union_le I S).trans
        (Nat.add_le_add (hC t ht) hsmall)) hedge
  let reflect (p : ℕ × ℕ) := (p.1, p.1 - p.2)
  have hfull : solutions t ⊆ L ∪ reflect '' L := by
    rintro ⟨n,k⟩ h
    obtain ⟨hk, hkn, he⟩ := h
    by_cases hc : 2*k ≤ n
    · exact Or.inl ⟨⟨hk, hkn, he⟩, hc⟩
    refine Or.inr ⟨(n,n-k), ?_, ?_⟩
    · change (1 ≤ n-k ∧ n-k < n ∧ n.choose (n-k) = t) ∧ 2*(n-k) ≤ n
      exact ⟨⟨by omega, by omega, (Nat.choose_symm hkn.le).trans he⟩, by omega⟩
    · simp only [reflect, Prod.mk.injEq]
      exact ⟨trivial, by omega⟩
  have hu := hL.union (hL.image reflect)
  refine ⟨hu.subset hfull, ?_⟩
  calc
    _ ≤ (L ∪ reflect '' L).ncard := Set.ncard_le_ncard hfull hu
    _ ≤ L.ncard + (reflect '' L).ncard := Set.ncard_union_le _ _
    _ ≤ _ := by rw [two_mul]; exact Nat.add_le_add hcard ((Set.ncard_image_le hL).trans hcard)

end OMA.R_Singmaster_singmaster_R2
