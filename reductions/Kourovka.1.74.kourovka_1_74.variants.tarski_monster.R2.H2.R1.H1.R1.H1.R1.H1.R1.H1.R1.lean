import OMAReductions.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R2_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
Reduction of `Kourovka.1.74.kourovka_1_74.variants.tarski_monster.R2.H2.R1.H1.R1.H1.R1.H1.R1.H1`:
the overlap property of periods in rank `m > 0` (compare Olshanskii, Geometry of defining relations in
groups, Lemmas 18.1 to 18.7 and Section 25; Klyachko, Olshanskii and Osin, arXiv:1210.7895, Section 4).
Credit: @bigdegenenergy

- `H1`: thin cross-cuts. A long strip in rank `m` contains a thin strip of exactly `d` periods.
- `H2`: thin strips of `d` periods are synchronous, only in ranks `0 < r` with `n * r ≤ 7 * h * d * |A|`.
- `H3`: normalizer of a simple word, only in ranks `0 < r` with `n * r ≤ 10 * h * |A|`.
- `main`: the words in `H2` and `H3` are short, so the perimeter bound in the lower ranks moves the
  relation down from rank `m` to such a small rank `r` (`descend`). If `r = 0`, the group is free, and both
  statements are proved here (`free_sync`, `free_normalizer`). So `H2` and `H3` are not necessary for
  periods with length less than `n / (7 * h * d)`.
`H1`, `H2` and `H3` are still statements about graded diagrams.
-/

namespace OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Filter FreeGroup Subgroup Encodable

/-- A factor of a reduced word is reduced. -/
lemma factor {a b c : List (Fin 2 × Bool)} (h : IsReduced (a ++ (b ++ c))) : IsReduced b :=
  (List.isChain_append.mp (List.isChain_append.mp h).2.1).1

/-- Free reduction of a product of two reduced words. -/
lemma cancel (L₂ : List (Fin 2 × Bool)) : ∀ L₁ : List (Fin 2 × Bool), IsReduced L₁ → IsReduced L₂ →
    ∃ P C S, L₁ = P ++ C ∧ L₂ = invRev C ++ S ∧ IsReduced (P ++ S) := by
  induction L₂ with
  | nil => intro L₁ h1 _; exact ⟨L₁, [], [], by simp, by simp, by simpa using h1⟩
  | cons y T ih =>
    intro L₁ h1 h2
    rcases List.eq_nil_or_concat L₁ with rfl | ⟨P₀, x, rfl⟩
    · exact ⟨[], [], y :: T, by simp, by simp, by simpa using h2⟩
    · by_cases h : x.1 = y.1 ∧ x.2 ≠ y.2
      · obtain ⟨P, C, S, e1, e2, e3⟩ := ih P₀ (factor (a := []) (c := [x]) (by rw [List.concat_eq_append] at h1; simpa using h1)) (factor (a := [y]) (c := []) (by simpa using h2))
        refine ⟨P, C ++ [x], S, by simp [e1], ?_, e3⟩
        have hy : y = (x.1, !x.2) := Prod.ext h.1.symm (by
          have := h.2
          cases h3 : x.2 <;> cases h4 : y.2 <;> simp_all)
        rw [e2, invRev_append, hy]
        simp [invRev]
      · refine ⟨P₀ ++ [x], [], y :: T, by simp, by simp, ?_⟩
        refine List.isChain_append.mpr ⟨by rw [List.concat_eq_append] at h1; exact h1, h2, ?_⟩
        intro a ha b hb hab
        simp at ha hb
        subst ha hb
        by_contra hc
        exact h ⟨hab, hc⟩

lemma pow_word {A : FreeGroup (Fin 2)} (hc : IsCyclicallyReduced A.toWord) (i : ℕ) :
    (A ^ i).toWord = (List.replicate i A.toWord).flatten := by
  rw [toWord_pow]
  exact (hc.flatten_replicate i).isReduced.reduce_eq

lemma mk_word {L : List (Fin 2 × Bool)} (h : IsReduced L) : (FreeGroup.mk L).toWord = L := by
  rw [toWord_mk, h.reduce_eq]

/-- Short ends do not cancel the middle of a power. -/
lemma mid {A U V : FreeGroup (Fin 2)} (hc : IsCyclicallyReduced A.toWord) (i j : ℕ)
    (hU : U.norm < i * A.norm) (hV : V.norm < j * A.norm) :
    (U * A ^ i * (A ^ j * V)).toWord = (U * A ^ i).toWord ++ (A ^ j * V).toWord := by
  have hi := pow_word hc i
  have hj := pow_word hc j
  have li : (A ^ i).toWord.length = i * A.norm := by rw [hi]; simp [FreeGroup.norm]
  have lj : (A ^ j).toWord.length = j * A.norm := by rw [hj]; simp [FreeGroup.norm]
  have hij : IsReduced ((A ^ i).toWord ++ (A ^ j).toWord) := by
    rw [hi, hj, ← List.flatten_append, ← List.replicate_add]
    exact (hc.flatten_replicate _).isReduced
  obtain ⟨P, C, S, e1, e2, e3⟩ := cancel (A ^ i).toWord U.toWord isReduced_toWord isReduced_toWord
  obtain ⟨P', C', S', f1, f2, f3⟩ := cancel V.toWord (A ^ j).toWord isReduced_toWord isReduced_toWord
  have key : ∀ (P C S : List (Fin 2 × Bool)), FreeGroup.mk (P ++ C) * FreeGroup.mk (invRev C ++ S) =
      FreeGroup.mk (P ++ S) := by
    intro P C S
    rw [← mul_mk, ← mul_mk, ← inv_mk, ← mul_mk]
    group
  have g1 : U * A ^ i = FreeGroup.mk (P ++ S) := by
    rw [← key P C S, ← e1, ← e2, mk_toWord, mk_toWord]
  have g2 : A ^ j * V = FreeGroup.mk (P' ++ S') := by
    rw [← key P' C' S', ← f1, ← f2, mk_toWord, mk_toWord]
  have hS : S ≠ [] := by
    rintro rfl
    have h1 := congrArg List.length e1
    have h2 := congrArg List.length e2
    simp only [List.length_append, invRev_length, List.length_nil] at h1 h2
    rw [li] at h2
    have : U.norm = U.toWord.length := rfl
    omega
  have hP : P' ≠ [] := by
    rintro rfl
    have h1 := congrArg List.length f1
    have h2 := congrArg List.length f2
    simp only [List.length_append, invRev_length, List.length_nil] at h1 h2
    rw [lj] at h1
    have : V.norm = V.toWord.length := rfl
    omega
  have hSP : IsReduced (S ++ P') := factor (a := invRev C) (c := C') (by rw [e2, f1] at hij; simpa using hij)
  have hall : IsReduced ((P ++ S) ++ (P' ++ S')) :=
    IsReduced.append_overlap e3 (by rw [← List.append_assoc]; exact IsReduced.append_overlap hSP f3 hP) hS
  rw [g1, g2, mul_mk, mk_word hall, mk_word e3, mk_word f3]

/-- A factor of a periodic word, with the length of the period. -/
lemma per_pre {b w : List (Fin 2 × Bool)} (hl : w.length = b.length) (hb : 0 < b.length) :
    ∀ (N : ℕ) (x : List (Fin 2 × Bool)), x ++ w <+: (List.replicate N b).flatten →
    ∃ c q, q < b.length ∧ x = (List.replicate c b).flatten ++ b.take q ∧ w = b.drop q ++ b.take q := by
  intro N
  induction N with
  | zero =>
    intro x h
    have := h.length_le
    simp only [List.length_append, List.replicate_zero, List.flatten_nil, List.length_nil] at this
    omega
  | succ N ih =>
    intro x h
    rw [List.replicate_succ, List.flatten_cons] at h
    by_cases hx : b.length ≤ x.length
    · have h1 : b <+: x := List.prefix_of_prefix_length_le (List.prefix_append _ _)
        ((List.prefix_append _ _).trans h) hx
      obtain ⟨x', rfl⟩ := h1
      rw [List.append_assoc, List.prefix_append_right_inj] at h
      obtain ⟨c, q, h1, h2, h3⟩ := ih x' h
      exact ⟨c + 1, q, h1, by rw [h2, List.replicate_succ, List.flatten_cons, List.append_assoc], h3⟩
    · have h1 : x <+: b := List.prefix_of_prefix_length_le ((List.prefix_append _ _).trans h)
        (List.prefix_append _ _) (by omega)
      obtain ⟨u, hu⟩ := h1
      have hq : b.take x.length = x := by rw [← hu]; simp
      have hd : b.drop x.length = u := by rw [← hu]; simp
      refine ⟨0, x.length, by omega, by simp [hq], ?_⟩
      rw [hq, hd]
      have hlu := congrArg List.length hu
      simp only [List.length_append] at hlu
      rw [← hu, List.append_assoc, List.prefix_append_right_inj] at h
      refine List.IsPrefix.eq_of_length (List.prefix_of_prefix_length_le h ?_ (by simp; omega)) (by simp; omega)
      cases N with
      | zero =>
        have := h.length_le
        simp at this
        have hx0 : x = [] := List.length_eq_zero_iff.mp (by omega)
        subst hx0
        simp
      | succ N =>
        rw [List.replicate_succ, List.flatten_cons, List.append_assoc, List.prefix_append_right_inj]
        exact (List.prefix_append x _)

lemma core {A B U V : FreeGroup (Fin 2)} (hA : IsCyclicallyReduced A.toWord)
    (hB : IsCyclicallyReduced B.toWord) (hAB : A.norm = B.norm) (hM : 0 < A.norm) (i j N : ℕ)
    (hU : U.norm < i * A.norm) (hV : V.norm < j * A.norm) (he : U * A ^ (i + 1 + j) * V = B ^ N) :
    ∃ c q : ℕ, q < B.norm ∧ U * A ^ i = B ^ c * FreeGroup.mk (B.toWord.take q) ∧
      A.toWord = B.toWord.drop q ++ B.toWord.take q := by
  have h1 := mid (V := 1) hA i 1 hU (by simpa using hM)
  have h2 := mid hA (i + 1) j (hU.trans_le (Nat.mul_le_mul_right _ (Nat.le_succ i))) hV
  rw [pow_one, mul_one] at h1
  have h3 : U * A ^ (i + 1) * (A ^ j * V) = B ^ N := by rw [← he, pow_add A (i + 1) j]; group
  rw [h3, pow_succ, ← mul_assoc, h1, pow_word hB] at h2
  obtain ⟨c, q, hq, hx, hw⟩ := per_pre hAB (by rw [← FreeGroup.norm, ← hAB]; exact hM) N _ ⟨_, h2.symm⟩
  refine ⟨c, q, hq, ?_, hw⟩
  rw [← mk_toWord (x := U * A ^ i), hx, ← mul_mk, ← pow_word hB, mk_toWord]

lemma core_conj {A B U : FreeGroup (Fin 2)} {i c q : ℕ}
    (h : U * A ^ i = B ^ c * FreeGroup.mk (B.toWord.take q))
    (hw : A.toWord = B.toWord.drop q ++ B.toWord.take q) : U * A * U⁻¹ = B := by
  have hA : A = FreeGroup.mk (B.toWord.drop q) * FreeGroup.mk (B.toWord.take q) := by
    rw [mul_mk, ← hw, mk_toWord]
  have hB : B = FreeGroup.mk (B.toWord.take q) * FreeGroup.mk (B.toWord.drop q) := by
    rw [mul_mk, List.take_append_drop, mk_toWord]
  generalize FreeGroup.mk (B.toWord.take q) = Q at *
  generalize FreeGroup.mk (B.toWord.drop q) = R at *
  have h1 : U * A * U⁻¹ = (U * A ^ i) * A * (U * A ^ i)⁻¹ := by group
  have h2 : Q * A * Q⁻¹ = B := by rw [hA, hB]; group
  rw [h1, h]
  calc B ^ c * Q * A * (B ^ c * Q)⁻¹ = B ^ c * (Q * A * Q⁻¹) * (B ^ c)⁻¹ := by group
    _ = B := by rw [h2]; group

lemma inv_cyc {A : FreeGroup (Fin 2)} (h : IsCyclicallyReduced A.toWord) :
    IsCyclicallyReduced A⁻¹.toWord := by
  refine ⟨isReduced_toWord, ?_⟩
  intro a ha b hb hab
  rw [toWord_inv] at ha hb
  simp only [invRev, List.getLast?_reverse, List.head?_reverse, List.head?_map, List.getLast?_map,
    Option.mem_def, Option.map_eq_some_iff] at ha hb
  obtain ⟨u, hu, rfl⟩ := ha
  obtain ⟨v, hv, rfl⟩ := hb
  simp only at hab ⊢
  rw [h.2 v hv u hu hab.symm]

/-- In the free group, a thin strip between two cyclically reduced words of equal length is synchronous. -/
lemma free_sync {A B U V : FreeGroup (Fin 2)} (hA : IsCyclicallyReduced A.toWord)
    (hB : IsCyclicallyReduced B.toWord) (hAB : A.norm = B.norm) (hM : 0 < A.norm) {d : ℕ} (hd : 12 ≤ d)
    (b : ℤ) (hUV : U.norm + V.norm ≤ 4 * A.norm) (he : U * A ^ d * V * B ^ b = 1) :
    U * A * U⁻¹ * B⁻¹ = 1 ∨ U * A * U⁻¹ * B = 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, d = 5 + 1 + j := ⟨d - 6, by omega⟩
  have hV : V.norm < j * A.norm :=
    lt_of_lt_of_le (by omega) (Nat.mul_le_mul_right A.norm (show 5 ≤ j by omega))
  have e := eq_inv_of_mul_eq_one_left he
  rcases le_total b 0 with hb | hb
  · obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hb)
    rw [← zpow_neg, hN, zpow_natCast] at e
    obtain ⟨c, q, _, h1, h2⟩ := core hA hB hAB hM 5 j N (by omega) hV e
    exact Or.inl (by rw [core_conj h1 h2, mul_inv_cancel])
  · obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le hb
    rw [hN, zpow_natCast, ← inv_pow] at e
    obtain ⟨c, q, _, h1, h2⟩ := core hA (inv_cyc hB) (by rw [norm_inv_eq, hAB]) hM 5 j N (by omega) hV e
    exact Or.inr (by rw [core_conj h1 h2, inv_mul_cancel])

/-- Commuting words are powers of one word. -/
lemma comm_words : ∀ (m : ℕ) (u v : List (Fin 2 × Bool)), u.length + v.length ≤ m → u ++ v = v ++ u →
    ∃ z i j, u = (List.replicate i z).flatten ∧ v = (List.replicate j z).flatten := by
  intro m
  induction m with
  | zero =>
    intro u v h _
    have h1 : u = [] := List.length_eq_zero_iff.mp (by omega)
    have h2 : v = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨[], 0, 0, by simp [h1], by simp [h2]⟩
  | succ m ih =>
    have step : ∀ u v : List (Fin 2 × Bool), u.length + v.length ≤ m + 1 → u ++ v = v ++ u →
        u.length ≤ v.length →
        ∃ z i j, u = (List.replicate i z).flatten ∧ v = (List.replicate j z).flatten := by
      intro u v h huv hle
      by_cases hu : u = []
      · exact ⟨v, 0, 1, by simp [hu], by simp⟩
      · have h1 : u <+: v := List.prefix_of_prefix_length_le ⟨v, rfl⟩ ⟨u, huv.symm⟩ hle
        obtain ⟨v', rfl⟩ := h1
        rw [List.append_assoc, List.append_cancel_left_eq] at huv
        have := List.length_pos_iff.mpr hu
        simp only [List.length_append] at h
        obtain ⟨z, i, j, h1, h2⟩ := ih u v' (by omega) huv
        refine ⟨z, i, i + j, h1, ?_⟩
        rw [List.replicate_add, List.flatten_append, ← h1, ← h2]
    intro u v h huv
    rcases le_total u.length v.length with hle | hle
    · exact step u v h huv hle
    · obtain ⟨z, i, j, h1, h2⟩ := step v u (by omega) huv.symm hle
      exact ⟨z, j, i, h2, h1⟩

lemma mk_rep (z : List (Fin 2 × Bool)) (i : ℕ) :
    FreeGroup.mk (List.replicate i z).flatten = FreeGroup.mk z ^ i := by
  induction i with
  | zero => simp [← one_eq_mk]
  | succ i ih => rw [List.replicate_succ, List.flatten_cons, ← mul_mk, ih, pow_succ']

/-- A word that is not conjugate to a shorter word is cyclically reduced. -/
lemma cyc_of_simple {A : FreeGroup (Fin 2)}
    (hs : ∀ B, B.norm < A.norm → ∀ k : ℤ, ¬ ∃ g, g * A * g⁻¹ * (B ^ k)⁻¹ = 1) :
    IsCyclicallyReduced A.toWord := by
  have h := reduceCyclically.conj_conjugator_reduceCyclically A.toWord
  have hr := reduceCyclically.isCyclicallyReduced (isReduced_toWord (x := A))
  generalize reduceCyclically.conjugator A.toWord = C at h
  generalize reduceCyclically A.toWord = R at h hr
  by_cases hC : C = []
  · subst hC
    rw [← h]; simpa using hr
  · exfalso
    have hl := congrArg List.length h
    simp only [List.length_append, invRev_length] at hl
    have := List.length_pos_iff.mpr hC
    refine hs (FreeGroup.mk R) (lt_of_le_of_lt norm_mk_le (by rw [FreeGroup.norm]; omega)) 1
      ⟨(FreeGroup.mk C)⁻¹, ?_⟩
    have hA : A = FreeGroup.mk C * FreeGroup.mk R * (FreeGroup.mk C)⁻¹ := by
      rw [inv_mk, mul_mk, mul_mk, h, mk_toWord]
    rw [hA]; group

/-- The normalizer of a simple word in the free group. -/
lemma free_normalizer {A X : FreeGroup (Fin 2)} (hM : 0 < A.norm)
    (hs : ∀ B, B.norm < A.norm → ∀ k : ℤ, ¬ ∃ g, g * A * g⁻¹ * (B ^ k)⁻¹ = 1)
    (hX : X * A * X⁻¹ * A⁻¹ = 1 ∨ X * A * X⁻¹ * A = 1) : ∃ k : ℤ, X * A ^ k = 1 := by
  have hA := cyc_of_simple hs
  have hlt : X.norm < (X.norm + 1) * A.norm := by nlinarith
  have hlt' : X⁻¹.norm < (X.norm + 1) * A.norm := by rw [norm_inv_eq]; exact hlt
  have hw : A.toWord.length = A.norm := rfl
  rcases hX with hX | hX
  · have he : X * A ^ (X.norm + 1 + 1 + (X.norm + 1)) * X⁻¹ = A ^ (X.norm + 1 + 1 + (X.norm + 1)) := by
      rw [← conj_pow, mul_inv_eq_one.mp hX]
    obtain ⟨c, q, hq, h1, h2⟩ := core hA hA rfl hM _ _ _ hlt hlt' he
    obtain ⟨z, i, j, h3, h4⟩ := comm_words _ (A.toWord.take q) (A.toWord.drop q) le_rfl
      (by rw [List.take_append_drop]; exact h2)
    by_cases hi : A.toWord.take q = []
    · rw [hi, ← one_eq_mk, mul_one] at h1
      refine ⟨((X.norm + 1 : ℕ) : ℤ) - c, ?_⟩
      rw [zpow_sub, zpow_natCast, zpow_natCast, ← mul_assoc, h1, mul_inv_cancel]
    · exfalso
      have hz : z.length ≤ q := by
        have h5 := congrArg List.length h3
        have h6 : i ≠ 0 := by rintro rfl; exact hi (by simpa using h3)
        have h7 : z.length ≤ i * z.length := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h6)
        simp at h5
        omega
      refine hs (FreeGroup.mk z) (lt_of_le_of_lt norm_mk_le (by omega)) ((i + j : ℕ) : ℤ) ⟨1, ?_⟩
      have h5 : A = FreeGroup.mk z ^ (i + j) := by
        rw [pow_add, ← mk_rep, ← mk_rep, ← h3, ← h4, mul_mk, List.take_append_drop, mk_toWord]
      rw [zpow_natCast, ← h5]; group
  · have he : X * A ^ (X.norm + 1 + 1 + (X.norm + 1)) * X⁻¹ = A⁻¹ ^ (X.norm + 1 + 1 + (X.norm + 1)) := by
      rw [← conj_pow, eq_inv_of_mul_eq_one_left hX]
    obtain ⟨c, q, hq, h1, h2⟩ := core hA (inv_cyc hA) (by rw [norm_inv_eq]) hM _ _ _ hlt hlt' he
    have h3 : A.toWord = invRev (A⁻¹.toWord.drop q) ++ invRev (A⁻¹.toWord.take q) := by
      rw [← invRev_append, List.take_append_drop, toWord_inv, invRev_invRev]
    have h4 : A⁻¹.toWord.take q = invRev (A⁻¹.toWord.take q) :=
      (List.append_inj (h2.symm.trans h3) (by rw [invRev_length])).2
    have h5 : FreeGroup.mk (A⁻¹.toWord.take q) = 1 := by
      have h6 : FreeGroup.mk (A⁻¹.toWord.take q) = (FreeGroup.mk (A⁻¹.toWord.take q))⁻¹ := by
        rw [inv_mk, ← h4]
      have h7 : FreeGroup.mk (A⁻¹.toWord.take q) ^ 2 = 1 := by
        rw [pow_two]; nth_rewrite 2 [h6]; rw [mul_inv_cancel]
      exact (pow_eq_one_iff_left (by norm_num)).mp h7
    rw [h5, mul_one] at h1
    refine ⟨((X.norm + 1 : ℕ) : ℤ) + c, ?_⟩
    rw [zpow_add, zpow_natCast, zpow_natCast, ← mul_assoc, h1, inv_pow, inv_mul_cancel]

lemma glue (K : Subgroup (FreeGroup (Fin 2))) [K.Normal]
    (A B X U : FreeGroup (Fin 2)) (k l : ℤ)
    (hA : ((∃ g, g * A * g⁻¹ * B⁻¹ ∈ K) ∨ ∃ g, g * A * g⁻¹ * B⁻¹⁻¹ ∈ K) →
      Encodable.encode A.toWord ≤ Encodable.encode B.toWord)
    (hB : ((∃ g, g * B * g⁻¹ * A⁻¹ ∈ K) ∨ ∃ g, g * B * g⁻¹ * A⁻¹⁻¹ ∈ K) →
      Encodable.encode B.toWord ≤ Encodable.encode A.toWord)
    (hU : (B ^ k * X * A ^ l)⁻¹ * U ∈ K)
    (hc : U * A * U⁻¹ * B⁻¹ ∈ K ∨ U * A * U⁻¹ * B ∈ K)
    (hn : U * A * U⁻¹ * A⁻¹ ∈ K ∨ U * A * U⁻¹ * A ∈ K → ∃ m : ℤ, U * A ^ m ∈ K) :
    A = B ∧ ∃ m : ℤ, X * A ^ m ∈ K := by
  have q : ∀ x, x ∈ K ↔ (QuotientGroup.mk' K) x = 1 := fun x => by
    rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
  have e : A = B := by
    apply FreeGroup.toWord_injective
    apply Encodable.encode_injective
    apply le_antisymm
    · apply hA
      rcases hc with hc | hc
      · exact Or.inl ⟨U, hc⟩
      · exact Or.inr ⟨U, by rwa [inv_inv]⟩
    · apply hB
      rcases hc with hc | hc
      · refine Or.inl ⟨U⁻¹, ?_⟩
        have := Subgroup.Normal.conj_mem ‹K.Normal› _ (K.inv_mem hc) U⁻¹
        convert this using 1
        group
      · refine Or.inr ⟨U⁻¹, ?_⟩
        have := Subgroup.Normal.conj_mem ‹K.Normal› _ hc U⁻¹
        convert Subgroup.Normal.conj_mem ‹K.Normal› _ this A⁻¹ using 1
        group
  subst e
  refine ⟨rfl, ?_⟩
  obtain ⟨m, hm⟩ := hn hc
  refine ⟨l + m + k, ?_⟩
  rw [q] at hU hm ⊢
  rw [_root_.map_mul, _root_.map_inv, _root_.map_mul, _root_.map_mul, map_zpow, map_zpow] at hU
  rw [_root_.map_mul, map_zpow] at hm ⊢
  generalize (QuotientGroup.mk' K) A = a at *
  generalize (QuotientGroup.mk' K) X = x at *
  generalize (QuotientGroup.mk' K) U = u at *
  rw [← inv_mul_eq_one.mp hU] at hm
  have h1 := congrArg (fun z => a ^ (-k) * z * a ^ k) hm
  simp only [mul_one, ← zpow_add, neg_add_cancel, zpow_zero] at h1
  rw [← h1]
  group

/-- Descent: a trivial word is already trivial in a rank that is small in comparison with its length. -/
lemma descend {rel : ℕ → Subgroup (FreeGroup (Fin 2))} {h n m : ℕ} (x : FreeGroup (Fin 2))
    (hE : ∀ i < m, x ∈ rel (i + 1) → x ∉ rel i → n * (i + 1) ≤ h * x.norm) (hx : x ∈ rel m) :
    ∃ r ≤ m, x ∈ rel r ∧ n * r ≤ h * x.norm := by
  classical
  have hex : ∃ r, x ∈ rel r := ⟨m, hx⟩
  have hle : Nat.find hex ≤ m := Nat.find_min' hex hx
  refine ⟨Nat.find hex, hle, Nat.find_spec hex, ?_⟩
  have h1 := Nat.find_spec hex
  have h2 := fun k => Nat.find_min (m := k) hex
  generalize Nat.find hex = r at *
  cases r with
  | zero => simp
  | succ r => exact hE r (by omega) h1 (h2 r (Nat.lt_succ_self r))

lemma norm_pow_le' (A : FreeGroup (Fin 2)) (k : ℕ) : (A ^ k).norm ≤ k * A.norm := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (FreeGroup.norm_mul_le _ _).trans (Nat.add_le_add_right ih _)

lemma norm_zpow_le' (A : FreeGroup (Fin 2)) (k : ℤ) : (A ^ k).norm ≤ k.natAbs * A.norm := by
  rcases Int.natAbs_eq k with hk | hk
  · conv_lhs => rw [hk, zpow_natCast]
    exact norm_pow_le' _ _
  · conv_lhs => rw [hk, zpow_neg, zpow_natCast, norm_inv_eq]
    exact norm_pow_le' _ _

/-- Thin cross-cuts. Let powers of two periods of rank `m + 1` bound a long strip in rank `m`. Then
the strip contains a strip of `d` periods, whose ends have total length at most four periods. The
new end `U` is `X`, moved along the two sides. -/
def H1 : Prop :=
 ∀ᶠ h in atTop, ∀ᶠ d in atTop, ∀ᶠ n in atTop, ∀ᶠ p : ℕ in atTop, p.Prime →
 let F := FreeGroup (Fin 2)
 let cj (K : Subgroup F) (A B : F) := ∃ g, g * A * g⁻¹ * B⁻¹ ∈ K
 ∀ (dc : Subgroup F → (A x y : F) → Prop) (per : Subgroup F → ℕ → F → Prop)
 (sec : Subgroup F → ℕ → Set F) (rel : Set ℕ → ℕ → Subgroup F),
 (∀ K A x y, dc K A x y ↔ ∃ k l : ℤ, (A ^ k * x * A ^ l)⁻¹ * y ∈ K) →
 (∀ K i A, per K i A ↔ A.norm = i ∧ (∀ B, B.norm < i → ∀ k : ℤ, ¬ cj K A (B ^ k)) ∧
  ∀ B, B.norm = i → cj K A B ∨ cj K A B⁻¹ → encode A.toWord ≤ encode B.toWord) →
 (∀ K i, sec K i = {w | ∃ A T, per K i A ∧
  (T ≠ 1 ∧ T.norm ≤ d * A.norm ∧ ∀ S, dc K A T S → T.norm < S.norm ∨
  (T.norm = S.norm ∧ encode T.toWord ≤ encode S.toWord)) ∧
  (((¬ ∃ k : ℤ, (A ^ k)⁻¹ * of 0 ∈ K) ∧ ¬ dc K A (of 0) T ∧ w = of 0 * A ^ n *
  ((List.range (h - 1)).map (fun k => T * A ^ (n + 2 * (k + 1)))).prod) ∨
  ((¬ ∃ k : ℤ, (A ^ k)⁻¹ * of 1 ∈ K) ∧ ¬ dc K A (of 0) (of 1) ∧ ¬ dc K A (of 1) T ∧
  w = of 1 * A ^ (n + 1) *
  ((List.range (h - 1)).map (fun k => T * A ^ (n + 1 + 2 * (k + 1)))).prod))}) →
 (∀ J, rel J 0 = ⊥) →
 (∀ J i, rel J (i + 1) = normalClosure ((rel J i : Set F) ∪
  {w | ∃ A, per (rel J i) (i + 1) A ∧ w = A ^ p} ∪
  {w | i + 1 ∈ J ∧ w ∈ sec (rel J i) (i + 1)})) →
 let E := fun J i => ∀ y ∈ rel J (i + 1), y ∉ rel J i →
  (i + 1 ∈ J → n * (i + 1) ≤ h * y.norm) ∧ (i + 1 ∉ J → p * (i + 1) ≤ h * y.norm)
 let Q := fun J i => ∀ A B X Y, per (rel J i) (i + 1) A → per (rel J i) (i + 1) B →
  ∀ s t : ℤ, n ≤ h * s → h * (X.norm + Y.norm) ≤ s * (i + 1) →
  X * A ^ s * Y * B ^ t ∈ rel J i → A = B ∧ ∃ k : ℤ, X * A ^ k ∈ rel J i
 ∀ m, 0 < m → (∀ I, ∀ i < m, E I i ∧ Q I i) → ∀ J A B X Y,
  per (rel J m) (m + 1) A → per (rel J m) (m + 1) B → ∀ s t : ℤ, n ≤ h * s →
  h * (X.norm + Y.norm) ≤ s * (m + 1) → X * A ^ s * Y * B ^ t ∈ rel J m →
  ∃ U V, ∃ b k l : ℤ, |b| ≤ 2 * d ∧ U.norm + V.norm ≤ 4 * (m + 1) ∧
  U * A ^ d * V * B ^ b ∈ rel J m ∧ (B ^ k * X * A ^ l)⁻¹ * U ∈ rel J m

/-- Thin strips are synchronous, in a rank `r` that is very small in comparison with the length of
the words: `n * r ≤ 7 * h * d * |A|`. The words `A` and `B` are not conjugate in rank `r` to powers
of shorter words. -/
def H2 : Prop :=
 ∀ᶠ h in atTop, ∀ᶠ d in atTop, ∀ᶠ n in atTop, ∀ᶠ p : ℕ in atTop, p.Prime →
 let F := FreeGroup (Fin 2)
 let cj (K : Subgroup F) (A B : F) := ∃ g, g * A * g⁻¹ * B⁻¹ ∈ K
 let sm (K : Subgroup F) (A : F) := ∀ B : F, B.norm < A.norm → ∀ k : ℤ, ¬ cj K A (B ^ k)
 ∀ (dc : Subgroup F → (A x y : F) → Prop) (per : Subgroup F → ℕ → F → Prop)
 (sec : Subgroup F → ℕ → Set F) (rel : Set ℕ → ℕ → Subgroup F),
 (∀ K A x y, dc K A x y ↔ ∃ k l : ℤ, (A ^ k * x * A ^ l)⁻¹ * y ∈ K) →
 (∀ K i A, per K i A ↔ A.norm = i ∧ (∀ B, B.norm < i → ∀ k : ℤ, ¬ cj K A (B ^ k)) ∧
  ∀ B, B.norm = i → cj K A B ∨ cj K A B⁻¹ → encode A.toWord ≤ encode B.toWord) →
 (∀ K i, sec K i = {w | ∃ A T, per K i A ∧
  (T ≠ 1 ∧ T.norm ≤ d * A.norm ∧ ∀ S, dc K A T S → T.norm < S.norm ∨
  (T.norm = S.norm ∧ encode T.toWord ≤ encode S.toWord)) ∧
  (((¬ ∃ k : ℤ, (A ^ k)⁻¹ * of 0 ∈ K) ∧ ¬ dc K A (of 0) T ∧ w = of 0 * A ^ n *
  ((List.range (h - 1)).map (fun k => T * A ^ (n + 2 * (k + 1)))).prod) ∨
  ((¬ ∃ k : ℤ, (A ^ k)⁻¹ * of 1 ∈ K) ∧ ¬ dc K A (of 0) (of 1) ∧ ¬ dc K A (of 1) T ∧
  w = of 1 * A ^ (n + 1) *
  ((List.range (h - 1)).map (fun k => T * A ^ (n + 1 + 2 * (k + 1)))).prod))}) →
 (∀ J, rel J 0 = ⊥) →
 (∀ J i, rel J (i + 1) = normalClosure ((rel J i : Set F) ∪
  {w | ∃ A, per (rel J i) (i + 1) A ∧ w = A ^ p} ∪
  {w | i + 1 ∈ J ∧ w ∈ sec (rel J i) (i + 1)})) →
 let E := fun J i => ∀ y ∈ rel J (i + 1), y ∉ rel J i →
  (i + 1 ∈ J → n * (i + 1) ≤ h * y.norm) ∧ (i + 1 ∉ J → p * (i + 1) ≤ h * y.norm)
 let Q := fun J i => ∀ A B X Y, per (rel J i) (i + 1) A → per (rel J i) (i + 1) B →
  ∀ s t : ℤ, n ≤ h * s → h * (X.norm + Y.norm) ≤ s * (i + 1) →
  X * A ^ s * Y * B ^ t ∈ rel J i → A = B ∧ ∃ k : ℤ, X * A ^ k ∈ rel J i
 ∀ r, 0 < r → (∀ I, ∀ i ≤ r, E I i ∧ Q I i) → ∀ J A B U V, A.norm = B.norm →
  n * r ≤ 7 * h * d * A.norm → sm (rel J r) A → sm (rel J r) B → ∀ b : ℤ, |b| ≤ 2 * d →
  U.norm + V.norm ≤ 4 * A.norm → U * A ^ d * V * B ^ b ∈ rel J r →
  U * A * U⁻¹ * B⁻¹ ∈ rel J r ∨ U * A * U⁻¹ * B ∈ rel J r

/-- The normalizer of a simple word, in a rank `r` that is very small in comparison with the length
of the word: `n * r ≤ 10 * h * |A|`. -/
def H3 : Prop :=
 ∀ᶠ h in atTop, ∀ᶠ d in atTop, ∀ᶠ n in atTop, ∀ᶠ p : ℕ in atTop, p.Prime →
 let F := FreeGroup (Fin 2)
 let cj (K : Subgroup F) (A B : F) := ∃ g, g * A * g⁻¹ * B⁻¹ ∈ K
 let sm (K : Subgroup F) (A : F) := ∀ B : F, B.norm < A.norm → ∀ k : ℤ, ¬ cj K A (B ^ k)
 ∀ (dc : Subgroup F → (A x y : F) → Prop) (per : Subgroup F → ℕ → F → Prop)
 (sec : Subgroup F → ℕ → Set F) (rel : Set ℕ → ℕ → Subgroup F),
 (∀ K A x y, dc K A x y ↔ ∃ k l : ℤ, (A ^ k * x * A ^ l)⁻¹ * y ∈ K) →
 (∀ K i A, per K i A ↔ A.norm = i ∧ (∀ B, B.norm < i → ∀ k : ℤ, ¬ cj K A (B ^ k)) ∧
  ∀ B, B.norm = i → cj K A B ∨ cj K A B⁻¹ → encode A.toWord ≤ encode B.toWord) →
 (∀ K i, sec K i = {w | ∃ A T, per K i A ∧
  (T ≠ 1 ∧ T.norm ≤ d * A.norm ∧ ∀ S, dc K A T S → T.norm < S.norm ∨
  (T.norm = S.norm ∧ encode T.toWord ≤ encode S.toWord)) ∧
  (((¬ ∃ k : ℤ, (A ^ k)⁻¹ * of 0 ∈ K) ∧ ¬ dc K A (of 0) T ∧ w = of 0 * A ^ n *
  ((List.range (h - 1)).map (fun k => T * A ^ (n + 2 * (k + 1)))).prod) ∨
  ((¬ ∃ k : ℤ, (A ^ k)⁻¹ * of 1 ∈ K) ∧ ¬ dc K A (of 0) (of 1) ∧ ¬ dc K A (of 1) T ∧
  w = of 1 * A ^ (n + 1) *
  ((List.range (h - 1)).map (fun k => T * A ^ (n + 1 + 2 * (k + 1)))).prod))}) →
 (∀ J, rel J 0 = ⊥) →
 (∀ J i, rel J (i + 1) = normalClosure ((rel J i : Set F) ∪
  {w | ∃ A, per (rel J i) (i + 1) A ∧ w = A ^ p} ∪
  {w | i + 1 ∈ J ∧ w ∈ sec (rel J i) (i + 1)})) →
 let E := fun J i => ∀ y ∈ rel J (i + 1), y ∉ rel J i →
  (i + 1 ∈ J → n * (i + 1) ≤ h * y.norm) ∧ (i + 1 ∉ J → p * (i + 1) ≤ h * y.norm)
 let Q := fun J i => ∀ A B X Y, per (rel J i) (i + 1) A → per (rel J i) (i + 1) B →
  ∀ s t : ℤ, n ≤ h * s → h * (X.norm + Y.norm) ≤ s * (i + 1) →
  X * A ^ s * Y * B ^ t ∈ rel J i → A = B ∧ ∃ k : ℤ, X * A ^ k ∈ rel J i
 ∀ r, 0 < r → (∀ I, ∀ i ≤ r, E I i ∧ Q I i) → ∀ J A X, n * r ≤ 10 * h * A.norm →
  sm (rel J r) A → X.norm ≤ 4 * A.norm →
  X * A * X⁻¹ * A⁻¹ ∈ rel J r ∨ X * A * X⁻¹ * A ∈ rel J r → ∃ k : ℤ, X * A ^ k ∈ rel J r

theorem main : H1 → H2 → H3 → OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R2_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro thin sync normalizer
  unfold OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R2_H2_R1_H1_R1_H1_R1_H1_R1.H1
  filter_upwards [thin, sync, normalizer, eventually_ge_atTop 1] with h thin sync normalizer hh
  filter_upwards [thin, sync, normalizer, eventually_ge_atTop 12] with d thin sync normalizer hd
  filter_upwards [thin, sync, normalizer, eventually_gt_atTop (20 * h * d)] with n thin sync normalizer hn
  filter_upwards [thin, sync, normalizer, eventually_ge_atTop n] with p thin sync normalizer hnp
  intro hp F dc per sec rel hdc hper hsec h0 hR E Q m hm ih J A B X Y hA hB s t hs hXY hst
  obtain ⟨U, V, b, k, l, hb, hUV, hab, hU⟩ :=
    thin hp dc per sec rel hdc hper hsec h0 hR m hm ih J A B X Y hA hB s t hs hXY hst
  have hA' := (hper _ _ _).mp hA
  have hB' := (hper _ _ _).mp hB
  have hAn := hA'.1
  have hBn := hB'.1
  have hmono : Monotone (rel J) := monotone_nat_of_le_succ (fun i x hx => by
    rw [hR]; exact Subgroup.subset_normalClosure (Or.inl (Or.inl hx)))
  have hN : (rel J m).Normal := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [Nat.succ_eq_add_one, hR]; exact Subgroup.normalClosure_normal
  have hE : ∀ x : FreeGroup (Fin 2), ∀ i < m, x ∈ rel J (i + 1) → x ∉ rel J i →
      n * (i + 1) ≤ h * x.norm := by
    intro x i hi h1 h2
    have h3 := (ih J i hi).1 x h1 h2
    by_cases hj : i + 1 ∈ J
    · exact h3.1 hj
    · exact (Nat.mul_le_mul_right _ hnp).trans (h3.2 hj)
  have hsimple : ∀ C : FreeGroup (Fin 2), per (rel J m) (m + 1) C → ∀ r ≤ m, ∀ D : FreeGroup (Fin 2),
      D.norm < C.norm → ∀ k : ℤ, ¬ ∃ g, g * C * g⁻¹ * (D ^ k)⁻¹ ∈ rel J r := by
    intro C hC r hr D hD k hg
    have hC' := (hper _ _ _).mp hC
    obtain ⟨g, hg⟩ := hg
    exact hC'.2.1 D (by rw [← hC'.1]; exact hD) k ⟨g, hmono hr hg⟩
  have small : ∀ r, r ≤ m → n * r ≤ 10 * h * d * (m + 1) → r < m := by
    intro r hr hle
    rcases hr.lt_or_eq with h1 | rfl
    · exact h1
    · exfalso
      have h1 : 20 * h * d * r < n * r := Nat.mul_lt_mul_of_pos_right hn hm
      have h2 : 10 * h * d * (r + 1) ≤ 10 * h * d * (2 * r) := Nat.mul_le_mul_left _ (by omega)
      have h3 : 10 * h * d * (2 * r) = 20 * h * d * r := by ring
      omega
  have hMpos : 0 < A.norm := by omega
  -- the thin strip is synchronous
  have hc : U * A * U⁻¹ * B⁻¹ ∈ rel J m ∨ U * A * U⁻¹ * B ∈ rel J m := by
    have hlen : (U * A ^ d * V * B ^ b).norm ≤ 7 * d * (m + 1) := by
      have h1 := FreeGroup.norm_mul_le (U * A ^ d * V) (B ^ b)
      have h2 := FreeGroup.norm_mul_le (U * A ^ d) V
      have h3 := FreeGroup.norm_mul_le U (A ^ d)
      have h4 := norm_pow_le' A d
      have h5 := norm_zpow_le' B b
      rw [hAn] at h4
      rw [hBn] at h5
      have h6 : b.natAbs * (m + 1) ≤ 2 * d * (m + 1) :=
        Nat.mul_le_mul_right _ (by have := abs_le.mp hb; omega)
      have h7 : 4 * (m + 1) ≤ 4 * d * (m + 1) := Nat.mul_le_mul_right _ (by omega)
      have h8 : 7 * d * (m + 1) = 4 * d * (m + 1) + d * (m + 1) + 2 * d * (m + 1) := by ring
      omega
    obtain ⟨r, hr, hw, hnr⟩ := descend (rel := rel J) (h := h) (n := n) _ (hE _) hab
    have hnr' : n * r ≤ 7 * h * d * A.norm := by
      rw [hAn]
      calc n * r ≤ h * (7 * d * (m + 1)) := hnr.trans (Nat.mul_le_mul_left _ hlen)
        _ = 7 * h * d * (m + 1) := by ring
    have hrm : r < m := small r hr (hnr'.trans (by
      rw [hAn]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num)))))
    have hres : U * A * U⁻¹ * B⁻¹ ∈ rel J r ∨ U * A * U⁻¹ * B ∈ rel J r := by
      rcases Nat.eq_zero_or_pos r with rfl | hr0
      · have sA := hsimple A hA 0 hr
        have sB := hsimple B hB 0 hr
        rw [h0] at hw ⊢
        simp only [h0, Subgroup.mem_bot] at sA sB hw ⊢
        exact free_sync (cyc_of_simple sA) (cyc_of_simple sB) (hAn.trans hBn.symm) hMpos hd b
          (by rw [hAn]; exact hUV) hw
      · exact sync hp dc per sec rel hdc hper hsec h0 hR r hr0 (fun I i hi => ih I i (by omega)) J A B U V
          (hAn.trans hBn.symm) hnr' (hsimple A hA r hr) (hsimple B hB r hr) b hb
          (by rw [hAn]; exact hUV) hw
    exact hres.imp (fun h => hmono hr h) (fun h => hmono hr h)
  -- the normalizer of the period
  have hn' : U * A * U⁻¹ * A⁻¹ ∈ rel J m ∨ U * A * U⁻¹ * A ∈ rel J m → ∃ k : ℤ, U * A ^ k ∈ rel J m := by
    have hUn : U.norm ≤ 4 * A.norm := by omega
    have go : ∀ A' : FreeGroup (Fin 2), A'.norm = A.norm → U * A * U⁻¹ * A' ∈ rel J m →
        ∃ r < m, U * A * U⁻¹ * A' ∈ rel J r ∧ n * r ≤ 10 * h * A.norm := by
      intro A' hA2 hw
      have hlen : (U * A * U⁻¹ * A').norm ≤ 10 * A.norm := by
        have h1 := FreeGroup.norm_mul_le (U * A * U⁻¹) A'
        have h2 := FreeGroup.norm_mul_le (U * A) U⁻¹
        have h3 := FreeGroup.norm_mul_le U A
        rw [norm_inv_eq] at h2
        omega
      obtain ⟨r, hr, hw', hnr⟩ := descend (rel := rel J) (h := h) (n := n) _ (hE _) hw
      have hnr' : n * r ≤ 10 * h * A.norm :=
        calc n * r ≤ h * (10 * A.norm) := hnr.trans (Nat.mul_le_mul_left _ hlen)
          _ = 10 * h * A.norm := by ring
      refine ⟨r, small r hr (hnr'.trans ?_), hw', hnr'⟩
      rw [hAn]
      exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))
    have fin : ∀ r < m, n * r ≤ 10 * h * A.norm →
        U * A * U⁻¹ * A⁻¹ ∈ rel J r ∨ U * A * U⁻¹ * A ∈ rel J r → ∃ k : ℤ, U * A ^ k ∈ rel J m := by
      intro r hr hnr hw
      rcases Nat.eq_zero_or_pos r with rfl | hr0
      · have sA := hsimple A hA 0 hr.le
        rw [h0] at hw
        simp only [h0, Subgroup.mem_bot] at sA hw
        obtain ⟨k, hk⟩ := free_normalizer hMpos sA hw
        exact ⟨k, by rw [hk]; exact one_mem _⟩
      · obtain ⟨k, hk⟩ := normalizer hp dc per sec rel hdc hper hsec h0 hR r hr0
          (fun I i hi => ih I i (by omega)) J A U hnr (hsimple A hA r hr.le) hUn hw
        exact ⟨k, hmono hr.le hk⟩
    rintro (hw | hw)
    · obtain ⟨r, hr, hw', hnr⟩ := go A⁻¹ norm_inv_eq hw
      exact fin r hr hnr (Or.inl hw')
    · obtain ⟨r, hr, hw', hnr⟩ := go A rfl hw
      exact fin r hr hnr (Or.inr hw')
  exact glue (rel J m) A B X U k l (hA'.2.2 B hBn) (hB'.2.2 A hAn) hU hc hn'

end OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
