import OMAReductions.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R2_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
Reduction of `Kourovka.1.74.kourovka_1_74.variants.tarski_monster.R2.H2.R1.H1.R1.H1.R1.H1`, the perimeter bound
for the step to a rank `m + 1 ∉ J`, `m > 0` (Klyachko, Olshanskii and Osin, arXiv:1210.7895,
Section 4; Olshanskii, Geometry of defining relations in groups, Sections 18, 22, 23 and 25).
Credit: @bigdegenenergy

`E J i` is the perimeter bound for a word that dies in rank `i + 1` and not before. `Q J i` is the
overlap property of periods: a long thin strip in rank `i` between powers of two periods of rank
`i + 1` occurs only if the periods are equal, and then the short side is a power of the period.
- `H1`: overlap property in rank `m > 0`, from `E` and `Q` in all lower ranks, for all index sets.
- `H2`: diagram count. `E` in the lower ranks and `Q` up to rank `m` give the bound for rank `m + 1`.
  The classical range is excluded: there is a relator of the second type, or `p` is not large in
  comparison with `m`.
- `H3`: classical range. All relators are `p`-th powers of words of length at most `r`, and `p` is
  large in comparison with `r`.
- `main`: induction on the rank, with a direct proof of `Q` in rank zero (the free group), and a
  proof that a rank without relators of the second type has the presentation of `H3`.
`H1` and `H2` are still deep statements about graded diagrams.
-/

namespace OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R2_H2_R1_H1_R1_H1_R1_H1_R1

open Filter FreeGroup

/-- The exponent sum of one letter is at most the length. -/
lemma expsum_le (a : Fin 2) (x : FreeGroup (Fin 2)) :
    |Multiplicative.toAdd (FreeGroup.lift (fun c : Fin 2 =>
      Multiplicative.ofAdd (if c = a then (1 : ℤ) else 0)) x)| ≤ x.norm := by
  have key : ∀ L : List (Fin 2 × Bool), |Multiplicative.toAdd (FreeGroup.lift (fun c : Fin 2 =>
      Multiplicative.ofAdd (if c = a then (1 : ℤ) else 0)) (FreeGroup.mk L))| ≤ L.length := by
    intro L
    induction L with
    | nil => simp [← FreeGroup.one_eq_mk]
    | cons z L ih =>
      have e : (FreeGroup.mk (z :: L) : FreeGroup (Fin 2)) = FreeGroup.mk [z] * FreeGroup.mk L := by
        rw [FreeGroup.mul_mk]; rfl
      rw [e, _root_.map_mul, toAdd_mul]
      refine (abs_add_le _ _).trans ?_
      have h1 : |Multiplicative.toAdd (FreeGroup.lift (fun c : Fin 2 =>
          Multiplicative.ofAdd (if c = a then (1 : ℤ) else 0)) (FreeGroup.mk [z]))| ≤ 1 := by
        rcases z with ⟨c, b⟩
        by_cases hc : c = a <;> cases b <;> simp [FreeGroup.lift_mk, hc]
      push_cast [List.length_cons]
      linarith
  have := key x.toWord
  rwa [FreeGroup.mk_toWord] at this

/-- A letter. -/
lemma letter_of_norm {A : FreeGroup (Fin 2)} (hA : A.norm = 1) :
    ∃ z : Fin 2 × Bool, A = FreeGroup.mk [z] := by
  obtain ⟨z, hz⟩ := List.length_eq_one_iff.mp hA
  exact ⟨z, by rw [← hz, FreeGroup.mk_toWord]⟩

/-- Powers of a letter are one block. -/
lemma letter_zpow (z : Fin 2 × Bool) (k : ℤ) : ∃ b : Bool,
    (FreeGroup.mk [z] : FreeGroup (Fin 2)) ^ k = FreeGroup.mk (List.replicate k.natAbs (z.1, b)) := by
  have hp : ∀ (y : Fin 2 × Bool) (q : ℕ),
      (FreeGroup.mk [y] : FreeGroup (Fin 2)) ^ q = FreeGroup.mk (List.replicate q y) := by
    intro y q
    induction q with
    | zero => simp [← FreeGroup.one_eq_mk]
    | succ q ih => rw [pow_succ, ih, FreeGroup.mul_mk, List.replicate_succ']
  rcases Int.natAbs_eq k with hk | hk
  · exact ⟨z.2, by conv_lhs => rw [hk, zpow_natCast, hp]⟩
  · refine ⟨!z.2, ?_⟩
    conv_lhs => rw [hk, zpow_neg, zpow_natCast, ← inv_pow, FreeGroup.inv_mk]
    exact hp (z.1, !z.2) _

/-- Overlap of two powers of letters in the free group: the base case of the overlap property. -/
lemma zero_overlap {A B X Y : FreeGroup (Fin 2)} (hA : A.norm = 1) (hB : B.norm = 1)
    (hBA : B ≠ A⁻¹) {s t : ℤ} (hs : 0 < s) (hlen : 2 * ((X.norm : ℤ) + Y.norm) ≤ s)
    (he : X * A ^ s * Y * B ^ t = 1) : A = B ∧ ∃ k : ℤ, X * A ^ k = 1 := by
  classical
  obtain ⟨z, rfl⟩ := letter_of_norm hA
  obtain ⟨y, rfl⟩ := letter_of_norm hB
  have hyz : y.1 = z.1 := by
    by_contra hne
    have h1 := congrArg (fun g => Multiplicative.toAdd (FreeGroup.lift (fun c : Fin 2 =>
      Multiplicative.ofAdd (if c = z.1 then (1 : ℤ) else 0)) g)) he
    have hX := abs_le.mp (expsum_le z.1 X)
    have hY := abs_le.mp (expsum_le z.1 Y)
    rcases z with ⟨a, b⟩
    rcases y with ⟨c, b'⟩
    simp only at hne hX hY
    simp only [_root_.map_mul, _root_.map_zpow, toAdd_mul, toAdd_zpow, _root_.map_one, toAdd_one] at h1
    have e1 : Multiplicative.toAdd (FreeGroup.lift (fun c : Fin 2 =>
        Multiplicative.ofAdd (if c = a then (1 : ℤ) else 0)) (FreeGroup.mk [(c, b')])) = 0 := by
      cases b' <;> simp [FreeGroup.lift_mk, hne]
    rw [e1] at h1
    cases b <;> simp [FreeGroup.lift_mk] at h1 <;> omega
  have hAB : y = z := by
    rcases z with ⟨a, b⟩
    rcases y with ⟨c, b'⟩
    simp only at hyz
    subst hyz
    by_cases hb : b' = b
    · rw [hb]
    · exfalso
      apply hBA
      rw [FreeGroup.inv_mk]
      have : b' = !b := by cases b <;> cases b' <;> simp_all
      subst this
      rfl
  subst hAB
  refine ⟨rfl, ?_⟩
  set A : FreeGroup (Fin 2) := FreeGroup.mk [y] with hAdef
  -- strip the letter `A` from both ends of `X`
  let P : ℕ → Prop := fun c => ∃ (i j : ℤ) (C : FreeGroup (Fin 2)), X = A ^ i * C * A ^ j ∧
    i.natAbs + C.norm + j.natAbs ≤ X.norm ∧ C.norm = c
  have hex : ∃ c, P c := ⟨_, 0, 0, X, by simp, by simp, rfl⟩
  obtain ⟨i, j, C, hX, hijC, hCn⟩ := Nat.find_spec hex
  have hmin : ∀ (i j : ℤ) (C' : FreeGroup (Fin 2)), X = A ^ i * C' * A ^ j →
      i.natAbs + C'.norm + j.natAbs ≤ X.norm → C.norm ≤ C'.norm := fun i j C' h1 h2 => by
    rw [hCn]; exact Nat.find_min' hex ⟨i, j, C', h1, h2, rfl⟩
  by_cases hC1 : C = 1
  · exact ⟨-(i + j), by rw [hX, hC1, mul_one, ← zpow_add, ← zpow_add, add_neg_cancel, zpow_zero]⟩
  exfalso
  have letter_eq : ∀ x : Fin 2 × Bool, x.1 = y.1 → ∃ e : ℤ, e.natAbs = 1 ∧ FreeGroup.mk [x] = A ^ e := by
    intro x hx
    by_cases hb : x.2 = y.2
    · exact ⟨1, rfl, by rw [zpow_one, hAdef, Prod.ext hx hb]⟩
    · refine ⟨-1, rfl, ?_⟩
      rw [zpow_neg, zpow_one, hAdef, FreeGroup.inv_mk]
      have : x = (y.1, !y.2) := Prod.ext hx (by
        cases h1 : x.2 <;> cases h2 : y.2 <;> simp_all)
      rw [this]
      rfl
  have hhead : ∀ x w, C.toWord = x :: w → x.1 ≠ y.1 := by
    intro x w hw hx
    obtain ⟨e, he1, he2⟩ := letter_eq x hx
    have h1 : C = A ^ e * FreeGroup.mk w := by
      rw [← he2, FreeGroup.mul_mk, List.singleton_append, ← hw, FreeGroup.mk_toWord]
    have h2 : (FreeGroup.mk w : FreeGroup (Fin 2)).norm ≤ w.length := FreeGroup.norm_mk_le
    have h3 : C.norm = w.length + 1 := by rw [FreeGroup.norm, hw]; rfl
    have h4 := hmin (i + e) j (FreeGroup.mk w) (by rw [hX, h1, zpow_add]; group) (by omega)
    omega
  have hlast : ∀ x w, C.toWord = w ++ [x] → x.1 ≠ y.1 := by
    intro x w hw hx
    obtain ⟨e, he1, he2⟩ := letter_eq x hx
    have h1 : C = FreeGroup.mk w * A ^ e := by
      rw [← he2, FreeGroup.mul_mk, ← hw, FreeGroup.mk_toWord]
    have h2 : (FreeGroup.mk w : FreeGroup (Fin 2)).norm ≤ w.length := FreeGroup.norm_mk_le
    have h3 : C.norm = w.length + 1 := by rw [FreeGroup.norm, hw]; simp
    have h4 := hmin i (e + j) (FreeGroup.mk w) (by rw [hX, h1, zpow_add]; group) (by omega)
    omega
  have hCne : C.toWord ≠ [] := fun h => hC1 (FreeGroup.toWord_eq_nil_iff.mp h)
  obtain ⟨b1, hb1⟩ := letter_zpow y (t + i)
  obtain ⟨b2, hb2⟩ := letter_zpow y s
  have heq : A ^ (t + i) * C * A ^ s * C⁻¹ = Y⁻¹ * X⁻¹ * A ^ i := by
    have h1 : Y⁻¹ = A ^ t * (X * A ^ s) := by
      have h2 : X * A ^ s * Y * A ^ t = 1 := he
      have h3 : A ^ t * (X * A ^ s) * Y = 1 := by
        have h4 : A ^ t * (X * A ^ s) * Y = A ^ t * (X * A ^ s * Y * A ^ t) * (A ^ t)⁻¹ := by group
        rw [h4, h2]; group
      exact (eq_inv_of_mul_eq_one_left h3).symm
    rw [h1, hX]
    group
  let W : List (Fin 2 × Bool) := List.replicate (t + i).natAbs (y.1, b1) ++
    (C.toWord ++ (List.replicate s.natAbs (y.1, b2) ++ FreeGroup.invRev C.toWord))
  have hW : A ^ (t + i) * C * A ^ s * C⁻¹ = FreeGroup.mk W := by
    have hCi : C⁻¹ = FreeGroup.mk (FreeGroup.invRev C.toWord) := by
      rw [← FreeGroup.inv_mk, FreeGroup.mk_toWord]
    rw [hb1, hb2, hCi]
    simp only [W, ← FreeGroup.mul_mk, FreeGroup.mk_toWord, mul_assoc]
  have hred : FreeGroup.IsReduced W := by
    have hrep : ∀ (q : ℕ) (b : Bool), FreeGroup.IsReduced (List.replicate q (y.1, b)) :=
      fun q b => List.isChain_replicate_of_rel _ (fun _ => rfl)
    have hCi : FreeGroup.IsReduced (FreeGroup.invRev C.toWord) := by
      rw [← FreeGroup.toWord_inv]; exact FreeGroup.isReduced_toWord
    have hhd : ∀ x ∈ C.toWord.head?, x.1 ≠ y.1 := by
      intro x hx
      obtain ⟨w, hw⟩ := List.head?_eq_some_iff.mp hx
      exact hhead x w hw
    have hlt : ∀ x ∈ C.toWord.getLast?, x.1 ≠ y.1 := by
      intro x hx
      obtain ⟨w, hw⟩ := List.getLast?_eq_some_iff.mp hx
      exact hlast x w hw
    have hhi : ∀ x ∈ (FreeGroup.invRev C.toWord).head?, x.1 ≠ y.1 := by
      intro x hx
      simp only [FreeGroup.invRev, List.head?_reverse, List.getLast?_map, Option.mem_def,
        Option.map_eq_some_iff] at hx
      obtain ⟨u, hu, rfl⟩ := hx
      exact hlt u hu
    have hmem : ∀ (q : ℕ) (b : Bool), ∀ x ∈ (List.replicate q (y.1, b)), x.1 = y.1 := by
      intro q b x hx
      rw [List.eq_of_mem_replicate hx]
    refine List.isChain_append.mpr ⟨hrep _ _, List.isChain_append.mpr ⟨FreeGroup.isReduced_toWord,
      List.isChain_append.mpr ⟨hrep _ _, hCi, ?_⟩, ?_⟩, ?_⟩
    · intro x hx u hu hxu
      exact absurd (hxu.symm.trans (hmem _ _ x (List.mem_of_getLast? hx))) (hhi u hu)
    · intro x hx u hu hxu
      have hs0 : s.natAbs ≠ 0 := by omega
      obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hs0
      rw [hq, List.replicate_succ, List.cons_append, List.head?_cons, Option.mem_def,
        Option.some.injEq] at hu
      subst hu
      exact absurd hxu (hlt x hx)
    · intro x hx u hu hxu
      rw [List.head?_append_of_ne_nil _ hCne] at hu
      exact absurd (hxu.symm.trans (hmem _ _ x (List.mem_of_getLast? hx))) (hhd u hu)
  have hn1 : (A ^ (t + i) * C * A ^ s * C⁻¹).norm = W.length := by
    rw [hW, FreeGroup.norm, FreeGroup.toWord_mk, hred.reduce_eq]
  have hn2 : W.length = (t + i).natAbs + (C.norm + (s.natAbs + C.norm)) := by
    simp [W, FreeGroup.norm]
  have hn3 : (Y⁻¹ * X⁻¹ * A ^ i).norm ≤ Y.norm + X.norm + i.natAbs := by
    refine (FreeGroup.norm_mul_le _ _).trans (Nat.add_le_add ?_ ?_)
    · refine (FreeGroup.norm_mul_le _ _).trans ?_
      rw [FreeGroup.norm_inv_eq, FreeGroup.norm_inv_eq]
    · obtain ⟨b3, hb3⟩ := letter_zpow y i
      rw [hb3]
      exact FreeGroup.norm_mk_le.trans (by simp)
  have hCpos : 0 < C.norm := List.length_pos_iff.mpr hCne
  rw [heq] at hn1
  omega

section
variable {p : ℕ} {per : Subgroup (FreeGroup (Fin 2)) → ℕ → FreeGroup (Fin 2) → Prop}
  {sec : Subgroup (FreeGroup (Fin 2)) → ℕ → Set (FreeGroup (Fin 2))}
  {rel : Set ℕ → ℕ → Subgroup (FreeGroup (Fin 2))}

/-- A word of length at most `r` is trivial in rank `r` or conjugate to a power of a period. -/
lemma to_period (hP : ∀ K i A, per K i A ↔ A.norm = i ∧
        (∀ B, B.norm < i → ∀ k : ℤ, ¬ ∃ g, g * A * g⁻¹ * (B ^ k)⁻¹ ∈ K) ∧
        ∀ B, B.norm = i →
          ((∃ g, g * A * g⁻¹ * B⁻¹ ∈ K) ∨ ∃ g, g * A * g⁻¹ * B⁻¹⁻¹ ∈ K) →
          Encodable.encode A.toWord ≤ Encodable.encode B.toWord)
    (h0 : ∀ J, rel J 0 = ⊥) (hR : ∀ J i, rel J (i + 1) = Subgroup.normalClosure ((rel J i : Set (FreeGroup (Fin 2))) ∪
        {w | ∃ A, per (rel J i) (i + 1) A ∧ w = A ^ p} ∪
        {w | i + 1 ∈ J ∧ w ∈ sec (rel J i) (i + 1)}))
    (J : Set ℕ) (x : FreeGroup (Fin 2)) : ∀ r, x.norm ≤ r → x ∈ rel J r ∨
      ∃ j < r, ∃ B, per (rel J j) (j + 1) B ∧ ∃ k : ℤ, ∃ g, g * x * g⁻¹ * (B ^ k)⁻¹ ∈ rel J r := by
  classical
  have hmono : Monotone (rel J) := monotone_nat_of_le_succ (OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R2_H2_R1.rel_le_succ hR J)
  induction hm : x.norm using Nat.strong_induction_on generalizing x with
  | _ m ih =>
    intro r hr
    cases m with
    | zero =>
      rw [FreeGroup.norm_eq_zero.mp hm]
      exact Or.inl (one_mem _)
    | succ i =>
      have hK := OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R2_H2_R1.rel_normal h0 hR J i
      have hN := OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R2_H2_R1.rel_normal h0 hR J r
      have hKr : rel J i ≤ rel J r := hmono (by omega)
      by_cases hs : ∃ B : FreeGroup (Fin 2), B.norm < i + 1 ∧
          ∃ k : ℤ, (∃ g : FreeGroup (Fin 2), g * x * g⁻¹ * (B ^ k)⁻¹ ∈ rel J i)
      · obtain ⟨B, hB, k, g, hk⟩ := hs
        replace hk := hKr hk
        rcases ih _ hB B rfl r (by omega) with h | ⟨j, hj, C, hC, l, a, ha⟩
        · left
          have h1 := mul_mem hk (zpow_mem h k)
          rw [inv_mul_cancel_right] at h1
          have h2 := hN.conj_mem _ h1 g⁻¹
          have h3 : g⁻¹ * (g * x * g⁻¹) * g⁻¹⁻¹ = x := by group
          rwa [h3] at h2
        · right
          refine ⟨j, hj, C, hC, l * k, a * g, ?_⟩
          rw [← QuotientGroup.eq_one_iff] at hk ha ⊢
          simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_zpow] at hk ha ⊢
          rw [mul_inv_eq_one] at hk ha ⊢
          rw [zpow_mul, ← ha, conj_zpow, ← hk]
          group
      · right
        replace hs : ∀ C : FreeGroup (Fin 2), C.norm < i + 1 → ∀ k : ℤ,
            ¬ ∃ g : FreeGroup (Fin 2), g * x * g⁻¹ * (C ^ k)⁻¹ ∈ rel J i :=
          fun C hC k hk => hs ⟨C, hC, k, hk⟩
        let Q : FreeGroup (Fin 2) → Prop := fun B => B.norm = i + 1 ∧
          ((∃ g : FreeGroup (Fin 2), g * x * g⁻¹ * B⁻¹ ∈ rel J i) ∨ (∃ g : FreeGroup (Fin 2), g * x * g⁻¹ * B⁻¹⁻¹ ∈ rel J i))
        have hex : ∃ c : ℕ, ∃ B, Q B ∧ Encodable.encode B.toWord = c := ⟨_, x, ⟨hm, Or.inl (OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R2_H2_R1.conjMod_refl _ _)⟩, rfl⟩
        obtain ⟨B, ⟨hBn, hBx⟩, hBc⟩ := Nat.find_spec hex
        have hper : per (rel J i) (i + 1) B := by
          refine (hP _ _ _).mpr ⟨hBn, fun C hC k hk => ?_, fun C hC hBC => ?_⟩
          · rcases hBx with hx | hx
            · exact hs C hC k (OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R2_H2_R1.conjMod_trans hK hx hk)
            · refine hs C hC (-k) (OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R2_H2_R1.conjMod_trans hK hx ?_)
              rw [zpow_neg]
              exact OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R2_H2_R1.conjMod_inv hK hk
          · rw [hBc]
            refine Nat.find_min' hex ⟨C, ⟨hC, ?_⟩, rfl⟩
            rcases hBx with hx | hx <;> rcases hBC with hy | hy
            · exact Or.inl (OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R2_H2_R1.conjMod_trans hK hx hy)
            · exact Or.inr (OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R2_H2_R1.conjMod_trans hK hx hy)
            · exact Or.inr (OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R2_H2_R1.conjMod_trans hK hx (OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R2_H2_R1.conjMod_inv hK hy))
            · exact Or.inl (by simpa using OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R2_H2_R1.conjMod_trans hK hx (OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R2_H2_R1.conjMod_inv hK hy))
        refine ⟨i, by omega, B, hper, ?_⟩
        rcases hBx with ⟨g, hx⟩ | ⟨g, hx⟩
        · exact ⟨1, g, by rw [zpow_one]; exact hKr hx⟩
        · exact ⟨-1, g, by rw [zpow_neg, zpow_one]; exact hKr hx⟩

/-- Without relators of the second type, rank `i` has the relators `A ^ p` for all `A` with
length at most `i`. -/
lemma pure_rel (hP : ∀ K i A, per K i A ↔ A.norm = i ∧
        (∀ B, B.norm < i → ∀ k : ℤ, ¬ ∃ g, g * A * g⁻¹ * (B ^ k)⁻¹ ∈ K) ∧
        ∀ B, B.norm = i →
          ((∃ g, g * A * g⁻¹ * B⁻¹ ∈ K) ∨ ∃ g, g * A * g⁻¹ * B⁻¹⁻¹ ∈ K) →
          Encodable.encode A.toWord ≤ Encodable.encode B.toWord)
    (h0 : ∀ J, rel J 0 = ⊥) (hR : ∀ J i, rel J (i + 1) = Subgroup.normalClosure ((rel J i : Set (FreeGroup (Fin 2))) ∪
        {w | ∃ A, per (rel J i) (i + 1) A ∧ w = A ^ p} ∪
        {w | i + 1 ∈ J ∧ w ∈ sec (rel J i) (i + 1)}))
    (J : Set ℕ) (i : ℕ) (hJ : ∀ j ∈ J, 0 < j → i < j) :
    rel J i = Subgroup.normalClosure {w | ∃ A : FreeGroup (Fin 2), A.norm ≤ i ∧ w = A ^ p} := by
  have hmono : Monotone (rel J) := monotone_nat_of_le_succ (OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R2_H2_R1.rel_le_succ hR J)
  apply le_antisymm
  · induction i with
    | zero => rw [h0]; exact bot_le
    | succ i ih =>
      rw [hR]
      haveI : (Subgroup.normalClosure {w | ∃ A : FreeGroup (Fin 2), A.norm ≤ i + 1 ∧ w = A ^ p}).Normal :=
        Subgroup.normalClosure_normal
      refine Subgroup.normalClosure_le_normal ?_
      rintro w ((hw | ⟨A, hA, rfl⟩) | ⟨hj, _⟩)
      · refine Subgroup.normalClosure_mono ?_ (ih (fun j hj h => (Nat.lt_succ_self i).trans (hJ j hj h)) hw)
        rintro u ⟨A, hA, rfl⟩
        exact ⟨A, hA.trans (Nat.le_succ i), rfl⟩
      · exact Subgroup.subset_normalClosure ⟨A, ((hP _ _ _).mp hA).1.le, rfl⟩
      · exact absurd (hJ _ hj (Nat.succ_pos i)) (lt_irrefl _)
  · haveI := OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R2_H2_R1.rel_normal h0 hR J i
    refine Subgroup.normalClosure_le_normal ?_
    rintro w ⟨A, hA, rfl⟩
    rcases to_period hP h0 hR J A i hA with ha | ⟨j, hj, B, hB, k, g, hg⟩
    · exact pow_mem ha p
    · have hb : B ^ p ∈ rel J (j + 1) := by
        rw [hR]
        exact Subgroup.subset_normalClosure (Or.inl (Or.inr ⟨B, hB, rfl⟩))
      have hb' := hmono (Nat.succ_le_of_lt hj) hb
      have hpow : (B ^ k) ^ p ∈ rel J i := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm k, zpow_mul, zpow_natCast]
        exact zpow_mem hb' k
      exact OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R2_H2_R1.pow_mem_of_conjMod this le_rfl ⟨g, hg⟩ hpow

/-- Two periods of rank one are not inverse to each other. -/
lemma period_one_ne_inv (hP : ∀ K i A, per K i A ↔ A.norm = i ∧
        (∀ B, B.norm < i → ∀ k : ℤ, ¬ ∃ g, g * A * g⁻¹ * (B ^ k)⁻¹ ∈ K) ∧
        ∀ B, B.norm = i →
          ((∃ g, g * A * g⁻¹ * B⁻¹ ∈ K) ∨ ∃ g, g * A * g⁻¹ * B⁻¹⁻¹ ∈ K) →
          Encodable.encode A.toWord ≤ Encodable.encode B.toWord)
    {A B : FreeGroup (Fin 2)} (hA : per ⊥ 1 A) (hB : per ⊥ 1 B) : B ≠ A⁻¹ := by
  rintro rfl
  obtain ⟨hn, _, h1⟩ := (hP _ _ _).mp hA
  obtain ⟨_, _, h2⟩ := (hP _ _ _).mp hB
  have a := h1 A⁻¹ (by rw [FreeGroup.norm_inv_eq, hn]) (Or.inr ⟨1, by simp⟩)
  have b := h2 A hn (Or.inr ⟨1, by simp⟩)
  have c := FreeGroup.toWord_injective (Encodable.encode_injective (le_antisymm a b))
  obtain ⟨z, rfl⟩ := letter_of_norm hn
  have e := congrArg FreeGroup.toWord c
  rw [FreeGroup.inv_mk] at e
  simp [FreeGroup.invRev, FreeGroup.toWord_mk] at e
  exact absurd (congrArg Prod.snd e) (by simp)

end

/-- Overlap property of periods in rank `m`, from the lower ranks. -/
def H1 : Prop :=
  ∀ᶠ h in atTop, ∀ᶠ d in atTop, ∀ᶠ n in atTop, ∀ᶠ p : ℕ in atTop, p.Prime →
   let F := FreeGroup (Fin 2)
   ∀ (dc : Subgroup F → (A x y : F) → Prop) (per : Subgroup F → ℕ → F → Prop)
   (sec : Subgroup F → ℕ → Set F) (rel : Set ℕ → ℕ → Subgroup F),
   (∀ K A x y, dc K A x y ↔ ∃ k l : ℤ, (A ^ k * x * A ^ l)⁻¹ * y ∈ K) →
   (∀ K i A, per K i A ↔ A.norm = i ∧
    (∀ B, B.norm < i → ∀ k : ℤ, ¬ ∃ g, g * A * g⁻¹ * (B ^ k)⁻¹ ∈ K) ∧
    ∀ B, B.norm = i →
     ((∃ g, g * A * g⁻¹ * B⁻¹ ∈ K) ∨ ∃ g, g * A * g⁻¹ * B⁻¹⁻¹ ∈ K) →
     Encodable.encode A.toWord ≤ Encodable.encode B.toWord) →
   (∀ K i, sec K i = {w | ∃ A T, per K i A ∧
    (T ≠ 1 ∧ T.norm ≤ d * A.norm ∧ ∀ S, dc K A T S → T.norm < S.norm ∨
     (T.norm = S.norm ∧ Encodable.encode T.toWord ≤ Encodable.encode S.toWord)) ∧
    (((¬ ∃ k : ℤ, (A ^ k)⁻¹ * of 0 ∈ K) ∧ ¬ dc K A (of 0) T ∧ w = of 0 * A ^ n *
     ((List.range (h - 1)).map (fun k => T * A ^ (n + 2 * (k + 1)))).prod) ∨
     ((¬ ∃ k : ℤ, (A ^ k)⁻¹ * of 1 ∈ K) ∧ ¬ dc K A (of 0) (of 1) ∧ ¬ dc K A (of 1) T ∧
     w = of 1 * A ^ (n + 1) *
     ((List.range (h - 1)).map (fun k => T * A ^ (n + 1 + 2 * (k + 1)))).prod))}) →
   (∀ J, rel J 0 = ⊥) →
   (∀ J i, rel J (i + 1) = Subgroup.normalClosure ((rel J i : Set F) ∪
    {w | ∃ A, per (rel J i) (i + 1) A ∧ w = A ^ p} ∪
    {w | i + 1 ∈ J ∧ w ∈ sec (rel J i) (i + 1)})) →
   let E := fun J i => ∀ y ∈ rel J (i + 1), y ∉ rel J i →
    (i + 1 ∈ J → n * (i + 1) ≤ h * y.norm) ∧ (i + 1 ∉ J → p * (i + 1) ≤ h * y.norm)
   let Q := fun J i => ∀ A B X Y, per (rel J i) (i + 1) A → per (rel J i) (i + 1) B →
    ∀ s t : ℤ, n ≤ h * s → h * (X.norm + Y.norm) ≤ s * (i + 1) →
    X * A ^ s * Y * B ^ t ∈ rel J i → A = B ∧ ∃ k : ℤ, X * A ^ k ∈ rel J i
   ∀ m, 0 < m → (∀ I, ∀ i < m, E I i ∧ Q I i) → ∀ J, Q J m

/-- Diagram count: overlap property and lower perimeter bounds give the next perimeter bound. -/
def H2 : Prop :=
  ∀ᶠ h in atTop, ∀ᶠ d in atTop, ∀ᶠ n in atTop, ∀ᶠ p : ℕ in atTop, p.Prime →
   let F := FreeGroup (Fin 2)
   ∀ (dc : Subgroup F → (A x y : F) → Prop) (per : Subgroup F → ℕ → F → Prop)
   (sec : Subgroup F → ℕ → Set F) (rel : Set ℕ → ℕ → Subgroup F),
   (∀ K A x y, dc K A x y ↔ ∃ k l : ℤ, (A ^ k * x * A ^ l)⁻¹ * y ∈ K) →
   (∀ K i A, per K i A ↔ A.norm = i ∧
    (∀ B, B.norm < i → ∀ k : ℤ, ¬ ∃ g, g * A * g⁻¹ * (B ^ k)⁻¹ ∈ K) ∧
    ∀ B, B.norm = i →
     ((∃ g, g * A * g⁻¹ * B⁻¹ ∈ K) ∨ ∃ g, g * A * g⁻¹ * B⁻¹⁻¹ ∈ K) →
     Encodable.encode A.toWord ≤ Encodable.encode B.toWord) →
   (∀ K i, sec K i = {w | ∃ A T, per K i A ∧
    (T ≠ 1 ∧ T.norm ≤ d * A.norm ∧ ∀ S, dc K A T S → T.norm < S.norm ∨
     (T.norm = S.norm ∧ Encodable.encode T.toWord ≤ Encodable.encode S.toWord)) ∧
    (((¬ ∃ k : ℤ, (A ^ k)⁻¹ * of 0 ∈ K) ∧ ¬ dc K A (of 0) T ∧ w = of 0 * A ^ n *
     ((List.range (h - 1)).map (fun k => T * A ^ (n + 2 * (k + 1)))).prod) ∨
     ((¬ ∃ k : ℤ, (A ^ k)⁻¹ * of 1 ∈ K) ∧ ¬ dc K A (of 0) (of 1) ∧ ¬ dc K A (of 1) T ∧
     w = of 1 * A ^ (n + 1) *
     ((List.range (h - 1)).map (fun k => T * A ^ (n + 1 + 2 * (k + 1)))).prod))}) →
   (∀ J, rel J 0 = ⊥) →
   (∀ J i, rel J (i + 1) = Subgroup.normalClosure ((rel J i : Set F) ∪
    {w | ∃ A, per (rel J i) (i + 1) A ∧ w = A ^ p} ∪
    {w | i + 1 ∈ J ∧ w ∈ sec (rel J i) (i + 1)})) →
   let E := fun J i => ∀ y ∈ rel J (i + 1), y ∉ rel J i →
    (i + 1 ∈ J → n * (i + 1) ≤ h * y.norm) ∧ (i + 1 ∉ J → p * (i + 1) ≤ h * y.norm)
   let Q := fun J i => ∀ A B X Y, per (rel J i) (i + 1) A → per (rel J i) (i + 1) B →
    ∀ s t : ℤ, n ≤ h * s → h * (X.norm + Y.norm) ≤ s * (i + 1) →
    X * A ^ s * Y * B ^ t ∈ rel J i → A = B ∧ ∃ k : ℤ, X * A ^ k ∈ rel J i
   ∀ J (m : ℕ), 0 < m → m + 1 ∉ J →
    ((∃ j ∈ J, 0 < j ∧ j ≤ m) ∨ p < 16 * (2 * (m + 1) + 1)) →
    (∀ I, ∀ i < m, E I i) → (∀ I, ∀ i ≤ m, Q I i) →
    ∀ x ∈ rel J (m + 1), x ∉ rel J m →
     (∀ g y, g * x * g⁻¹ * y⁻¹ ∈ rel J m → x.norm ≤ y.norm) → p * (m + 1) ≤ h * x.norm

/-- The classical range: only powers of short words, with a large exponent. -/
def H3 : Prop :=
  let F := FreeGroup (Fin 2)
  let N (p r : ℕ) : Subgroup F := Subgroup.normalClosure {w | ∃ A : F, A.norm ≤ r ∧ w = A ^ p}
  ∀ p r : ℕ, 16 * (2 * (r + 1) + 1) ≤ p →
    ∀ x ∈ N p (r + 1), 2 * x.norm < p * (r + 1) → x ∈ N p r

theorem main : H1 → H2 → H3 → OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R2_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3
  filter_upwards [h1, h2, eventually_ge_atTop 2] with h h1 h2 hh
  filter_upwards [h1, h2] with d h1 h2
  filter_upwards [h1, h2, eventually_ge_atTop 1] with n h1 h2 hn
  filter_upwards [h1, h2] with p h1 h2
  intro hp dc per sec rel hD hP hS h0 hR J m hm hmJ low x hx hxm hmin
  replace h1 := h1 hp dc per sec rel hD hP hS h0 hR
  replace h2 := h2 hp dc per sec rel hD hP hS h0 hR
  dsimp only at h1 h2
  by_cases hc : (∃ j ∈ J, 0 < j ∧ j ≤ m) ∨ p < 16 * (2 * (m + 1) + 1)
  · -- the overlap property in each rank up to `m`, by induction
    refine h2 J m hm hmJ hc low ?_ x hx hxm hmin
    intro I i
    induction i using Nat.strong_induction_on generalizing I with
    | _ i ih =>
    intro hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · intro A B X Y hA hB s t hs hlen he
      rw [h0] at hA hB he ⊢
      have hs0 : 0 < s := by
        by_contra hs0
        have : (h : ℤ) * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp hs0)
        have : (1 : ℤ) ≤ n := by exact_mod_cast hn
        linarith
      have hlen' : 2 * ((X.norm : ℤ) + Y.norm) ≤ s := by
        have a : (2 : ℤ) * ((X.norm : ℤ) + Y.norm) ≤ h * ((X.norm : ℤ) + Y.norm) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (by positivity)
        have b : (h : ℤ) * ((X.norm : ℤ) + Y.norm) ≤ s := by simpa using hlen
        exact a.trans b
      simpa only [Subgroup.mem_bot] using zero_overlap ((hP _ _ _).mp hA).1 ((hP _ _ _).mp hB).1
        (period_one_ne_inv hP hA hB) hs0 hlen' (Subgroup.mem_bot.mp he)
    · exact h1 i hi0 (fun I' j hj => ⟨low I' j (hj.trans_le hi), ih j hj I' (hj.le.trans hi)⟩) I
  · -- the classical range
    have hJ : ∀ j ∈ J, 0 < j → m + 1 < j := by
      intro j hj hj0
      by_contra hle
      rcases Nat.lt_or_ge m j with a | a
      · exact hmJ ((show j = m + 1 by omega) ▸ hj)
      · exact hc (Or.inl ⟨j, hj, hj0, a⟩)
    by_contra hlen
    apply hxm
    rw [pure_rel hP h0 hR J m (fun j hj a => (Nat.lt_succ_self m).trans (hJ j hj a))]
    rw [pure_rel hP h0 hR J (m + 1) hJ] at hx
    refine h3 p m (not_lt.mp fun a => hc (Or.inr a)) x hx ?_
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hh) (not_le.mp hlen)

end OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R2_H2_R1_H1_R1_H1_R1_H1_R1
