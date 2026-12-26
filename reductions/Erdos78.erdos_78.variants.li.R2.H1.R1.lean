import OMAReductions.R_Erdos78_erdos_78_variants_li_R2
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of `Erdos78.erdos_78.variants.li.R2.H1` separating the bitstring
sumset extractor (`H1`, on fixed-length `List Bool` subsets of exact size `w ^ D`
with balance factor `3`) from the polynomial-time binary-to-bitstring encoding
adapter (`H2`). The reduction proves the subset-averaging bridge from exact size
`w ^ D` (factor `3`) to arbitrary size at least `w ^ D` (factor `4`).
-/

namespace OMA.R_Erdos78_erdos_78_variants_li_R2_H1_R1

open Filter Finset ComplexityTheory

private lemma toBits_length (w x : ℕ) :
    (List.ofFn (fun i : Fin w => x.testBit i.val)).length = w := by
  simp

private lemma toBits_inj (w : ℕ) :
    Set.InjOn (fun x => List.ofFn (fun i : Fin w => x.testBit i.val)) {x : ℕ | x < 2 ^ w} := by
  intro x hx y hy hxy
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < w
  · have := congrArg (fun l : List Bool => l[i]?) hxy
    simpa [hi] using this
  · have hle : 2 ^ w ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx hle),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hy hle)]

private lemma toBits_xor (w x y : ℕ) :
    List.zipWith Bool.xor
      (List.ofFn (fun i : Fin w => x.testBit i.val))
      (List.ofFn (fun i : Fin w => y.testBit i.val)) =
    List.ofFn (fun i : Fin w => (x ^^^ y).testBit i.val) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [Nat.testBit_xor]

private lemma one_le_D_of_H1 {D : ℕ} {ext : List Bool → Bool}
    (hflat : ∀ᶠ w : ℕ in atTop, ∀ T : Finset (List Bool),
      (∀ a ∈ T, a.length = w) → T.card = w ^ D →
      ∀ c : Bool, T.card ^ 2 ≤ 3 * ((T ×ˢ T).filter (fun z =>
        ext (List.zipWith Bool.xor z.1 z.2) = c)).card) : 1 ≤ D := by
  by_contra hD
  have hD0 : D = 0 := by omega
  subst hD0
  obtain ⟨w₀, hw₀⟩ := eventually_atTop.mp hflat
  let z0 : List Bool := List.replicate w₀ false
  let T : Finset (List Bool) := {z0}
  have hlen : ∀ a ∈ T, a.length = w₀ := by
    intro a ha
    rw [mem_singleton.mp ha]
    simp [z0]
  have hcard : T.card = w₀ ^ 0 := by simp [T]
  have h0 := hw₀ w₀ le_rfl T hlen hcard (!(ext (List.zipWith Bool.xor z0 z0)))
  have hempty : (T ×ˢ T).filter (fun z =>
      ext (List.zipWith Bool.xor z.1 z.2) = !(ext (List.zipWith Bool.xor z0 z0))) = ∅ := by
    ext p
    simp only [mem_filter, mem_product, notMem_empty, iff_false, not_and]
    rintro ⟨hp1, hp2⟩ h
    rw [mem_singleton.mp hp1, mem_singleton.mp hp2] at h
    cases he : ext (List.zipWith Bool.xor z0 z0) <;> simp at h
  rw [hempty, card_empty, hcard] at h0
  simp at h0

private lemma choose_mul_two (m k : ℕ) (hk : 2 ≤ k) (hkm : k ≤ m) :
    m * (m - 1) * Nat.choose (m - 2) (k - 2) = Nat.choose m k * k * (k - 1) := by
  obtain ⟨m2, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ m by omega)
  obtain ⟨k2, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h1' : (m2 + 1) * Nat.choose m2 k2 = Nat.choose (m2 + 1) (k2 + 1) * (k2 + 1) :=
    Nat.add_one_mul_choose_eq m2 k2
  have h2' : (m2 + 2) * Nat.choose (m2 + 1) (k2 + 1) =
      Nat.choose (m2 + 2) (k2 + 2) * (k2 + 2) :=
    Nat.add_one_mul_choose_eq (m2 + 1) (k2 + 1)
  have hm_sub : 2 + m2 - 1 = m2 + 1 := by omega
  have hm_sub2 : 2 + m2 - 2 = m2 := by omega
  have hk_sub : 2 + k2 - 1 = k2 + 1 := by omega
  have hk_sub2 : 2 + k2 - 2 = k2 := by omega
  rw [hm_sub, hm_sub2, hk_sub, hk_sub2]
  calc
    (2 + m2) * (m2 + 1) * Nat.choose m2 k2
        = (m2 + 2) * ((m2 + 1) * Nat.choose m2 k2) := by ring
    _ = (m2 + 2) * (Nat.choose (m2 + 1) (k2 + 1) * (k2 + 1)) := by rw [h1']
    _ = ((m2 + 2) * Nat.choose (m2 + 1) (k2 + 1)) * (k2 + 1) := by ring
    _ = (Nat.choose (m2 + 2) (k2 + 2) * (k2 + 2)) * (k2 + 1) := by rw [h2']
    _ = Nat.choose (2 + m2) (2 + k2) * (2 + k2) * (k2 + 1) := by
        rw [show m2 + 2 = 2 + m2 by ring, show k2 + 2 = 2 + k2 by ring]

private lemma averaging_of_exact {w k : ℕ} (hk12 : 12 ≤ k)
    (ext : List Bool → Bool)
    (hexact : ∀ T : Finset (List Bool),
      (∀ a ∈ T, a.length = w) → T.card = k →
      ∀ c : Bool, T.card ^ 2 ≤ 3 * ((T ×ˢ T).filter (fun z =>
        ext (List.zipWith Bool.xor z.1 z.2) = c)).card)
    (S : Finset ℕ) (hS : ∀ a ∈ S, a < 2 ^ w) (hkS : k ≤ S.card) (c : Bool) :
    S.card ^ 2 ≤ 4 * ((S ×ˢ S).filter (fun z =>
      ext (List.ofFn (fun i : Fin w => (z.1 ^^^ z.2).testBit i.val)) = c)).card := by
  classical
  set m := S.card
  let toB : ℕ → List Bool := fun x => List.ofFn (fun i : Fin w => x.testBit i.val)
  let F : ℕ → ℕ → Bool := fun u v => ext (toB (u ^^^ v))
  let E : Finset (ℕ × ℕ) := (S ×ˢ S).filter (fun z => z.1 ≠ z.2 ∧ F z.1 z.2 = c)
  have hE_sub : E ⊆ (S ×ˢ S).filter (fun z => F z.1 z.2 = c) := by
    intro z hz
    obtain ⟨hm1, _, hc⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hm1, hc⟩
  suffices hE_bound : m ^ 2 ≤ 4 * E.card by
    exact hE_bound.trans (Nat.mul_le_mul_left 4 (card_le_card hE_sub))
  have hT_bound : ∀ T ∈ S.powersetCard k,
      k ^ 2 ≤ 3 * k + 3 * (E.filter (fun z => z.1 ∈ T ∧ z.2 ∈ T)).card := by
    intro T hT
    obtain ⟨hTS, hTc⟩ := mem_powersetCard.mp hT
    let T' : Finset (List Bool) := T.image toB
    have hT_inj : Set.InjOn toB (T : Set ℕ) :=
      (toBits_inj w).mono (fun x hx => hS x (hTS hx))
    have hT'c : T'.card = k := (card_image_of_injOn hT_inj).trans hTc
    have hT'len : ∀ b ∈ T', b.length = w := by
      intro b hb
      obtain ⟨a, _, rfl⟩ := mem_image.mp hb
      exact toBits_length w a
    have hcore := hexact T' hT'len hT'c c
    rw [hT'c] at hcore
    have himg : (T' ×ˢ T').filter (fun z => ext (List.zipWith Bool.xor z.1 z.2) = c) ⊆
        ((T ×ˢ T).filter (fun z => F z.1 z.2 = c)).image
          (fun z => (toB z.1, toB z.2)) := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
      obtain ⟨hp1a, hp1b⟩ := mem_product.mp hp1
      obtain ⟨u, hu, hu_eq⟩ := mem_image.mp hp1a
      obtain ⟨v, hv, hv_eq⟩ := mem_image.mp hp1b
      refine mem_image.mpr ⟨(u, v), mem_filter.mpr ⟨mem_product.mpr ⟨hu, hv⟩, ?_⟩, ?_⟩
      · dsimp only [F, toB] at hu_eq hv_eq ⊢
        rw [← toBits_xor, hu_eq, hv_eq]
        exact hp2
      · exact Prod.ext hu_eq hv_eq
    have hcard1 : ((T' ×ˢ T').filter (fun z => ext (List.zipWith Bool.xor z.1 z.2) = c)).card ≤
        ((T ×ˢ T).filter (fun z => F z.1 z.2 = c)).card :=
      (card_le_card himg).trans card_image_le
    have hsplit : (T ×ˢ T).filter (fun z => F z.1 z.2 = c) ⊆
        T.diag ∪ E.filter (fun z => z.1 ∈ T ∧ z.2 ∈ T) := by
      intro z hz
      obtain ⟨hzT, hzc⟩ := mem_filter.mp hz
      obtain ⟨hz1, hz2⟩ := mem_product.mp hzT
      by_cases hne : z.1 = z.2
      · exact mem_union_left _ (mem_diag.mpr ⟨hz1, hne⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr
          ⟨mem_product.mpr ⟨hTS hz1, hTS hz2⟩, hne, hzc⟩, hz1, hz2⟩)
    have hcard2 : ((T ×ˢ T).filter (fun z => F z.1 z.2 = c)).card ≤
        k + (E.filter (fun z => z.1 ∈ T ∧ z.2 ∈ T)).card := by
      refine (card_le_card hsplit).trans (card_union_le _ _ |>.trans ?_)
      rw [diag_card, hTc]
    omega
  have hsum : ∑ _T ∈ S.powersetCard k, k ^ 2 ≤
      ∑ T ∈ S.powersetCard k, (3 * k + 3 * (E.filter (fun z => z.1 ∈ T ∧ z.2 ∈ T)).card) :=
    sum_le_sum hT_bound
  rw [sum_const, card_powersetCard, smul_eq_mul, sum_add_distrib, sum_const,
    card_powersetCard, smul_eq_mul, ← mul_sum] at hsum
  have hswap : ∑ T ∈ S.powersetCard k, (E.filter (fun z => z.1 ∈ T ∧ z.2 ∈ T)).card =
      E.card * Nat.choose (m - 2) (k - 2) := by
    simp only [Finset.card_filter]
    rw [sum_comm]
    have hterm : ∀ z ∈ E,
        (∑ T ∈ S.powersetCard k, if z.1 ∈ T ∧ z.2 ∈ T then 1 else 0) =
          Nat.choose (m - 2) (k - 2) := by
      intro z hz
      obtain ⟨hzS, hne, _⟩ := mem_filter.mp hz
      obtain ⟨hz1, hz2⟩ := mem_product.mp hzS
      have hsub : ({z.1, z.2} : Finset ℕ) ⊆ S := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx2
        · exact hz1
        · rw [mem_singleton.mp hx2]; exact hz2
      have hcard2 : ({z.1, z.2} : Finset ℕ).card = 2 := card_pair hne
      have hfilt : (∑ T ∈ S.powersetCard k, if z.1 ∈ T ∧ z.2 ∈ T then 1 else 0) =
          ((S.powersetCard k).filter (({z.1, z.2} : Finset ℕ) ⊆ ·)).card := by
        rw [Finset.card_filter]
        refine sum_congr rfl fun T _ => ?_
        simp only [insert_subset_iff, singleton_subset_iff]
      rw [hfilt, card_filter_powersetCard_subset {z.1, z.2} S k hsub (by omega), hcard2]
    rw [sum_congr rfl hterm, sum_const, smul_eq_mul]
  rw [hswap] at hsum
  have hchoose_pos : 0 < Nat.choose m k := Nat.choose_pos hkS
  have hcm := choose_mul_two m k (by omega) hkS
  have hmul : Nat.choose m k * (m * (m - 1) * k ^ 2) ≤
      Nat.choose m k * (m * (m - 1) * (3 * k) + 3 * k * (k - 1) * E.card) := by
    calc
      Nat.choose m k * (m * (m - 1) * k ^ 2)
          = m * (m - 1) * (Nat.choose m k * k ^ 2) := by ring
      _ ≤ m * (m - 1) * (Nat.choose m k * (3 * k) + 3 * (E.card * Nat.choose (m - 2) (k - 2))) :=
          Nat.mul_le_mul_left _ hsum
      _ = Nat.choose m k * (m * (m - 1) * (3 * k)) +
            3 * E.card * (m * (m - 1) * Nat.choose (m - 2) (k - 2)) := by ring
      _ = Nat.choose m k * (m * (m - 1) * (3 * k)) +
            3 * E.card * (Nat.choose m k * k * (k - 1)) := by rw [hcm]
      _ = Nat.choose m k * (m * (m - 1) * (3 * k) + 3 * k * (k - 1) * E.card) := by ring
  have hcancel1 : m * (m - 1) * k ^ 2 ≤ m * (m - 1) * (3 * k) + 3 * k * (k - 1) * E.card :=
    Nat.le_of_mul_le_mul_left hmul hchoose_pos
  have hcancel2 : k * (m * (m - 1) * k) ≤ k * (m * (m - 1) * 3 + 3 * (k - 1) * E.card) := by
    linarith [show k * (m * (m - 1) * k) = m * (m - 1) * k ^ 2 by ring,
      show k * (m * (m - 1) * 3 + 3 * (k - 1) * E.card) =
        m * (m - 1) * (3 * k) + 3 * k * (k - 1) * E.card by ring]
  have hcancel3 : m * (m - 1) * k ≤ m * (m - 1) * 3 + 3 * (k - 1) * E.card :=
    Nat.le_of_mul_le_mul_left hcancel2 (by omega)
  have halg : 3 * (k - 1) * m ^ 2 + 4 * (m * (m - 1) * 3) ≤ 4 * (m * (m - 1) * k) := by
    zify [show 1 ≤ m by omega, show 1 ≤ k by omega]
    have h12 : (12 : ℤ) ≤ k := by exact_mod_cast hk12
    have hkm : (k : ℤ) ≤ m := by exact_mod_cast hkS
    have hquad : (0 : ℤ) ≤
        ((k : ℤ) - 12) * ((m : ℤ) - k) + ((k : ℤ) - 1) * ((k : ℤ) - 12) + 3 * ((m : ℤ) - k) := by
      nlinarith
    have hid : 4 * ((m : ℤ) * ((m : ℤ) - 1) * k) -
        (3 * ((k : ℤ) - 1) * (m : ℤ) ^ 2 + 4 * ((m : ℤ) * ((m : ℤ) - 1) * 3)) =
        (m : ℤ) * (((k : ℤ) - 12) * ((m : ℤ) - k) + ((k : ℤ) - 1) * ((k : ℤ) - 12) +
          3 * ((m : ℤ) - k)) := by ring
    nlinarith [show (0 : ℤ) ≤ m by omega]
  have hfin : 3 * (k - 1) * m ^ 2 ≤ 3 * (k - 1) * (4 * E.card) := by
    linarith [show 4 * (m * (m - 1) * k) ≤ 4 * (m * (m - 1) * 3) + 3 * (k - 1) * (4 * E.card) by
      linarith [hcancel3]]
  exact Nat.le_of_mul_le_mul_left hfin (by omega)

/-- Pure bitstring sumset extractor on `w`-bit vectors for subsets of exact size `w ^ D`. -/
def H1 : Prop :=
  ∃ D : ℕ, ∃ ext : List Bool → Bool, IsPolyTime ext ∧
    ∀ᶠ w : ℕ in atTop, ∀ T : Finset (List Bool),
      (∀ a ∈ T, a.length = w) → T.card = w ^ D →
      ∀ c : Bool, T.card ^ 2 ≤ 3 * ((T ×ˢ T).filter (fun z =>
        ext (List.zipWith Bool.xor z.1 z.2) = c)).card

/-- Computing the `s.length`-bit prefix of `n` and evaluating a poly-time bitstring
function remains polynomial time. -/
def H2 : Prop :=
  ∀ ext : List Bool → Bool, IsPolyTime ext →
    IsPolyTime (fun p : List Bool × ℕ =>
      ext (List.ofFn (fun i : Fin p.1.length => p.2.testBit i.val)))

theorem main : H1 → H2 → OMA.R_Erdos78_erdos_78_variants_li_R2.H1 := by
  rintro ⟨D, ext, hext, hflat⟩ hadapt
  have hD : 1 ≤ D := one_le_D_of_H1 hflat
  refine ⟨D, fun p : List Bool × ℕ =>
    ext (List.ofFn (fun i : Fin p.1.length => p.2.testBit i.val)), hadapt ext hext, ?_⟩
  filter_upwards [eventually_ge_atTop 12, hflat] with w hw12 hflatw
  intro S hS hkS c
  have hk12 : 12 ≤ w ^ D := by
    calc
      12 ≤ w := hw12
      _ = w ^ 1 := (pow_one w).symm
      _ ≤ w ^ D := Nat.pow_le_pow_right (by omega) hD
  have havg := averaging_of_exact hk12 ext hflatw S hS hkS c
  simpa using havg

end OMA.R_Erdos78_erdos_78_variants_li_R2_H1_R1
