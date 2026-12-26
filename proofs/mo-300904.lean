import OMAStatements.S_mo_300904
import Mathlib

-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_mo_300904

namespace OMA.P_mo_300904

theorem frob (G : Type) [Group G] [Fintype G] (H : Subgroup G) [DecidablePred (· ∈ H)]
    (χ : G → ℤ) (ψ : H → ℤ) (hχ : IsClassFun G χ) :
    charInner G χ (indCharSum H ψ) = (Fintype.card G : ℤ) * charInner H (fun h => χ h.1) ψ := by
  let F : G → ℤ := fun a => if h : a ∈ H then ψ ⟨a, h⟩ else 0
  have hind : ∀ g, indCharSum H ψ g = ∑ x : G, F (x * g * x⁻¹) := fun g => rfl
  have hsub : ∀ f : G → ℤ, ∑ k : G, f k * F k = ∑ h : H, f h.1 * ψ h := by
    intro f
    rw [← Fintype.sum_subtype_add_sum_subtype (fun k => k ∈ H)]
    have h2 : ∑ k : {k // ¬ k ∈ H}, f k.1 * F k.1 = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      simp [F, dif_neg k.2]
    rw [h2, add_zero]
    apply Finset.sum_congr rfl
    intro k _
    simp [F, dif_pos k.2]
  have key : ∀ x : G, ∑ g : G, χ g * F (x * g⁻¹ * x⁻¹) = ∑ h : H, χ h.1⁻¹ * ψ h := by
    intro x
    rw [← hsub (fun k => χ k⁻¹)]
    refine Fintype.sum_equiv ((Equiv.inv G).trans (MulAut.conj x).toEquiv) _ _ (fun g => ?_)
    simp only [Equiv.trans_apply, Equiv.inv_apply, MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv,
      MulAut.conj_apply]
    congr 1
    rw [show (x * g⁻¹ * x⁻¹)⁻¹ = x * g * x⁻¹ by group, hχ]
  unfold charInner
  simp_rw [hind, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [key]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Finset.mul_sum]
  exact Fintype.sum_equiv (Equiv.inv H) _ _ (fun h => by simp)

theorem conjInv (G : Type) [Group G] [Fintype G] (H₁ H₂ : Subgroup G)
      [DecidablePred (· ∈ H₁)] [DecidablePred (· ∈ H₂)]
      (σ : G) (hconj : ∀ g : G, σ * g * σ⁻¹ ∈ H₂ ↔ g ∈ H₁)
      (ψ : H₁ → ℤ) (g : G) :
      indCharSum H₁ ψ g =
        indCharSum H₂ (fun h₂ => ψ ⟨σ⁻¹ * h₂.1 * σ, (hconj _).mp (by simp [mul_assoc, h₂.2])⟩) g := by
  unfold indCharSum
  refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ (fun x => ?_)
  have heq : (Equiv.mulLeft σ) x * g * ((Equiv.mulLeft σ) x)⁻¹ = σ * (x * g * x⁻¹) * σ⁻¹ := by
    simp only [Equiv.coe_mulLeft]; group
  split
  · rename_i hm
    split
    · congr 1
      apply Subtype.ext
      show x * g * x⁻¹ = σ⁻¹ * ((Equiv.mulLeft σ) x * g * ((Equiv.mulLeft σ) x)⁻¹) * σ
      rw [heq]; group
    · rename_i hm2; exact absurd (heq ▸ (hconj _).mpr hm) hm2
  · rename_i hm
    split
    · rename_i hm2; exact absurd ((hconj _).mp (heq ▸ hm2)) hm
    · rfl

theorem getD_anti {l : List ℕ} (hl : IsPartition l) {i j : ℕ} (hij : i ≤ j) :
    l.getD j 0 ≤ l.getD i 0 := by
  by_cases hj : j < l.length
  · rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (by omega)]
    rcases Nat.lt_or_eq_of_le hij with h | h
    · exact List.pairwise_iff_getElem.mp hl.2 i j (by omega) hj h
    · subst h; exact le_refl _
  · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _

theorem lt_len_of_pos {l : List ℕ} {i : ℕ} (h : 0 < l.getD i 0) : i < l.length := by
  by_contra hc
  rw [List.getD_eq_default _ _ (by omega)] at h
  exact absurd h (lt_irrefl 0)

theorem len_le {mu lam : List ℕ} (hmu : IsPartition mu) (hsub : PartSubset mu lam) :
    mu.length ≤ lam.length := by
  by_contra hc
  have h1 := hsub lam.length
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_default _ _ (le_refl _)] at h1
  have := hmu.1 _ (List.getElem_mem (by omega : lam.length < mu.length))
  omega

theorem sum_getD (l : List ℕ) : ∀ n, l.length ≤ n → ∑ i ∈ Finset.range n, l.getD i 0 = l.sum := by
  induction l with
  | nil => intro n _; simp
  | cons a t ih =>
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    rw [Finset.sum_range_succ', List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [ih m (by simp at hn; omega)]
    ring

theorem flat_len (f : ℕ → List ℕ) (n : ℕ) :
    ((List.range n).map f).flatten.length = ∑ i ∈ Finset.range n, (f i).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.length_append, ih,
      Finset.sum_range_succ]
    simp

theorem row_len (mu lam : List ℕ) (T : ℕ → ℕ → ℕ) (i : ℕ) :
    (rowRevWord mu lam T i).length = lam.getD i 0 - mu.getD i 0 := by
  simp [rowRevWord]

theorem word_len {mu lam : List ℕ} (hmu : IsPartition mu) (hsub : PartSubset mu lam)
    (T : ℕ → ℕ → ℕ) : (revReadWord mu lam T).length + mu.sum = lam.sum := by
  unfold revReadWord
  rw [flat_len]
  simp only [row_len]
  rw [← sum_getD mu lam.length (len_le hmu hsub), ← sum_getD lam lam.length (le_refl _),
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have := hsub i
  omega

theorem mem_word (mu lam : List ℕ) (T : ℕ → ℕ → ℕ) (x : ℕ) :
    x ∈ revReadWord mu lam T ↔ ∃ i j, InSkew mu lam i j ∧ T i j = x := by
  unfold revReadWord rowRevWord
  simp only [List.mem_flatten, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨l, ⟨i, hi, rfl⟩, hx⟩
    rw [List.mem_reverse, List.mem_map] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    rw [List.mem_range] at hk
    exact ⟨i, mu.getD i 0 + k, ⟨by omega, by omega⟩, rfl⟩
  · rintro ⟨i, j, ⟨h1, h2⟩, rfl⟩
    refine ⟨_, ⟨i, lt_len_of_pos (by omega), rfl⟩, ?_⟩
    rw [List.mem_reverse, List.mem_map]
    exact ⟨j - mu.getD i 0, List.mem_range.mpr (by omega), by congr 1; omega⟩

theorem flat_inj (f g : ℕ → List ℕ) (hlen : ∀ i, (f i).length = (g i).length) (n : ℕ) :
    ((List.range n).map f).flatten = ((List.range n).map g).flatten → ∀ i < n, f i = g i := by
  induction n with
  | zero => intro _ i hi; omega
  | succ n ih =>
    intro h i hi
    rw [List.range_succ, List.map_append, List.map_append, List.flatten_append,
      List.flatten_append] at h
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil] at h
    obtain ⟨h1, h2⟩ := List.append_inj' h (hlen n)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
    · exact ih h1 i hi
    · subst hi; exact h2

theorem eq_of_word {mu lam : List ℕ} {T₁ T₂ : ℕ → ℕ → ℕ} (h₁ : IsSkewSSYT mu lam T₁)
    (h₂ : IsSkewSSYT mu lam T₂) (hw : revReadWord mu lam T₁ = revReadWord mu lam T₂) :
    T₁ = T₂ := by
  funext i j
  by_cases hs : InSkew mu lam i j
  · unfold InSkew at hs
    have hrow := flat_inj (rowRevWord mu lam T₁) (rowRevWord mu lam T₂)
      (fun i => by simp [rowRevWord]) _ hw i (lt_len_of_pos (by omega))
    unfold rowRevWord at hrow
    simp only [List.reverse_inj, List.map_inj_left, List.mem_range] at hrow
    have := hrow (j - mu.getD i 0) (by omega)
    rwa [show mu.getD i 0 + (j - mu.getD i 0) = j by omega] at this
  · have a := (h₁.1 i j).not.mp hs
    have b := (h₂.1 i j).not.mp hs
    omega

def iota1 (n : ℕ) : List ℕ := (List.range n).map (· + 1)

theorem iota1_len (n : ℕ) : (iota1 n).length = n := by simp [iota1]

theorem iota1_get (n m : ℕ) (h : m < (iota1 n).length) : (iota1 n)[m] = m + 1 := by
  simp [iota1]

theorem iota1_nodup (n : ℕ) : (iota1 n).Nodup :=
  List.Nodup.map (fun a b h => by simpa using h) List.nodup_range

theorem iota1_mem (n x : ℕ) : x ∈ iota1 n ↔ 1 ≤ x ∧ x ≤ n := by
  unfold iota1
  rw [List.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩; rw [List.mem_range] at ha; omega
  · intro h; exact ⟨x - 1, List.mem_range.mpr (by omega), by omega⟩

theorem iota1_count (n a : ℕ) : (iota1 n).count a = if 1 ≤ a ∧ a ≤ n then 1 else 0 := by
  split_ifs with h
  · exact List.count_eq_one_of_mem (iota1_nodup n) ((iota1_mem n a).mpr h)
  · exact List.count_eq_zero.mpr (fun hm => h ((iota1_mem n a).mp hm))

theorem iota1_latt (n : ℕ) : IsLatticeWord (iota1 n) := by
  intro k hk a ha
  by_cases hmem : a + 1 ∈ (iota1 n).take k
  · obtain ⟨m, hm, hme⟩ := List.mem_take_iff_getElem.mp hmem
    rw [iota1_get] at hme
    have hnd : ((iota1 n).take k).Nodup := (iota1_nodup n).sublist (List.take_sublist _ _)
    have h1 : ((iota1 n).take k).count (a + 1) ≤ 1 := List.nodup_iff_count_le_one.mp hnd _
    have h2 : 0 < ((iota1 n).take k).count a := List.count_pos_iff.mpr
      (List.mem_take_iff_getElem.mpr ⟨a - 1, by omega, by rw [iota1_get]; omega⟩)
    omega
  · rw [List.count_eq_zero.mpr hmem]; exact Nat.zero_le _

theorem iota1_pairwise (n : ℕ) : (iota1 n).Pairwise (· < ·) := by
  unfold iota1
  rw [List.pairwise_map]
  exact List.pairwise_lt_range.imp (fun h => by omega)

theorem latt_word (w : List ℕ) (hl : IsLatticeWord w) (hp : ∀ x ∈ w, 1 ≤ x) (hn : w.Nodup) :
    ∀ k (hk : k < w.length), w[k] = k + 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have h1 : 1 ≤ w[k] := hp _ (List.getElem_mem hk)
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hm : w[k] - 1 < k := by omega
      have h2 := ih (w[k] - 1) hm (by omega)
      have heq : w[w[k] - 1] = w[k] := by rw [h2]; omega
      have := (List.Nodup.getElem_inj_iff hn).mp heq
      omega
    · have hlat := hl (k + 1) hk (w[k] - 1) (by omega)
      rw [show w[k] - 1 + 1 = w[k] by omega] at hlat
      have hpos : 0 < (w.take (k + 1)).count w[k] :=
        List.count_pos_iff.mpr (List.mem_take_iff_getElem.mpr ⟨k, by omega, rfl⟩)
      have hzero : (w.take (k + 1)).count (w[k] - 1) = 0 := by
        apply List.count_eq_zero.mpr
        intro hmem
        obtain ⟨m, hm, hme⟩ := List.mem_take_iff_getElem.mp hmem
        rcases Nat.lt_or_eq_of_le (show m ≤ k by omega) with h | h
        · rw [ih m h (by omega)] at hme; omega
        · subst h; omega
      omega

theorem pieri (mu lam : List ℕ) (r : ℕ) (hmu : IsPartition mu) (hlam : IsPartition lam)
    (hsub : PartSubset mu lam) (hr : 0 < r) :
    ((∃ T, IsLRTableau mu lam [r] T) ↔ IsHorizStrip mu lam r) ∧
      (∀ T₁ T₂, IsLRTableau mu lam [r] T₁ → IsLRTableau mu lam [r] T₂ → T₁ = T₂) := by
  have ones : ∀ T, IsLRTableau mu lam [r] T → ∀ x ∈ revReadWord mu lam T, x = 1 := by
    rintro T ⟨hs, hc, _⟩ x hx
    obtain ⟨i, j, hij, rfl⟩ := (mem_word mu lam T x).mp hx
    have hpos := (hs.1 i j).mp hij
    by_contra hne
    have := hc (T i j) hpos
    rw [show T i j - 1 = (T i j - 2) + 1 by omega] at this
    simp only [List.getD_cons_succ, List.getD_nil] at this
    exact (List.count_eq_zero.mp this) hx
  have wlen : ∀ T, IsLRTableau mu lam [r] T → (revReadWord mu lam T).length = r := by
    intro T hT
    have h1 := hT.2.1 1 (le_refl _)
    simp only [Nat.sub_self, List.getD_cons_zero] at h1
    rw [← h1]
    exact (List.count_eq_length.mpr (fun b hb => (ones T hT b hb).symm)).symm
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨T, hT⟩
    refine ⟨hsub, ?_, ?_⟩
    · have := word_len hmu hsub T; rw [wlen T hT] at this; omega
    · intro i
      by_contra hc
      push Not at hc
      have hli : lam.getD (i + 1) 0 ≤ lam.getD i 0 := getD_anti hlam (by omega)
      have hmi : mu.getD (i + 1) 0 ≤ mu.getD i 0 := getD_anti hmu (by omega)
      have s1 : InSkew mu lam i (lam.getD (i + 1) 0 - 1) := ⟨by omega, by omega⟩
      have s2 : InSkew mu lam (i + 1) (lam.getD (i + 1) 0 - 1) := ⟨by omega, by omega⟩
      have := hT.1.2.2 i (i + 1) _ s1 s2 (by omega)
      have e1 := ones T hT _ ((mem_word mu lam T _).mpr ⟨_, _, s1, rfl⟩)
      have e2 := ones T hT _ ((mem_word mu lam T _).mpr ⟨_, _, s2, rfl⟩)
      omega
  · rintro ⟨_, hsum, hstrip⟩
    let T : ℕ → ℕ → ℕ := fun i j => if mu.getD i 0 ≤ j ∧ j < lam.getD i 0 then 1 else 0
    have hT1 : ∀ x ∈ revReadWord mu lam T, x = 1 := by
      intro x hx
      obtain ⟨i, j, hij, rfl⟩ := (mem_word mu lam T x).mp hx
      exact if_pos hij
    have hlen : (revReadWord mu lam T).length = r := by
      have := word_len hmu hsub T; omega
    refine ⟨T, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro i j
      by_cases h : mu.getD i 0 ≤ j ∧ j < lam.getD i 0
      · have : T i j = 1 := if_pos h
        rw [this]; exact ⟨fun _ => Nat.one_pos, fun _ => h⟩
      · have : T i j = 0 := if_neg h
        rw [this]; exact ⟨fun h' => absurd h' h, fun h' => absurd h' (lt_irrefl 0)⟩
    · intro i j₁ j₂ h1 h2 _
      have a : T i j₁ = 1 := if_pos h1
      have b : T i j₂ = 1 := if_pos h2
      omega
    · intro i₁ i₂ j h1 h2 hlt
      unfold InSkew at h1 h2
      have := getD_anti hlam (show i₁ + 1 ≤ i₂ by omega)
      have := hstrip i₁
      omega
    · intro a ha
      by_cases h1 : a = 1
      · subst h1
        simp only [Nat.sub_self, List.getD_cons_zero]
        rw [← hlen]; exact List.count_eq_length.mpr (fun b hb => (hT1 b hb).symm)
      · rw [show a - 1 = (a - 2) + 1 by omega]
        simp only [List.getD_cons_succ, List.getD_nil]
        exact List.count_eq_zero.mpr (fun hm => h1 (hT1 a hm))
    · intro k hk a ha
      rw [List.count_eq_zero.mpr (fun hm => by have := hT1 _ (List.mem_of_mem_take hm); omega)]
      exact Nat.zero_le _
  · intro T₁ T₂ h₁ h₂
    apply eq_of_word h₁.1 h₂.1
    rw [List.eq_replicate_iff.mpr ⟨wlen T₁ h₁, ones T₁ h₁⟩,
      List.eq_replicate_iff.mpr ⟨wlen T₂ h₂, ones T₂ h₂⟩]

theorem rep_getD (r a : ℕ) (ha : 1 ≤ a) :
    (List.replicate r 1).getD (a - 1) 0 = if 1 ≤ a ∧ a ≤ r then 1 else 0 := by
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp
  · exact List.getD_eq_default _ _ (by simp; omega)

theorem dual (mu lam : List ℕ) (r : ℕ) (hmu : IsPartition mu) (hlam : IsPartition lam)
    (hsub : PartSubset mu lam) (hr : 0 < r) :
    ((∃ T, IsLRTableau mu lam (List.replicate r 1) T) ↔ IsVertStrip mu lam r) ∧
      (∀ T₁ T₂, IsLRTableau mu lam (List.replicate r 1) T₁ →
        IsLRTableau mu lam (List.replicate r 1) T₂ → T₁ = T₂) := by
  have wiota : ∀ T, IsLRTableau mu lam (List.replicate r 1) T →
      revReadWord mu lam T = iota1 r := by
    rintro T ⟨hs, hc, hl⟩
    have hp : ∀ x ∈ revReadWord mu lam T, 1 ≤ x := by
      intro x hx
      obtain ⟨i, j, hij, rfl⟩ := (mem_word mu lam T x).mp hx
      exact (hs.1 i j).mp hij
    have hcnt : ∀ a, 1 ≤ a → (revReadWord mu lam T).count a =
        if 1 ≤ a ∧ a ≤ r then 1 else 0 := by
      intro a ha; rw [hc a ha, rep_getD r a ha]
    have hnd : (revReadWord mu lam T).Nodup := by
      apply List.nodup_iff_count_le_one.mpr
      intro a
      by_cases ha : 1 ≤ a
      · rw [hcnt a ha]; split_ifs <;> omega
      · rw [List.count_eq_zero.mpr (fun hm => by have := hp a hm; omega)]; omega
    have hwi : revReadWord mu lam T = iota1 (revReadWord mu lam T).length := by
      apply List.ext_getElem (by rw [iota1_len])
      intro k h1 h2
      rw [latt_word _ hl hp hnd k h1, iota1_get]
    generalize hn : (revReadWord mu lam T).length = n at hwi
    have h1 : r ≤ n := by
      have : r ∈ revReadWord mu lam T :=
        List.count_pos_iff.mp (by rw [hcnt r hr, if_pos ⟨hr, le_refl _⟩]; omega)
      rw [hwi, iota1_mem] at this; omega
    have h2 : n ≤ r := by
      by_contra hc
      have hm : n ∈ revReadWord mu lam T := by rw [hwi, iota1_mem]; omega
      have := hcnt n (by omega)
      rw [if_neg (by omega)] at this
      exact (List.count_eq_zero.mp this) hm
    rw [hwi, show n = r by omega]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨T, hT⟩
    have hw := wiota T hT
    refine ⟨hsub, ?_, ?_⟩
    · have := word_len hmu hsub T; rw [hw, iota1_len] at this; omega
    · intro i
      by_contra hc
      push Not at hc
      have hi : i < lam.length := lt_len_of_pos (by omega)
      have hsubl : List.Sublist (rowRevWord mu lam T i) (revReadWord mu lam T) :=
        List.sublist_flatten_of_mem (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
      rw [hw] at hsubl
      have hpw := (iota1_pairwise r).sublist hsubl
      unfold rowRevWord at hpw
      simp only [List.pairwise_reverse, List.pairwise_map] at hpw
      have := List.pairwise_iff_getElem.mp hpw 0 1 (by simp only [List.length_range]; omega)
        (by simp only [List.length_range]; omega) (by omega)
      simp only [List.getElem_range, Nat.add_zero] at this
      have hwk := hT.1.2.1 i (mu.getD i 0) (mu.getD i 0 + 1) ⟨by omega, by omega⟩
        ⟨by omega, by omega⟩ (by omega)
      omega
  · rintro ⟨_, hsum, hstrip⟩
    let c : ℕ → ℕ := fun i => ∑ k ∈ Finset.range i, (lam.getD k 0 - mu.getD k 0)
    let T : ℕ → ℕ → ℕ := fun i j =>
      if mu.getD i 0 ≤ j ∧ j < lam.getD i 0 then c i + 1 else 0
    have hflat : ∀ n, ((List.range n).map (rowRevWord mu lam T)).flatten = iota1 (c n) := by
      intro n
      induction n with
      | zero => simp [c, iota1]
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.flatten_append, ih]
        simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
          List.append_nil]
        have hcs : c (n + 1) = c n + (lam.getD n 0 - mu.getD n 0) := Finset.sum_range_succ _ _
        have h1 := hstrip n
        have h2 := hsub n
        rcases (show lam.getD n 0 - mu.getD n 0 = 0 ∨ lam.getD n 0 - mu.getD n 0 = 1 by omega)
          with h | h
        · have : rowRevWord mu lam T n = [] := by
            unfold rowRevWord; simp only [h, List.range_zero, List.map_nil, List.reverse_nil]
          rw [this, hcs, h, List.append_nil, Nat.add_zero]
        · have hT : T n (mu.getD n 0) = c n + 1 := if_pos ⟨le_refl _, by omega⟩
          have : rowRevWord mu lam T n = [c n + 1] := by
            unfold rowRevWord
            simp only [h, List.range_one, List.map_cons, List.map_nil, List.reverse_cons,
              List.reverse_nil, List.nil_append, Nat.add_zero, hT]
          rw [this, hcs, h]
          simp [iota1, List.range_succ]
    have hwT : revReadWord mu lam T = iota1 r := by
      have := word_len hmu hsub T
      unfold revReadWord at this ⊢
      rw [hflat] at this ⊢
      rw [iota1_len] at this
      congr 1
      omega
    refine ⟨T, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro i j
      by_cases h : mu.getD i 0 ≤ j ∧ j < lam.getD i 0
      · have : T i j = c i + 1 := if_pos h
        rw [this]; exact ⟨fun _ => Nat.succ_pos _, fun _ => h⟩
      · have : T i j = 0 := if_neg h
        rw [this]; exact ⟨fun h' => absurd h' h, fun h' => absurd h' (lt_irrefl 0)⟩
    · intro i j₁ j₂ h1 h2 _
      have a : T i j₁ = c i + 1 := if_pos h1
      have b : T i j₂ = c i + 1 := if_pos h2
      omega
    · intro i₁ i₂ j h1 h2 hlt
      have a : T i₁ j = c i₁ + 1 := if_pos h1
      have b : T i₂ j = c i₂ + 1 := if_pos h2
      have hc1 : c (i₁ + 1) = c i₁ + (lam.getD i₁ 0 - mu.getD i₁ 0) := Finset.sum_range_succ _ _
      have hc2 : c (i₁ + 1) ≤ c i₂ :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (by omega : i₁ + 1 ≤ i₂))
      unfold InSkew at h1 h2
      omega
    · intro a ha
      rw [hwT, iota1_count, rep_getD r a ha]
    · rw [hwT]; exact iota1_latt r
  · intro T₁ T₂ h₁ h₂
    exact eq_of_word h₁.1 h₂.1 (by rw [wiota T₁ h₁, wiota T₂ h₂])

theorem sk3 (i j : ℕ) : InSkew [2, 1] [3, 2, 1] i j ↔
    (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 0) := by
  rcases i with _ | _ | _ | i <;> simp [InSkew] <;> omega

theorem w3 (T : ℕ → ℕ → ℕ) : revReadWord [2, 1] [3, 2, 1] T = [T 0 2, T 1 1, T 2 0] := by
  rfl

def mk3 (x y z : ℕ) : ℕ → ℕ → ℕ := fun i j =>
  if i = 0 ∧ j = 2 then x else if i = 1 ∧ j = 1 then y else if i = 2 ∧ j = 0 then z else 0

theorem ssyt3 (x y z : ℕ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    IsSkewSSYT [2, 1] [3, 2, 1] (mk3 x y z) := by
  refine ⟨fun i j => ?_, fun i j₁ j₂ h1 h2 _ => ?_, fun i₁ i₂ j h1 h2 hlt => ?_⟩
  · rw [sk3]
    unfold mk3
    split_ifs <;> omega
  · rw [sk3] at h1 h2
    have : j₁ = j₂ := by omega
    subst this; exact le_refl _
  · rw [sk3] at h1 h2
    omega

theorem part3a : ∃ T₁ T₂ : ℕ → ℕ → ℕ,
      T₁ ≠ T₂ ∧
      IsLRTableau [2, 1] [3, 2, 1] [2, 1] T₁ ∧
      IsLRTableau [2, 1] [3, 2, 1] [2, 1] T₂ ∧
      (∀ T, IsLRTableau [2, 1] [3, 2, 1] [2, 1] T → T = T₁ ∨ T = T₂) := by
  refine ⟨mk3 1 1 2, mk3 1 2 1, ?_, ?_, ?_, ?_⟩
  · intro h
    have := congrFun (congrFun h 1) 1
    simp [mk3] at this
  · refine ⟨ssyt3 1 1 2 (by omega) (by omega) (by omega), ?_, ?_⟩
    · intro a ha
      rw [w3]
      rcases a with _ | _ | _ | a <;> simp [mk3, List.count_cons] <;> omega
    · intro k hk a ha
      rw [w3] at hk ⊢
      simp only [mk3] at hk ⊢
      simp at hk
      interval_cases k <;> rcases a with _ | _ | a <;> simp [List.count_cons] <;> omega
  · refine ⟨ssyt3 1 2 1 (by omega) (by omega) (by omega), ?_, ?_⟩
    · intro a ha
      rw [w3]
      rcases a with _ | _ | _ | a <;> simp [mk3, List.count_cons] <;> omega
    · intro k hk a ha
      rw [w3] at hk ⊢
      simp only [mk3] at hk ⊢
      simp at hk
      interval_cases k <;> rcases a with _ | _ | a <;> simp [List.count_cons] <;> omega
  · intro T ⟨hs, hc, hl⟩
    have hT : T = mk3 (T 0 2) (T 1 1) (T 2 0) := by
      funext i j
      by_cases h : InSkew [2, 1] [3, 2, 1] i j
      · rw [sk3] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [mk3]
      · have h0 : T i j = 0 := by
          have := (hs.1 i j).not.mp h
          omega
        rw [sk3] at h
        rw [h0]
        unfold mk3
        split_ifs <;> omega
    have hx : 0 < T 0 2 := (hs.1 0 2).mp ((sk3 0 2).mpr (by omega))
    have hy : 0 < T 1 1 := (hs.1 1 1).mp ((sk3 1 1).mpr (by omega))
    have hz : 0 < T 2 0 := (hs.1 2 0).mp ((sk3 2 0).mpr (by omega))
    have c1 := hc 1 (le_refl _)
    have c2 := hc 2 (by omega)
    have l1 := hl 1 (by rw [w3]; simp) 1 (le_refl _)
    rw [w3] at c1 c2 l1
    simp [List.count_cons] at c1 c2 l1
    rw [hT]
    generalize T 0 2 = x at *
    generalize T 1 1 = y at *
    generalize T 2 0 = z at *
    split_ifs at c1 c2 l1 <;> subst_vars <;> simp_all <;> omega

theorem part3b : ∃ T_bad : ℕ → ℕ → ℕ,
      IsSkewSSYT [2, 1] [3, 2, 1] T_bad ∧
      HasContent [2, 1] [3, 2, 1] T_bad [2, 1] ∧
      ¬ IsLatticeWord (revReadWord [2, 1] [3, 2, 1] T_bad) := by
  refine ⟨mk3 2 1 1, ssyt3 2 1 1 (by omega) (by omega) (by omega), ?_, ?_⟩
  · intro a ha
    rw [w3]
    rcases a with _ | _ | _ | a <;> simp [mk3, List.count_cons] <;> omega
  · intro h
    have := h 1 (by rw [w3]; simp) 1 (le_refl _)
    rw [w3] at this
    simp [mk3, List.count_cons] at this

theorem orth : ∀ i j : Fin 5,
      charInner (Equiv.Perm (Fin 4)) (irrepS4 i) (irrepS4 j) = if i = j then 24 else 0 := by
  decide +kernel

theorem horiz_iff (mu lam : List ℕ) (r : ℕ) : IsHorizStrip mu lam r ↔
    ((∀ i < mu.length, mu.getD i 0 ≤ lam.getD i 0) ∧ lam.sum = mu.sum + r ∧
      ∀ i < lam.length, lam.getD (i + 1) 0 ≤ mu.getD i 0) := by
  unfold IsHorizStrip PartSubset
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun i _ => h1 i, h2, fun i _ => h3 i⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i => ?_, h2, fun i => ?_⟩
    · by_cases hi : i < mu.length
      · exact h1 i hi
      · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
    · by_cases hi : i < lam.length
      · exact h3 i hi
      · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _

theorem vert_iff (mu lam : List ℕ) (r : ℕ) : IsVertStrip mu lam r ↔
    ((∀ i < mu.length, mu.getD i 0 ≤ lam.getD i 0) ∧ lam.sum = mu.sum + r ∧
      ∀ i < lam.length, lam.getD i 0 ≤ mu.getD i 0 + 1) := by
  unfold IsVertStrip PartSubset
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun i _ => h1 i, h2, fun i _ => h3 i⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i => ?_, h2, fun i => ?_⟩
    · by_cases hi : i < mu.length
      · exact h1 i hi
      · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
    · by_cases hi : i < lam.length
      · exact h3 i hi
      · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _

theorem bridge : ∀ (muSgn nuSgn : Bool) (idx : Fin 5),
      let mu := if muSgn then [1, 1] else [2]
      let lam := partS4 idx
      let cond := if nuSgn then IsVertStrip mu lam 2 else IsHorizStrip mu lam 2
      (cond → charInner (Equiv.Perm (Fin 4)) (irrepS4 idx) (indCharSum youngSubgroup22 (irrepS22 muSgn nuSgn)) = 96) ∧
      (¬ cond → charInner (Equiv.Perm (Fin 4)) (irrepS4 idx) (indCharSum youngSubgroup22 (irrepS22 muSgn nuSgn)) = 0) := by
  intro muSgn nuSgn idx
  simp only [horiz_iff, vert_iff]
  revert muSgn nuSgn idx
  decide +kernel

end OMA.P_mo_300904

theorem OMA.solution : type_of% @OMA.S_mo_300904.main :=
  ⟨OMA.P_mo_300904.frob, OMA.P_mo_300904.conjInv, OMA.P_mo_300904.pieri, OMA.P_mo_300904.dual,
    OMA.P_mo_300904.part3a, OMA.P_mo_300904.part3b, OMA.P_mo_300904.orth, OMA.P_mo_300904.bridge⟩
