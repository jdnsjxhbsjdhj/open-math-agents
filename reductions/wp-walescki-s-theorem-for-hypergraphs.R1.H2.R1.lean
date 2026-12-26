import OMAReductions.R_wp_walescki_s_theorem_for_hypergraphs_R1

/-!
# Exact Discharge of `k = n - 1` and Uniformity Split (`k = 3` vs. `4 ≤ k`) for `wp-walescki-s-theorem-for-hypergraphs.R1.H2`

Unconditionally proves the complementary boundary case `k = n - 1` (`4 ≤ n`): the single identity
tight Hamilton cycle `m = 1, σ = fun _ => 1` covers every `(n - 1)`-subset `s ⊆ Fin n` uniquely
(for the unique omitted vertex `x ∈ Finset.univ \ s`, the `(n - 1)`-window starting at
`⟨(x.val + 1) % n, _⟩` omits `x` and has cardinality `n - 1`, hence equals `s`).

Splits the remaining non-degenerate uniformity range (`3 ≤ k`, `k + 2 ≤ n`) cleanly into:
- `H1`: 3-uniform tight Hamiltonian cycle decompositions (`k = 3`, `5 ≤ n`);
- `H2`: higher uniformities (`4 ≤ k`, `k + 2 ≤ n`).
-/

namespace OMA.R_wp_walescki_s_theorem_for_hypergraphs_R1_H2_R1

open OMA.S_wp_walescki_s_theorem_for_hypergraphs

private lemma k_pred_discharge (n : ℕ) (hn : 4 ≤ n) :
    ∃ (m : ℕ) (σ : Fin m → Equiv.Perm (Fin n)),
      ∀ s : Finset (Fin n), s.card = n - 1 → ∃! c : Fin m, s ∈ tightCycleEdges (n - 1) (σ c) := by
  refine ⟨1, fun _ => 1, fun s hs => ⟨0, ?_, fun c _ => Subsingleton.elim c 0⟩⟩
  have hcomp_card : (Finset.univ \ s).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hs]
    omega
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcomp_card
  have hx_not : x ∉ s := by
    have hmem : x ∈ Finset.univ \ s := by rw [hx]; exact Finset.mem_singleton_self x
    exact (Finset.mem_sdiff.mp hmem).2
  have hs_eq : s = Finset.univ.erase x := by
    ext y
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · intro hy hxy
      subst hxy
      exact hx_not hy
    · intro hyx
      by_contra hys
      have hmem : y ∈ Finset.univ \ s := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hys⟩
      rw [hx, Finset.mem_singleton] at hmem
      exact hyx hmem
  let i : Fin n := ⟨(x.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  unfold tightCycleEdges
  dsimp only
  rw [Finset.mem_image]
  refine ⟨i, Finset.mem_univ i, ?_⟩
  have hinj : Function.Injective (fun j : Fin (n - 1) =>
      (⟨(i.val + j.val) % n, Nat.mod_lt _ i.pos⟩ : Fin n)) := by
    intro j₁ j₂ heq
    have hval : (i.val + j₁.val) % n = (i.val + j₂.val) % n := congrArg Fin.val heq
    have hj1 : j₁.val < n - 1 := j₁.isLt
    have hj2 : j₂.val < n - 1 := j₂.isLt
    have hi : i.val < n := i.isLt
    apply Fin.ext
    by_cases h1 : i.val + j₁.val < n <;> by_cases h2 : i.val + j₂.val < n
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval; omega
    · have h2' : (i.val + j₂.val) % n = i.val + j₂.val - n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [Nat.mod_eq_of_lt h1, h2'] at hval; omega
    · have h1' : (i.val + j₁.val) % n = i.val + j₁.val - n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h1', Nat.mod_eq_of_lt h2] at hval; omega
    · have h1' : (i.val + j₁.val) % n = i.val + j₁.val - n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have h2' : (i.val + j₂.val) % n = i.val + j₂.val - n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h1', h2'] at hval; omega
  have hcard_w : (window (n - 1) 1 i).card = n - 1 := by
    unfold window
    simp only [Equiv.Perm.one_apply]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hsub_w : window (n - 1) 1 i ⊆ s := by
    rw [hs_eq]
    intro y hy
    unfold window at hy
    rw [Finset.mem_image] at hy
    obtain ⟨j, _, rfl⟩ := hy
    simp only [Equiv.Perm.one_apply, Finset.mem_erase, Finset.mem_univ, and_true]
    intro heq
    have hval : (i.val + j.val) % n = x.val := congrArg Fin.val heq
    have hmod : (x.val + 1 + j.val) % n = x.val := by
      have : ((x.val + 1) % n + j.val) % n = (x.val + 1 + j.val) % n := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      simpa [i, this] using hval
    have hj : j.val < n - 1 := j.isLt
    have hxlt : x.val < n := x.isLt
    by_cases hlt : x.val + 1 + j.val < n
    · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
    · have hmod' : (x.val + 1 + j.val) % n = x.val + 1 + j.val - n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod'] at hmod; omega
  exact Finset.eq_of_subset_of_card_le hsub_w (by omega)

/-- Three-uniform tight Hamiltonian cycle decompositions (`k = 3`, `5 ≤ n`). -/
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ∣ n.choose 3 →
    ∃ (m : ℕ) (σ : Fin m → Equiv.Perm (Fin n)),
      ∀ s : Finset (Fin n), s.card = 3 → ∃! c : Fin m, s ∈ tightCycleEdges 3 (σ c)

/-- Higher-uniformity tight Hamiltonian cycle decompositions (`4 ≤ k`, `k + 2 ≤ n`). -/
def H2 : Prop :=
  ∀ n k : ℕ, 4 ≤ k → k + 2 ≤ n → n ∣ n.choose k →
    ∃ (m : ℕ) (σ : Fin m → Equiv.Perm (Fin n)),
      ∀ s : Finset (Fin n), s.card = k → ∃! c : Fin m, s ∈ tightCycleEdges k (σ c)

theorem main : H1 → H2 → OMA.R_wp_walescki_s_theorem_for_hypergraphs_R1.H2 := by
  intro h1 h2 n k hk hkn hdvd
  by_cases htop : k = n - 1
  · subst htop
    exact k_pred_discharge n (by omega)
  · by_cases hk3 : k = 3
    · subst hk3
      exact h1 n (by omega) hdvd
    · exact h2 n k (by omega) (by omega) hdvd

end OMA.R_wp_walescki_s_theorem_for_hypergraphs_R1_H2_R1
