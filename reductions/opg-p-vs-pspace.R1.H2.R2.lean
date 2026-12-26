import OMAReductions.R_opg_p_vs_pspace_R1

/-!
# NP inside the alternating bit game: `P ≠ NP` implies `opg-p-vs-pspace.R1.H2`

`R1.H2` asks for a polynomial-time referee whose alternating bit game of horizon
`2 * (n ^ d + d)` (with `n` the bit length of the input) defines a language outside `P`.
This reduction realises the classical inclusion `NP ⊆ PSPACE` inside that game.

The first player moves at the odd times `1, 3, …` and the second player at the even times. If the
referee looks only at the first player's bits, then the second player's moves are irrelevant and
the game value is a plain existential search over the first player's `n ^ d + d` bits. `main`
proves this by induction on the number of remaining rounds, for an arbitrary already-played
prefix. It also proves that the codes `bitsVal t` of the bit strings `t` of length `N` are exactly
the numbers below `2 ^ N`.

Hypotheses:
* `H1` (deinterleaving referee, a polynomial-time machine construction): for every
  polynomial-time `W` there is a polynomial-time `V` that, on the code of an interleaved move
  sequence, discards the second player's bits and runs `W` on the first player's bits. Moves are
  listed most recent first, so a play of `2 N` moves is `[u₁, t₁, u₂, t₂, …, u_N, t_N]`,
  `u` being the second player's bits and `t` the first player's.
  Concretely `V (Nat.pair x r) = W (Nat.pair x (bits of r at even positions))` works.
* `H2` (`P ≠ NP` in the statement's encoding): some polynomial-time `W` and degree `d` give a
  language `x ↦ ∃ s < 2 ^ (n ^ d + d), W ⟨x, s⟩` that is not in `P`.
-/

namespace OMA.R_opg_p_vs_pspace_R1_H2_R2

open OMA.S_opg_p_vs_pspace Computability

/-- A polynomial-time referee can ignore the second player's (interleaved) bits. -/
def H1 : Prop :=
  ∀ W : ℕ → Bool, InP W → ∃ V : ℕ → Bool, InP V ∧
    ∀ (x : ℕ) (u t : List Bool), u.length = t.length →
      V (Nat.pair x (bitsVal (List.zipWith (fun a b => [a, b]) u t).flatten)) =
        W (Nat.pair x (bitsVal t))

/-- `P ≠ NP`: some polynomially bounded existential search over a polynomial-time predicate
is not decidable in polynomial time. -/
def H2 : Prop :=
  ∃ (d : ℕ) (W : ℕ → Bool), InP W ∧
    ∀ L : ℕ → Bool,
      (∀ x : ℕ, L x = true ↔
        ∃ s, s < 2 ^ ((encodeNat x).length ^ d + d) ∧ W (Nat.pair x s) = true) →
      ¬ InP L

lemma interleave_cons (a b : Bool) (u t : List Bool) :
    (List.zipWith (fun a b => [a, b]) (a :: u) (b :: t)).flatten =
      a :: b :: (List.zipWith (fun a b => [a, b]) u t).flatten := by
  simp

lemma bitsVal_lt (t : List Bool) : bitsVal t < 2 ^ t.length := by
  induction t with
  | nil => simp [bitsVal]
  | cons b bs ih =>
    simp only [bitsVal, List.length_cons, pow_succ]
    split <;> omega

lemma bitsVal_surj (N : ℕ) : ∀ s, s < 2 ^ N → ∃ t : List Bool, t.length = N ∧ bitsVal t = s := by
  induction N with
  | zero => intro s hs; exact ⟨[], rfl, by simp [bitsVal]; omega⟩
  | succ N ih =>
    intro s hs
    rw [pow_succ] at hs
    by_cases h : s < 2 ^ N
    · obtain ⟨t, ht, hv⟩ := ih s h
      exact ⟨false :: t, by simp [ht], by simp [bitsVal, hv]⟩
    · obtain ⟨t, ht, hv⟩ := ih (s - 2 ^ N) (by omega)
      exact ⟨true :: t, by simp [ht], by simp [bitsVal, hv, ht]; omega⟩

/-- With a referee that only reads the first player's bits, the game is an existential search
over those bits, from any position reached after a whole number of rounds. -/
lemma gameVal_interleave (F W' : ℕ → Bool)
    (hF : ∀ u t : List Bool, u.length = t.length →
      F (bitsVal (List.zipWith (fun a b => [a, b]) u t).flatten) = W' (bitsVal t)) :
    ∀ (j : ℕ) (u₀ t₀ : List Bool), u₀.length = t₀.length →
      (gameVal F (2 * j) (List.zipWith (fun a b => [a, b]) u₀ t₀).flatten = true ↔
        ∃ t : List Bool, t.length = j ∧ W' (bitsVal (t ++ t₀)) = true) := by
  intro j
  induction j with
  | zero =>
    intro u₀ t₀ h
    simp only [gameVal, hF u₀ t₀ h]
    constructor
    · intro hw; exact ⟨[], rfl, by simpa using hw⟩
    · rintro ⟨t, ht, hw⟩
      rw [List.length_eq_zero_iff] at ht
      subst ht
      simpa using hw
  | succ j ih =>
    classical
    intro u₀ t₀ h
    have k : ∀ b b' : Bool,
        gameVal F (2 * j) (b' :: b :: (List.zipWith (fun a b => [a, b]) u₀ t₀).flatten) =
          decide (∃ t : List Bool, t.length = j ∧ W' (bitsVal (t ++ b :: t₀)) = true) := by
      intro b b'
      rw [← interleave_cons, Bool.eq_iff_iff, decide_eq_true_iff]
      exact ih (b' :: u₀) (b :: t₀) (by simp [h])
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring]
    simp only [gameVal, k, Bool.or_self, Bool.not_not, Bool.or_eq_true, decide_eq_true_iff]
    constructor
    · rintro (⟨t, ht, hw⟩ | ⟨t, ht, hw⟩)
      · exact ⟨t ++ [false], by simp [ht], by simpa using hw⟩
      · exact ⟨t ++ [true], by simp [ht], by simpa using hw⟩
    · rintro ⟨t, ht, hw⟩
      have hne : t ≠ [] := by rintro rfl; simp at ht
      have ht' : t = t.dropLast ++ [t.getLast hne] := (List.dropLast_append_getLast hne).symm
      have hlen : t.dropLast.length = j := by simp [ht]
      rw [ht'] at hw
      cases hb : t.getLast hne
      · left; exact ⟨t.dropLast, hlen, by simpa [hb] using hw⟩
      · right; exact ⟨t.dropLast, hlen, by simpa [hb] using hw⟩

theorem main : H1 → H2 → OMA.R_opg_p_vs_pspace_R1.H2 := by
  rintro h1 ⟨d, W, hW, hL⟩
  obtain ⟨V, hV, hVW⟩ := h1 W hW
  refine ⟨d, V, hV, hL _ ?_⟩
  intro x
  have key := gameVal_interleave (fun r => V (Nat.pair x r)) (fun s => W (Nat.pair x s))
    (fun u t h => hVW x u t h) ((encodeNat x).length ^ d + d) [] [] rfl
  simp only [List.zipWith_nil_left, List.flatten_nil, List.append_nil] at key
  rw [key]
  constructor
  · rintro ⟨t, ht, hw⟩
    exact ⟨bitsVal t, ht ▸ bitsVal_lt t, hw⟩
  · rintro ⟨s, hs, hw⟩
    obtain ⟨t, ht, rfl⟩ := bitsVal_surj _ s hs
    exact ⟨t, ht, hw⟩

end OMA.R_opg_p_vs_pspace_R1_H2_R2
