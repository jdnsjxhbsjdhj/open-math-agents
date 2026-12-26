import OMAStatements.S_tcs500_1012_explicit_binary_codes_with_efficient_lis
import Mathlib

namespace OMA.S_tcs500_1012_explicit_binary_codes_with_efficient_lis

private lemma sq_sum_le_card_mul_sum_sq_nat {α : Type*} [Fintype α] (f : α → ℕ) :
    (∑ i : α, f i) ^ 2 ≤ Fintype.card α * ∑ i : α, (f i) ^ 2 := by
  zify
  have hnonneg : (0 : ℤ) ≤ ∑ i : α, ∑ j : α, ((f i : ℤ) - (f j : ℤ)) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexpand : ∑ i : α, ∑ j : α, ((f i : ℤ) - (f j : ℤ)) ^ 2 =
      2 * (Fintype.card α : ℤ) * (∑ i : α, (f i : ℤ) ^ 2) - 2 * (∑ i : α, (f i : ℤ)) ^ 2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, Finset.card_univ]
    have h1 : ∑ x : α, ∑ y : α, 2 * (f x : ℤ) * (f y : ℤ) =
        2 * (∑ x : α, (f x : ℤ)) ^ 2 := by
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    have h2 : ∑ x : α, ∑ y : α, (f y : ℤ) ^ 2 =
        (Fintype.card α : ℤ) * ∑ y : α, (f y : ℤ) ^ 2 := by
      simp [Finset.sum_const]
    have h3 : ∑ x : α, (Fintype.card α : ℤ) * (f x : ℤ) ^ 2 =
        (Fintype.card α : ℤ) * ∑ x : α, (f x : ℤ) ^ 2 := by
      rw [← Finset.mul_sum]
    linarith
  linarith

private lemma card_filter_add_not {β : Type*} (s : Finset β) (p : β → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  simp_rw [Finset.card_filter, ← Finset.sum_add_distrib]
  have h1 : ∀ x, (if p x then 1 else 0) + (if ¬ p x then 1 else 0) = 1 := fun x => by
    by_cases hx : p x <;> simp [hx]
  simp_rw [h1]
  simp

private lemma binary_indicator_ne (a b t : ZMod 2) :
    (if a ≠ b then (1 : ℕ) else 0) =
      (if a ≠ t then 1 else 0) * (if b = t then 1 else 0) +
      (if a = t then 1 else 0) * (if b ≠ t then 1 else 0) := by
  revert a b t
  decide

private lemma johnson_bound_gen {α : Type*} [Fintype α] (d e : ℕ)
    (C : Finset (α → ZMod 2)) (y : α → ZMod 2)
    (hdist : HasMinDist C d) (he : 2 * e ≤ Fintype.card α) :
    (listBall C y e).card * (Fintype.card α * d) ≤
      Fintype.card α * d + 2 * (listBall C y e).card * e * (Fintype.card α - e) := by
  set n := Fintype.card α
  set S := listBall C y e
  set L := S.card
  by_cases hL0 : L = 0
  · simp [hL0]
  have hLpos : 0 < L := Nat.pos_of_ne_zero hL0
  let k : α → ℕ := fun i => (S.filter fun c => c i ≠ y i).card
  let T : ℕ := ∑ i : α, k i
  have hT_eq : T = ∑ c ∈ S, hammingDist c y := by
    dsimp only [T, k, hammingDist]
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
  have hT_le : T ≤ L * e := by
    rw [hT_eq]
    calc
      ∑ c ∈ S, hammingDist c y ≤ ∑ _c ∈ S, e := by
        refine Finset.sum_le_sum fun c hc => ?_
        exact (Finset.mem_filter.mp hc).2
      _ = L * e := by simp [L]
  have hpair_eq : ∑ c₁ ∈ S, ∑ c₂ ∈ S, hammingDist c₁ c₂ = ∑ i : α, 2 * k i * (L - k i) := by
    dsimp only [hammingDist]
    simp_rw [Finset.card_filter]
    calc
      ∑ c₁ ∈ S, ∑ c₂ ∈ S, ∑ i : α, (if c₁ i ≠ c₂ i then 1 else 0)
          = ∑ c₁ ∈ S, ∑ i : α, ∑ c₂ ∈ S, (if c₁ i ≠ c₂ i then 1 else 0) := by
            refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_comm
      _ = ∑ i : α, ∑ c₁ ∈ S, ∑ c₂ ∈ S, (if c₁ i ≠ c₂ i then 1 else 0) := Finset.sum_comm
      _ = ∑ i : α, 2 * k i * (L - k i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hcomp : (S.filter fun c => c i ≠ y i).card +
                (S.filter fun c => c i = y i).card = L := by
              simpa [L, not_not] using card_filter_add_not S (fun c => c i ≠ y i)
            have hcompl_eq : (S.filter fun c => c i = y i).card = L - k i := by
              dsimp only [k]
              omega
            have hstep : ∑ c₁ ∈ S, ∑ c₂ ∈ S, (if c₁ i ≠ c₂ i then 1 else 0) =
                (∑ c₁ ∈ S, if c₁ i ≠ y i then 1 else 0) *
                  (∑ c₂ ∈ S, if c₂ i = y i then 1 else 0) +
                (∑ c₁ ∈ S, if c₁ i = y i then 1 else 0) *
                  (∑ c₂ ∈ S, if c₂ i ≠ y i then 1 else 0) := by
              calc
                ∑ c₁ ∈ S, ∑ c₂ ∈ S, (if c₁ i ≠ c₂ i then 1 else 0)
                    = ∑ c₁ ∈ S, ∑ c₂ ∈ S,
                        ((if c₁ i ≠ y i then 1 else 0) * (if c₂ i = y i then 1 else 0) +
                         (if c₁ i = y i then 1 else 0) * (if c₂ i ≠ y i then 1 else 0)) := by
                      refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ =>
                        binary_indicator_ne (c₁ i) (c₂ i) (y i)
                _ = (∑ c₁ ∈ S, ∑ c₂ ∈ S,
                        (if c₁ i ≠ y i then 1 else 0) * (if c₂ i = y i then 1 else 0)) +
                    (∑ c₁ ∈ S, ∑ c₂ ∈ S,
                        (if c₁ i = y i then 1 else 0) * (if c₂ i ≠ y i then 1 else 0)) := by
                      simp only [Finset.sum_add_distrib]
                _ = (∑ c₁ ∈ S, (if c₁ i ≠ y i then 1 else 0) *
                        ∑ c₂ ∈ S, (if c₂ i = y i then 1 else 0)) +
                    (∑ c₁ ∈ S, (if c₁ i = y i then 1 else 0) *
                        ∑ c₂ ∈ S, (if c₂ i ≠ y i then 1 else 0)) := by
                      simp only [Finset.mul_sum]
                _ = (∑ c₁ ∈ S, if c₁ i ≠ y i then 1 else 0) *
                        (∑ c₂ ∈ S, if c₂ i = y i then 1 else 0) +
                    (∑ c₁ ∈ S, if c₁ i = y i then 1 else 0) *
                        (∑ c₂ ∈ S, if c₂ i ≠ y i then 1 else 0) := by
                      simp only [Finset.sum_mul]
            rw [hstep, ← Finset.card_filter, ← Finset.card_filter]
            change k i * (S.filter fun c => c i = y i).card +
                (S.filter fun c => c i = y i).card * k i = 2 * k i * (L - k i)
            rw [hcompl_eq]
            ring
  have hpair_ge : L * (L - 1) * d ≤ ∑ c₁ ∈ S, ∑ c₂ ∈ S, hammingDist c₁ c₂ := by
    have hinner : ∀ c₁ ∈ S, (L - 1) * d ≤ ∑ c₂ ∈ S, hammingDist c₁ c₂ := by
      intro c₁ hc₁
      have hc₁C : c₁ ∈ C := (Finset.mem_filter.mp hc₁).1
      calc
        (L - 1) * d = (S.erase c₁).card * d := by rw [Finset.card_erase_of_mem hc₁]
        _ = ∑ _c₂ ∈ S.erase c₁, d := by simp
        _ ≤ ∑ c₂ ∈ S.erase c₁, hammingDist c₁ c₂ := by
          refine Finset.sum_le_sum fun c₂ hc₂ => ?_
          have hne : c₂ ≠ c₁ := (Finset.mem_erase.mp hc₂).1
          have hc₂C : c₂ ∈ C := (Finset.mem_filter.mp (Finset.mem_erase.mp hc₂).2).1
          exact hdist c₁ hc₁C c₂ hc₂C hne.symm
        _ ≤ ∑ c₂ ∈ S, hammingDist c₁ c₂ :=
          Finset.sum_le_sum_of_subset (Finset.erase_subset c₁ S)
    calc
      L * (L - 1) * d = ∑ _c₁ ∈ S, (L - 1) * d := by simp [L, mul_assoc]
      _ ≤ ∑ c₁ ∈ S, ∑ c₂ ∈ S, hammingDist c₁ c₂ := Finset.sum_le_sum hinner
  have hcs : T ^ 2 ≤ n * ∑ i : α, (k i) ^ 2 := sq_sum_le_card_mul_sum_sq_nat k
  have hmain_int : (n : ℤ) * (L : ℤ) * ((L : ℤ) - 1) * (d : ℤ) ≤
      2 * (L : ℤ) ^ 2 * (e : ℤ) * ((n : ℤ) - (e : ℤ)) := by
    have hk_le : ∀ i : α, k i ≤ L := fun i => Finset.card_le_card (Finset.filter_subset _ _)
    have hsum_z : (∑ i : α, (2 * k i * (L - k i) : ℕ) : ℤ) =
        2 * (L : ℤ) * (T : ℤ) - 2 * (∑ i : α, (k i : ℤ) ^ 2) := by
      have hterm : ∀ i : α, ((2 * k i * (L - k i) : ℕ) : ℤ) =
          2 * (L : ℤ) * (k i : ℤ) - 2 * (k i : ℤ) ^ 2 := by
        intro i
        have hi := hk_le i
        zify [hi]
        ring
      rw [Nat.cast_sum]
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 : (L : ℤ) * ((L : ℤ) - 1) * (d : ℤ) ≤
        2 * (L : ℤ) * (T : ℤ) - 2 * (∑ i : α, (k i : ℤ) ^ 2) := by
      rw [← hsum_z]
      have hge' : L * (L - 1) * d ≤ ∑ i : α, 2 * k i * (L - k i) := by
        rwa [← hpair_eq]
      have hL1 : 1 ≤ L := hLpos
      zify [hL1] at hge'
      exact hge'
    have hcs_z : (T : ℤ) ^ 2 ≤ (n : ℤ) * (∑ i : α, (k i : ℤ) ^ 2) := by
      exact_mod_cast hcs
    have hT_z : (T : ℤ) ≤ (L : ℤ) * (e : ℤ) := by exact_mod_cast hT_le
    have he_z : 2 * (e : ℤ) ≤ (n : ℤ) := by exact_mod_cast he
    have hquad : 2 * (n : ℤ) * (L : ℤ) * (T : ℤ) - 2 * (T : ℤ) ^ 2 ≤
        2 * (n : ℤ) * (L : ℤ) * ((L : ℤ) * (e : ℤ)) - 2 * ((L : ℤ) * (e : ℤ)) ^ 2 := by
      have hdiff : (2 * (n : ℤ) * (L : ℤ) * ((L : ℤ) * (e : ℤ)) - 2 * ((L : ℤ) * (e : ℤ)) ^ 2) -
          (2 * (n : ℤ) * (L : ℤ) * (T : ℤ) - 2 * (T : ℤ) ^ 2) =
          2 * ((L : ℤ) * (e : ℤ) - (T : ℤ)) * ((n : ℤ) * (L : ℤ) - (L : ℤ) * (e : ℤ) - (T : ℤ)) := by
        ring
      have hfac1 : (0 : ℤ) ≤ (L : ℤ) * (e : ℤ) - (T : ℤ) := by linarith
      have hfac2 : (0 : ℤ) ≤ (n : ℤ) * (L : ℤ) - (L : ℤ) * (e : ℤ) - (T : ℤ) := by
        nlinarith
      nlinarith
    have hn0 : (0 : ℤ) ≤ (n : ℤ) := Nat.cast_nonneg n
    nlinarith
  have hcancel : (L : ℤ) * ((n : ℤ) * (d : ℤ)) ≤
      (n : ℤ) * (d : ℤ) + 2 * (L : ℤ) * (e : ℤ) * ((n : ℤ) - (e : ℤ)) := by
    have hLpos_z : (0 : ℤ) < (L : ℤ) := Nat.cast_pos.mpr hLpos
    nlinarith
  have hen : e ≤ n := by omega
  zify [hen]
  exact hcancel

private lemma card_ball_eq {n e : ℕ} (c : Fin n → ZMod 2) :
    (Finset.univ.filter fun y : Fin n → ZMod 2 => hammingDist c y ≤ e).card =
      ∑ k ∈ Finset.range (e + 1), Nat.choose n k := by
  have h1 : (Finset.univ.filter fun y : Fin n → ZMod 2 => hammingDist c y ≤ e).card =
      Fintype.card {S : Finset (Fin n) // S.card ≤ e} := by
    rw [← Fintype.card_subtype]
    refine Fintype.card_congr
      { toFun := fun ⟨y, hy⟩ => ⟨Finset.univ.filter fun i => c i ≠ y i, hy⟩
        invFun := fun ⟨S, hS⟩ => ⟨fun i => if i ∈ S then c i + 1 else c i, by
          unfold hammingDist
          have : (Finset.univ.filter fun i => c i ≠ (if i ∈ S then c i + 1 else c i)) = S := by
            ext i
            by_cases hi : i ∈ S
            · simp [hi]
            · simp [hi]
          rw [this]
          exact hS⟩
        left_inv := fun ⟨y, _⟩ => by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases h : c i = y i
          · simp [h]
          · have hplus : c i + 1 = y i := by
              have hb : ∀ a b : ZMod 2, a ≠ b → a + 1 = b := by decide
              exact hb (c i) (y i) h
            simp [h, hplus]
        right_inv := fun ⟨S, _⟩ => by
          ext i
          by_cases hi : i ∈ S
          · simp [hi]
          · simp [hi] }
  rw [h1, Fintype.card_subtype]
  have hset : ((Finset.univ : Finset (Finset (Fin n))).filter fun S => S.card ≤ e) =
      (Finset.range (e + 1)).biUnion (fun k => Finset.powersetCard k (Finset.univ : Finset (Fin n))) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro hS
      exact ⟨S.card, Nat.lt_succ_of_le hS, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact Nat.lt_succ_iff.mp hk
  rw [hset, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro k₁ _ k₂ _ hne
    refine Finset.disjoint_left.mpr ?_
    intro S hS₁ hS₂
    rw [Finset.mem_powersetCard] at hS₁ hS₂
    exact hne (hS₁.2.symm.trans hS₂.2)

private lemma capacity_converse {n e L : ℕ} (C : Finset (Fin n → ZMod 2))
    (hlist : IsListDecodable C e L) :
    C.card * (∑ k ∈ Finset.range (e + 1), Nat.choose n k) ≤ L * 2 ^ n := by
  have hdouble : C.card * (∑ k ∈ Finset.range (e + 1), Nat.choose n k) =
      ∑ y : Fin n → ZMod 2, (listBall C y e).card := by
    calc
      C.card * (∑ k ∈ Finset.range (e + 1), Nat.choose n k)
          = ∑ c ∈ C, (Finset.univ.filter fun y : Fin n → ZMod 2 => hammingDist c y ≤ e).card := by
            simp [card_ball_eq]
      _ = ∑ c ∈ C, ∑ y : Fin n → ZMod 2, (if hammingDist c y ≤ e then 1 else 0) := by
            simp_rw [Finset.card_filter]
      _ = ∑ y : Fin n → ZMod 2, ∑ c ∈ C, (if hammingDist c y ≤ e then 1 else 0) := Finset.sum_comm
      _ = ∑ y : Fin n → ZMod 2, (listBall C y e).card := by
            simp_rw [listBall, Finset.card_filter]
  rw [hdouble]
  calc
    ∑ y : Fin n → ZMod 2, (listBall C y e).card
        ≤ ∑ _y : Fin n → ZMod 2, L := Finset.sum_le_sum fun y _ => hlist y
    _ = Fintype.card (Fin n → ZMod 2) * L := by simp
    _ = L * 2 ^ n := by
        rw [mul_comm]
        simp [Fintype.card_pi, Fintype.card_fin, ZMod.card]

private lemma hadamard_eval_injective (k : ℕ) :
    Function.Injective (fun (a : Fin k → ZMod 2) (x : Fin k → ZMod 2) => ∑ j : Fin k, a j * x j) := by
  intro a₁ a₂ h
  ext i
  have hi := congrFun h (fun j => if j = i then 1 else 0)
  simpa using hi

private lemma hadamard_weight_nonzero {k : ℕ} (hk : 1 ≤ k) (a : Fin k → ZMod 2) (ha : a ≠ 0) :
    (Finset.univ.filter fun x : Fin k → ZMod 2 => (∑ j : Fin k, a j * x j) ≠ 0).card =
      2 ^ (k - 1) := by
  have hex : ∃ j₀ : Fin k, a j₀ ≠ 0 := by
    by_contra h
    push Not at h
    apply ha
    ext j
    exact h j
  obtain ⟨j₀, hj₀⟩ := hex
  have haj₀ : a j₀ = 1 := by
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (a j₀) with h0 | h1
    · exact (hj₀ h0).elim
    · exact h1
  let flip : (Fin k → ZMod 2) → (Fin k → ZMod 2) := fun x => Function.update x j₀ (x j₀ + 1)
  have hflip_inv : ∀ x, flip (flip x) = x := by
    intro x
    ext j
    by_cases hj : j = j₀
    · subst hj
      simp only [flip, Function.update_self]
      have h2 : ∀ z : ZMod 2, z + 1 + 1 = z := by decide
      exact h2 (x j)
    · simp [flip, hj]
  have hflip_dot : ∀ x : Fin k → ZMod 2,
      (∑ j : Fin k, a j * flip x j) = (∑ j : Fin k, a j * x j) + 1 := by
    intro x
    have hdiff : (∑ j : Fin k, a j * flip x j) - (∑ j : Fin k, a j * x j) = 1 := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ j : Fin k, a j * flip x j - a j * x j = if j = j₀ then 1 else 0 := by
        intro j
        by_cases hj : j = j₀
        · subst hj
          simp [flip, haj₀]
        · simp [flip, hj]
      simp [hterm]
    calc
      ∑ j : Fin k, a j * flip x j
          = ((∑ j : Fin k, a j * flip x j) - (∑ j : Fin k, a j * x j)) +
              (∑ j : Fin k, a j * x j) := by ring
      _ = 1 + ∑ j : Fin k, a j * x j := by rw [hdiff]
      _ = (∑ j : Fin k, a j * x j) + 1 := add_comm _ _
  have hbij : (Finset.univ.filter fun x : Fin k → ZMod 2 => (∑ j : Fin k, a j * x j) ≠ 0).card =
      (Finset.univ.filter fun x : Fin k → ZMod 2 => (∑ j : Fin k, a j * x j) = 0).card := by
    refine Finset.card_bij (fun x _ => flip x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [hflip_dot]
      have h1 : ∀ z : ZMod 2, z ≠ 0 → z + 1 = 0 := by decide
      exact h1 _ hx
    · intro x₁ _ x₂ _ h
      have := congrArg flip h
      rwa [hflip_inv, hflip_inv] at this
    · intro y hy
      refine ⟨flip y, ?_, hflip_inv y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [hflip_dot, hy]
      decide
  have htot := card_filter_add_not
    (Finset.univ : Finset (Fin k → ZMod 2))
    (fun x => (∑ j : Fin k, a j * x j) ≠ 0)
  simp only [not_not, Finset.card_univ, Fintype.card_pi, Fintype.card_fin, ZMod.card,
    Finset.prod_const] at htot
  rw [← hbij] at htot
  have hpow : 2 ^ k = 2 ^ (k - 1) + 2 ^ (k - 1) := by
    have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    conv_lhs => rw [hk1, pow_succ]
    ring
  omega

private lemma hadamard_properties (k : ℕ) (hk : 1 ≤ k) :
    (hadamardCode k).card = 2 ^ k ∧
    HasMinDist (hadamardCode k) (2 ^ (k - 1)) ∧
    ∀ e : ℕ, 2 * e < 2 ^ k →
      IsListDecodable (hadamardCode k) e ((2 ^ k) ^ 2 / (2 ^ k - 2 * e) ^ 2) := by
  have hcard : (hadamardCode k).card = 2 ^ k := by
    unfold hadamardCode
    rw [Finset.card_image_of_injective _ (hadamard_eval_injective k)]
    simp [Fintype.card_pi, Fintype.card_fin, ZMod.card]
  have hmin : HasMinDist (hadamardCode k) (2 ^ (k - 1)) := by
    intro c₁ hc₁ c₂ hc₂ hne
    unfold hadamardCode at hc₁ hc₂
    rcases Finset.mem_image.mp hc₁ with ⟨a₁, _, rfl⟩
    rcases Finset.mem_image.mp hc₂ with ⟨a₂, _, rfl⟩
    have ha : a₁ - a₂ ≠ 0 := by
      intro h
      apply hne
      have : a₁ = a₂ := sub_eq_zero.mp h
      subst this
      rfl
    have heq : hammingDist (fun (x : Fin k → ZMod 2) => ∑ j : Fin k, a₁ j * x j)
        (fun (x : Fin k → ZMod 2) => ∑ j : Fin k, a₂ j * x j) =
        (Finset.univ.filter fun x : Fin k → ZMod 2 => (∑ j : Fin k, (a₁ - a₂) j * x j) ≠ 0).card := by
      unfold hammingDist
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply, sub_mul,
        Finset.sum_sub_distrib, sub_ne_zero]
    rw [heq, hadamard_weight_nonzero hk (a₁ - a₂) ha]
  refine ⟨hcard, hmin, ?_⟩
  intro e he y
  have hn : Fintype.card (Fin k → ZMod 2) = 2 ^ k := by
    simp [Fintype.card_pi, Fintype.card_fin, ZMod.card]
  have hj := johnson_bound_gen (2 ^ (k - 1)) e (hadamardCode k) y hmin (by rw [hn]; omega)
  rw [hn] at hj
  set n := 2 ^ k
  set d := 2 ^ (k - 1)
  set L := (listBall (hadamardCode k) y e).card
  have h2d : 2 * d = n := by
    dsimp only [n, d]
    have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    conv_rhs => rw [hk1, pow_succ]
    ring
  have hmul : L * (n - 2 * e) ^ 2 ≤ n ^ 2 := by
    have h2e : 2 * e ≤ n := le_of_lt he
    have hen : e ≤ n := by omega
    zify [h2e, hen] at hj h2d ⊢
    have hnd : 2 * ((n : ℤ) * (d : ℤ)) = (n : ℤ) ^ 2 := by
      calc
        2 * ((n : ℤ) * (d : ℤ)) = (n : ℤ) * (2 * (d : ℤ)) := by ring
        _ = (n : ℤ) * (n : ℤ) := by rw [h2d]
        _ = (n : ℤ) ^ 2 := by ring
    have hj2 : (L : ℤ) * (n : ℤ) ^ 2 ≤
        (n : ℤ) ^ 2 + 4 * (L : ℤ) * (e : ℤ) * ((n : ℤ) - (e : ℤ)) := by
      have h2 := mul_le_mul_of_nonneg_left hj (by norm_num : (0 : ℤ) ≤ 2)
      have hl : 2 * ((L : ℤ) * ((n : ℤ) * (d : ℤ))) = (L : ℤ) * (n : ℤ) ^ 2 := by
        calc
          2 * ((L : ℤ) * ((n : ℤ) * (d : ℤ))) = (L : ℤ) * (2 * ((n : ℤ) * (d : ℤ))) := by ring
          _ = (L : ℤ) * (n : ℤ) ^ 2 := by rw [hnd]
      have hr : 2 * ((n : ℤ) * (d : ℤ) + 2 * (L : ℤ) * (e : ℤ) * ((n : ℤ) - (e : ℤ))) =
          (n : ℤ) ^ 2 + 4 * (L : ℤ) * (e : ℤ) * ((n : ℤ) - (e : ℤ)) := by
        calc
          2 * ((n : ℤ) * (d : ℤ) + 2 * (L : ℤ) * (e : ℤ) * ((n : ℤ) - (e : ℤ)))
              = 2 * ((n : ℤ) * (d : ℤ)) + 4 * (L : ℤ) * (e : ℤ) * ((n : ℤ) - (e : ℤ)) := by ring
          _ = (n : ℤ) ^ 2 + 4 * (L : ℤ) * (e : ℤ) * ((n : ℤ) - (e : ℤ)) := by rw [hnd]
      linarith
    have hident : (L : ℤ) * ((n : ℤ) - 2 * (e : ℤ)) ^ 2 +
        4 * (L : ℤ) * (e : ℤ) * ((n : ℤ) - (e : ℤ)) = (L : ℤ) * (n : ℤ) ^ 2 := by ring
    linarith
  have hpos : 0 < (n - 2 * e) ^ 2 := by
    have : 0 < n - 2 * e := Nat.sub_pos_of_lt he
    positivity
  exact (Nat.le_div_iff_mul_le hpos).mpr hmul

end OMA.S_tcs500_1012_explicit_binary_codes_with_efficient_lis

theorem OMA.solution :
    type_of% @OMA.S_tcs500_1012_explicit_binary_codes_with_efficient_lis.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n d e C y hdist he
    have h := OMA.S_tcs500_1012_explicit_binary_codes_with_efficient_lis.johnson_bound_gen
      d e C y hdist (by simpa [Fintype.card_fin] using he)
    simpa [Fintype.card_fin] using h
  · intro n e L C hlist
    exact OMA.S_tcs500_1012_explicit_binary_codes_with_efficient_lis.capacity_converse C hlist
  · intro k hk
    exact OMA.S_tcs500_1012_explicit_binary_codes_with_efficient_lis.hadamard_properties k hk
