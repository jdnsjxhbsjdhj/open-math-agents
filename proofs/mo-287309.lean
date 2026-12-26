import OMAStatements.S_mo_287309

/-!
Source: https://mathoverflow.net/questions/287309
Credit: @Kay0k1

Exact Kac-Weisfeiler coadjoint-orbit dimension theorem for the simple Cartan-type
Witt Lie algebra W(1; 1) over ZMod p for every odd prime p:
With basis e_i indexed by i : Fin p (representing degree i - 1 in {-1, ..., p - 2})
and bracket [e_i, e_j] = ((j : ZMod p) - (i : ZMod p)) * e_{i + j - 1}
(vanishing unless 0 <= i + j - 1 < p), consider the Kirillov-Kostant-Souriau
bilinear form B_chi(x, y) = chi([x, y]) for a maximal-height linear functional
chi with chi(e_{p-1}) = c != 0 (i.e. nonzero on the highest degree e_{p-2}).
Proves:
1. B_chi is alternating (hence skew-symmetric).
2. The radical of B_chi is exactly the 1-dimensional span of e_0 (degree -1).
3. The exact rank of the corresponding matrix is p - 1, giving the exact
   Kac-Weisfeiler half-rank exponent (p - 1) / 2.
Covers W(1; 1) at maximal-height p-character; does not prove Premet's theorem
for general Cartan-type Lie algebras.
-/

open OMA.S_mo_287309

theorem OMA.solution : type_of% @OMA.S_mo_287309.main := by
  intro p hFact hp c hc kTop kBot B
  have hp_prime : p.Prime := hFact.out
  have hSkew : ∀ x y, B x y = -B y x := by
    intro x y
    change c * wittBracket p x y kTop = -(c * wittBracket p y x kTop)
    rw [← mul_neg]
    congr 1
    simp only [wittBracket, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    by_cases h : i.val + j.val = kTop.val + 1
    · have h' : j.val + i.val = kTop.val + 1 := by omega
      simp only [h, h', ↓reduceIte]; ring
    · have h' : ¬(j.val + i.val = kTop.val + 1) := by omega
      simp only [h, h', ↓reduceIte, neg_zero]
  have hRad : ∀ x, (∀ y, B x y = 0) ↔ ∀ i : Fin p, 0 < i.val → x i = 0 := by
    intro x
    constructor
    · intro h i hi
      let j : Fin p := ⟨p - i.val, by omega⟩
      let ej : Fin p → ZMod p := Pi.single j 1
      have h0 := h ej
      have hsum : wittBracket p x ej kTop =
          ((j.val : ZMod p) - (i.val : ZMod p)) * x i := by
        simp only [wittBracket]
        have hinner : ∀ a : Fin p,
            ∑ b : Fin p, (if a.val + b.val = kTop.val + 1 then
              ((b.val : ZMod p) - (a.val : ZMod p)) * x a * ej b else 0) =
            if a.val + j.val = kTop.val + 1 then
              ((j.val : ZMod p) - (a.val : ZMod p)) * x a else 0 := by
          intro a
          rw [Finset.sum_eq_single j]
          · simp [ej]
          · intro b _ hb; simp [ej, Pi.single_eq_of_ne hb]
          · intro hmem; exact absurd (Finset.mem_univ j) hmem
        simp_rw [hinner]
        rw [Finset.sum_eq_single i]
        · have hij : i.val + j.val = kTop.val + 1 := by dsimp [j, kTop]; omega
          simp [hij]
        · intro a _ ha
          have hne : a.val + j.val ≠ kTop.val + 1 := by
            intro heq; apply ha; apply Fin.ext; dsimp [j, kTop] at heq; omega
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ i) hmem
      change c * wittBracket p x ej kTop = 0 at h0
      rw [hsum] at h0
      have hcoeff_ne : ((j.val : ZMod p) - (i.val : ZMod p)) ≠ 0 := by
        have heq : (j.val : ZMod p) - (i.val : ZMod p) = -((2 * i.val : ℕ) : ZMod p) := by
          have hjcast : (j.val : ZMod p) = -(i.val : ZMod p) := by
            have : i.val + j.val = p := by dsimp [j]; omega
            have hcast : ((i.val + j.val : ℕ) : ZMod p) = 0 := by rw [this]; exact ZMod.natCast_self p
            push_cast at hcast
            linear_combination hcast
          rw [hjcast]; push_cast; ring
        rw [heq, neg_ne_zero]
        intro hz
        have hdvd : p ∣ 2 * i.val := (ZMod.natCast_eq_zero_iff (2 * i.val) p).mp hz
        rcases hp_prime.dvd_mul.mp hdvd with h2 | hi_dvd
        · have := Nat.le_of_dvd (by norm_num) h2; omega
        · have := Nat.le_of_dvd hi hi_dvd; omega
      have h1 := (mul_eq_zero.mp h0).resolve_left hc
      exact (mul_eq_zero.mp h1).resolve_left hcoeff_ne
    · intro hx y
      change c * wittBracket p x y kTop = 0
      suffices h : wittBracket p x y kTop = 0 by rw [h, mul_zero]
      simp only [wittBracket]
      apply Finset.sum_eq_zero; intro i _
      apply Finset.sum_eq_zero; intro j _
      split_ifs with hij
      · have hi_pos : 0 < i.val := by dsimp [kTop] at hij; omega
        rw [hx i hi_pos]; ring
      · rfl
  have hKerEq : LinearMap.ker B = Submodule.span (ZMod p) {Pi.single kBot (1 : ZMod p)} := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    have hiff : B x = 0 ↔ ∀ y, B x y = 0 := ⟨fun h y => by simp [h], fun h => LinearMap.ext h⟩
    rw [hiff, hRad]
    constructor
    · intro hx
      refine ⟨x kBot, ?_⟩
      funext i
      by_cases hi : i = kBot
      · subst hi; simp
      · have hpos : 0 < i.val := by
          have : i.val ≠ 0 := fun h => hi (Fin.ext h)
          omega
        simp [Pi.single_eq_of_ne hi, hx i hpos]
    · rintro ⟨r, rfl⟩ i hi
      have hne : i ≠ kBot := fun h => by subst h; simp [kBot] at hi
      simp [Pi.single_eq_of_ne hne]
  have hKerDim : Module.finrank (ZMod p) (LinearMap.ker B) = 1 := by
    rw [hKerEq]
    have hne : (Pi.single kBot (1 : ZMod p) : Fin p → ZMod p) ≠ 0 := by
      intro h
      have := congr_fun h kBot
      simp at this
    exact finrank_span_singleton hne
  have hRank : Module.finrank (ZMod p) (LinearMap.range B) = p - 1 := by
    have hsum := LinearMap.finrank_range_add_finrank_ker B
    have hdom : Module.finrank (ZMod p) (Fin p → ZMod p) = p := Module.finrank_fin_fun (ZMod p)
    omega
  have hEven : 2 ∣ Module.finrank (ZMod p) (LinearMap.range B) := by
    rw [hRank]
    have hodd : p % 2 = 1 := hp_prime.eq_two_or_odd.resolve_left (by omega)
    omega
  have hHalf : Module.finrank (ZMod p) (LinearMap.range B) / 2 = (p - 1) / 2 := by
    rw [hRank]
  exact ⟨hSkew, hRad, hKerDim, hRank, hEven, hHalf⟩
