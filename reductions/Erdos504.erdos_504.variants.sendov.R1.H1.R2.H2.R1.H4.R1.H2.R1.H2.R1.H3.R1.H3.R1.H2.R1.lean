import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib

/-!
Two opposite pairs in center position and one empty class: tick reflection reduces the nine
ordered pairs of distinct center positions to four canonical cases.

Put K = 2n - 1. The empty class has sign true and cells a < c < e < n - 1.
The three center positions are (a, c), (a, e - 1), and (c - 1, e - 1).

Reflecting ticks across slot 0 via t -> 2K + 1 - (t mod 2K) reverses directions mod 2K,
reverses triangle turn orientation between [2, K] and [K, 2K - 2], maps each cell q to
n - 2 - q while keeping the sign s at tick 0, maps the empty class (true, a, c, e) to
(true, n - 2 - e, n - 2 - c, n - 2 - a), and maps an opposite pair at (i, j) to an opposite
pair at (n - 3 - j, n - 3 - i). Thus (a, e - 1) and (c - 1, e - 1) reduce to (a', c') and
(a', e' - 1), and the case c + 1 = e of (a, c) and (c - 1, e - 1) reduces to a' + 1 = c',
where (c' - 1, e' - 1) = (a', e' - 1).

* H1: c = a + 1 and e = a + 3, pairs (a, a + 1) and (a, a + 2).
* H2: c = a + 1 and a + 3 < e, pairs (a, a + 1) and (a, e - 1).
* H3: a + 1 < c and c + 1 < e, pairs (a, c) and (a, e - 1).
* H4: a + 1 < c and c + 1 < e, pairs (a, c) and (c - 1, e - 1).
-/

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ {n N : ℕ}, 10 ≤ n → ∀ (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool),
    let K := 2 * n - 1
    let W (p : Fin N) (s : Bool) (u v k : ℕ) : Prop := b p 0 = s ∧ ∀ m ≤ n - 1,
      b p (2 * m + 1) = (s ^^ (decide (u < m) ^^ (decide (v < m) ^^ decide (k < m))))
    (∀ x y, x ≠ y → d x y < 2 * K) →
    (∀ x y, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x) →
    (∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * K - p
      let u := turn (d x y) (d y z)
      let v := turn (d y z) (d z x)
      let w := turn (d z x) (d x y)
      (2 ≤ u ∧ u ≤ K ∧ 2 ≤ v ∧ v ≤ K ∧ 2 ≤ w ∧ w ≤ K) ∨
      (K ≤ u ∧ u + 2 ≤ 2 * K ∧ K ≤ v ∧ v + 2 ≤ 2 * K ∧ K ≤ w ∧ w + 2 ≤ 2 * K)) →
    (∀ x t, b x (t + K) = !(b x t)) →
    (∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2)) →
    (∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) →
    (∀ x, ((Finset.range K).filter (fun t => b x t ≠ b x (t + 1))).card = 3) →
    ∀ a, a + 3 < n - 1 → (∀ x, ¬ W x true a (a + 1) (a + 3)) →
    (∀ s u v k, u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      ({u, v} : Finset ℕ) ⊆ {a, a + 1, a + 2, a + 3} →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {a, a + 1, a + 3}) → ∃ x, W x s u v k) →
    ∀ x y x' y', (b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (a < m) ^^ decide (a + 1 < m)) ∧
        b y (2 * m + 2) = !(decide (a < m) ^^ decide (a + 1 < m))) →
      ¬ (b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ m ≤ n - 2, b x' (2 * m + 2) = (decide (a < m) ^^ decide (a + 2 < m)) ∧
        b y' (2 * m + 2) = !(decide (a < m) ^^ decide (a + 2 < m)))

def H2 : Prop :=
  ∀ {n N : ℕ}, 10 ≤ n → ∀ (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool),
    let K := 2 * n - 1
    let W (p : Fin N) (s : Bool) (u v k : ℕ) : Prop := b p 0 = s ∧ ∀ m ≤ n - 1,
      b p (2 * m + 1) = (s ^^ (decide (u < m) ^^ (decide (v < m) ^^ decide (k < m))))
    (∀ x y, x ≠ y → d x y < 2 * K) →
    (∀ x y, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x) →
    (∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * K - p
      let u := turn (d x y) (d y z)
      let v := turn (d y z) (d z x)
      let w := turn (d z x) (d x y)
      (2 ≤ u ∧ u ≤ K ∧ 2 ≤ v ∧ v ≤ K ∧ 2 ≤ w ∧ w ≤ K) ∨
      (K ≤ u ∧ u + 2 ≤ 2 * K ∧ K ≤ v ∧ v + 2 ≤ 2 * K ∧ K ≤ w ∧ w + 2 ≤ 2 * K)) →
    (∀ x t, b x (t + K) = !(b x t)) →
    (∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2)) →
    (∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) →
    (∀ x, ((Finset.range K).filter (fun t => b x t ≠ b x (t + 1))).card = 3) →
    let near (i j u v : ℕ) := ({u, v} : Finset ℕ) ⊆ {i, i + 1, j, j + 1}
    ∀ a e, a + 3 < e → e < n - 1 → (∀ x, ¬ W x true a (a + 1) e) →
    (∀ s u v k, u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (near a (a + 1) u v ∨ near a (e - 1) u v) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {a, a + 1, e}) → ∃ x, W x s u v k) →
    ∀ x y x' y', (b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (a < m) ^^ decide (a + 1 < m)) ∧
        b y (2 * m + 2) = !(decide (a < m) ^^ decide (a + 1 < m))) →
      ¬ (b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ m ≤ n - 2, b x' (2 * m + 2) = (decide (a < m) ^^ decide (e - 1 < m)) ∧
        b y' (2 * m + 2) = !(decide (a < m) ^^ decide (e - 1 < m)))

def H3 : Prop :=
  ∀ {n N : ℕ}, 10 ≤ n → ∀ (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool),
    let K := 2 * n - 1
    let W (p : Fin N) (s : Bool) (u v k : ℕ) : Prop := b p 0 = s ∧ ∀ m ≤ n - 1,
      b p (2 * m + 1) = (s ^^ (decide (u < m) ^^ (decide (v < m) ^^ decide (k < m))))
    (∀ x y, x ≠ y → d x y < 2 * K) →
    (∀ x y, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x) →
    (∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * K - p
      let u := turn (d x y) (d y z)
      let v := turn (d y z) (d z x)
      let w := turn (d z x) (d x y)
      (2 ≤ u ∧ u ≤ K ∧ 2 ≤ v ∧ v ≤ K ∧ 2 ≤ w ∧ w ≤ K) ∨
      (K ≤ u ∧ u + 2 ≤ 2 * K ∧ K ≤ v ∧ v + 2 ≤ 2 * K ∧ K ≤ w ∧ w + 2 ≤ 2 * K)) →
    (∀ x t, b x (t + K) = !(b x t)) →
    (∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2)) →
    (∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) →
    (∀ x, ((Finset.range K).filter (fun t => b x t ≠ b x (t + 1))).card = 3) →
    let near (i j u v : ℕ) := ({u, v} : Finset ℕ) ⊆ {i, i + 1, j, j + 1}
    ∀ a c e, a + 1 < c → c + 1 < e → e < n - 1 → (∀ x, ¬ W x true a c e) →
    (∀ s u v k, u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (near a c u v ∨ near a (e - 1) u v) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {a, c, e}) → ∃ x, W x s u v k) →
    ∀ x y x' y', (b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (a < m) ^^ decide (c < m)) ∧
        b y (2 * m + 2) = !(decide (a < m) ^^ decide (c < m))) →
      ¬ (b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ m ≤ n - 2, b x' (2 * m + 2) = (decide (a < m) ^^ decide (e - 1 < m)) ∧
        b y' (2 * m + 2) = !(decide (a < m) ^^ decide (e - 1 < m)))

def H4 : Prop :=
  ∀ {n N : ℕ}, 10 ≤ n → ∀ (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool),
    let K := 2 * n - 1
    let W (p : Fin N) (s : Bool) (u v k : ℕ) : Prop := b p 0 = s ∧ ∀ m ≤ n - 1,
      b p (2 * m + 1) = (s ^^ (decide (u < m) ^^ (decide (v < m) ^^ decide (k < m))))
    (∀ x y, x ≠ y → d x y < 2 * K) →
    (∀ x y, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x) →
    (∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * K - p
      let u := turn (d x y) (d y z)
      let v := turn (d y z) (d z x)
      let w := turn (d z x) (d x y)
      (2 ≤ u ∧ u ≤ K ∧ 2 ≤ v ∧ v ≤ K ∧ 2 ≤ w ∧ w ≤ K) ∨
      (K ≤ u ∧ u + 2 ≤ 2 * K ∧ K ≤ v ∧ v + 2 ≤ 2 * K ∧ K ≤ w ∧ w + 2 ≤ 2 * K)) →
    (∀ x t, b x (t + K) = !(b x t)) →
    (∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2)) →
    (∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) →
    (∀ x, ((Finset.range K).filter (fun t => b x t ≠ b x (t + 1))).card = 3) →
    let near (i j u v : ℕ) := ({u, v} : Finset ℕ) ⊆ {i, i + 1, j, j + 1}
    ∀ a c e, a + 1 < c → c + 1 < e → e < n - 1 → (∀ x, ¬ W x true a c e) →
    (∀ s u v k, u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (near a c u v ∨ near (c - 1) (e - 1) u v) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {a, c, e}) → ∃ x, W x s u v k) →
    ∀ x y x' y', (b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (a < m) ^^ decide (c < m)) ∧
        b y (2 * m + 2) = !(decide (a < m) ^^ decide (c < m))) →
      ¬ (b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ m ≤ n - 2, b x' (2 * m + 2) = (decide (c - 1 < m) ^^ decide (e - 1 < m)) ∧
        b y' (2 * m + 2) = !(decide (c - 1 < m) ^^ decide (e - 1 < m)))

lemma per2 {K : ℕ} {f : ℕ → Bool} (anti : ∀ t, f (t + K) = !(f t)) (t : ℕ) :
    f (t + 2 * K) = f t := by
  rw [show t + 2 * K = t + K + K by ring, anti, anti, Bool.not_not]

lemma per_mul {K : ℕ} {f : ℕ → Bool} (anti : ∀ t, f (t + K) = !(f t)) (t m : ℕ) :
    f (t + 2 * K * m) = f t := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show t + 2 * K * (m + 1) = (t + 2 * K * m) + 2 * K by ring, per2 anti, ih]

lemma refl_eval {K : ℕ} (hK : 1 ≤ K) {f : ℕ → Bool} (anti : ∀ t, f (t + K) = !(f t))
    (t m : ℕ) (hm : t ≤ 2 * K * m + 1) :
    f (2 * K + 1 - t % (2 * K)) = f (2 * K * m + 1 - t) := by
  have h2K : 0 < 2 * K := by omega
  have hdiv := Nat.div_add_mod t (2 * K)
  have hlt := Nat.mod_lt t h2K
  generalize t / (2 * K) = q at hdiv
  generalize t % (2 * K) = r at hdiv hlt
  rcases Nat.lt_or_ge q m with hqm | hqm
  · obtain ⟨g, rfl⟩ : ∃ g, m = q + 1 + g := ⟨m - q - 1, by omega⟩
    have e : 2 * K * (q + 1 + g) + 1 - t = (2 * K + 1 - r) + 2 * K * g := by
      have : 2 * K * (q + 1 + g) = 2 * K * q + 2 * K + 2 * K * g := by ring
      omega
    rw [e, per_mul anti]
  · have hq : q = m := by nlinarith
    subst hq
    have hr : r = 0 ∨ r = 1 := by omega
    rcases hr with rfl | rfl
    · have e : 2 * K * q + 1 - t = 1 := by omega
      rw [e, show 2 * K + 1 - 0 = 1 + 2 * K by omega, per2 anti]
    · have e : 2 * K * q + 1 - t = 0 := by omega
      rw [e, show 2 * K + 1 - 1 = 0 + 2 * K by omega, per2 anti]

lemma refl_anti {K : ℕ} (hK : 1 ≤ K) {f : ℕ → Bool} (anti : ∀ t, f (t + K) = !(f t)) (t : ℕ) :
    f (2 * K + 1 - (t + K) % (2 * K)) = !(f (2 * K + 1 - t % (2 * K))) := by
  have h2K : 0 < 2 * K := by omega
  have hdiv := Nat.div_add_mod t (2 * K)
  have hlt := Nat.mod_lt t h2K
  generalize t % (2 * K) = r at hdiv hlt
  by_cases hr : r < K
  · have hm : (t + K) % (2 * K) = r + K := by
      rw [← hdiv, show 2 * K * (t / (2 * K)) + r + K = (r + K) + 2 * K * (t / (2 * K)) by ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [hm, show 2 * K + 1 - r = (2 * K + 1 - (r + K)) + K by omega, anti, Bool.not_not]
  · have hmul : 2 * K * (t / (2 * K) + 1) = 2 * K * (t / (2 * K)) + 2 * K := by ring
    have hm : (t + K) % (2 * K) = r - K := by
      rw [← hdiv, show 2 * K * (t / (2 * K)) + r + K = (r - K) + 2 * K * (t / (2 * K) + 1) by omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [hm, show 2 * K + 1 - (r - K) = (2 * K + 1 - r) + K by omega, anti]

lemma refl_isl {K : ℕ} (hK : 1 ≤ K) {f : ℕ → Bool} (anti : ∀ t, f (t + K) = !(f t))
    (isl : ∀ t, f t ≠ f (t + 1) → f (t + 1) = f (t + 2)) (t : ℕ)
    (h : f (2 * K + 1 - t % (2 * K)) ≠ f (2 * K + 1 - (t + 1) % (2 * K))) :
    f (2 * K + 1 - (t + 1) % (2 * K)) = f (2 * K + 1 - (t + 2) % (2 * K)) := by
  have m1 : t ≤ 2 * K * (t + 2) + 1 := by nlinarith
  have m2 : t + 1 ≤ 2 * K * (t + 2) + 1 := by nlinarith
  have m3 : t + 2 ≤ 2 * K * (t + 2) + 1 := by nlinarith
  rw [refl_eval hK anti t (t + 2) m1, refl_eval hK anti (t + 1) (t + 2) m2] at h
  rw [refl_eval hK anti (t + 1) (t + 2) m2, refl_eval hK anti (t + 2) (t + 2) m3]
  set u := 2 * K * (t + 2) + 1 - (t + 2)
  have e1 : 2 * K * (t + 2) + 1 - (t + 1) = u + 1 := by omega
  have e2 : 2 * K * (t + 2) + 1 - t = u + 2 := by omega
  rw [e2, e1] at h
  rw [e1]
  by_contra hne
  exact h (isl u (Ne.symm hne)).symm

lemma refl_gr {K : ℕ} (hK : 1 ≤ K) {f : ℕ → Bool} (anti : ∀ t, f (t + K) = !(f t))
    (gr : ((Finset.range K).filter (fun t => f t ≠ f (t + 1))).card = 3) :
    ((Finset.range K).filter (fun t =>
      f (2 * K + 1 - t % (2 * K)) ≠ f (2 * K + 1 - (t + 1) % (2 * K)))).card = 3 := by
  let g : ℕ → ℕ := fun t => if t = 0 then 0 else K - t
  let S₁ := (Finset.range K).filter (fun t =>
    f (2 * K + 1 - t % (2 * K)) ≠ f (2 * K + 1 - (t + 1) % (2 * K)))
  let S₂ := (Finset.range K).filter (fun t => f t ≠ f (t + 1))
  have ginv : ∀ t < K, g (g t) = t := by
    intro t ht; dsimp only [g]; split_ifs <;> omega
  have giff : ∀ t < K, (f (2 * K + 1 - t % (2 * K)) ≠ f (2 * K + 1 - (t + 1) % (2 * K))) ↔
      f (g t) ≠ f (g t + 1) := by
    intro t ht
    rw [refl_eval hK anti t 1 (by omega), refl_eval hK anti (t + 1) 1 (by omega)]
    dsimp only [g]
    split_ifs with h0
    · subst h0
      rw [show 2 * K * 1 + 1 - 0 = 1 + 2 * K by omega,
        show 2 * K * 1 + 1 - (0 + 1) = 0 + 2 * K by omega, per2 anti, per2 anti]
      exact ne_comm
    · rw [show 2 * K * 1 + 1 - t = (K - t + 1) + K by omega,
        show 2 * K * 1 + 1 - (t + 1) = (K - t) + K by omega, anti, anti]
      cases f (K - t + 1) <;> cases f (K - t) <;> simp
  have hinj : Set.InjOn g ↑S₁ := by
    intro a ha b hb hab
    have ha' := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have hb' := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    have := congrArg g hab
    rwa [ginv a ha', ginv b hb'] at this
  have heq : S₁.image g = S₂ := by
    apply Finset.Subset.antisymm
    · intro s hs
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
      have ht' := Finset.mem_range.mp ht1
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp only [g]; split_ifs <;> omega), ?_⟩
      exact (giff t ht').mp ht2
    · intro s hs
      obtain ⟨hs1, hs2⟩ := Finset.mem_filter.mp hs
      have hs' := Finset.mem_range.mp hs1
      have hgs : g s < K := by dsimp only [g]; split_ifs <;> omega
      refine Finset.mem_image.mpr ⟨g s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hgs, ?_⟩, ginv s hs'⟩
      rw [giff (g s) hgs, ginv s hs']
      exact hs2
  change S₁.card = 3
  rw [← gr]
  change S₁.card = S₂.card
  rw [← heq, Finset.card_image_of_injOn hinj]

lemma refl_turn {K p q : ℕ} (hp : p < 2 * K) (hq : q < 2 * K) :
    let turn (a b : ℕ) := if a ≤ b then b - a else b + 2 * K - a
    let p' := if p = 0 then 0 else 2 * K - p
    let q' := if q = 0 then 0 else 2 * K - q
    let u := turn p q
    let u' := turn p' q'
    ((2 ≤ u ∧ u ≤ K) → (K ≤ u' ∧ u' + 2 ≤ 2 * K)) ∧
    ((K ≤ u ∧ u + 2 ≤ 2 * K) → (2 ≤ u' ∧ u' ≤ K)) := by
  dsimp only
  split_ifs <;> constructor <;> intro h <;> omega

lemma not_xor3 (s a b c : Bool) : (!(s ^^ (a ^^ (b ^^ c)))) = (s ^^ ((!c) ^^ ((!b) ^^ (!a)))) := by
  cases s <;> cases a <;> cases b <;> cases c <;> rfl

lemma xor3_rot (s a b c : Bool) : (s ^^ (a ^^ (b ^^ c))) = (s ^^ (b ^^ (c ^^ a))) := by
  cases s <;> cases a <;> cases b <;> cases c <;> rfl

lemma not_xor2 (a b : Bool) : (a ^^ b) = ((!b) ^^ (!a)) := by
  cases a <;> cases b <;> rfl

lemma refl_W {n : ℕ} (hn : 10 ≤ n) {f : ℕ → Bool} (anti : ∀ t, f (t + (2 * n - 1)) = !(f t))
    {s : Bool} {u v k : ℕ} (_hu : u < n - 1) (hv : v < n - 1) (_hk : k < n - 1)
    (hw : f 0 = s ∧ ∀ m ≤ n - 1,
      f (2 * m + 1) = (s ^^ (decide (u < m) ^^ (decide (v < m) ^^ decide (k < m))))) :
    let K := 2 * n - 1
    f (2 * K + 1 - 0 % (2 * K)) = s ∧ ∀ m ≤ n - 1,
      f (2 * K + 1 - (2 * m + 1) % (2 * K)) =
        (s ^^ (decide (n - 2 - k < m) ^^ (decide (n - 2 - v < m) ^^ decide (n - 2 - u < m)))) := by
  dsimp only
  have hK : 1 ≤ 2 * n - 1 := by omega
  refine ⟨?_, fun m hm => ?_⟩
  · rw [refl_eval hK anti 0 1 (by omega), show 2 * (2 * n - 1) * 1 + 1 - 0 = 1 + 2 * (2 * n - 1) by omega,
      per2 anti]
    have h0 := hw.2 0 (by omega)
    simpa using h0
  · rcases m with _ | m
    · rw [refl_eval hK anti 1 1 (by omega), show 2 * (2 * n - 1) * 1 + 1 - 1 = 0 + 2 * (2 * n - 1) by omega,
        per2 anti, hw.1]
      simp
    · rw [refl_eval hK anti (2 * (m + 1) + 1) 1 (by omega),
        show 2 * (2 * n - 1) * 1 + 1 - (2 * (m + 1) + 1) = (2 * (n - 1 - (m + 1)) + 1) + (2 * n - 1) by omega,
        anti, hw.2 (n - 1 - (m + 1)) (by omega), not_xor3]
      have d1 : (!decide (k < n - 1 - (m + 1))) = decide (n - 2 - k < m + 1) := by
        rw [← decide_not]; exact decide_eq_decide.mpr (by omega)
      have d2 : (!decide (v < n - 1 - (m + 1))) = decide (n - 2 - v < m + 1) := by
        rw [← decide_not]; exact decide_eq_decide.mpr (by omega)
      have d3 : (!decide (u < n - 1 - (m + 1))) = decide (n - 2 - u < m + 1) := by
        rw [← decide_not]; exact decide_eq_decide.mpr (by omega)
      rw [d1, d2, d3]

lemma refl_pair {n : ℕ} (hn : 10 ≤ n) {fx fy : ℕ → Bool}
    (ax : ∀ t, fx (t + (2 * n - 1)) = !(fx t)) (ay : ∀ t, fy (t + (2 * n - 1)) = !(fy t))
    {i j : ℕ} (hij : i < j) (hj : j < n - 2)
    (hxy : fx 0 = true ∧ fx 1 = false ∧ fy 0 = false ∧ fy 1 = true ∧
      ∀ m ≤ n - 2, fx (2 * m + 2) = (decide (i < m) ^^ decide (j < m)) ∧
        fy (2 * m + 2) = !(decide (i < m) ^^ decide (j < m))) :
    let K := 2 * n - 1
    fy (2 * K + 1 - 0 % (2 * K)) = true ∧ fy (2 * K + 1 - 1 % (2 * K)) = false ∧
    fx (2 * K + 1 - 0 % (2 * K)) = false ∧ fx (2 * K + 1 - 1 % (2 * K)) = true ∧
      ∀ m ≤ n - 2, fy (2 * K + 1 - (2 * m + 2) % (2 * K)) =
          (decide (n - 3 - j < m) ^^ decide (n - 3 - i < m)) ∧
        fx (2 * K + 1 - (2 * m + 2) % (2 * K)) =
          !(decide (n - 3 - j < m) ^^ decide (n - 3 - i < m)) := by
  dsimp only
  have hK : 1 ≤ 2 * n - 1 := by omega
  obtain ⟨x0, x1, y0, y1, hw⟩ := hxy
  refine ⟨?_, ?_, ?_, ?_, fun m hm => ⟨?_, ?_⟩⟩
  · rw [refl_eval hK ay 0 1 (by omega), show 2 * (2 * n - 1) * 1 + 1 - 0 = 1 + 2 * (2 * n - 1) by omega,
      per2 ay, y1]
  · rw [refl_eval hK ay 1 1 (by omega), show 2 * (2 * n - 1) * 1 + 1 - 1 = 0 + 2 * (2 * n - 1) by omega,
      per2 ay, y0]
  · rw [refl_eval hK ax 0 1 (by omega), show 2 * (2 * n - 1) * 1 + 1 - 0 = 1 + 2 * (2 * n - 1) by omega,
      per2 ax, x1]
  · rw [refl_eval hK ax 1 1 (by omega), show 2 * (2 * n - 1) * 1 + 1 - 1 = 0 + 2 * (2 * n - 1) by omega,
      per2 ax, x0]
  · rw [refl_eval hK ay (2 * m + 2) 1 (by omega),
      show 2 * (2 * n - 1) * 1 + 1 - (2 * m + 2) = (2 * (n - 2 - m) + 2) + (2 * n - 1) by omega,
      ay, (hw (n - 2 - m) (by omega)).2, Bool.not_not, not_xor2]
    have d1 : (!decide (j < n - 2 - m)) = decide (n - 3 - j < m) := by
      rw [← decide_not]; exact decide_eq_decide.mpr (by omega)
    have d2 : (!decide (i < n - 2 - m)) = decide (n - 3 - i < m) := by
      rw [← decide_not]; exact decide_eq_decide.mpr (by omega)
    rw [d1, d2]
  · rw [refl_eval hK ax (2 * m + 2) 1 (by omega),
      show 2 * (2 * n - 1) * 1 + 1 - (2 * m + 2) = (2 * (n - 2 - m) + 2) + (2 * n - 1) by omega,
      ax, (hw (n - 2 - m) (by omega)).1, not_xor2]
    have d1 : (!decide (j < n - 2 - m)) = decide (n - 3 - j < m) := by
      rw [← decide_not]; exact decide_eq_decide.mpr (by omega)
    have d2 : (!decide (i < n - 2 - m)) = decide (n - 3 - i < m) := by
      rw [← decide_not]; exact decide_eq_decide.mpr (by omega)
    rw [d1, d2]

lemma set3_refl {n u v k a c e : ℕ} (h1 : u < v) (h2 : v < n - 1) (h3 : k < n - 1)
    (h4 : k ≠ u) (h5 : k ≠ v) (ha : a < c) (hc : c < e) (he : e < n - 1)
    (heq : ({n - 2 - v, n - 2 - u, n - 2 - k} : Finset ℕ) = {a, c, e}) :
    ({u, v, k} : Finset ℕ) = {n - 2 - e, n - 2 - c, n - 2 - a} := by
  have mem : ∀ z ∈ ({n - 2 - v, n - 2 - u, n - 2 - k} : Finset ℕ), z = a ∨ z = c ∨ z = e := by
    intro z hz; rw [heq] at hz; simpa using hz
  have m1 := mem (n - 2 - v) (by simp)
  have m2 := mem (n - 2 - u) (by simp)
  have m3 := mem (n - 2 - k) (by simp)
  have hord : (n - 2 - v = a ∧ n - 2 - u = c ∧ n - 2 - k = e) ∨
      (n - 2 - v = a ∧ n - 2 - u = e ∧ n - 2 - k = c) ∨
      (n - 2 - v = c ∧ n - 2 - u = e ∧ n - 2 - k = a) := by
    rcases m1 with m1 | m1 | m1 <;> rcases m2 with m2 | m2 | m2 <;>
      rcases m3 with m3 | m3 | m3 <;> first | (exfalso; omega) | simp_all
  rcases hord with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ <;>
    (ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; omega)

lemma near_refl {n i j u v : ℕ} (_h1 : u < v) (_h2 : v < n - 1) (hij : i < j) (hj : j < n - 2)
    (hn : ({u, v} : Finset ℕ) ⊆ {n - 3 - j, n - 3 - j + 1, n - 3 - i, n - 3 - i + 1}) :
    ({n - 2 - v, n - 2 - u} : Finset ℕ) ⊆ {i, i + 1, j, j + 1} := by
  have hu := hn (show u ∈ ({u, v} : Finset ℕ) by simp)
  have hv := hn (show v ∈ ({u, v} : Finset ℕ) by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  intro z hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
  rcases hz with rfl | rfl <;> omega

lemma left_pair (h1 : H1) (h2 : H2) (h3 : H3) {n N : ℕ} (hn : 10 ≤ n)
    (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
    (bd : ∀ x y, x ≠ y → d x y < 2 * (2 * n - 1))
    (rev : ∀ x y, x ≠ y → d y x + (2 * n - 1) = d x y ∨ d x y + (2 * n - 1) = d y x)
    (tri : ∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * (2 * n - 1) - p
      let u := turn (d x y) (d y z)
      let v := turn (d y z) (d z x)
      let w := turn (d z x) (d x y)
      (2 ≤ u ∧ u ≤ (2 * n - 1) ∧ 2 ≤ v ∧ v ≤ (2 * n - 1) ∧ 2 ≤ w ∧ w ≤ (2 * n - 1)) ∨
      ((2 * n - 1) ≤ u ∧ u + 2 ≤ 2 * (2 * n - 1) ∧ (2 * n - 1) ≤ v ∧ v + 2 ≤ 2 * (2 * n - 1) ∧
        (2 * n - 1) ≤ w ∧ w + 2 ≤ 2 * (2 * n - 1)))
    (anti : ∀ x t, b x (t + (2 * n - 1)) = !(b x t))
    (isl : ∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2))
    (fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true)
    (gr : ∀ x, ((Finset.range (2 * n - 1)).filter (fun t => b x t ≠ b x (t + 1))).card = 3)
    (a c e : ℕ) (hac : a < c) (hce : c + 1 < e) (he : e < n - 1)
    (hem : ∀ x, ¬ (b x 0 = true ∧ ∀ m ≤ n - 1,
      b x (2 * m + 1) = (true ^^ (decide (a < m) ^^ (decide (c < m) ^^ decide (e < m))))))
    (full : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (({u, v} : Finset ℕ) ⊆ {a, a + 1, c, c + 1} ∨
        ({u, v} : Finset ℕ) ⊆ {a, a + 1, e - 1, e - 1 + 1}) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {a, c, e}) →
      ∃ x, b x 0 = s ∧ ∀ m ≤ n - 1,
        b x (2 * m + 1) = (s ^^ (decide (u < m) ^^ (decide (v < m) ^^ decide (k < m)))))
    (x y x' y' : Fin N)
    (hxy : b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (a < m) ^^ decide (c < m)) ∧
        b y (2 * m + 2) = !(decide (a < m) ^^ decide (c < m)))
    (hxy' : b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ m ≤ n - 2, b x' (2 * m + 2) = (decide (a < m) ^^ decide (e - 1 < m)) ∧
        b y' (2 * m + 2) = !(decide (a < m) ^^ decide (e - 1 < m))) : False := by
  rcases Nat.eq_or_lt_of_le (show a + 1 ≤ c by omega) with rfl | hac'
  · rcases Nat.eq_or_lt_of_le (show a + 3 ≤ e by omega) with rfl | hae
    · refine h1 hn d b bd rev tri anti isl fit gr a he hem ?_ x y x' y' hxy ?_
      · intro s u v k g1 g2 g3 g4 g5 g6 g7
        refine full s u v k g1 g2 g3 g4 g5 (Or.inr ?_) g7
        intro z hz
        have hmem := g6 hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
        omega
      · simpa [show a + 3 - 1 = a + 2 by omega] using hxy'
    · exact h2 hn d b bd rev tri anti isl fit gr a e hae he hem full x y x' y' hxy hxy'
  · exact h3 hn d b bd rev tri anti isl fit gr a c e hac' hce he hem full x y x' y' hxy hxy'

lemma reflect_cfg {n N : ℕ} (hn : 10 ≤ n)
    (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
    (bd : ∀ x y, x ≠ y → d x y < 2 * (2 * n - 1))
    (rev : ∀ x y, x ≠ y → d y x + (2 * n - 1) = d x y ∨ d x y + (2 * n - 1) = d y x)
    (tri : ∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * (2 * n - 1) - p
      let u := turn (d x y) (d y z)
      let v := turn (d y z) (d z x)
      let w := turn (d z x) (d x y)
      (2 ≤ u ∧ u ≤ (2 * n - 1) ∧ 2 ≤ v ∧ v ≤ (2 * n - 1) ∧ 2 ≤ w ∧ w ≤ (2 * n - 1)) ∨
      ((2 * n - 1) ≤ u ∧ u + 2 ≤ 2 * (2 * n - 1) ∧ (2 * n - 1) ≤ v ∧ v + 2 ≤ 2 * (2 * n - 1) ∧
        (2 * n - 1) ≤ w ∧ w + 2 ≤ 2 * (2 * n - 1)))
    (anti : ∀ x t, b x (t + (2 * n - 1)) = !(b x t))
    (isl : ∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2))
    (fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true)
    (gr : ∀ x, ((Finset.range (2 * n - 1)).filter (fun t => b x t ≠ b x (t + 1))).card = 3) :
    let K := 2 * n - 1
    let d' (x y : Fin N) := if d x y = 0 then 0 else 2 * K - d x y
    let b' (x : Fin N) (t : ℕ) := b x (2 * K + 1 - t % (2 * K))
    (∀ x y, x ≠ y → d' x y < 2 * K) ∧
    (∀ x y, x ≠ y → d' y x + K = d' x y ∨ d' x y + K = d' y x) ∧
    (∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * K - p
      let u := turn (d' x y) (d' y z)
      let v := turn (d' y z) (d' z x)
      let w := turn (d' z x) (d' x y)
      (2 ≤ u ∧ u ≤ K ∧ 2 ≤ v ∧ v ≤ K ∧ 2 ≤ w ∧ w ≤ K) ∨
      (K ≤ u ∧ u + 2 ≤ 2 * K ∧ K ≤ v ∧ v + 2 ≤ 2 * K ∧ K ≤ w ∧ w + 2 ≤ 2 * K)) ∧
    (∀ x t, b' x (t + K) = !(b' x t)) ∧
    (∀ x t, b' x t ≠ b' x (t + 1) → b' x (t + 1) = b' x (t + 2)) ∧
    (∀ x y, x ≠ y → b' x (d' x y) = true ∧ b' x (d' x y + 1) = true) ∧
    (∀ x, ((Finset.range K).filter (fun t => b' x t ≠ b' x (t + 1))).card = 3) := by
  dsimp only
  have hK : 1 ≤ 2 * n - 1 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y h
    have := bd x y h
    split_ifs <;> omega
  · intro x y h
    have a1 := bd x y h
    have a2 := bd y x h.symm
    have r := rev x y h
    split_ifs <;> omega
  · intro x y z h1 h2 h3
    have t := tri x y z h1 h2 h3
    have r1 := refl_turn (bd x y h1) (bd y z h2)
    have r2 := refl_turn (bd y z h2) (bd z x h3.symm)
    have r3 := refl_turn (bd z x h3.symm) (bd x y h1)
    dsimp only at t r1 r2 r3 ⊢
    rcases t with ⟨u1, u2, v1, v2, w1, w2⟩ | ⟨u1, u2, v1, v2, w1, w2⟩
    · exact Or.inr ⟨(r1.1 ⟨u1, u2⟩).1, (r1.1 ⟨u1, u2⟩).2, (r2.1 ⟨v1, v2⟩).1, (r2.1 ⟨v1, v2⟩).2,
        (r3.1 ⟨w1, w2⟩).1, (r3.1 ⟨w1, w2⟩).2⟩
    · exact Or.inl ⟨(r1.2 ⟨u1, u2⟩).1, (r1.2 ⟨u1, u2⟩).2, (r2.2 ⟨v1, v2⟩).1, (r2.2 ⟨v1, v2⟩).2,
        (r3.2 ⟨w1, w2⟩).1, (r3.2 ⟨w1, w2⟩).2⟩
  · exact fun x t => refl_anti hK (anti x) t
  · exact fun x t => refl_isl hK (anti x) (isl x) t
  · intro x y h
    obtain ⟨f1, f2⟩ := fit x y h
    have hb := bd x y h
    split_ifs with h0
    · rw [h0] at f1 f2
      rw [refl_eval hK (anti x) 0 1 (by omega), refl_eval hK (anti x) 1 1 (by omega),
        show 2 * (2 * n - 1) * 1 + 1 - 0 = 1 + 2 * (2 * n - 1) by omega,
        show 2 * (2 * n - 1) * 1 + 1 - 1 = 0 + 2 * (2 * n - 1) by omega,
        per2 (anti x), per2 (anti x)]
      exact ⟨f2, f1⟩
    · rw [refl_eval hK (anti x) (2 * (2 * n - 1) - d x y) 1 (by omega),
        refl_eval hK (anti x) (2 * (2 * n - 1) - d x y + 1) 1 (by omega),
        show 2 * (2 * n - 1) * 1 + 1 - (2 * (2 * n - 1) - d x y) = d x y + 1 by omega,
        show 2 * (2 * n - 1) * 1 + 1 - (2 * (2 * n - 1) - d x y + 1) = d x y by omega]
      exact ⟨f2, f1⟩
  · exact fun x => refl_gr hK (anti x) (gr x)

lemma pair_core (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) {n N : ℕ} (hn : 10 ≤ n)
    (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
    (bd : ∀ x y, x ≠ y → d x y < 2 * (2 * n - 1))
    (rev : ∀ x y, x ≠ y → d y x + (2 * n - 1) = d x y ∨ d x y + (2 * n - 1) = d y x)
    (tri : ∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * (2 * n - 1) - p
      let u := turn (d x y) (d y z)
      let v := turn (d y z) (d z x)
      let w := turn (d z x) (d x y)
      (2 ≤ u ∧ u ≤ (2 * n - 1) ∧ 2 ≤ v ∧ v ≤ (2 * n - 1) ∧ 2 ≤ w ∧ w ≤ (2 * n - 1)) ∨
      ((2 * n - 1) ≤ u ∧ u + 2 ≤ 2 * (2 * n - 1) ∧ (2 * n - 1) ≤ v ∧ v + 2 ≤ 2 * (2 * n - 1) ∧
        (2 * n - 1) ≤ w ∧ w + 2 ≤ 2 * (2 * n - 1)))
    (anti : ∀ x t, b x (t + (2 * n - 1)) = !(b x t))
    (isl : ∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2))
    (fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true)
    (gr : ∀ x, ((Finset.range (2 * n - 1)).filter (fun t => b x t ≠ b x (t + 1))).card = 3)
    (i j i' j' : ℕ) (hij : i < j) (hj : j < n - 2) (hij' : i' < j') (hj' : j' < n - 2)
    (a c e : ℕ) (hac : a < c) (hce : c < e) (he : e < n - 1)
    (hem : ∀ x, ¬ (b x 0 = true ∧ ∀ m ≤ n - 1,
      b x (2 * m + 1) = (true ^^ (decide (a < m) ^^ (decide (c < m) ^^ decide (e < m))))))
    (full : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (({u, v} : Finset ℕ) ⊆ {i, i + 1, j, j + 1} ∨
        ({u, v} : Finset ℕ) ⊆ {i', i' + 1, j', j' + 1}) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {a, c, e}) →
      ∃ x, b x 0 = s ∧ ∀ m ≤ n - 1,
        b x (2 * m + 1) = (s ^^ (decide (u < m) ^^ (decide (v < m) ^^ decide (k < m)))))
    (x y x' y' : Fin N)
    (hxy : b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (i < m) ^^ decide (j < m)) ∧
        b y (2 * m + 2) = !(decide (i < m) ^^ decide (j < m)))
    (hxy' : b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ m ≤ n - 2, b x' (2 * m + 2) = (decide (i' < m) ^^ decide (j' < m)) ∧
        b y' (2 * m + 2) = !(decide (i' < m) ^^ decide (j' < m)))
    (hne : (i, j) ≠ (i', j'))
    (hcases : (i = a ∧ j = c ∧ i' = a ∧ j' + 1 = e) ∨
      (i = a ∧ j + 1 = e ∧ i' + 1 = c ∧ j' + 1 = e) ∨
      (i = a ∧ j = c ∧ i' + 1 = c ∧ j' + 1 = e)) : False := by
  have hne_ij : i ≠ i' ∨ j ≠ j' := by
    by_cases h1 : i = i'
    · by_cases h2 : j = j'
      · exact absurd (Prod.ext h1 h2) hne
      · exact Or.inr h2
    · exact Or.inl h1
  obtain ⟨bd', rev', tri', anti', isl', fit', gr'⟩ :=
    reflect_cfg hn d b bd rev tri anti isl fit gr
  have hem' : ∀ p, ¬ (b p (2 * (2 * n - 1) + 1 - 0 % (2 * (2 * n - 1))) = true ∧ ∀ m ≤ n - 1,
      b p (2 * (2 * n - 1) + 1 - (2 * m + 1) % (2 * (2 * n - 1))) =
        (true ^^ (decide (n - 2 - e < m) ^^ (decide (n - 2 - c < m) ^^ decide (n - 2 - a < m))))) := by
    intro p hp
    apply hem p
    have hK : 1 ≤ 2 * n - 1 := by omega
    refine ⟨?_, fun m hm => ?_⟩
    · have h0 := hp.2 0 (by omega)
      rw [refl_eval hK (anti p) 1 1 (by omega),
        show 2 * (2 * n - 1) * 1 + 1 - 1 = 0 + 2 * (2 * n - 1) by omega, per2 (anti p)] at h0
      simpa using h0
    · rcases Nat.eq_or_lt_of_le hm with rfl | hm'
      · have h0 := hp.1
        rw [refl_eval hK (anti p) 0 1 (by omega),
          show 2 * (2 * n - 1) * 1 + 1 - 0 = 1 + 2 * (2 * n - 1) by omega, per2 (anti p)] at h0
        have : 2 * (n - 1) + 1 = 0 + (2 * n - 1) := by omega
        -- At m = n - 1, 2*(n-1)+1 = K, so b p K = !(b p 0). Let's check m = 0 at hp.2 (n-1)!
        have htop := hp.2 (n - 1) le_rfl
        rw [refl_eval hK (anti p) (2 * (n - 1) + 1) 1 (by omega),
          show 2 * (2 * n - 1) * 1 + 1 - (2 * (n - 1) + 1) = 1 + (2 * n - 1) by omega,
          anti p] at htop
        rw [decide_eq_true (show n - 2 - e < n - 1 by omega),
          decide_eq_true (show n - 2 - c < n - 1 by omega),
          decide_eq_true (show n - 2 - a < n - 1 by omega)] at htop
        have hb0 : b p 0 = true := by
          have h1 := hp.2 0 (by omega)
          rw [refl_eval hK (anti p) 1 1 (by omega),
            show 2 * (2 * n - 1) * 1 + 1 - 1 = 0 + 2 * (2 * n - 1) by omega, per2 (anti p)] at h1
          simpa using h1
        rw [this, anti p, hb0, decide_eq_true (show a < n - 1 by omega),
          decide_eq_true (show c < n - 1 by omega), decide_eq_true (show e < n - 1 by omega)]
        rfl
      · have hstep := hp.2 (n - 1 - m) (by omega)
        rw [refl_eval hK (anti p) (2 * (n - 1 - m) + 1) 1 (by omega),
          show 2 * (2 * n - 1) * 1 + 1 - (2 * (n - 1 - m) + 1) = (2 * m + 1) + (2 * n - 1) by omega,
          anti p] at hstep
        have hneg := congrArg Bool.not hstep
        rw [Bool.not_not, not_xor3] at hneg
        have d1 : (!decide (n - 2 - a < n - 1 - m)) = decide (a < m) := by
          rw [← decide_not]; exact decide_eq_decide.mpr (by omega)
        have d2 : (!decide (n - 2 - c < n - 1 - m)) = decide (c < m) := by
          rw [← decide_not]; exact decide_eq_decide.mpr (by omega)
        have d3 : (!decide (n - 2 - e < n - 1 - m)) = decide (e < m) := by
          rw [← decide_not]; exact decide_eq_decide.mpr (by omega)
        rw [d1, d2, d3] at hneg
        exact hneg
  have full' : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (({u, v} : Finset ℕ) ⊆ {n - 3 - j, n - 3 - j + 1, n - 3 - i, n - 3 - i + 1} ∨
        ({u, v} : Finset ℕ) ⊆ {n - 3 - j', n - 3 - j' + 1, n - 3 - i', n - 3 - i' + 1}) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {n - 2 - e, n - 2 - c, n - 2 - a}) →
      ∃ p, b p (2 * (2 * n - 1) + 1 - 0 % (2 * (2 * n - 1))) = s ∧ ∀ m ≤ n - 1,
        b p (2 * (2 * n - 1) + 1 - (2 * m + 1) % (2 * (2 * n - 1))) =
          (s ^^ (decide (u < m) ^^ (decide (v < m) ^^ decide (k < m)))) := by
    intro s u v k g1 g2 g3 g4 g5 g6 g7
    have u1 : n - 2 - v < n - 2 - u := by omega
    have u2 : n - 2 - u < n - 1 := by omega
    have u3 : n - 2 - k < n - 1 := by omega
    have u4 : n - 2 - k ≠ n - 2 - v := by omega
    have u5 : n - 2 - k ≠ n - 2 - u := by omega
    have u6 : ({n - 2 - v, n - 2 - u} : Finset ℕ) ⊆ {i, i + 1, j, j + 1} ∨
        ({n - 2 - v, n - 2 - u} : Finset ℕ) ⊆ {i', i' + 1, j', j' + 1} :=
      g6.imp (near_refl g1 g2 hij hj) (near_refl g1 g2 hij' hj')
    obtain ⟨p, hp⟩ := full s (n - 2 - v) (n - 2 - u) (n - 2 - k) u1 u2 u3 u4 u5 u6
      (fun h => g7 ⟨h.1, set3_refl g1 g2 g3 g4 g5 hac hce he h.2⟩)
    have hr := refl_W hn (anti p) (by omega) u2 u3 hp
    have hr' : b p (2 * (2 * n - 1) + 1 - 0 % (2 * (2 * n - 1))) = s ∧ ∀ m ≤ n - 1,
        b p (2 * (2 * n - 1) + 1 - (2 * m + 1) % (2 * (2 * n - 1))) =
          (s ^^ (decide (k < m) ^^ (decide (u < m) ^^ decide (v < m)))) := by
      simpa only [show n - 2 - (n - 2 - k) = k by omega, show n - 2 - (n - 2 - u) = u by omega,
        show n - 2 - (n - 2 - v) = v by omega] using hr
    refine ⟨p, hr'.1, fun m hm => ?_⟩
    rw [hr'.2 m hm, xor3_rot]
  have p1' := refl_pair hn (anti x) (anti y) hij hj hxy
  have p2' := refl_pair hn (anti x') (anti y') hij' hj' hxy'
  rcases hcases with ⟨hi, hj0, hi', hj'e⟩ | ⟨hi, hje, hi'c, hj'e⟩ | ⟨hi, hj0, hi'c, hj'e⟩
  · have ej' : j' = e - 1 := by omega
    rw [hi, hj0] at hxy full
    rw [hi', ej'] at hxy' full
    exact left_pair h1 h2 h3 hn d b bd rev tri anti isl fit gr a c e hac (by omega) he hem full
      x y x' y' hxy hxy'
  · have ej : j = e - 1 := by omega
    have ei' : i' = c - 1 := by omega
    have ej' : j' = e - 1 := by omega
    rw [hi, ej] at p1' full'
    rw [ei', ej'] at p2' full'
    have hac2 : a + 1 < c := by omega
    refine left_pair h1 h2 h3 hn _ _ bd' rev' tri' anti' isl' fit' gr'
      (n - 2 - e) (n - 2 - c) (n - 2 - a) (by omega) (by omega) (by omega) hem' ?_
      y' x' y x ?_ ?_
    · intro s u v k g1 g2 g3 g4 g5 g6 g7
      refine full' s u v k g1 g2 g3 g4 g5 ?_ g7
      rcases g6 with g6 | g6
      · right
        intro z hz; have := g6 hz; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; omega
      · left
        intro z hz; have := g6 hz; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; omega
    · simpa only [show n - 3 - (e - 1) = n - 2 - e by omega,
        show n - 3 - (c - 1) = n - 2 - c by omega] using p2'
    · simpa only [show n - 3 - (e - 1) = n - 2 - e by omega,
        show n - 3 - a = n - 2 - a - 1 by omega] using p1'
  · have ei' : i' = c - 1 := by omega
    have ej' : j' = e - 1 := by omega
    rw [hi, hj0] at hxy full p1' full' hne
    rw [ei', ej'] at hxy' full p2' full' hne
    rcases Nat.eq_or_lt_of_le (show a + 1 ≤ c by omega) with hca | hac2
    · subst hca
      have hce2 : a + 1 + 1 < e := by
        by_contra hcon
        exact hne (by ext <;> dsimp <;> omega)
      refine left_pair h1 h2 h3 hn d b bd rev tri anti isl fit gr a (a + 1) e (by omega) hce2 he hem
        ?_ x y x' y' hxy ?_
      · intro s u v k g1 g2 g3 g4 g5 g6 g7
        refine full s u v k g1 g2 g3 g4 g5 ?_ g7
        simpa only [show a + 1 - 1 = a by omega] using g6
      · simpa only [show a + 1 - 1 = a by omega] using hxy'
    · rcases Nat.eq_or_lt_of_le (show c + 1 ≤ e by omega) with hce0 | hce2
      · subst hce0
        refine left_pair h1 h2 h3 hn _ _ bd' rev' tri' anti' isl' fit' gr'
          (n - 2 - (c + 1)) (n - 2 - c) (n - 2 - a) (by omega) (by omega) (by omega) hem' ?_
          y' x' y x ?_ ?_
        · intro s u v k g1 g2 g3 g4 g5 g6 g7
          refine full' s u v k g1 g2 g3 g4 g5 ?_ g7
          rcases g6 with g6 | g6
          · right
            intro z hz; have := g6 hz; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; omega
          · left
            intro z hz; have := g6 hz; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; omega
        · simpa only [show n - 3 - (c + 1 - 1) = n - 2 - (c + 1) by omega,
            show n - 3 - (c - 1) = n - 2 - c by omega] using p2'
        · simpa only [show n - 3 - c = n - 2 - (c + 1) by omega,
            show n - 3 - a = n - 2 - a - 1 by omega] using p1'
      · exact h4 hn d b bd rev tri anti isl fit gr a c e hac2 hce2 he hem full x y x' y' hxy hxy'

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 n N hn d b K W bd rev tri anti isl fit gr near i j i' j' hij hj hij' hj'
    a c e hac hce he hem full C hC hC' hne x y x' y' hxy hxy'
  have sw : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (({u, v} : Finset ℕ) ⊆ {i', i' + 1, j', j' + 1} ∨
        ({u, v} : Finset ℕ) ⊆ {i, i + 1, j, j + 1}) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {a, c, e}) →
      ∃ p, W p s u v k := fun s u v k g1 g2 g3 g4 g5 g6 => full s u v k g1 g2 g3 g4 g5 g6.symm
  rcases hC with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
    rcases hC' with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
  · exact hne (Prod.ext (h1a.trans h2a.symm) (h1b.trans h2b.symm))
  · exact pair_core h1 h2 h3 h4 hn d b bd rev tri anti isl fit gr i j i' j' hij hj hij' hj'
      a c e hac hce he hem full x y x' y' hxy hxy' hne (Or.inl ⟨h1a, h1b, h2a, h2b⟩)
  · exact pair_core h1 h2 h3 h4 hn d b bd rev tri anti isl fit gr i j i' j' hij hj hij' hj'
      a c e hac hce he hem full x y x' y' hxy hxy' hne (Or.inr (Or.inr ⟨h1a, h1b, h2a, h2b⟩))
  · exact pair_core h1 h2 h3 h4 hn d b bd rev tri anti isl fit gr i' j' i j hij' hj' hij hj
      a c e hac hce he hem sw x' y' x y hxy' hxy hne.symm (Or.inl ⟨h2a, h2b, h1a, h1b⟩)
  · exact hne (Prod.ext (h1a.trans h2a.symm) (by omega))
  · exact pair_core h1 h2 h3 h4 hn d b bd rev tri anti isl fit gr i j i' j' hij hj hij' hj'
      a c e hac hce he hem full x y x' y' hxy hxy' hne (Or.inr (Or.inl ⟨h1a, h1b, h2a, h2b⟩))
  · exact pair_core h1 h2 h3 h4 hn d b bd rev tri anti isl fit gr i' j' i j hij' hj' hij hj
      a c e hac hce he hem sw x' y' x y hxy' hxy hne.symm (Or.inr (Or.inr ⟨h2a, h2b, h1a, h1b⟩))
  · exact pair_core h1 h2 h3 h4 hn d b bd rev tri anti isl fit gr i' j' i j hij' hj' hij hj
      a c e hac hce he hem sw x' y' x y hxy' hxy hne.symm (Or.inr (Or.inl ⟨h2a, h2b, h1a, h1b⟩))
  · exact hne (Prod.ext (by omega) (by omega))

end OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
