import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1
import Mathlib

/-!
Reduction of the twin-empty-class case (`|P| = 3`, `E = {(true, T), (false, T)}`) by
11-position classification, subset restriction, and tick-reflection symmetry.

Write `T = {a, b, c}` with `a < b < c < n - 1` and `q = {i, j}` with `i < j < n - 2`.
Partition the 11 surviving relative positions of `q` near `T` into:
- `Center` (3): `(a, b)`, `(a, c - 1)`, `(b - 1, c - 1)`.
- `Outer` (6): `(a - 1, b)`, `(a, b - 1)`, `(a, c)`, `(a - 1, c - 1)`, `(b, c - 1)`, `(b - 1, c)`.
- `Extra` (2): `(a - 1, b - 1)`, `(b, c)`.

Proved here for every `n >= 10`:
1. Vertex restriction: any valid configuration on `P` restricts to any subset `P' <= P`.
2. Tick reflection `t -> 2K + 1 - (t mod 2K)`: maps cell `x -> n - 2 - x` on triples,
   `x -> n - 3 - x` on pairs, preserves `Good`, `QuietSig`, `MovingSig`, `LegalClass`, and `Near`,
   and pairs off symmetric positions in `Extra`, `Center`, `Outer`, and the bad types.
3. Exact 11-position classification: every `q` with `j = i + 1` and `Near q (true, T)` already
   lies in `Center`, `Outer`, or `Extra`; when `i + 1 < j`, any `q` outside these 11 positions
   has `T = {i, i + 1, r}`, `T = {j, j + 1, r}` (reflected to `{i, i + 1, r}`), or `T = {i + 1, r, j}`.

Leaves (all verified UNSAT in Python SAT/CEGAR probes across n = 5..8):
- `H1`: Single opposite pair `{i, j}` (`i + 1 < j`) with twin empty class `{i, i + 1, r}`
  (`r not in {i, i + 1, j, j + 1}`) or `{i + 1, r, j}` (`i + 1 < r < j`).
- `H2`: Two distinct opposite pairs with `q1 = {a - 1, b - 1}` (canonical `Extra`) and
  `q2` in `Center`, `Outer`, or `Extra`.
- `H3`: Two distinct opposite pairs with `q1` canonical `Center` (`(a, b)` or `(a, c - 1)`)
  and `q2` in `Center` or `Outer`.
- `H4`: Two distinct opposite pairs in `Outer`, with `q1` canonical (`(a - 1, b)`, `(a, b - 1)`,
  or `(a, c)`).
-/

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1

private abbrev Class := Bool × Finset ℕ
private abbrev Kn (n : ℕ) := 2 * n - 1

private abbrev Near (q : Finset ℕ) (c : Class) : Prop :=
  1 < (c.2 ∩ (q ∪ q.image (· + 1))).card

private abbrev LegalClass (n : ℕ) (c : Class) : Prop :=
  ∃ i j k, i < j ∧ j < k ∧ k < n - 1 ∧ c.2 = {i, j, k}

private abbrev Quiet (n : ℕ) (E : Finset Class) (P : Finset (Finset ℕ)) :=
  {c : Class // LegalClass n c ∧ c ∉ E ∧ ∃ q ∈ P, Near q c}

private abbrev Vertex (n : ℕ) (E : Finset Class) (P : Finset (Finset ℕ)) :=
  Quiet n E P ⊕ (Bool × ↥P)

private abbrev Sig (s : Bool) (C : Finset ℕ) (m : ℕ) : Bool :=
  s ^^ decide (Odd (C.filter (fun i => i < m)).card)

private abbrev Good {V : Type} (K : ℕ) (d : V → V → ℕ) (b : V → ℕ → Bool) : Prop :=
  (∀ x y, x ≠ y → d x y < 2 * K) ∧
  (∀ x y, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x) ∧
  (∀ x y z, x ≠ y → y ≠ z → x ≠ z →
    let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * K - p
    let u := turn (d x y) (d y z)
    let v := turn (d y z) (d z x)
    let w := turn (d z x) (d x y)
    (2 ≤ u ∧ u ≤ K ∧ 2 ≤ v ∧ v ≤ K ∧ 2 ≤ w ∧ w ≤ K) ∨
    (K ≤ u ∧ u + 2 ≤ 2 * K ∧ K ≤ v ∧ v + 2 ≤ 2 * K ∧ K ≤ w ∧ w + 2 ≤ 2 * K)) ∧
  (∀ x t, b x (t + K) = !(b x t)) ∧
  (∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2)) ∧
  (∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) ∧
  (∀ x, ((Finset.range K).filter (fun t => b x t ≠ b x (t + 1))).card = 3)

private abbrev QuietSig {n E P} (b : Vertex n E P → ℕ → Bool) : Prop :=
  ∀ c : Quiet n E P, b (.inl c) 0 = c.1.1 ∧
    ∀ m ≤ n - 1, b (.inl c) (2 * m + 1) = Sig c.1.1 c.1.2 m

private abbrev MovingSig {n E P} (b : Vertex n E P → ℕ → Bool) : Prop :=
  ∀ c : Bool × ↥P, b (.inr c) 0 = c.1 ∧ b (.inr c) 1 = !c.1 ∧
    ∀ m ≤ n - 2, b (.inr c) (2 * m + 2) = Sig (!c.1) c.2.1 m

private abbrev Center (a b c i j : ℕ) : Prop :=
  (i = a ∧ j = b) ∨ (i = a ∧ j + 1 = c) ∨ (i + 1 = b ∧ j + 1 = c)

private abbrev Outer (a b c i j : ℕ) : Prop :=
  (i + 1 = a ∧ j = b) ∨ (i = a ∧ j + 1 = b) ∨ (i = a ∧ j = c) ∨
  (i + 1 = a ∧ j + 1 = c) ∨ (i = b ∧ j + 1 = c) ∨ (i + 1 = b ∧ j = c)

private abbrev Extra (a b c i j : ℕ) : Prop :=
  (i + 1 = a ∧ j + 1 = b) ∨ (i = b ∧ j = c)

def H1 : Prop :=
  ∀ {n : ℕ}, 10 ≤ n →
    ∀ (i j r : ℕ) (T : Finset ℕ),
    i + 1 < j → j < n - 2 → r < n - 1 →
    ((r ≠ i ∧ r ≠ i + 1 ∧ r ≠ j ∧ r ≠ j + 1 ∧ T = {i, i + 1, r}) ∨
     (i + 1 < r ∧ r < j ∧ T = {i + 1, r, j})) →
    let E : Finset Class := {(true, T), (false, T)}
    let P : Finset (Finset ℕ) := {{i, j}}
    ∀ (d : Vertex n E P → Vertex n E P → ℕ) (b : Vertex n E P → ℕ → Bool),
      Good (Kn n) d b → QuietSig b → MovingSig b → False

def H2 : Prop :=
  ∀ {n : ℕ}, 10 ≤ n →
    ∀ (a b c i1 j1 i2 j2 : ℕ),
    a < b → b < c → c < n - 1 →
    i1 < j1 → j1 < n - 2 → i2 < j2 → j2 < n - 2 →
    (i1, j1) ≠ (i2, j2) →
    i1 + 1 = a → j1 + 1 = b →
    (Center a b c i2 j2 ∨ Outer a b c i2 j2 ∨ Extra a b c i2 j2) →
    let T : Finset ℕ := {a, b, c}
    let E : Finset Class := {(true, T), (false, T)}
    let P : Finset (Finset ℕ) := {{i1, j1}, {i2, j2}}
    ∀ (d : Vertex n E P → Vertex n E P → ℕ) (b : Vertex n E P → ℕ → Bool),
      Good (Kn n) d b → QuietSig b → MovingSig b → False

def H3 : Prop :=
  ∀ {n : ℕ}, 10 ≤ n →
    ∀ (a b c i1 j1 i2 j2 : ℕ),
    a < b → b < c → c < n - 1 →
    i1 < j1 → j1 < n - 2 → i2 < j2 → j2 < n - 2 →
    (i1, j1) ≠ (i2, j2) →
    ((i1 = a ∧ j1 = b) ∨ (i1 = a ∧ j1 + 1 = c)) →
    (Center a b c i2 j2 ∨ Outer a b c i2 j2) →
    let T : Finset ℕ := {a, b, c}
    let E : Finset Class := {(true, T), (false, T)}
    let P : Finset (Finset ℕ) := {{i1, j1}, {i2, j2}}
    ∀ (d : Vertex n E P → Vertex n E P → ℕ) (b : Vertex n E P → ℕ → Bool),
      Good (Kn n) d b → QuietSig b → MovingSig b → False

def H4 : Prop :=
  ∀ {n : ℕ}, 10 ≤ n →
    ∀ (a b c i1 j1 i2 j2 : ℕ),
    a < b → b < c → c < n - 1 →
    i1 < j1 → j1 < n - 2 → i2 < j2 → j2 < n - 2 →
    (i1, j1) ≠ (i2, j2) →
    ((i1 + 1 = a ∧ j1 = b) ∨ (i1 = a ∧ j1 + 1 = b) ∨ (i1 = a ∧ j1 = c)) →
    Outer a b c i2 j2 →
    let T : Finset ℕ := {a, b, c}
    let E : Finset Class := {(true, T), (false, T)}
    let P : Finset (Finset ℕ) := {{i1, j1}, {i2, j2}}
    ∀ (d : Vertex n E P → Vertex n E P → ℕ) (b : Vertex n E P → ℕ → Bool),
      Good (Kn n) d b → QuietSig b → MovingSig b → False

section Helpers

private lemma restrict_cfg {n : ℕ} {E : Finset Class} {P P' : Finset (Finset ℕ)}
    (hsub : P' ⊆ P)
    {d : Vertex n E P → Vertex n E P → ℕ} {b : Vertex n E P → ℕ → Bool}
    (hG : Good (Kn n) d b) (hQ : QuietSig b) (hM : MovingSig b) :
    ∃ (d' : Vertex n E P' → Vertex n E P' → ℕ) (b' : Vertex n E P' → ℕ → Bool),
      Good (Kn n) d' b' ∧ QuietSig b' ∧ MovingSig b' := by
  let emb : Vertex n E P' → Vertex n E P := fun v =>
    match v with
    | .inl c => .inl ⟨c.1, c.2.1, c.2.2.1, by obtain ⟨q, hq, hN⟩ := c.2.2.2; exact ⟨q, hsub hq, hN⟩⟩
    | .inr p => .inr ⟨p.1, ⟨p.2.1, hsub p.2.2⟩⟩
  have hinj : Function.Injective emb := by
    intro x y hxy
    cases x with
    | inl cx =>
      cases y with
      | inl cy =>
        have h1 : cx.1 = cy.1 := congrArg (fun v : Quiet n E P => v.1) (Sum.inl.inj hxy)
        exact congrArg Sum.inl (Subtype.ext h1)
      | inr cy => cases hxy
    | inr cx =>
      cases y with
      | inl cy => cases hxy
      | inr cy =>
        rcases cx with ⟨sx, ⟨qx, hqx⟩⟩
        rcases cy with ⟨sy, ⟨qy, hqy⟩⟩
        have h1 := Sum.inr.inj hxy
        have h2 := congrArg Prod.fst h1
        have h3 := congrArg (fun p => p.2.1) h1
        dsimp only at h2 h3
        subst h2
        have h4 : (⟨qx, hqx⟩ : ↥P') = ⟨qy, hqy⟩ := Subtype.ext h3
        rw [h4]
  obtain ⟨bd, rev, tri, anti, isl, fit, gr⟩ := hG
  refine ⟨fun x y => d (emb x) (emb y), fun x => b (emb x), ?_, ?_, ?_⟩
  · refine ⟨fun x y h => bd _ _ (fun e => h (hinj e)),
      fun x y h => rev _ _ (fun e => h (hinj e)),
      fun x y z h1 h2 h3 => tri _ _ _ (fun e => h1 (hinj e)) (fun e => h2 (hinj e)) (fun e => h3 (hinj e)),
      fun x t => anti _ t,
      fun x t => isl _ t,
      fun x y h => fit _ _ (fun e => h (hinj e)),
      fun x => gr _⟩
  · intro c
    exact hQ ⟨c.1, c.2.1, c.2.2.1, by obtain ⟨q, hq, hN⟩ := c.2.2.2; exact ⟨q, hsub hq, hN⟩⟩
  · intro c
    exact hM ⟨c.1, ⟨c.2.1, hsub c.2.2⟩⟩

/- ### Tick reflection symmetry -/

private def reflT (n : ℕ) (S : Finset ℕ) : Finset ℕ := S.image (fun x => n - 2 - x)
private def reflQ (n : ℕ) (S : Finset ℕ) : Finset ℕ := S.image (fun x => n - 3 - x)
private def reflC (n : ℕ) (c : Class) : Class := (c.1, reflT n c.2)

private lemma reflT_inv {n : ℕ} {S : Finset ℕ} (h : ∀ x ∈ S, x ≤ n - 2) :
    reflT n (reflT n S) = S := by
  ext y
  simp only [reflT, Finset.mem_image]
  constructor
  · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    have hx' := h x hx
    rwa [show n - 2 - (n - 2 - x) = x by omega]
  · intro hy
    have hy' := h y hy
    exact ⟨n - 2 - y, ⟨y, hy, rfl⟩, by omega⟩

private lemma reflQ_inv {n : ℕ} {S : Finset ℕ} (h : ∀ x ∈ S, x ≤ n - 3) :
    reflQ n (reflQ n S) = S := by
  ext y
  simp only [reflQ, Finset.mem_image]
  constructor
  · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    have hx' := h x hx
    rwa [show n - 3 - (n - 3 - x) = x by omega]
  · intro hy
    have hy' := h y hy
    exact ⟨n - 3 - y, ⟨y, hy, rfl⟩, by omega⟩

private lemma reflT_triple {n a b c : ℕ} :
    reflT n ({a, b, c} : Finset ℕ) = {n - 2 - c, n - 2 - b, n - 2 - a} := by
  ext x
  simp only [reflT, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨y, rfl | rfl | rfl, rfl⟩ <;> tauto
  · rintro (rfl | rfl | rfl)
    · exact ⟨c, Or.inr (Or.inr rfl), rfl⟩
    · exact ⟨b, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨a, Or.inl rfl, rfl⟩

private lemma reflQ_pair {n i j : ℕ} :
    reflQ n ({i, j} : Finset ℕ) = {n - 3 - j, n - 3 - i} := by
  ext x
  simp only [reflQ, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨y, rfl | rfl, rfl⟩ <;> tauto
  · rintro (rfl | rfl)
    · exact ⟨j, Or.inr rfl, rfl⟩
    · exact ⟨i, Or.inl rfl, rfl⟩

private lemma legal_mem_le {n : ℕ} {c : Class} (hL : LegalClass n c) :
    ∀ x ∈ c.2, x ≤ n - 2 := by
  obtain ⟨i, j, k, hij, hjk, hk, heq⟩ := hL
  intro x hx
  rw [heq] at hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  omega

private lemma legal_card {n : ℕ} {c : Class} (hL : LegalClass n c) : c.2.card = 3 := by
  obtain ⟨i, j, k, hij, hjk, hk, heq⟩ := hL
  rw [heq, Finset.card_insert_of_notMem (by simp; omega),
    Finset.card_pair (by omega)]

private lemma legal_refl {n : ℕ} (hn : 10 ≤ n) {c : Class} (hL : LegalClass n c) :
    LegalClass n (reflC n c) := by
  obtain ⟨i, j, k, hij, hjk, hk, heq⟩ := hL
  refine ⟨n - 2 - k, n - 2 - j, n - 2 - i, by omega, by omega, by omega, ?_⟩
  simp only [reflC, heq]
  exact reflT_triple

private lemma near_refl {n : ℕ} (hn : 10 ≤ n) {q : Finset ℕ} {c : Class}
    (hq : ∀ x ∈ q, x ≤ n - 3) (hc : ∀ x ∈ c.2, x ≤ n - 2) :
    Near (reflQ n q) (reflC n c) ↔ Near q c := by
  have heq : (c.2 ∩ (q ∪ q.image (· + 1))).image (fun x => n - 2 - x) =
      (reflC n c).2 ∩ (reflQ n q ∪ (reflQ n q).image (· + 1)) := by
    ext y
    simp only [reflC, reflT, reflQ, Finset.mem_image, Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
      refine ⟨⟨x, hx1, rfl⟩, ?_⟩
      rcases hx2 with hxq | ⟨r, hrq, rfl⟩
      · right
        have hr := hq x hxq
        exact ⟨n - 3 - x, ⟨x, hxq, rfl⟩, by omega⟩
      · left
        have hr := hq r hrq
        exact ⟨r, hrq, by omega⟩
    · rintro ⟨⟨x, hx1, rfl⟩, hy2⟩
      have hxle := hc x hx1
      refine ⟨x, ⟨hx1, ?_⟩, rfl⟩
      rcases hy2 with ⟨r, hrq, hr⟩ | ⟨z, ⟨r, hrq, rfl⟩, hz⟩
      · have hrle := hq r hrq
        right
        exact ⟨r, hrq, by omega⟩
      · have hrle := hq r hrq
        left
        have hxr : x = r := by omega
        exact hxr ▸ hrq
  have hinj : Set.InjOn (fun x => n - 2 - x) (c.2 ∩ (q ∪ q.image (· + 1)) : Finset ℕ) := by
    intro x hx y hy hxy
    have hx' := hc x (Finset.mem_inter.mp hx).1
    have hy' := hc y (Finset.mem_inter.mp hy).1
    dsimp only at hxy
    omega
  have hcard : ((reflC n c).2 ∩ (reflQ n q ∪ (reflQ n q).image (· + 1))).card =
      (c.2 ∩ (q ∪ q.image (· + 1))).card := by
    rw [← heq, Finset.card_image_of_injOn hinj]
  unfold Near
  rw [hcard]

private lemma per2 {K : ℕ} {f : ℕ → Bool} (anti : ∀ t, f (t + K) = !(f t)) (t : ℕ) :
    f (t + 2 * K) = f t := by
  rw [show t + 2 * K = t + K + K by ring, anti, anti, Bool.not_not]

private lemma per_mul {K : ℕ} {f : ℕ → Bool} (anti : ∀ t, f (t + K) = !(f t)) (t m : ℕ) :
    f (t + 2 * K * m) = f t := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show t + 2 * K * (m + 1) = (t + 2 * K * m) + 2 * K by ring, per2 anti, ih]

private lemma refl_eval {K : ℕ} (hK : 1 ≤ K) {f : ℕ → Bool} (anti : ∀ t, f (t + K) = !(f t))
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

private lemma refl_anti {K : ℕ} (hK : 1 ≤ K) {f : ℕ → Bool} (anti : ∀ t, f (t + K) = !(f t)) (t : ℕ) :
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

private lemma refl_isl {K : ℕ} (hK : 1 ≤ K) {f : ℕ → Bool} (anti : ∀ t, f (t + K) = !(f t))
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

private lemma refl_gr {K : ℕ} (hK : 1 ≤ K) {f : ℕ → Bool} (anti : ∀ t, f (t + K) = !(f t))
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

private lemma refl_turn {K p q : ℕ} (hp : p < 2 * K) (hq : q < 2 * K) :
    let turn (a b : ℕ) := if a ≤ b then b - a else b + 2 * K - a
    let p' := if p = 0 then 0 else 2 * K - p
    let q' := if q = 0 then 0 else 2 * K - q
    let u := turn p q
    let u' := turn p' q'
    ((2 ≤ u ∧ u ≤ K) → (K ≤ u' ∧ u' + 2 ≤ 2 * K)) ∧
    ((K ≤ u ∧ u + 2 ≤ 2 * K) → (2 ≤ u' ∧ u' ≤ K)) := by
  dsimp only
  split_ifs <;> constructor <;> intro h <;> omega

private lemma refl_fit {K d0 : ℕ} (hK : 1 ≤ K) {f : ℕ → Bool}
    (anti : ∀ t, f (t + K) = !(f t)) (hd : d0 < 2 * K)
    (h1 : f d0 = true) (h2 : f (d0 + 1) = true) :
    let d' := if d0 = 0 then 0 else 2 * K - d0
    f (2 * K + 1 - d' % (2 * K)) = true ∧ f (2 * K + 1 - (d' + 1) % (2 * K)) = true := by
  dsimp only
  split_ifs with h0
  · subst h0
    rw [refl_eval hK anti 0 1 (by omega), refl_eval hK anti 1 1 (by omega),
      show 2 * K * 1 + 1 - 0 = 1 + 2 * K by omega,
      show 2 * K * 1 + 1 - 1 = 0 + 2 * K by omega, per2 anti, per2 anti]
    exact ⟨h2, h1⟩
  · rw [refl_eval hK anti (2 * K - d0) 1 (by omega),
      refl_eval hK anti (2 * K - d0 + 1) 1 (by omega),
      show 2 * K * 1 + 1 - (2 * K - d0) = d0 + 1 by omega,
      show 2 * K * 1 + 1 - (2 * K - d0 + 1) = d0 by omega]
    exact ⟨h2, h1⟩

private lemma filter_refl_card {M m : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ M) (hm : m ≤ M + 1) :
    ((S.image (fun x => M - x)).filter (fun y => y < m)).card +
      (S.filter (fun x => x < M + 1 - m)).card = S.card := by
  have heq : (S.image (fun x => M - x)).filter (fun y => y < m) =
      (S.filter (fun x => ¬ (x < M + 1 - m))).image (fun x => M - x) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hlt⟩
      have hx' := hS x hx
      exact ⟨x, ⟨hx, by omega⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hge⟩, rfl⟩
      have hx' := hS x hx
      exact ⟨⟨x, hx, rfl⟩, by omega⟩
  have hinj : Set.InjOn (fun x => M - x) (S.filter (fun x => ¬ (x < M + 1 - m)) : Finset ℕ) := by
    intro x hx y hy hxy
    have hx' := hS x (Finset.mem_filter.mp hx).1
    have hy' := hS y (Finset.mem_filter.mp hy).1
    dsimp only at hxy
    omega
  rw [heq, Finset.card_image_of_injOn hinj]
  have := Finset.card_filter_add_card_filter_not (s := S) (fun x => x < M + 1 - m)
  omega

private lemma cast_cfg {n : ℕ} {E₁ E₂ : Finset Class} {P₁ P₂ : Finset (Finset ℕ)}
    (hE : E₁ = E₂) (hP : P₁ = P₂)
    {d : Vertex n E₁ P₁ → Vertex n E₁ P₁ → ℕ} {b : Vertex n E₁ P₁ → ℕ → Bool}
    (hG : Good (Kn n) d b) (hQ : QuietSig b) (hM : MovingSig b) :
    ∃ (d' : Vertex n E₂ P₂ → Vertex n E₂ P₂ → ℕ) (b' : Vertex n E₂ P₂ → ℕ → Bool),
      Good (Kn n) d' b' ∧ QuietSig b' ∧ MovingSig b' := by
  subst hE hP
  exact ⟨d, b, hG, hQ, hM⟩

private lemma reflect_cfg {n : ℕ} (hn : 10 ≤ n) {E E' : Finset Class} {P P' : Finset (Finset ℕ)}
    (hP_mem : ∀ q ∈ P, q.card = 2 ∧ ∀ x ∈ q, x ≤ n - 3)
    (hE' : E.image (reflC n) = E') (hP' : P.image (reflQ n) = P')
    {d : Vertex n E P → Vertex n E P → ℕ} {b : Vertex n E P → ℕ → Bool}
    (hG : Good (Kn n) d b) (hQ : QuietSig b) (hM : MovingSig b) :
    ∃ (d' : Vertex n E' P' → Vertex n E' P' → ℕ) (b' : Vertex n E' P' → ℕ → Bool),
      Good (Kn n) d' b' ∧ QuietSig b' ∧ MovingSig b' := by
  suffices h : ∃ (d' : Vertex n (E.image (reflC n)) (P.image (reflQ n)) →
      Vertex n (E.image (reflC n)) (P.image (reflQ n)) → ℕ)
      (b' : Vertex n (E.image (reflC n)) (P.image (reflQ n)) → ℕ → Bool),
      Good (Kn n) d' b' ∧ QuietSig b' ∧ MovingSig b' by
    obtain ⟨d', b', hG', hQ', hM'⟩ := h
    exact cast_cfg hE' hP' hG' hQ' hM'
  have hK : 1 ≤ Kn n := by unfold Kn; omega
  have hP'_mem : ∀ q ∈ P.image (reflQ n), q.card = 2 ∧ ∀ x ∈ q, x ≤ n - 3 := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hpc, hple⟩ := hP_mem p hp
    have hinj : Set.InjOn (fun x => n - 3 - x) p := by
      intro x hx y hy hxy
      have := hple x hx; have := hple y hy; dsimp only at hxy; omega
    refine ⟨by rw [reflQ, Finset.card_image_of_injOn hinj, hpc], ?_⟩
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    omega
  have backQ : ∀ q ∈ P.image (reflQ n), reflQ n q ∈ P := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    rw [reflQ_inv (hP_mem p hp).2]
    exact hp
  have backC_notMem : ∀ c : Class, LegalClass n c → c ∉ E.image (reflC n) → reflC n c ∉ E := by
    intro c hL hc hmem
    apply hc
    refine Finset.mem_image.mpr ⟨reflC n c, hmem, ?_⟩
    rcases c with ⟨s, C⟩
    simp only [reflC]
    congr 1
    exact reflT_inv (legal_mem_le hL)
  let φ : Vertex n (E.image (reflC n)) (P.image (reflQ n)) → Vertex n E P := fun v =>
    match v with
    | .inl c =>
      .inl ⟨reflC n c.1, legal_refl hn c.2.1, backC_notMem c.1 c.2.1 c.2.2.1,
        by obtain ⟨q, hq, hN⟩ := c.2.2.2
           exact ⟨reflQ n q, backQ q hq, (near_refl hn (hP'_mem q hq).2 (legal_mem_le c.2.1)).mpr hN⟩⟩
    | .inr p =>
      .inr ⟨!p.1, ⟨reflQ n p.2.1, backQ p.2.1 p.2.2⟩⟩
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    cases x with
    | inl cx =>
      cases y with
      | inl cy =>
        have h1 : reflC n cx.1 = reflC n cy.1 := congrArg (fun v : Quiet n E P => v.1) (Sum.inl.inj hxy)
        change (cx.1.1, reflT n cx.1.2) = (cy.1.1, reflT n cy.1.2) at h1
        have h2 : cx.1.1 = cy.1.1 := (Prod.mk.inj h1).1
        have h3 : reflT n cx.1.2 = reflT n cy.1.2 := (Prod.mk.inj h1).2
        have h4 : cx.1.2 = cy.1.2 := by
          have := congrArg (reflT n) h3
          rwa [reflT_inv (legal_mem_le cx.2.1), reflT_inv (legal_mem_le cy.2.1)] at this
        exact congrArg Sum.inl (Subtype.ext (Prod.ext h2 h4))
      | inr cy => cases hxy
    | inr cx =>
      cases y with
      | inl cy => cases hxy
      | inr cy =>
        rcases cx with ⟨sx, ⟨qx, hqx⟩⟩
        rcases cy with ⟨sy, ⟨qy, hqy⟩⟩
        have h1 := Sum.inr.inj hxy
        have h2 : (!sx) = (!sy) := congrArg Prod.fst h1
        have hs : sx = sy := by cases sx <;> cases sy <;> first | rfl | exact absurd h2 (by decide)
        have h3 : reflQ n qx = reflQ n qy := congrArg (fun p : Bool × ↥P => p.2.1) h1
        have h4 : qx = qy := by
          have := congrArg (reflQ n) h3
          rwa [reflQ_inv (hP'_mem qx hqx).2, reflQ_inv (hP'_mem qy hqy).2] at this
        subst hs
        have h5 : (⟨qx, hqx⟩ : ↥(P.image (reflQ n))) = ⟨qy, hqy⟩ := Subtype.ext h4
        rw [h5]
  obtain ⟨bd, rev, tri, anti, isl, fit, gr⟩ := hG
  let d' : Vertex n (E.image (reflC n)) (P.image (reflQ n)) →
      Vertex n (E.image (reflC n)) (P.image (reflQ n)) → ℕ :=
    fun x y => if d (φ x) (φ y) = 0 then 0 else 2 * Kn n - d (φ x) (φ y)
  let b' : Vertex n (E.image (reflC n)) (P.image (reflQ n)) → ℕ → Bool :=
    fun x t => b (φ x) (2 * Kn n + 1 - t % (2 * Kn n))
  refine ⟨d', b', ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y hne
      have hlt := bd (φ x) (φ y) (fun e => hne (hφ_inj e))
      dsimp only [d']
      split_ifs <;> omega
    · intro x y hne
      have h1 := bd (φ x) (φ y) (fun e => hne (hφ_inj e))
      have h2 := bd (φ y) (φ x) (fun e => hne (hφ_inj e.symm))
      have hr := rev (φ x) (φ y) (fun e => hne (hφ_inj e))
      dsimp only [d']
      split_ifs <;> omega
    · intro x y z h1 h2 h3
      have i1 : φ x ≠ φ y := fun e => h1 (hφ_inj e)
      have i2 : φ y ≠ φ z := fun e => h2 (hφ_inj e)
      have i3 : φ x ≠ φ z := fun e => h3 (hφ_inj e)
      have t1 := refl_turn (bd _ _ i1) (bd _ _ i2)
      have t2 := refl_turn (bd _ _ i2) (bd _ _ i3.symm)
      have t3 := refl_turn (bd _ _ i3.symm) (bd _ _ i1)
      rcases tri _ _ _ i1 i2 i3 with ⟨a1, a2, a3, a4, a5, a6⟩ | ⟨a1, a2, a3, a4, a5, a6⟩
      · right
        exact ⟨(t1.1 ⟨a1, a2⟩).1, (t1.1 ⟨a1, a2⟩).2, (t2.1 ⟨a3, a4⟩).1, (t2.1 ⟨a3, a4⟩).2,
          (t3.1 ⟨a5, a6⟩).1, (t3.1 ⟨a5, a6⟩).2⟩
      · left
        exact ⟨(t1.2 ⟨a1, a2⟩).1, (t1.2 ⟨a1, a2⟩).2, (t2.2 ⟨a3, a4⟩).1, (t2.2 ⟨a3, a4⟩).2,
          (t3.2 ⟨a5, a6⟩).1, (t3.2 ⟨a5, a6⟩).2⟩
    · intro x t
      exact refl_anti hK (anti (φ x)) t
    · intro x t ht
      exact refl_isl hK (anti (φ x)) (isl (φ x)) t ht
    · intro x y hne
      have hne' : φ x ≠ φ y := fun e => hne (hφ_inj e)
      have hf := fit _ _ hne'
      exact refl_fit hK (anti (φ x)) (bd _ _ hne') hf.1 hf.2
    · intro x
      exact refl_gr hK (anti (φ x)) (gr (φ x))
  · intro c
    have hqc := hQ ⟨reflC n c.1, legal_refl hn c.2.1, backC_notMem c.1 c.2.1 c.2.2.1,
      by obtain ⟨q, hq, hN⟩ := c.2.2.2; exact ⟨reflQ n q, backQ q hq, (near_refl hn (hP'_mem q hq).2 (legal_mem_le c.2.1)).mpr hN⟩⟩
    have hc_le := legal_mem_le c.2.1
    have hc_card := legal_card c.2.1
    have hanti := anti (φ (.inl c))
    constructor
    · show b (φ (.inl c)) (2 * Kn n + 1 - 0 % (2 * Kn n)) = c.1.1
      rw [refl_eval hK hanti 0 1 (by unfold Kn; omega),
        show 2 * Kn n * 1 + 1 - 0 = 1 + 2 * Kn n by unfold Kn; omega, per2 hanti]
      have h0 := hqc.2 0 (by omega)
      simpa [Sig, φ, reflC] using h0
    · intro m hm
      show b (φ (.inl c)) (2 * Kn n + 1 - (2 * m + 1) % (2 * Kn n)) = Sig c.1.1 c.1.2 m
      rcases m with _ | m
      · rw [refl_eval hK hanti 1 1 (by unfold Kn; omega),
          show 2 * Kn n * 1 + 1 - 1 = 0 + 2 * Kn n by unfold Kn; omega, per2 hanti]
        simpa [Sig, φ, reflC] using hqc.1
      · rw [refl_eval hK hanti (2 * (m + 1) + 1) 1 (by unfold Kn; omega),
          show 2 * Kn n * 1 + 1 - (2 * (m + 1) + 1) = (2 * (n - 1 - (m + 1)) + 1) + Kn n by unfold Kn; omega,
          hanti, hqc.2 (n - 1 - (m + 1)) (by omega)]
        dsimp only [reflC, Sig]
        have hfc : ((reflT n c.1.2).filter (fun i => i < n - 1 - (m + 1))).card +
            (c.1.2.filter (fun i => i < m + 1)).card = 3 := by
          have h := filter_refl_card (M := n - 2) (m := n - 1 - (m + 1)) hc_le (by omega)
          rw [show n - 2 + 1 - (n - 1 - (m + 1)) = m + 1 by omega, hc_card] at h
          exact h
        generalize ((reflT n c.1.2).filter (fun i => i < n - 1 - (m + 1))).card = k1 at hfc ⊢
        generalize (c.1.2.filter (fun i => i < m + 1)).card = k2 at hfc ⊢
        have hodd : decide (Odd k1) = !(decide (Odd k2)) := by
          rw [← decide_not]
          refine decide_eq_decide.mpr ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => by omega, fun hn2 => ?_⟩
          rw [Nat.not_odd_iff_even] at hn2
          obtain ⟨b, hb⟩ := hn2
          exact ⟨1 - b, by omega⟩
        rw [hodd]
        cases c.1.1 <;> cases decide (Odd k2) <;> rfl
  · rintro ⟨s, ⟨q, hq⟩⟩
    have hmq := hM ⟨!s, ⟨reflQ n q, backQ q hq⟩⟩
    obtain ⟨hq_card, hq_le⟩ := hP'_mem q hq
    have hanti := anti (φ (.inr ⟨s, ⟨q, hq⟩⟩))
    refine ⟨?_, ?_, ?_⟩
    · show b (φ (.inr ⟨s, ⟨q, hq⟩⟩)) (2 * Kn n + 1 - 0 % (2 * Kn n)) = s
      rw [refl_eval hK hanti 0 1 (by unfold Kn; omega),
        show 2 * Kn n * 1 + 1 - 0 = 1 + 2 * Kn n by unfold Kn; omega, per2 hanti]
      simpa using hmq.2.1
    · show b (φ (.inr ⟨s, ⟨q, hq⟩⟩)) (2 * Kn n + 1 - 1 % (2 * Kn n)) = !s
      rw [refl_eval hK hanti 1 1 (by unfold Kn; omega),
        show 2 * Kn n * 1 + 1 - 1 = 0 + 2 * Kn n by unfold Kn; omega, per2 hanti]
      exact hmq.1
    · intro m hm
      show b (φ (.inr ⟨s, ⟨q, hq⟩⟩)) (2 * Kn n + 1 - (2 * m + 2) % (2 * Kn n)) = Sig (!s) q m
      rw [refl_eval hK hanti (2 * m + 2) 1 (by unfold Kn; omega),
        show 2 * Kn n * 1 + 1 - (2 * m + 2) = (2 * (n - 2 - m) + 2) + Kn n by unfold Kn; omega,
        hanti, hmq.2.2 (n - 2 - m) (by omega)]
      dsimp only [Sig]
      rw [Bool.not_not]
      have hfc : ((reflQ n q).filter (fun i => i < n - 2 - m)).card +
          (q.filter (fun i => i < m)).card = 2 := by
        have h := filter_refl_card (M := n - 3) (m := n - 2 - m) hq_le (by omega)
        rw [show n - 3 + 1 - (n - 2 - m) = m by omega, hq_card] at h
        exact h
      generalize ((reflQ n q).filter (fun i => i < n - 2 - m)).card = k1 at hfc ⊢
      generalize (q.filter (fun i => i < m)).card = k2 at hfc ⊢
      have hodd : decide (Odd k1) = decide (Odd k2) :=
        decide_eq_decide.mpr ⟨fun ⟨a, ha⟩ => ⟨0, by omega⟩, fun ⟨a, ha⟩ => ⟨0, by omega⟩⟩
      rw [hodd]
      cases s <;> cases decide (Odd k2) <;> rfl

/- ### Exact 11-position classification -/

private lemma pair_unpack {n : ℕ} {q : Finset ℕ} (hq : q ∈ (Finset.range (n - 2)).powersetCard 2) :
    ∃ i j, i < j ∧ j < n - 2 ∧ q = {i, j} := by
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hq
  obtain ⟨i, j, hne, rfl⟩ := Finset.card_eq_two.mp hcard
  have hi : i < n - 2 := Finset.mem_range.mp (hsub (Finset.mem_insert_self i {j}))
  have hj : j < n - 2 := Finset.mem_range.mp (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self j)))
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact ⟨i, j, h, hj, rfl⟩
  · exact ⟨j, i, h, hi, Finset.pair_comm _ _⟩

private lemma pair_ne_iff {i1 j1 i2 j2 : ℕ}
    (hne : ({i1, j1} : Finset ℕ) ≠ {i2, j2}) : (i1, j1) ≠ (i2, j2) := by
  intro h
  rw [Prod.mk.injEq] at h
  exact hne (by rw [h.1, h.2])

private lemma classify_11 {n a b c i j : ℕ}
    (hab : a < b) (hbc : b < c) (hc : c < n - 1)
    (hij : i < j) (hj : j < n - 2)
    (hN : Near ({i, j} : Finset ℕ) (true, {a, b, c})) :
    Center a b c i j ∨ Outer a b c i j ∨ Extra a b c i j ∨
    (i + 1 < j ∧
      ((∃ r < n - 1, r ≠ i ∧ r ≠ i + 1 ∧ r ≠ j ∧ r ≠ j + 1 ∧ ({a, b, c} : Finset ℕ) = {i, i + 1, r}) ∨
       (∃ r < n - 1, r ≠ i ∧ r ≠ i + 1 ∧ r ≠ j ∧ r ≠ j + 1 ∧ ({a, b, c} : Finset ℕ) = {j, j + 1, r}) ∨
       (∃ r, i + 1 < r ∧ r < j ∧ ({a, b, c} : Finset ℕ) = {i + 1, r, j}))) := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hN
  simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_image,
    Finset.mem_insert, Finset.mem_singleton] at hx hy
  obtain ⟨hxT, hxW⟩ := hx
  obtain ⟨hyT, hyW⟩ := hy
  have hW : ∀ z, ((z = i ∨ z = j) ∨ ∃ r, (r = i ∨ r = j) ∧ r + 1 = z) →
      z = i ∨ z = i + 1 ∨ z = j ∨ z = j + 1 := by
    intro z hz
    rcases hz with (rfl | rfl) | ⟨r, rfl | rfl, rfl⟩ <;> omega
  have hx' := hW x hxW
  have hy' := hW y hyW
  clear hxW hyW hW hN
  have hpair :
      ((a = i ∨ a = i + 1 ∨ a = j ∨ a = j + 1) ∧ (b = i ∨ b = i + 1 ∨ b = j ∨ b = j + 1)) ∨
      ((a = i ∨ a = i + 1 ∨ a = j ∨ a = j + 1) ∧ (c = i ∨ c = i + 1 ∨ c = j ∨ c = j + 1)) ∨
      ((b = i ∨ b = i + 1 ∨ b = j ∨ b = j + 1) ∧ (c = i ∨ c = i + 1 ∨ c = j ∨ c = j + 1)) := by
    rcases hxT with rfl | rfl | rfl <;> rcases hyT with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact Or.inl ⟨hx', hy'⟩
    · exact Or.inr (Or.inl ⟨hx', hy'⟩)
    · exact Or.inl ⟨hy', hx'⟩
    · exact absurd rfl hxy
    · exact Or.inr (Or.inr ⟨hx', hy'⟩)
    · exact Or.inr (Or.inl ⟨hy', hx'⟩)
    · exact Or.inr (Or.inr ⟨hy', hx'⟩)
    · exact absurd rfl hxy
  clear hxT hyT hx' hy' hxy x y
  rcases hpair with ⟨ha, hb⟩ | ⟨ha, hc'⟩ | ⟨hb, hc'⟩
  · rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb
    · omega
    · by_cases hji : j = i + 1
      · left; left; exact ⟨ha.symm, by omega⟩
      · by_cases hcj : c = j
        · right; left; right; right; left; exact ⟨ha.symm, hcj.symm⟩
        · by_cases hcj1 : c = j + 1
          · left; right; left; exact ⟨ha.symm, hcj1.symm⟩
          · right; right; right; refine ⟨by omega, Or.inl ⟨c, hc, by omega, by omega, hcj, hcj1, ?_⟩⟩
            rw [ha, hb]
    · left; left; exact ⟨ha.symm, hb.symm⟩
    · right; left; right; left; exact ⟨ha.symm, hb.symm⟩
    · omega
    · omega
    · right; left; left; exact ⟨ha.symm, hb.symm⟩
    · right; right; left; left; exact ⟨ha.symm, hb.symm⟩
    · omega
    · omega
    · omega
    · by_cases hji : j = i + 1
      · right; right; left; left; exact ⟨by omega, by omega⟩
      · right; right; right; refine ⟨by omega, Or.inr (Or.inl ⟨c, hc, by omega, by omega, by omega, by omega, ?_⟩)⟩
        rw [ha, hb]
    · omega
    · omega
    · omega
    · omega
  · rcases ha with ha | ha | ha | ha <;> rcases hc' with hc' | hc' | hc' | hc'
    · omega
    · omega
    · right; left; right; right; left; exact ⟨ha.symm, hc'.symm⟩
    · left; right; left; exact ⟨ha.symm, hc'.symm⟩
    · omega
    · omega
    · right; right; right; refine ⟨by omega, Or.inr (Or.inr ⟨b, by omega, by omega, ?_⟩)⟩
      rw [ha, hc']
    · right; left; right; right; right; left; exact ⟨ha.symm, hc'.symm⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
  · rcases hb with hb | hb | hb | hb <;> rcases hc' with hc' | hc' | hc' | hc'
    · omega
    · by_cases hji : j = i + 1
      · right; right; left; right; exact ⟨hb.symm, by omega⟩
      · right; right; right; refine ⟨by omega, Or.inl ⟨a, by omega, by omega, by omega, by omega, by omega, ?_⟩⟩
        rw [hb, hc']; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    · right; right; left; right; exact ⟨hb.symm, hc'.symm⟩
    · right; left; right; right; right; right; left; exact ⟨hb.symm, hc'.symm⟩
    · omega
    · omega
    · right; left; right; right; right; right; right; exact ⟨hb.symm, hc'.symm⟩
    · left; right; right; exact ⟨hb.symm, hc'.symm⟩
    · omega
    · omega
    · omega
    · by_cases hji : j = i + 1
      · left; right; right; exact ⟨by omega, by omega⟩
      · by_cases hai : a = i
        · left; right; left; exact ⟨hai.symm, hc'.symm⟩
        · by_cases hai1 : a = i + 1
          · right; left; left; exact ⟨hai1.symm, hb.symm⟩
          · right; right; right; refine ⟨by omega, Or.inr (Or.inl ⟨a, by omega, hai, hai1, by omega, by omega, ?_⟩)⟩
            rw [hb, hc']; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    · omega
    · omega
    · omega
    · omega

private lemma rule_out_bad (h1 : H1) {n a b c i j : ℕ} (hn : 10 ≤ n)
    (hab : a < b) (hbc : b < c) (hc : c < n - 1)
    (hij : i < j) (hj : j < n - 2)
    (hN : Near ({i, j} : Finset ℕ) (true, {a, b, c}))
    {P : Finset (Finset ℕ)} (hqP : ({i, j} : Finset ℕ) ∈ P)
    {d : Vertex n {(true, {a, b, c}), (false, {a, b, c})} P →
         Vertex n {(true, {a, b, c}), (false, {a, b, c})} P → ℕ}
    {b0 : Vertex n {(true, {a, b, c}), (false, {a, b, c})} P → ℕ → Bool}
    (hG : Good (Kn n) d b0) (hQ : QuietSig b0) (hM : MovingSig b0) :
    Center a b c i j ∨ Outer a b c i j ∨ Extra a b c i j := by
  rcases classify_11 hab hbc hc hij hj hN with h | h | h | ⟨hij2, hbad⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exfalso
    obtain ⟨d1, b1, hG1, hQ1, hM1⟩ :=
      restrict_cfg (Finset.singleton_subset_iff.mpr hqP) hG hQ hM
    rcases hbad with ⟨r, hr, h1', h2', h3', h4', hTeq⟩ | ⟨r, hr, h1', h2', h3', h4', hTeq⟩ | ⟨r, h1', h2', hTeq⟩
    · exact h1 hn i j r {a, b, c} hij2 hj hr (Or.inl ⟨h1', h2', h3', h4', hTeq⟩) d1 b1 hG1 hQ1 hM1
    · have hP_mem : ∀ q ∈ ({{i, j}} : Finset (Finset ℕ)), q.card = 2 ∧ ∀ z ∈ q, z ≤ n - 3 := by
        intro q hq
        rw [Finset.mem_singleton] at hq
        subst hq
        refine ⟨Finset.card_pair (by omega), fun z hz => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        omega
      let T' : Finset ℕ := {n - 3 - j, n - 3 - j + 1, n - 2 - r}
      have hT_refl : reflT n ({a, b, c} : Finset ℕ) = T' := by
        rw [hTeq, reflT_triple]
        dsimp only [T']
        ext z
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      have hE' : ({(true, ({a, b, c} : Finset ℕ)), (false, {a, b, c})} : Finset Class).image (reflC n) =
          {(true, T'), (false, T')} := by
        ext x
        simp only [reflC, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨y, rfl | rfl, rfl⟩
          · left; exact Prod.ext rfl hT_refl
          · right; exact Prod.ext rfl hT_refl
        · rintro (rfl | rfl)
          · exact ⟨(true, {a, b, c}), Or.inl rfl, Prod.ext rfl hT_refl⟩
          · exact ⟨(false, {a, b, c}), Or.inr rfl, Prod.ext rfl hT_refl⟩
      have hP' : ({{i, j}} : Finset (Finset ℕ)).image (reflQ n) = {{n - 3 - j, n - 3 - i}} := by
        rw [Finset.image_singleton, reflQ_pair]
      obtain ⟨d2, b2, hG2, hQ2, hM2⟩ := reflect_cfg hn hP_mem hE' hP' hG1 hQ1 hM1
      exact h1 hn (n - 3 - j) (n - 3 - i) (n - 2 - r) T' (by omega) (by omega) (by omega)
        (Or.inl ⟨by omega, by omega, by omega, by omega, rfl⟩) d2 b2 hG2 hQ2 hM2
    · exact h1 hn i j r {a, b, c} hij2 hj (by omega) (Or.inr ⟨h1', h2', hTeq⟩) d1 b1 hG1 hQ1 hM1

private lemma reflect_two {n a b c i1 j1 i2 j2 : ℕ} (hn : 10 ≤ n)
    (_hab : a < b) (_hbc : b < c) (_hc : c < n - 1)
    (h1 : i1 < j1) (hj1 : j1 < n - 2) (h2 : i2 < j2) (hj2 : j2 < n - 2)
    {d : Vertex n {(true, {a, b, c}), (false, {a, b, c})} {{i1, j1}, {i2, j2}} →
         Vertex n {(true, {a, b, c}), (false, {a, b, c})} {{i1, j1}, {i2, j2}} → ℕ}
    {b0 : Vertex n {(true, {a, b, c}), (false, {a, b, c})} {{i1, j1}, {i2, j2}} → ℕ → Bool}
    (hG : Good (Kn n) d b0) (hQ : QuietSig b0) (hM : MovingSig b0) :
    ∃ (d' : Vertex n {(true, {n - 2 - c, n - 2 - b, n - 2 - a}), (false, {n - 2 - c, n - 2 - b, n - 2 - a})}
        {{n - 3 - j1, n - 3 - i1}, {n - 3 - j2, n - 3 - i2}} →
        Vertex n {(true, {n - 2 - c, n - 2 - b, n - 2 - a}), (false, {n - 2 - c, n - 2 - b, n - 2 - a})}
        {{n - 3 - j1, n - 3 - i1}, {n - 3 - j2, n - 3 - i2}} → ℕ)
      (b' : Vertex n {(true, {n - 2 - c, n - 2 - b, n - 2 - a}), (false, {n - 2 - c, n - 2 - b, n - 2 - a})}
        {{n - 3 - j1, n - 3 - i1}, {n - 3 - j2, n - 3 - i2}} → ℕ → Bool),
      Good (Kn n) d' b' ∧ QuietSig b' ∧ MovingSig b' := by
  have hP_mem : ∀ q ∈ ({{i1, j1}, {i2, j2}} : Finset (Finset ℕ)), q.card = 2 ∧ ∀ z ∈ q, z ≤ n - 3 := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · refine ⟨Finset.card_pair (by omega), fun z hz => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz; omega
    · refine ⟨Finset.card_pair (by omega), fun z hz => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz; omega
  have hE' : ({(true, ({a, b, c} : Finset ℕ)), (false, {a, b, c})} : Finset Class).image (reflC n) =
      {(true, {n - 2 - c, n - 2 - b, n - 2 - a}), (false, {n - 2 - c, n - 2 - b, n - 2 - a})} := by
    ext x
    simp only [reflC, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨y, rfl | rfl, rfl⟩
      · left; exact Prod.ext rfl reflT_triple
      · right; exact Prod.ext rfl reflT_triple
    · rintro (rfl | rfl)
      · exact ⟨(true, {a, b, c}), Or.inl rfl, Prod.ext rfl reflT_triple⟩
      · exact ⟨(false, {a, b, c}), Or.inr rfl, Prod.ext rfl reflT_triple⟩
  have hP' : ({{i1, j1}, {i2, j2}} : Finset (Finset ℕ)).image (reflQ n) =
      {{n - 3 - j1, n - 3 - i1}, {n - 3 - j2, n - 3 - i2}} := by
    rw [Finset.image_insert, Finset.image_singleton, reflQ_pair, reflQ_pair]
  exact reflect_cfg hn hP_mem hE' hP' hG hQ hM

private lemma center_refl {n a b c i j : ℕ} (hab : a < b) (_hbc : b < c) (_hc : c < n - 1)
    (hij : i < j) (hj : j < n - 2) (h : Center a b c i j) :
    Center (n - 2 - c) (n - 2 - b) (n - 2 - a) (n - 3 - j) (n - 3 - i) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inl ⟨by omega, by omega⟩

private lemma outer_refl {n a b c i j : ℕ} (hab : a < b) (hbc : b < c) (_hc : c < n - 1)
    (hij : i < j) (hj : j < n - 2) (h : Outer a b c i j) :
    Outer (n - 2 - c) (n - 2 - b) (n - 2 - a) (n - 3 - j) (n - 3 - i) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inl ⟨by omega, by omega⟩

private lemma extra_refl {n a b c i j : ℕ} (hab : a < b) (hbc : b < c) (_hc : c < n - 1)
    (_hij : i < j) (hj : j < n - 2) (h : Extra a b c i j) :
    Extra (n - 2 - c) (n - 2 - b) (n - 2 - a) (n - 3 - j) (n - 3 - i) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inl ⟨by omega, by omega⟩

private lemma kill_extra (h2 : H2) {n a b c i1 j1 i2 j2 : ℕ} (hn : 10 ≤ n)
    (hab : a < b) (hbc : b < c) (hc : c < n - 1)
    (hi1 : i1 < j1) (hj1 : j1 < n - 2) (hi2 : i2 < j2) (hj2 : j2 < n - 2)
    (hne : ({i1, j1} : Finset ℕ) ≠ {i2, j2})
    (he1 : Extra a b c i1 j1) (hp2 : Center a b c i2 j2 ∨ Outer a b c i2 j2 ∨ Extra a b c i2 j2)
    {P : Finset (Finset ℕ)} (hsub : ({{i1, j1}, {i2, j2}} : Finset (Finset ℕ)) ⊆ P)
    {d : Vertex n {(true, {a, b, c}), (false, {a, b, c})} P →
         Vertex n {(true, {a, b, c}), (false, {a, b, c})} P → ℕ}
    {b0 : Vertex n {(true, {a, b, c}), (false, {a, b, c})} P → ℕ → Bool}
    (hG : Good (Kn n) d b0) (hQ : QuietSig b0) (hM : MovingSig b0) : False := by
  obtain ⟨d1, b1, hG1, hQ1, hM1⟩ := restrict_cfg hsub hG hQ hM
  have hne' := pair_ne_iff hne
  rcases he1 with ⟨ea, eb⟩ | ⟨eb, ec⟩
  · exact h2 hn a b c i1 j1 i2 j2 hab hbc hc hi1 hj1 hi2 hj2 hne' ea eb hp2 d1 b1 hG1 hQ1 hM1
  · obtain ⟨d2, b2, hG2, hQ2, hM2⟩ := reflect_two hn hab hbc hc hi1 hj1 hi2 hj2 hG1 hQ1 hM1
    refine h2 hn (n - 2 - c) (n - 2 - b) (n - 2 - a) (n - 3 - j1) (n - 3 - i1) (n - 3 - j2) (n - 3 - i2)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by intro h; rw [Prod.mk.injEq] at h; exact hne' (Prod.ext (by omega) (by omega)))
      (by omega) (by omega) ?_ d2 b2 hG2 hQ2 hM2
    rcases hp2 with h | h | h
    · exact Or.inl (center_refl hab hbc hc hi2 hj2 h)
    · exact Or.inr (Or.inl (outer_refl hab hbc hc hi2 hj2 h))
    · exact Or.inr (Or.inr (extra_refl hab hbc hc hi2 hj2 h))

private lemma kill_center (h3 : H3) {n a b c i1 j1 i2 j2 : ℕ} (hn : 10 ≤ n)
    (hab : a < b) (hbc : b < c) (hc : c < n - 1)
    (hi1 : i1 < j1) (hj1 : j1 < n - 2) (hi2 : i2 < j2) (hj2 : j2 < n - 2)
    (hne : ({i1, j1} : Finset ℕ) ≠ {i2, j2})
    (hc1 : Center a b c i1 j1) (hp2 : Center a b c i2 j2 ∨ Outer a b c i2 j2)
    {P : Finset (Finset ℕ)} (hsub : ({{i1, j1}, {i2, j2}} : Finset (Finset ℕ)) ⊆ P)
    {d : Vertex n {(true, {a, b, c}), (false, {a, b, c})} P →
         Vertex n {(true, {a, b, c}), (false, {a, b, c})} P → ℕ}
    {b0 : Vertex n {(true, {a, b, c}), (false, {a, b, c})} P → ℕ → Bool}
    (hG : Good (Kn n) d b0) (hQ : QuietSig b0) (hM : MovingSig b0) : False := by
  obtain ⟨d1, b1, hG1, hQ1, hM1⟩ := restrict_cfg hsub hG hQ hM
  have hne' := pair_ne_iff hne
  rcases hc1 with h1 | h1 | ⟨eb, ec⟩
  · exact h3 hn a b c i1 j1 i2 j2 hab hbc hc hi1 hj1 hi2 hj2 hne' (Or.inl h1) hp2 d1 b1 hG1 hQ1 hM1
  · exact h3 hn a b c i1 j1 i2 j2 hab hbc hc hi1 hj1 hi2 hj2 hne' (Or.inr h1) hp2 d1 b1 hG1 hQ1 hM1
  · obtain ⟨d2, b2, hG2, hQ2, hM2⟩ := reflect_two hn hab hbc hc hi1 hj1 hi2 hj2 hG1 hQ1 hM1
    refine h3 hn (n - 2 - c) (n - 2 - b) (n - 2 - a) (n - 3 - j1) (n - 3 - i1) (n - 3 - j2) (n - 3 - i2)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by intro h; rw [Prod.mk.injEq] at h; exact hne' (Prod.ext (by omega) (by omega)))
      (Or.inl ⟨by omega, by omega⟩) ?_ d2 b2 hG2 hQ2 hM2
    rcases hp2 with h | h
    · exact Or.inl (center_refl hab hbc hc hi2 hj2 h)
    · exact Or.inr (outer_refl hab hbc hc hi2 hj2 h)

private lemma kill_outer (h4 : H4) {n a b c i1 j1 i2 j2 : ℕ} (hn : 10 ≤ n)
    (hab : a < b) (hbc : b < c) (hc : c < n - 1)
    (hi1 : i1 < j1) (hj1 : j1 < n - 2) (hi2 : i2 < j2) (hj2 : j2 < n - 2)
    (hne : ({i1, j1} : Finset ℕ) ≠ {i2, j2})
    (ho1 : Outer a b c i1 j1) (ho2 : Outer a b c i2 j2)
    {P : Finset (Finset ℕ)} (hsub : ({{i1, j1}, {i2, j2}} : Finset (Finset ℕ)) ⊆ P)
    {d : Vertex n {(true, {a, b, c}), (false, {a, b, c})} P →
         Vertex n {(true, {a, b, c}), (false, {a, b, c})} P → ℕ}
    {b0 : Vertex n {(true, {a, b, c}), (false, {a, b, c})} P → ℕ → Bool}
    (hG : Good (Kn n) d b0) (hQ : QuietSig b0) (hM : MovingSig b0) : False := by
  obtain ⟨d1, b1, hG1, hQ1, hM1⟩ := restrict_cfg hsub hG hQ hM
  have hne' := pair_ne_iff hne
  rcases ho1 with h1 | h1 | h1 | h1 | h1 | h1
  · exact h4 hn a b c i1 j1 i2 j2 hab hbc hc hi1 hj1 hi2 hj2 hne' (Or.inl h1) ho2 d1 b1 hG1 hQ1 hM1
  · exact h4 hn a b c i1 j1 i2 j2 hab hbc hc hi1 hj1 hi2 hj2 hne' (Or.inr (Or.inl h1)) ho2 d1 b1 hG1 hQ1 hM1
  · exact h4 hn a b c i1 j1 i2 j2 hab hbc hc hi1 hj1 hi2 hj2 hne' (Or.inr (Or.inr h1)) ho2 d1 b1 hG1 hQ1 hM1
  · obtain ⟨d2, b2, hG2, hQ2, hM2⟩ := reflect_two hn hab hbc hc hi1 hj1 hi2 hj2 hG1 hQ1 hM1
    exact h4 hn (n - 2 - c) (n - 2 - b) (n - 2 - a) (n - 3 - j1) (n - 3 - i1) (n - 3 - j2) (n - 3 - i2)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by intro h; rw [Prod.mk.injEq] at h; exact hne' (Prod.ext (by omega) (by omega)))
      (Or.inr (Or.inr ⟨by omega, by omega⟩)) (outer_refl hab hbc hc hi2 hj2 ho2) d2 b2 hG2 hQ2 hM2
  · obtain ⟨d2, b2, hG2, hQ2, hM2⟩ := reflect_two hn hab hbc hc hi1 hj1 hi2 hj2 hG1 hQ1 hM1
    exact h4 hn (n - 2 - c) (n - 2 - b) (n - 2 - a) (n - 3 - j1) (n - 3 - i1) (n - 3 - j2) (n - 3 - i2)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by intro h; rw [Prod.mk.injEq] at h; exact hne' (Prod.ext (by omega) (by omega)))
      (Or.inr (Or.inl ⟨by omega, by omega⟩)) (outer_refl hab hbc hc hi2 hj2 ho2) d2 b2 hG2 hQ2 hM2
  · obtain ⟨d2, b2, hG2, hQ2, hM2⟩ := reflect_two hn hab hbc hc hi1 hj1 hi2 hj2 hG1 hQ1 hM1
    exact h4 hn (n - 2 - c) (n - 2 - b) (n - 2 - a) (n - 3 - j1) (n - 3 - i1) (n - 3 - j2) (n - 3 - i2)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by intro h; rw [Prod.mk.injEq] at h; exact hne' (Prod.ext (by omega) (by omega)))
      (Or.inl ⟨by omega, by omega⟩) (outer_refl hab hbc hc hi2 hj2 ho2) d2 b2 hG2 hQ2 hM2

end Helpers

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4 n hn T q1 q2 q3 hLT hq1 hq2 hq3 h12 h13 h23 hn1 hn2 hn3
  dsimp only
  intro d b hG hQ hM
  obtain ⟨a, b', c, hab, hbc, hc, hTeq⟩ := hLT
  dsimp only at hTeq
  subst hTeq
  obtain ⟨i1, j1, hi1, hj1, rfl⟩ := pair_unpack hq1
  obtain ⟨i2, j2, hi2, hj2, rfl⟩ := pair_unpack hq2
  have hp1 := rule_out_bad h1 hn hab hbc hc hi1 hj1 hn1 (by simp) hG hQ hM
  have hp2 := rule_out_bad h1 hn hab hbc hc hi2 hj2 hn2 (by simp) hG hQ hM
  have hsub12 : ({{i1, j1}, {i2, j2}} : Finset (Finset ℕ)) ⊆ {{i1, j1}, {i2, j2}, q3} := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  have hsub21 : ({{i2, j2}, {i1, j1}} : Finset (Finset ℕ)) ⊆ {{i1, j1}, {i2, j2}, q3} := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
  rcases hp1 with hc1 | ho1 | he1
  · rcases hp2 with hc2 | ho2 | he2
    · exact kill_center h3 hn hab hbc hc hi1 hj1 hi2 hj2 h12 hc1 (Or.inl hc2) hsub12 hG hQ hM
    · exact kill_center h3 hn hab hbc hc hi1 hj1 hi2 hj2 h12 hc1 (Or.inr ho2) hsub12 hG hQ hM
    · exact kill_extra h2 hn hab hbc hc hi2 hj2 hi1 hj1 h12.symm he2 (Or.inl hc1) hsub21 hG hQ hM
  · rcases hp2 with hc2 | ho2 | he2
    · exact kill_center h3 hn hab hbc hc hi2 hj2 hi1 hj1 h12.symm hc2 (Or.inr ho1) hsub21 hG hQ hM
    · exact kill_outer h4 hn hab hbc hc hi1 hj1 hi2 hj2 h12 ho1 ho2 hsub12 hG hQ hM
    · exact kill_extra h2 hn hab hbc hc hi2 hj2 hi1 hj1 h12.symm he2 (Or.inr (Or.inl ho1)) hsub21 hG hQ hM
  · exact kill_extra h2 hn hab hbc hc hi1 hj1 hi2 hj2 h12 he1 hp2 hsub12 hG hQ hM

end OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1
