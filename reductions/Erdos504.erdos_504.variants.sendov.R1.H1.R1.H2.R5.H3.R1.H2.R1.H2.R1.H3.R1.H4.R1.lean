import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/-!
Split the Hall-minimal deficient family case (`2 < P.card`, `P.card = E.card + 1`) by
family size and the sign/triple structure of the empty classes `E`, using negation symmetry.

Proved here:
1. Negation symmetry on `Vertex n E P`: flipping every sign `s -> !s`, negating every word
   `b x t -> !(b x t)`, and reversing every direction `d x y -> d y x` preserves `Good`,
   `QuietSig`, `MovingSig`, `LegalClass`, `Near`, and Hall matchings. Thus WLOG `E` has at
   least as many `true` classes as `false` classes.
2. Cardinality threshold: `4 <= P.card` together with `(2n - 1) * P.card <= (n - 2)(n - 3) + 3`
   forces `12 <= n` (eliminating `n = 10, 11` from the larger-family branch).
3. Unpacking `P.card = 3` (`E.card = 2`): from degree `>= 2` of each empty class and the
   post-erasure matchings, `P = {q1, q2, q3}` and `E = {c1, c2}` link as a path
   `Near q1 c1`, `Near q2 c1`, `Near q2 c2`, `Near q3 c2` with `c1.1 = true`.

Leaves:
- `H1`: `|P| = 3`, twin empty classes `E = {(true, T), (false, T)}` (all 3 pairs near `T`).
- `H2`: `|P| = 3`, monochromatic `E = {(true, T1), (true, T2)}` with `T1 != T2`.
- `H3`: `|P| = 3`, opposite signs with distinct triples `E = {(true, T1), (false, T2)}`, `T1 != T2`.
- `H4`: `|P| >= 4`, `n >= 12`, with `#false <= #true` in `E`.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1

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

private abbrev Good {V : Type*} (K : ℕ) (d : V → V → ℕ) (b : V → ℕ → Bool) : Prop :=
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

def H1 : Prop :=
  ∀ {n : ℕ}, 10 ≤ n →
    ∀ (T q1 q2 q3 : Finset ℕ),
    LegalClass n (true, T) →
    q1 ∈ (Finset.range (n - 2)).powersetCard 2 →
    q2 ∈ (Finset.range (n - 2)).powersetCard 2 →
    q3 ∈ (Finset.range (n - 2)).powersetCard 2 →
    q1 ≠ q2 → q1 ≠ q3 → q2 ≠ q3 →
    Near q1 (true, T) → Near q2 (true, T) → Near q3 (true, T) →
    let E : Finset Class := {(true, T), (false, T)}
    let P : Finset (Finset ℕ) := {q1, q2, q3}
    ∀ (d : Vertex n E P → Vertex n E P → ℕ) (b : Vertex n E P → ℕ → Bool),
      Good (Kn n) d b → QuietSig b → MovingSig b → False

def H2 : Prop :=
  ∀ {n : ℕ}, 10 ≤ n →
    ∀ (T1 T2 q1 q2 q3 : Finset ℕ),
    T1 ≠ T2 →
    LegalClass n (true, T1) → LegalClass n (true, T2) →
    q1 ∈ (Finset.range (n - 2)).powersetCard 2 →
    q2 ∈ (Finset.range (n - 2)).powersetCard 2 →
    q3 ∈ (Finset.range (n - 2)).powersetCard 2 →
    q1 ≠ q2 → q1 ≠ q3 → q2 ≠ q3 →
    Near q1 (true, T1) → Near q2 (true, T1) → Near q2 (true, T2) → Near q3 (true, T2) →
    let E : Finset Class := {(true, T1), (true, T2)}
    let P : Finset (Finset ℕ) := {q1, q2, q3}
    ∀ (d : Vertex n E P → Vertex n E P → ℕ) (b : Vertex n E P → ℕ → Bool),
      Good (Kn n) d b → QuietSig b → MovingSig b → False

def H3 : Prop :=
  ∀ {n : ℕ}, 10 ≤ n →
    ∀ (T1 T2 q1 q2 q3 : Finset ℕ),
    T1 ≠ T2 →
    LegalClass n (true, T1) → LegalClass n (false, T2) →
    q1 ∈ (Finset.range (n - 2)).powersetCard 2 →
    q2 ∈ (Finset.range (n - 2)).powersetCard 2 →
    q3 ∈ (Finset.range (n - 2)).powersetCard 2 →
    q1 ≠ q2 → q1 ≠ q3 → q2 ≠ q3 →
    Near q1 (true, T1) → Near q2 (true, T1) → Near q2 (false, T2) → Near q3 (false, T2) →
    let E : Finset Class := {(true, T1), (false, T2)}
    let P : Finset (Finset ℕ) := {q1, q2, q3}
    ∀ (d : Vertex n E P → Vertex n E P → ℕ) (b : Vertex n E P → ℕ → Bool),
      Good (Kn n) d b → QuietSig b → MovingSig b → False

def H4 : Prop :=
  ∀ {n : ℕ}, 12 ≤ n →
    (∀ m M, 9 ≤ m → m < n → 2 * (m - 1).choose 3 + (m - 2).choose 2 < M →
      ∀ (d : Fin M → Fin M → ℕ) b, ¬ Good (Kn m) d b) →
    ∀ (E : Finset Class) (P : Finset (Finset ℕ)), 3 < P.card → P.card = E.card + 1 →
    (E.filter (fun c => c.1 = false)).card ≤ (E.filter (fun c => c.1 = true)).card →
    Kn n * P.card ≤ (n - 2) * (n - 3) + 3 → P ⊆ (Finset.range (n - 2)).powersetCard 2 →
    (∀ c ∈ E, LegalClass n c ∧ ∃ q ∈ P, ∃ r ∈ P, q ≠ r ∧ Near q c ∧ Near r c) →
    (∀ q ∈ P, ∃ f : ↥(P.erase q) → Class, Function.Injective f ∧
      ∀ p, f p ∈ E ∧ Near p.1 (f p)) →
    ∀ (d : Vertex n E P → Vertex n E P → ℕ) (b : Vertex n E P → ℕ → Bool),
      Good (Kn n) d b → QuietSig b → MovingSig b → False

section Helpers

private def flipC (c : Class) : Class := (!c.1, c.2)

private lemma flipC_invol (c : Class) : flipC (flipC c) = c := by
  rcases c with ⟨s, T⟩
  simp [flipC]

private lemma flipC_inj : Function.Injective flipC :=
  Function.Involutive.injective flipC_invol

private lemma turn_shift {K p q p' q' : ℕ}
    (hp : p < 2 * K) (hq : q < 2 * K) (hp' : p' < 2 * K) (hq' : q' < 2 * K)
    (ep : p' + K = p ∨ p + K = p') (eq : q' + K = q ∨ q + K = q') :
    (if p' ≤ q' then q' - p' else q' + 2 * K - p') =
      (if p ≤ q then q - p else q + 2 * K - p) := by
  split_ifs <;> omega

private lemma neg_cfg {n : ℕ} {E : Finset Class} {P : Finset (Finset ℕ)}
    {d : Vertex n E P → Vertex n E P → ℕ} {b : Vertex n E P → ℕ → Bool}
    (hG : Good (Kn n) d b) (hQ : QuietSig b) (hM : MovingSig b) :
    let E' := E.image flipC
    ∃ (d' : Vertex n E' P → Vertex n E' P → ℕ) (b' : Vertex n E' P → ℕ → Bool),
      Good (Kn n) d' b' ∧ QuietSig b' ∧ MovingSig b' := by
  intro E'
  have hmem : ∀ c : Class, c ∉ E' → flipC c ∉ E := by
    intro c hc hf
    exact hc (Finset.mem_image.mpr ⟨flipC c, hf, flipC_invol c⟩)
  let sw : Vertex n E' P → Vertex n E P := fun v =>
    match v with
    | .inl ⟨c, h1, h2, h3⟩ => .inl ⟨flipC c, h1, hmem c h2, h3⟩
    | .inr ⟨s, q⟩ => .inr ⟨!s, q⟩
  have hsw : Function.Injective sw := by
    intro x y hxy
    rcases x with ⟨cx, hx1, hx2, hx3⟩ | ⟨sx, qx⟩ <;> rcases y with ⟨cy, hy1, hy2, hy3⟩ | ⟨sy, qy⟩
    · dsimp only [sw] at hxy
      have h1 : flipC cx = flipC cy := Subtype.mk.inj (Sum.inl.inj hxy)
      exact congrArg Sum.inl (Subtype.ext (flipC_inj h1))
    · cases hxy
    · cases hxy
    · dsimp only [sw] at hxy
      have h1 := Prod.mk.inj (Sum.inr.inj hxy)
      have hs' : sx = sy := by
        have hns := h1.1
        cases sx <;> cases sy <;> first | rfl | cases hns
      exact congrArg Sum.inr (Prod.ext hs' h1.2)
  let d' : Vertex n E' P → Vertex n E' P → ℕ := fun x y => d (sw y) (sw x)
  let b' : Vertex n E' P → ℕ → Bool := fun x t => !(b (sw x) t)
  obtain ⟨bd, rev, tri, anti, isl, fit, gr⟩ := hG
  refine ⟨d', b', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x y hxy
    exact bd (sw y) (sw x) (hsw.ne hxy.symm)
  · intro x y hxy
    exact rev (sw y) (sw x) (hsw.ne hxy.symm)
  · intro x y z hxy hyz hxz
    have hx' : sw x ≠ sw y := hsw.ne hxy
    have hy' : sw y ≠ sw z := hsw.ne hyz
    have hz' : sw x ≠ sw z := hsw.ne hxz
    have h1 := turn_shift (bd _ _ hx') (bd _ _ hy') (bd _ _ hx'.symm) (bd _ _ hy'.symm)
      (rev _ _ hx') (rev _ _ hy')
    have h2 := turn_shift (bd _ _ hy') (bd _ _ hz'.symm) (bd _ _ hy'.symm) (bd _ _ hz')
      (rev _ _ hy') (rev _ _ hz'.symm)
    have h3 := turn_shift (bd _ _ hz'.symm) (bd _ _ hx') (bd _ _ hz') (bd _ _ hx'.symm)
      (rev _ _ hz'.symm) (rev _ _ hx')
    dsimp only [d']
    rw [h1, h2, h3]
    exact tri (sw x) (sw y) (sw z) hx' hy' hz'
  · intro x t
    simp only [b', anti (sw x) t]
  · intro x t ht
    simp only [b', ne_eq, Bool.not_inj_iff] at ht ⊢
    exact isl (sw x) t ht
  · intro x y hxy
    have hne : sw x ≠ sw y := hsw.ne hxy
    have ⟨hf1, hf2⟩ := fit (sw x) (sw y) hne
    rcases rev (sw x) (sw y) hne with hr | hr
    · have a1 := anti (sw x) (d (sw y) (sw x))
      have a2 := anti (sw x) (d (sw y) (sw x) + 1)
      rw [hr, hf1] at a1
      rw [show d (sw y) (sw x) + 1 + Kn n = d (sw y) (sw x) + Kn n + 1 by omega, hr, hf2] at a2
      simp only [b', d', Bool.not_eq_true']
      exact ⟨by cases h : b (sw x) (d (sw y) (sw x)) <;> rw [h] at a1 <;> cases a1 <;> rfl,
             by cases h : b (sw x) (d (sw y) (sw x) + 1) <;> rw [h] at a2 <;> cases a2 <;> rfl⟩
    · have a1 := anti (sw x) (d (sw x) (sw y))
      have a2 := anti (sw x) (d (sw x) (sw y) + 1)
      rw [hr, hf1] at a1
      rw [show d (sw x) (sw y) + 1 + Kn n = d (sw x) (sw y) + Kn n + 1 by omega, hr, hf2] at a2
      simp only [b', d', a1, a2, Bool.not_not, and_self]
  · intro x
    have := gr (sw x)
    convert this using 2
    ext t
    simp only [b', Finset.mem_filter, Finset.mem_range, ne_eq, Bool.not_inj_iff]
  · rintro ⟨c, h1, h2, h3⟩
    have ⟨q0, qm⟩ := hQ ⟨flipC c, h1, hmem c h2, h3⟩
    refine ⟨?_, ?_⟩
    · dsimp only [b', sw]
      rw [q0]
      simp only [flipC, Bool.not_not]
    · intro m hm
      dsimp only [b', sw]
      rw [qm m hm]
      dsimp only [flipC, Sig]
      cases c.1 <;> cases decide (Odd (c.2.filter (fun i => i < m)).card) <;> rfl
  · rintro ⟨s, q⟩
    have ⟨m0, m1, mm⟩ := hM ⟨!s, q⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [b', sw, m0, Bool.not_not]
    · simp only [b', sw, m1, Bool.not_not]
    · intro m hm
      simp only [b', sw, mm m hm, Sig]
      cases s <;> cases decide (Odd (q.1.filter (fun i => i < m)).card) <;> rfl

private lemma filter_flipC (E : Finset Class) (s : Bool) :
    ((E.image flipC).filter (fun c => c.1 = s)).card =
      (E.filter (fun c => c.1 = !s)).card := by
  have heq : (E.image flipC).filter (fun c => c.1 = s) =
      (E.filter (fun c => c.1 = !s)).image flipC := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨xb, xT⟩, hx, rfl⟩, hs⟩
      refine ⟨(xb, xT), ⟨hx, ?_⟩, rfl⟩
      dsimp only [flipC] at hs ⊢
      cases xb <;> cases s <;> first | rfl | cases hs
    · rintro ⟨x, ⟨hx, hs⟩, rfl⟩
      refine ⟨⟨x, hx, rfl⟩, ?_⟩
      simp only [flipC, hs, Bool.not_not]
  rw [heq, Finset.card_image_of_injective _ flipC_inj]

private lemma four_implies_twelve {n p : ℕ} (hn : 10 ≤ n) (hp : 4 ≤ p)
    (hcap : Kn n * p ≤ (n - 2) * (n - 3) + 3) : 12 ≤ n := by
  have h4 : (2 * n - 1) * 4 ≤ (n - 2) * (n - 3) + 3 :=
    le_trans (Nat.mul_le_mul_left _ hp) hcap
  by_contra hlt
  have : n = 10 ∨ n = 11 := by omega
  rcases this with rfl | rfl <;> omega

private lemma unpack_three {n : ℕ} {E : Finset Class} {P : Finset (Finset ℕ)}
    (hP3 : P.card = 3) (hE2 : E.card = 2)
    (hbal : (E.filter (fun c => c.1 = false)).card ≤ (E.filter (fun c => c.1 = true)).card)
    (holes : ∀ c ∈ E, LegalClass n c ∧ ∃ q ∈ P, ∃ r ∈ P, q ≠ r ∧ Near q c ∧ Near r c)
    (matchings : ∀ q ∈ P, ∃ f : ↥(P.erase q) → Class, Function.Injective f ∧
      ∀ p, f p ∈ E ∧ Near p.1 (f p)) :
    ∃ (c1 c2 : Class) (q1 q2 q3 : Finset ℕ),
      c1 ≠ c2 ∧ E = {c1, c2} ∧ c1.1 = true ∧
      q1 ≠ q2 ∧ q1 ≠ q3 ∧ q2 ≠ q3 ∧ P = {q1, q2, q3} ∧
      Near q1 c1 ∧ Near q2 c1 ∧ Near q2 c2 ∧ Near q3 c2 := by
  obtain ⟨u, v, huv, hEuv⟩ := Finset.card_eq_two.mp hE2
  have htr : u.1 = true ∨ v.1 = true := by
    by_contra h
    push Not at h
    have hu : u.1 = false := Bool.eq_false_iff.mpr h.1
    have hv : v.1 = false := Bool.eq_false_iff.mpr h.2
    have hf : (E.filter (fun c => c.1 = false)).card = 2 := by
      rw [hEuv, Finset.filter_insert, if_pos hu, Finset.filter_singleton, if_pos hv,
        Finset.card_pair huv]
    have ht : (E.filter (fun c => c.1 = true)).card = 0 := by
      rw [hEuv, Finset.filter_insert, if_neg h.1, Finset.filter_singleton, if_neg h.2,
        Finset.card_empty]
    omega
  obtain ⟨c1, c2, hneE, hEeq, hc1⟩ : ∃ c1 c2, c1 ≠ c2 ∧ E = {c1, c2} ∧ c1.1 = true := by
    rcases htr with hu | hv
    · exact ⟨u, v, huv, hEuv, hu⟩
    · exact ⟨v, u, huv.symm, by rw [hEuv, Finset.pair_comm], hv⟩
  have hc1E : c1 ∈ E := by rw [hEeq]; simp
  have hc2E : c2 ∈ E := by rw [hEeq]; simp
  obtain ⟨-, a1, ha1, b1, hb1, hab1, n_a1, n_b1⟩ := holes c1 hc1E
  obtain ⟨-, a2, ha2, b2, hb2, hab2, n_a2, n_b2⟩ := holes c2 hc2E
  have hinter : ∃ q2, q2 ∈ ({a1, b1} : Finset (Finset ℕ)) ∧ q2 ∈ ({a2, b2} : Finset (Finset ℕ)) := by
    by_contra hdisj
    push Not at hdisj
    have hd : Disjoint ({a1, b1} : Finset (Finset ℕ)) {a2, b2} := by
      rw [Finset.disjoint_left]
      exact hdisj
    have hsub : ({a1, b1} : Finset (Finset ℕ)) ∪ {a2, b2} ⊆ P := by
      intro x hx
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with (rfl | rfl) | (rfl | rfl) <;> assumption
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd, Finset.card_pair hab1, Finset.card_pair hab2, hP3] at hc
    omega
  obtain ⟨q2, hq2_1, hq2_2⟩ := hinter
  obtain ⟨q1, hq1P, hq12, n_q1_1, n_q2_1⟩ : ∃ q1 ∈ P, q1 ≠ q2 ∧ Near q1 c1 ∧ Near q2 c1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq2_1
    rcases hq2_1 with rfl | rfl
    · exact ⟨b1, hb1, hab1.symm, n_b1, n_a1⟩
    · exact ⟨a1, ha1, hab1, n_a1, n_b1⟩
  obtain ⟨q3, hq3P, hq32, n_q3_2, n_q2_2⟩ : ∃ q3 ∈ P, q3 ≠ q2 ∧ Near q3 c2 ∧ Near q2 c2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq2_2
    rcases hq2_2 with rfl | rfl
    · exact ⟨b2, hb2, hab2.symm, n_b2, n_a2⟩
    · exact ⟨a2, ha2, hab2, n_a2, n_b2⟩
  have hq2P : q2 ∈ P := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq2_1
    rcases hq2_1 with rfl | rfl <;> assumption
  by_cases h13 : q1 = q3
  · subst h13
    have hsub : ({q1, q2} : Finset (Finset ℕ)) ⊂ P := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · intro he
        have := congrArg Finset.card he
        rw [Finset.card_pair hq12, hP3] at this
        omega
    obtain ⟨r, hrP, hrnot⟩ := Finset.exists_of_ssubset hsub
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hrnot
    have hr1 : r ≠ q1 := hrnot.1
    have hr2 : r ≠ q2 := hrnot.2
    have hPeq : P = {q1, q2, r} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · rw [Finset.card_insert_of_notMem (by simp [hq12, hr1.symm]),
            Finset.card_pair hr2.symm, hP3]
    obtain ⟨f, -, hf⟩ := matchings q1 hq1P
    have hr_er : r ∈ P.erase q1 := Finset.mem_erase.mpr ⟨hr1, hrP⟩
    obtain ⟨hfE, hfr⟩ := hf ⟨r, hr_er⟩
    rw [hEeq, Finset.mem_insert, Finset.mem_singleton] at hfE
    rcases hfE with hfc | hfc
    · rw [hfc] at hfr
      have hPeq' : P = {r, q2, q1} := by
        rw [hPeq]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      exact ⟨c1, c2, r, q2, q1, hneE, hEeq, hc1, hr2, hr1, hq12.symm, hPeq',
        hfr, n_q2_1, n_q2_2, n_q3_2⟩
    · rw [hfc] at hfr
      exact ⟨c1, c2, q1, q2, r, hneE, hEeq, hc1, hq12, hr1.symm, hr2.symm, hPeq,
        n_q1_1, n_q2_1, n_q2_2, hfr⟩
  · have hPeq : P = {q1, q2, q3} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · rw [Finset.card_insert_of_notMem (by simp [hq12, h13]),
            Finset.card_pair hq32.symm, hP3]
    exact ⟨c1, c2, q1, q2, q3, hneE, hEeq, hc1, hq12, h13, hq32.symm, hPeq,
      n_q1_1, n_q2_1, n_q2_2, n_q3_2⟩

end Helpers

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1_H3_R1.H4 := by
  intro h1 h2 h3 h4 n hn ih E P hPgt hPE hcap hPsub holes matchings d b hG hQ hM
  -- Reduce to the balanced sign case #false <= #true via negation symmetry
  suffices hbal_case :
      ∀ (E : Finset Class), P.card = E.card + 1 →
        (E.filter (fun c => c.1 = false)).card ≤ (E.filter (fun c => c.1 = true)).card →
        (∀ c ∈ E, LegalClass n c ∧ ∃ q ∈ P, ∃ r ∈ P, q ≠ r ∧ Near q c ∧ Near r c) →
        (∀ q ∈ P, ∃ f : ↥(P.erase q) → Class, Function.Injective f ∧
          ∀ p, f p ∈ E ∧ Near p.1 (f p)) →
        ∀ (d : Vertex n E P → Vertex n E P → ℕ) (b : Vertex n E P → ℕ → Bool),
          Good (Kn n) d b → QuietSig b → MovingSig b → False by
    by_cases hb : (E.filter (fun c => c.1 = false)).card ≤ (E.filter (fun c => c.1 = true)).card
    · exact hbal_case E hPE hb holes matchings d b hG hQ hM
    · obtain ⟨d', b', hG', hQ', hM'⟩ := neg_cfg hG hQ hM
      refine hbal_case (E.image flipC) ?_ ?_ ?_ ?_ d' b' hG' hQ' hM'
      · rw [Finset.card_image_of_injective _ flipC_inj]; exact hPE
      · rw [filter_flipC E false, filter_flipC E true]
        exact Nat.le_of_not_le hb
      · intro c hc
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
        exact holes x hx
      · intro q hq
        obtain ⟨f, hinj, hf⟩ := matchings q hq
        refine ⟨fun p => flipC (f p), flipC_inj.comp hinj, fun p => ?_⟩
        exact ⟨Finset.mem_image_of_mem _ (hf p).1, (hf p).2⟩
  clear hG hQ hM d b holes matchings hPE E
  intro E hPE hbal holes matchings d b hG hQ hM
  by_cases hP3 : P.card = 3
  · have hE2 : E.card = 2 := by omega
    obtain ⟨c1, c2, q1, q2, q3, hneE, hEeq, hc1, h12, h13, h23, hPeq, n11, n21, n22, n32⟩ :=
      unpack_three hP3 hE2 hbal holes matchings
    have hq1 : q1 ∈ (Finset.range (n - 2)).powersetCard 2 := hPsub (by rw [hPeq]; simp)
    have hq2 : q2 ∈ (Finset.range (n - 2)).powersetCard 2 := hPsub (by rw [hPeq]; simp)
    have hq3 : q3 ∈ (Finset.range (n - 2)).powersetCard 2 := hPsub (by rw [hPeq]; simp)
    have hl1 : LegalClass n c1 := (holes c1 (by rw [hEeq]; simp)).1
    have hl2 : LegalClass n c2 := (holes c2 (by rw [hEeq]; simp)).1
    subst hEeq hPeq
    rcases c1 with ⟨s1, T1⟩
    rcases c2 with ⟨s2, T2⟩
    dsimp only at hc1
    subst hc1
    cases s2
    · by_cases hT : T1 = T2
      · subst hT
        exact h1 hn T1 q1 q2 q3 hl1 hq1 hq2 hq3 h12 h13 h23 n11 n21 n32 d b hG hQ hM
      · exact h3 hn T1 T2 q1 q2 q3 hT hl1 hl2 hq1 hq2 hq3 h12 h13 h23 n11 n21 n22 n32 d b hG hQ hM
    · have hT : T1 ≠ T2 := fun h => hneE (by rw [h])
      exact h2 hn T1 T2 q1 q2 q3 hT hl1 hl2 hq1 hq2 hq3 h12 h13 h23 n11 n21 n22 n32 d b hG hQ hM
  · have hP4 : 3 < P.card := by omega
    have hn12 : 12 ≤ n := four_implies_twelve hn (by omega) hcap
    exact h4 hn12 ih E P hP4 hPE hbal hcap hPsub holes matchings d b hG hQ hM

end OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1
