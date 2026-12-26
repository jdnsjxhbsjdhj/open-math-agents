import OMAStatements.S_mo_299211

namespace Mo299211Proof

open OMA.S_mo_299211

/-! ## Section 1: Part 1 — Smooth Ample Divisor Positive Theorem -/

section Lefschetz
variable (A : QGradedAlg)

theorem alg_add_zero {k : Nat} (x : A.H k) : A.add x (A.zero k) = x := by
  rw [A.add_comm, A.zero_add]

theorem alg_add_right_neg {k : Nat} (x : A.H k) : A.add x (A.neg x) = A.zero k := by
  rw [A.add_comm, A.add_left_neg]

theorem alg_sub_eq_zero_iff {k : Nat} (x y : A.H k) :
    A.add x (A.neg y) = A.zero k ↔ x = y := by
  constructor
  · intro h
    calc x = A.add x (A.zero k) := (alg_add_zero A x).symm
      _ = A.add x (A.add (A.neg y) y) := by rw [A.add_left_neg]
      _ = A.add (A.add x (A.neg y)) y := (A.add_assoc x (A.neg y) y).symm
      _ = A.add (A.zero k) y := by rw [h]
      _ = y := A.zero_add y
  · intro h; subst h; exact alg_add_right_neg A x

theorem alg_cup_zero_left {p q : Nat} (y : A.H q) : A.cup (A.zero p) y = A.zero (p + q) := by
  have h : A.add (A.cup (A.zero p) y) (A.cup (A.zero p) y) = A.cup (A.zero p) y := by
    rw [← A.cup_add_left, A.zero_add]
  have h1 := congrArg (A.add (A.neg (A.cup (A.zero p) y))) h
  rw [← A.add_assoc, A.add_left_neg, A.zero_add] at h1
  exact h1

theorem alg_cup_neg_left {p q : Nat} (x : A.H p) (y : A.H q) :
    A.cup (A.neg x) y = A.neg (A.cup x y) := by
  have h : A.add (A.cup (A.neg x) y) (A.cup x y) = A.zero (p + q) := by
    rw [← A.cup_add_left, A.add_left_neg, alg_cup_zero_left]
  calc A.cup (A.neg x) y
      = A.add (A.cup (A.neg x) y) (A.zero (p + q)) := (alg_add_zero A _).symm
    _ = A.add (A.cup (A.neg x) y) (A.add (A.cup x y) (A.neg (A.cup x y))) := by rw [alg_add_right_neg]
    _ = A.add (A.add (A.cup (A.neg x) y) (A.cup x y)) (A.neg (A.cup x y)) := (A.add_assoc _ _ _).symm
    _ = A.add (A.zero (p + q)) (A.neg (A.cup x y)) := by rw [h]
    _ = A.neg (A.cup x y) := A.zero_add _

theorem cast_zero {m n : Nat} (h : m = n) :
    cast (congrArg A.H h) (A.zero m) = A.zero n := by
  subst h; rfl

theorem cast_add {m n : Nat} (h : m = n) (x y : A.H m) :
    cast (congrArg A.H h) (A.add x y) = A.add (cast (congrArg A.H h) x) (cast (congrArg A.H h) y) := by
  subst h; rfl

theorem cast_neg {m n : Nat} (h : m = n) (x : A.H m) :
    cast (congrArg A.H h) (A.neg x) = A.neg (cast (congrArg A.H h) x) := by
  subst h; rfl

theorem cast_cup_left {p₁ p₂ q : Nat} (h : p₁ = p₂) (x : A.H p₁) (y : A.H q) :
    A.cup (cast (congrArg A.H h) x) y = cast (congrArg A.H (congrArg (· + q) h)) (A.cup x y) := by
  subst h; rfl

theorem cast_cast_H {a b c : Nat} {h1 : a = b} {h2 : b = c} (x : A.H a) :
    cast (congrArg A.H h2) (cast (congrArg A.H h1) x) = cast (congrArg A.H (h1.trans h2)) x := by
  subst h1; subst h2; rfl

theorem lefschetzPow_congr (L : A.H 2) {k m1 m2 : Nat} (h : m1 = m2) (a : A.H k) :
    lefschetzPow A L m1 a = cast (congrArg A.H (congrArg (fun m => k + 2 * m) h.symm)) (lefschetzPow A L m2 a) := by
  subst h; rfl

theorem lefschetzPow_zero (L : A.H 2) (m k : Nat) :
    lefschetzPow A L m (A.zero k) = A.zero (k + 2 * m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [lefschetzPow]
    rw [ih, alg_cup_zero_left, cast_zero A (by omega)]

theorem lefschetzPow_add (L : A.H 2) (m : Nat) {k : Nat} (x y : A.H k) :
    lefschetzPow A L m (A.add x y) = A.add (lefschetzPow A L m x) (lefschetzPow A L m y) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [lefschetzPow]
    rw [ih, A.cup_add_left, cast_add A (by omega)]

theorem lefschetzPow_neg (L : A.H 2) (m : Nat) {k : Nat} (x : A.H k) :
    lefschetzPow A L m (A.neg x) = A.neg (lefschetzPow A L m x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [lefschetzPow]
    rw [ih, alg_cup_neg_left, cast_neg A (by omega)]

theorem lefschetzPow_cup_L (L : A.H 2) (m : Nat) {k : Nat} (a : A.H k) :
    lefschetzPow A L m (A.cup a L) =
    cast (congrArg A.H (by omega : k + 2 * (m + 1) = (k + 2) + 2 * m))
         (lefschetzPow A L (m + 1) a) := by
  induction m with
  | zero =>
    simp only [lefschetzPow]
    rfl
  | succ m ih =>
    simp only [lefschetzPow]
    rw [ih, cast_cup_left A (by omega)]
    rw [cast_cast, cast_cast]
    rfl

theorem cast_eq_iff {m n : Nat} (h : m = n) (x : A.H m) (y : A.H n) :
    cast (congrArg A.H h) x = y ↔ x = cast (congrArg A.H h.symm) y := by
  subst h; exact Iff.rfl

theorem part1 (N : Nat) (L : A.H 2) (hHL : SatisfiesHardLefschetz A N L) :
    (∀ (k : Nat), k + 2 ≤ N → ∀ x : A.H (k + 2),
      ∃ b : A.H (k + 2), ∃ a : A.H k,
        IsPrimitive A N L (k + 2) b ∧
        x = A.add b (A.cup a L) ∧
        ∀ b' : A.H (k + 2), ∀ a' : A.H k,
          IsPrimitive A N L (k + 2) b' →
          x = A.add b' (A.cup a' L) →
          b' = b ∧ a' = a) ∧
    (∀ (Y_H U_H : Nat → Type 0) (zeroU : ∀ k, U_H k)
       (iPull : ∀ k, A.H k → Y_H k)
       (iPush : ∀ k, Y_H k → A.H (k + 2))
       (jPull : ∀ k, A.H k → U_H k),
      (∀ k, k < 2 → ∀ x : A.H k, jPull k x = zeroU k → x = A.zero k) →
      (∀ k (x : A.H (k + 2)), jPull (k + 2) x = zeroU (k + 2) ↔ ∃ y : Y_H k, iPush k y = x) →
      (∀ k (a : A.H k), iPush k (iPull k a) = A.cup a L) →
      (∀ k, k + 2 ≤ N → ∀ y : Y_H k, ∃ a : A.H k, iPull k a = y) →
      ∀ k, k ≤ N → ∀ b : A.H k,
        IsPrimitive A N L k b → jPull k b = zeroU k → b = A.zero k) := by
  have h1a : ∀ (k : Nat), k + 2 ≤ N → ∀ x : A.H (k + 2),
      ∃ b : A.H (k + 2), ∃ a : A.H k,
        IsPrimitive A N L (k + 2) b ∧
        x = A.add b (A.cup a L) ∧
        ∀ b' : A.H (k + 2), ∀ a' : A.H k,
          IsPrimitive A N L (k + 2) b' →
          x = A.add b' (A.cup a' L) →
          b' = b ∧ a' = a := by
    intro k hk x
    have hkN : k ≤ N := by omega
    have hm : N - (k + 2) + 1 + 1 = N - k := by omega
    have hdim : k + 2 + 2 * (N - (k + 2) + 1) = k + 2 * (N - k) := by omega
    have hHLk := hHL k hkN
    rcases hHLk.2 (cast (congrArg A.H hdim) (lefschetzPow A L (N - (k + 2) + 1) x)) with ⟨a, ha⟩
    have ha' : lefschetzPow A L (N - (k + 2) + 1) (A.cup a L) =
               lefschetzPow A L (N - (k + 2) + 1) x := by
      rw [lefschetzPow_cup_L, lefschetzPow_congr A L hm, ha, cast_cast, cast_cast]
      rfl
    let b := A.add x (A.neg (A.cup a L))
    have hb_prim : IsPrimitive A N L (k + 2) b := by
      refine ⟨hk, ?_⟩
      dsimp only [b]
      rw [lefschetzPow_add, lefschetzPow_neg, ha', alg_add_right_neg]
    have hx_eq : x = A.add b (A.cup a L) := by
      dsimp only [b]
      rw [A.add_assoc, A.add_left_neg, alg_add_zero]
    refine ⟨b, a, hb_prim, hx_eq, ?_⟩
    intro b' a' hb' hx'
    have hpow_eq : lefschetzPow A L (N - (k + 2) + 1) (A.cup a' L) =
                   lefschetzPow A L (N - (k + 2) + 1) (A.cup a L) := by
      have h1 : lefschetzPow A L (N - (k + 2) + 1) x =
                lefschetzPow A L (N - (k + 2) + 1) (A.cup a' L) := by
        rw [hx', lefschetzPow_add, hb'.2, A.zero_add]
      rw [← h1, ha']
    have ha_eq : a' = a := by
      apply hHLk.1
      have h1 := congrArg (cast (congrArg A.H hdim)) hpow_eq
      rw [lefschetzPow_cup_L, lefschetzPow_cup_L, cast_cast, cast_cast,
          lefschetzPow_congr A L hm, lefschetzPow_congr A L hm, cast_cast, cast_cast] at h1
      exact h1
    subst ha_eq
    refine ⟨?_, rfl⟩
    have hsub := congrArg (fun z => A.add z (A.neg (A.cup a' L))) hx'
    rw [A.add_assoc, alg_add_right_neg, alg_add_zero] at hsub
    exact hsub.symm
  refine ⟨h1a, ?_⟩
  intro Y_H U_H zeroU iPull iPush jPull hlow hgysin hproj hWL k hk b hb hjb
  cases k with
  | zero => exact hlow 0 (by omega) b hjb
  | succ k1 =>
    cases k1 with
    | zero => exact hlow 1 (by omega) b hjb
    | succ k' =>
      rcases (hgysin k' b).mp hjb with ⟨y, hy⟩
      rcases hWL k' hk y with ⟨a, ha⟩
      have hb_cup : b = A.cup a L := by rw [← hy, ← ha, hproj]
      rcases h1a k' hk b with ⟨b0, a0, _, _, huniq⟩
      have hzero_prim : IsPrimitive A N L (k' + 2) (A.zero (k' + 2)) :=
        ⟨hk, lefschetzPow_zero A L _ _⟩
      have h1 := huniq b (A.zero k') hb (by rw [alg_cup_zero_left, alg_add_zero])
      have h2 := huniq (A.zero (k' + 2)) a hzero_prim (by rw [A.zero_add, hb_cup])
      rw [h1.1, ← h2.1]

end Lefschetz

/-! ## Section 2: Part 2a–2e — Geometry of `Q_4` and `Y` -/

theorem part2a (x : Fin 6 → Rat) (hx : onQ4 x) : ∃ i : Fin 6, q4Grad x i ≠ 0 := by
  rcases hx.1 with ⟨i, hi⟩
  match i with
  | ⟨0, _⟩ => exact ⟨⟨5, by decide⟩, hi⟩
  | ⟨1, _⟩ => exact ⟨⟨4, by decide⟩, hi⟩
  | ⟨2, _⟩ => exact ⟨⟨3, by decide⟩, hi⟩
  | ⟨3, _⟩ => exact ⟨⟨2, by decide⟩, hi⟩
  | ⟨4, _⟩ => exact ⟨⟨1, by decide⟩, hi⟩
  | ⟨5, _⟩ => exact ⟨⟨0, by decide⟩, hi⟩

theorem part2b : onY ySingPt ∧ ∀ i : Fin 5, yGrad ySingPt i = 0 := by
  refine ⟨⟨⟨⟨0, by decide⟩, by decide⟩, by decide +kernel⟩, by decide⟩ |> fun h => ⟨h, ?_⟩
  intro i
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => rfl

/-! ### Part 2c: Irreducibility of `poly5Y = x_1 x_4 + x_2 x_3` in `ℚ[x_0, ..., x_4]` -/

theorem sumRange_zero (f : Nat → Rat) (n : Nat) (hf : ∀ k, k ≤ n → f k = 0) :
    sumRange f n = 0 := by
  induction n with
  | zero => exact hf 0 (Nat.le_refl 0)
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun t ht => hf t (Nat.le_succ_of_le ht)), hf (k + 1) (Nat.le_refl _), Rat.zero_add]

theorem sumRange_single (f : Nat → Rat) (n j : Nat) (hj : j ≤ n)
    (hf : ∀ k, k ≤ n → k ≠ j → f k = 0) :
    sumRange f n = f j := by
  induction n with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0; rfl
  | succ n ih =>
    simp only [sumRange]
    by_cases hjn : j = n + 1
    · subst hjn
      rw [sumRange_zero f n (fun k hk => hf k (by omega) (by omega)), Rat.zero_add]
    · rw [ih (by omega) (fun k hk hkj => hf k (by omega) hkj),
          hf (n + 1) (Nat.le_refl _) (fun h => hjn h.symm), Rat.add_zero]

/-- Degree-lexicographic strict order on 5-tuples `(a, b, c, d, e)`. -/
def tupleLt (t1 t2 : Nat × Nat × Nat × Nat × Nat) : Prop :=
  let (a1, b1, c1, d1, e1) := t1
  let (a2, b2, c2, d2, e2) := t2
  let s1 := a1 + b1 + c1 + d1 + e1
  let s2 := a2 + b2 + c2 + d2 + e2
  s1 < s2 ∨
  (s1 = s2 ∧ (a1 < a2 ∨
    (a1 = a2 ∧ (b1 < b2 ∨
      (b1 = b2 ∧ (c1 < c2 ∨
        (c1 = c2 ∧ (d1 < d2 ∨
          (d1 = d2 ∧ e1 < e2)))))))))

theorem tupleLt_irrefl (t : Nat × Nat × Nat × Nat × Nat) : ¬ tupleLt t t := by
  rcases t with ⟨a, b, c, d, e⟩
  simp only [tupleLt]
  omega

theorem tupleLt_trans {t1 t2 t3 : Nat × Nat × Nat × Nat × Nat}
    (h1 : tupleLt t1 t2) (h2 : tupleLt t2 t3) : tupleLt t1 t3 := by
  rcases t1 with ⟨a1, b1, c1, d1, e1⟩
  rcases t2 with ⟨a2, b2, c2, d2, e2⟩
  rcases t3 with ⟨a3, b3, c3, d3, e3⟩
  simp only [tupleLt] at h1 h2 ⊢
  omega

theorem tupleLt_total (t1 t2 : Nat × Nat × Nat × Nat × Nat) :
    tupleLt t1 t2 ∨ t1 = t2 ∨ tupleLt t2 t1 := by
  rcases t1 with ⟨a1, b1, c1, d1, e1⟩
  rcases t2 with ⟨a2, b2, c2, d2, e2⟩
  by_cases heq : a1 = a2 ∧ b1 = b2 ∧ c1 = c2 ∧ d1 = d2 ∧ e1 = e2
  · rcases heq with ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact Or.inr (Or.inl rfl)
  · simp only [tupleLt]
    omega

def tupleAdd (t1 t2 : Nat × Nat × Nat × Nat × Nat) : Nat × Nat × Nat × Nat × Nat :=
  (t1.1 + t2.1, t1.2.1 + t2.2.1, t1.2.2.1 + t2.2.2.1, t1.2.2.2.1 + t2.2.2.2.1, t1.2.2.2.2 + t2.2.2.2.2)

theorem tupleLt_add_left {t1 t2 s : Nat × Nat × Nat × Nat × Nat} (h : tupleLt t1 t2) :
    tupleLt (tupleAdd t1 s) (tupleAdd t2 s) := by
  rcases t1 with ⟨a1, b1, c1, d1, e1⟩
  rcases t2 with ⟨a2, b2, c2, d2, e2⟩
  rcases s with ⟨as, bs, cs, ds, es⟩
  simp only [tupleAdd, tupleLt] at h ⊢
  omega

theorem tupleLt_add_right {t1 t2 s : Nat × Nat × Nat × Nat × Nat} (h : tupleLt t1 t2) :
    tupleLt (tupleAdd s t1) (tupleAdd s t2) := by
  rcases t1 with ⟨a1, b1, c1, d1, e1⟩
  rcases t2 with ⟨a2, b2, c2, d2, e2⟩
  rcases s with ⟨as, bs, cs, ds, es⟩
  simp only [tupleAdd, tupleLt] at h ⊢
  omega

def coeffAt (P : Poly5) (t : Nat × Nat × Nat × Nat × Nat) : Rat :=
  P.coeff t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2

/-- Every nonzero `Poly5` has a maximum nonzero monomial under `tupleLt`. -/
theorem exists_max_monomial (P : Poly5) (hP : ∃ t, coeffAt P t ≠ 0) :
    ∃ m, coeffAt P m ≠ 0 ∧ ∀ t, tupleLt m t → coeffAt P t = 0 := by
  -- Enumerate all tuples with sum ≤ P.degBound
  let allTuples (B : Nat) : List (Nat × Nat × Nat × Nat × Nat) :=
    (List.range (B + 1)).flatMap fun a =>
      (List.range (B + 1)).flatMap fun b =>
        (List.range (B + 1)).flatMap fun c =>
          (List.range (B + 1)).flatMap fun d =>
            (List.range (B + 1)).map fun e => (a, b, c, d, e)
  have hmem_all : ∀ t, coeffAt P t ≠ 0 → t ∈ allTuples P.degBound := by
    rintro ⟨a, b, c, d, e⟩ hne
    have hle : a + b + c + d + e ≤ P.degBound := Classical.byContradiction fun hgt =>
      hne (P.vanish a b c d e (by omega))
    simp only [allTuples, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨a, by omega, b, by omega, c, by omega, d, by omega, e, by omega, rfl⟩
  let nz := (allTuples P.degBound).filter (fun t => decide (coeffAt P t ≠ 0))
  have hnz_ne : nz ≠ [] := by
    rcases hP with ⟨t, ht⟩
    intro hemp
    have hm : t ∈ nz := List.mem_filter.mpr ⟨hmem_all t ht, decide_eq_true ht⟩
    rw [hemp] at hm; cases hm
  -- Find maximum in any nonempty list under tupleLt
  have hlist_max : ∀ (L : List (Nat × Nat × Nat × Nat × Nat)), L ≠ [] →
      ∃ m ∈ L, ∀ t ∈ L, ¬ tupleLt m t := by
    intro L
    induction L with
    | nil => intro h; exact absurd rfl h
    | cons x xs ih =>
      intro _
      cases xs with
      | nil =>
        refine ⟨x, List.mem_cons_self .., fun t ht => ?_⟩
        cases ht with
        | head => exact tupleLt_irrefl x
        | tail _ h => cases h
      | cons y ys =>
        rcases ih (by intro h; cases h) with ⟨m, hm, hmax⟩
        rcases tupleLt_total x m with hxm | rfl | hmx
        · refine ⟨m, List.mem_cons_of_mem x hm, fun t ht => ?_⟩
          cases ht with
          | head => exact fun h => tupleLt_irrefl x (tupleLt_trans hxm h)
          | tail _ ht' => exact hmax t ht'
        · refine ⟨x, List.mem_cons_self .., fun t ht => ?_⟩
          cases ht with
          | head => exact tupleLt_irrefl x
          | tail _ ht' => exact hmax t ht'
        · refine ⟨x, List.mem_cons_self .., fun t ht => ?_⟩
          cases ht with
          | head => exact tupleLt_irrefl x
          | tail _ ht' =>
            intro hxt
            exact hmax t ht' (tupleLt_trans hmx hxt)
  rcases hlist_max nz hnz_ne with ⟨m, hm, hmax⟩
  have hm_nz : coeffAt P m ≠ 0 := of_decide_eq_true (List.mem_filter.mp hm).2
  refine ⟨m, hm_nz, fun t hmt => Classical.byContradiction fun ht_nz => ?_⟩
  have ht_mem : t ∈ nz := List.mem_filter.mpr ⟨hmem_all t ht_nz, decide_eq_true ht_nz⟩
  exact hmax t ht_mem hmt

theorem poly5Mul_lead (P Q : Poly5)
    {mP mQ : Nat × Nat × Nat × Nat × Nat}
    (hP : ∀ t, tupleLt mP t → coeffAt P t = 0)
    (hQ : ∀ t, tupleLt mQ t → coeffAt Q t = 0) :
    coeffAt (poly5Mul P Q) (tupleAdd mP mQ) = coeffAt P mP * coeffAt Q mQ := by
  rcases mP with ⟨aP, bP, cP, dP, eP⟩
  rcases mQ with ⟨aQ, bQ, cQ, dQ, eQ⟩
  simp only [coeffAt, tupleAdd, poly5Mul]
  have hzero : ∀ a1 b1 c1 d1 e1,
      a1 ≤ aP + aQ → b1 ≤ bP + bQ → c1 ≤ cP + cQ → d1 ≤ dP + dQ → e1 ≤ eP + eQ →
      ¬ (a1 = aP ∧ b1 = bP ∧ c1 = cP ∧ d1 = dP ∧ e1 = eP) →
      P.coeff a1 b1 c1 d1 e1 * Q.coeff (aP + aQ - a1) (bP + bQ - b1) (cP + cQ - c1) (dP + dQ - d1) (eP + eQ - e1) = 0 := by
    intro a1 b1 c1 d1 e1 ha hb hc hd he hne
    let t1 := (a1, b1, c1, d1, e1)
    let t2 := (aP + aQ - a1, bP + bQ - b1, cP + cQ - c1, dP + dQ - d1, eP + eQ - e1)
    have hsum : tupleAdd t1 t2 = tupleAdd (aP, bP, cP, dP, eP) (aQ, bQ, cQ, dQ, eQ) := by
      simp only [t1, t2, tupleAdd]
      have : a1 + (aP + aQ - a1) = aP + aQ := by omega
      have : b1 + (bP + bQ - b1) = bP + bQ := by omega
      have : c1 + (cP + cQ - c1) = cP + cQ := by omega
      have : d1 + (dP + dQ - d1) = dP + dQ := by omega
      have : e1 + (eP + eQ - e1) = eP + eQ := by omega
      simp [*]
    rcases tupleLt_total (aP, bP, cP, dP, eP) t1 with hlt1 | heq1 | hgt1
    · have h0 := hP t1 hlt1; simp only [coeffAt, t1] at h0; rw [h0, Rat.zero_mul]
    · exfalso; apply hne
      simp only [t1, Prod.mk.injEq] at heq1
      exact ⟨heq1.1.symm, heq1.2.1.symm, heq1.2.2.1.symm, heq1.2.2.2.1.symm, heq1.2.2.2.2.symm⟩
    · -- t1 < mP implies mQ < t2
      have hlt2 : tupleLt (aQ, bQ, cQ, dQ, eQ) t2 := by
        rcases tupleLt_total (aQ, bQ, cQ, dQ, eQ) t2 with h | heq2 | hgt2
        · exact h
        · exfalso
          have hlt := tupleLt_add_left (s := t2) hgt1
          rw [hsum, ← heq2] at hlt
          exact tupleLt_irrefl _ hlt
        · exfalso
          have h1 := tupleLt_add_left (s := t2) hgt1
          have h2 := tupleLt_add_right (s := (aP, bP, cP, dP, eP)) hgt2
          rw [hsum] at h1
          exact tupleLt_irrefl _ (tupleLt_trans h1 h2)
      have h0 := hQ t2 hlt2; simp only [coeffAt, t2] at h0; rw [h0, Rat.mul_zero]
  rw [sumRange_single _ (aP + aQ) aP (by omega)]
  · rw [sumRange_single _ (bP + bQ) bP (by omega)]
    · rw [sumRange_single _ (cP + cQ) cP (by omega)]
      · rw [sumRange_single _ (dP + dQ) dP (by omega)]
        · rw [sumRange_single _ (eP + eQ) eP (by omega)]
          · simp only [Nat.add_sub_cancel_left]
          · intro e1 he1 hne; exact hzero aP bP cP dP e1 (by omega) (by omega) (by omega) (by omega) he1 (by omega)
        · intro d1 hd1 hne
          apply sumRange_zero; intro e1 he1
          exact hzero aP bP cP d1 e1 (by omega) (by omega) (by omega) hd1 he1 (by omega)
      · intro c1 hc1 hne
        apply sumRange_zero; intro d1 hd1
        apply sumRange_zero; intro e1 he1
        exact hzero aP bP c1 d1 e1 (by omega) (by omega) hc1 hd1 he1 (by omega)
    · intro b1 hb1 hne
      apply sumRange_zero; intro c1 hc1
      apply sumRange_zero; intro d1 hd1
      apply sumRange_zero; intro e1 he1
      exact hzero aP b1 c1 d1 e1 (by omega) hb1 hc1 hd1 he1 (by omega)
  · intro a1 ha1 hne
    apply sumRange_zero; intro b1 hb1
    apply sumRange_zero; intro c1 hc1
    apply sumRange_zero; intro d1 hd1
    apply sumRange_zero; intro e1 he1
    exact hzero a1 b1 c1 d1 e1 ha1 hb1 hc1 hd1 he1 (by omega)

theorem part2c (P Q : Poly5) (heq : poly5Eq (poly5Mul P Q) poly5Y) :
    IsConstPoly5 P ∨ IsConstPoly5 Q := by
  have hY14 : coeffAt (poly5Mul P Q) (0, 1, 0, 0, 1) = 1 := heq 0 1 0 0 1
  have hP_nz : ∃ t, coeffAt P t ≠ 0 := Classical.byContradiction fun hall => by
    have h0 : ∀ a b c d e, P.coeff a b c d e = 0 := by
      intro a b c d e
      exact Classical.byContradiction fun hne => hall ⟨(a, b, c, d, e), hne⟩
    have hmul0 : coeffAt (poly5Mul P Q) (0, 1, 0, 0, 1) = 0 := by
      simp only [coeffAt, poly5Mul]
      apply sumRange_zero; intro a1 _
      apply sumRange_zero; intro b1 _
      apply sumRange_zero; intro c1 _
      apply sumRange_zero; intro d1 _
      apply sumRange_zero; intro e1 _
      rw [h0, Rat.zero_mul]
    rw [hmul0] at hY14; cases hY14
  have hQ_nz : ∃ t, coeffAt Q t ≠ 0 := Classical.byContradiction fun hall => by
    have h0 : ∀ a b c d e, Q.coeff a b c d e = 0 := by
      intro a b c d e
      exact Classical.byContradiction fun hne => hall ⟨(a, b, c, d, e), hne⟩
    have hmul0 : coeffAt (poly5Mul P Q) (0, 1, 0, 0, 1) = 0 := by
      simp only [coeffAt, poly5Mul]
      apply sumRange_zero; intro a1 _
      apply sumRange_zero; intro b1 _
      apply sumRange_zero; intro c1 _
      apply sumRange_zero; intro d1 _
      apply sumRange_zero; intro e1 _
      rw [h0, Rat.mul_zero]
    rw [hmul0] at hY14; cases hY14
  rcases exists_max_monomial P hP_nz with ⟨mP, hmP_nz, hmP_max⟩
  rcases exists_max_monomial Q hQ_nz with ⟨mQ, hmQ_nz, hmQ_max⟩
  have hlead_nz : coeffAt (poly5Mul P Q) (tupleAdd mP mQ) ≠ 0 := by
    rw [poly5Mul_lead P Q hmP_max hmQ_max]
    intro h0
    rcases Rat.mul_eq_zero.mp h0 with h1 | h2
    · exact hmP_nz h1
    · exact hmQ_nz h2
  have hdeg_le : (tupleAdd mP mQ).1 + (tupleAdd mP mQ).2.1 + (tupleAdd mP mQ).2.2.1 +
      (tupleAdd mP mQ).2.2.2.1 + (tupleAdd mP mQ).2.2.2.2 ≤ 2 := by
    exact Classical.byContradiction fun hgt => by
      have h0 := poly5Y.vanish (tupleAdd mP mQ).1 (tupleAdd mP mQ).2.1 (tupleAdd mP mQ).2.2.1
        (tupleAdd mP mQ).2.2.2.1 (tupleAdd mP mQ).2.2.2.2 (by dsimp only [poly5Y]; omega)
      exact hlead_nz ((heq _ _ _ _ _).trans h0)
  let dP := mP.1 + mP.2.1 + mP.2.2.1 + mP.2.2.2.1 + mP.2.2.2.2
  let dQ := mQ.1 + mQ.2.1 + mQ.2.2.1 + mQ.2.2.2.1 + mQ.2.2.2.2
  have hdsum : dP + dQ ≤ 2 := by
    dsimp only [dP, dQ, tupleAdd] at hdeg_le ⊢; omega
  by_cases hP0 : dP = 0
  · left
    intro a b c d e hpos
    apply hmP_max (a, b, c, d, e)
    rcases mP with ⟨aP, bP, cP, dP', eP⟩
    simp only [tupleLt]; dsimp only [dP] at hP0; omega
  · by_cases hQ0 : dQ = 0
    · right
      intro a b c d e hpos
      apply hmQ_max (a, b, c, d, e)
      rcases mQ with ⟨aQ, bQ, cQ, dQ', eQ⟩
      simp only [tupleLt]; dsimp only [dQ] at hQ0; omega
    · exfalso
      -- Both dP = 1 and dQ = 1!
      have hdP1 : dP = 1 := by omega
      have hdQ1 : dQ = 1 := by omega
      have hP_deg2 : ∀ a b c d e, 1 < a + b + c + d + e → P.coeff a b c d e = 0 := by
        intro a b c d e hgt
        apply hmP_max (a, b, c, d, e)
        rcases mP with ⟨aP, bP, cP, dP', eP⟩
        simp only [tupleLt]; dsimp only [dP] at hdP1; omega
      have hQ_deg2 : ∀ a b c d e, 1 < a + b + c + d + e → Q.coeff a b c d e = 0 := by
        intro a b c d e hgt
        apply hmQ_max (a, b, c, d, e)
        rcases mQ with ⟨aQ, bQ, cQ, dQ', eQ⟩
        simp only [tupleLt]; dsimp only [dQ] at hdQ1; omega
      -- Extract the 6 quadratic coefficient equations for x_1^2, x_4^2, x_1 x_4, x_1 x_2, x_1 x_3, x_2 x_3
      let p1 := P.coeff 0 1 0 0 0
      let p2 := P.coeff 0 0 1 0 0
      let p3 := P.coeff 0 0 0 1 0
      let p4 := P.coeff 0 0 0 0 1
      let q1 := Q.coeff 0 1 0 0 0
      let q2 := Q.coeff 0 0 1 0 0
      let q3 := Q.coeff 0 0 0 1 0
      let q4 := Q.coeff 0 0 0 0 1
      have h11 : p1 * q1 = 0 := by
        have h := heq 0 2 0 0 0
        simp only [poly5Mul, poly5Y, sumRange, Nat.sub_zero, Nat.sub_self] at h
        rw [hP_deg2 0 2 0 0 0 (by omega), hQ_deg2 0 2 0 0 0 (by omega)] at h
        simp only [Rat.zero_mul, Rat.mul_zero, Rat.zero_add, Rat.add_zero] at h
        exact h
      have h44 : p4 * q4 = 0 := by
        have h := heq 0 0 0 0 2
        simp only [poly5Mul, poly5Y, sumRange, Nat.sub_zero, Nat.sub_self] at h
        rw [hP_deg2 0 0 0 0 2 (by omega), hQ_deg2 0 0 0 0 2 (by omega)] at h
        simp only [Rat.zero_mul, Rat.mul_zero, Rat.zero_add, Rat.add_zero] at h
        exact h
      have h14 : p4 * q1 + p1 * q4 = 1 := by
        have h := heq 0 1 0 0 1
        simp only [poly5Mul, poly5Y, sumRange, Nat.sub_zero, Nat.sub_self] at h
        rw [hP_deg2 0 1 0 0 1 (by omega), hQ_deg2 0 1 0 0 1 (by omega)] at h
        simp only [Rat.zero_mul, Rat.mul_zero, Rat.zero_add, Rat.add_zero] at h
        exact h
      have h12 : p2 * q1 + p1 * q2 = 0 := by
        have h := heq 0 1 1 0 0
        simp only [poly5Mul, poly5Y, sumRange, Nat.sub_zero, Nat.sub_self] at h
        rw [hP_deg2 0 1 1 0 0 (by omega), hQ_deg2 0 1 1 0 0 (by omega)] at h
        simp only [Rat.zero_mul, Rat.mul_zero, Rat.zero_add, Rat.add_zero] at h
        exact h
      have h13 : p3 * q1 + p1 * q3 = 0 := by
        have h := heq 0 1 0 1 0
        simp only [poly5Mul, poly5Y, sumRange, Nat.sub_zero, Nat.sub_self] at h
        rw [hP_deg2 0 1 0 1 0 (by omega), hQ_deg2 0 1 0 1 0 (by omega)] at h
        simp only [Rat.zero_mul, Rat.mul_zero, Rat.zero_add, Rat.add_zero] at h
        exact h
      have h23 : p3 * q2 + p2 * q3 = 1 := by
        have h := heq 0 0 1 1 0
        simp only [poly5Mul, poly5Y, sumRange, Nat.sub_zero, Nat.sub_self] at h
        rw [hP_deg2 0 0 1 1 0 (by omega), hQ_deg2 0 0 1 1 0 (by omega)] at h
        simp only [Rat.zero_mul, Rat.mul_zero, Rat.zero_add, Rat.add_zero] at h
        exact h
      rcases Rat.mul_eq_zero.mp h11 with hp1 | hq1
      · rw [hp1, Rat.zero_mul, Rat.add_zero] at h14 h12 h13
        have hq1_ne : q1 ≠ 0 := by intro h; rw [h, Rat.mul_zero] at h14; cases h14
        have hp2 : p2 = 0 := (Rat.mul_eq_zero.mp h12).resolve_right hq1_ne
        have hp3 : p3 = 0 := (Rat.mul_eq_zero.mp h13).resolve_right hq1_ne
        rw [hp2, hp3, Rat.zero_mul, Rat.zero_mul, Rat.add_zero] at h23
        cases h23
      · rw [hq1, Rat.mul_zero, Rat.zero_add] at h14 h12 h13
        have hp1_ne : p1 ≠ 0 := by intro h; rw [h, Rat.zero_mul] at h14; cases h14
        have hq2 : q2 = 0 := (Rat.mul_eq_zero.mp h12).resolve_left hp1_ne
        have hq3 : q3 = 0 := (Rat.mul_eq_zero.mp h13).resolve_left hp1_ne
        rw [hq2, hq3, Rat.mul_zero, Rat.mul_zero, Rat.add_zero] at h23
        cases h23

theorem part2d :
    (∀ u : Fin 4 → Rat, onU (affineToU u) ∧ affineToU u 5 = 1 ∧ uToAffine (affineToU u) = u) ∧
    (∀ x : Fin 6 → Rat, onU x → x 5 = 1 → affineToU (uToAffine x) = x) := by
  have h1inv : (1 : Rat)⁻¹ = 1 := by decide +kernel
  constructor
  · intro u
    refine ⟨⟨⟨⟨⟨5, by decide⟩, by simp [affineToU]⟩, ?_⟩, by simp [affineToU]⟩, rfl, ?_⟩
    · simp only [q4Form, affineToU, Rat.mul_one]
      rw [Rat.add_assoc, Rat.neg_add_cancel]
    · funext i
      match i with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
        simp [uToAffine, affineToU, h1inv, Rat.mul_one]
  · intro x hx hx5
    have hq := hx.1.2
    simp only [q4Form, hx5, Rat.mul_one] at hq
    funext i
    match i with
    | ⟨0, _⟩ =>
      simp only [affineToU, uToAffine, hx5, h1inv, Rat.mul_one]
      have h1 : x 0 = -(x 1 * x 4 + x 2 * x 3) := by
        have h := congrArg (fun z => z + -(x 1 * x 4 + x 2 * x 3)) hq
        rw [Rat.zero_add, Rat.add_assoc (x 0), Rat.add_assoc (x 0), Rat.add_neg_cancel, Rat.add_zero] at h
        exact h
      exact h1.symm
    | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ =>
      simp [affineToU, uToAffine, hx5, h1inv, Rat.mul_one]
    | ⟨5, _⟩ => exact hx5.symm

theorem part2e :
    (∀ x, onP1 x → onY x) ∧
    (∀ x, onP2 x → onY x) ∧
    (∀ x, (onP1 x ∧ onP1Dual x) ↔ ∃ t : Rat, t ≠ 0 ∧ x = fun i => if i.val = 3 then t else 0) ∧
    (∀ x, (onP2 x ∧ onP2Dual x) ↔ ∃ t : Rat, t ≠ 0 ∧ x = fun i => if i.val = 2 then t else 0) ∧
    (∀ x, ¬ (onP1 x ∧ onP2Dual x)) ∧
    (∀ x, ¬ (onP2 x ∧ onP1Dual x)) := by
  refine ⟨fun x h => ⟨h.1, h.2.2.2⟩, fun x h => ⟨h.1, h.2.2.2⟩, ?_, ?_, ?_, ?_⟩
  · intro x
    constructor
    · rintro ⟨⟨⟨⟨i, hi⟩, _⟩, hx1, hx2, hx5⟩, ⟨_, hx0, _, hx4⟩⟩
      refine ⟨x ⟨3, by decide⟩, ?_, ?_⟩
      · intro hx3
        match i with
        | ⟨0, _⟩ => exact hi hx0
        | ⟨1, _⟩ => exact hi hx1
        | ⟨2, _⟩ => exact hi hx2
        | ⟨3, _⟩ => exact hi hx3
        | ⟨4, _⟩ => exact hi hx4
        | ⟨5, _⟩ => exact hi hx5
      · funext j
        match j with
        | ⟨0, _⟩ => exact hx0
        | ⟨1, _⟩ => exact hx1
        | ⟨2, _⟩ => exact hx2
        | ⟨3, _⟩ => rfl
        | ⟨4, _⟩ => exact hx4
        | ⟨5, _⟩ => exact hx5
    · rintro ⟨t, ht, rfl⟩
      have hq : onQ4 (fun i : Fin 6 => if i.val = 3 then t else 0) :=
        ⟨⟨⟨3, by decide⟩, ht⟩, by simp [q4Form, Rat.zero_mul, Rat.zero_add]⟩
      exact ⟨⟨hq, rfl, rfl, rfl⟩, ⟨hq, rfl, rfl, rfl⟩⟩
  · intro x
    constructor
    · rintro ⟨⟨⟨⟨i, hi⟩, _⟩, hx1, hx3, hx5⟩, ⟨_, hx0, _, hx4⟩⟩
      refine ⟨x ⟨2, by decide⟩, ?_, ?_⟩
      · intro hx2
        match i with
        | ⟨0, _⟩ => exact hi hx0
        | ⟨1, _⟩ => exact hi hx1
        | ⟨2, _⟩ => exact hi hx2
        | ⟨3, _⟩ => exact hi hx3
        | ⟨4, _⟩ => exact hi hx4
        | ⟨5, _⟩ => exact hi hx5
      · funext j
        match j with
        | ⟨0, _⟩ => exact hx0
        | ⟨1, _⟩ => exact hx1
        | ⟨2, _⟩ => rfl
        | ⟨3, _⟩ => exact hx3
        | ⟨4, _⟩ => exact hx4
        | ⟨5, _⟩ => exact hx5
    · rintro ⟨t, ht, rfl⟩
      have hq : onQ4 (fun i : Fin 6 => if i.val = 2 then t else 0) :=
        ⟨⟨⟨2, by decide⟩, ht⟩, by
          show (0 : Rat) * 0 + (0 : Rat) * 0 + t * (0 : Rat) = 0
          rw [Rat.zero_mul, Rat.mul_zero, Rat.zero_add, Rat.zero_add]⟩
      exact ⟨⟨hq, rfl, rfl, rfl⟩, ⟨hq, rfl, rfl, rfl⟩⟩
  · rintro x ⟨⟨⟨⟨i, hi⟩, _⟩, hx1, hx2, hx5⟩, ⟨_, hx0, hx3, hx4⟩⟩
    match i with
    | ⟨0, _⟩ => exact hi hx0
    | ⟨1, _⟩ => exact hi hx1
    | ⟨2, _⟩ => exact hi hx2
    | ⟨3, _⟩ => exact hi hx3
    | ⟨4, _⟩ => exact hi hx4
    | ⟨5, _⟩ => exact hi hx5
  · rintro x ⟨⟨⟨⟨i, hi⟩, _⟩, hx1, hx3, hx5⟩, ⟨_, hx0, hx2, hx4⟩⟩
    match i with
    | ⟨0, _⟩ => exact hi hx0
    | ⟨1, _⟩ => exact hi hx1
    | ⟨2, _⟩ => exact hi hx2
    | ⟨3, _⟩ => exact hi hx3
    | ⟨4, _⟩ => exact hi hx4
    | ⟨5, _⟩ => exact hi hx5

/-! ## Section 3: Part 2f — Explicit `H^*(Q_4, ℚ)` Graded Algebra -/

def q4Zero : (k : Nat) → q4CohomType k
  | 0 => (0 : Rat)
  | 2 => (0 : Rat)
  | 4 => ((0 : Rat), (0 : Rat))
  | 6 => (0 : Rat)
  | 8 => (0 : Rat)
  | 1 | 3 | 5 | 7 | _ + 9 => ()

def q4Add : {k : Nat} → q4CohomType k → q4CohomType k → q4CohomType k
  | 0, x, y => Rat.add x y
  | 2, x, y => Rat.add x y
  | 4, x, y => (Rat.add x.1 y.1, Rat.add x.2 y.2)
  | 6, x, y => Rat.add x y
  | 8, x, y => Rat.add x y
  | 1, _, _ | 3, _, _ | 5, _, _ | 7, _, _ | _ + 9, _, _ => ()

def q4Neg : {k : Nat} → q4CohomType k → q4CohomType k
  | 0, x => Rat.neg x
  | 2, x => Rat.neg x
  | 4, x => (Rat.neg x.1, Rat.neg x.2)
  | 6, x => Rat.neg x
  | 8, x => Rat.neg x
  | 1, _ | 3, _ | 5, _ | 7, _ | _ + 9, _ => ()

def q4Smul : {k : Nat} → Rat → q4CohomType k → q4CohomType k
  | 0, c, x => Rat.mul c x
  | 2, c, x => Rat.mul c x
  | 4, c, x => (Rat.mul c x.1, Rat.mul c x.2)
  | 6, c, x => Rat.mul c x
  | 8, c, x => Rat.mul c x
  | 1, _, _ | 3, _, _ | 5, _, _ | 7, _, _ | _ + 9, _, _ => ()

def q4Cup : {p q : Nat} → q4CohomType p → q4CohomType q → q4CohomType (p + q)
  | 0, 0, x, y => Rat.mul x y
  | 0, 2, x, y => Rat.mul x y
  | 0, 4, x, y => (Rat.mul x y.1, Rat.mul x y.2)
  | 0, 6, x, y => Rat.mul x y
  | 0, 8, x, y => Rat.mul x y
  | 2, 0, x, y => Rat.mul x y
  | 4, 0, x, y => (Rat.mul x.1 y, Rat.mul x.2 y)
  | 6, 0, x, y => Rat.mul x y
  | 8, 0, x, y => Rat.mul x y
  | 2, 2, x, y => (Rat.mul x y, Rat.mul x y)
  | 2, 4, x, y => Rat.mul x (Rat.add y.1 y.2)
  | 4, 2, x, y => Rat.mul (Rat.add x.1 x.2) y
  | 2, 6, x, y => Rat.mul x y
  | 6, 2, x, y => Rat.mul x y
  | 4, 4, x, y => Rat.add (Rat.mul x.1 y.1) (Rat.mul x.2 y.2)
  | p, q, _, _ => q4Zero (p + q)

theorem q4Add_zero_self : ∀ (k : Nat), q4Add (q4Zero k) (q4Zero k) = q4Zero k
  | 0 | 2 | 6 | 8 => by dsimp only [q4Add, q4Zero]; exact Rat.zero_add 0
  | 4 => by dsimp only [q4Add, q4Zero]; exact Prod.ext (Rat.zero_add 0) (Rat.zero_add 0)
  | 1 | 3 | 5 | 7 | _ + 9 => rfl

theorem q4Smul_zero (c : Rat) : ∀ (k : Nat), q4Smul c (q4Zero k) = q4Zero k
  | 0 | 2 | 6 | 8 => by dsimp only [q4Smul, q4Zero]; exact Rat.mul_zero c
  | 4 => by dsimp only [q4Smul, q4Zero]; exact Prod.ext (Rat.mul_zero c) (Rat.mul_zero c)
  | 1 | 3 | 5 | 7 | _ + 9 => rfl

theorem q4CohomType_eq_unit_of_gt {k : Nat} (hk : 8 < k) (a b : q4CohomType k) : a = b := by
  match k, hk, a, b with
  | 0, h, _, _ | 1, h, _, _ | 2, h, _, _ | 3, h, _, _ | 4, h, _, _
  | 5, h, _, _ | 6, h, _, _ | 7, h, _, _ | 8, h, _, _ => omega
  | _ + 9, _, (), () => rfl

theorem q4Cup_of_odd_left : ∀ {p q : Nat} (_ : p % 2 = 1) (x : q4CohomType p) (y : q4CohomType q),
    q4Cup x y = q4Zero (p + q)
  | 0, _, hp, _, _ | 2, _, hp, _, _ | 4, _, hp, _, _ | 6, _, hp, _, _ | 8, _, hp, _, _ => by omega
  | 1, _, _, _, _ | 3, _, _, _, _ | 5, _, _, _, _ | 7, _, _, _, _ | _ + 9, _, _, _, _ => rfl

theorem q4Cup_of_odd_right : ∀ {p q : Nat} (_ : q % 2 = 1) (x : q4CohomType p) (y : q4CohomType q),
    q4Cup x y = q4Zero (p + q)
  | _, 0, hq, _, _ | _, 2, hq, _, _ | _, 4, hq, _, _ | _, 6, hq, _, _ | _, 8, hq, _, _ => by omega
  | 0, 1, _, _, _ | 0, 3, _, _, _ | 0, 5, _, _, _ | 0, 7, _, _, _ | 0, _ + 9, _, _, _ => rfl
  | 2, 1, _, _, _ | 2, 3, _, _, _ | 2, 5, _, _, _ | 2, 7, _, _, _ | 2, _ + 9, _, _, _ => rfl
  | 4, 1, _, _, _ | 4, 3, _, _, _ | 4, 5, _, _, _ | 4, 7, _, _, _ | 4, _ + 9, _, _, _ => rfl
  | 6, 1, _, _, _ | 6, 3, _, _, _ | 6, 5, _, _, _ | 6, 7, _, _, _ | 6, _ + 9, _, _, _ => rfl
  | 8, 1, _, _, _ | 8, 3, _, _, _ | 8, 5, _, _, _ | 8, 7, _, _, _ | 8, _ + 9, _, _, _ => rfl
  | 1, _, _, _, _ | 3, _, _, _, _ | 5, _, _, _, _ | 7, _, _, _, _ | _ + 9, _, _, _, _ => rfl

theorem q4Cup_zero_left : ∀ {p q : Nat} (y : q4CohomType q), q4Cup (q4Zero p) y = q4Zero (p + q)
  | 0, 0, y | 0, 2, y | 0, 6, y | 0, 8, y | 2, 0, y | 6, 0, y | 8, 0, y | 2, 6, y | 6, 2, y =>
    Rat.zero_mul y
  | 0, 4, y => Prod.ext (Rat.zero_mul y.1) (Rat.zero_mul y.2)
  | 4, 0, y => Prod.ext (Rat.zero_mul y) (Rat.zero_mul y)
  | 2, 2, y => Prod.ext (Rat.zero_mul y) (Rat.zero_mul y)
  | 2, 4, y => Rat.zero_mul (y.1 + y.2)
  | 4, 2, (y : Rat) => by show (0 + 0 : Rat) * y = 0; rw [Rat.zero_add, Rat.zero_mul]
  | 4, 4, y => by show (0 : Rat) * y.1 + 0 * y.2 = 0; rw [Rat.zero_mul, Rat.zero_mul, Rat.zero_add]
  | 1, _, _ | 3, _, _ | 5, _, _ | 7, _, _ | _ + 9, _, _ => rfl
  | 0, 1, _ | 0, 3, _ | 0, 5, _ | 0, 7, _ | 0, _ + 9, _ => rfl
  | 2, 1, _ | 2, 3, _ | 2, 5, _ | 2, 7, _ | 2, 8, _ | 2, _ + 9, _ => rfl
  | 4, 1, _ | 4, 3, _ | 4, 5, _ | 4, 6, _ | 4, 7, _ | 4, 8, _ | 4, _ + 9, _ => rfl
  | 6, 1, _ | 6, 3, _ | 6, 4, _ | 6, 5, _ | 6, 6, _ | 6, 7, _ | 6, 8, _ | 6, _ + 9, _ => rfl
  | 8, 1, _ | 8, 2, _ | 8, 3, _ | 8, 4, _ | 8, 5, _ | 8, 6, _ | 8, 7, _ | 8, 8, _ | 8, _ + 9, _ => rfl

theorem q4Cup_zero_right : ∀ {p q : Nat} (x : q4CohomType p), q4Cup x (q4Zero q) = q4Zero (p + q)
  | 0, 0, x | 0, 2, x | 0, 6, x | 0, 8, x | 2, 0, x | 6, 0, x | 8, 0, x | 2, 6, x | 6, 2, x =>
    Rat.mul_zero x
  | 0, 4, x => Prod.ext (Rat.mul_zero x) (Rat.mul_zero x)
  | 4, 0, x => Prod.ext (Rat.mul_zero x.1) (Rat.mul_zero x.2)
  | 2, 2, x => Prod.ext (Rat.mul_zero x) (Rat.mul_zero x)
  | 2, 4, (x : Rat) => by show x * (0 + 0 : Rat) = 0; rw [Rat.zero_add, Rat.mul_zero]
  | 4, 2, x => Rat.mul_zero (x.1 + x.2)
  | 4, 4, x => by show x.1 * (0 : Rat) + x.2 * 0 = 0; rw [Rat.mul_zero, Rat.mul_zero, Rat.zero_add]
  | 1, _, _ | 3, _, _ | 5, _, _ | 7, _, _ | _ + 9, _, _ => rfl
  | 0, 1, _ | 0, 3, _ | 0, 5, _ | 0, 7, _ | 0, _ + 9, _ => rfl
  | 2, 1, _ | 2, 3, _ | 2, 5, _ | 2, 7, _ | 2, 8, _ | 2, _ + 9, _ => rfl
  | 4, 1, _ | 4, 3, _ | 4, 5, _ | 4, 6, _ | 4, 7, _ | 4, 8, _ | 4, _ + 9, _ => rfl
  | 6, 1, _ | 6, 3, _ | 6, 4, _ | 6, 5, _ | 6, 6, _ | 6, 7, _ | 6, 8, _ | 6, _ + 9, _ => rfl
  | 8, 1, _ | 8, 2, _ | 8, 3, _ | 8, 4, _ | 8, 5, _ | 8, 6, _ | 8, 7, _ | 8, 8, _ | 8, _ + 9, _ => rfl

theorem cast_q4Zero {a b : Nat} (h : a = b) :
    cast (congrArg q4CohomType h) (q4Zero a) = q4Zero b := by
  subst h; rfl

theorem q4Cup_assoc {p q r : Nat} (x : q4CohomType p) (y : q4CohomType q) (z : q4CohomType r) :
    cast (congrArg q4CohomType (Nat.add_assoc p q r)) (q4Cup (q4Cup x y) z) =
    q4Cup x (q4Cup y z) := by
  by_cases hgt : 8 < p + q + r
  · exact q4CohomType_eq_unit_of_gt (by omega) _ _
  · by_cases hp : p % 2 = 1
    · rw [q4Cup_of_odd_left hp, q4Cup_zero_left, cast_q4Zero (Nat.add_assoc p q r), q4Cup_of_odd_left hp]
    · by_cases hq : q % 2 = 1
      · rw [q4Cup_of_odd_right hq, q4Cup_zero_left, cast_q4Zero (Nat.add_assoc p q r), q4Cup_of_odd_left hq, q4Cup_zero_right]
      · by_cases hr : r % 2 = 1
        · rw [q4Cup_of_odd_right hr, cast_q4Zero (Nat.add_assoc p q r), q4Cup_of_odd_right hr, q4Cup_zero_right]
        · match p, q, r, x, y, z with
          | 0, 0, 0, x, y, z | 0, 0, 2, x, y, z | 0, 0, 6, x, y, z | 0, 0, 8, x, y, z
          | 0, 2, 0, x, y, z | 0, 6, 0, x, y, z | 0, 8, 0, x, y, z
          | 2, 0, 0, x, y, z | 6, 0, 0, x, y, z | 8, 0, 0, x, y, z
          | 0, 2, 6, x, y, z | 0, 6, 2, x, y, z | 2, 0, 6, x, y, z | 6, 0, 2, x, y, z
          | 2, 6, 0, x, y, z | 6, 2, 0, x, y, z => exact Rat.mul_assoc x y z
          | 0, 0, 4, x, y, z => exact Prod.ext (Rat.mul_assoc x y z.1) (Rat.mul_assoc x y z.2)
          | 0, 4, 0, x, y, z => exact Prod.ext (Rat.mul_assoc x y.1 z) (Rat.mul_assoc x y.2 z)
          | 4, 0, 0, x, y, z => exact Prod.ext (Rat.mul_assoc x.1 y z) (Rat.mul_assoc x.2 y z)
          | 0, 2, 2, x, y, z | 2, 0, 2, x, y, z | 2, 2, 0, x, y, z =>
            exact Prod.ext (Rat.mul_assoc x y z) (Rat.mul_assoc x y z)
          | 0, 2, 4, x, y, z => exact Rat.mul_assoc x y (z.1 + z.2)
          | 0, 4, 2, (x : Rat), y, (z : Rat) =>
            show (x * y.1 + x * y.2) * z = x * ((y.1 + y.2) * z); rw [← Rat.mul_add, Rat.mul_assoc]
          | 2, 0, 4, (x : Rat), (y : Rat), z =>
            show (x * y) * (z.1 + z.2) = x * (y * z.1 + y * z.2); rw [← Rat.mul_add, Rat.mul_assoc]
          | 4, 0, 2, x, (y : Rat), (z : Rat) =>
            show (x.1 * y + x.2 * y) * z = (x.1 + x.2) * (y * z); rw [← Rat.add_mul, Rat.mul_assoc]
          | 2, 4, 0, (x : Rat), y, (z : Rat) =>
            show (x * (y.1 + y.2)) * z = x * (y.1 * z + y.2 * z); rw [← Rat.add_mul, Rat.mul_assoc]
          | 4, 2, 0, x, y, z => exact Rat.mul_assoc (x.1 + x.2) y z
          | 0, 4, 4, (x : Rat), y, z =>
            show (x * y.1) * z.1 + (x * y.2) * z.2 = x * (y.1 * z.1 + y.2 * z.2); rw [Rat.mul_add, Rat.mul_assoc, Rat.mul_assoc]
          | 4, 0, 4, x, (y : Rat), z =>
            show (x.1 * y) * z.1 + (x.2 * y) * z.2 = x.1 * (y * z.1) + x.2 * (y * z.2); rw [Rat.mul_assoc, Rat.mul_assoc]
          | 4, 4, 0, x, y, (z : Rat) =>
            show (x.1 * y.1 + x.2 * y.2) * z = x.1 * (y.1 * z) + x.2 * (y.2 * z); rw [Rat.add_mul, Rat.mul_assoc, Rat.mul_assoc]
          | 2, 2, 2, (x : Rat), (y : Rat), (z : Rat) =>
            show (x * y + x * y) * z = x * (y * z + y * z); rw [Rat.add_mul, Rat.mul_add, Rat.mul_assoc]
          | 2, 2, 4, (x : Rat), (y : Rat), z =>
            show (x * y) * z.1 + (x * y) * z.2 = x * (y * (z.1 + z.2)); rw [← Rat.mul_add, Rat.mul_assoc]
          | 2, 4, 2, x, y, z => exact Rat.mul_assoc x (y.1 + y.2) z
          | 4, 2, 2, x, (y : Rat), (z : Rat) =>
            show ((x.1 + x.2) * y) * z = x.1 * (y * z) + x.2 * (y * z)
            rw [Rat.add_mul, Rat.add_mul, Rat.mul_assoc, Rat.mul_assoc]
          | 1, _, _, _, _, _ | 3, _, _, _, _, _ | 5, _, _, _, _, _ | 7, _, _, _, _, _ | _ + 9, _, _, _, _, _ => omega
          | _, 1, _, _, _, _ | _, 3, _, _, _, _ | _, 5, _, _, _, _ | _, 7, _, _, _, _ | _, _ + 9, _, _, _, _ => omega
          | _, _, 1, _, _, _ | _, _, 3, _, _, _ | _, _, 5, _, _, _ | _, _, 7, _, _, _ | _, _, _ + 9, _, _, _ => omega
          | 0, 2, 8, _, _, _ | 0, 4, 6, _, _, _ | 0, 4, 8, _, _, _ | 0, 6, 4, _, _, _ | 0, 6, 6, _, _, _ | 0, 6, 8, _, _, _ | 0, 8, 2, _, _, _ | 0, 8, 4, _, _, _ | 0, 8, 6, _, _, _ | 0, 8, 8, _, _, _ => omega
          | 2, 0, 8, _, _, _ | 2, 2, 6, _, _, _ | 2, 2, 8, _, _, _ | 2, 4, 4, _, _, _ | 2, 4, 6, _, _, _ | 2, 4, 8, _, _, _ | 2, 6, 2, _, _, _ | 2, 6, 4, _, _, _ | 2, 6, 6, _, _, _ | 2, 6, 8, _, _, _ | 2, 8, 0, _, _, _ | 2, 8, 2, _, _, _ | 2, 8, 4, _, _, _ | 2, 8, 6, _, _, _ | 2, 8, 8, _, _, _ => omega
          | 4, 0, 6, _, _, _ | 4, 0, 8, _, _, _ | 4, 2, 4, _, _, _ | 4, 2, 6, _, _, _ | 4, 2, 8, _, _, _ | 4, 4, 2, _, _, _ | 4, 4, 4, _, _, _ | 4, 4, 6, _, _, _ | 4, 4, 8, _, _, _ | 4, 6, 0, _, _, _ | 4, 6, 2, _, _, _ | 4, 6, 4, _, _, _ | 4, 6, 6, _, _, _ | 4, 6, 8, _, _, _ | 4, 8, 0, _, _, _ | 4, 8, 2, _, _, _ | 4, 8, 4, _, _, _ | 4, 8, 6, _, _, _ | 4, 8, 8, _, _, _ => omega
          | 6, 0, 4, _, _, _ | 6, 0, 6, _, _, _ | 6, 0, 8, _, _, _ | 6, 2, 2, _, _, _ | 6, 2, 4, _, _, _ | 6, 2, 6, _, _, _ | 6, 2, 8, _, _, _ | 6, 4, 0, _, _, _ | 6, 4, 2, _, _, _ | 6, 4, 4, _, _, _ | 6, 4, 6, _, _, _ | 6, 4, 8, _, _, _ | 6, 6, 0, _, _, _ | 6, 6, 2, _, _, _ | 6, 6, 4, _, _, _ | 6, 6, 6, _, _, _ | 6, 6, 8, _, _, _ | 6, 8, 0, _, _, _ | 6, 8, 2, _, _, _ | 6, 8, 4, _, _, _ | 6, 8, 6, _, _, _ | 6, 8, 8, _, _, _ => omega
          | 8, 0, 2, _, _, _ | 8, 0, 4, _, _, _ | 8, 0, 6, _, _, _ | 8, 0, 8, _, _, _ | 8, 2, 0, _, _, _ | 8, 2, 2, _, _, _ | 8, 2, 4, _, _, _ | 8, 2, 6, _, _, _ | 8, 2, 8, _, _, _ | 8, 4, 0, _, _, _ | 8, 4, 2, _, _, _ | 8, 4, 4, _, _, _ | 8, 4, 6, _, _, _ | 8, 4, 8, _, _, _ | 8, 6, 0, _, _, _ | 8, 6, 2, _, _, _ | 8, 6, 4, _, _, _ | 8, 6, 6, _, _, _ | 8, 6, 8, _, _, _ | 8, 8, 0, _, _, _ | 8, 8, 2, _, _, _ | 8, 8, 4, _, _, _ | 8, 8, 6, _, _, _ | 8, 8, 8, _, _, _ => omega

def q4Alg : QGradedAlg where
  H := q4CohomType
  zero := q4Zero
  add := q4Add
  neg := q4Neg
  smul := q4Smul
  one := (1 : Rat)
  cup := q4Cup
  add_assoc := fun {k} => match k with
    | 0 | 2 | 6 | 8 => fun x y z => by dsimp only [q4Add]; exact Rat.add_assoc x y z
    | 4 => fun x y z => Prod.ext (Rat.add_assoc x.1 y.1 z.1) (Rat.add_assoc x.2 y.2 z.2)
    | 1 | 3 | 5 | 7 | _ + 9 => fun _ _ _ => rfl
  zero_add := fun {k} => match k with
    | 0 | 2 | 6 | 8 => fun x => by dsimp only [q4Add, q4Zero]; exact Rat.zero_add x
    | 4 => fun x => Prod.ext (Rat.zero_add x.1) (Rat.zero_add x.2)
    | 1 | 3 | 5 | 7 | _ + 9 => fun x => by cases x; rfl
  add_comm := fun {k} => match k with
    | 0 | 2 | 6 | 8 => fun x y => by dsimp only [q4Add]; exact Rat.add_comm x y
    | 4 => fun x y => Prod.ext (Rat.add_comm x.1 y.1) (Rat.add_comm x.2 y.2)
    | 1 | 3 | 5 | 7 | _ + 9 => fun _ _ => rfl
  add_left_neg := fun {k} => match k with
    | 0 | 2 | 6 | 8 => fun x => by dsimp only [q4Add, q4Neg, q4Zero]; exact Rat.neg_add_cancel x
    | 4 => fun x => Prod.ext (Rat.neg_add_cancel x.1) (Rat.neg_add_cancel x.2)
    | 1 | 3 | 5 | 7 | _ + 9 => fun _ => rfl
  smul_add := fun {k} => match k with
    | 0 | 2 | 6 | 8 => fun c x y => by dsimp only [q4Smul, q4Add]; exact Rat.mul_add c x y
    | 4 => fun c x y => Prod.ext (Rat.mul_add c x.1 y.1) (Rat.mul_add c x.2 y.2)
    | 1 | 3 | 5 | 7 | _ + 9 => fun _ _ _ => rfl
  add_smul := fun {k} => match k with
    | 0 | 2 | 6 | 8 => fun c d x => by dsimp only [q4Smul, q4Add]; exact Rat.add_mul c d x
    | 4 => fun c d x => Prod.ext (Rat.add_mul c d x.1) (Rat.add_mul c d x.2)
    | 1 | 3 | 5 | 7 | _ + 9 => fun _ _ _ => rfl
  smul_mul := fun {k} => match k with
    | 0 | 2 | 6 | 8 => fun c d x => by dsimp only [q4Smul]; exact Rat.mul_assoc c d x
    | 4 => fun c d x => Prod.ext (Rat.mul_assoc c d x.1) (Rat.mul_assoc c d x.2)
    | 1 | 3 | 5 | 7 | _ + 9 => fun _ _ _ => rfl
  one_smul := fun {k} => match k with
    | 0 | 2 | 6 | 8 => fun x => by dsimp only [q4Smul]; exact Rat.one_mul x
    | 4 => fun x => Prod.ext (Rat.one_mul x.1) (Rat.one_mul x.2)
    | 1 | 3 | 5 | 7 | _ + 9 => fun x => by cases x; rfl
  cup_add_left := fun {p q} => match p, q with
    | 0, 0 | 0, 2 | 0, 6 | 0, 8 | 2, 0 | 6, 0 | 8, 0 | 2, 6 | 6, 2 => fun x y z => by
      dsimp only [q4Cup, q4Add]; exact Rat.add_mul x y z
    | 0, 4 => fun x y z => by dsimp only [q4Cup, q4Add]; exact Prod.ext (Rat.add_mul x y z.1) (Rat.add_mul x y z.2)
    | 4, 0 => fun x y z => by dsimp only [q4Cup, q4Add]; exact Prod.ext (Rat.add_mul x.1 y.1 z) (Rat.add_mul x.2 y.2 z)
    | 2, 2 => fun x y z => by dsimp only [q4Cup, q4Add]; exact Prod.ext (Rat.add_mul x y z) (Rat.add_mul x y z)
    | 2, 4 => fun x y z => by dsimp only [q4Cup, q4Add]; exact Rat.add_mul x y (z.1 + z.2)
    | 4, 2 => fun x y (z : Rat) => by
      show ((x.1 + y.1) + (x.2 + y.2)) * z = (x.1 + x.2) * z + (y.1 + y.2) * z
      rw [← Rat.add_mul]
      congr 1
      rw [Rat.add_assoc, ← Rat.add_assoc y.1, Rat.add_comm y.1 x.2, Rat.add_assoc, ← Rat.add_assoc]
    | 4, 4 => fun x y z => by
      show (x.1 + y.1) * z.1 + (x.2 + y.2) * z.2 = (x.1 * z.1 + x.2 * z.2) + (y.1 * z.1 + y.2 * z.2)
      rw [Rat.add_mul, Rat.add_mul]
      rw [Rat.add_assoc, ← Rat.add_assoc (y.1 * z.1), Rat.add_comm (y.1 * z.1) (x.2 * z.2),
          Rat.add_assoc, ← Rat.add_assoc]
    | 1, _ | 3, _ | 5, _ | 7, _ | _ + 9, _ => fun _ _ _ => by dsimp only [q4Cup]; exact (q4Add_zero_self _).symm
    | 0, 1 | 0, 3 | 0, 5 | 0, 7 | 0, _ + 9 => fun _ _ _ => rfl
    | 2, 1 | 2, 3 | 2, 5 | 2, 7 | 2, 8 | 2, _ + 9 => fun _ _ _ => rfl
    | 4, 1 | 4, 3 | 4, 5 | 4, 6 | 4, 7 | 4, 8 | 4, _ + 9 => fun _ _ _ => rfl
    | 6, 1 | 6, 3 | 6, 4 | 6, 5 | 6, 6 | 6, 7 | 6, 8 | 6, _ + 9 => fun _ _ _ => rfl
    | 8, 1 | 8, 2 | 8, 3 | 8, 4 | 8, 5 | 8, 6 | 8, 7 | 8, 8 | 8, _ + 9 => fun _ _ _ => rfl
  cup_add_right := fun {p q} => match p, q with
    | 0, 0 | 0, 2 | 0, 6 | 0, 8 | 2, 0 | 6, 0 | 8, 0 | 2, 6 | 6, 2 => fun x y z => by
      dsimp only [q4Cup, q4Add]; exact Rat.mul_add x y z
    | 0, 4 => fun x y z => by dsimp only [q4Cup, q4Add]; exact Prod.ext (Rat.mul_add x y.1 z.1) (Rat.mul_add x y.2 z.2)
    | 4, 0 => fun x y z => by dsimp only [q4Cup, q4Add]; exact Prod.ext (Rat.mul_add x.1 y z) (Rat.mul_add x.2 y z)
    | 2, 2 => fun x y z => by dsimp only [q4Cup, q4Add]; exact Prod.ext (Rat.mul_add x y z) (Rat.mul_add x y z)
    | 2, 4 => fun (x : Rat) y z => by
      show x * ((y.1 + z.1) + (y.2 + z.2)) = x * (y.1 + y.2) + x * (z.1 + z.2)
      rw [← Rat.mul_add]
      congr 1
      rw [Rat.add_assoc, ← Rat.add_assoc z.1, Rat.add_comm z.1 y.2, Rat.add_assoc, ← Rat.add_assoc]
    | 4, 2 => fun x y z => by dsimp only [q4Cup, q4Add]; exact Rat.mul_add (x.1 + x.2) y z
    | 4, 4 => fun x y z => by
      show x.1 * (y.1 + z.1) + x.2 * (y.2 + z.2) = (x.1 * y.1 + x.2 * y.2) + (x.1 * z.1 + x.2 * z.2)
      rw [Rat.mul_add, Rat.mul_add]
      rw [Rat.add_assoc, ← Rat.add_assoc (x.1 * z.1), Rat.add_comm (x.1 * z.1) (x.2 * y.2),
          Rat.add_assoc, ← Rat.add_assoc]
    | 1, _ | 3, _ | 5, _ | 7, _ | _ + 9, _ => fun _ _ _ => by dsimp only [q4Cup]; exact (q4Add_zero_self _).symm
    | 0, 1 | 0, 3 | 0, 5 | 0, 7 | 0, _ + 9 => fun _ _ _ => rfl
    | 2, 1 | 2, 3 | 2, 5 | 2, 7 | 2, 8 | 2, _ + 9 => fun _ _ _ => rfl
    | 4, 1 | 4, 3 | 4, 5 | 4, 6 | 4, 7 | 4, 8 | 4, _ + 9 => fun _ _ _ => rfl
    | 6, 1 | 6, 3 | 6, 4 | 6, 5 | 6, 6 | 6, 7 | 6, 8 | 6, _ + 9 => fun _ _ _ => rfl
    | 8, 1 | 8, 2 | 8, 3 | 8, 4 | 8, 5 | 8, 6 | 8, 7 | 8, 8 | 8, _ + 9 => fun _ _ _ => rfl
  cup_smul_left := fun {p q} => match p, q with
    | 0, 0 | 0, 2 | 0, 6 | 0, 8 | 2, 0 | 6, 0 | 8, 0 | 2, 6 | 6, 2 => fun c x y => by
      dsimp only [q4Cup, q4Smul]; exact Rat.mul_assoc c x y
    | 0, 4 => fun c x y => by dsimp only [q4Cup, q4Smul]; exact Prod.ext (Rat.mul_assoc c x y.1) (Rat.mul_assoc c x y.2)
    | 4, 0 => fun c x y => by dsimp only [q4Cup, q4Smul]; exact Prod.ext (Rat.mul_assoc c x.1 y) (Rat.mul_assoc c x.2 y)
    | 2, 2 => fun c x y => by dsimp only [q4Cup, q4Smul]; exact Prod.ext (Rat.mul_assoc c x y) (Rat.mul_assoc c x y)
    | 2, 4 => fun c x y => by dsimp only [q4Cup, q4Smul]; exact Rat.mul_assoc c x (y.1 + y.2)
    | 4, 2 => fun c x (y : Rat) => by
      show (c * x.1 + c * x.2) * y = c * ((x.1 + x.2) * y)
      rw [← Rat.mul_add, Rat.mul_assoc]
    | 4, 4 => fun c x y => by
      show (c * x.1) * y.1 + (c * x.2) * y.2 = c * (x.1 * y.1 + x.2 * y.2)
      rw [Rat.mul_add, Rat.mul_assoc, Rat.mul_assoc]
    | 1, _ | 3, _ | 5, _ | 7, _ | _ + 9, _ => fun c _ _ => by dsimp only [q4Cup]; exact (q4Smul_zero c _).symm
    | 0, 1 | 0, 3 | 0, 5 | 0, 7 | 0, _ + 9 => fun _ _ _ => rfl
    | 2, 1 | 2, 3 | 2, 5 | 2, 7 | 2, 8 | 2, _ + 9 => fun _ _ _ => rfl
    | 4, 1 | 4, 3 | 4, 5 | 4, 6 | 4, 7 | 4, 8 | 4, _ + 9 => fun _ _ _ => rfl
    | 6, 1 | 6, 3 | 6, 4 | 6, 5 | 6, 6 | 6, 7 | 6, 8 | 6, _ + 9 => fun _ _ _ => rfl
    | 8, 1 | 8, 2 | 8, 3 | 8, 4 | 8, 5 | 8, 6 | 8, 7 | 8, 8 | 8, _ + 9 => fun _ _ _ => rfl
  cup_smul_right := fun {p q} => match p, q with
    | 0, 0 | 0, 2 | 0, 6 | 0, 8 | 2, 0 | 6, 0 | 8, 0 | 2, 6 | 6, 2 => fun c (x : Rat) (y : Rat) => by
      show x * (c * y) = c * (x * y); rw [← Rat.mul_assoc, Rat.mul_comm x c, Rat.mul_assoc]
    | 0, 4 => fun c (x : Rat) y =>
      Prod.ext (by show x * (c * y.1) = c * (x * y.1); rw [← Rat.mul_assoc, Rat.mul_comm x c, Rat.mul_assoc])
               (by show x * (c * y.2) = c * (x * y.2); rw [← Rat.mul_assoc, Rat.mul_comm x c, Rat.mul_assoc])
    | 4, 0 => fun c x (y : Rat) =>
      Prod.ext (by show x.1 * (c * y) = c * (x.1 * y); rw [← Rat.mul_assoc, Rat.mul_comm x.1 c, Rat.mul_assoc])
               (by show x.2 * (c * y) = c * (x.2 * y); rw [← Rat.mul_assoc, Rat.mul_comm x.2 c, Rat.mul_assoc])
    | 2, 2 => fun c (x : Rat) (y : Rat) =>
      Prod.ext (by show x * (c * y) = c * (x * y); rw [← Rat.mul_assoc, Rat.mul_comm x c, Rat.mul_assoc])
               (by show x * (c * y) = c * (x * y); rw [← Rat.mul_assoc, Rat.mul_comm x c, Rat.mul_assoc])
    | 2, 4 => fun c (x : Rat) y => by
      show x * (c * y.1 + c * y.2) = c * (x * (y.1 + y.2))
      rw [← Rat.mul_add, ← Rat.mul_assoc, Rat.mul_comm x c, Rat.mul_assoc]
    | 4, 2 => fun c x (y : Rat) => by
      show (x.1 + x.2) * (c * y) = c * ((x.1 + x.2) * y)
      rw [← Rat.mul_assoc, Rat.mul_comm (x.1 + x.2) c, Rat.mul_assoc]
    | 4, 4 => fun c x y => by
      show x.1 * (c * y.1) + x.2 * (c * y.2) = c * (x.1 * y.1 + x.2 * y.2)
      rw [Rat.mul_add, ← Rat.mul_assoc x.1, Rat.mul_comm x.1 c, Rat.mul_assoc c,
          ← Rat.mul_assoc x.2, Rat.mul_comm x.2 c, Rat.mul_assoc c]
    | 1, _ | 3, _ | 5, _ | 7, _ | _ + 9, _ => fun c _ _ => by dsimp only [q4Cup]; exact (q4Smul_zero c _).symm
    | 0, 1 | 0, 3 | 0, 5 | 0, 7 | 0, _ + 9 => fun _ _ _ => rfl
    | 2, 1 | 2, 3 | 2, 5 | 2, 7 | 2, 8 | 2, _ + 9 => fun _ _ _ => rfl
    | 4, 1 | 4, 3 | 4, 5 | 4, 6 | 4, 7 | 4, 8 | 4, _ + 9 => fun _ _ _ => rfl
    | 6, 1 | 6, 3 | 6, 4 | 6, 5 | 6, 6 | 6, 7 | 6, 8 | 6, _ + 9 => fun _ _ _ => rfl
    | 8, 1 | 8, 2 | 8, 3 | 8, 4 | 8, 5 | 8, 6 | 8, 7 | 8, 8 | 8, _ + 9 => fun _ _ _ => rfl
  cup_one_left := fun {q} => match q with
    | 0 | 2 | 6 | 8 => fun x => by dsimp only [q4Cup, cast_eq]; exact Rat.one_mul x
    | 4 => fun x => by dsimp only [q4Cup, cast_eq]; exact Prod.ext (Rat.one_mul x.1) (Rat.one_mul x.2)
    | 1 | 3 | 5 | 7 | _ + 9 => fun x => by cases x; rfl
  cup_one_right := fun {p} => match p with
    | 0 | 2 | 6 | 8 => fun x => by dsimp only [q4Cup]; exact Rat.mul_one x
    | 4 => fun x => by dsimp only [q4Cup]; exact Prod.ext (Rat.mul_one x.1) (Rat.mul_one x.2)
    | 1 | 3 | 5 | 7 | _ + 9 => fun x => by cases x; rfl
  cup_assoc := q4Cup_assoc

theorem part2f :
    ∃ (A : QGradedAlg) (L : A.H 2) (P1 P2 : A.H 4) (ell : A.H 6) (pt : A.H 8),
      A.H = q4CohomType ∧
      pt ≠ A.zero 8 ∧
      A.cup L L = A.add P1 P2 ∧
      A.cup P1 P1 = pt ∧
      A.cup P2 P2 = pt ∧
      A.cup P1 P2 = A.zero 8 ∧
      A.cup P1 L = ell ∧
      A.cup P2 L = ell ∧
      A.cup ell L = pt ∧
      SatisfiesHardLefschetz A 4 L ∧
      SatisfiesPoincareDuality A 4 ∧
      ∃ (iPush4 : Rat × Rat → A.H 4) (jPull4 : A.H 4 → Unit),
        iPush4 (1, 0) = P1 ∧
        iPush4 (0, 1) = P2 ∧
        (∀ x : A.H 4, jPull4 x = () ↔ ∃ y : Rat × Rat, iPush4 y = x) ∧
        let b := A.add P1 (A.neg P2)
        b ≠ A.zero 4 ∧ IsPrimitive A 4 L 4 b ∧ jPull4 b = () := by
  refine ⟨q4Alg, (1 : Rat), ((1 : Rat), (0 : Rat)), ((0 : Rat), (1 : Rat)), (1 : Rat), (1 : Rat),
    rfl,
    show (1 : Rat) ≠ 0 by decide,
    by show ((1 : Rat) * 1, (1 : Rat) * 1) = ((1 : Rat) + 0, (0 : Rat) + 1); rw [Rat.one_mul, Rat.add_zero, Rat.zero_add],
    by show (1 : Rat) * 1 + (0 : Rat) * 0 = 1; rw [Rat.one_mul, Rat.zero_mul, Rat.add_zero],
    by show (0 : Rat) * 0 + (1 : Rat) * 1 = 1; rw [Rat.zero_mul, Rat.one_mul, Rat.zero_add],
    by show (1 : Rat) * 0 + (0 : Rat) * 1 = 0; rw [Rat.mul_zero, Rat.zero_mul, Rat.zero_add],
    by show ((1 : Rat) + 0) * 1 = 1; rw [Rat.add_zero, Rat.one_mul],
    by show ((0 : Rat) + 1) * 1 = 1; rw [Rat.zero_add, Rat.one_mul],
    by show (1 : Rat) * 1 = 1; exact Rat.one_mul 1,
    ?_, ?_, id, fun _ => (), rfl, rfl, fun x => ⟨fun _ => ⟨x, rfl⟩, fun _ => rfl⟩,
    by
      show ((1 : Rat) + -0, (0 : Rat) + -1) ≠ ((0 : Rat), (0 : Rat))
      intro h
      have h1 := congrArg Prod.fst h
      rw [show (-0 : Rat) = 0 by decide, Rat.add_zero] at h1
      exact absurd h1 (by decide),
    ⟨by omega, by
      show (((1 : Rat) + -0) + ((0 : Rat) + -1)) * (1 : Rat) = (0 : Rat)
      rw [show (-0 : Rat) = 0 by decide, Rat.add_zero, Rat.zero_add, Rat.add_neg_cancel, Rat.zero_mul]⟩, rfl⟩
  · -- SatisfiesHardLefschetz q4Alg 4 1
    intro k hk
    match k with
    | 0 =>
      have hval : ∀ x : Rat, lefschetzPow q4Alg (1 : Rat) 4 (k := 0) x = (x + x : Rat) := by
        intro x
        show (((x * 1) * 1 + (x * 1) * 1) * 1) * 1 = x + x
        rw [Rat.mul_one, Rat.mul_one, Rat.mul_one, Rat.mul_one]
      constructor
      · intro (x : Rat) (y : Rat) h
        change lefschetzPow q4Alg (1 : Rat) 4 (k := 0) x = lefschetzPow q4Alg (1 : Rat) 4 (k := 0) y at h
        rw [hval, hval] at h
        have h2 : (2 : Rat) * x = (2 : Rat) * y := by
          have : ∀ r : Rat, (2 : Rat) * r = r + r := by
            intro r; rw [show (2 : Rat) = 1 + 1 by decide +kernel, Rat.add_mul, Rat.one_mul]
          rw [this, this]; exact h
        have h3 := congrArg (fun z => (2 : Rat)⁻¹ * z) h2
        rw [← Rat.mul_assoc, ← Rat.mul_assoc, Rat.inv_mul_cancel (2 : Rat) (by decide), Rat.one_mul, Rat.one_mul] at h3
        exact h3
      · intro (z : Rat)
        refine ⟨(2 : Rat)⁻¹ * z, ?_⟩
        change lefschetzPow q4Alg (1 : Rat) 4 (k := 0) ((2 : Rat)⁻¹ * z) = z
        rw [hval, ← Rat.add_mul, show (2 : Rat)⁻¹ + (2 : Rat)⁻¹ = 1 by decide +kernel, Rat.one_mul]
    | 1 => exact ⟨fun x y _ => by cases x; cases y; rfl, fun _ => ⟨(), rfl⟩⟩
    | 2 =>
      have hval : ∀ x : Rat, lefschetzPow q4Alg (1 : Rat) 2 (k := 2) x = (x + x : Rat) := by
        intro x
        show (x * 1 + x * 1) * 1 = x + x
        rw [Rat.mul_one, Rat.mul_one]
      constructor
      · intro (x : Rat) (y : Rat) h
        change lefschetzPow q4Alg (1 : Rat) 2 (k := 2) x = lefschetzPow q4Alg (1 : Rat) 2 (k := 2) y at h
        rw [hval, hval] at h
        have h2 : (2 : Rat) * x = (2 : Rat) * y := by
          have : ∀ r : Rat, (2 : Rat) * r = r + r := by
            intro r; rw [show (2 : Rat) = 1 + 1 by decide +kernel, Rat.add_mul, Rat.one_mul]
          rw [this, this]; exact h
        have h3 := congrArg (fun z => (2 : Rat)⁻¹ * z) h2
        rw [← Rat.mul_assoc, ← Rat.mul_assoc, Rat.inv_mul_cancel (2 : Rat) (by decide), Rat.one_mul, Rat.one_mul] at h3
        exact h3
      · intro (z : Rat)
        refine ⟨(2 : Rat)⁻¹ * z, ?_⟩
        change lefschetzPow q4Alg (1 : Rat) 2 (k := 2) ((2 : Rat)⁻¹ * z) = z
        rw [hval, ← Rat.add_mul, show (2 : Rat)⁻¹ + (2 : Rat)⁻¹ = 1 by decide +kernel, Rat.one_mul]
    | 3 => exact ⟨fun x y _ => by cases x; cases y; rfl, fun _ => ⟨(), rfl⟩⟩
    | 4 => exact ⟨fun _ _ h => h, fun z => ⟨z, rfl⟩⟩
    | _ + 5 => omega
  · -- SatisfiesPoincareDuality q4Alg 4
    refine ⟨?_, id, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
    · intro k hk x
      match k with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => omega
      | _ + 9 => cases x; rfl
    · intro k hk x hx
      match k with
      | 0 =>
        let r : Rat := x
        have h := hx (1 : Rat)
        change r * (1 : Rat) = 0 at h
        rw [Rat.mul_one] at h; exact h
      | 2 =>
        let r : Rat := x
        have h := hx (1 : Rat)
        change r * (1 : Rat) = 0 at h
        rw [Rat.mul_one] at h; exact h
      | 4 =>
        have h1 := hx ((1 : Rat), (0 : Rat))
        have h2 := hx ((0 : Rat), (1 : Rat))
        change x.1 * (1 : Rat) + x.2 * 0 = 0 at h1
        change x.1 * (0 : Rat) + x.2 * 1 = 0 at h2
        rw [Rat.mul_one, Rat.mul_zero, Rat.add_zero] at h1
        rw [Rat.mul_zero, Rat.mul_one, Rat.zero_add] at h2
        exact Prod.ext h1 h2
      | 6 =>
        let r : Rat := x
        have h := hx (1 : Rat)
        change r * (1 : Rat) = 0 at h
        rw [Rat.mul_one] at h; exact h
      | 8 =>
        let r : Rat := x
        have h := hx (1 : Rat)
        change r * (1 : Rat) = 0 at h
        rw [Rat.mul_one] at h; exact h
      | 1 | 3 | 5 | 7 => cases x; rfl
      | _ + 9 => omega

end Mo299211Proof

theorem OMA.solution : type_of% @OMA.S_mo_299211.main :=
  ⟨fun A N L hHL => Mo299211Proof.part1 A N L hHL,
   ⟨Mo299211Proof.part2a,
    Mo299211Proof.part2b,
    Mo299211Proof.part2c,
    Mo299211Proof.part2d,
    Mo299211Proof.part2e,
    Mo299211Proof.part2f⟩⟩
