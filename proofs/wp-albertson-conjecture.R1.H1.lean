import OMAReductions.R_wp_albertson_conjecture_R1

-- Credit: @dynamicwebpaige

/-!
# Proof of `H1` for `wp-albertson-conjecture.R1`

Proves `crossingNumber (⊤ : SimpleGraph (Fin n)) ≤ crossingNumber G` for every finite simple graph
`G` in `OMA.R_wp_albertson_conjecture_R1.H1`:

1. **All `n ≤ 4`**: Constructs an explicit straight-line planar drawing of `K_4` with vertices at
   `(0, 0), (4, 0), (0, 4), (1, 1)` and proves by linear arithmetic that no edge interior meets any
   vertex and no two distinct edges intersect in their interiors. Restricting via `Fin.castLE`
   yields `crossingNumber (⊤ : SimpleGraph (Fin n)) = 0 ≤ crossingNumber G` for every `n ≤ 4`.
2. **All graphs containing a `K_n`-subdivision for every `n : ℕ`**: Given any `d : Drawing G`,
   lifts `d` to `d' : Drawing (⊤ : SimpleGraph (Fin n))` by placing vertex `i` at `d.pos (b i)`
   and mapping each canonical edge `s(i, j)` (`i < j`) to the recursive `Path.trans` concatenation
   of the appropriately oriented `G`-edge curves along the branch path `p i j h`. Proves
   `d'.crossingPoints ⊆ d.crossingPoints` from internal-vertex avoidance and pairwise disjointness
   of distinct branch paths, hence `crossingNumber (⊤ : SimpleGraph (Fin n)) ≤ crossingNumber G`
   via `Set.encard_le_encard` and `le_sInf`.
-/

namespace OMAProof.AlbertsonCross

open OMA.S_wp_albertson_conjecture

/-! ### Section 1: Canonical edge orientation on `Fin n` -/

private def sym2MinMax {n : ℕ} : Sym2 (Fin n) → Fin n × Fin n :=
  Sym2.lift ⟨fun u v => (min u v, max u v), fun u v => by simp [min_comm, max_comm]⟩

private lemma sym2MinMax_mk {n : ℕ} (u v : Fin n) :
    sym2MinMax s(u, v) = (min u v, max u v) := rfl

private lemma sym2MinMax_lt {n : ℕ} (e : (⊤ : SimpleGraph (Fin n)).edgeSet) :
    (sym2MinMax e.1).1 < (sym2MinMax e.1).2 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := by simpa [SimpleGraph.mem_edgeSet] using he
    change min u v < max u v
    rcases lt_or_gt_of_ne huv with h | h
    · simp [min_eq_left h.le, max_eq_right h.le, h]
    · simp [min_eq_right h.le, max_eq_left h.le, h]

private lemma sym2MinMax_eq_edge {n : ℕ} (e : Sym2 (Fin n)) :
    s((sym2MinMax e).1, (sym2MinMax e).2) = e := by
  induction e using Sym2.ind with
  | _ u v =>
    change s(min u v, max u v) = s(u, v)
    rcases le_total u v with h | h
    · simp [min_eq_left h, max_eq_right h]
    · simp [min_eq_right h, max_eq_left h, Sym2.eq_swap]

private lemma sym2MinMax_injective {n : ℕ} : Function.Injective (@sym2MinMax n) := by
  intro e₁ e₂ h
  rw [← sym2MinMax_eq_edge e₁, ← sym2MinMax_eq_edge e₂, h]

private lemma unitInterval_pos_of_ne_zero {t : unitInterval} (ht : t ≠ 0) : 0 < (t : ℝ) :=
  lt_of_le_of_ne t.2.1 (fun h => ht (Subtype.ext h.symm))

private lemma unitInterval_lt_one_of_ne_one {t : unitInterval} (ht : t ≠ 1) : (t : ℝ) < 1 :=
  lt_of_le_of_ne t.2.2 (fun h => ht (Subtype.ext h))

/-! ### Section 2: Planar drawing of `K_n` for all `n ≤ 4` -/

private def k4Pos : Fin 4 → ℝ × ℝ
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (4, 0)
  | ⟨2, _⟩ => (0, 4)
  | ⟨3, _⟩ => (1, 1)

private lemma k4Pos_injective : Function.Injective k4Pos := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [k4Pos] at hij ⊢

private def segCurve (a b : ℝ × ℝ) : C(unitInterval, ℝ × ℝ) where
  toFun t := ((1 - (t : ℝ)) * a.1 + (t : ℝ) * b.1, (1 - (t : ℝ)) * a.2 + (t : ℝ) * b.2)
  continuous_toFun := by fun_prop

private lemma segCurve_zero (a b : ℝ × ℝ) : segCurve a b 0 = a := by
  ext <;> simp [segCurve]

private lemma segCurve_one (a b : ℝ × ℝ) : segCurve a b 1 = b := by
  ext <;> simp [segCurve]

private lemma k4_seg_no_vertex {i j w : Fin 4} (hij : i < j) {t : unitInterval}
    (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
    segCurve (k4Pos i) (k4Pos j) t ≠ k4Pos w := by
  intro h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  fin_cases i <;> fin_cases j
  all_goals
    first
    | exact absurd hij (by decide)
    | (fin_cases w <;> simp only [k4Pos, segCurve, ContinuousMap.coe_mk] at hx hy <;> linarith)

private lemma k4_seg_disjoint {i₁ j₁ i₂ j₂ : Fin 4} (h₁ : i₁ < j₁) (h₂ : i₂ < j₂)
    (hne : (i₁, j₁) ≠ (i₂, j₂)) {t₁ t₂ : unitInterval}
    (ht₁0 : 0 < (t₁ : ℝ)) (ht₁1 : (t₁ : ℝ) < 1)
    (ht₂0 : 0 < (t₂ : ℝ)) (ht₂1 : (t₂ : ℝ) < 1) :
    segCurve (k4Pos i₁) (k4Pos j₁) t₁ ≠ segCurve (k4Pos i₂) (k4Pos j₂) t₂ := by
  intro h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  fin_cases i₁ <;> fin_cases j₁
  all_goals
    first
    | exact absurd h₁ (by decide)
    | (fin_cases i₂ <;> fin_cases j₂ <;>
        first
        | exact absurd h₂ (by decide)
        | exact absurd rfl hne
        | (simp only [k4Pos, segCurve, ContinuousMap.coe_mk] at hx hy; linarith))

private def planarDrawingOfLeFour {n : ℕ} (hn : n ≤ 4) :
    Drawing (⊤ : SimpleGraph (Fin n)) where
  pos i := k4Pos (Fin.castLE hn i)
  injective_pos := k4Pos_injective.comp (Fin.castLE_injective hn)
  edgeCurve e :=
    segCurve (k4Pos (Fin.castLE hn (sym2MinMax e.1).1))
      (k4Pos (Fin.castLE hn (sym2MinMax e.1).2))
  endpoints := by
    intro e u v huv
    rw [huv, sym2MinMax_mk]
    rcases le_total u v with h | h
    · left
      simp [min_eq_left h, max_eq_right h, segCurve_zero, segCurve_one]
    · right
      simp [min_eq_right h, max_eq_left h, segCurve_zero, segCurve_one]
  no_vertex_interior := by
    intro e t ht0 ht1 w
    have hlt : Fin.castLE hn (sym2MinMax e.1).1 < Fin.castLE hn (sym2MinMax e.1).2 :=
      sym2MinMax_lt e
    exact k4_seg_no_vertex hlt (unitInterval_pos_of_ne_zero ht0) (unitInterval_lt_one_of_ne_one ht1)

private lemma planarDrawingOfLeFour_crossingPoints_empty {n : ℕ} (hn : n ≤ 4) :
    (planarDrawingOfLeFour hn).crossingPoints = ∅ := by
  ext p
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨e₁, e₂, t₁, t₂, hne, h1, h2, hnv⟩
  have ht₁0 : t₁ ≠ 0 := by
    intro h0
    subst h0
    have hp : p = k4Pos (Fin.castLE hn (sym2MinMax e₁.1).1) := by
      simpa [planarDrawingOfLeFour, segCurve_zero] using h1.symm
    exact hnv (sym2MinMax e₁.1).1 hp
  have ht₁1 : t₁ ≠ 1 := by
    intro h1'
    subst h1'
    have hp : p = k4Pos (Fin.castLE hn (sym2MinMax e₁.1).2) := by
      simpa [planarDrawingOfLeFour, segCurve_one] using h1.symm
    exact hnv (sym2MinMax e₁.1).2 hp
  have ht₂0 : t₂ ≠ 0 := by
    intro h0
    subst h0
    have hp : p = k4Pos (Fin.castLE hn (sym2MinMax e₂.1).1) := by
      simpa [planarDrawingOfLeFour, segCurve_zero] using h2.symm
    exact hnv (sym2MinMax e₂.1).1 hp
  have ht₂1 : t₂ ≠ 1 := by
    intro h1'
    subst h1'
    have hp : p = k4Pos (Fin.castLE hn (sym2MinMax e₂.1).2) := by
      simpa [planarDrawingOfLeFour, segCurve_one] using h2.symm
    exact hnv (sym2MinMax e₂.1).2 hp
  have hpair :
      (Fin.castLE hn (sym2MinMax e₁.1).1, Fin.castLE hn (sym2MinMax e₁.1).2) ≠
        (Fin.castLE hn (sym2MinMax e₂.1).1, Fin.castLE hn (sym2MinMax e₂.1).2) := by
    intro heq
    apply hne
    apply Subtype.ext
    apply sym2MinMax_injective
    exact Prod.ext
      (Fin.castLE_injective hn (congrArg Prod.fst heq))
      (Fin.castLE_injective hn (congrArg Prod.snd heq))
  have hlt₁ : Fin.castLE hn (sym2MinMax e₁.1).1 < Fin.castLE hn (sym2MinMax e₁.1).2 :=
    sym2MinMax_lt e₁
  have hlt₂ : Fin.castLE hn (sym2MinMax e₂.1).1 < Fin.castLE hn (sym2MinMax e₂.1).2 :=
    sym2MinMax_lt e₂
  exact k4_seg_disjoint hlt₁ hlt₂ hpair
    (unitInterval_pos_of_ne_zero ht₁0) (unitInterval_lt_one_of_ne_one ht₁1)
    (unitInterval_pos_of_ne_zero ht₂0) (unitInterval_lt_one_of_ne_one ht₂1)
    (h1.trans h2.symm)

private lemma crossingNumber_le_of_le_four {V : Type} (G : SimpleGraph V) {n : ℕ} (hn : n ≤ 4) :
    crossingNumber (⊤ : SimpleGraph (Fin n)) ≤ crossingNumber G := by
  have hzero : crossingNumber (⊤ : SimpleGraph (Fin n)) ≤ 0 := by
    have hmem : (0 : ℕ∞) ∈
        { m : ℕ∞ | ∃ d : Drawing (⊤ : SimpleGraph (Fin n)), (d.crossingPoints.encard : ℕ∞) = m } :=
      ⟨planarDrawingOfLeFour hn, by simp [planarDrawingOfLeFour_crossingPoints_empty hn]⟩
    exact sInf_le hmem
  exact le_trans hzero zero_le

/-! ### Section 3: Lifting drawings along a `K_n`-subdivision -/

private noncomputable def orientedPath {V : Type*} {G : SimpleGraph V} (d : Drawing G)
    {u v : V} (huv : G.Adj u v) : Path (d.pos u) (d.pos v) := by
  classical
  let e : G.edgeSet := ⟨s(u, v), huv⟩
  by_cases h : d.edgeCurve e 0 = d.pos u ∧ d.edgeCurve e 1 = d.pos v
  · exact
      { toContinuousMap := d.edgeCurve e
        source' := h.1
        target' := h.2 }
  · have h' : d.edgeCurve e 0 = d.pos v ∧ d.edgeCurve e 1 = d.pos u :=
      (d.endpoints e u v rfl).resolve_left h
    exact
      ({ toContinuousMap := d.edgeCurve e
         source' := h'.1
         target' := h'.2 } : Path (d.pos v) (d.pos u)).symm

private lemma orientedPath_interior {V : Type*} {G : SimpleGraph V} (d : Drawing G)
    {u v : V} (huv : G.Adj u v) {t : unitInterval} (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    ∃ s : unitInterval, s ≠ 0 ∧ s ≠ 1 ∧
      orientedPath d huv t = d.edgeCurve ⟨s(u, v), huv⟩ s := by
  classical
  dsimp only [orientedPath]
  split_ifs with h
  · exact ⟨t, ht0, ht1, rfl⟩
  · refine ⟨unitInterval.symm t, ?_, ?_, ?_⟩
    · intro hs
      apply ht1
      apply Subtype.ext
      have hval : 1 - (t : ℝ) = 0 := congrArg Subtype.val hs
      change (t : ℝ) = 1
      linarith
    · intro hs
      apply ht0
      apply Subtype.ext
      have hval : 1 - (t : ℝ) = 1 := congrArg Subtype.val hs
      change (t : ℝ) = 0
      linarith
    · rfl

private noncomputable def chainPath {V : Type*} {G : SimpleGraph V} (d : Drawing G) :
    ∀ (k : ℕ) (q : Fin (k + 2) → V)
      (_hadj : ∀ r : Fin (k + 1), G.Adj (q r.castSucc) (q r.succ)),
      Path (d.pos (q 0)) (d.pos (q (Fin.last (k + 1))))
  | 0, _q, hadj => orientedPath d (hadj 0)
  | k + 1, q, hadj =>
      (orientedPath d (hadj 0)).trans
        (chainPath d k (fun i => q i.succ) (fun r => hadj r.succ))

private lemma chainPath_interior_mem {V : Type*} {G : SimpleGraph V} (d : Drawing G) :
    ∀ (k : ℕ) (q : Fin (k + 2) → V)
      (hadj : ∀ r : Fin (k + 1), G.Adj (q r.castSucc) (q r.succ))
      (t : unitInterval), t ≠ 0 → t ≠ 1 →
      (∃ r : Fin (k + 2), 0 < r.1 ∧ r.1 < k + 1 ∧ chainPath d k q hadj t = d.pos (q r)) ∨
      (∃ (r : Fin (k + 1)) (s : unitInterval), s ≠ 0 ∧ s ≠ 1 ∧
        chainPath d k q hadj t = d.edgeCurve ⟨s(q r.castSucc, q r.succ), hadj r⟩ s)
  | 0, q, hadj, t, ht0, ht1 => by
      right
      rcases orientedPath_interior d (hadj 0) ht0 ht1 with ⟨s, hs0, hs1, hs⟩
      exact ⟨0, s, hs0, hs1, hs⟩
  | k + 1, q, hadj, t, ht0, ht1 => by
      have ht0' : 0 < (t : ℝ) := unitInterval_pos_of_ne_zero ht0
      have ht1' : (t : ℝ) < 1 := unitInterval_lt_one_of_ne_one ht1
      have htr :
          chainPath d (k + 1) q hadj t =
            if h : (t : ℝ) ≤ 1 / 2 then
              orientedPath d (hadj 0)
                ⟨2 * (t : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, h⟩⟩
            else
              chainPath d k (fun i => q i.succ) (fun r => hadj r.succ)
                ⟨2 * (t : ℝ) - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 h).le, t.2.2⟩⟩ :=
        Path.trans_apply (orientedPath d (hadj 0))
          (chainPath d k (fun i => q i.succ) (fun r => hadj r.succ)) t
      rcases lt_trichotomy (t : ℝ) (1 / 2) with hlt | heq | hgt
      · right
        rw [dif_pos (le_of_lt hlt)] at htr
        set u : unitInterval :=
          ⟨2 * (t : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, le_of_lt hlt⟩⟩
        have hu0 : u ≠ 0 := by
          intro h
          have hv : 2 * (t : ℝ) = 0 := congrArg Subtype.val h
          linarith
        have hu1 : u ≠ 1 := by
          intro h
          have hv : 2 * (t : ℝ) = 1 := congrArg Subtype.val h
          linarith
        rcases orientedPath_interior d (hadj 0) hu0 hu1 with ⟨s, hs0, hs1, hs⟩
        exact ⟨0, s, hs0, hs1, htr.trans hs⟩
      · left
        rw [dif_pos (le_of_eq heq)] at htr
        have hu1 :
            (⟨2 * (t : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, le_of_eq heq⟩⟩ :
              unitInterval) = 1 := by
          apply Subtype.ext
          change 2 * (t : ℝ) = 1
          linarith
        rw [hu1] at htr
        exact ⟨(0 : Fin (k + 2)).succ, Nat.zero_lt_one, by simp,
          htr.trans (orientedPath d (hadj 0)).target⟩
      · rw [dif_neg (not_le.mpr hgt)] at htr
        set u : unitInterval :=
          ⟨2 * (t : ℝ) - 1,
            unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 (not_le.mpr hgt)).le, t.2.2⟩⟩
        have hu0 : u ≠ 0 := by
          intro h
          have hv : 2 * (t : ℝ) - 1 = 0 := congrArg Subtype.val h
          linarith
        have hu1 : u ≠ 1 := by
          intro h
          have hv : 2 * (t : ℝ) - 1 = 1 := congrArg Subtype.val h
          linarith
        rcases chainPath_interior_mem d k (fun i => q i.succ) (fun r => hadj r.succ) u hu0 hu1
          with ⟨r', hr'0, hr'1, hEq⟩ | ⟨r', s, hs0, hs1, hEq⟩
        · left
          exact ⟨r'.succ, Nat.succ_pos _, Nat.succ_lt_succ hr'1, htr.trans hEq⟩
        · right
          exact ⟨r'.succ, s, hs0, hs1, htr.trans hEq⟩

private lemma crossingNumber_le_of_subdivision {V : Type} (G : SimpleGraph V) (n : ℕ)
    (b : Fin n ↪ V)
    (len : ∀ i j : Fin n, i < j → ℕ)
    (p : ∀ (i j : Fin n) (h : i < j), Fin (len i j h + 1) → V)
    (hlen : ∀ (i j : Fin n) (h : i < j), 1 ≤ len i j h)
    (hend : ∀ (i j : Fin n) (h : i < j),
      p i j h 0 = b i ∧ p i j h ⟨len i j h, Nat.lt_succ_self _⟩ = b j)
    (hadj : ∀ (i j : Fin n) (h : i < j) (r : Fin (len i j h)),
      G.Adj (p i j h r.castSucc) (p i j h r.succ))
    (havoid : ∀ (i j : Fin n) (h : i < j) (r : Fin (len i j h + 1)),
      0 < r.1 → r.1 < len i j h → p i j h r ∉ Set.range b)
    (hdisj : ∀ (i₁ j₁ : Fin n) (h₁ : i₁ < j₁) (i₂ j₂ : Fin n) (h₂ : i₂ < j₂),
      (i₁, j₁) ≠ (i₂, j₂) →
      ∀ (r₁ : Fin (len i₁ j₁ h₁ + 1)) (r₂ : Fin (len i₂ j₂ h₂ + 1)),
        0 < r₁.1 → r₁.1 < len i₁ j₁ h₁ → 0 < r₂.1 → r₂.1 < len i₂ j₂ h₂ →
        p i₁ j₁ h₁ r₁ ≠ p i₂ j₂ h₂ r₂) :
    crossingNumber (⊤ : SimpleGraph (Fin n)) ≤ crossingNumber G := by
  have internal_ne_other :
      ∀ {i₁ j₁ : Fin n} (h₁ : i₁ < j₁) {i₂ j₂ : Fin n} (h₂ : i₂ < j₂),
        (i₁, j₁) ≠ (i₂, j₂) →
        ∀ (a : Fin (len i₁ j₁ h₁ + 1)) (c : Fin (len i₂ j₂ h₂ + 1)),
          0 < a.1 → a.1 < len i₁ j₁ h₁ → p i₁ j₁ h₁ a ≠ p i₂ j₂ h₂ c := by
    intro i₁ j₁ h₁ i₂ j₂ h₂ hne a c ha0 ha1 hEq
    by_cases hc0 : c.1 = 0
    · have hc : c = 0 := Fin.ext hc0
      rw [hc, (hend i₂ j₂ h₂).1] at hEq
      exact havoid i₁ j₁ h₁ a ha0 ha1 ⟨i₂, hEq.symm⟩
    · by_cases hc1 : c.1 = len i₂ j₂ h₂
      · have hc : c = ⟨len i₂ j₂ h₂, Nat.lt_succ_self _⟩ := Fin.ext hc1
        rw [hc, (hend i₂ j₂ h₂).2] at hEq
        exact havoid i₁ j₁ h₁ a ha0 ha1 ⟨j₂, hEq.symm⟩
      · have hc0' : 0 < c.1 := Nat.pos_of_ne_zero hc0
        have hc1' : c.1 < len i₂ j₂ h₂ := lt_of_le_of_ne (Nat.lt_succ_iff.mp c.2) hc1
        exact hdisj i₁ j₁ h₁ i₂ j₂ h₂ hne a c ha0 ha1 hc0' hc1' hEq
  have path_edges_disjoint :
      ∀ {i₁ j₁ : Fin n} (h₁ : i₁ < j₁) {i₂ j₂ : Fin n} (h₂ : i₂ < j₂),
        (i₁, j₁) ≠ (i₂, j₂) →
        ∀ (r₁ : Fin (len i₁ j₁ h₁)) (r₂ : Fin (len i₂ j₂ h₂)),
          s(p i₁ j₁ h₁ r₁.castSucc, p i₁ j₁ h₁ r₁.succ) ≠
            s(p i₂ j₂ h₂ r₂.castSucc, p i₂ j₂ h₂ r₂.succ) := by
    intro i₁ j₁ h₁ i₂ j₂ h₂ hne r₁ r₂ hEq
    rw [Sym2.eq_iff] at hEq
    by_cases hr₁0 : 0 < r₁.1
    · rcases hEq with ⟨hA, _⟩ | ⟨hA, _⟩
      · exact internal_ne_other h₁ h₂ hne r₁.castSucc r₂.castSucc hr₁0 r₁.2 hA
      · exact internal_ne_other h₁ h₂ hne r₁.castSucc r₂.succ hr₁0 r₁.2 hA
    · by_cases hr₁1 : r₁.1 + 1 < len i₁ j₁ h₁
      · rcases hEq with ⟨_, hB⟩ | ⟨_, hB⟩
        · exact internal_ne_other h₁ h₂ hne r₁.succ r₂.succ (Nat.succ_pos _) hr₁1 hB
        · exact internal_ne_other h₁ h₂ hne r₁.succ r₂.castSucc (Nat.succ_pos _) hr₁1 hB
      · by_cases hr₂0 : 0 < r₂.1
        · rcases hEq with ⟨hA, _⟩ | ⟨_, hB⟩
          · exact internal_ne_other h₂ h₁ hne.symm r₂.castSucc r₁.castSucc hr₂0 r₂.2 hA.symm
          · exact internal_ne_other h₂ h₁ hne.symm r₂.castSucc r₁.succ hr₂0 r₂.2 hB.symm
        · by_cases hr₂1 : r₂.1 + 1 < len i₂ j₂ h₂
          · rcases hEq with ⟨_, hB⟩ | ⟨hA, _⟩
            · exact internal_ne_other h₂ h₁ hne.symm r₂.succ r₁.succ (Nat.succ_pos _) hr₂1 hB.symm
            · exact internal_ne_other h₂ h₁ hne.symm r₂.succ r₁.castSucc (Nat.succ_pos _) hr₂1 hA.symm
          · have hr₁_zero : r₁.castSucc = 0 := Fin.ext (by simp; omega)
            have hr₁_last : r₁.succ = ⟨len i₁ j₁ h₁, Nat.lt_succ_self _⟩ := Fin.ext (by simp; omega)
            have hr₂_zero : r₂.castSucc = 0 := Fin.ext (by simp; omega)
            have hr₂_last : r₂.succ = ⟨len i₂ j₂ h₂, Nat.lt_succ_self _⟩ := Fin.ext (by simp; omega)
            rw [hr₁_zero, hr₁_last, hr₂_zero, hr₂_last,
              (hend i₁ j₁ h₁).1, (hend i₁ j₁ h₁).2, (hend i₂ j₂ h₂).1, (hend i₂ j₂ h₂).2] at hEq
            rcases hEq with ⟨hi, hj⟩ | ⟨hij, hji⟩
            · exact hne (Prod.ext (b.injective hi) (b.injective hj))
            · have hi' : i₁ = j₂ := b.injective hij
              have hj' : j₁ = i₂ := b.injective hji
              subst hi'
              subst hj'
              exact lt_asymm h₁ h₂
  apply le_sInf
  rintro m ⟨d, rfl⟩
  let edgePath : ∀ (i j : Fin n) (h : i < j), Path (d.pos (b i)) (d.pos (b j)) := fun i j h =>
    let k := len i j h - 1
    have hk : k + 1 = len i j h := Nat.sub_add_cancel (hlen i j h)
    let q : Fin (k + 2) → V := fun r => p i j h ⟨r.1, by omega⟩
    let qadj : ∀ r : Fin (k + 1), G.Adj (q r.castSucc) (q r.succ) := fun r =>
      hadj i j h ⟨r.1, by omega⟩
    have hq0 : q 0 = b i := (hend i j h).1
    have hq1 : q (Fin.last (k + 1)) = b j := by
      change p i j h ⟨k + 1, by omega⟩ = b j
      have hidx : (⟨k + 1, by omega⟩ : Fin (len i j h + 1)) =
          ⟨len i j h, Nat.lt_succ_self _⟩ := Fin.ext hk
      rw [hidx]
      exact (hend i j h).2
    (chainPath d k q qadj).cast (congrArg d.pos hq0.symm) (congrArg d.pos hq1.symm)
  have edgePath_interior :
      ∀ (i j : Fin n) (h : i < j) (t : unitInterval), t ≠ 0 → t ≠ 1 →
        (∃ r : Fin (len i j h + 1), 0 < r.1 ∧ r.1 < len i j h ∧
          edgePath i j h t = d.pos (p i j h r)) ∨
        (∃ (r : Fin (len i j h)) (s : unitInterval), s ≠ 0 ∧ s ≠ 1 ∧
          edgePath i j h t =
            d.edgeCurve ⟨s(p i j h r.castSucc, p i j h r.succ), hadj i j h r⟩ s) := by
    intro i j h t ht0 ht1
    let k := len i j h - 1
    have hk : k + 1 = len i j h := Nat.sub_add_cancel (hlen i j h)
    let q : Fin (k + 2) → V := fun r => p i j h ⟨r.1, by omega⟩
    let qadj : ∀ r : Fin (k + 1), G.Adj (q r.castSucc) (q r.succ) := fun r =>
      hadj i j h ⟨r.1, by omega⟩
    have heval : edgePath i j h t = chainPath d k q qadj t := rfl
    rw [heval]
    rcases chainPath_interior_mem d k q qadj t ht0 ht1
      with ⟨r, hr0, hr1, hEq⟩ | ⟨r, s, hs0, hs1, hEq⟩
    · left
      exact ⟨⟨r.1, by omega⟩, hr0, hr1.trans_eq hk, hEq⟩
    · right
      exact ⟨⟨r.1, by omega⟩, s, hs0, hs1, hEq⟩
  let d' : Drawing (⊤ : SimpleGraph (Fin n)) :=
    { pos := fun i => d.pos (b i)
      injective_pos := d.injective_pos.comp b.injective
      edgeCurve := fun e => (edgePath (sym2MinMax e.1).1 (sym2MinMax e.1).2 (sym2MinMax_lt e)).toContinuousMap
      endpoints := by
        intro e u v huv
        have hlt := sym2MinMax_lt e
        have h0 : (edgePath (sym2MinMax e.1).1 (sym2MinMax e.1).2 hlt) 0 =
            d.pos (b (sym2MinMax e.1).1) :=
          (edgePath (sym2MinMax e.1).1 (sym2MinMax e.1).2 hlt).source
        have h1 : (edgePath (sym2MinMax e.1).1 (sym2MinMax e.1).2 hlt) 1 =
            d.pos (b (sym2MinMax e.1).2) :=
          (edgePath (sym2MinMax e.1).1 (sym2MinMax e.1).2 hlt).target
        change ((edgePath (sym2MinMax e.1).1 (sym2MinMax e.1).2 hlt) 0 = d.pos (b u) ∧
          (edgePath (sym2MinMax e.1).1 (sym2MinMax e.1).2 hlt) 1 = d.pos (b v)) ∨
          ((edgePath (sym2MinMax e.1).1 (sym2MinMax e.1).2 hlt) 0 = d.pos (b v) ∧
          (edgePath (sym2MinMax e.1).1 (sym2MinMax e.1).2 hlt) 1 = d.pos (b u))
        rw [h0, h1, huv, sym2MinMax_mk]
        rcases le_total u v with hle | hle
        · left
          simp [min_eq_left hle, max_eq_right hle]
        · right
          simp [min_eq_right hle, max_eq_left hle]
      no_vertex_interior := by
        intro e t ht0 ht1 w
        change edgePath (sym2MinMax e.1).1 (sym2MinMax e.1).2 (sym2MinMax_lt e) t ≠ d.pos (b w)
        rcases edgePath_interior (sym2MinMax e.1).1 (sym2MinMax e.1).2 (sym2MinMax_lt e) t ht0 ht1
          with ⟨r, hr0, hr1, hEq⟩ | ⟨r, s, hs0, hs1, hEq⟩
        · rw [hEq]
          intro hpos
          exact havoid (sym2MinMax e.1).1 (sym2MinMax e.1).2 (sym2MinMax_lt e) r hr0 hr1
            ⟨w, (d.injective_pos hpos).symm⟩
        · rw [hEq]
          exact d.no_vertex_interior _ s hs0 hs1 (b w) }
  refine le_trans (sInf_le ⟨d', rfl⟩) (Set.encard_le_encard ?_)
  rintro x ⟨e₁, e₂, t₁, t₂, hne, hx₁, hx₂, hnv⟩
  set i₁ := (sym2MinMax e₁.1).1
  set j₁ := (sym2MinMax e₁.1).2
  set i₂ := (sym2MinMax e₂.1).1
  set j₂ := (sym2MinMax e₂.1).2
  have h₁ : i₁ < j₁ := sym2MinMax_lt e₁
  have h₂ : i₂ < j₂ := sym2MinMax_lt e₂
  have hpair : (i₁, j₁) ≠ (i₂, j₂) := by
    intro h
    exact hne (Subtype.ext (sym2MinMax_injective h))
  have ht₁0 : t₁ ≠ 0 := by
    intro h0
    subst h0
    have : x = d.pos (b i₁) := by
      rw [← hx₁]
      exact (edgePath i₁ j₁ h₁).source
    exact hnv i₁ this
  have ht₁1 : t₁ ≠ 1 := by
    intro h1'
    subst h1'
    have : x = d.pos (b j₁) := by
      rw [← hx₁]
      exact (edgePath i₁ j₁ h₁).target
    exact hnv j₁ this
  have ht₂0 : t₂ ≠ 0 := by
    intro h0
    subst h0
    have : x = d.pos (b i₂) := by
      rw [← hx₂]
      exact (edgePath i₂ j₂ h₂).source
    exact hnv i₂ this
  have ht₂1 : t₂ ≠ 1 := by
    intro h1'
    subst h1'
    have : x = d.pos (b j₂) := by
      rw [← hx₂]
      exact (edgePath i₂ j₂ h₂).target
    exact hnv j₂ this
  have hx₁' : edgePath i₁ j₁ h₁ t₁ = x := hx₁
  have hx₂' : edgePath i₂ j₂ h₂ t₂ = x := hx₂
  rcases edgePath_interior i₁ j₁ h₁ t₁ ht₁0 ht₁1 with ⟨r₁, hr₁0, hr₁1, he₁⟩ | ⟨r₁, s₁, hs₁0, hs₁1, he₁⟩
  · rcases edgePath_interior i₂ j₂ h₂ t₂ ht₂0 ht₂1 with ⟨r₂, hr₂0, hr₂1, he₂⟩ | ⟨r₂, s₂, hs₂0, hs₂1, he₂⟩
    · exfalso
      have hpos : d.pos (p i₁ j₁ h₁ r₁) = d.pos (p i₂ j₂ h₂ r₂) := by
        rw [← he₁, hx₁', ← hx₂', he₂]
      exact hdisj i₁ j₁ h₁ i₂ j₂ h₂ hpair r₁ r₂ hr₁0 hr₁1 hr₂0 hr₂1 (d.injective_pos hpos)
    · exfalso
      have hpos : d.edgeCurve ⟨s(p i₂ j₂ h₂ r₂.castSucc, p i₂ j₂ h₂ r₂.succ), hadj i₂ j₂ h₂ r₂⟩ s₂ =
          d.pos (p i₁ j₁ h₁ r₁) := by
        rw [← he₂, hx₂', ← hx₁', he₁]
      exact d.no_vertex_interior _ s₂ hs₂0 hs₂1 (p i₁ j₁ h₁ r₁) hpos
  · rcases edgePath_interior i₂ j₂ h₂ t₂ ht₂0 ht₂1 with ⟨r₂, hr₂0, hr₂1, he₂⟩ | ⟨r₂, s₂, hs₂0, hs₂1, he₂⟩
    · exfalso
      have hpos : d.edgeCurve ⟨s(p i₁ j₁ h₁ r₁.castSucc, p i₁ j₁ h₁ r₁.succ), hadj i₁ j₁ h₁ r₁⟩ s₁ =
          d.pos (p i₂ j₂ h₂ r₂) := by
        rw [← he₁, hx₁', ← hx₂', he₂]
      exact d.no_vertex_interior _ s₁ hs₁0 hs₁1 (p i₂ j₂ h₂ r₂) hpos
    · refine ⟨⟨s(p i₁ j₁ h₁ r₁.castSucc, p i₁ j₁ h₁ r₁.succ), hadj i₁ j₁ h₁ r₁⟩,
        ⟨s(p i₂ j₂ h₂ r₂.castSucc, p i₂ j₂ h₂ r₂.succ), hadj i₂ j₂ h₂ r₂⟩,
        s₁, s₂, ?_, ?_, ?_, ?_⟩
      · intro hfeq
        exact path_edges_disjoint h₁ h₂ hpair r₁ r₂ (congrArg Subtype.val hfeq)
      · rw [← he₁, hx₁']
      · rw [← he₂, hx₂']
      · intro w hpw
        rw [← hx₁', he₁] at hpw
        exact d.no_vertex_interior _ s₁ hs₁0 hs₁1 w hpw

end OMAProof.AlbertsonCross

/-! ### Main theorem: proof of `H1` -/

theorem OMA.solution : OMA.R_wp_albertson_conjecture_R1.H1 := by
  intro V _ _ G n hcase _
  rcases hcase with hn | ⟨b, len, p, hlen, _, hend, hadj, havoid, hdisj⟩
  · exact OMAProof.AlbertsonCross.crossingNumber_le_of_le_four G hn
  · exact OMAProof.AlbertsonCross.crossingNumber_le_of_subdivision
      G n b len p hlen hend hadj havoid hdisj
