import OMAStatements.S_mo_314988

/-!
Source: https://mathoverflow.net/questions/314988
Credit: @Kay0k1

P is the closure of the complement of a sequence of thin strips around the lines a + n b = q.
-/

namespace OMA.S_mo_314988

open FirstOrder MeasureTheory

/-! ### Definability toolkit -/

section Tool

variable {L : FirstOrder.Language.{0, 0}} {M : Type} [L.Structure M] {α : Type}

def D (P : (α → M) → Prop) : Prop := ∃ φ : L.Formula α, ∀ v, φ.Realize v ↔ P v

def T (f : (α → M) → M) : Prop := ∃ t : L.Term α, ∀ v, t.realize v = f v

lemma D_imp {P Q : (α → M) → Prop} (hP : D (L := L) P) (hQ : D (L := L) Q) :
    D (L := L) fun v => P v → Q v := by
  obtain ⟨φ, h⟩ := hP; obtain ⟨ψ, k⟩ := hQ
  exact ⟨φ.imp ψ, fun v => by rw [Language.Formula.realize_imp, h, k]⟩

lemma D_and {P Q : (α → M) → Prop} (hP : D (L := L) P) (hQ : D (L := L) Q) :
    D (L := L) fun v => P v ∧ Q v := by
  obtain ⟨φ, h⟩ := hP; obtain ⟨ψ, k⟩ := hQ
  exact ⟨φ ⊓ ψ, fun v => by rw [Language.Formula.realize_inf, h, k]⟩

lemma D_not {P : (α → M) → Prop} (hP : D (L := L) P) : D (L := L) fun v => ¬ P v := by
  obtain ⟨φ, h⟩ := hP
  exact ⟨∼φ, fun v => by rw [Language.Formula.realize_not, h]⟩

lemma D_all {P : (α → M) → M → Prop}
    (hP : D (L := L) (α := α ⊕ Unit) fun w => P (w ∘ Sum.inl) (w (Sum.inr ()))) :
    D (L := L) fun v => ∀ x, P v x := by
  obtain ⟨φ, h⟩ := hP
  refine ⟨φ.iAlls Unit, fun v => ?_⟩
  rw [Language.Formula.realize_iAlls]
  constructor
  · intro H x
    exact (h _).1 (H fun _ => x)
  · intro H i
    exact (h _).2 (H (i ()))

lemma D_ex {P : (α → M) → M → Prop}
    (hP : D (L := L) (α := α ⊕ Unit) fun w => P (w ∘ Sum.inl) (w (Sum.inr ()))) :
    D (L := L) fun v => ∃ x, P v x := by
  have := D_not (D_all (P := fun v x => ¬ P v x) (D_not hP))
  simpa using this

lemma D_rel1 (r : L.Relations 1) {f : (α → M) → M} (hf : T (L := L) f) :
    D (L := L) fun v => Language.Structure.RelMap r ![f v] := by
  obtain ⟨t, h⟩ := hf
  refine ⟨r.formula₁ t, fun v => ?_⟩
  rw [Language.Formula.realize_rel₁, h]

lemma D_rel2 (r : L.Relations 2) {f g : (α → M) → M} (hf : T (L := L) f) (hg : T (L := L) g) :
    D (L := L) fun v => Language.Structure.RelMap r ![f v, g v] := by
  obtain ⟨t, h⟩ := hf; obtain ⟨u, k⟩ := hg
  refine ⟨r.formula₂ t u, fun v => ?_⟩
  rw [Language.Formula.realize_rel₂, h, k]

lemma T_fun0 (r : L.Functions 0) : T (L := L) fun _ : α → M => Language.Structure.funMap r ![] := by
  refine ⟨Language.Constants.term r, fun v => ?_⟩
  rw [Language.Term.realize_constants]; rfl

lemma T_fun2 (r : L.Functions 2) {f g : (α → M) → M} (hf : T (L := L) f) (hg : T (L := L) g) :
    T (L := L) fun v => Language.Structure.funMap r ![f v, g v] := by
  obtain ⟨t, h⟩ := hf; obtain ⟨u, k⟩ := hg
  refine ⟨r.apply₂ t u, fun v => ?_⟩
  rw [Language.Term.realize_functions_apply₂, h, k]

end Tool

/-! ### Definability of the integers from a generic point -/

section Def

variable {ι : Type} (S : ι → Set ℝ)

lemma defZ (i : ι) (Q : ℝ → Prop)
    (hQ : ∀ (α : Type) (f : (α → ℝ) → ℝ), @T (Lang ι) ℝ (realStr S) α f →
      @D (Lang ι) ℝ (realStr S) α fun v => Q (f v))
    (hZ : ∀ n : ℤ, Q n) (p : ℝ × ℝ) (h1 : ∀ n : ℤ, p.1 + n * p.2 ∉ S i)
    (h2 : ∀ k, Q k → k ∉ Zset → p.1 + k * p.2 ∈ S i) : DefinableFrom S Zset := by
  let _ := realStr S
  have key : ∀ x : ℝ, x ∈ Zset ↔ ∃ a, ∃ b,
      (Q 0 ∧ ¬ a + 0 * b ∈ S i) ∧ (∀ y, (Q y ∧ ¬ a + y * b ∈ S i) →
        ((Q (y + 1) ∧ ¬ a + (y + 1) * b ∈ S i) ∧ (∀ z, z + 1 = y → (Q z ∧ ¬ a + z * b ∈ S i))
          ∧ ¬ (0 < y ∧ y < 1))) ∧ (Q x ∧ ¬ a + x * b ∈ S i) := by
    intro x
    constructor
    · rintro ⟨n, rfl⟩
      have hm : ∀ y, (Q y ∧ ¬ p.1 + y * p.2 ∈ S i) → y ∈ Zset := fun y hy => by
        by_contra h
        exact hy.2 (h2 y hy.1 h)
      have hz : ∀ n : ℤ, Q (n : ℝ) ∧ ¬ p.1 + (n : ℝ) * p.2 ∈ S i := fun n => ⟨hZ n, h1 n⟩
      refine ⟨p.1, p.2, by simpa using hz 0, ?_, hz n⟩
      intro y hy
      obtain ⟨m, rfl⟩ := hm y hy
      refine ⟨by simpa using hz (m + 1), fun z hzz => ?_, fun h => ?_⟩
      · have : z = ((m - 1 : ℤ) : ℝ) := by push_cast; linarith
        rw [this]; exact hz _
      · have h3 : (0 : ℤ) < m := by exact_mod_cast h.1
        have h4 : m < (1 : ℤ) := by exact_mod_cast h.2
        omega
    · rintro ⟨a, b, -, hs, hx⟩
      have up : ∀ (n : ℕ) y, (Q y ∧ ¬ a + y * b ∈ S i) →
          (Q (y + n) ∧ ¬ a + (y + n) * b ∈ S i) := by
        intro n
        induction n with
        | zero => intro y hy; simpa using hy
        | succ n ih =>
          intro y hy
          have := (hs _ (ih y hy)).1
          push_cast
          rwa [← add_assoc]
      have dn : ∀ (n : ℕ) y, (Q y ∧ ¬ a + y * b ∈ S i) →
          (Q (y - n) ∧ ¬ a + (y - n) * b ∈ S i) := by
        intro n
        induction n with
        | zero => intro y hy; simpa using hy
        | succ n ih =>
          intro y hy
          exact (hs _ (ih y hy)).2.1 _ (by push_cast; ring)
      have hf : Q (Int.fract x) ∧ ¬ a + Int.fract x * b ∈ S i := by
        unfold Int.fract
        obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg ⌊x⌋
        · rw [hn]; exact_mod_cast dn n x hx
        · rw [hn]; push_cast; rw [sub_neg_eq_add]; exact up n x hx
      have h0 := (hs _ hf).2.2
      have : Int.fract x = 0 := by
        by_contra h
        exact h0 ⟨lt_of_le_of_ne (Int.fract_nonneg x) (Ne.symm h), Int.fract_lt_one x⟩
      exact ⟨⌊x⌋, by have := Int.fract_add_floor x; linarith⟩
  have t0 : ∀ α : Type, T (L := Lang ι) fun _ : α → ℝ => (0 : ℝ) := fun α =>
    T_fun0 (L := Lang ι) (M := ℝ) (Fn.zero)
  have t1 : ∀ α : Type, T (L := Lang ι) fun _ : α → ℝ => (1 : ℝ) := fun α =>
    T_fun0 (L := Lang ι) (M := ℝ) (Fn.one)
  have ta : ∀ (α : Type) (f g : (α → ℝ) → ℝ), T (L := Lang ι) f → T (L := Lang ι) g →
      T (L := Lang ι) fun v => f v + g v := fun α f g hf hg =>
    T_fun2 (L := Lang ι) (M := ℝ) (Fn.add) hf hg
  have tm : ∀ (α : Type) (f g : (α → ℝ) → ℝ), T (L := Lang ι) f → T (L := Lang ι) g →
      T (L := Lang ι) fun v => f v * g v := fun α f g hf hg =>
    T_fun2 (L := Lang ι) (M := ℝ) (Fn.mul) hf hg
  have dl : ∀ (α : Type) (f g : (α → ℝ) → ℝ), T (L := Lang ι) f → T (L := Lang ι) g →
      D (L := Lang ι) fun v => f v < g v := fun α f g hf hg =>
    D_rel2 (L := Lang ι) (M := ℝ) (Rl.lt) hf hg
  have dp : ∀ (α : Type) (f : (α → ℝ) → ℝ), T (L := Lang ι) f →
      D (L := Lang ι) fun v => f v ∈ S i := fun α f hf =>
    D_rel1 (L := Lang ι) (M := ℝ) (Rl.pred i) hf
  have de : ∀ (α : Type) (f g : (α → ℝ) → ℝ), T (L := Lang ι) f → T (L := Lang ι) g →
      D (L := Lang ι) fun v => f v = g v := by
    rintro α f g ⟨t, h⟩ ⟨u, k⟩
    exact ⟨t.equal u, fun v => by rw [Language.Formula.realize_equal, h, k]⟩
  have hD : D (L := Lang ι) fun v : Fin 1 → ℝ => v 0 ∈ Zset := by
    simp only [key]
    refine D_ex (D_ex (D_and (D_and (hQ _ _ (t0 _)) (D_not (dp _ _ ?_))) (D_and (D_all (D_imp
      (D_and (hQ _ _ ?_) (D_not (dp _ _ ?_))) (D_and (D_and (hQ _ _ ?_) (D_not (dp _ _ ?_)))
      (D_and (D_all (D_imp (de _ _ _ ?_ ?_) (D_and (hQ _ _ ?_) (D_not (dp _ _ ?_)))))
      (D_not (D_and (dl _ _ _ (t0 _) ?_) (dl _ _ _ ?_ (t1 _)))))))) (D_and (hQ _ _ ?_) (D_not (dp _ _ ?_))))))
    all_goals
      repeat' first
        | exact ⟨.var _, fun _ => rfl⟩
        | exact t0 _
        | exact t1 _
        | refine ta _ _ _ ?_ ?_
        | refine tm _ _ _ ?_ ?_
  obtain ⟨φ, hφ⟩ := hD
  unfold DefinableFrom Set.Definable₁
  rw [Set.empty_definable_iff]
  exact ⟨φ, by ext v; exact (hφ v).symm⟩

end Def

/-! ### The strips -/

/-- closed strip -/
def strip (n : ℤ) (q r : ℝ) : Set (ℝ × ℝ) := {p | |p.1 + n * p.2 - q| ≤ r}

lemma strip_closed (n : ℤ) (q r : ℝ) : IsClosed (strip n q r) :=
  isClosed_le (by fun_prop) continuous_const

lemma small (B : ℕ → Set (ℝ × ℝ)) (hB : ∀ j, IsOpen (B j)) (S : Set (ℝ × ℝ)) (hS : IsClosed S)
    (A : ℝ) (hA : 0 < A) (N : ℕ) (e : ℝ) (he : 0 < e) :
    ∃ g : ℝ, 0 < g ∧ g ≤ e / 2 ∧ ∀ j < N, (B j \ S).Nonempty →
      ∃ c, Metric.ball c (A * g) ⊆ B j \ S := by
  induction N with
  | zero => exact ⟨e / 2, by positivity, le_rfl, by simp⟩
  | succ N ih =>
    obtain ⟨g, hg, hge, h⟩ := ih
    by_cases hN : (B N \ S).Nonempty
    · obtain ⟨c, hc⟩ := hN
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 ((hB N).sdiff hS) c hc
      refine ⟨min g (ε / A), lt_min hg (by positivity), (min_le_left _ _).trans hge, ?_⟩
      intro j hj hne
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · obtain ⟨c', hc'⟩ := h j hj hne
        exact ⟨c', (Metric.ball_subset_ball
          (mul_le_mul_of_nonneg_left (min_le_left _ _) hA.le)).trans hc'⟩
      · refine ⟨c, (Metric.ball_subset_ball ?_).trans hb⟩
        calc A * min g (ε / A) ≤ A * (ε / A) := mul_le_mul_of_nonneg_left (min_le_right _ _) hA.le
          _ = ε := by field_simp
    · refine ⟨g, hg, hge, fun j hj hne => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact h j hj hne
      · exact absurd hne hN

/-- The data produced by the recursion. -/
lemma scheme (B : ℕ → Set (ℝ × ℝ)) (hB : ∀ j, IsOpen (B j)) (E : ℕ → ℤ × ℚ) :
    ∃ (e : ℕ → ℝ) (S : ℕ → Set (ℝ × ℝ)), (∀ m, 0 < e m) ∧ (∀ m, e (m + 1) ≤ e m / 2) ∧ S 0 = ∅ ∧
      (∀ m, S (m + 1) = S m ∪ strip (E m).1 (E m).2 (e m)) ∧
      ∀ m, ∀ j ≤ m, (B j \ S m).Nonempty →
        ∃ c, Metric.ball c (32 * ((m : ℝ) + 1) ^ 2 * e m) ⊆ B j \ S m := by
  choose! g g0 g1 g2 using fun (S : Set (ℝ × ℝ)) (m : ℕ) (e : ℝ)
    (h : IsClosed S ∧ 0 < e) => small B hB S h.1 (32 * ((m : ℝ) + 1) ^ 2) (by positivity) (m + 1) e h.2
  let st : ℕ → Set (ℝ × ℝ) × ℝ := fun m => Nat.rec (∅, g ∅ 0 1)
    (fun m s => (s.1 ∪ strip (E m).1 (E m).2 s.2, g (s.1 ∪ strip (E m).1 (E m).2 s.2) (m + 1) s.2)) m
  have st1 : ∀ m, st (m + 1) = ((st m).1 ∪ strip (E m).1 (E m).2 (st m).2,
    g ((st m).1 ∪ strip (E m).1 (E m).2 (st m).2) (m + 1) (st m).2) := fun m => rfl
  have ok : ∀ m, IsClosed (st m).1 ∧ 0 < (st m).2 := by
    intro m
    induction m with
    | zero => exact ⟨isClosed_empty, g0 ∅ 0 1 ⟨isClosed_empty, one_pos⟩⟩
    | succ m ih =>
      have hc := ih.1.union (strip_closed (E m).1 (E m).2 (st m).2)
      rw [st1]
      exact ⟨hc, g0 _ _ _ ⟨hc, ih.2⟩⟩
  refine ⟨fun m => (st m).2, fun m => (st m).1, fun m => (ok m).2, fun m => ?_, rfl,
    fun m => rfl, fun m => ?_⟩
  · have hc := (ok m).1.union (strip_closed (E m).1 (E m).2 (st m).2)
    show (st (m + 1)).2 ≤ _
    rw [st1]
    exact g1 _ _ _ ⟨hc, (ok m).2⟩
  · intro j hj
    cases m with
    | zero => exact g2 ∅ 0 1 ⟨isClosed_empty, one_pos⟩ j (by omega)
    | succ m =>
      have hc := (ok m).1.union (strip_closed (E m).1 (E m).2 (st m).2)
      simp only [st1]
      exact g2 _ _ _ ⟨hc, (ok m).2⟩ j (by omega)

lemma mono_S {S : ℕ → Set (ℝ × ℝ)} {F : ℕ → Set (ℝ × ℝ)} (h : ∀ m, S (m + 1) = S m ∪ F m) :
    Monotone S := monotone_nat_of_le_succ fun m => by rw [h]; exact Set.subset_union_left

/-- The lines of direction k near the centre of a good ball meet the complement of all strips. -/
lemma line (B : ℕ → Set (ℝ × ℝ)) (E : ℕ → ℤ × ℚ) (e : ℕ → ℝ) (S : ℕ → Set (ℝ × ℝ))
    (e0 : ∀ m, 0 < e m) (e1 : ∀ m, e (m + 1) ≤ e m / 2)
    (hS : ∀ m, S (m + 1) = S m ∪ strip (E m).1 (E m).2 (e m))
    (hb : ∀ m, ∀ j ≤ m, (B j \ S m).Nonempty →
        ∃ c, Metric.ball c (32 * ((m : ℝ) + 1) ^ 2 * e m) ⊆ B j \ S m)
    (k : ℝ) (m j : ℕ) (hj : j ≤ m) (hne : (B j \ S m).Nonempty) (hk : |k| ≤ m + 1)
    (hd : ∀ n : ℤ, 1 ≤ 2 * ((m : ℝ) + 1) * |n - k|) :
    ∃ t0 : ℝ, ∃ ρ > 0, ∀ t, |t - t0| < ρ → ∃ q ∈ B j, (∀ i, q ∉ S i) ∧ q.1 + k * q.2 = t := by
  obtain ⟨c, hc⟩ := hb m j hj hne
  have hem := e0 m
  set M : ℝ := (m : ℝ) + 1 with hM
  have hM1 : (1 : ℝ) ≤ M := by rw [hM]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  refine ⟨c.1 + k * c.2, 16 * M ^ 2 * e m, by positivity, fun t ht => ?_⟩
  have dec : ∀ i, e (m + i) ≤ e m * (1 / 2) ^ i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have := e1 (m + i)
      rw [← add_assoc, pow_succ]
      linarith
  let bad : ℕ → Set ℝ := fun i =>
    Metric.closedBall ((((E (m + i)).2 : ℝ) - t) / ((E (m + i)).1 - k)) (2 * M * (e m * (1 / 2) ^ i))
  have hvol : volume (⋃ i, bad i) ≤ ENNReal.ofReal (8 * M * e m) := by
    refine (measure_iUnion_le _).trans ?_
    have hs : Summable fun i : ℕ => 2 * (2 * M * (e m * (1 / 2 : ℝ) ^ i)) :=
      ((summable_geometric_two.mul_left _).mul_left _).mul_left _
    have : ∀ i, volume (bad i) = ENNReal.ofReal (2 * (2 * M * (e m * (1 / 2 : ℝ) ^ i))) :=
      fun i => Real.volume_closedBall _ _
    simp_rw [this]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) hs]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_geometric_two]
    ring
  have hI : ¬ Metric.ball c.2 (8 * M * e m) ⊆ ⋃ i, bad i := by
    intro h
    have h1 := (measure_mono (μ := volume) h).trans hvol
    rw [Real.volume_ball] at h1
    have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
    nlinarith [mul_pos (lt_of_lt_of_le one_pos hM1) hem]
  obtain ⟨b, hb1, hb2⟩ := Set.not_subset.1 hI
  rw [Metric.mem_ball, Real.dist_eq] at hb1
  have hmem : (t - k * b, b) ∈ Metric.ball c (32 * M ^ 2 * e m) := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    have h2 : M * e m ≤ M ^ 2 * e m := by
      nlinarith [mul_nonneg (mul_nonneg (zero_le_one.trans hM1) (sub_nonneg.2 hM1)) hem.le]
    constructor
    · have h3 : t - k * b - c.1 = (t - (c.1 + k * c.2)) - k * (b - c.2) := by ring
      have h4 : |k * (b - c.2)| ≤ M * (8 * M * e m) := by
        rw [abs_mul]
        exact mul_le_mul hk hb1.le (abs_nonneg _) (by positivity)
      show |t - k * b - c.1| < _
      rw [h3]
      refine (abs_sub _ _).trans_lt ?_
      nlinarith [mul_pos (pow_pos (lt_of_lt_of_le one_pos hM1) 2) hem]
    · show |b - c.2| < _
      nlinarith [mul_pos (pow_pos (lt_of_lt_of_le one_pos hM1) 2) hem]
  refine ⟨(t - k * b, b), (hc hmem).1, ?_, by simp⟩
  have hge : ∀ i, (t - k * b, b) ∉ S (m + i) := by
    intro i
    induction i with
    | zero => exact (hc hmem).2
    | succ i ih =>
      rw [← add_assoc, hS]
      rintro (h | h)
      · exact ih h
      · apply hb2
        refine Set.mem_iUnion.2 ⟨i, ?_⟩
        have h1 : |t - k * b + ((E (m + i)).1 : ℝ) * b - (E (m + i)).2| ≤ e (m + i) := h
        have h2 := hd (E (m + i)).1
        set u : ℝ := ((E (m + i)).1 : ℝ) - k with hu
        have hu0 : 0 < |u| := by
          rcases (abs_nonneg u).eq_or_lt with h | h
          · rw [← h] at h2; norm_num at h2
          · exact h
        have hu1 : u ≠ 0 := abs_pos.1 hu0
        show dist b _ ≤ _
        rw [Real.dist_eq]
        have h3 : b - (((E (m + i)).2 : ℝ) - t) / u =
          (t - k * b + ((E (m + i)).1 : ℝ) * b - (E (m + i)).2) / u := by
          field_simp; rw [hu]; ring
        rw [h3, abs_div, div_le_iff₀ hu0]
        have h4 := h1.trans (dec i)
        have h5 : 0 ≤ e m * (1 / 2) ^ i := by positivity
        nlinarith
  intro i hi
  exact hge i (mono_S hS (Nat.le_add_left i m) hi)

lemma geom : ∃ (W : ℤ → Set ℝ) (P : Set (ℝ × ℝ)),
      (∀ n, IsOpen (W n) ∧ Dense (W n)) ∧ IsClosed P ∧ P.Nonempty ∧
      (∀ p ∈ P, ∀ n : ℤ, p.1 + n * p.2 ∉ W n) ∧
      (∀ k : ℝ, k ∉ Zset → ∀ D : Set ℝ, IsNowhereDense D →
        ∀ U : Set (ℝ × ℝ), IsOpen U → (P ∩ U).Nonempty →
          ∃ q ∈ P ∩ U, q.1 + k * q.2 ∉ closure D) := by
  obtain ⟨B, hBr⟩ := (TopologicalSpace.countable_countableBasis (ℝ × ℝ)).exists_eq_range
    (by
      obtain ⟨V, hV, -⟩ := (TopologicalSpace.isBasis_countableBasis (ℝ × ℝ)).exists_subset_of_mem_open
        (Set.mem_univ (0 : ℝ × ℝ)) isOpen_univ
      exact ⟨V, hV⟩)
  have hbas := TopologicalSpace.isBasis_countableBasis (ℝ × ℝ)
  have hBo : ∀ j, IsOpen (B j) := fun j => hbas.isOpen (hBr ▸ ⟨j, rfl⟩)
  have hBn : ∀ j, (B j).Nonempty := fun j =>
    TopologicalSpace.nonempty_of_mem_countableBasis (hBr ▸ ⟨j, rfl⟩)
  obtain ⟨E, hE⟩ := exists_surjective_nat (ℤ × ℚ)
  obtain ⟨e, S, e0, e1, S0, hS, hb⟩ := scheme B hBo E
  let G : Set (ℝ × ℝ) := {q | ∀ i, q ∉ S i}
  let W : ℤ → Set ℝ := fun n => ⋃ i, {x | (E i).1 = n ∧ |x - (E i).2| < e i}
  have hWo : ∀ n, IsOpen (W n) := fun n => isOpen_iUnion fun i => by
    have h : IsOpen {x : ℝ | |x - (E i).2| < e i} := isOpen_lt (by fun_prop) continuous_const
    exact isOpen_const.and h
  have hWr : ∀ n (q : ℚ), (q : ℝ) ∈ W n := by
    intro n q
    obtain ⟨i, hi⟩ := hE (n, q)
    exact Set.mem_iUnion.2 ⟨i, by rw [hi], by rw [hi]; simpa using e0 i⟩
  refine ⟨W, closure G, fun n => ⟨hWo n, ?_⟩, isClosed_closure, ?_, ?_, ?_⟩
  · exact Rat.denseRange_cast.mono (by rintro _ ⟨q, rfl⟩; exact hWr n q)
  · have hh : ∀ n : ℤ, 1 ≤ 2 * (((0 : ℕ) : ℝ) + 1) * |(n : ℝ) - 1 / 2| := by
      intro n
      rcases le_or_gt n 0 with h | h
      · have : (n : ℝ) ≤ 0 := by exact_mod_cast h
        rw [abs_of_nonpos (by linarith)]; push_cast; linarith
      · have : (1 : ℝ) ≤ n := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]; push_cast; linarith
    obtain ⟨t, ρ, hρ, h⟩ := line B E e S e0 e1 hS hb (1 / 2) 0 0 le_rfl
      (by rw [S0, Set.sdiff_empty]; exact hBn 0) (by norm_num [abs_of_pos]) hh
    obtain ⟨q, -, hq, -⟩ := h t (by simpa using hρ)
    exact ⟨q, subset_closure hq⟩
  · intro p hp n hpn
    have ho : IsOpen {q : ℝ × ℝ | q.1 + n * q.2 ∈ W n} := (hWo n).preimage (by fun_prop)
    obtain ⟨q, hq, hqG⟩ := mem_closure_iff.1 hp _ ho hpn
    obtain ⟨i, hi, hi'⟩ := Set.mem_iUnion.1 hq
    apply hqG (i + 1)
    rw [hS]
    right
    show |q.1 + ((E i).1 : ℝ) * q.2 - (E i).2| ≤ e i
    rw [hi]; exact hi'.le
  · intro k hk D hD U hU hne
    obtain ⟨p, hpP, hpU⟩ := hne
    obtain ⟨q, hqU, hqG⟩ := mem_closure_iff.1 hpP U hU hpU
    obtain ⟨V, hV, hqV, hVU⟩ := hbas.exists_subset_of_mem_open hqU hU
    rw [hBr] at hV
    obtain ⟨j, rfl⟩ := hV
    have hdist : ∃ d > 0, ∀ n : ℤ, d ≤ |(n : ℝ) - k| := by
      have hfl : (⌊k⌋ : ℝ) < k := lt_of_le_of_ne (Int.floor_le k) fun h => hk ⟨_, h⟩
      refine ⟨min (k - ⌊k⌋) (⌊k⌋ + 1 - k), lt_min (by linarith)
        (by linarith [Int.lt_floor_add_one k]), fun n => ?_⟩
      rcases le_or_gt n ⌊k⌋ with h | h
      · have : (n : ℝ) ≤ ⌊k⌋ := by exact_mod_cast h
        rw [abs_of_nonpos (by linarith)]
        exact (min_le_left _ _).trans (by linarith)
      · have : (⌊k⌋ : ℝ) + 1 ≤ n := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith [Int.lt_floor_add_one k])]
        exact (min_le_right _ _).trans (by linarith)
    obtain ⟨d, hd0, hd⟩ := hdist
    obtain ⟨N, hN⟩ := exists_nat_gt (max |k| (1 / d))
    set m := max N j with hm
    have hNm : (N : ℝ) ≤ m := by exact_mod_cast le_max_left N j
    obtain ⟨t0, ρ, hρ, h⟩ := line B E e S e0 e1 hS hb k m j (le_max_right _ _) ⟨q, hqV, hqG m⟩
      (by linarith [le_max_left |k| (1 / d)]) (fun n => by
        have h1 : 1 / d < m := lt_of_le_of_lt (le_max_right _ _) (hN.trans_le hNm)
        rw [div_lt_iff₀ hd0] at h1
        have h2 := hd n
        have h3 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith)
    have : ¬ Metric.ball t0 ρ ⊆ closure D := by
      intro hsub
      have h1 := interior_maximal hsub Metric.isOpen_ball (Metric.mem_ball_self hρ)
      rw [IsNowhereDense] at hD
      rw [hD] at h1
      exact h1
    obtain ⟨t, ht, htD⟩ := Set.not_subset.1 this
    obtain ⟨r, hrB, hrG, hr⟩ := h t (by simpa [Real.dist_eq] using ht)
    exact ⟨r, ⟨subset_closure hrG, hVU hrB⟩, by rw [hr]; exact htD⟩

end OMA.S_mo_314988

open OMA.S_mo_314988 in
theorem OMA.solution : type_of% @OMA.S_mo_314988.main := by
  obtain ⟨W, P, hW, hPc, hPn, hP, hD⟩ := geom
  have hC : Continuous fun q : P => (q.1.1, q.1.2) := by fun_prop
  have hdense : ∀ k : ℝ, k ∉ Zset → ∀ D : Set ℝ, IsNowhereDense D →
      IsOpen {q : P | q.1.1 + k * q.1.2 ∉ closure D} ∧
      Dense {q : P | q.1.1 + k * q.1.2 ∉ closure D} := by
    intro k hk D hDn
    refine ⟨isClosed_closure.isOpen_compl.preimage (by fun_prop), ?_⟩
    rw [dense_iff_inter_open]
    rintro U' ⟨U, hU, rfl⟩ ⟨q, hq⟩
    obtain ⟨r, hr, hrD⟩ := hD k hk D hDn U hU ⟨q.1, q.2, hq⟩
    exact ⟨⟨r, hr.1⟩, hr.2, hrD⟩
  have tr : ∀ C K : Set ℝ, Zset ⊆ K → (∀ n, C ⊆ W n) → (∃ p, GenericPoint P C K p) →
        DefinableFrom ![C, K] Zset := by
    rintro C K hK hCW ⟨p, hp, hg⟩
    refine defZ ![C, K] 0 (fun x => x ∈ K) ?_ (fun n => hK ⟨n, rfl⟩) p
      (fun n h => hP p hp n (hCW n h)) hg
    intro α f hf
    exact @D_rel1 (Lang (Fin 2)) ℝ (realStr ![C, K]) α (Rl.pred 1) f hf
  refine ⟨W, P, hW, hPc, hPn, hP, ?_, tr, ?_, ?_⟩
  · intro k hk D hDn
    obtain ⟨h1, h2⟩ := hdense k hk D hDn
    have hcl : IsClosed {q : P | q.1.1 + k * q.1.2 ∈ closure D} :=
      isClosed_closure.preimage (by fun_prop)
    have h3 : IsNowhereDense {q : P | q.1.1 + k * q.1.2 ∈ closure D} := by
      rw [hcl.isNowhereDense_iff, interior_eq_empty_iff_dense_compl]
      exact h2
    have h4 : {q : P | q.1.1 + k * q.1.2 ∈ D} ⊆ {q : P | q.1.1 + k * q.1.2 ∈ closure D} :=
      fun q hq => subset_closure hq
    exact Set.subset_empty_iff.1 ((interior_mono (closure_mono h4)).trans h3.subset)
  · rintro C hCW hK ⟨p, hp, hg⟩
    refine defZ ![C] 0 (fun x => ∀ c, c ∈ C → x + c ∈ C) ?_ (fun n => hK ⟨n, rfl⟩) p
      (fun n h => hP p hp n (hCW n h)) hg
    rintro α f ⟨t, ht⟩
    let _ := realStr ![C]
    refine D_all (D_imp (D_rel1 (L := Lang (Fin 1)) (M := ℝ) (Rl.pred 0) ⟨.var _, fun _ => rfl⟩)
      (D_rel1 (L := Lang (Fin 1)) (M := ℝ) (Rl.pred 0)
        (T_fun2 (L := Lang (Fin 1)) (M := ℝ) (Fn.add) ⟨t.relabel Sum.inl, fun w => ?_⟩
          ⟨.var _, fun _ => rfl⟩)))
    rw [FirstOrder.Language.Term.realize_relabel, ht]
  · intro 𝓓 h𝓓 hn hW𝓓 K hKc hK
    have hgen : ∃ p, GenericPoint P (Avoid 𝓓) K p := by
      have : CompleteSpace P := hPc.completeSpace_coe
      have hcount : ((K \ Zset) ×ˢ 𝓓).Countable := (hKc.mono Set.sdiff_subset).prod h𝓓
      have := dense_biInter_of_isOpen (X := P)
        (f := fun x : ℝ × Set ℝ => {q : P | q.1.1 + x.1 * q.1.2 ∉ closure x.2})
        (S := (K \ Zset) ×ˢ 𝓓)
        (fun x hx => (hdense x.1 hx.1.2 x.2 (hn _ hx.2)).1) hcount
        (fun x hx => (hdense x.1 hx.1.2 x.2 (hn _ hx.2)).2)
      have hPs : Nonempty P := hPn.to_subtype
      obtain ⟨q, hq⟩ := Dense.nonempty this
      refine ⟨q.1, q.2, fun k hk hkZ D hDD hmem => ?_⟩
      exact Set.mem_iInter₂.1 hq (k, D) ⟨⟨hk, hkZ⟩, hDD⟩ (subset_closure hmem)
    refine ⟨hgen, tr _ K hK (fun n x hx => ?_) hgen⟩
    by_contra h
    exact hx _ (hW𝓓 n) h
