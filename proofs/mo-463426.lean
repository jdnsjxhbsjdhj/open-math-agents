import OMAStatements.S_mo_463426

open OMA.S_mo_463426

namespace OMA.P_mo_463426

def tagged {n : ℕ} (a : Fin n → Bool) (p : ℕ) : Prop :=
  p ≤ n ∧ ∀ j : Fin n, p = j.val → a j = true

theorem stepLe {n : ℕ} (e : Option (Fin n)) {a b : Fin n → Bool}
    (h : configLe a b) : configLe (tasepOpenStep e a) (tasepOpenStep e b) := by
  intro j
  cases e with
  | none =>
    by_cases hz : j.val = 0
    · simp [tasepOpenStep, hz]
    · simpa only [tasepOpenStep, if_neg hz] using h j
  | some i =>
    by_cases hi : i.val + 1 < n
    · let k : Fin n := ⟨i.val + 1, hi⟩
      have hki : k ≠ i := fun eq => by have := congrArg Fin.val eq; simp [k] at this
      simp only [tasepOpenStep, dif_pos hi, ite_apply]
      change (if a i = true ∧ a k = false then (if j = i then false else if j = k then true else a j) else a j) = true →
        (if b i = true ∧ b k = false then (if j = i then false else if j = k then true else b j) else b j) = true
      have ha := h i
      have hb := h k
      have hj := h j
      by_cases ji : j = i
      · subst j
        simp only [if_true]
        cases hai : a i <;> cases hak : a k <;> cases hbi : b i <;> cases hbk : b k <;> simp_all
      by_cases jk : j = k
      · subst j
        cases hai : a i <;> cases hak : a k <;> cases hbi : b i <;> cases hbk : b k <;> simp_all
      simpa [ji, jk] using hj
    · by_cases ji : j = i
      · simp [tasepOpenStep, hi, ji]
      · simpa only [tasepOpenStep, dif_neg hi, if_neg ji] using h j

theorem stepTag {n : ℕ} (e : Option (Fin n)) {a : Fin n → Bool} {p : ℕ}
    (h : tagged a p) : tagged (tasepOpenStep e a) (tasepOpenPosStep e a p) := by
  obtain ⟨hp, ho⟩ := h
  cases e with
  | none =>
    refine ⟨hp, fun j hj => ?_⟩
    simp [tasepOpenStep, ho j hj]
  | some i =>
    by_cases hi : i.val + 1 < n
    · let k : Fin n := ⟨i.val + 1, hi⟩
      have hv : k.val = i.val + 1 := rfl
      have hki : k ≠ i := fun eq => by have := congrArg Fin.val eq; omega
      simp only [tasepOpenStep, tasepOpenPosStep, dif_pos hi]
      change tagged
        (if a i = true ∧ a k = false then fun j => if j = i then false else if j = k then true else a j else a)
        (if p = i.val then if a i = true ∧ a k = false then i.val + 1 else p else p)
      by_cases move : a i = true ∧ a k = false
      · simp only [if_pos move]
        by_cases he : p = i.val
        · rw [if_pos he]
          refine ⟨hi.le, fun j hj => ?_⟩
          have : j = k := Fin.ext (by omega)
          subst j
          simp [hki]
        · rw [if_neg he]
          refine ⟨hp, fun j hj => ?_⟩
          have hji : j ≠ i := fun eq => he (hj.trans (congrArg Fin.val eq))
          simp [hji, ho j hj]
      · simpa [move, tagged] using And.intro hp ho
    · simp only [tasepOpenStep, tasepOpenPosStep, dif_neg hi]
      split_ifs with he he'
      · exact ⟨le_rfl, fun j hj => by have := j.isLt; omega⟩
      all_goals
        refine ⟨hp, fun j hj => ?_⟩
        have hji : j ≠ i := by
          intro eq
          subst j
          first | exact he hj | exact he' (ho i hj)
        simp [hji, ho j hj]

theorem stepPos {n : ℕ} (e : Option (Fin n)) {a b : Fin n → Bool} {p q : ℕ}
    (hab : configLe a b) (hp : tagged a p) (hle : q ≤ p) :
    tasepOpenPosStep e b q ≤ tasepOpenPosStep e a p := by
  cases e with
  | none => exact hle
  | some i =>
    have hib := i.isLt
    by_cases hi : i.val + 1 < n
    · let k : Fin n := ⟨i.val + 1, hi⟩
      have hk := hab k
      have ha := hp.2 i
      simp only [tasepOpenPosStep, dif_pos hi]
      change (if q = i.val then if b i = true ∧ b k = false then i.val + 1 else q else q) ≤
        (if p = i.val then if a i = true ∧ a k = false then i.val + 1 else p else p)
      split_ifs <;> grind
    · have ha := hp.2 i
      simp only [tasepOpenPosStep, dif_neg hi]
      split_ifs <;> grind

theorem runLe {n : ℕ} (es : List (Option (Fin n))) (a b : Fin n → Bool) (p q : ℕ)
    (h : configLe a b) : configLe (tasepOpenRun es (a,p)).1 (tasepOpenRun es (b,q)).1 := by
  induction es generalizing a b p q with
  | nil => exact h
  | cons e es ih => exact ih _ _ _ _ (stepLe e h)

theorem runPos {n : ℕ} (es : List (Option (Fin n))) (a b : Fin n → Bool) (p q : ℕ)
    (h : configLe a b) (ha : tagged a p) (hp : q ≤ p) :
    (tasepOpenRun es (b,q)).2 ≤ (tasepOpenRun es (a,p)).2 ∧
    (tasepOpenRun es (a,p)).2 ≤ n := by
  induction es generalizing a b p q with
  | nil => exact ⟨hp, ha.1⟩
  | cons e es ih => exact ih _ _ _ _ (stepLe e h) (stepTag e ha) (stepPos e h ha hp)

theorem infIn {n : ℕ} (i : Fin n) (b : ℕ → Bool) (q : ℕ) :
    configLe (tasepOpenStep (some i) (fun j => b j.val)) (fun j => tasepInfStep i.val b j.val) ∧
    min (tasepInfPosStep i.val b q) n ≤ tasepOpenPosStep (some i) (fun j => b j.val) (min q n) := by
  have hib := i.isLt
  by_cases hi : i.val + 1 < n
  · constructor
    · intro j
      have hj : j = i ↔ j.val = i.val := Fin.ext_iff
      have hk : j = (⟨i.val + 1, hi⟩ : Fin n) ↔ j.val = i.val + 1 := Fin.ext_iff
      by_cases hm : b i.val = true ∧ b (i.val + 1) = false
      · simp only [tasepOpenStep, dif_pos hi, tasepInfStep, if_pos hm, hj, hk]
        exact id
      · simp only [tasepOpenStep, dif_pos hi, tasepInfStep, if_neg hm]
        exact id
    · simp only [tasepOpenPosStep, dif_pos hi, tasepInfPosStep]
      by_cases hm : q = i.val ∧ b i.val = true ∧ b (i.val + 1) = false
      · have hq : min q n = i.val := by omega
        simp [hm, hq, hm.2.1, hm.2.2, Nat.min_eq_left hi.le]
      · simp only [if_neg hm]
        split_ifs <;> omega
  · constructor
    · intro j
      have hj : j = i ↔ j.val = i.val := Fin.ext_iff
      have hjn := j.isLt
      have hk : j.val ≠ i.val + 1 := by omega
      simp only [tasepOpenStep, dif_neg hi, tasepInfStep, hj, hk, if_false]
      split_ifs <;> simp_all
    · simp only [tasepOpenPosStep, dif_neg hi, tasepInfPosStep]
      by_cases hm : q = i.val ∧ b i.val = true ∧ b (i.val + 1) = false
      · have hq : min q n = i.val := by omega
        simp [hm, hq, hm.2.1]
      · simp only [if_neg hm]
        split_ifs <;> omega

theorem runInf {n : ℕ} (es : List ℕ) (a : Fin n → Bool) (b : ℕ → Bool) (p q : ℕ)
    (h : configLe a (fun j => b j.val)) (ha : tagged a p) (hp : min q n ≤ p) :
    min (tasepInfRun es (b,q)).2 n ≤ (tasepOpenRun (restrictEvents n es) (a,p)).2 ∧
    (tasepOpenRun (restrictEvents n es) (a,p)).2 ≤ n := by
  induction es generalizing a b p q with
  | nil => exact ⟨hp, ha.1⟩
  | cons i es ih =>
    by_cases hi : i < n
    · simp only [restrictEvents, dif_pos hi, tasepOpenRun, tasepInfRun]
      let j : Fin n := ⟨i, hi⟩
      exact ih _ _ _ _ (fun k hk => (infIn j b q).1 k (stepLe (some j) h k hk))
        (stepTag (some j) ha) ((infIn j b q).2.trans (stepPos (some j) h ha hp))
    · simp only [restrictEvents, dif_neg hi, tasepInfRun]
      refine ih a _ p _ ?_ ha ?_
      · intro j hj
        have hjn := j.isLt
        have h₁ : j.val ≠ i := by omega
        have h₂ : j.val ≠ i + 1 := by omega
        unfold tasepInfStep
        split_ifs <;> simpa only [if_neg h₁, if_neg h₂] using h j hj
      · unfold tasepInfPosStep
        split_ifs <;> omega

def pathFacts (w : ℕ × ℕ → ℝ) (m n : ℕ) : Prop :=
  (upRightPaths m n).card = Nat.choose (m + n) m ∧
  (∀ π ∈ upRightPaths m n, π.length = m + n ∧ π.count false = m ∧ π.count true = n ∧
    pathWeight w π ≤ lpp w m n) ∧
  ∃ π ∈ upRightPaths m n, pathWeight w π = lpp w m n

theorem extendPath (w : ℕ × ℕ → ℝ) {π : List Bool} {m n : ℕ}
    (hm : π.count false = m) (hn : π.count true = n) :
    pathWeight w (false :: π) = w (m+1,n) + pathWeight w π ∧
    pathWeight w (true :: π) = w (m,n+1) + pathWeight w π := by
  simp [pathWeight, List.count_cons, hm, hn]

theorem paths (w : ℕ × ℕ → ℝ) : ∀ m n, pathFacts w m n
  | 0, 0 => by simp [pathFacts, upRightPaths, pathWeight, lpp]
  | m+1, 0 => by
    obtain ⟨hc, hb, π, hπ, hw⟩ := paths w m 0
    refine ⟨?_, ?_, ?_⟩
    · simpa [upRightPaths, Finset.card_image_of_injective, List.cons_injective] using hc
    · simp only [upRightPaths, Finset.mem_image, forall_exists_index, and_imp]
      rintro _ xs hx rfl
      obtain ⟨hl, hm, hn, hw⟩ := hb xs hx
      simp [List.count_cons, hl, hm, hn, (extendPath w hm hn).1, lpp]
      linarith
    · obtain ⟨_, hm, hn, _⟩ := hb π hπ
      exact ⟨false :: π, by rw [upRightPaths]; exact Finset.mem_image_of_mem (false :: ·) hπ, by rw [(extendPath w hm hn).1, hw, lpp]; ac_rfl⟩
  | 0, n+1 => by
    obtain ⟨hc, hb, π, hπ, hw⟩ := paths w 0 n
    refine ⟨?_, ?_, ?_⟩
    · simpa [upRightPaths, Finset.card_image_of_injective, List.cons_injective] using hc
    · simp only [upRightPaths, Finset.mem_image, forall_exists_index, and_imp]
      rintro _ xs hx rfl
      obtain ⟨hl, hm, hn, hw⟩ := hb xs hx
      simp [List.count_cons, hl, hm, hn, (extendPath w hm hn).2, lpp]
      linarith
    · obtain ⟨_, hm, hn, _⟩ := hb π hπ
      exact ⟨true :: π, by rw [upRightPaths]; exact Finset.mem_image_of_mem (true :: ·) hπ, by rw [(extendPath w hm hn).2, hw, lpp]; ac_rfl⟩
  | m+1, n+1 => by
    obtain ⟨hc, hb, π, hπ, hw⟩ := paths w m (n+1)
    obtain ⟨hc', hb', ρ, hρ, hw'⟩ := paths w (m+1) n
    have hd : Disjoint ((upRightPaths m (n+1)).image (false :: ·))
        ((upRightPaths (m+1) n).image (true :: ·)) := by
      rw [Finset.disjoint_left]
      simp only [Finset.mem_image]
      rintro _ ⟨xs, _, rfl⟩ ⟨ys, _, h⟩
      cases h
    refine ⟨?_, ?_, ?_⟩
    · rw [upRightPaths, Finset.card_union_of_disjoint hd,
        Finset.card_image_of_injective _ List.cons_injective,
        Finset.card_image_of_injective _ List.cons_injective, hc, hc']
      rw [show m+1+(n+1) = (m+(n+1))+1 by omega, Nat.choose_succ_succ',
        show m+1+n = m+(n+1) by omega]
    · intro xs hx
      rw [upRightPaths, Finset.mem_union] at hx
      rcases hx with hx | hx
      · obtain ⟨ys, hy, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hl, hm, hn, hw⟩ := hb ys hy
        have hmax := le_max_left (lpp w m (n+1)) (lpp w (m+1) n)
        simp [List.count_cons, hl, hm, hn, (extendPath w hm hn).1, lpp, Nat.add_right_comm, Nat.add_assoc]
        linarith
      · obtain ⟨ys, hy, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hl, hm, hn, hw⟩ := hb' ys hy
        have hmax := le_max_right (lpp w m (n+1)) (lpp w (m+1) n)
        simp [List.count_cons, hl, hm, hn, (extendPath w hm hn).2, lpp, Nat.add_assoc]
        linarith
    · rw [lpp]
      by_cases hh : lpp w (m+1) n ≤ lpp w m (n+1)
      · obtain ⟨_, hm, hn, _⟩ := hb π hπ
        exact ⟨false :: π, by rw [upRightPaths]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem (false :: ·) hπ),
          by rw [(extendPath w hm hn).1, hw, max_eq_left hh]; ac_rfl⟩
      · obtain ⟨_, hm, hn, _⟩ := hb' ρ hρ
        exact ⟨true :: ρ, by rw [upRightPaths]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem (true :: ·) hρ),
          by rw [(extendPath w hm hn).2, hw', max_eq_right (le_of_not_ge hh)]; ac_rfl⟩

theorem tailBound (n : ℕ) (hn : 1 ≤ n) :
    (Nat.choose (2 * (n - 1)) (n - 1) : ℝ) * (2 : ℝ) ^ (2 * n - 1) *
      Real.exp (-3 * (n : ℝ)) ≤ (1 / 8 : ℝ) * (4 / 5 : ℝ) ^ n := by
  cases n with
  | zero => omega
  | succ k =>
    have hex : Real.exp (-3) ≤ (1/20 : ℝ) := by
      rw [show (-3 : ℝ) = (3 : ℕ) * (-1 : ℝ) by norm_num, Real.exp_nat_mul]
      exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_neg_one_lt_d9.le 3).trans (by norm_num)
    have hc : (Nat.choose (2*k) k : ℝ) ≤ (2 : ℝ) ^ (2*k) := by
      exact_mod_cast Nat.choose_le_two_pow (2*k) k
    rw [show 2 * (k+1) - 1 = 2*k+1 by omega, Nat.add_sub_cancel,
      mul_comm (-3 : ℝ), Real.exp_nat_mul]
    calc
      _ ≤ (2 : ℝ) ^ (2*k) * 2 ^ (2*k+1) * (1/20) ^ (k+1) := by
        gcongr
      _ = _ := by
        rw [pow_succ (2 : ℝ), pow_mul, pow_succ (1/20 : ℝ), pow_succ (4/5 : ℝ)]
        rw [show (2 : ℝ)^2 = 4 by norm_num, show (4/5 : ℝ) = 4 * 4 * (1/20) by norm_num]
        simp only [mul_pow]
        ring

end OMA.P_mo_463426

open OMA.P_mo_463426

theorem OMA.solution : type_of% @OMA.S_mo_463426.main := by
  refine ⟨fun _ => runLe, ?_, ?_, ?_, tailBound, by norm_num [rostShape]⟩
  · intro n hn es a ha
    have ht : tagged a 0 := ⟨Nat.zero_le _, fun j hj => by
      have : j = (⟨0, hn⟩ : Fin n) := Fin.ext hj.symm
      rwa [this]⟩
    obtain ⟨h₁,h₂⟩ := runPos es a (fullConfig n) 0 0 (fun _ _ => rfl) ht le_rfl
    exact ⟨h₁, fun he => le_antisymm h₂ (he.symm.le.trans h₁)⟩
  · intro n hn es
    obtain ⟨h₁,h₂⟩ := runInf es (fullConfig n) (stepIC n) 0 0
      (fun j _ => by simp [stepIC, j.isLt]) ⟨Nat.zero_le _, fun _ _ => rfl⟩ (min_le_left _ _)
    exact ⟨h₁, fun he => le_antisymm h₂ (by rwa [min_eq_right he] at h₁)⟩
  · intro w m n
    obtain ⟨hc,hb,he⟩ := paths w m n
    exact ⟨hc, fun π hπ => ⟨(hb π hπ).1, (hb π hπ).2.2.2⟩, he⟩
