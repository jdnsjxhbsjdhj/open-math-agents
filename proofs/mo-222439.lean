import OMAStatements.S_mo_222439

open OMA.S_mo_222439

namespace LR222439

open scoped Classical

variable {r : ℕ} {D : Finset (ℕ × ℕ)}

def Convex (D : Finset (ℕ × ℕ)) : Prop :=
  ∀ a ∈ D, ∀ c ∈ D, ∀ b : ℕ × ℕ, a.1 ≤ b.1 → a.2 ≤ b.2 → b.1 ≤ c.1 → b.2 ≤ c.2 → b ∈ D

def rk (x : D) : ℕ ×ₗ ℤ := toLex (x.1.1, -(x.1.2 : ℤ))

lemma rk_le {x y : D} : rk x ≤ rk y ↔ ReadLE x.1 y.1 := by
  unfold rk ReadLE
  rw [Prod.Lex.le_iff]
  simp

lemma rk_lt {x y : D} : rk x < rk y ↔ x.1.1 < y.1.1 ∨ (x.1.1 = y.1.1 ∧ y.1.2 < x.1.2) := by
  unfold rk
  rw [Prod.Lex.lt_iff]
  simp

lemma rk_inj : Function.Injective (rk : D → ℕ ×ₗ ℤ) := by
  intro x y h
  unfold rk at h
  have h' := toLex.injective h
  rw [Prod.mk.injEq] at h'
  exact Subtype.ext (Prod.ext h'.1 (by omega))

def χ (a b : Fin r) (T : D → Fin r) (x : D) : ℤ :=
  (if T x = b then 1 else 0) - (if T x = a then 1 else 0)

def pre (a b : Fin r) (T : D → Fin r) (S : Finset D) (x : D) : ℤ :=
  ∑ y ∈ S.filter (fun y => rk y ≤ rk x), χ a b T y

def before (a b : Fin r) (T : D → Fin r) (S : Finset D) (x : D) : ℤ :=
  ∑ y ∈ S.filter (fun y => rk y < rk x), χ a b T y

def top (a b : Fin r) (T : D → Fin r) (S : Finset D) : ℤ :=
  (insert 0 (S.image (pre a b T S))).max' (Finset.insert_nonempty _ _)

def total (a b : Fin r) (T : D → Fin r) (S : Finset D) : ℤ := ∑ y ∈ S, χ a b T y

variable {a b : Fin r} {T : D → Fin r} {S : Finset D}

lemma pre_eq {x : D} (hx : x ∈ S) : pre a b T S x = before a b T S x + χ a b T x := by
  unfold pre before
  have : S.filter (fun y => rk y ≤ rk x) = insert x (S.filter (fun y => rk y < rk x)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hy, h⟩
      rcases lt_or_eq_of_le h with h | h
      · exact Or.inr ⟨hy, h⟩
      · exact Or.inl (rk_inj h)
    · rintro (rfl | ⟨hy, h⟩)
      · exact ⟨hx, le_rfl⟩
      · exact ⟨hy, h.le⟩
  rw [this, Finset.sum_insert (by simp), add_comm]

lemma before_cases (x : D) :
    (before a b T S x = 0 ∧ ∀ y ∈ S, ¬ rk y < rk x) ∨
      ∃ z ∈ S, rk z < rk x ∧ before a b T S x = pre a b T S z ∧
        ∀ y ∈ S, rk y < rk x → rk y ≤ rk z := by
  by_cases h : (S.filter (fun y => rk y < rk x)).Nonempty
  · obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image _ rk h
    rw [Finset.mem_filter] at hz
    refine Or.inr ⟨z, hz.1, hz.2, ?_, fun y hy hlt => hmax y (Finset.mem_filter.2 ⟨hy, hlt⟩)⟩
    unfold before pre
    congr 1
    ext y
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hy, hlt⟩
      exact ⟨hy, hmax y (Finset.mem_filter.2 ⟨hy, hlt⟩)⟩
    · rintro ⟨hy, hle⟩
      exact ⟨hy, lt_of_le_of_lt hle hz.2⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    refine Or.inl ⟨by unfold before; rw [h, Finset.sum_empty], fun y hy hlt => ?_⟩
    have : y ∈ S.filter (fun y => rk y < rk x) := Finset.mem_filter.2 ⟨hy, hlt⟩
    rw [h] at this
    simp at this

lemma pre_le_top {x : D} (hx : x ∈ S) : pre a b T S x ≤ top a b T S :=
  Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx))

lemma top_nonneg : 0 ≤ top a b T S := Finset.le_max' _ _ (Finset.mem_insert_self _ _)

lemma before_le_top (x : D) : before a b T S x ≤ top a b T S := by
  rcases before_cases (a := a) (b := b) (T := T) (S := S) x with ⟨h, _⟩ | ⟨z, hz, _, h, _⟩
  · rw [h]; exact top_nonneg
  · rw [h]; exact pre_le_top hz

lemma top_eq_of {v : ℤ} (h0 : 0 ≤ v) (hle : ∀ x ∈ S, pre a b T S x ≤ v)
    (hat : v = 0 ∨ ∃ x ∈ S, pre a b T S x = v) : top a b T S = v := by
  refine le_antisymm (Finset.max'_le _ _ _ ?_) ?_
  · intro w hw
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact h0
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hw
      exact hle x hx
  · rcases hat with h | ⟨x, hx, h⟩
    · rw [h]; exact top_nonneg
    · rw [← h]; exact pre_le_top hx

lemma top_attained (h : 0 < top a b T S) : ∃ x ∈ S, pre a b T S x = top a b T S := by
  have := Finset.max'_mem (insert 0 (S.image (pre a b T S))) (Finset.insert_nonempty _ _)
  rcases Finset.mem_insert.1 this with h0 | h0
  · exact absurd h0 (ne_of_gt h)
  · obtain ⟨x, hx, e⟩ := Finset.mem_image.1 h0
    exact ⟨x, hx, e⟩

lemma total_le_top : total a b T S ≤ top a b T S := by
  by_cases h : S.Nonempty
  · obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image S rk h
    have : total a b T S = pre a b T S z := by
      unfold total pre
      rw [Finset.filter_true_of_mem hmax]
    rw [this]
    exact pre_le_top hz
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    unfold total
    rw [h, Finset.sum_empty, ← h]
    exact top_nonneg

/- The two elementary steps. -/

def IsE (a b : Fin r) (T : D → Fin r) (S : Finset D) (q : D) : Prop :=
  q ∈ S ∧ pre a b T S q = top a b T S ∧
    ∀ y ∈ S, pre a b T S y = top a b T S → rk q ≤ rk y

def IsF (a b : Fin r) (T : D → Fin r) (S : Finset D) (q : D) : Prop :=
  q ∈ S ∧ (∀ y ∈ S, rk q ≤ rk y → pre a b T S y < top a b T S) ∧
    ∀ x ∈ S, (∀ y ∈ S, rk x ≤ rk y → pre a b T S y < top a b T S) → rk q ≤ rk x

lemma exE (h : 0 < top a b T S) : ∃ q, IsE a b T S q := by
  obtain ⟨x, hx, e⟩ := top_attained h
  obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image
    (S.filter (fun x => pre a b T S x = top a b T S)) rk ⟨x, Finset.mem_filter.2 ⟨hx, e⟩⟩
  rw [Finset.mem_filter] at hq
  exact ⟨q, hq.1, hq.2, fun y hy ey => hmin y (Finset.mem_filter.2 ⟨hy, ey⟩)⟩

lemma exF (h : total a b T S < top a b T S) : ∃ q, IsF a b T S q := by
  classical
  have hne : (S.filter (fun x => ∀ y ∈ S, rk x ≤ rk y →
      pre a b T S y < top a b T S)).Nonempty := by
    have hS : S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      have h1 : top a b T S = 0 := by
        apply top_eq_of le_rfl
        · intro x hx; rw [h0] at hx; simp at hx
        · exact Or.inl rfl
      unfold total at h
      rw [h1, h0, Finset.sum_empty] at h
      exact lt_irrefl _ h
    obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image S rk hS
    refine ⟨z, Finset.mem_filter.2 ⟨hz, fun y hy hle => ?_⟩⟩
    have : y = z := rk_inj (le_antisymm (hmax y hy) hle)
    subst this
    have : pre a b T S y = total a b T S := by
      unfold pre total
      rw [Finset.filter_true_of_mem hmax]
    rw [this]; exact h
  obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image _ rk hne
  rw [Finset.mem_filter] at hq
  exact ⟨q, hq.1, hq.2, fun x hx hxx => hmin x (Finset.mem_filter.2 ⟨hx, hxx⟩)⟩

open Classical in
noncomputable def eStep (a b : Fin r) (S : Finset D) (T : D → Fin r) : D → Fin r :=
  if h : ∃ q, IsE a b T S q then Function.update T h.choose a else T

open Classical in
noncomputable def fStep (a b : Fin r) (S : Finset D) (T : D → Fin r) : D → Fin r :=
  if h : ∃ q, IsF a b T S q then Function.update T h.choose b else T

lemma IsE_unique {q q' : D} (h : IsE a b T S q) (h' : IsE a b T S q') : q = q' :=
  rk_inj (le_antisymm (h.2.2 q' h'.1 h'.2.1) (h'.2.2 q h.1 h.2.1))

lemma IsF_unique {q q' : D} (h : IsF a b T S q) (h' : IsF a b T S q') : q = q' :=
  rk_inj (le_antisymm (h.2.2 q' h'.1 h'.2.1) (h'.2.2 q h.1 h.2.1))

lemma eStep_eq {q : D} (h : IsE a b T S q) : eStep a b S T = Function.update T q a := by
  have he : ∃ q, IsE a b T S q := ⟨q, h⟩
  unfold eStep
  rw [dif_pos he, IsE_unique he.choose_spec h]

lemma fStep_eq {q : D} (h : IsF a b T S q) : fStep a b S T = Function.update T q b := by
  have he : ∃ q, IsF a b T S q := ⟨q, h⟩
  unfold fStep
  rw [dif_pos he, IsF_unique he.choose_spec h]

lemma E_letter (hab : a ≠ b) {q : D} (h : IsE a b T S q) (hM : 0 < top a b T S) :
    T q = b ∧ before a b T S q = top a b T S - 1 := by
  have h1 := pre_eq (a := a) (b := b) (T := T) h.1
  have h2 : before a b T S q < top a b T S := by
    rcases before_cases (a := a) (b := b) (T := T) (S := S) q with
      ⟨h0, _⟩ | ⟨z, hz, hlt, h0, _⟩
    · rw [h0]; exact hM
    · rw [h0]
      refine lt_of_le_of_ne (pre_le_top hz) (fun e => ?_)
      exact absurd (h.2.2 z hz e) (not_le.2 hlt)
  rw [h.2.1] at h1
  unfold χ at h1
  by_cases hb : T q = b
  · have ha : T q ≠ a := by rw [hb]; exact hab.symm
    rw [if_pos hb, if_neg ha] at h1
    exact ⟨hb, by omega⟩
  · rw [if_neg hb] at h1
    split_ifs at h1 <;> omega

lemma F_letter (hab : a ≠ b) {q : D} (h : IsF a b T S q) :
    T q = a ∧ before a b T S q = top a b T S := by
  have h1 := pre_eq (a := a) (b := b) (T := T) h.1
  have h2 : pre a b T S q < top a b T S := h.2.1 q h.1 le_rfl
  have h3 : before a b T S q = top a b T S := by
    refine le_antisymm (before_le_top q) (le_of_not_gt fun hlt => ?_)
    rcases before_cases (a := a) (b := b) (T := T) (S := S) q with
      ⟨h0, hnone⟩ | ⟨z, hz, hzq, h0, hmax⟩
    · rw [h0] at hlt
      obtain ⟨x, hx, e⟩ := top_attained hlt
      rcases lt_or_ge (rk x) (rk q) with hxq | hxq
      · exact hnone x hx hxq
      · exact absurd (h.2.1 x hx hxq) (by rw [e]; exact lt_irrefl _)
    · rw [h0] at hlt
      have hm : rk q ≤ rk z := by
        refine h.2.2 z hz (fun w hw hzw => ?_)
        rcases lt_or_ge (rk w) (rk q) with hwq | hwq
        · have : w = z := rk_inj (le_antisymm (hmax w hw hwq) hzw)
          rw [this]; exact hlt
        · exact h.2.1 w hw hwq
      exact absurd hm (not_le.2 hzq)
  refine ⟨?_, h3⟩
  rw [h3] at h1
  unfold χ at h1
  by_cases ha : T q = a
  · exact ha
  · rw [if_neg ha] at h1
    split_ifs at h1 <;> omega

/- How a single change of letter moves the prefix sums. -/

lemma pre_update (q x : D) (hq : q ∈ S) (c : Fin r) :
    pre a b (Function.update T q c) S x =
      pre a b T S x + if rk q ≤ rk x then
        χ a b (Function.update T q c) q - χ a b T q else 0 := by
  unfold pre
  have h : ∀ y, χ a b (Function.update T q c) y =
      χ a b T y + if y = q then χ a b (Function.update T q c) q - χ a b T q else 0 := by
    intro y
    by_cases e : y = q
    · subst e; simp
    · rw [if_neg e, add_zero]
      unfold χ
      rw [Function.update_of_ne e]
  rw [Finset.sum_congr rfl (fun y _ => h y), Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp [hq]

lemma total_update (q : D) (hq : q ∈ S) (c : Fin r) :
    total a b (Function.update T q c) S =
      total a b T S + (χ a b (Function.update T q c) q - χ a b T q) := by
  unfold total
  have h : ∀ y, χ a b (Function.update T q c) y =
      χ a b T y + if y = q then χ a b (Function.update T q c) q - χ a b T q else 0 := by
    intro y
    by_cases e : y = q
    · subst e; simp
    · rw [if_neg e, add_zero]
      unfold χ
      rw [Function.update_of_ne e]
  rw [Finset.sum_congr rfl (fun y _ => h y), Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp [hq]

lemma eStep_spec (hab : a ≠ b) (hM : 0 < top a b T S) :
    total a b (eStep a b S T) S = total a b T S - 2 ∧
    top a b (eStep a b S T) S = top a b T S - 1 ∧
    fStep a b S (eStep a b S T) = T := by
  obtain ⟨q, hq⟩ := exE hM
  obtain ⟨hTq, hbef⟩ := E_letter hab hq hM
  have hd : χ a b (Function.update T q a) q - χ a b T q = -2 := by
    unfold χ
    rw [Function.update_self, hTq]
    simp [hab, hab.symm]
  rw [eStep_eq hq]
  have hpre : ∀ x, pre a b (Function.update T q a) S x =
      pre a b T S x + if rk q ≤ rk x then -2 else 0 := by
    intro x; rw [pre_update q x hq.1, hd]
  have htop : top a b (Function.update T q a) S = top a b T S - 1 := by
    apply top_eq_of
    · omega
    · intro x hx
      rw [hpre]
      split_ifs with h
      · have := pre_le_top (a := a) (b := b) (T := T) hx
        omega
      · have h1 := pre_le_top (a := a) (b := b) (T := T) hx
        have h2 : pre a b T S x ≠ top a b T S := fun e => h (hq.2.2 x hx e)
        omega
    · rcases before_cases (a := a) (b := b) (T := T) (S := S) q with
        ⟨h0, _⟩ | ⟨z, hz, hzq, h0, _⟩
      · left; omega
      · right
        refine ⟨z, hz, ?_⟩
        rw [hpre, if_neg (not_le.2 hzq), add_zero, ← h0, hbef]
  refine ⟨by rw [total_update q hq.1, hd]; ring, htop, ?_⟩
  have hF : IsF a b (Function.update T q a) S q := by
    refine ⟨hq.1, fun y hy hle => ?_, fun x hx hxx => ?_⟩
    · rw [htop, hpre, if_pos hle]
      have := pre_le_top (a := a) (b := b) (T := T) hy
      omega
    · by_contra hlt
      rw [not_le] at hlt
      rcases before_cases (a := a) (b := b) (T := T) (S := S) q with
        ⟨_, h4⟩ | ⟨z, hz, hzq, h0, hmax⟩
      · exact h4 x hx hlt
      · have := hxx z hz (hmax x hx hlt)
        rw [htop, hpre, if_neg (not_le.2 hzq), add_zero, ← h0, hbef] at this
        exact lt_irrefl _ this
  rw [fStep_eq hF, Function.update_idem, ← hTq, Function.update_eq_self]

lemma fStep_spec (hab : a ≠ b) (hM : total a b T S < top a b T S) :
    total a b (fStep a b S T) S = total a b T S + 2 ∧
    top a b (fStep a b S T) S = top a b T S + 1 ∧
    eStep a b S (fStep a b S T) = T := by
  obtain ⟨q, hq⟩ := exF hM
  obtain ⟨hTq, hbef⟩ := F_letter hab hq
  have hd : χ a b (Function.update T q b) q - χ a b T q = 2 := by
    unfold χ
    rw [Function.update_self, hTq]
    simp [hab, hab.symm]
  rw [fStep_eq hq]
  have hpre : ∀ x, pre a b (Function.update T q b) S x =
      pre a b T S x + if rk q ≤ rk x then 2 else 0 := by
    intro x; rw [pre_update q x hq.1, hd]
  have hq1 : pre a b T S q = top a b T S - 1 := by
    rw [pre_eq hq.1, hbef]
    unfold χ
    rw [hTq]
    simp [hab]
    ring
  have htop : top a b (Function.update T q b) S = top a b T S + 1 := by
    apply top_eq_of
    · have := top_nonneg (a := a) (b := b) (T := T) (S := S)
      omega
    · intro x hx
      rw [hpre]
      split_ifs with h
      · have := hq.2.1 x hx h
        omega
      · have := pre_le_top (a := a) (b := b) (T := T) hx
        omega
    · right
      refine ⟨q, hq.1, ?_⟩
      rw [hpre, if_pos le_rfl, hq1]
      ring
  refine ⟨by rw [total_update q hq.1, hd], htop, ?_⟩
  have hE : IsE a b (Function.update T q b) S q := by
    refine ⟨hq.1, ?_, fun y hy e => ?_⟩
    · rw [htop, hpre, if_pos le_rfl, hq1]; ring
    · by_contra hlt
      rw [not_le] at hlt
      rw [htop, hpre, if_neg (not_le.2 hlt), add_zero] at e
      have := pre_le_top (a := a) (b := b) (T := T) hy
      omega
  rw [eStep_eq hE, Function.update_idem, ← hTq, Function.update_eq_self]

/- Semistandardness is preserved. -/

/-- What is required of the region `S` on which the letters are changed. -/
structure Adm (a b : Fin r) (S : Finset D) (T₀ : D → Fin r) : Prop where
  up : ∀ x ∈ S, ∀ y : D, rk x ≤ rk y → y ∈ S
  run : ∀ T : D → Fin r, IsSemistandard T → (∀ z ∉ S, T z = T₀ z) →
    ∀ x ∈ S, ∀ y : D, y.1.1 = x.1.1 → x.1.2 < y.1.2 → T x = a → T y = a → y ∈ S
  above : ∀ T : D → Fin r, IsSemistandard T → (∀ z ∉ S, T z = T₀ z) →
    ∀ x y : D, y.1 = (x.1.1 + 1, x.1.2) → y ∈ S → x ∉ S → T x = a → T y ≠ b

lemma update_ss {q : D} {c : Fin r} (h : IsSemistandard T)
    (hr1 : ∀ y : D, y.1.1 = q.1.1 → y.1.2 < q.1.2 → T y ≤ c)
    (hr2 : ∀ y : D, y.1.1 = q.1.1 → q.1.2 < y.1.2 → c ≤ T y)
    (hc1 : ∀ y : D, y.1.2 = q.1.2 → y.1.1 < q.1.1 → T y < c)
    (hc2 : ∀ y : D, y.1.2 = q.1.2 → q.1.1 < y.1.1 → c < T y) :
    IsSemistandard (Function.update T q c) := by
  constructor
  · intro x y h1 h2
    by_cases ex : x = q
    · subst ex
      have ey : y ≠ x := fun e => by rw [e] at h2; exact lt_irrefl _ h2
      rw [Function.update_self, Function.update_of_ne ey]
      exact hr2 y h1.symm h2
    · by_cases ey : y = q
      · subst ey
        rw [Function.update_self, Function.update_of_ne ex]
        exact hr1 x h1 h2
      · rw [Function.update_of_ne ex, Function.update_of_ne ey]
        exact h.1 x y h1 h2
  · intro x y h1 h2
    by_cases ex : x = q
    · subst ex
      have ey : y ≠ x := fun e => by rw [e] at h2; exact lt_irrefl _ h2
      rw [Function.update_self, Function.update_of_ne ey]
      exact hc2 y h1.symm h2
    · by_cases ey : y = q
      · subst ey
        rw [Function.update_self, Function.update_of_ne ex]
        exact hc1 x h1 h2
      · rw [Function.update_of_ne ex, Function.update_of_ne ey]
        exact h.2 x y h1 h2

/-- A cell lying between two cells of a convex shape. -/
def mk (hD : Convex D) (u w : D) (p : ℕ × ℕ) (h1 : u.1.1 ≤ p.1) (h2 : u.1.2 ≤ p.2)
    (h3 : p.1 ≤ w.1.1) (h4 : p.2 ≤ w.1.2) : D :=
  ⟨p, hD u.1 u.2 w.1 w.2 p h1 h2 h3 h4⟩

lemma ss_eStep (hD : Convex D) (hab : b.val = a.val + 1) {T₀ : D → Fin r}
    (hA : Adm a b S T₀) (h : IsSemistandard T) (hag : ∀ z ∉ S, T z = T₀ z)
    (hM : 0 < top a b T S) :
    IsSemistandard (eStep a b S T) ∧ ∀ z ∉ S, eStep a b S T z = T₀ z := by
  have hne : a ≠ b := fun e => by rw [e] at hab; omega
  obtain ⟨q, hq⟩ := exE hM
  obtain ⟨hTq, hbef⟩ := E_letter hne hq hM
  rw [eStep_eq hq]
  refine ⟨?_, fun z hz => ?_⟩
  swap
  · rw [Function.update_of_ne (fun e : z = q => hz (by rw [e]; exact hq.1))]
    exact hag z hz
  have hqv : (T q).val = a.val + 1 := by rw [hTq, hab]
  have hleft : ∀ y : D, y.1.1 = q.1.1 → y.1.2 + 1 = q.1.2 → T y ≠ b := by
    intro y h1 h2 hy
    have hlt : rk q < rk y := rk_lt.2 (Or.inr ⟨h1.symm, by omega⟩)
    have hyS := hA.up q hq.1 y hlt.le
    have hb' : before a b T S y = pre a b T S q := by
      unfold before pre
      congr 1
      ext z
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro _
      rw [rk_lt, rk_le]
      unfold ReadLE
      omega
    have h3 := pre_eq (a := a) (b := b) (T := T) hyS
    have h4 := pre_le_top (a := a) (b := b) (T := T) hyS
    have h5 : χ a b T y = 1 := by
      unfold χ; rw [hy]; simp [hne.symm]
    rw [hb', hq.2.1, h5] at h3
    omega
  apply update_ss h
  · intro y h1 h2
    have hy1 : T y ≤ T q := h.1 y q h1 h2
    have hy2 : T y ≠ b := by
      intro e
      let l := mk hD y q (q.1.1, q.1.2 - 1) (by simp; omega) (by simp; omega)
        (by simp) (by simp)
      have hl1 : l.1.1 = q.1.1 := rfl
      have hl2 : l.1.2 = q.1.2 - 1 := rfl
      refine hleft l hl1 (by omega) ?_
      have hle : T y ≤ T l := by
        rcases lt_or_eq_of_le (show y.1.2 ≤ l.1.2 by omega) with c | c
        · exact h.1 y l (h1.trans hl1.symm) c
        · exact le_of_eq (congrArg T (Subtype.ext (Prod.ext (h1.trans hl1.symm) c)))
      have hge : T l ≤ T q := h.1 l q hl1 (by omega)
      rw [hTq] at hge
      rw [e] at hle
      exact le_antisymm hge hle
    have hy3 : (T y).val ≠ a.val + 1 := fun e => hy2 (Fin.ext (by omega))
    rw [Fin.le_def] at hy1 ⊢
    omega
  · intro y h1 h2
    have := h.1 q y h1.symm h2
    rw [Fin.le_def] at this ⊢
    omega
  swap
  · intro y h1 h2
    have := h.2 q y h1.symm h2
    rw [Fin.lt_def] at this ⊢
    omega
  · intro y h1 h2
    have hy := h.2 y q h1 h2
    rw [Fin.lt_def] at hy ⊢
    rcases Nat.lt_or_ge (T y).val a.val with c | c
    · exact c
    exfalso
    have hya : T y = a := Fin.ext (by omega)
    let x := mk hD y q (q.1.1 - 1, q.1.2) (by simp; omega) (by simp; omega)
      (by simp) (by simp)
    have hx1 : x.1.1 = q.1.1 - 1 := rfl
    have hx2 : x.1.2 = q.1.2 := rfl
    have hxa : T x = a := by
      have hge : T y ≤ T x := by
        rcases lt_or_eq_of_le (show y.1.1 ≤ x.1.1 by omega) with c' | c'
        · exact (h.2 y x (h1.trans hx2.symm) c').le
        · exact le_of_eq (congrArg T (Subtype.ext (Prod.ext c' (h1.trans hx2.symm))))
      have hlt : T x < T q := h.2 x q hx2 (by omega)
      rw [Fin.le_def] at hge
      rw [Fin.lt_def] at hlt
      exact Fin.ext (by rw [hya] at hge; omega)
    have hqx : q.1 = (x.1.1 + 1, x.1.2) := Prod.ext (by simp only; omega) hx2.symm
    by_cases hxS : x ∈ S
    swap
    · exact hA.above T h hag x q hqx hq.1 hxS hxa hTq
    -- the last column of the run of `b`s through `q`
    obtain ⟨w, hw, hwmax⟩ := Finset.exists_max_image
      (Finset.univ.filter (fun w : D => w.1.1 = q.1.1 ∧ T w = b)) (fun w => w.1.2)
      ⟨q, by simp [hTq]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw hwmax
    have hqw : q.1.2 ≤ w.1.2 := hwmax q ⟨rfl, hTq⟩
    let v := mk hD x w (q.1.1 - 1, w.1.2) (by simp; omega) (by simp; omega)
      (by simp; omega) (by simp)
    have hv1 : v.1.1 = q.1.1 - 1 := rfl
    have hv2 : v.1.2 = w.1.2 := rfl
    -- every `b` between `v` and `q` sits under an `a` in the same range
    have key : ∀ z : D, z.1.1 = q.1.1 → q.1.2 ≤ z.1.2 → z.1.2 ≤ w.1.2 → T z = b →
        ∃ z' : D, z'.1 = (q.1.1 - 1, z.1.2) ∧ T z' = a := by
      intro z z1 z2 z3 z4
      let z' := mk hD x z (q.1.1 - 1, z.1.2) (by simp; omega) (by simp; omega)
        (by simp; omega) (by simp)
      have e1 : z'.1.1 = q.1.1 - 1 := rfl
      have e2 : z'.1.2 = z.1.2 := rfl
      refine ⟨z', rfl, ?_⟩
      have hge : T x ≤ T z' := by
        rcases lt_or_eq_of_le (show x.1.2 ≤ z'.1.2 by omega) with c' | c'
        · exact h.1 x z' (hx1.trans e1.symm) c'
        · exact le_of_eq (congrArg T (Subtype.ext (Prod.ext (hx1.trans e1.symm) c')))
      have hlt : T z' < T z := h.2 z' z e2 (by omega)
      rw [Fin.le_def, hxa] at hge
      rw [Fin.lt_def, z4] at hlt
      exact Fin.ext (by omega)
    have hva : T v = a := by
      obtain ⟨z', e, hz'⟩ := key w hw.1 hqw le_rfl hw.2
      have : v = z' := Subtype.ext e.symm
      rw [this]; exact hz'
    have hvS : v ∈ S := by
      rcases lt_or_eq_of_le (show x.1.2 ≤ v.1.2 by omega) with c' | c'
      · exact hA.run T h hag x hxS v (hv1.trans hx1.symm) c' hxa hva
      · have : v = x := Subtype.ext (Prod.ext (hv1.trans hx1.symm) c'.symm)
        rw [this]; exact hxS
    have hvq : rk v < rk q := rk_lt.2 (Or.inl (by omega))
    have hsplit : pre a b T S q = before a b T S v +
        ∑ z ∈ S.filter (fun z => rk v ≤ rk z ∧ rk z ≤ rk q), χ a b T z := by
      unfold pre before
      have e1 : S.filter (fun z => rk z < rk v) =
          (S.filter (fun z => rk z ≤ rk q)).filter (fun z => rk z < rk v) := by
        rw [Finset.filter_filter]
        refine Finset.filter_congr fun z _ => ⟨fun hz => ⟨(hz.trans hvq).le, hz⟩, And.right⟩
      have e2 : S.filter (fun z => rk v ≤ rk z ∧ rk z ≤ rk q) =
          (S.filter (fun z => rk z ≤ rk q)).filter (fun z => ¬ rk z < rk v) := by
        rw [Finset.filter_filter]
        refine Finset.filter_congr fun z _ => ?_
        rw [not_lt]; exact and_comm
      rw [e1, e2, Finset.sum_filter_add_sum_filter_not]
    have hseg : ∑ z ∈ S.filter (fun z => rk v ≤ rk z ∧ rk z ≤ rk q), χ a b T z ≤ 0 := by
      set I := S.filter (fun z => rk v ≤ rk z ∧ rk z ≤ rk q) with hI
      unfold χ
      rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole, sub_nonpos, Nat.cast_le]
      have hb' : ∀ z ∈ I.filter (fun z => T z = b),
          z.1.1 = q.1.1 ∧ q.1.2 ≤ z.1.2 ∧ z.1.2 ≤ w.1.2 := by
        intro z hz
        rw [Finset.mem_filter, hI, Finset.mem_filter, rk_le, rk_le] at hz
        obtain ⟨⟨_, z1, z2⟩, z3⟩ := hz
        unfold ReadLE at z1 z2
        have hz1 : z.1.1 = q.1.1 := by
          by_contra c'
          have z4 : z.1.1 = q.1.1 - 1 := by omega
          have z5 : z.1.2 ≤ w.1.2 := by omega
          have : T z ≤ T v := by
            rcases lt_or_eq_of_le (show z.1.2 ≤ v.1.2 by omega) with d | d
            · exact h.1 z v (z4.trans hv1.symm) d
            · exact le_of_eq (congrArg T (Subtype.ext (Prod.ext (z4.trans hv1.symm) d)))
          rw [z3, hva, Fin.le_def] at this
          omega
        exact ⟨hz1, by omega, hwmax z ⟨hz1, z3⟩⟩
      refine Finset.card_le_card_of_injOn
        (fun z => if hz : (q.1.1 - 1, z.1.2) ∈ D then ⟨_, hz⟩ else z) ?_ ?_
      · intro z hz
        obtain ⟨z1, z2, z3⟩ := hb' z hz
        have z4 : T z = b := (Finset.mem_filter.1 hz).2
        obtain ⟨z', e, hz'⟩ := key z z1 z2 z3 z4
        have hm : (q.1.1 - 1, z.1.2) ∈ D := by rw [← e]; exact z'.2
        have hz'' : (⟨_, hm⟩ : D) = z' := Subtype.ext e.symm
        simp only [Finset.mem_coe, dif_pos hm, hz'']
        have e1 : z'.1.1 = q.1.1 - 1 := by rw [e]
        have e2 : z'.1.2 = z.1.2 := by rw [e]
        have r1 : rk v ≤ rk z' := by
          rw [rk_le]; unfold ReadLE; omega
        have r2 : rk z' ≤ rk q := by
          rw [rk_le]; unfold ReadLE; omega
        rw [Finset.mem_filter, hI, Finset.mem_filter]
        exact ⟨⟨hA.up v hvS z' r1, r1, r2⟩, hz'⟩
      · intro z hz z2 hz2 e
        obtain ⟨c1, c2, c3⟩ := hb' z hz
        obtain ⟨d1, d2, d3⟩ := hb' z2 hz2
        obtain ⟨z', e', _⟩ := key z c1 c2 c3 (Finset.mem_filter.1 hz).2
        obtain ⟨z2', e2', _⟩ := key z2 d1 d2 d3 (Finset.mem_filter.1 hz2).2
        have m1 : (q.1.1 - 1, z.1.2) ∈ D := by rw [← e']; exact z'.2
        have m2 : (q.1.1 - 1, z2.1.2) ∈ D := by rw [← e2']; exact z2'.2
        simp only [dif_pos m1, dif_pos m2] at e
        have := congrArg (fun t : D => t.1.2) e
        exact Subtype.ext (Prod.ext (c1.trans d1.symm) this)
    have hlt : before a b T S v < top a b T S := by
      rcases before_cases (a := a) (b := b) (T := T) (S := S) v with
        ⟨h0, _⟩ | ⟨z, hz, hzv, h0, _⟩
      · rw [h0]; exact hM
      · rw [h0]
        refine lt_of_le_of_ne (pre_le_top hz) (fun e => ?_)
        exact absurd (hq.2.2 z hz e) (not_le.2 (hzv.trans hvq))
    have := hq.2.1
    omega

lemma ss_fStep (hD : Convex D) (hab : b.val = a.val + 1) {T₀ : D → Fin r}
    (hA : Adm a b S T₀) (h : IsSemistandard T) (hag : ∀ z ∉ S, T z = T₀ z)
    (hM : total a b T S < top a b T S) :
    IsSemistandard (fStep a b S T) ∧ ∀ z ∉ S, fStep a b S T z = T₀ z := by
  have hne : a ≠ b := fun e => by rw [e] at hab; omega
  obtain ⟨q, hq⟩ := exF hM
  obtain ⟨hTq, hbef⟩ := F_letter hne hq
  rw [fStep_eq hq]
  refine ⟨?_, fun z hz => ?_⟩
  swap
  · rw [Function.update_of_ne (fun e : z = q => hz (by rw [e]; exact hq.1))]
    exact hag z hz
  have hqv : (T q).val = a.val := by rw [hTq]
  have hright : ∀ y : D, y.1.1 = q.1.1 → q.1.2 + 1 = y.1.2 → T y ≠ a := by
    intro y h1 h2 hy
    have hlt : rk y < rk q := rk_lt.2 (Or.inr ⟨h1, by omega⟩)
    by_cases hyS : y ∈ S
    · have hb' : before a b T S q = pre a b T S y := by
        unfold before pre
        congr 1
        ext z
        simp only [Finset.mem_filter, and_congr_right_iff]
        intro _
        rw [rk_lt, rk_le]
        unfold ReadLE
        omega
      have h3 := pre_eq (a := a) (b := b) (T := T) hyS
      have h4 := before_le_top (a := a) (b := b) (T := T) (S := S) y
      have h5 : χ a b T y = -1 := by
        unfold χ; rw [hy]; simp [hne]
      rw [← hb', hbef, h5] at h3
      omega
    · exact hyS (hA.run T h hag q hq.1 y h1 (by omega) hTq hy)
  apply update_ss h
  · intro y h1 h2
    have := h.1 y q h1 h2
    rw [Fin.le_def] at this ⊢
    omega
  · intro y h1 h2
    have hy1 : T q ≤ T y := h.1 q y h1.symm h2
    have hy2 : T y ≠ a := by
      intro e
      let l := mk hD q y (q.1.1, q.1.2 + 1) (by simp) (by simp) (by simp; omega)
        (by simp; omega)
      have hl1 : l.1.1 = q.1.1 := rfl
      have hl2 : l.1.2 = q.1.2 + 1 := rfl
      refine hright l hl1 (by omega) ?_
      have hge : T q ≤ T l := h.1 q l hl1.symm (by omega)
      have hle : T l ≤ T y := by
        rcases lt_or_eq_of_le (show l.1.2 ≤ y.1.2 by omega) with c | c
        · exact h.1 l y (hl1.trans h1.symm) c
        · exact le_of_eq (congrArg T (Subtype.ext (Prod.ext (hl1.trans h1.symm) c)))
      rw [hTq] at hge
      rw [e] at hle
      exact le_antisymm hle hge
    have hy3 : (T y).val ≠ a.val := fun e => hy2 (Fin.ext (by omega))
    rw [Fin.le_def] at hy1 ⊢
    omega
  · intro y h1 h2
    have := h.2 y q h1 h2
    rw [Fin.lt_def] at this ⊢
    omega
  · intro y h1 h2
    have hy := h.2 q y h1.symm h2
    rw [Fin.lt_def] at hy ⊢
    rcases Nat.lt_or_ge b.val (T y).val with c | c
    · exact c
    exfalso
    have hyb : T y = b := Fin.ext (by omega)
    let d := mk hD q y (q.1.1 + 1, q.1.2) (by simp) (by simp) (by simp; omega) (by simp; omega)
    have hd1 : d.1.1 = q.1.1 + 1 := rfl
    have hd2 : d.1.2 = q.1.2 := rfl
    have hdb : T d = b := by
      have hgt : T q < T d := h.2 q d hd2.symm (by omega)
      have hle : T d ≤ T y := by
        rcases lt_or_eq_of_le (show d.1.1 ≤ y.1.1 by omega) with c' | c'
        · exact (h.2 d y (hd2.trans h1.symm) c').le
        · exact le_of_eq (congrArg T (Subtype.ext (Prod.ext c' (hd2.trans h1.symm))))
      rw [Fin.lt_def] at hgt
      rw [Fin.le_def, hyb] at hle
      exact Fin.ext (by omega)
    -- the first column of the run of `a`s through `q`
    obtain ⟨w, hw, hwmin⟩ := Finset.exists_min_image
      (Finset.univ.filter (fun w : D => w.1.1 = q.1.1 ∧ T w = a)) (fun w => w.1.2)
      ⟨q, by simp [hTq]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw hwmin
    have hwq : w.1.2 ≤ q.1.2 := hwmin q ⟨rfl, hTq⟩
    let v := mk hD w d (q.1.1 + 1, w.1.2) (by simp; omega) (by simp) (by simp; omega)
      (by simp; omega)
    have hv1 : v.1.1 = q.1.1 + 1 := rfl
    have hv2 : v.1.2 = w.1.2 := rfl
    have key : ∀ z : D, z.1.1 = q.1.1 → w.1.2 ≤ z.1.2 → z.1.2 ≤ q.1.2 → T z = a →
        ∃ z' : D, z'.1 = (q.1.1 + 1, z.1.2) ∧ T z' = b := by
      intro z z1 z2 z3 z4
      let z' := mk hD z d (q.1.1 + 1, z.1.2) (by simp; omega) (by simp) (by simp; omega)
        (by simp; omega)
      have e1 : z'.1.1 = q.1.1 + 1 := rfl
      have e2 : z'.1.2 = z.1.2 := rfl
      refine ⟨z', rfl, ?_⟩
      have hgt : T z < T z' := h.2 z z' e2.symm (by omega)
      have hle : T z' ≤ T d := by
        rcases lt_or_eq_of_le (show z'.1.2 ≤ d.1.2 by omega) with c' | c'
        · exact h.1 z' d (e1.trans hd1.symm) c'
        · exact le_of_eq (congrArg T (Subtype.ext (Prod.ext (e1.trans hd1.symm) c')))
      rw [Fin.lt_def, z4] at hgt
      rw [Fin.le_def, hdb] at hle
      exact Fin.ext (by omega)
    have hvb : T v = b := by
      obtain ⟨z', e, hz'⟩ := key w hw.1 le_rfl hwq hw.2
      have : v = z' := Subtype.ext e.symm
      rw [this]; exact hz'
    have hqv' : rk q < rk v := rk_lt.2 (Or.inl (by omega))
    have hvS : v ∈ S := hA.up q hq.1 v hqv'.le
    have hsplit : pre a b T S v = pre a b T S q +
        ∑ z ∈ S.filter (fun z => rk q < rk z ∧ rk z ≤ rk v), χ a b T z := by
      unfold pre
      have e1 : S.filter (fun z => rk z ≤ rk q) =
          (S.filter (fun z => rk z ≤ rk v)).filter (fun z => rk z ≤ rk q) := by
        rw [Finset.filter_filter]
        refine Finset.filter_congr fun z _ => ⟨fun hz => ⟨hz.trans hqv'.le, hz⟩, And.right⟩
      have e2 : S.filter (fun z => rk q < rk z ∧ rk z ≤ rk v) =
          (S.filter (fun z => rk z ≤ rk v)).filter (fun z => ¬ rk z ≤ rk q) := by
        rw [Finset.filter_filter]
        refine Finset.filter_congr fun z _ => ?_
        rw [not_le]; exact and_comm
      rw [e1, e2, Finset.sum_filter_add_sum_filter_not]
    have hseg : 1 ≤ ∑ z ∈ S.filter (fun z => rk q < rk z ∧ rk z ≤ rk v), χ a b T z := by
      set I := S.filter (fun z => rk q < rk z ∧ rk z ≤ rk v) with hI
      unfold χ
      rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
      suffices (I.filter (fun z => T z = a)).card < (I.filter (fun z => T z = b)).card by omega
      have ha' : ∀ z ∈ I.filter (fun z => T z = a),
          z.1.1 = q.1.1 ∧ w.1.2 ≤ z.1.2 ∧ z.1.2 < q.1.2 := by
        intro z hz
        rw [Finset.mem_filter, hI, Finset.mem_filter, rk_lt, rk_le] at hz
        obtain ⟨⟨_, z1, z2⟩, z3⟩ := hz
        unfold ReadLE at z2
        have hz1 : z.1.1 = q.1.1 := by
          by_contra c'
          have z4 : z.1.1 = q.1.1 + 1 := by omega
          have z5 : w.1.2 ≤ z.1.2 := by omega
          have : T v ≤ T z := by
            rcases lt_or_eq_of_le (show v.1.2 ≤ z.1.2 by omega) with d' | d'
            · exact h.1 v z (hv1.trans z4.symm) d'
            · exact le_of_eq (congrArg T (Subtype.ext (Prod.ext (hv1.trans z4.symm) d')))
          rw [z3, hvb, Fin.le_def] at this
          omega
        exact ⟨hz1, hwmin z ⟨hz1, z3⟩, by omega⟩
      let g : D → D := fun z => if hz : (q.1.1 + 1, z.1.2) ∈ D then ⟨_, hz⟩ else z
      have hg : ∀ z ∈ I.filter (fun z => T z = a),
          (g z).1 = (q.1.1 + 1, z.1.2) ∧ T (g z) = b := by
        intro z hz
        obtain ⟨z1, z2, z3⟩ := ha' z hz
        obtain ⟨z', e, hz'⟩ := key z z1 z2 z3.le (Finset.mem_filter.1 hz).2
        have hm : (q.1.1 + 1, z.1.2) ∈ D := by rw [← e]; exact z'.2
        have : g z = z' := by
          simp only [g, dif_pos hm]
          exact Subtype.ext e.symm
        rw [this]; exact ⟨e, hz'⟩
      have hmem : ∀ z : D, z.1.1 = q.1.1 + 1 → w.1.2 ≤ z.1.2 → z.1.2 ≤ q.1.2 → T z = b →
          z ∈ I.filter (fun z => T z = b) := by
        intro z z1 z2 z3 z4
        have r1 : rk q < rk z := by rw [rk_lt]; omega
        have r2 : rk z ≤ rk v := by rw [rk_le]; unfold ReadLE; omega
        rw [Finset.mem_filter, hI, Finset.mem_filter]
        exact ⟨⟨hA.up q hq.1 z r1.le, r1, r2⟩, z4⟩
      have hdI : d ∈ I.filter (fun z => T z = b) := hmem d hd1 (by omega) (by omega) hdb
      have hle : (I.filter (fun z => T z = a)).card ≤
          ((I.filter (fun z => T z = b)).erase d).card := by
        refine Finset.card_le_card_of_injOn g ?_ ?_
        · intro z hz
          rw [Finset.mem_coe] at hz ⊢
          obtain ⟨z1, z2, z3⟩ := ha' z hz
          obtain ⟨e, hb'⟩ := hg z hz
          have e1 : (g z).1.1 = q.1.1 + 1 := by rw [e]
          have e2 : (g z).1.2 = z.1.2 := by rw [e]
          refine Finset.mem_erase.2 ⟨fun c' => ?_, hmem _ e1 (by omega) (by omega) hb'⟩
          have := congrArg (fun t : D => t.1.2) c'
          rw [e2, hd2] at this
          omega
        · intro z hz z2 hz2 e
          rw [Finset.mem_coe] at hz hz2
          have c1 := (ha' z hz).1
          have d1 := (ha' z2 hz2).1
          have := congrArg (fun t : D => t.1.2) e
          simp only [(hg z hz).1, (hg z2 hz2).1] at this
          exact Subtype.ext (Prod.ext (c1.trans d1.symm) this)
      rw [Finset.card_erase_of_mem hdI] at hle
      have := Finset.card_pos.2 ⟨d, hdI⟩
      omega
    have h1 := hq.2.1 v hvS hqv'.le
    have h2 : pre a b T S q = top a b T S - 1 := by
      rw [pre_eq hq.1, hbef]
      unfold χ
      rw [hTq]
      simp [hne]
      ring
    omega

end LR222439

namespace LR222439

open scoped Classical

variable {r : ℕ} {D : Finset (ℕ × ℕ)} {a b : Fin r} {T : D → Fin r} {S : Finset D}

/- The reflection of the letters `a`, `b` inside `S`. -/

def Keeps (a b : Fin r) (U T : D → Fin r) : Prop :=
  ∀ x, ∀ c, c ≠ a → c ≠ b → (U x = c ↔ T x = c)

lemma keep_update {q : D} (hq : T q = a ∨ T q = b) {d : Fin r} (hd : d = a ∨ d = b) :
    Keeps a b (Function.update T q d) T := by
  intro x c h1 h2
  by_cases e : x = q
  · subst e
    rw [Function.update_self]
    constructor
    · intro h
      rcases hd with hd | hd
      · exact absurd (h.symm.trans hd) h1
      · exact absurd (h.symm.trans hd) h2
    · intro h
      rcases hq with hq | hq
      · exact absurd (h.symm.trans hq) h1
      · exact absurd (h.symm.trans hq) h2
  · rw [Function.update_of_ne e]

lemma keep_eStep (hne : a ≠ b) (hM : 0 < top a b T S) : Keeps a b (eStep a b S T) T := by
  obtain ⟨q, hq⟩ := exE hM
  rw [eStep_eq hq]
  exact keep_update (Or.inr (E_letter hne hq hM).1) (Or.inl rfl)

lemma keep_fStep (hne : a ≠ b) (hM : total a b T S < top a b T S) :
    Keeps a b (fStep a b S T) T := by
  obtain ⟨q, hq⟩ := exF hM
  rw [fStep_eq hq]
  exact keep_update (Or.inl (F_letter hne hq).1) (Or.inr rfl)

lemma iterE (hD : Convex D) (hab : b.val = a.val + 1) {T₀ : D → Fin r}
    (hA : Adm a b S T₀) (h : IsSemistandard T) (hag : ∀ z ∉ S, T z = T₀ z) :
    ∀ n : ℕ, (n : ℤ) ≤ top a b T S →
      let U := (eStep a b S)^[n] T
      IsSemistandard U ∧ (∀ z ∉ S, U z = T₀ z) ∧ total a b U S = total a b T S - 2 * n ∧
      top a b U S = top a b T S - n ∧ (fStep a b S)^[n] U = T ∧ Keeps a b U T := by
  have hne : a ≠ b := fun e => by rw [e] at hab; omega
  intro n
  induction n with
  | zero => intro _; exact ⟨h, hag, by simp, by simp, rfl, fun _ _ _ _ => Iff.rfl⟩
  | succ n ih =>
      intro hn
      push_cast at hn
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih (by omega)
      have hM : 0 < top a b ((eStep a b S)^[n] T) S := by rw [h4]; omega
      obtain ⟨g1, g2⟩ := ss_eStep hD hab hA h1 h2 hM
      obtain ⟨s1, s2, s3⟩ := eStep_spec hne hM
      intro U
      have hU : U = eStep a b S ((eStep a b S)^[n] T) := Function.iterate_succ_apply' _ _ _
      rw [hU]
      refine ⟨g1, g2, by rw [s1, h3]; push_cast; ring, by rw [s2, h4]; push_cast; ring, ?_⟩
      refine ⟨by rw [Function.iterate_succ_apply, s3, h5], fun x c c1 c2 => ?_⟩
      exact (keep_eStep hne hM x c c1 c2).trans (h6 x c c1 c2)

lemma iterF (hD : Convex D) (hab : b.val = a.val + 1) {T₀ : D → Fin r}
    (hA : Adm a b S T₀) (h : IsSemistandard T) (hag : ∀ z ∉ S, T z = T₀ z) :
    ∀ n : ℕ, total a b T S + n ≤ top a b T S →
      let U := (fStep a b S)^[n] T
      IsSemistandard U ∧ (∀ z ∉ S, U z = T₀ z) ∧ total a b U S = total a b T S + 2 * n ∧
      top a b U S = top a b T S + n ∧ (eStep a b S)^[n] U = T ∧ Keeps a b U T := by
  have hne : a ≠ b := fun e => by rw [e] at hab; omega
  intro n
  induction n with
  | zero => intro _; exact ⟨h, hag, by simp, by simp, rfl, fun _ _ _ _ => Iff.rfl⟩
  | succ n ih =>
      intro hn
      push_cast at hn
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih (by omega)
      have hM : total a b ((fStep a b S)^[n] T) S < top a b ((fStep a b S)^[n] T) S := by
        rw [h3, h4]; omega
      obtain ⟨g1, g2⟩ := ss_fStep hD hab hA h1 h2 hM
      obtain ⟨s1, s2, s3⟩ := fStep_spec hne hM
      intro U
      have hU : U = fStep a b S ((fStep a b S)^[n] T) := Function.iterate_succ_apply' _ _ _
      rw [hU]
      refine ⟨g1, g2, by rw [s1, h3]; push_cast; ring, by rw [s2, h4]; push_cast; ring, ?_⟩
      refine ⟨by rw [Function.iterate_succ_apply, s3, h5], fun x c c1 c2 => ?_⟩
      exact (keep_fStep hne hM x c c1 c2).trans (h6 x c c1 c2)

noncomputable def refl (a b : Fin r) (S : Finset D) (T : D → Fin r) : D → Fin r :=
  if 0 ≤ total a b T S then (eStep a b S)^[(total a b T S).toNat] T
  else (fStep a b S)^[(-total a b T S).toNat] T

lemma refl_spec (hD : Convex D) (hab : b.val = a.val + 1) {T₀ : D → Fin r}
    (hA : Adm a b S T₀) (h : IsSemistandard T) (hag : ∀ z ∉ S, T z = T₀ z) :
    IsSemistandard (refl a b S T) ∧ (∀ z ∉ S, refl a b S T z = T₀ z) ∧
      total a b (refl a b S T) S = -total a b T S ∧ refl a b S (refl a b S T) = T ∧
      Keeps a b (refl a b S T) T := by
  have htl : total a b T S ≤ top a b T S := total_le_top
  have h0 : 0 ≤ top a b T S := top_nonneg
  by_cases hd : 0 ≤ total a b T S
  · have hn : ((total a b T S).toNat : ℤ) = total a b T S := Int.toNat_of_nonneg hd
    obtain ⟨h1, h2, h3, _, h5, h6⟩ :=
      iterE hD hab hA h hag (total a b T S).toNat (by omega)
    have hr : refl a b S T = (eStep a b S)^[(total a b T S).toNat] T := if_pos hd
    have ht : total a b (refl a b S T) S = -total a b T S := by
      rw [hr, h3, hn]; ring
    refine ⟨by rw [hr]; exact h1, by rw [hr]; exact h2, ht, ?_, by rw [hr]; exact h6⟩
    have e : refl a b S (refl a b S T) =
        if 0 ≤ total a b (refl a b S T) S
        then (eStep a b S)^[(total a b (refl a b S T) S).toNat] (refl a b S T)
        else (fStep a b S)^[(-total a b (refl a b S T) S).toNat] (refl a b S T) := rfl
    rw [e, ht]
    split_ifs with c
    · have c0 : total a b T S = 0 := by omega
      have : refl a b S T = T := by rw [hr, c0]; rfl
      rw [this, c0]; rfl
    · rw [neg_neg, hr]; exact h5
  · have hn : ((-total a b T S).toNat : ℤ) = -total a b T S :=
      Int.toNat_of_nonneg (by omega)
    obtain ⟨h1, h2, h3, _, h5, h6⟩ :=
      iterF hD hab hA h hag (-total a b T S).toNat (by omega)
    have hr : refl a b S T = (fStep a b S)^[(-total a b T S).toNat] T := if_neg hd
    have ht : total a b (refl a b S T) S = -total a b T S := by
      rw [hr, h3, hn]; ring
    refine ⟨by rw [hr]; exact h1, by rw [hr]; exact h2, ht, ?_, by rw [hr]; exact h6⟩
    have e : refl a b S (refl a b S T) =
        if 0 ≤ total a b (refl a b S T) S
        then (eStep a b S)^[(total a b (refl a b S T) S).toNat] (refl a b S T)
        else (fStep a b S)^[(-total a b (refl a b S T) S).toNat] (refl a b S T) := rfl
    rw [e, ht, if_pos (by omega), hr]; exact h5

/- Counting letters. -/

def cnt (T : D → Fin r) (A : Finset D) (c : Fin r) : ℕ := (A.filter fun x => T x = c).card

lemma total_cnt (T : D → Fin r) (A : Finset D) :
    total a b T A = (cnt T A b : ℤ) - cnt T A a := by
  unfold total χ cnt
  rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]

lemma cnt_other {T U : D → Fin r} {A : Finset D}
    (h : ∀ x ∈ A, ∀ c, c ≠ a → c ≠ b → (U x = c ↔ T x = c)) (c : Fin r)
    (h1 : c ≠ a) (h2 : c ≠ b) : cnt U A c = cnt T A c := by
  unfold cnt
  congr 1
  exact Finset.filter_congr fun x hx => h x hx c h1 h2

/- Weights. -/

def wt (T : D → Fin r) : Fin r → ℕ := fun c => cnt T Finset.univ c

/-- Weight after reflecting the letters inside `S`. -/
lemma wt_refl (hne : a ≠ b) {U : D → Fin r} (hag : ∀ z ∉ S, U z = T z)
    (ht : total a b U S = -total a b T S) (hk : Keeps a b U T) :
    cnt U S a = cnt T S b ∧ cnt U S b = cnt T S a ∧
      (∀ c, wt U c = cnt U S c + cnt T Sᶜ c) ∧ (∀ c, wt T c = cnt T S c + cnt T Sᶜ c) ∧
      (∀ c, c ≠ a → c ≠ b → cnt U S c = cnt T S c) := by
  have other : ∀ c, c ≠ a → c ≠ b → cnt U S c = cnt T S c := fun c h1 h2 =>
    cnt_other (a := a) (b := b) (fun x _ c h1 h2 => hk x c h1 h2) c h1 h2
  have two : ∀ V : D → Fin r, cnt V S a + cnt V S b +
      (S.filter fun x => ¬ (V x = a ∨ V x = b)).card = S.card := by
    intro V
    unfold cnt
    rw [← Finset.card_union_of_disjoint, ← Finset.filter_or,
      Finset.card_filter_add_card_filter_not]
    rw [Finset.disjoint_filter]
    intro x _ h1 h2
    exact hne (h1.symm.trans h2)
  have rest : (S.filter fun x => ¬ (U x = a ∨ U x = b)) =
      S.filter fun x => ¬ (T x = a ∨ T x = b) := by
    refine Finset.filter_congr fun x _ => not_congr ?_
    constructor
    · intro h
      by_contra c
      rw [not_or] at c
      have := (hk x (T x) c.1 c.2).2 rfl
      rw [this] at h
      exact h.elim c.1 c.2
    · intro h
      by_contra c
      rw [not_or] at c
      have := (hk x (U x) c.1 c.2).1 rfl
      rw [this] at h
      exact h.elim c.1 c.2
  have s1 := two U
  have s2 := two T
  rw [rest] at s1
  rw [total_cnt, total_cnt] at ht
  have split : ∀ (V : D → Fin r) c, wt V c = cnt V S c + cnt V Sᶜ c := by
    intro V c
    unfold wt cnt
    rw [← Finset.card_union_of_disjoint, ← Finset.filter_union, Finset.union_compl]
    exact Finset.disjoint_filter_filter disjoint_compl_right
  have comp : ∀ c, cnt U Sᶜ c = cnt T Sᶜ c := by
    intro c
    unfold cnt
    congr 1
    exact Finset.filter_congr fun x hx => by rw [hag x (Finset.mem_compl.1 hx)]
  exact ⟨by omega, by omega, fun c => by rw [split U, comp], split T, other⟩

open Classical in
noncomputable def SS (D : Finset (ℕ × ℕ)) (r : ℕ) : Finset (D → Fin r) :=
  Finset.univ.filter IsSemistandard

lemma mem_SS {T : D → Fin r} : T ∈ SS D r ↔ IsSemistandard T := by simp [SS]

lemma adm_univ (T : D → Fin r) : Adm a b Finset.univ T :=
  ⟨fun _ _ _ _ => Finset.mem_univ _, fun _ _ _ _ _ _ _ _ _ _ => Finset.mem_univ _,
    fun _ _ _ _ _ _ _ h => absurd (Finset.mem_univ _) h⟩

/- Symmetry of the skew Schur polynomial. -/

lemma sum_swap (hD : Convex D) (hab : b.val = a.val + 1) {β : Type*} [AddCommMonoid β]
    (F : (Fin r → ℕ) → β) :
    ∑ T ∈ SS D r, F (wt T ∘ Equiv.swap a b) = ∑ T ∈ SS D r, F (wt T) := by
  have hne : a ≠ b := fun e => by rw [e] at hab; omega
  have spec : ∀ T : D → Fin r, IsSemistandard T →
      IsSemistandard (refl a b Finset.univ T) ∧
      refl a b Finset.univ (refl a b Finset.univ T) = T ∧
      wt (refl a b Finset.univ T) = wt T ∘ Equiv.swap a b := by
    intro T hT
    obtain ⟨h1, h2, h3, h4, h5⟩ :=
      refl_spec (a := a) (b := b) hD hab (adm_univ T) hT (fun _ _ => rfl)
    obtain ⟨c1, c2, c3, c4, c5⟩ := wt_refl (T := T) hne h2 h3 h5
    refine ⟨h1, h4, funext fun c => ?_⟩
    have e0 : ∀ V : D → Fin r, ∀ c, cnt V (Finset.univ : Finset D)ᶜ c = 0 := by
      intro V c; simp [cnt]
    simp only [Function.comp]
    rw [c3, c4]
    simp only [e0, add_zero]
    by_cases ea : c = a
    · rw [ea, Equiv.swap_apply_left, c1]
    by_cases eb : c = b
    · rw [eb, Equiv.swap_apply_right, c2]
    rw [Equiv.swap_apply_of_ne_of_ne ea eb, c5 c ea eb]
  refine Finset.sum_nbij' (refl a b Finset.univ) (refl a b Finset.univ) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    exact mem_SS.2 (spec T (mem_SS.1 hT)).1
  · intro T hT
    exact mem_SS.2 (spec T (mem_SS.1 hT)).1
  · intro T hT
    exact (spec T (mem_SS.1 hT)).2.1
  · intro T hT
    exact (spec T (mem_SS.1 hT)).2.1
  · intro T hT
    rw [(spec T (mem_SS.1 hT)).2.2]

lemma sum_perm (hD : Convex D) {β : Type*} [AddCommMonoid β]
    (σ : Equiv.Perm (Fin r)) : ∀ F : (Fin r → ℕ) → β,
    ∑ T ∈ SS D r, F (wt T ∘ σ) = ∑ T ∈ SS D r, F (wt T) := by
  cases r with
  | zero =>
      intro F
      refine Finset.sum_congr rfl fun T _ => ?_
      congr 1
      exact funext fun c => c.elim0
  | succ n =>
      have : σ ∈ Submonoid.closure
          (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
        rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
      induction this using Submonoid.closure_induction with
      | mem x hx =>
          obtain ⟨i, rfl⟩ := hx
          intro F
          exact sum_swap hD (by simp) F
      | one => intro F; rfl
      | mul x y _ _ ihx ihy =>
          intro F
          have h1 := ihy (fun w => F w)
          have h2 := ihx (fun w => F (w ∘ y))
          exact h2.trans h1

/- Alternants. -/

noncomputable def mon (e : Fin r → ℕ) : MvPolynomial (Fin r) ℤ :=
  MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm e) 1

lemma mon_add (e f : Fin r → ℕ) : mon (e + f) = mon e * mon f := by
  unfold mon
  rw [MvPolynomial.monomial_mul, mul_one]
  congr 2
  ext i
  simp

noncomputable def alt (e : Fin r → ℕ) : MvPolynomial (Fin r) ℤ :=
  ∑ σ : Equiv.Perm (Fin r), (Equiv.Perm.sign σ : ℤ) • mon (e ∘ σ)

noncomputable def schur (D : Finset (ℕ × ℕ)) (r : ℕ) : MvPolynomial (Fin r) ℤ :=
  ∑ T ∈ SS D r, mon (wt T)

def δ (r : ℕ) : Fin r → ℕ := fun i => r - 1 - i.val

lemma alt_mul_schur (hD : Convex D) :
    alt (δ r) * schur D r = ∑ T ∈ SS D r, alt (wt T + δ r) := by
  have h : ∑ T ∈ SS D r, alt (wt T + δ r) =
      ∑ σ : Equiv.Perm (Fin r), (Equiv.Perm.sign σ : ℤ) • (mon (δ r ∘ σ) * schur D r) := by
    unfold alt
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.smul_sum]
    congr 1
    have h1 : schur D r = ∑ T ∈ SS D r, mon (wt T ∘ σ) := by
      unfold schur
      exact (sum_perm hD σ mon).symm
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [← mon_add]
    congr 1
    exact funext fun i => Nat.add_comm _ _
  rw [h]
  unfold alt
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun σ _ => smul_mul_assoc _ _ _

/- The sign reversing involution on the tableaux which are not lattice. -/

def Lat (T : D → Fin r) : Prop :=
  ∀ p : D, ∀ a b : Fin r, b.val = a.val + 1 → pre a b T Finset.univ p ≤ 0

def Bad (T : D → Fin r) (p : D) : Prop :=
  (∃ a b : Fin r, b.val = a.val + 1 ∧ 0 < pre a b T Finset.univ p) ∧
    ∀ x : D, rk x < rk p → ∀ a b : Fin r, b.val = a.val + 1 → pre a b T Finset.univ x ≤ 0

lemma exBad (h : ¬ Lat T) : ∃ p, Bad T p := by
  classical
  unfold Lat at h
  push Not at h
  obtain ⟨p, a, b, hab, hp⟩ := h
  obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun p : D => ∃ a b : Fin r, b.val = a.val + 1 ∧
      0 < pre a b T Finset.univ p) rk
    ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _, a, b, hab, hp⟩⟩
  rw [Finset.mem_filter] at hq
  refine ⟨q, hq.2, fun x hx a b hab => le_of_not_gt fun c => ?_⟩
  exact absurd (hmin x (Finset.mem_filter.2 ⟨Finset.mem_univ _, a, b, hab, c⟩)) (not_le.2 hx)

/-- The cells read after `p`. -/
def after (p : D) : Finset D := Finset.univ.filter fun x => rk p < rk x

lemma mem_after {p x : D} : x ∈ after p ↔ rk p < rk x := by simp [after]

lemma pre_agree {U : D → Fin r} {p x : D} (h : ∀ z ∉ after p, U z = T z) (hx : rk x ≤ rk p)
    (a b : Fin r) : pre a b U Finset.univ x = pre a b T Finset.univ x := by
  unfold pre
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [Finset.mem_filter] at hy
  have : y ∉ after p := by
    rw [mem_after, not_lt]; exact hy.2.trans hx
  unfold χ
  rw [h y this]

lemma bad_agree {U : D → Fin r} {p : D} (h : ∀ z ∉ after p, U z = T z) (hb : Bad T p) :
    Bad U p := by
  obtain ⟨⟨a, b, hab, hp⟩, hmin⟩ := hb
  refine ⟨⟨a, b, hab, by rw [pre_agree h le_rfl]; exact hp⟩, fun x hx a b hab => ?_⟩
  rw [pre_agree h hx.le]; exact hmin x hx a b hab

lemma bad_unique {p q : D} (hp : Bad T p) (hq : Bad T q) : p = q := by
  refine rk_inj (le_antisymm (le_of_not_gt fun h => ?_) (le_of_not_gt fun h => ?_))
  · obtain ⟨a, b, hab, c⟩ := hq.1
    exact absurd (hp.2 q h a b hab) (not_le.2 c)
  · obtain ⟨a, b, hab, c⟩ := hp.1
    exact absurd (hq.2 p h a b hab) (not_le.2 c)

/-- At the first offending cell the letter is `b`, and the excess of `b` over `a` goes
from zero to one there. -/
lemma bad_data {p : D} (hb : Bad T p) (hab : b.val = a.val + 1)
    (hp : 0 < pre a b T Finset.univ p) :
    T p = b ∧ pre a b T Finset.univ p = 1 ∧ before a b T Finset.univ p = 0 := by
  have hne : a ≠ b := fun e => by rw [e] at hab; omega
  have h1 := pre_eq (a := a) (b := b) (T := T) (Finset.mem_univ p)
  have h2 : before a b T Finset.univ p ≤ 0 := by
    rcases before_cases (a := a) (b := b) (T := T) (S := Finset.univ) p with
      ⟨h0, _⟩ | ⟨z, _, hz, h0, _⟩
    · omega
    · rw [h0]; exact hb.2 z hz a b hab
  have h3 : χ a b T p ≤ 1 := by unfold χ; split_ifs <;> omega
  have h4 : χ a b T p = 1 := by omega
  refine ⟨?_, by omega, by omega⟩
  unfold χ at h4
  by_contra c
  rw [if_neg c] at h4
  split_ifs at h4 <;> omega

lemma adm_after (hD : Convex D) (hab : b.val = a.val + 1) {p : D} (hb : Bad T p)
    (hp : 0 < pre a b T Finset.univ p) : Adm a b (after p) T := by
  have hne : a ≠ b := fun e => by rw [e] at hab; omega
  obtain ⟨hTp, hp1, hp0⟩ := bad_data hb hab hp
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hxy
    rw [mem_after] at hx ⊢
    exact lt_of_lt_of_le hx hxy
  · intro U hU hag x hx y h1 h2 hxa hya
    rw [mem_after] at hx ⊢
    by_contra hc
    have hUp : U p = b := by rw [hag p (by simp [mem_after]), hTp]
    have hyp : rk y ≤ rk p := not_lt.1 hc
    rw [rk_le] at hyp
    rw [rk_lt] at hx
    unfold ReadLE at hyp
    have c1 : p.1.1 = x.1.1 := by omega
    have c2 : x.1.2 < p.1.2 := by omega
    have c3 : p.1.2 ≤ y.1.2 := by omega
    have l1 : U x ≤ U p := hU.1 x p c1.symm c2
    have l2 : U p ≤ U y := by
      rcases lt_or_eq_of_le c3 with c | c
      · exact hU.1 p y (c1.trans h1.symm) c
      · exact le_of_eq (congrArg U (Subtype.ext (Prod.ext (c1.trans h1.symm) c)))
    rw [hxa, hUp, Fin.le_def] at l1
    rw [hUp, hya, Fin.le_def] at l2
    omega
  · intro U hU hag x y hxy hy hx hxa hyb
    have hUp : U p = b := by rw [hag p (by simp [mem_after]), hTp]
    have hbU : Bad U p := bad_agree hag hb
    have hposU : 0 < pre a b U Finset.univ p := by
      rw [pre_agree hag le_rfl]; exact hp
    obtain ⟨_, hU1, hU0⟩ := bad_data hbU hab hposU
    rw [mem_after] at hy hx
    rw [rk_lt] at hy
    have hx' : rk x ≤ rk p := not_lt.1 hx
    rw [rk_le] at hx'
    unfold ReadLE at hx'
    have hy1 : y.1.1 = x.1.1 + 1 := by rw [hxy]
    have hy2 : y.1.2 = x.1.2 := by rw [hxy]
    rcases hy with hy | ⟨hy, hy'⟩
    · -- `y` lies below the row of `p`
      have c1 : p.1.1 = x.1.1 := by omega
      have c2 : p.1.2 ≤ x.1.2 := by omega
      let w := mk hD p y (p.1.1 + 1, p.1.2) (by simp) (by simp) (by simp; omega)
        (by simp; omega)
      have w1 : w.1.1 = p.1.1 + 1 := rfl
      have w2 : w.1.2 = p.1.2 := rfl
      have l1 : U p < U w := hU.2 p w w2.symm (by omega)
      have l2 : U w ≤ U y := by
        rcases lt_or_eq_of_le (show w.1.2 ≤ y.1.2 by omega) with c | c
        · exact hU.1 w y (by omega) c
        · exact le_of_eq (congrArg U (Subtype.ext (Prod.ext (by omega) c)))
      rw [hUp, Fin.lt_def] at l1
      rw [hyb, Fin.le_def] at l2
      omega
    · -- `y` lies in the row of `p`, so `x` lies in the row above
      have hxr : x.1.1 + 1 = p.1.1 := by omega
      have hyp : y.1.2 < p.1.2 := hy'
      have hrow : ∀ z : D, z.1.1 = p.1.1 → x.1.2 ≤ z.1.2 → z.1.2 ≤ p.1.2 → U z = b := by
        intro z z1 z2 z3
        have l1 : U y ≤ U z := by
          rcases lt_or_eq_of_le (show y.1.2 ≤ z.1.2 by omega) with c | c
          · exact hU.1 y z (by omega) c
          · exact le_of_eq (congrArg U (Subtype.ext (Prod.ext (by omega) c)))
        have l2 : U z ≤ U p := by
          rcases lt_or_eq_of_le z3 with c | c
          · exact hU.1 z p z1 c
          · exact le_of_eq (congrArg U (Subtype.ext (Prod.ext z1 c)))
        rw [hyb] at l1
        rw [hUp] at l2
        exact le_antisymm l2 l1
      have above : ∀ z : D, z.1.1 = p.1.1 → x.1.2 ≤ z.1.2 → U z = b →
          ∃ z' : D, z'.1 = (x.1.1, z.1.2) ∧ U z' = a := by
        intro z z1 z2 z3
        let z' := mk hD x z (x.1.1, z.1.2) (by simp) (by simp; omega) (by simp; omega)
          (by simp)
        have e1 : z'.1.1 = x.1.1 := rfl
        have e2 : z'.1.2 = z.1.2 := rfl
        refine ⟨z', rfl, ?_⟩
        have l1 : U x ≤ U z' := by
          rcases lt_or_eq_of_le (show x.1.2 ≤ z'.1.2 by omega) with c | c
          · exact hU.1 x z' e1.symm c
          · exact le_of_eq (congrArg U (Subtype.ext (Prod.ext e1.symm c)))
        have l2 : U z' < U z := hU.2 z' z e2 (by omega)
        rw [hxa, Fin.le_def] at l1
        rw [z3, Fin.lt_def] at l2
        exact Fin.ext (by omega)
      -- the excess over the two rows up to `p` contradicts the value `1`
      let start : Finset D := Finset.univ.filter fun z =>
        z.1.1 < x.1.1 ∨ (z.1.1 = x.1.1 ∧ a.val < (U z).val)
      let mid : Finset D := Finset.univ.filter fun z => rk z ≤ rk p ∧ z ∉ start
      have hstart : ∑ z ∈ start, χ a b U z ≤ 0 := by
        by_cases hne' : start.Nonempty
        · obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image start rk hne'
          have hm' := (Finset.mem_filter.1 hm).2
          have hmp : rk m < rk p := by rw [rk_lt]; omega
          have : ∑ z ∈ start, χ a b U z = pre a b U Finset.univ m := by
            unfold pre
            congr 1
            ext z
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · exact hmax z
            · intro hz
              rw [rk_le] at hz
              unfold ReadLE at hz
              refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
              rcases hz with hz | ⟨hz, hz'⟩
              · omega
              · rcases hm' with c | ⟨c, c'⟩
                · omega
                · refine Or.inr ⟨by omega, ?_⟩
                  rcases lt_or_eq_of_le hz' with d | d
                  · have := hU.1 m z hz.symm d
                    rw [Fin.le_def] at this
                    omega
                  · have : z = m := Subtype.ext (Prod.ext hz d.symm)
                    rw [this]; exact c'
          rw [this]
          exact hbU.2 m hmp a b hab
        · rw [Finset.not_nonempty_iff_eq_empty] at hne'
          rw [hne', Finset.sum_empty]
      have hmid : ∑ z ∈ mid, χ a b U z < 0 := by
        unfold χ
        rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole, sub_neg, Nat.cast_lt]
        have hb' : ∀ z ∈ mid.filter (fun z => U z = b),
            z.1.1 = p.1.1 ∧ x.1.2 < z.1.2 := by
          intro z hz
          obtain ⟨hz1, hz2⟩ := Finset.mem_filter.1 hz
          obtain ⟨_, hz3, hz4⟩ := Finset.mem_filter.1 hz1
          rw [rk_le] at hz3
          unfold ReadLE at hz3
          have hz5 : ¬ (z.1.1 < x.1.1 ∨ (z.1.1 = x.1.1 ∧ a.val < (U z).val)) :=
            fun c => hz4 (Finset.mem_filter.2 ⟨Finset.mem_univ _, c⟩)
          rw [hz2] at hz5
          have z1 : z.1.1 = p.1.1 := by omega
          refine ⟨z1, lt_of_not_ge fun c => ?_⟩
          have hzp : p.1.2 ≤ z.1.2 := by omega
          omega
        let g : D → D := fun z => if hz : (x.1.1, z.1.2) ∈ D then ⟨_, hz⟩ else z
        have hg : ∀ z ∈ mid.filter (fun z => U z = b),
            (g z).1 = (x.1.1, z.1.2) ∧ U (g z) = a := by
          intro z hz
          obtain ⟨z1, z2⟩ := hb' z hz
          obtain ⟨z', e, hz'⟩ := above z z1 z2.le (Finset.mem_filter.1 hz).2
          have hm : (x.1.1, z.1.2) ∈ D := by rw [← e]; exact z'.2
          have : g z = z' := by
            simp only [g, dif_pos hm]
            exact Subtype.ext e.symm
          rw [this]; exact ⟨e, hz'⟩
        have hxmid : x ∈ mid.filter (fun z => U z = a) := by
          refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩, hxa⟩
          · rw [rk_le]; unfold ReadLE; omega
          · intro c
            have := (Finset.mem_filter.1 c).2
            rw [hxa] at this
            omega
        have hle : (mid.filter (fun z => U z = b)).card ≤
            ((mid.filter (fun z => U z = a)).erase x).card := by
          refine Finset.card_le_card_of_injOn g ?_ ?_
          · intro z hz
            rw [Finset.mem_coe] at hz ⊢
            obtain ⟨z1, z2⟩ := hb' z hz
            obtain ⟨e, ha'⟩ := hg z hz
            have e1 : (g z).1.1 = x.1.1 := by rw [e]
            have e2 : (g z).1.2 = z.1.2 := by rw [e]
            refine Finset.mem_erase.2 ⟨fun c => ?_, Finset.mem_filter.2
              ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩, ha'⟩⟩
            · have := congrArg (fun t : D => t.1.2) c
              rw [e2] at this
              omega
            · rw [rk_le]; unfold ReadLE; omega
            · intro c
              have := (Finset.mem_filter.1 c).2
              rw [ha'] at this
              omega
          · intro z hz z2 hz2 e
            rw [Finset.mem_coe] at hz hz2
            have c1 := (hb' z hz).1
            have d1 := (hb' z2 hz2).1
            have := congrArg (fun t : D => t.1.2) e
            simp only [(hg z hz).1, (hg z2 hz2).1] at this
            exact Subtype.ext (Prod.ext (c1.trans d1.symm) this)
        rw [Finset.card_erase_of_mem hxmid] at hle
        have := Finset.card_pos.2 ⟨x, hxmid⟩
        omega
      have hsum : pre a b U Finset.univ p =
          ∑ z ∈ start, χ a b U z + ∑ z ∈ mid, χ a b U z := by
        unfold pre
        rw [← Finset.sum_union]
        · congr 1
          ext z
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, mid]
          constructor
          · intro hz
            by_cases c : z ∈ start
            · exact Or.inl c
            · exact Or.inr ⟨hz, c⟩
          · rintro (c | c)
            · have := (Finset.mem_filter.1 c).2
              rw [rk_le]; unfold ReadLE
              omega
            · exact c.1
        · rw [Finset.disjoint_left]
          intro z hz c
          exact (Finset.mem_filter.1 c).2.2 hz
      omega

noncomputable def flip (T : D → Fin r) : D → Fin r := by
  classical
  exact
    if h : ∃ x : D × Fin r × Fin r,
        Bad T x.1 ∧ x.2.2.val = x.2.1.val + 1 ∧ 0 < pre x.2.1 x.2.2 T Finset.univ x.1
    then refl h.choose.2.1 h.choose.2.2 (after h.choose.1) T
    else T

lemma flip_eq {p : D} (hb : Bad T p) (hab : b.val = a.val + 1)
    (hp : 0 < pre a b T Finset.univ p) : flip T = refl a b (after p) T := by
  have he : ∃ x : D × Fin r × Fin r,
      Bad T x.1 ∧ x.2.2.val = x.2.1.val + 1 ∧ 0 < pre x.2.1 x.2.2 T Finset.univ x.1 :=
    ⟨(p, a, b), hb, hab, hp⟩
  unfold flip
  rw [dif_pos he]
  obtain ⟨c1, c2, c3⟩ := he.choose_spec
  have e1 : he.choose.1 = p := bad_unique c1 hb
  have e2 : he.choose.2.2 = b := by
    have h1 := (bad_data c1 c2 c3).1
    rw [e1, (bad_data hb hab hp).1] at h1
    exact h1.symm
  have e3 : he.choose.2.1 = a := Fin.ext (by rw [e2] at c2; omega)
  rw [e1, e2, e3]

lemma flip_spec (hD : Convex D) (hT : IsSemistandard T) (hl : ¬ Lat T) :
    IsSemistandard (flip T) ∧ ¬ Lat (flip T) ∧ flip (flip T) = T ∧
      alt (wt (flip T) + δ r) = -alt (wt T + δ r) := by
  obtain ⟨p, hb⟩ := exBad hl
  obtain ⟨a, b, hab, hp⟩ := hb.1
  have hne : a ≠ b := fun e => by rw [e] at hab; omega
  have hA := adm_after hD hab hb hp
  obtain ⟨h1, h2, h3, h4, h5⟩ := refl_spec hD hab hA hT (fun _ _ => rfl)
  have hf : flip T = refl a b (after p) T := flip_eq hb hab hp
  have hbU : Bad (refl a b (after p) T) p := bad_agree h2 hb
  have hpU : 0 < pre a b (refl a b (after p) T) Finset.univ p := by
    rw [pre_agree h2 le_rfl]; exact hp
  refine ⟨by rw [hf]; exact h1, ?_, ?_, ?_⟩
  · rw [hf]
    intro c
    exact absurd (c p a b hab) (not_le.2 hpU)
  · rw [hf, flip_eq hbU hab hpU]; exact h4
  · rw [hf]
    obtain ⟨c1, c2, c3, c4, c5⟩ := wt_refl (T := T) hne h2 h3 h5
    -- the letters read up to `p` have one more `b` than `a`
    have hpre : (cnt T (after p)ᶜ b : ℤ) - cnt T (after p)ᶜ a = 1 := by
      have : (after p)ᶜ = Finset.univ.filter fun y => rk y ≤ rk p := by
        ext y
        simp [mem_after]
      rw [← total_cnt, this]
      exact (bad_data hb hab hp).2.1
    have hδ : δ r a = δ r b + 1 := by
      unfold δ
      have := b.isLt
      omega
    have key : wt (refl a b (after p) T) + δ r = (wt T + δ r) ∘ Equiv.swap a b := by
      funext c
      simp only [Pi.add_apply, Function.comp]
      by_cases ea : c = a
      · rw [ea, Equiv.swap_apply_left, c3, c4, c1]
        omega
      by_cases eb : c = b
      · rw [eb, Equiv.swap_apply_right, c3, c4, c2]
        omega
      rw [Equiv.swap_apply_of_ne_of_ne ea eb, c3, c4, c5 c ea eb]
    rw [key]
    unfold alt
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.mulLeft (Equiv.swap a b)) _ _ fun σ => ?_
    simp only [Equiv.coe_mulLeft, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hne,
      Units.val_mul, Units.val_neg, Units.val_one, neg_mul, one_mul, neg_smul, neg_neg,
      Equiv.Perm.coe_mul]
    rfl

open Classical in
noncomputable def LatSet (D : Finset (ℕ × ℕ)) (r : ℕ) : Finset (D → Fin r) :=
  (SS D r).filter Lat

lemma stembridge (hD : Convex D) :
    alt (δ r) * schur D r = ∑ T ∈ LatSet D r, alt (wt T + δ r) := by
  classical
  rw [alt_mul_schur hD, ← Finset.sum_filter_add_sum_filter_not (SS D r) Lat]
  unfold LatSet
  have h : ∑ T ∈ (SS D r).filter (fun T => ¬ Lat T), alt (wt T + δ r) = 0 := by
    have hm : ∀ T ∈ (SS D r).filter (fun T => ¬ Lat T),
        flip T ∈ (SS D r).filter (fun T => ¬ Lat T) := by
      intro T hT
      rw [Finset.mem_filter, mem_SS] at hT ⊢
      obtain ⟨g1, g2, _⟩ := flip_spec hD hT.1 hT.2
      exact ⟨g1, g2⟩
    have hi : ∀ T ∈ (SS D r).filter (fun T => ¬ Lat T), flip (flip T) = T := by
      intro T hT
      rw [Finset.mem_filter, mem_SS] at hT
      exact (flip_spec hD hT.1 hT.2).2.2.1
    have hneg : ∑ T ∈ (SS D r).filter (fun T => ¬ Lat T), alt (wt T + δ r) =
        -∑ T ∈ (SS D r).filter (fun T => ¬ Lat T), alt (wt T + δ r) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_nbij' flip flip hm hm hi hi fun T hT => ?_
      rw [Finset.mem_filter, mem_SS] at hT
      rw [(flip_spec hD hT.1 hT.2).2.2.2, neg_neg]
    refine smul_right_injective (MvPolynomial (Fin r) ℤ) (two_ne_zero (α := ℕ)) ?_
    simp only [smul_zero]
    rw [two_nsmul]
    nth_rewrite 2 [hneg]
    rw [add_neg_cancel]
  rw [h, add_zero]

/- Straight shapes. -/

lemma mem_shape {η : Fin r → ℕ} {c : ℕ × ℕ} :
    c ∈ shape η ↔ ∃ h : c.1 < r, c.2 < η ⟨c.1, h⟩ := by
  unfold shape
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_range]
  constructor
  · rintro ⟨i, j, hj, rfl⟩
    exact ⟨i.isLt, hj⟩
  · rintro ⟨h, h'⟩
    exact ⟨⟨c.1, h⟩, c.2, h', rfl⟩

lemma shape_convex {η : Fin r → ℕ} (hη : Antitone η) : Convex (shape η) := by
  intro x _ z hz y _ _ h1 h2
  obtain ⟨hz1, hz2⟩ := mem_shape.1 hz
  have hy : y.1 < r := by omega
  refine mem_shape.2 ⟨hy, ?_⟩
  have : η ⟨z.1, hz1⟩ ≤ η ⟨y.1, hy⟩ := hη (Fin.mk_le_mk.2 h1)
  omega

lemma cnt_row {η : Fin r → ℕ} (c : Fin r) :
    (Finset.univ.filter fun x : shape η => x.1.1 = c.val).card = η c := by
  have : ((Finset.univ.filter fun x : shape η => x.1.1 = c.val).image fun x => x.1.2) =
      Finset.range (η c) := by
    ext j
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨hlt, h'⟩ := mem_shape.1 x.2
      have e : (⟨x.1.1, hlt⟩ : Fin r) = c := Fin.ext hx
      rwa [e] at h'
    · intro hj
      exact ⟨⟨(c.val, j), mem_shape.2 ⟨c.isLt, hj⟩⟩, rfl, rfl⟩
  rw [← Finset.card_range (η c), ← this, Finset.card_image_of_injOn]
  intro x hx y hy e
  rw [Finset.mem_coe, Finset.mem_filter] at hx hy
  exact Subtype.ext (Prod.ext (hx.2.trans hy.2.symm) e)

/-- The tableau of shape `η` whose `i`-th row consists of the letter `i`. -/
def highest (η : Fin r → ℕ) : shape η → Fin r := fun x => ⟨x.1.1, (mem_shape.1 x.2).1⟩

lemma highest_ss (η : Fin r → ℕ) : IsSemistandard (highest η) := by
  refine ⟨fun x y h _ => ?_, fun x y _ h => ?_⟩
  · exact Fin.mk_le_mk.2 h.le
  · exact Fin.mk_lt_mk.2 h

lemma highest_wt (η : Fin r → ℕ) : wt (highest η) = η := by
  funext c
  unfold wt cnt
  rw [← cnt_row (η := η) c]
  congr 1
  exact Finset.filter_congr fun x _ => by
    unfold highest
    rw [Fin.ext_iff]

lemma highest_lat {η : Fin r → ℕ} (hη : Antitone η) : Lat (highest η) := by
  intro p a b hab
  unfold pre χ
  rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole, sub_nonpos, Nat.cast_le]
  refine Finset.card_le_card_of_injOn
    (fun z => if hz : (a.val, z.1.2) ∈ shape η then ⟨_, hz⟩ else z) ?_ ?_
  · have key : ∀ z : shape η, highest η z = b → (a.val, z.1.2) ∈ shape η := by
      intro z hz
      have hz1 : z.1.1 = b.val := congrArg Fin.val hz
      obtain ⟨h, h'⟩ := mem_shape.1 z.2
      have e : (⟨z.1.1, h⟩ : Fin r) = b := Fin.ext hz1
      rw [e] at h'
      have : η b ≤ η a := hη (Fin.le_def.2 (by omega))
      exact mem_shape.2 ⟨a.isLt, lt_of_lt_of_le h' this⟩
    intro z hz
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hz
    have hm := key z hz.2
    have hz1 : z.1.1 = b.val := congrArg Fin.val hz.2
    have hzp := rk_le.1 hz.1.2
    unfold ReadLE at hzp
    simp only [Finset.mem_coe, dif_pos hm, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, Fin.ext rfl⟩
    rw [rk_le]
    unfold ReadLE
    simp only
    omega
  · have key : ∀ z : shape η, highest η z = b → (a.val, z.1.2) ∈ shape η := by
      intro z hz
      have hz1 : z.1.1 = b.val := congrArg Fin.val hz
      obtain ⟨h, h'⟩ := mem_shape.1 z.2
      have e : (⟨z.1.1, h⟩ : Fin r) = b := Fin.ext hz1
      rw [e] at h'
      have : η b ≤ η a := hη (Fin.le_def.2 (by omega))
      exact mem_shape.2 ⟨a.isLt, lt_of_lt_of_le h' this⟩
    intro x hx y hy e
    rw [Finset.mem_coe, Finset.mem_filter] at hx hy
    have hx1 : x.1.1 = b.val := congrArg Fin.val hx.2
    have hy1 : y.1.1 = b.val := congrArg Fin.val hy.2
    simp only [dif_pos (key x hx.2), dif_pos (key y hy.2)] at e
    have := congrArg (fun t : shape η => t.1.2) e
    exact Subtype.ext (Prod.ext (hx1.trans hy1.symm) this)

/-- A lattice tableau of straight shape has the letter `i` everywhere in row `i`. -/
lemma lat_unique {η : Fin r → ℕ} (hη : Antitone η) {T : shape η → Fin r}
    (hT : IsSemistandard T) (hl : Lat T) : T = highest η := by
  have main : ∀ n : ℕ, ∀ x : shape η, x.1.1 = n → (T x).val = n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hx
      have low : n ≤ (T x).val := by
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · omega
        obtain ⟨h1, h2⟩ := mem_shape.1 x.2
        have h3 : n - 1 < r := by omega
        have h4 : η ⟨x.1.1, h1⟩ ≤ η ⟨n - 1, h3⟩ := hη (Fin.mk_le_mk.2 (by omega))
        let u : shape η := ⟨(n - 1, x.1.2), mem_shape.2 ⟨h3, lt_of_lt_of_le h2 h4⟩⟩
        have hu : (T u).val = n - 1 := ih (n - 1) (by omega) u rfl
        have := hT.2 u x rfl (show n - 1 < x.1.1 by omega)
        rw [Fin.lt_def] at this
        omega
      obtain ⟨w, hw, hwmax⟩ := Finset.exists_max_image
        (Finset.univ.filter fun w : shape η => w.1.1 = n) (fun w => w.1.2)
        ⟨x, by simpa using hx⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw hwmax
      have hxw : T x ≤ T w := by
        rcases lt_or_eq_of_le (hwmax x hx) with c | c
        · exact hT.1 x w (hx.trans hw.symm) c
        · exact le_of_eq (congrArg T (Subtype.ext (Prod.ext (hx.trans hw.symm) c)))
      have hwn : (T w).val ≤ n := by
        by_contra c
        have hb := (T w).isLt
        have hab : (T w).val = (⟨(T w).val - 1, by omega⟩ : Fin r).val + 1 := by
          simp only
          omega
        have h1 := hl w ⟨(T w).val - 1, by omega⟩ (T w) hab
        have h2 : pre ⟨(T w).val - 1, by omega⟩ (T w) T Finset.univ w =
            ∑ z ∈ ({w} : Finset (shape η)), χ ⟨(T w).val - 1, by omega⟩ (T w) T z := by
          unfold pre
          symm
          refine Finset.sum_subset ?_ ?_
          · intro z hz
            rw [Finset.mem_singleton] at hz
            rw [hz]
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl⟩
          · intro z hz hzw
            have hz' := rk_le.1 (Finset.mem_filter.1 hz).2
            rw [Finset.mem_singleton] at hzw
            unfold ReadLE at hz'
            have hzn : z.1.1 < n := by
              rcases hz' with d | ⟨d, d'⟩
              · omega
              · have : z.1.2 ≤ w.1.2 := hwmax z (d.trans hw)
                exact absurd (Subtype.ext (Prod.ext d (le_antisymm this d'))) hzw
            have hzT : (T z).val = z.1.1 := ih _ hzn z rfl
            unfold χ
            rw [if_neg (fun e => by have := congrArg Fin.val e; omega),
              if_neg (fun e => by have := congrArg Fin.val e; simp only at this; omega),
              sub_self]
        rw [h2, Finset.sum_singleton] at h1
        unfold χ at h1
        rw [if_pos rfl, if_neg (fun e => by
          have := congrArg Fin.val e; simp only at this; omega)] at h1
        omega
      rw [Fin.le_def] at hxw
      omega
  funext x
  exact Fin.ext (main x.1.1 x rfl)

lemma latSet_shape {η : Fin r → ℕ} (hη : Antitone η) :
    LatSet (shape η) r = {highest η} := by
  ext T
  unfold LatSet
  rw [Finset.mem_filter, mem_SS, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    exact lat_unique hη h1 h2
  · rintro rfl
    exact ⟨highest_ss η, highest_lat hη⟩

lemma bialternant {η : Fin r → ℕ} (hη : Antitone η) :
    alt (δ r) * schur (shape η) r = alt (η + δ r) := by
  rw [stembridge (shape_convex hη), latSet_shape hη, Finset.sum_singleton, highest_wt]

lemma alt_delta_ne : alt (δ r) ≠ 0 := by
  intro h
  have h1 : MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm (δ r)) (alt (δ r)) = 1 := by
    unfold alt
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single 1]
    · rw [MvPolynomial.coeff_smul]
      unfold mon
      simp
    · intro σ _ hσ
      rw [MvPolynomial.coeff_smul]
      unfold mon
      rw [MvPolynomial.coeff_monomial, if_neg, smul_zero]
      intro e
      apply hσ
      have e' := Finsupp.equivFunOnFinite.symm.injective e
      refine Equiv.ext fun i => ?_
      have := congrFun e' i
      unfold δ at this
      simp only [Function.comp] at this
      have h1 := i.isLt
      have h2 := (σ i).isLt
      exact Fin.ext (by simp only [Equiv.Perm.one_apply]; omega)
    · simp
  rw [h] at h1
  simp at h1

lemma lat_antitone {T : D → Fin r} (hl : Lat T) : Antitone (wt T) := by
  cases r with
  | zero => exact fun x => x.elim0
  | succ n =>
      refine Fin.antitone_iff_succ_le.2 fun i => ?_
      have hab : i.succ.val = i.castSucc.val + 1 := by simp
      have : total i.castSucc i.succ T Finset.univ ≤ 0 := by
        by_cases h : (Finset.univ : Finset D).Nonempty
        · obtain ⟨m, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset D) rk h
          have e : total i.castSucc i.succ T Finset.univ =
              pre i.castSucc i.succ T Finset.univ m := by
            unfold total pre
            rw [Finset.filter_true_of_mem hmax]
          rw [e]
          exact hl m _ _ hab
        · rw [Finset.not_nonempty_iff_eq_empty] at h
          unfold total
          rw [h, Finset.sum_empty]
      rw [total_cnt] at this
      unfold wt
      omega

lemma schur_expand (hD : Convex D) :
    schur D r = ∑ T ∈ LatSet D r, schur (shape (wt T)) r := by
  refine mul_left_cancel₀ (alt_delta_ne (r := r)) ?_
  rw [stembridge hD, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  unfold LatSet at hT
  rw [Finset.mem_filter] at hT
  rw [bialternant (lat_antitone hT.2)]

open Classical in
lemma coeff_schur (E : Finset (ℕ × ℕ)) (μ : Fin r → ℕ) :
    MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm μ) (schur E r) =
      ((SStd E μ).card : ℤ) := by
  unfold schur
  rw [MvPolynomial.coeff_sum]
  unfold mon
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_boole]
  congr 2
  ext T
  unfold SS SStd
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine and_congr_right fun _ => ?_
  rw [Finsupp.equivFunOnFinite.symm.injective.eq_iff, funext_iff]
  refine forall_congr' fun c => ?_
  unfold wt cnt
  exact Iff.rfl

open Classical in
lemma latt_eq (E : Finset (ℕ × ℕ)) (η : Fin r → ℕ) :
    Latt E η = (LatSet E r).filter fun T => wt T = η := by
  ext T
  unfold Latt LatSet SS SStd
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hw : (∀ c, (Finset.univ.filter fun x => T x = c).card = η c) ↔ wt T = η := by
    rw [funext_iff]
    exact Iff.rfl
  have hlat : (∀ p : E, ∀ a b : Fin r, b.val = a.val + 1 →
      (Finset.univ.filter fun x : E => ReadLE x.1 p.1 ∧ T x = b).card ≤
        (Finset.univ.filter fun x : E => ReadLE x.1 p.1 ∧ T x = a).card) ↔ Lat T := by
    refine forall_congr' fun p => forall_congr' fun a => forall_congr' fun b =>
      forall_congr' fun _ => ?_
    have e : ∀ c : Fin r, (Finset.univ.filter fun x : E => ReadLE x.1 p.1 ∧ T x = c) =
        (Finset.univ.filter fun x : E => rk x ≤ rk p).filter fun x => T x = c := by
      intro c
      rw [Finset.filter_filter]
      exact Finset.filter_congr fun x _ => by rw [rk_le]
    unfold pre χ
    rw [e, e, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole, sub_nonpos,
      Nat.cast_le]
  rw [hw, hlat]
  tauto

end LR222439

open LR222439 in
theorem OMA.solution : type_of% @OMA.S_mo_222439.main := by
  intro r lam ν hle μ
  classical
  have hD : Convex (ν.cells \ lam.cells) := by
    intro x hx z hz y h1 h2 h3 h4
    rw [Finset.mem_sdiff] at hx hz ⊢
    refine ⟨ν.isLowerSet (show y ≤ z from ⟨h3, h4⟩) hz.1, fun hy => hx.2 ?_⟩
    exact lam.isLowerSet (show x ≤ y from ⟨h1, h2⟩) hy
  have key := congrArg (MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm μ))
    (schur_expand (r := r) hD)
  rw [coeff_schur, MvPolynomial.coeff_sum] at key
  simp only [coeff_schur] at key
  have hmaps : ∀ T ∈ LatSet (ν.cells \ lam.cells) r, wt T ∈ Fintype.piFinset
      (fun _ : Fin r => Finset.range ((ν.cells \ lam.cells).card + 1)) := by
    intro T _
    rw [Fintype.mem_piFinset]
    intro c
    rw [Finset.mem_range]
    have : wt T c ≤ (ν.cells \ lam.cells).card := by
      unfold wt cnt
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_univ, Fintype.card_coe]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps] at key
  have h : ∀ η : Fin r → ℕ,
      ∑ T ∈ (LatSet (ν.cells \ lam.cells) r).filter (fun T => wt T = η),
        ((SStd (shape (wt T)) μ).card : ℤ) =
      ((Latt (ν.cells \ lam.cells) η).card : ℤ) * ((SStd (shape η) μ).card : ℤ) := by
    intro η
    rw [latt_eq, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [(Finset.mem_filter.1 hT).2]
  simp only [h] at key
  exact_mod_cast key
