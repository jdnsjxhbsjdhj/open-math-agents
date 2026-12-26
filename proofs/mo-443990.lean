import OMAStatements.S_mo_443990

open OMA.S_mo_443990 Function

namespace OMA.P443990

/-- Renaming of the variables of a term. -/
def rT (ρ : ℕ → ℕ) : Tm → Tm
  | .var i => .var (ρ i)
  | .zero => .zero
  | .one => .one
  | .add s t => .add (rT ρ s) (rT ρ t)
  | .mul s t => .mul (rT ρ s) (rT ρ t)

/-- Renaming of all variables of a formula, bound ones included. -/
def rF (ρ σ : ℕ → ℕ) : Fm → Fm
  | .eq a b => .eq (rT ρ a) (rT ρ b)
  | .lt a b => .lt (rT ρ a) (rT ρ b)
  | .mem a X => .mem (rT ρ a) (σ X)
  | .not φ => .not (rF ρ σ φ)
  | .and φ ψ => .and (rF ρ σ φ) (rF ρ σ ψ)
  | .imp φ ψ => .imp (rF ρ σ φ) (rF ρ σ ψ)
  | .allN i φ => .allN (ρ i) (rF ρ σ φ)
  | .exN i φ => .exN (ρ i) (rF ρ σ φ)
  | .allS i φ => .allS (σ i) (rF ρ σ φ)
  | .exS i φ => .exS (σ i) (rF ρ σ φ)

variable {M : Type} [CommSemiring M] [LinearOrder M]

theorem val_rT (ρ : ℕ → ℕ) (e : ℕ → M) (t : Tm) : (rT ρ t).val e = t.val (e ∘ ρ) := by
  induction t with
  | var i => rfl
  | zero => rfl
  | one => rfl
  | add s t hs ht => simp only [rT, Tm.val, hs, ht]
  | mul s t hs ht => simp only [rT, Tm.val, hs, ht]

theorem sat_rF (S : Set (Set M)) (ρ σ : ℕ → ℕ) (hρ : Injective ρ) (hσ : Injective σ) (φ : Fm) :
    ∀ (e : ℕ → M) (s : ℕ → Set M), Sat S (rF ρ σ φ) e s ↔ Sat S φ (e ∘ ρ) (s ∘ σ) := by
  induction φ with
  | eq a b => intro e s; simp only [rF, Sat, val_rT]
  | lt a b => intro e s; simp only [rF, Sat, val_rT]
  | mem a X => intro e s; simp only [rF, Sat, val_rT, comp_apply]
  | not φ h => intro e s; simp only [rF, Sat, h]
  | and φ ψ h h' => intro e s; simp only [rF, Sat, h, h']
  | imp φ ψ h h' => intro e s; simp only [rF, Sat, h, h']
  | allN i φ h => intro e s; simp only [rF, Sat, h, update_comp_eq_of_injective _ hρ]
  | exN i φ h => intro e s; simp only [rF, Sat, h, update_comp_eq_of_injective _ hρ]
  | allS i φ h => intro e s; simp only [rF, Sat, h, update_comp_eq_of_injective _ hσ]
  | exS i φ h => intro e s; simp only [rF, Sat, h, update_comp_eq_of_injective _ hσ]

/-- The term for the code of a pair. -/
def pT (a b : Tm) : Tm := .add (.mul (.add a b) (.add a b)) a

theorem val_pT (e : ℕ → M) (a b : Tm) : (pT a b).val e = pair (a.val e) (b.val e) := rfl

section model
variable [IsStrictOrderedRing M] {S : Set (Set M)}

theorem pair_lt (h : IsModel S) {a b c d : M} (hl : a + b < c + d) : pair a b < pair c d := by
  have h0 := h.1
  have h1 : a + b + 1 ≤ c + d := h.2.1 _ _ hl
  have h2 : pair a b < (a + b + 1) * (a + b + 1) := by
    have e : (a + b + 1) * (a + b + 1) = (a + b) * (a + b) + (a + (b + (a + b) + 1)) := by ring
    rw [e, pair]
    refine add_lt_add_right ?_ _
    refine lt_add_of_pos_right a ?_
    exact add_pos_of_nonneg_of_pos (h0 _) one_pos
  have h3 : (a + b + 1) * (a + b + 1) ≤ (c + d) * (c + d) := mul_le_mul h1 h1 (h0 _) (h0 _)
  exact (h2.trans_le h3).trans_le (le_add_of_nonneg_right (h0 c))

theorem pair_inj (h : IsModel S) {a b c d : M} (e : pair a b = pair c d) : a = c ∧ b = d := by
  rcases lt_trichotomy (a + b) (c + d) with hl | hl | hl
  · exact absurd e (pair_lt h hl).ne
  · have h1 : a = c := by
      unfold pair at e
      rw [hl] at e
      exact add_left_cancel e
    subst h1
    exact ⟨rfl, add_left_cancel hl⟩
  · exact absurd e (pair_lt h hl).ne'

/-- Comprehension for sets of pairs: number variable `1` is the first component, `2` the second one. -/
theorem pcomp (h : IsModel S) (ψ : Fm) (e : ℕ → M) (s : ℕ → Set M) (hs : ∀ i, s i ∈ S) :
    ∃ Y ∈ S, ∀ n m, pair n m ∈ Y ↔ Sat S ψ (update (update (update e 0 (pair n m)) 1 n) 2 m) s := by
  refine ⟨_, h.2.2.2 (.exN 1 (.exN 2 (.and (.eq (.var 0) (pT (.var 1) (.var 2))) ψ))) e s hs, fun n m => ?_⟩
  simp only [Set.mem_setOf_eq, Sat, val_pT, Tm.val]
  constructor
  · rintro ⟨a, b, h1, h2⟩
    simp only [update_self, ne_eq, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, zero_ne_one, not_false_eq_true,
      update_of_ne] at h1
    obtain ⟨rfl, rfl⟩ := pair_inj h h1
    exact h2
  · intro h2
    exact ⟨n, m, by simp, h2⟩

theorem least (h : IsModel S) (X : Set M) (hX : X ∈ S) (hne : ∃ m, m ∈ X) :
    ∃ m ∈ X, ∀ m' < m, m' ∉ X := by
  by_contra hcon
  push Not at hcon
  have hY := h.2.2.2 (.allN 1 (.imp (.lt (.var 1) (.var 0)) (.not (.mem (.var 1) 0)))) (fun _ => 0) (fun _ => X)
    (fun _ => hX)
  have hY' : {a : M | ∀ b < a, b ∉ X} ∈ S := by
    convert hY using 1
    ext a
    simp [Sat, Tm.val]
  have hall := h.2.2.1 _ hY' (fun b hb => absurd hb (not_lt.2 (h.1 b))) (by
    intro n hn b hb hbX
    rcases lt_trichotomy b n with hl | rfl | hl
    · exact hn b hl hbX
    · obtain ⟨m', h1, h2⟩ := hcon b hbX
      exact hn m' h1 h2
    · exact absurd hb (not_lt.2 (h.2.1 _ _ hl)))
  obtain ⟨m, hm⟩ := hne
  exact hall (m + 1) m (lt_add_of_pos_right m one_pos) hm

/-- Number variables `0, 1` are sent to `1, 2` and the parameters are moved out of the way. -/
def r1 : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | i + 2 => i + 4

/-- Number variables `0, 1` are sent to `1, 3` and the parameters are moved out of the way. -/
def r2 : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | i + 2 => i + 4

theorem r1_inj : Injective r1 := by
  intro a b h
  rcases a with _ | _ | a <;> rcases b with _ | _ | b <;> simp [r1] at h ⊢ <;> omega

theorem r2_inj : Injective r2 := by
  intro a b h
  rcases a with _ | _ | a <;> rcases b with _ | _ | b <;> simp [r2] at h ⊢ <;> omega

theorem number_choice (h : IsModel S) : NumberChoice S := by
  intro φ e s hs hφ
  let E : ℕ → M := fun i => e (i - 2)
  obtain ⟨F, hF, hFm⟩ := pcomp h (.and (rF r1 id φ) (.allN 3 (.imp (.lt (.var 3) (.var 2)) (.not (rF r2 id φ))))) E s hs
  have key : ∀ n m, pair n m ∈ F ↔ Sat S φ (update (update e 0 n) 1 m) s ∧
      ∀ m' < m, ¬ Sat S φ (update (update e 0 n) 1 m') s := by
    intro n m
    rw [hFm]
    simp only [Sat, sat_rF S _ _ r1_inj injective_id, sat_rF S _ _ r2_inj injective_id, comp_id, Tm.val]
    have e1 : (update (update (update E 0 (pair n m)) 1 n) 2 m) ∘ r1 = update (update e 0 n) 1 m := by
      funext i
      rcases i with _ | _ | i <;> simp [r1, E, update_apply]
    have e2 : ∀ m', (update (update (update (update E 0 (pair n m)) 1 n) 2 m) 3 m') ∘ r2 =
        update (update e 0 n) 1 m' := by
      intro m'
      funext i
      rcases i with _ | _ | i <;> simp [r2, E, update_apply]
    simp only [e1, e2]
    simp
  refine ⟨F, hF, fun n => ?_, fun n m hnm => ((key n m).1 hnm).1⟩
  have hX : {m | Sat S φ (update (update e 0 n) 1 m) s} ∈ S := by
    have := h.2.2.2 (rF (Equiv.swap 0 1) id φ) (update (e ∘ Equiv.swap 0 1) 1 n) s hs
    convert this using 1
    ext m
    simp only [Set.mem_setOf_eq, sat_rF S _ _ (Equiv.swap 0 1).injective injective_id, comp_id]
    have : update (update (e ∘ Equiv.swap 0 1) 1 n) 0 m ∘ Equiv.swap 0 1 = update (update e 0 n) 1 m := by
      funext i
      rcases i with _ | _ | i
      · simp
      · simp
      · have : Equiv.swap 0 1 (i + 2) = i + 2 := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
        simp [this, update_apply]
    rw [this]
  obtain ⟨m, h1, h2⟩ := least h _ hX (hφ n)
  refine ⟨m, (key n m).2 ⟨h1, h2⟩, fun m' hm' => ?_⟩
  obtain ⟨h3, h4⟩ := (key n m').1 hm'
  rcases lt_trichotomy m' m with hl | hl | hl
  · exact absurd h3 (h2 m' hl)
  · exact hl
  · exact absurd h1 (h4 m hl)

/-- Number variable `0` is fixed and the parameters are moved out of the way. -/
def r3 : ℕ → ℕ
  | 0 => 0
  | i + 1 => i + 3

/-- Set variable `0` is fixed and the parameters are moved by one. -/
def s3 : ℕ → ℕ
  | 0 => 0
  | i + 1 => i + 2

theorem r3_inj : Injective r3 := by
  intro a b h
  rcases a with _ | a <;> rcases b with _ | b <;> simp [r3] at h ⊢ <;> omega

theorem s3_inj : Injective s3 := by
  intro a b h
  rcases a with _ | a <;> rcases b with _ | b <;> simp [s3] at h ⊢ <;> omega

theorem sec_mem (h : IsModel S) (Y : Set M) (hY : Y ∈ S) (k : M) : sec Y k ∈ S := by
  have := h.2.2.2 (.mem (pT (.var 1) (.var 0)) 0) (fun _ => k) (fun _ => Y) (fun _ => hY)
  convert this using 1
  ext x
  simp [sec, Sat, val_pT, Tm.val]

theorem upd_mem {s : ℕ → Set M} (hs : ∀ i, s i ∈ S) {X : Set M} (hX : X ∈ S) (j i : ℕ) : update s j X i ∈ S := by
  by_cases hi : i = j
  · subst hi; simpa using hX
  · simpa [update_of_ne hi] using hs i

theorem choice_of_collection (h : IsModel S) (hc : SetCollection S) : SetChoice S := by
  intro φ e s hs hφ
  obtain ⟨Y, hY, hYk⟩ := hc φ e s hs hφ
  let E : ℕ → M := fun i => e (i - 2)
  let s' : ℕ → Set M := fun i => if i = 1 then Y else s (i - 1)
  have hs' : ∀ i, s' i ∈ S := by
    intro i
    by_cases hi : i = 1
    · simpa [s', hi] using hY
    · simpa [s', hi] using hs _
  let ψ : Fm := .exS 0 (.and (.allN 2 (.and (.imp (.mem (.var 2) 0) (.mem (pT (.var 1) (.var 2)) 1))
    (.imp (.mem (pT (.var 1) (.var 2)) 1) (.mem (.var 2) 0)))) (rF r3 s3 φ))
  have hψ : ∀ n k, Sat S ψ (update (update E 0 n) 1 k) s' ↔
      Sat S φ (update e 0 n) (update s 0 (sec Y k)) := by
    intro n k
    have e1 : (update (update E 0 n) 1 k) ∘ r3 = update e 0 n := by
      funext i
      rcases i with _ | i <;> simp [r3, E, update_apply]
    have e2 : ∀ X, (update s' 0 X) ∘ s3 = update s 0 X := by
      intro X
      funext i
      rcases i with _ | i <;> simp [s3, s', update_apply]
    simp only [ψ, Sat, sat_rF S _ _ r3_inj s3_inj, e1, e2, val_pT, Tm.val]
    have e3 : ∀ X : Set M, (∀ a : M, (update (update (update E 0 n) 1 k) 2 a 2 ∈ update s' 0 X 0 →
        pair (update (update (update E 0 n) 1 k) 2 a 1) (update (update (update E 0 n) 1 k) 2 a 2) ∈ update s' 0 X 1) ∧
        (pair (update (update (update E 0 n) 1 k) 2 a 1) (update (update (update E 0 n) 1 k) 2 a 2) ∈ update s' 0 X 1 →
        update (update (update E 0 n) 1 k) 2 a 2 ∈ update s' 0 X 0)) ↔ X = sec Y k := by
      intro X
      have : update s' 0 X 1 = Y := by simp [s', update_apply]
      simp only [this, update_self]
      have h12 : ∀ a : M, update (update (update E 0 n) 1 k) 2 a 1 = k := by intro a; simp [update_apply]
      simp only [h12]
      constructor
      · intro hh
        ext a
        exact ⟨(hh a).1, (hh a).2⟩
      · rintro rfl a
        exact ⟨id, id⟩
    simp only [e3]
    constructor
    · rintro ⟨X, -, rfl, hX⟩
      exact hX
    · intro hX
      exact ⟨_, sec_mem h Y hY k, rfl, hX⟩
  obtain ⟨F, hF, hF1, hF2⟩ := number_choice h ψ E s' hs' (fun n => by
    obtain ⟨k, hk⟩ := hYk n
    exact ⟨k, (hψ n k).2 hk⟩)
  obtain ⟨Z, hZ, hZm⟩ := pcomp h (.exN 3 (.and (.mem (pT (.var 1) (.var 3)) 0) (.mem (pT (.var 3) (.var 2)) 1)))
    (fun _ => 0) (fun i => if i = 0 then F else Y) (fun i => by by_cases hi : i = 0 <;> simp [hi, hF, hY])
  refine ⟨Z, hZ, fun n => ?_⟩
  obtain ⟨k, hk, hku⟩ := hF1 n
  have e : sec Z n = sec Y k := by
    ext x
    have := hZm n x
    simp only [Sat, val_pT, Tm.val] at this
    simp only [sec, Set.mem_setOf_eq, this]
    simp only [update_apply]
    norm_num
    constructor
    · rintro ⟨a, h1, h2⟩
      rwa [hku a h1] at h2
    · intro h2
      exact ⟨k, hk, h2⟩
  rw [e]
  exact (hψ n k).1 (hF2 n k hk)

/-- Number variables of the given formula go to `1` and to odd numbers from `3` on. -/
def a1 : ℕ → ℕ
  | 0 => 1
  | i + 1 => 2 * i + 3

/-- Set variables of the given formula: `0` is fixed, the others go to positive even numbers. -/
def b1 : ℕ → ℕ
  | 0 => 0
  | i + 1 => 2 * i + 2

/-- As `b1`, but `0` goes to `1`. -/
def b2 : ℕ → ℕ
  | 0 => 1
  | i + 1 => 2 * i + 2

/-- Number variables of the formula of the order go to even numbers from `4` on. -/
def a0 (i : ℕ) : ℕ := 2 * i + 4

/-- Set variables of the formula of the order: `0, 1` are fixed, the others go to odd numbers from `3` on. -/
def b0 : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | i + 2 => 2 * i + 3

theorem a1_inj : Injective a1 := by
  intro a b h
  rcases a with _ | a <;> rcases b with _ | b <;> simp [a1] at h ⊢ <;> omega
theorem b1_inj : Injective b1 := by
  intro a b h
  rcases a with _ | a <;> rcases b with _ | b <;> simp [b1] at h ⊢ <;> omega
theorem b2_inj : Injective b2 := by
  intro a b h
  rcases a with _ | a <;> rcases b with _ | b <;> simp [b2] at h ⊢ <;> omega
theorem a0_inj : Injective a0 := by
  intro a b h
  simp only [a0] at h
  omega
theorem b0_inj : Injective b0 := by
  intro a b h
  rcases a with _ | _ | a <;> rcases b with _ | _ | b <;> simp [b0] at h ⊢ <;> omega

theorem choice_of_wo (h : IsModel S) (hw : DefinablyWellOrdered S) : SetChoice S := by
  obtain ⟨ω, e₀, s₀, hs₀, hω⟩ := hw
  intro φ e s hs hφ
  let E : ℕ → M := fun j => if j % 2 = 1 then e ((j - 3) / 2 + 1) else e₀ ((j - 4) / 2)
  let s' : ℕ → Set M := fun j => if j % 2 = 1 then s₀ ((j - 3) / 2 + 2) else s ((j - 2) / 2 + 1)
  have hs' : ∀ i, s' i ∈ S := by
    intro i
    by_cases hi : i % 2 = 1
    · simpa [s', hi] using hs₀ _
    · simpa [s', hi] using hs _
  obtain ⟨Z, hZ, hZm⟩ := pcomp h (.exS 0 (.and (.mem (.var 2) 0) (.and (rF a1 b1 φ)
    (.allS 1 (.imp (rF a1 b2 φ) (rF a0 b0 ω)))))) E s' hs'
  refine ⟨Z, hZ, fun n => ?_⟩
  obtain ⟨X, ⟨hX, hX1, hX2⟩, hXu⟩ := hω φ (update e 0 n) s hs (hφ n)
  have e1 : sec Z n = X := by
    ext x
    have hm := hZm n x
    have c1 : (update (update (update E 0 (pair n x)) 1 n) 2 x) ∘ a1 = update e 0 n := by
      funext i
      rcases i with _ | i
      · simp [a1, update_apply]
      · have t1 : (2 * i + 3) % 2 = 1 := by omega
        simp [a1, update_apply, E, t1]
    have c2 : (update (update (update E 0 (pair n x)) 1 n) 2 x) ∘ a0 = e₀ := by
      funext i
      have t1 : ¬ (2 * i + 4) % 2 = 1 := by omega
      simp [a0, update_apply, E, t1]
    have c3 : ∀ X, (update s' 0 X) ∘ b1 = update s 0 X := by
      intro X
      funext i
      rcases i with _ | i
      · simp [b1]
      · have t1 : ¬ (2 * i + 2) % 2 = 1 := by omega
        simp [b1, update_apply, s', t1]
    have c4 : ∀ X X', (update (update s' 0 X) 1 X') ∘ b2 = update s 0 X' := by
      intro X X'
      funext i
      rcases i with _ | i
      · simp [b2]
      · have t1 : ¬ (2 * i + 2) % 2 = 1 := by omega
        have t2 : ¬ 2 * i + 2 = 1 := by omega
        simp [b2, update_apply, s', t1, t2]
    have c5 : ∀ X X', (update (update s' 0 X) 1 X') ∘ b0 = update (update s₀ 0 X) 1 X' := by
      intro X X'
      funext i
      rcases i with _ | _ | i
      · simp [b0]
      · simp [b0]
      · have t1 : (2 * i + 3) % 2 = 1 := by omega
        simp [b0, update_apply, s', t1]
    simp only [Sat, sat_rF S _ _ a1_inj b1_inj, sat_rF S _ _ a1_inj b2_inj, sat_rF S _ _ a0_inj b0_inj,
      c1, c2, c3, c4, c5, Tm.val, update_self] at hm
    rw [sec, Set.mem_setOf_eq, hm]
    constructor
    · rintro ⟨X', hX', h1, h2, h3⟩
      rwa [hXu X' ⟨hX', h2, h3⟩] at h1
    · intro hx
      exact ⟨X, hX, hx, hX1, hX2⟩
  rw [e1]
  exact hX1

end model

end OMA.P443990

open OMA.P443990 in
theorem OMA.solution : type_of% @OMA.S_mo_443990.main := by
  refine ⟨⟨fun a => Nat.zero_le a, fun a b h => h, fun X _ h0 h1 n => ?_, fun _ _ _ _ => Set.mem_univ _⟩, ?_⟩
  · induction n with
    | zero => exact h0
    | succ n ih => exact h1 n ih
  · intro M _ _ _ S hS
    refine ⟨number_choice hS, ⟨fun hc φ e s hs h => ?_, choice_of_collection hS⟩, choice_of_wo hS⟩
    obtain ⟨Y, hY, hY1⟩ := hc φ e s hs h
    exact ⟨Y, hY, fun n => ⟨n, hY1 n⟩⟩
