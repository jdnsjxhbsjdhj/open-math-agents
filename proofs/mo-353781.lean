import OMAStatements.S_mo_353781

open OMA.S_mo_353781

namespace OMA.P353781

variable {A : Type} {E : A → A → Prop}

theorem coin (φ : Fm) : ∀ (v w : ℕ → A), (∀ i ∈ φ.fv, v i = w i) → (φ.sat E v ↔ φ.sat E w) := by
  induction φ with
  | eq i j => intro v w h; simp only [Fm.sat]; rw [h i (by simp [Fm.fv]), h j (by simp [Fm.fv])]
  | mem i j => intro v w h; simp only [Fm.sat]; rw [h i (by simp [Fm.fv]), h j (by simp [Fm.fv])]
  | neg a iha => intro v w h; simp only [Fm.sat]; rw [iha v w h]
  | and a b iha ihb =>
    intro v w h
    simp only [Fm.sat]
    rw [iha v w (fun i hi => h i (by simp [Fm.fv, hi])), ihb v w (fun i hi => h i (by simp [Fm.fv, hi]))]
  | ex k a iha =>
    intro v w h
    simp only [Fm.sat]
    refine exists_congr fun x => iha _ _ fun i hi => ?_
    by_cases hik : i = k
    · subst hik; simp
    · rw [Function.update_of_ne hik, Function.update_of_ne hik]
      exact h i (by simp [Fm.fv, hi, hik])

theorem closed_iff {φ : Fm} (h : φ.fv = ∅) (v : ℕ → A) : Models A E φ ↔ φ.sat E v :=
  ⟨fun H => H v, fun H w => (coin φ w v (by simp [h])).2 H⟩

/-! ### Renaming all variables -/

def ren (f : ℕ → ℕ) : Fm → Fm
  | .eq i j => .eq (f i) (f j)
  | .mem i j => .mem (f i) (f j)
  | .neg φ => .neg (ren f φ)
  | .and φ ψ => .and (ren f φ) (ren f ψ)
  | .ex i φ => .ex (f i) (ren f φ)

theorem ren_sat {f : ℕ → ℕ} (hf : Function.Injective f) (φ : Fm) :
    ∀ v : ℕ → A, (ren f φ).sat E v ↔ φ.sat E (v ∘ f) := by
  induction φ with
  | eq i j => intro v; rfl
  | mem i j => intro v; rfl
  | neg a iha => intro v; exact not_congr (iha v)
  | and a b iha ihb => intro v; exact and_congr (iha v) (ihb v)
  | ex k a iha =>
    intro v
    refine exists_congr fun x => (iha _).trans ?_
    rw [Function.update_comp_eq_of_injective _ hf]

theorem ren_d0 {f : ℕ → ℕ} (hf : Function.Injective f) {φ : Fm} (h : IsD0 φ) : IsD0 (ren f φ) := by
  induction h with
  | eq i j => exact .eq _ _
  | mem i j => exact .mem _ _
  | neg _ ih => exact .neg ih
  | and _ _ ih ih' => exact .and ih ih'
  | bex hij _ ih => exact .bex (hf.ne hij) ih

theorem ren_fv {f : ℕ → ℕ} (φ : Fm) : ∀ i ∈ (ren f φ).fv, ∃ j ∈ φ.fv, f j = i := by
  induction φ with
  | eq a b => intro i hi; simp only [ren, Fm.fv, Finset.mem_insert, Finset.mem_singleton] at hi ⊢; aesop
  | mem a b => intro i hi; simp only [ren, Fm.fv, Finset.mem_insert, Finset.mem_singleton] at hi ⊢; aesop
  | neg a iha => exact iha
  | and a b iha ihb =>
    intro i hi
    simp only [ren, Fm.fv, Finset.mem_union] at hi ⊢
    rcases hi with hi | hi
    · obtain ⟨j, h1, h2⟩ := iha i hi; exact ⟨j, .inl h1, h2⟩
    · obtain ⟨j, h1, h2⟩ := ihb i hi; exact ⟨j, .inr h1, h2⟩
  | ex k a iha =>
    intro i hi
    simp only [ren, Fm.fv, Finset.mem_erase] at hi ⊢
    obtain ⟨j, h1, h2⟩ := iha i hi.2
    exact ⟨j, ⟨fun e => hi.1 (by rw [← h2, e]), h1⟩, h2⟩

/-! ### Blocks of quantifiers -/

theorem exs_sat (l : List ℕ) (φ : Fm) : ∀ v : ℕ → A,
    (exs l φ).sat E v ↔ ∃ w : ℕ → A, (∀ i, i ∉ l → w i = v i) ∧ φ.sat E w := by
  induction l with
  | nil =>
    intro v
    constructor
    · intro h; exact ⟨v, fun _ _ => rfl, h⟩
    · rintro ⟨w, h1, h2⟩
      have : w = v := funext fun i => h1 i (by simp)
      rw [this] at h2; exact h2
  | cons k l ih =>
    intro v
    simp only [exs, Fm.sat]
    constructor
    · rintro ⟨a, ha⟩
      obtain ⟨w, h1, h2⟩ := (ih _).1 ha
      refine ⟨w, fun i hi => ?_, h2⟩
      simp only [List.mem_cons, not_or] at hi
      rw [h1 i hi.2, Function.update_of_ne hi.1]
    · rintro ⟨w, h1, h2⟩
      refine ⟨w k, (ih _).2 ⟨w, fun i hi => ?_, h2⟩⟩
      by_cases hik : i = k
      · subst hik; simp
      · rw [Function.update_of_ne hik]; exact h1 i (by simp [hik, hi])

theorem alls_sat (l : List ℕ) (φ : Fm) : ∀ v : ℕ → A,
    (alls l φ).sat E v ↔ ∀ w : ℕ → A, (∀ i, i ∉ l → w i = v i) → φ.sat E w := by
  induction l with
  | nil =>
    intro v
    constructor
    · intro h w hw
      have : w = v := funext fun i => hw i (by simp)
      rw [this]; exact h
    · intro h; exact h v fun _ _ => rfl
  | cons k l ih =>
    intro v
    simp only [alls, Fm.sat, not_exists, not_not]
    constructor
    · intro h w hw
      refine (ih _).1 (h (w k)) w fun i hi => ?_
      by_cases hik : i = k
      · subst hik; simp
      · rw [Function.update_of_ne hik]; exact hw i (by simp [hik, hi])
    · intro h a
      refine (ih _).2 fun w hw => h w fun i hi => ?_
      simp only [List.mem_cons, not_or] at hi
      rw [hw i hi.2, Function.update_of_ne hi.1]

theorem exs_fv (l : List ℕ) (φ : Fm) (i : ℕ) : i ∈ (exs l φ).fv ↔ i ∈ φ.fv ∧ i ∉ l := by
  induction l with
  | nil => simp [exs]
  | cons k l ih => simp only [exs, Fm.fv, Finset.mem_erase, ih, List.mem_cons]; tauto

theorem alls_fv (l : List ℕ) (φ : Fm) (i : ℕ) : i ∈ (alls l φ).fv ↔ i ∈ φ.fv ∧ i ∉ l := by
  induction l with
  | nil => simp [alls]
  | cons k l ih => simp only [alls, Fm.fv, Finset.mem_erase, ih, List.mem_cons]; tauto

/-! ### The implication of a Sigma_2 and a Pi_2 sentence is Pi_2 -/

def ev (i : ℕ) : ℕ := 2 * i
def od (i : ℕ) : ℕ := 2 * i + 1

theorem ev_inj : Function.Injective ev := fun a b h => by simp only [ev] at h; omega
theorem od_inj : Function.Injective od := fun a b h => by simp only [od] at h; omega

/-- Even variables from `a`, odd variables from `b`. -/
def mix (a b : ℕ → A) (i : ℕ) : A := if i % 2 = 0 then a i else b i

theorem mix_ev (a b : ℕ → A) : mix a b ∘ ev = a ∘ ev := by
  funext i; simp [mix, ev]

theorem mix_od (a b : ℕ → A) : mix a b ∘ od = b ∘ od := by
  funext i
  have : ¬ (2 * i + 1) % 2 = 0 := by omega
  simp [mix, od, this]

theorem mem_ev {l : List ℕ} {i : ℕ} (h : i ∈ l.map ev) : i % 2 = 0 := by
  obtain ⟨j, _, rfl⟩ := List.mem_map.1 h; simp [ev]

theorem mem_od {l : List ℕ} {i : ℕ} (h : i ∈ l.map od) : ¬ i % 2 = 0 := by
  obtain ⟨j, _, rfl⟩ := List.mem_map.1 h; simp only [od]; omega

theorem ren_exs (f : ℕ → ℕ) (l : List ℕ) (φ : Fm) : ren f (exs l φ) = exs (l.map f) (ren f φ) := by
  induction l with
  | nil => rfl
  | cons k l ih => simp [exs, ren, ih]

theorem ren_alls (f : ℕ → ℕ) (l : List ℕ) (φ : Fm) : ren f (alls l φ) = alls (l.map f) (ren f φ) := by
  induction l with
  | nil => rfl
  | cons k l ih => simp [alls, ren, ih]

theorem ren_models {f : ℕ → ℕ} (hf : Function.Injective f) {φ : Fm} (h : φ.fv = ∅) (v : ℕ → A) :
    Models A E φ ↔ (ren f φ).sat E v := by
  rw [ren_sat hf, closed_iff h (v ∘ f)]

theorem imp_pi2 {σ π : Fm} (hσ : IsSigma2 σ) (hπ : IsPi2 π) :
    ∃ χ : Fm, IsPi2 χ ∧ ∀ (A : Type) (E : A → A → Prop), Nonempty A →
      (Models A E χ ↔ (Models A E σ → Models A E π)) := by
  obtain ⟨cσ, xs, ys, δ, hδ, eσ⟩ := hσ
  obtain ⟨cπ, us, vs, ε, hε, eπ⟩ := hπ
  have cχ : (alls (xs.map ev ++ us.map od) (exs (ys.map ev ++ vs.map od)
      (.neg (.and (ren ev δ) (.neg (ren od ε)))))).fv = ∅ := by
    ext i
    simp only [alls_fv, exs_fv, Fm.fv, Finset.mem_union, List.mem_append, not_or, Finset.notMem_empty, iff_false]
    rintro ⟨⟨h | h, h1, h2⟩, h3, h4⟩
    · obtain ⟨j, hj, rfl⟩ := ren_fv _ i h
      have : j ∈ σ.fv := by
        rw [eσ, exs_fv, alls_fv]
        exact ⟨⟨hj, fun h => h1 (List.mem_map_of_mem h)⟩, fun h => h3 (List.mem_map_of_mem h)⟩
      rw [cσ] at this; simp at this
    · obtain ⟨j, hj, rfl⟩ := ren_fv _ i h
      have : j ∈ π.fv := by
        rw [eπ, alls_fv, exs_fv]
        exact ⟨⟨hj, fun h => h2 (List.mem_map_of_mem h)⟩, fun h => h4 (List.mem_map_of_mem h)⟩
      rw [cπ] at this; simp at this
  refine ⟨_, ⟨cχ, _, _, _, .neg (.and (ren_d0 ev_inj hδ) (.neg (ren_d0 od_inj hε))), rfl⟩, ?_⟩
  intro A E ⟨a₀⟩
  let v : ℕ → A := fun _ => a₀
  rw [closed_iff cχ v, ren_models ev_inj cσ v, ren_models od_inj cπ v, eσ, eπ, ren_exs, ren_alls, ren_alls, ren_exs]
  simp only [alls_sat, exs_sat, Fm.sat, not_and, not_not, ren_sat ev_inj, ren_sat od_inj, List.mem_append, not_or]
  constructor
  · rintro H ⟨a, ha, hδa⟩ b hb
    obtain ⟨w, hw, himp⟩ := H (mix a b) (by
      rintro i ⟨h1, h2⟩
      simp only [mix]; split_ifs
      · exact ha i h1
      · exact hb i h2)
    refine ⟨mix b w, ?_, ?_⟩
    · intro i hi
      simp only [mix]; split_ifs with h
      · rfl
      · rw [hw i ⟨fun h' => h (mem_ev h'), hi⟩]; simp [mix, h]
    · rw [mix_od]
      apply himp
      have := hδa (mix w a) (by
        intro i hi
        simp only [mix]; split_ifs with h
        · rw [hw i ⟨hi, fun h' => mem_od h' h⟩]; simp [mix, h]
        · rfl)
      rwa [mix_ev] at this
  · intro H w hw
    by_cases hc : ∀ a' : ℕ → A, (∀ i, i ∉ ys.map ev → a' i = mix w v i) → δ.sat E (a' ∘ ev)
    · obtain ⟨b, hb, hε⟩ := H ⟨mix w v, by
        intro i hi
        simp only [mix]; split_ifs with h
        · exact hw i ⟨hi, fun h' => mem_od h' h⟩
        · rfl, hc⟩ (mix v w) (by
        intro i hi
        simp only [mix]; split_ifs with h
        · rfl
        · exact hw i ⟨fun h' => h (mem_ev h'), hi⟩)
      refine ⟨mix w b, ?_, fun _ => by rwa [mix_od]⟩
      rintro i ⟨_, h2⟩
      simp only [mix]; split_ifs with h
      · rfl
      · rw [hb i h2]; simp [mix, h]
    · push Not at hc
      obtain ⟨a', ha', hn⟩ := hc
      refine ⟨mix a' w, ?_, fun h => absurd (by rwa [mix_ev] at h) hn⟩
      rintro i ⟨h1, _⟩
      simp only [mix]; split_ifs with h
      · rw [ha' i h1]; simp [mix, h]
      · rfl

theorem entails_insert {T : Set Fm} {σ π χ : Fm} (h : ∀ (A : Type) (E : A → A → Prop), Nonempty A →
      (Models A E χ ↔ (Models A E σ → Models A E π))) : Entails (insert σ T) π ↔ Entails T χ := by
  constructor
  · intro H A E hA hT
    refine (h A E hA).2 fun hσ => H A E hA ?_
    rintro τ (rfl | hτ)
    · exact hσ
    · exact hT τ hτ
  · intro H A E hA hT
    exact (h A E hA).1 (H A E hA fun τ hτ => hT τ (Set.mem_insert_of_mem _ hτ)) (hT σ (Set.mem_insert _ _))

/-- A false Pi_2 sentence. -/
theorem bot_pi2 : ∃ β : Fm, IsPi2 β ∧ ∀ (A : Type) (E : A → A → Prop), Nonempty A → ¬ Models A E β := by
  refine ⟨alls [0] (exs [] (.neg (.eq 0 0))), ⟨by decide, _, _, _, .neg (.eq 0 0), rfl⟩, ?_⟩
  intro A E ⟨a⟩ h
  have h1 := h fun _ => a
  rw [alls_sat] at h1
  exact h1 (fun _ => a) (fun _ _ => rfl) rfl

theorem consistent_iff (T : Set Fm) {β : Fm} (h : ∀ (A : Type) (E : A → A → Prop), Nonempty A → ¬ Models A E β) :
    Consistent T ↔ ¬ Entails T β := by
  constructor
  · rintro ⟨A, E, hA, hT⟩ H
    exact h A E hA (H A E hA hT)
  · intro H
    simp only [Entails, not_forall] at H
    obtain ⟨A, E, hA, hT, _⟩ := H
    exact ⟨A, E, hA, hT⟩

/-! ### Satisfaction in a set -/

/-- Relativization to the set in variable 0, the other variables being shifted. -/
def rel : Fm → Fm
  | .eq i j => .eq (i + 1) (j + 1)
  | .mem i j => .mem (i + 1) (j + 1)
  | .neg φ => .neg (rel φ)
  | .and φ ψ => .and (rel φ) (rel ψ)
  | .ex i φ => .ex (i + 1) (.and (.mem (i + 1) 0) (rel φ))

theorem rel_d0 (φ : Fm) : IsD0 (rel φ) := by
  induction φ with
  | eq i j => exact .eq _ _
  | mem i j => exact .mem _ _
  | neg _ ih => exact .neg ih
  | and _ _ ih ih' => exact .and ih ih'
  | ex i _ ih => exact .bex (Nat.succ_ne_zero i) ih

theorem rel_fv (φ : Fm) : ∀ i ∈ (rel φ).fv, i = 0 ∨ ∃ j ∈ φ.fv, j + 1 = i := by
  induction φ with
  | eq a b => intro i hi; simp only [rel, Fm.fv, Finset.mem_insert, Finset.mem_singleton] at hi ⊢; aesop
  | mem a b => intro i hi; simp only [rel, Fm.fv, Finset.mem_insert, Finset.mem_singleton] at hi ⊢; aesop
  | neg a iha => exact iha
  | and a b iha ihb =>
    intro i hi
    simp only [rel, Fm.fv, Finset.mem_union] at hi ⊢
    rcases hi with hi | hi
    · rcases iha i hi with h | ⟨j, h1, h2⟩
      · exact .inl h
      · exact .inr ⟨j, .inl h1, h2⟩
    · rcases ihb i hi with h | ⟨j, h1, h2⟩
      · exact .inl h
      · exact .inr ⟨j, .inr h1, h2⟩
  | ex k a iha =>
    intro i hi
    simp only [rel, Fm.fv, Finset.mem_erase, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
    rcases hi with ⟨h0, (h | h) | h⟩
    · exact absurd h h0
    · exact .inl h
    · rcases iha i h with h | ⟨j, h1, h2⟩
      · exact .inl h
      · exact .inr ⟨j, ⟨fun e => h0 (by rw [← h2, e]), h1⟩, h2⟩

theorem rel_sat (s : A) (φ : Fm) : ∀ (v : ℕ → A) (w : ℕ → {a : A // E a s}), v 0 = s → (∀ i, v (i + 1) = (w i).1) →
    ((rel φ).sat E v ↔ φ.sat (fun a b : {a : A // E a s} => E a.1 b.1) w) := by
  induction φ with
  | eq i j => intro v w _ h; simp only [rel, Fm.sat, h, Subtype.ext_iff]
  | mem i j => intro v w _ h; simp only [rel, Fm.sat, h]
  | neg a iha => intro v w h0 h; exact not_congr (iha v w h0 h)
  | and a b iha ihb => intro v w h0 h; exact and_congr (iha v w h0 h) (ihb v w h0 h)
  | ex k a iha =>
    intro v w h0 h
    have key : ∀ (x : A) (hx : E x s), (rel a).sat E (Function.update v (k + 1) x) ↔
        a.sat (fun a b : {a : A // E a s} => E a.1 b.1) (Function.update w k ⟨x, hx⟩) := by
      intro x hx
      refine iha _ _ (by rw [Function.update_of_ne (Nat.succ_ne_zero k).symm, h0]) fun i => ?_
      by_cases hik : i = k
      · subst hik; simp
      · rw [Function.update_of_ne (by omega), Function.update_of_ne hik, h]
    have e0 : ∀ x : A, Function.update v (k + 1) x 0 = s := fun x => by
      rw [Function.update_of_ne (Nat.succ_ne_zero k).symm, h0]
    simp only [rel, Fm.sat, Function.update_self, e0]
    constructor
    · rintro ⟨x, hx, h1⟩; exact ⟨⟨x, hx⟩, (key x hx).1 h1⟩
    · rintro ⟨⟨x, hx⟩, h1⟩; exact ⟨x, hx, (key x hx).2 h1⟩

theorem set_model (φ : Fm) (h : φ.fv = ∅) : ∃ σ : Fm, IsSigma2 σ ∧ SaysSetModel σ φ := by
  have hc : (exs [0] (alls [] (.and (.ex 1 (.and (.mem 1 0) (.eq 1 1))) (rel φ)))).fv = ∅ := by
    ext i
    simp only [exs_fv, alls_fv, Fm.fv, Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton,
      List.mem_singleton, Finset.notMem_empty, iff_false]
    rintro ⟨⟨h1 | h1, _⟩, h2⟩
    · omega
    · rcases rel_fv φ i h1 with h3 | ⟨j, h3, _⟩
      · exact h2 h3
      · rw [h] at h3; simp at h3
  refine ⟨_, ⟨hc, _, _, _, .and (.bex (by decide) (.eq 1 1)) (rel_d0 φ), rfl⟩, ?_⟩
  intro A E ⟨a₀⟩
  rw [closed_iff hc fun _ => a₀]
  simp only [exs, alls, Fm.sat, Function.update_self, and_true]
  refine exists_congr fun s => ?_
  have e : ∀ x : A, Function.update (Function.update (fun _ : ℕ => a₀) 0 s) 1 x 0 = s := by
    intro x; rw [Function.update_of_ne (by decide)]; simp
  simp only [e]
  refine and_congr_right ?_
  rintro ⟨b, hb⟩
  rw [closed_iff h (fun _ : ℕ => (⟨b, hb⟩ : {a : A // E a s})),
    ← rel_sat s φ (fun i => if i = 0 then s else b) (fun _ => ⟨b, hb⟩) (by simp) (by simp)]
  refine coin _ _ _ fun i hi => ?_
  rcases rel_fv φ i hi with h3 | ⟨j, h3, _⟩
  · subst h3; simp
  · rw [h] at h3; simp at h3

end OMA.P353781

open OMA.P353781 in
theorem OMA.solution : type_of% @OMA.S_mo_353781.main := by
  refine ⟨fun T S h σ hσ => ?_, set_model⟩
  have key : SamePi2 (insert σ T) (insert σ S) := by
    intro π hπ
    obtain ⟨χ, hχ, e⟩ := imp_pi2 hσ hπ
    rw [entails_insert e, entails_insert e]
    exact h χ hχ
  refine ⟨key, ?_⟩
  obtain ⟨β, hβ, hn⟩ := bot_pi2
  rw [consistent_iff _ hn, consistent_iff _ hn, key β hβ]
