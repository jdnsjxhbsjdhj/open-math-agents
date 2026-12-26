import OMAStatements.S_mo_459155

open OMA.S_mo_459155

namespace OMA.P459155

open Function

/-! ### ultraproducts -/

section Ultra
variable {ι : Type} (U : Ultrafilter ι) (M : ι → Arith) (𝒮 : ∀ i, Set (Set (M i).C))

def sd : Setoid (∀ i, (M i).C) where
  r a b := ∀ᶠ i in (U : Filter ι), a i = b i
  iseqv := ⟨fun _ => Filter.Eventually.of_forall fun _ => rfl, fun h => h.mono fun _ h => h.symm,
    fun h h' => (h.and h').mono fun _ h => h.1.trans h.2⟩

def Q : Arith where
  C := Quotient (sd U M)
  zero := Quotient.mk _ fun i => (M i).zero
  succ := Quotient.map (fun a i => (M i).succ (a i)) fun _ _ h => Filter.Eventually.mono h fun i h => by
    show (M i).succ _ = (M i).succ _; rw [h]
  add := Quotient.map₂ (fun a b i => (M i).add (a i) (b i)) fun _ _ h _ _ h' =>
    (Filter.Eventually.and h h').mono fun i h => by
      show (M i).add _ _ = (M i).add _ _; rw [h.1, h.2]
  mul := Quotient.map₂ (fun a b i => (M i).mul (a i) (b i)) fun _ _ h _ _ h' =>
    (Filter.Eventually.and h h').mono fun i h => by
      show (M i).mul _ _ = (M i).mul _ _; rw [h.1, h.2]

def cl (a : ∀ i, (M i).C) : (Q U M).C := Quotient.mk (sd U M) a

theorem cl_eq {a b : ∀ i, (M i).C} : cl U M a = cl U M b ↔ ∀ᶠ i in (U : Filter ι), a i = b i :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- internal sets -/
def int (X : ∀ i, Set (M i).C) : Set (Q U M).C := {q | ∃ a, cl U M a = q ∧ ∀ᶠ i in (U : Filter ι), a i ∈ X i}

theorem mem_int {X : ∀ i, Set (M i).C} {a : ∀ i, (M i).C} :
    cl U M a ∈ int U M X ↔ ∀ᶠ i in (U : Filter ι), a i ∈ X i := by
  constructor
  · rintro ⟨b, hb, h⟩
    exact (((cl_eq U M).1 hb).and h).mono fun i h => h.1 ▸ h.2
  · exact fun h => ⟨a, rfl, h⟩

def ISet : Set (Set (Q U M).C) := {S | ∃ X : ∀ i, Set (M i).C, (∀ i, X i ∈ 𝒮 i) ∧ S = int U M X}

theorem val_cl (v : ℕ → ∀ i, (M i).C) (t : Tm) :
    t.val (Q U M) (fun n => cl U M (v n)) = cl U M fun i => t.val (M i) fun n => v n i := by
  induction t with
  | var i => rfl
  | zero => rfl
  | succ t ih => simp only [Tm.val, ih]; rfl
  | add t s ih ih' => simp only [Tm.val, ih, ih']; rfl
  | mul t s ih ih' => simp only [Tm.val, ih, ih']; rfl

theorem upd_cl (v : ℕ → ∀ i, (M i).C) (k : ℕ) (a : ∀ i, (M i).C) :
    update (fun n => cl U M (v n)) k (cl U M a) = fun n => cl U M (update v k a n) := by
  funext n
  by_cases h : n = k
  · subst h; rw [update_self, update_self]
  · rw [update_of_ne h, update_of_ne h]

theorem upd_int (X : ℕ → ∀ i, Set (M i).C) (k : ℕ) (a : ∀ i, Set (M i).C) :
    update (fun n => int U M (X n)) k (int U M a) = fun n => int U M (update X k a n) := by
  funext n
  by_cases h : n = k
  · subst h; rw [update_self, update_self]
  · rw [update_of_ne h, update_of_ne h]

theorem upd_pt {β : ι → Type} (v : ℕ → ∀ i, β i) (k : ℕ) (a : ∀ i, β i) (i : ι) :
    (fun n => update v k a n i) = update (fun n => v n i) k (a i) := by
  funext n
  by_cases h : n = k
  · subst h; rw [update_self, update_self]
  · rw [update_of_ne h, update_of_ne h]

theorem los (h𝒮 : ∀ i, (𝒮 i).Nonempty) (φ : Fm) : ∀ (v : ℕ → ∀ i, (M i).C) (X : ℕ → ∀ i, Set (M i).C),
    Sat (Q U M) (ISet U M 𝒮) φ (fun n => cl U M (v n)) (fun n => int U M (X n)) ↔
      ∀ᶠ i in (U : Filter ι), Sat (M i) (𝒮 i) φ (fun n => v n i) fun n => X n i := by
  induction φ with
  | eq t s => intro v X; simp only [Sat, val_cl]; exact cl_eq U M
  | mem t k => intro v X; simp only [Sat, val_cl]; exact mem_int U M
  | neg φ ih => intro v X; simp only [Sat, ih]; exact Ultrafilter.eventually_not.symm
  | and φ ψ ih ih' => intro v X; simp only [Sat, ih, ih']; exact Filter.eventually_and.symm
  | all k φ ih =>
    intro v X
    simp only [Sat]
    constructor
    · intro h
      by_contra hn
      rw [← Ultrafilter.eventually_not] at hn
      have hc : ∀ i, ∃ a, (¬ ∀ a, Sat (M i) (𝒮 i) φ (update (fun n => v n i) k a) fun n => X n i) →
          ¬ Sat (M i) (𝒮 i) φ (update (fun n => v n i) k a) fun n => X n i := by
        intro i
        by_cases hi : ∀ a, Sat (M i) (𝒮 i) φ (update (fun n => v n i) k a) fun n => X n i
        · exact ⟨(M i).zero, fun h => absurd hi h⟩
        · obtain ⟨a, ha⟩ := not_forall.1 hi
          exact ⟨a, fun _ => ha⟩
      choose a ha using hc
      have h1 := h (cl U M a)
      rw [upd_cl, ih] at h1
      obtain ⟨i, h2, h3⟩ := (h1.and hn).exists
      rw [upd_pt] at h2
      exact ha i h3 h2
    · intro h q
      obtain ⟨a, rfl⟩ : ∃ a, cl U M a = q := Quotient.exists_rep q
      rw [upd_cl, ih]
      refine h.mono fun i hi => ?_
      rw [upd_pt]
      exact hi (a i)
  | allSet k φ ih =>
    intro v X
    simp only [Sat]
    constructor
    · intro h
      by_contra hn
      rw [← Ultrafilter.eventually_not] at hn
      have hc : ∀ i, ∃ A, A ∈ 𝒮 i ∧
          ((¬ ∀ A ∈ 𝒮 i, Sat (M i) (𝒮 i) φ (fun n => v n i) (update (fun n => X n i) k A)) →
            ¬ Sat (M i) (𝒮 i) φ (fun n => v n i) (update (fun n => X n i) k A)) := by
        intro i
        by_cases hi : ∀ A ∈ 𝒮 i, Sat (M i) (𝒮 i) φ (fun n => v n i) (update (fun n => X n i) k A)
        · obtain ⟨A, hA⟩ := h𝒮 i
          exact ⟨A, hA, fun h => absurd hi h⟩
        · push Not at hi
          obtain ⟨A, hA, hA'⟩ := hi
          exact ⟨A, hA, fun _ => hA'⟩
      choose A hA hA' using hc
      have h1 := h (int U M A) ⟨A, hA, rfl⟩
      rw [upd_int, ih] at h1
      obtain ⟨i, h2, h3⟩ := (h1.and hn).exists
      rw [upd_pt] at h2
      exact hA' i h3 h2
    · rintro h _ ⟨A, hA, rfl⟩
      rw [upd_int, ih]
      refine h.mono fun i hi => ?_
      rw [upd_pt]
      exact hi (A i) (hA i)

theorem ultra_model {T Φ : Set Fm} {F : ι → Set Fm} (h : ∀ i, IsModel T (F i) (M i) (𝒮 i))
    (hF : ∀ φ ∈ Φ, ∀ᶠ i in (U : Filter ι), φ ∈ F i) : IsModel T Φ (Q U M) (ISet U M 𝒮) := by
  have hne := fun i => (h i).nonempty
  have env : ∀ (v : ℕ → (Q U M).C) (E : ℕ → Set (Q U M).C), (∀ n, E n ∈ ISet U M 𝒮) →
      ∃ (v' : ℕ → ∀ i, (M i).C) (X : ℕ → ∀ i, Set (M i).C), (∀ n i, X n i ∈ 𝒮 i) ∧
        v = (fun n => cl U M (v' n)) ∧ E = fun n => int U M (X n) := by
    intro v E hE
    choose X hX hX' using hE
    have hv : ∀ n, ∃ a, cl U M a = v n := fun n => Quotient.exists_rep (v n)
    choose v' hv' using hv
    exact ⟨v', X, hX, funext fun n => (hv' n).symm, funext hX'⟩
  refine ⟨?_, ?_, ?_⟩
  · choose A hA using hne
    exact ⟨_, A, hA, rfl⟩
  · intro φ hφ v E hE
    obtain ⟨v', X, hX, rfl, rfl⟩ := env v E hE
    rw [los U M 𝒮 hne]
    exact Filter.Eventually.of_forall fun i => (h i).ax φ hφ _ _ fun n => hX n i
  · intro φ hφ k v E hE
    obtain ⟨v', X, hX, rfl, rfl⟩ := env v E hE
    classical
    choose A hA using hne
    let Y : ∀ i, Set (M i).C := fun i =>
      if φ ∈ F i then {a | Sat (M i) (𝒮 i) φ (update (fun n => v' n i) k a) fun n => X n i} else A i
    refine ⟨Y, fun i => ?_, ?_⟩
    · show (if φ ∈ F i then _ else A i) ∈ 𝒮 i
      split_ifs with hi
      · exact (h i).comprehension φ hi k _ _ fun n => hX n i
      · exact hA i
    · ext q
      obtain ⟨a, rfl⟩ : ∃ a, cl U M a = q := Quotient.exists_rep q
      rw [mem_int]
      show Sat _ _ φ (update _ k (cl U M a)) _ ↔ _
      rw [upd_cl, los U M 𝒮 (fun i => (h i).nonempty)]
      refine Filter.eventually_congr ((hF φ hφ).mono fun i hi => ?_)
      show _ ↔ a i ∈ (if φ ∈ F i then _ else A i)
      rw [if_pos hi, upd_pt]
      rfl

end Ultra

theorem cmono {T Φ Ψ : Set Fm} (h : Φ ⊆ Ψ) : Consistent T Ψ → Consistent T Φ := by
  rintro ⟨M, 𝒮, hM⟩
  exact ⟨M, 𝒮, hM.nonempty, hM.ax, fun φ hφ => hM.comprehension φ (h hφ)⟩

theorem compact (T Φ : Set Fm) : Consistent T Φ ↔ ∀ F : Finset Fm, (F : Set Fm) ⊆ Φ → Consistent T F := by
  classical
  refine ⟨fun h F hF => cmono hF h, fun h => ?_⟩
  let ι := {F : Finset Fm // (F : Set Fm) ⊆ Φ}
  have h1 : ∀ F : ι, ∃ M 𝒮, IsModel T (F.1 : Set Fm) M 𝒮 := fun F => h F.1 F.2
  choose M 𝒮 hM using h1
  haveI : Nonempty ι := ⟨⟨∅, by simp⟩⟩
  haveI : IsDirectedOrder ι := ⟨fun A B => ⟨⟨A.1 ∪ B.1, by
    rw [Finset.coe_union]; exact Set.union_subset A.2 B.2⟩, Finset.subset_union_left, Finset.subset_union_right⟩⟩
  let U : Ultrafilter ι := Ultrafilter.of Filter.atTop
  refine ⟨_, _, ultra_model U M 𝒮 hM fun φ hφ => ?_⟩
  have h2 : ∀ᶠ F : ι in Filter.atTop, φ ∈ (F.1 : Set Fm) := by
    refine Filter.eventually_atTop.2 ⟨⟨{φ}, by simpa using hφ⟩, fun F hF => ?_⟩
    exact hF (Finset.mem_singleton_self φ)
  exact Ultrafilter.of_le _ h2

theorem localize (T : Set Fm) (h0 : Consistent T (level 0)) (h1 : ¬ Consistent T Set.univ) : ∃ n : ℕ,
      (∀ m, Consistent T (level m) ↔ m ≤ n) ∧
      ∃ F : Finset Fm, (∀ φ ∈ F, φ.setQuantifiers = n + 1) ∧
        ∀ M 𝒮, IsModel T (level n) M 𝒮 →
          ∃ φ ∈ F, ∃ i v E, (∀ m, E m ∈ 𝒮) ∧ {a | Sat M 𝒮 φ (Function.update v i a) E} ∉ 𝒮 := by
  classical
  have mono : ∀ {a b : ℕ}, a ≤ b → level a ⊆ level b := fun hab φ hφ => le_trans (show φ.setQuantifiers ≤ _ from hφ) hab
  have hex : ∃ n, ¬ Consistent T (level n) := by
    by_contra hn
    push Not at hn
    refine h1 ((compact T _).2 fun F _ => cmono (fun φ hφ => ?_) (hn (F.sup Fm.setQuantifiers)))
    exact Finset.le_sup (f := Fm.setQuantifiers) hφ
  have hs := Nat.find_spec hex
  have hm := fun m => Nat.find_min hex (m := m)
  obtain ⟨n, hn⟩ : ∃ n, Nat.find hex = n + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h => ?_
    rw [h] at hs
    exact hs h0
  rw [hn] at hs
  refine ⟨n, fun m => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · by_contra hlt
    exact hs (cmono (mono (by omega)) h)
  · exact not_not.1 (hm m (by omega))
  · rw [compact] at hs
    push Not at hs
    obtain ⟨F, hF, hF'⟩ := hs
    refine ⟨F.filter fun φ => φ.setQuantifiers = n + 1, fun φ h => (Finset.mem_filter.1 h).2, fun M 𝒮 hM => ?_⟩
    by_contra hc
    push Not at hc
    refine hF' ⟨M, 𝒮, hM.nonempty, hM.ax, fun φ hφ i v E hE => ?_⟩
    by_cases hq : φ.setQuantifiers = n + 1
    · exact hc φ (Finset.mem_filter.2 ⟨hφ, hq⟩) i v E hE
    · have h2 : φ.setQuantifiers ≤ n + 1 := hF hφ
      exact hM.comprehension φ (show φ.setQuantifiers ≤ n by omega) i v E hE

/-! ### definable sets -/

def Tm.ren (f : ℕ → ℕ) : Tm → Tm
  | .var i => .var (f i)
  | .zero => .zero
  | .succ t => .succ (Tm.ren f t)
  | .add t s => .add (Tm.ren f t) (Tm.ren f s)
  | .mul t s => .mul (Tm.ren f t) (Tm.ren f s)

def Fm.ren (f : ℕ → ℕ) : Fm → Fm
  | .eq t s => .eq (Tm.ren f t) (Tm.ren f s)
  | .mem t i => .mem (Tm.ren f t) i
  | .neg φ => .neg (Fm.ren f φ)
  | .and φ ψ => .and (Fm.ren f φ) (Fm.ren f ψ)
  | .all i φ => .all (f i) (Fm.ren f φ)
  | .allSet i φ => .allSet i (Fm.ren f φ)

variable {M : Arith}

theorem val_ren (f : ℕ → ℕ) (v : ℕ → M.C) (t : Tm) : (Tm.ren f t).val M v = t.val M (v ∘ f) := by
  induction t with
  | var i => rfl
  | zero => rfl
  | succ t ih => simp only [Tm.ren, Tm.val, ih]
  | add t s ih ih' => simp only [Tm.ren, Tm.val, ih, ih']
  | mul t s ih ih' => simp only [Tm.ren, Tm.val, ih, ih']

theorem sat_ren {f : ℕ → ℕ} (hf : Injective f) {𝒮 : Set (Set M.C)} (φ : Fm) : ∀ (v : ℕ → M.C) (E : ℕ → Set M.C),
    Sat M 𝒮 (Fm.ren f φ) v E ↔ Sat M 𝒮 φ (v ∘ f) E := by
  induction φ with
  | eq t s => intro v E; simp only [Fm.ren, Sat, val_ren]
  | mem t i => intro v E; simp only [Fm.ren, Sat, val_ren]
  | neg φ ih => intro v E; simp only [Fm.ren, Sat, ih]
  | and φ ψ ih ih' => intro v E; simp only [Fm.ren, Sat, ih, ih']
  | all i φ ih => intro v E; simp only [Fm.ren, Sat, ih, update_comp_eq_of_injective v hf]
  | allSet i φ ih => intro v E; simp only [Fm.ren, Sat, ih]

theorem fo_ren (f : ℕ → ℕ) (φ : Fm) : φ.FirstOrder → (Fm.ren f φ).FirstOrder := by
  induction φ with
  | eq t s => exact id
  | mem t i => exact id
  | neg φ ih => exact ih
  | and φ ψ ih ih' => exact fun h => ⟨ih h.1, ih' h.2⟩
  | all i φ ih => exact ih
  | allSet i φ ih => exact id

theorem fo_indep {𝒮 𝒮' : Set (Set M.C)} (φ : Fm) : φ.FirstOrder → ∀ (v : ℕ → M.C) (E E' : ℕ → Set M.C),
    (Sat M 𝒮 φ v E ↔ Sat M 𝒮' φ v E') := by
  induction φ with
  | eq t s => intro _ v E E'; exact Iff.rfl
  | mem t i => intro h; exact h.elim
  | neg φ ih => intro h v E E'; exact not_congr (ih h v E E')
  | and φ ψ ih ih' => intro h v E E'; exact and_congr (ih h.1 v E E') (ih' h.2 v E E')
  | all i φ ih => intro h v E E'; exact forall_congr' fun a => ih h _ E E'
  | allSet i φ ih => intro h; exact h.elim

theorem fo_level (φ : Fm) : φ.FirstOrder → φ.setQuantifiers = 0 := by
  induction φ with
  | eq t s => intro _; rfl
  | mem t i => intro _; rfl
  | neg φ ih => exact ih
  | and φ ψ ih ih' => intro h; simp only [Fm.setQuantifiers, ih h.1, ih' h.2]
  | all i φ ih => exact ih
  | allSet i φ ih => intro h; exact h.elim

/-- merge two assignments: even places from `v`, odd places from `w` -/
def mg {α : Type} (v w : ℕ → α) (n : ℕ) : α := if n % 2 = 0 then v (n / 2) else w (n / 2)

theorem mg_even {α : Type} (v w : ℕ → α) : mg v w ∘ (fun n => 2 * n) = v := by
  funext n
  show (if 2 * n % 2 = 0 then v (2 * n / 2) else w (2 * n / 2)) = v n
  rw [if_pos (by omega)]
  congr 1; omega

theorem mg_odd {α : Type} (v w : ℕ → α) : mg v w ∘ (fun n => 2 * n + 1) = w := by
  funext n
  show (if (2 * n + 1) % 2 = 0 then v ((2 * n + 1) / 2) else w ((2 * n + 1) / 2)) = w n
  rw [if_neg (by omega)]
  congr 1; omega

theorem mg_ext {α : Type} {f : ℕ → α} {v w : ℕ → α} (h : ∀ n, f (2 * n) = v n) (h' : ∀ n, f (2 * n + 1) = w n) :
    f = mg v w := by
  funext n
  unfold mg
  split_ifs with hn
  · rw [← h]; congr 1; omega
  · rw [← h']; congr 1; omega

theorem mg_upd_even {α : Type} (v w : ℕ → α) (i : ℕ) (a : α) :
    update (mg v w) (2 * i) a = mg (update v i a) w := by
  refine mg_ext (fun n => ?_) fun n => ?_
  · by_cases h : n = i
    · subst h; rw [update_self, update_self]
    · rw [update_of_ne h, update_of_ne (by omega)]; exact congrFun (mg_even v w) n
  · rw [update_of_ne (by omega)]; exact congrFun (mg_odd v w) n

theorem mg_upd_odd {α : Type} (v w : ℕ → α) (i : ℕ) (a : α) :
    update (mg v w) (2 * i + 1) a = mg v (update w i a) := by
  refine mg_ext (fun n => ?_) fun n => ?_
  · rw [update_of_ne (by omega)]; exact congrFun (mg_even v w) n
  · by_cases h : n = i
    · subst h; rw [update_self, update_self]
    · rw [update_of_ne h, update_of_ne (by omega)]; exact congrFun (mg_odd v w) n

def f1 (n : ℕ) : ℕ := if n % 2 = 0 then n else 4 * (n / 2) + 1
def f2 (n : ℕ) : ℕ := if n % 2 = 0 then n else 4 * (n / 2) + 3

theorem f1_inj : Injective f1 := by
  intro a b h
  unfold f1 at h
  split_ifs at h <;> omega

theorem f2_inj : Injective f2 := by
  intro a b h
  unfold f2 at h
  split_ifs at h <;> omega

theorem mg_f1 {α : Type} (v w w' : ℕ → α) : mg v (mg w w') ∘ f1 = mg v w := by
  refine mg_ext (fun n => ?_) fun n => ?_
  · show mg v (mg w w') (f1 (2 * n)) = _
    rw [show f1 (2 * n) = 2 * n by unfold f1; rw [if_pos (by omega)]]
    exact congrFun (mg_even v _) n
  · show mg v (mg w w') (f1 (2 * n + 1)) = _
    rw [show f1 (2 * n + 1) = 2 * (2 * n) + 1 by unfold f1; rw [if_neg (by omega)]; omega]
    exact (congrFun (mg_odd v _) (2 * n)).trans (congrFun (mg_even w w') n)

theorem mg_f2 {α : Type} (v w w' : ℕ → α) : mg v (mg w w') ∘ f2 = mg v w' := by
  refine mg_ext (fun n => ?_) fun n => ?_
  · show mg v (mg w w') (f2 (2 * n)) = _
    rw [show f2 (2 * n) = 2 * n by unfold f2; rw [if_pos (by omega)]]
    exact congrFun (mg_even v _) n
  · show mg v (mg w w') (f2 (2 * n + 1)) = _
    rw [show f2 (2 * n + 1) = 2 * (2 * n + 1) + 1 by unfold f2; rw [if_neg (by omega)]; omega]
    exact (congrFun (mg_odd v _) (2 * n + 1)).trans (congrFun (mg_odd w w') n)

/-- a formula without set quantifiers whose set parameters are definable is equivalent to a first order one -/
theorem eliminate (φ : Fm) : φ.setQuantifiers = 0 → ∀ E : ℕ → Set M.C, (∀ n, Definable M (E n)) →
    ∃ ψ : Fm, ψ.FirstOrder ∧ ∃ w : ℕ → M.C, ∀ v,
      Sat M {X | Definable M X} φ v E ↔ Sat M ∅ ψ (mg v w) fun _ => ∅ := by
  have i2 : Injective fun n : ℕ => 2 * n := fun a b h => by simpa using h
  have i3 : Injective fun n : ℕ => 2 * n + 1 := fun a b h => by simpa using h
  induction φ with
  | eq t s =>
    intro _ E _
    refine ⟨Fm.ren (fun n => 2 * n) (.eq t s), trivial, fun _ => M.zero, fun v => ?_⟩
    rw [sat_ren i2, mg_even]
    exact Iff.rfl
  | mem t k =>
    intro _ E hE
    obtain ⟨χ, hχ, i, w, hw⟩ := hE k
    refine ⟨.all (2 * i + 1) (.imp (.eq (.var (2 * i + 1)) (Tm.ren (fun n => 2 * n) t)) (Fm.ren (fun n => 2 * n + 1) χ)),
      ⟨trivial, fo_ren _ χ hχ⟩, w, fun v => ?_⟩
    have h1 : ∀ a, Sat M ∅ (.imp (.eq (.var (2 * i + 1)) (Tm.ren (fun n => 2 * n) t)) (Fm.ren (fun n => 2 * n + 1) χ))
        (update (mg v w) (2 * i + 1) a) (fun _ => ∅) ↔ (a = t.val M v → a ∈ E k) := by
      intro a
      simp only [Fm.imp, Sat, sat_ren i3, val_ren, mg_upd_odd, mg_even, mg_odd]
      have e : Tm.val M (mg v (update w i a)) (.var (2 * i + 1)) = a := by
        show mg v (update w i a) (2 * i + 1) = a
        exact (congrFun (mg_odd v (update w i a)) i).trans (update_self i a w)
      rw [e, hw, not_and, not_not]
      rfl
    show t.val M v ∈ E k ↔ ∀ a, _
    simp only [h1, forall_eq]
  | neg φ ih =>
    intro h E hE
    obtain ⟨ψ, hψ, w, hw⟩ := ih h E hE
    exact ⟨.neg ψ, hψ, w, fun v => not_congr (hw v)⟩
  | and φ φ' ih ih' =>
    intro h E hE
    simp only [Fm.setQuantifiers, Nat.add_eq_zero_iff] at h
    obtain ⟨ψ, hψ, w, hw⟩ := ih h.1 E hE
    obtain ⟨ψ', hψ', w', hw'⟩ := ih' h.2 E hE
    refine ⟨.and (Fm.ren f1 ψ) (Fm.ren f2 ψ'), ⟨fo_ren _ _ hψ, fo_ren _ _ hψ'⟩, mg w w', fun v => ?_⟩
    refine and_congr ?_ ?_
    · rw [sat_ren f1_inj, mg_f1]; exact hw v
    · rw [sat_ren f2_inj, mg_f2]; exact hw' v
  | all i φ ih =>
    intro h E hE
    obtain ⟨ψ, hψ, w, hw⟩ := ih h E hE
    refine ⟨.all (2 * i) ψ, hψ, w, fun v => forall_congr' fun a => ?_⟩
    rw [mg_upd_even]; exact hw _
  | allSet i φ ih => intro h; simp [Fm.setQuantifiers] at h

theorem basic_fo : ∀ φ ∈ basic, φ.FirstOrder := by
  intro φ hφ
  simp only [basic, Set.mem_insert_iff, Set.mem_singleton_iff] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Fm.FirstOrder, Fm.imp]

theorem sat_induction {𝒮 : Set (Set M.C)} (v : ℕ → M.C) (E : ℕ → Set M.C) :
    Sat M 𝒮 induction v E ↔ (M.zero ∈ E 0 → (∀ a ∈ E 0, M.succ a ∈ E 0) → ∀ a, a ∈ E 0) := by
  simp only [induction, Fm.imp, Sat, Tm.val, update_self, not_and, not_not]
  exact ⟨fun h h1 h2 => h ⟨h1, h2⟩, fun h h1 => h h1.1 h1.2⟩

theorem expand (hM : IsPA M) : IsModel ∅ (level 0) M {X | Definable M X} where
  nonempty := ⟨_, .eq .zero .zero, trivial, 0, fun _ => M.zero, rfl⟩
  ax := by
    intro φ hφ v E hE
    rcases hφ with (hφ | hφ) | hφ
    · exact (fo_indep φ (basic_fo φ hφ) v _ _).1 (hM.1 φ hφ v)
    · rw [Set.mem_singleton_iff] at hφ
      rw [hφ, sat_induction]
      exact hM.2 _ (hE 0)
    · exact absurd hφ (Set.notMem_empty φ)
  comprehension := by
    intro φ hφ i v E hE
    obtain ⟨ψ, hψ, w, hw⟩ := eliminate φ (Nat.le_zero.1 hφ) E hE
    refine ⟨ψ, hψ, 2 * i, mg v w, ?_⟩
    ext a
    rw [Set.mem_setOf_eq, Set.mem_setOf_eq, hw, mg_upd_even]

theorem reduct {𝒮 : Set (Set M.C)} (h : IsModel ∅ (level 0) M 𝒮) : IsPA M := by
  obtain ⟨A, hA⟩ := h.nonempty
  refine ⟨fun φ hφ v => ?_, ?_⟩
  · exact (fo_indep φ (basic_fo φ hφ) v _ _).1 (h.ax φ (Or.inl (Or.inl hφ)) v (fun _ => A) fun _ => hA)
  · rintro X ⟨φ, hφ, i, v, rfl⟩
    have h1 := h.comprehension φ (fo_level φ hφ).le i v (fun _ => A) fun _ => hA
    have h2 : {a | Sat M 𝒮 φ (update v i a) fun _ => A} = {a | Sat M ∅ φ (update v i a) fun _ => ∅} := by
      ext a; exact fo_indep φ hφ _ _ _
    rw [h2] at h1
    have h3 := h.ax induction (Or.inl (Or.inr rfl)) (fun _ => M.zero) (fun _ => _) fun _ => h1
    rwa [sat_induction] at h3

theorem standard : Consistent ∅ Set.univ := by
  refine ⟨⟨ℕ, 0, Nat.succ, Nat.add, Nat.mul⟩, Set.univ, ⟨∅, trivial⟩, ?_, fun _ _ _ _ _ _ => trivial⟩
  intro φ hφ v E _
  rcases hφ with (hφ | hφ) | hφ
  · simp only [basic, Set.mem_insert_iff, Set.mem_singleton_iff] at hφ
    rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Nat.succ_ne_zero _
    · intro h; exact h.2 (Nat.succ_injective h.1)
    · exact Nat.add_zero _
    · exact Nat.add_succ _ _
    · exact Nat.mul_zero _
    · exact Nat.mul_succ _ _
  · rw [Set.mem_singleton_iff] at hφ
    rw [hφ, sat_induction]
    intro h1 h2 a
    exact Nat.rec h1 (fun n hn => h2 n hn) a
  · exact absurd hφ (Set.notMem_empty φ)

end OMA.P459155

open OMA.P459155 in
theorem OMA.solution : type_of% @OMA.S_mo_459155.main := by
  refine ⟨compact, localize, fun M hM => expand hM, fun φ hφ => ⟨fun h M hM v => ?_, fun h M 𝒮 hM v E => ?_⟩, standard⟩
  · exact (fo_indep φ hφ v _ _).1 (h M _ (expand hM) v fun _ => ∅)
  · exact (fo_indep φ hφ v _ _).1 (h M (reduct hM) v)
