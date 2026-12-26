import OMAStatements.S_mo_416326
import Mathlib.ModelTheory.Semantics

namespace OMA.P_mo_416326

open FirstOrder FirstOrder.Language OMA.S_mo_416326

universe u

/-! ### Part 1: Formula realization helpers and first-order definability closure -/

@[simp] lemma pair2_zero {α : Type*} (a b : α) : pair2 a b 0 = a := rfl
@[simp] lemma pair2_one {α : Type*} (a b : α) : pair2 a b 1 = b := rfl

lemma pair2_comp {α β : Type*} (f : α → β) (a b : α) :
    f ∘ pair2 a b = pair2 (f a) (f b) := by
  funext i
  refine Fin.cases ?_ (fun _ => ?_) i <;> rfl

lemma realize_bv {L : FirstOrder.Language} {M : Type u} [L.Structure M]
    {k : ℕ} {v : Empty → M} (i : Fin k) (xs : Fin k → M) :
    (bv (L := L) i).realize (Sum.elim v xs) = xs i := rfl

lemma realize_wkTerm {L : FirstOrder.Language} {M : Type u} [L.Structure M]
    {k : ℕ} {v : Empty → M} (t : L.Term (Empty ⊕ Fin k)) (xs : Fin k → M) (a : M) :
    (wkTerm t).realize (Sum.elim v (Fin.snoc xs a)) =
      t.realize (Sum.elim v xs) := by
  rw [wkTerm, Term.realize_relabel]
  congr 1
  funext x
  cases x with
  | inl e => exact Empty.elim e
  | inr i => simp [Fin.snoc_castSucc]

lemma realize_substVars {L : FirstOrder.Language} {M : Type u} [L.Structure M]
    {v : Empty → M} :
    ∀ {m k : ℕ} (σ : Fin m → Fin k) (φ : L.BoundedFormula Empty m) (xs : Fin k → M),
      (substVars σ φ).Realize v xs ↔ φ.Realize v (xs ∘ σ)
  | _, _, _, BoundedFormula.falsum, _ => Iff.rfl
  | _, _, σ, BoundedFormula.equal t₁ t₂, xs => by
      simp only [substVars, BoundedFormula.Realize, Term.realize_relabel]
      have h : Sum.elim v xs ∘ Sum.map id σ = Sum.elim v (xs ∘ σ) := by
        funext x; cases x with | inl e => exact Empty.elim e | inr i => rfl
      rw [h]
  | _, _, σ, BoundedFormula.rel R ts, xs => by
      simp only [substVars, BoundedFormula.Realize, Term.realize_relabel]
      have h : Sum.elim v xs ∘ Sum.map id σ = Sum.elim v (xs ∘ σ) := by
        funext x; cases x with | inl e => exact Empty.elim e | inr i => rfl
      simp only [h]
  | _, _, σ, BoundedFormula.imp f₁ f₂, xs => by
      simp only [substVars, BoundedFormula.Realize,
        realize_substVars σ f₁ xs, realize_substVars σ f₂ xs]
  | _, _, σ, BoundedFormula.all f, xs => by
      simp only [substVars, BoundedFormula.Realize]
      refine forall_congr' fun a => ?_
      rw [realize_substVars (shiftSubst σ) f (Fin.snoc xs a)]
      have h : Fin.snoc xs a ∘ shiftSubst σ = Fin.snoc (xs ∘ σ) a := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [shiftSubst]
      rw [h]

lemma realize_empty_elim {L : FirstOrder.Language} {M : Type u} [L.Structure M]
    {k : ℕ} (φ : L.BoundedFormula Empty k) (v : Empty → M) (xs : Fin k → M) :
    φ.Realize v xs ↔ φ.Realize Empty.elim xs := by
  rw [Subsingleton.elim v Empty.elim]

lemma realize_closeAll {L : FirstOrder.Language} {M : Type u} [L.Structure M] :
    ∀ {k : ℕ} (φ : L.BoundedFormula Empty k),
      M ⊨ closeAll φ ↔ ∀ xs : Fin k → M, φ.Realize Empty.elim xs
  | 0, φ => by
      change φ.Realize default default ↔ ∀ xs : Fin 0 → M, φ.Realize Empty.elim xs
      rw [realize_empty_elim]
      exact ⟨fun h xs => by rw [Subsingleton.elim xs (default : Fin 0 → M)]; exact h,
        fun h => h default⟩
  | k + 1, φ => by
      simp only [closeAll, realize_closeAll (k := k), BoundedFormula.realize_all]
      exact ⟨fun h xs => by simpa using h (Fin.init xs) (xs (Fin.last k)),
        fun h xs a => h (Fin.snoc xs a)⟩

/-- A predicate on `k`-tuples of `M` is parameter-free first-order definable in `L`. -/
def IsFO {L : FirstOrder.Language} {M : Type u} [L.Structure M] {k : ℕ}
    (P : (Fin k → M) → Prop) : Prop :=
  ∃ φ : L.BoundedFormula Empty k, ∀ xs : Fin k → M, φ.Realize Empty.elim xs ↔ P xs

lemma IsFO.eq {L : FirstOrder.Language} {M : Type u} [L.Structure M] {k : ℕ} (i j : Fin k) :
    IsFO (L := L) (M := M) (fun xs => xs i = xs j) :=
  ⟨vEq i j, fun _ => Iff.rfl⟩

lemma IsFO.not {L : FirstOrder.Language} {M : Type u} [L.Structure M] {k : ℕ}
    {P : (Fin k → M) → Prop} (hP : IsFO (L := L) P) :
    IsFO (L := L) (fun xs => ¬ P xs) := by
  rcases hP with ⟨φ, hφ⟩
  exact ⟨φ.not, fun xs => by simp [hφ xs]⟩

lemma IsFO.and {L : FirstOrder.Language} {M : Type u} [L.Structure M] {k : ℕ}
    {P Q : (Fin k → M) → Prop} (hP : IsFO (L := L) P) (hQ : IsFO (L := L) Q) :
    IsFO (L := L) (fun xs => P xs ∧ Q xs) := by
  rcases hP with ⟨φ, hφ⟩; rcases hQ with ⟨ψ, hψ⟩
  exact ⟨φ ⊓ ψ, fun xs => by simp [hφ xs, hψ xs]⟩

lemma IsFO.or {L : FirstOrder.Language} {M : Type u} [L.Structure M] {k : ℕ}
    {P Q : (Fin k → M) → Prop} (hP : IsFO (L := L) P) (hQ : IsFO (L := L) Q) :
    IsFO (L := L) (fun xs => P xs ∨ Q xs) := by
  rcases hP with ⟨φ, hφ⟩; rcases hQ with ⟨ψ, hψ⟩
  exact ⟨φ ⊔ ψ, fun xs => by simp [hφ xs, hψ xs]⟩

lemma IsFO.imp {L : FirstOrder.Language} {M : Type u} [L.Structure M] {k : ℕ}
    {P Q : (Fin k → M) → Prop} (hP : IsFO (L := L) P) (hQ : IsFO (L := L) Q) :
    IsFO (L := L) (fun xs => P xs → Q xs) := by
  rcases hP with ⟨φ, hφ⟩; rcases hQ with ⟨ψ, hψ⟩
  exact ⟨φ.imp ψ, fun xs => by simp [hφ xs, hψ xs]⟩

lemma IsFO.iff {L : FirstOrder.Language} {M : Type u} [L.Structure M] {k : ℕ}
    {P Q : (Fin k → M) → Prop} (hP : IsFO (L := L) P) (hQ : IsFO (L := L) Q) :
    IsFO (L := L) (fun xs => P xs ↔ Q xs) := by
  rcases hP with ⟨φ, hφ⟩; rcases hQ with ⟨ψ, hψ⟩
  exact ⟨φ.iff ψ, fun xs => by simp [hφ xs, hψ xs]⟩

lemma IsFO.all {L : FirstOrder.Language} {M : Type u} [L.Structure M] {k : ℕ}
    {P : (Fin (k + 1) → M) → Prop} (hP : IsFO (L := L) P) :
    IsFO (L := L) (fun xs => ∀ a : M, P (Fin.snoc xs a)) := by
  rcases hP with ⟨φ, hφ⟩
  exact ⟨φ.all, fun xs => by simp [hφ]⟩

lemma IsFO.ex {L : FirstOrder.Language} {M : Type u} [L.Structure M] {k : ℕ}
    {P : (Fin (k + 1) → M) → Prop} (hP : IsFO (L := L) P) :
    IsFO (L := L) (fun xs => ∃ a : M, P (Fin.snoc xs a)) := by
  rcases hP with ⟨φ, hφ⟩
  exact ⟨φ.ex, fun xs => by simp [hφ]⟩

lemma IsFO.comp {L : FirstOrder.Language} {M : Type u} [L.Structure M] {m k : ℕ}
    (σ : Fin m → Fin k) {P : (Fin m → M) → Prop} (hP : IsFO (L := L) P) :
    IsFO (L := L) (fun xs => P (xs ∘ σ)) := by
  rcases hP with ⟨φ, hφ⟩
  exact ⟨substVars σ φ, fun xs => (realize_substVars σ φ xs).trans (hφ (xs ∘ σ))⟩

lemma IsFO.congr {L : FirstOrder.Language} {M : Type u} [L.Structure M] {k : ℕ}
    {P Q : (Fin k → M) → Prop} (hP : IsFO (L := L) P) (h : ∀ xs, P xs ↔ Q xs) :
    IsFO (L := L) Q := by
  rcases hP with ⟨φ, hφ⟩
  exact ⟨φ, fun xs => (hφ xs).trans (h xs)⟩

/-! ### Part 2: Semantic predicates and unpacking for `setLang` and `ZFC` -/

/-- Membership relation in a `setLang`-structure. -/
def SMem {M : Type u} [setLang.Structure M] (x y : M) : Prop :=
  Language.Structure.RelMap (L := setLang) (n := 2) () (pair2 x y)

lemma realize_fMem {M : Type u} [setLang.Structure M] {k : ℕ} {v : Empty → M}
    (t₁ t₂ : setLang.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (fMem t₁ t₂).Realize v xs ↔
      SMem (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) := by
  change Language.Structure.RelMap (L := setLang) (n := 2) ()
      ((Term.realize (Sum.elim v xs)) ∘ pair2 t₁ t₂) ↔ _
  rw [pair2_comp]; rfl

lemma realize_vMem {M : Type u} [setLang.Structure M] {k : ℕ} {v : Empty → M}
    (i j : Fin k) (xs : Fin k → M) :
    (vMem i j).Realize v xs ↔ SMem (xs i) (xs j) :=
  realize_fMem (bv i) (bv j) xs

lemma IsFO.smem {M : Type u} [setLang.Structure M] {k : ℕ} (i j : Fin k) :
    IsFO (L := setLang) (M := M) (fun xs => SMem (xs i) (xs j)) :=
  ⟨vMem i j, realize_vMem i j⟩

section ZFCModel

variable {M : Type u} [setLang.Structure M]

lemma zfc_mem_base (σ : setLang.Sentence)
    (h : σ ∈ ({zfcExtensionality, zfcEmpty, zfcPairing, zfcUnion, zfcPowerset,
      zfcInfinity, zfcFoundation, zfcChoice} : Set setLang.Sentence))
    (hM : M ⊨ ZFC) : M ⊨ σ :=
  have hmem : σ ∈ ZFC := Or.inl (Or.inl h)
  Theory.Model.realize_of_mem σ hmem

lemma zfc_ext (hM : M ⊨ ZFC) {a b : M} (h : ∀ z : M, SMem z a ↔ SMem z b) : a = b := by
  have hs := zfc_mem_base zfcExtensionality (by simp) hM
  simp only [zfcExtensionality, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_iff, realize_vMem, vEq,
    BoundedFormula.realize_bdEqual, realize_bv] at hs
  exact hs a b (fun z => by simpa [Fin.snoc] using h z)

lemma zfc_empty (hM : M ⊨ ZFC) : ∃ e : M, ∀ z : M, ¬ SMem z e := by
  have hs := zfc_mem_base zfcEmpty (by simp) hM
  simp only [zfcEmpty, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_all, BoundedFormula.realize_not, realize_vMem] at hs
  rcases hs with ⟨e, he⟩
  exact ⟨e, fun z => by simpa [Fin.snoc] using he z⟩

lemma zfc_pair (hM : M ⊨ ZFC) (a b : M) : ∃ p : M, ∀ z : M, SMem z p ↔ (z = a ∨ z = b) := by
  have hs := zfc_mem_base zfcPairing (by simp) hM
  simp only [zfcPairing, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_iff, BoundedFormula.realize_sup,
    realize_vMem, vEq, BoundedFormula.realize_bdEqual, realize_bv] at hs
  rcases hs a b with ⟨p, hp⟩
  exact ⟨p, fun z => by simpa [Fin.snoc] using hp z⟩

lemma zfc_union (hM : M ⊨ ZFC) (a : M) :
    ∃ u : M, ∀ z : M, SMem z u ↔ ∃ y : M, SMem y a ∧ SMem z y := by
  have hs := zfc_mem_base zfcUnion (by simp) hM
  simp only [zfcUnion, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_iff, BoundedFormula.realize_inf,
    realize_vMem] at hs
  rcases hs a with ⟨u, hu⟩
  exact ⟨u, fun z => by simpa [Fin.snoc] using hu z⟩

lemma zfc_powerset (hM : M ⊨ ZFC) (a : M) :
    ∃ p : M, ∀ z : M, SMem z p ↔ ∀ w : M, SMem w z → SMem w a := by
  have hs := zfc_mem_base zfcPowerset (by simp) hM
  simp only [zfcPowerset, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_iff, BoundedFormula.realize_imp,
    realize_vMem] at hs
  rcases hs a with ⟨p, hp⟩
  exact ⟨p, fun z => by simpa [Fin.snoc] using hp z⟩

lemma zfc_infinity (hM : M ⊨ ZFC) :
    ∃ w : M, (∃ e : M, (∀ z : M, ¬ SMem z e) ∧ SMem e w) ∧
      ∀ x : M, SMem x w →
        ∃ s : M, (∀ z : M, SMem z s ↔ (SMem z x ∨ z = x)) ∧ SMem s w := by
  have hs := zfc_mem_base zfcInfinity (by simp) hM
  simp only [zfcInfinity, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_all, BoundedFormula.realize_inf, BoundedFormula.realize_imp,
    BoundedFormula.realize_iff, BoundedFormula.realize_sup, BoundedFormula.realize_not,
    realize_vMem, vEq, BoundedFormula.realize_bdEqual, realize_bv] at hs
  rcases hs with ⟨w, ⟨e, he, hew⟩, hstep⟩
  refine ⟨w, ⟨e, fun z => by simpa [Fin.snoc] using he z, by simpa [Fin.snoc] using hew⟩,
    fun x hx => ?_⟩
  rcases hstep x (by simpa [Fin.snoc] using hx) with ⟨s, hs1, hs2⟩
  exact ⟨s, fun z => by simpa [Fin.snoc] using hs1 z, by simpa [Fin.snoc] using hs2⟩

lemma zfc_foundation (hM : M ⊨ ZFC) (a : M) (hne : ∃ z : M, SMem z a) :
    ∃ y : M, SMem y a ∧ ∀ z : M, ¬ (SMem z a ∧ SMem z y) := by
  have hs := zfc_mem_base zfcFoundation (by simp) hM
  simp only [zfcFoundation, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, realize_vMem] at hs
  rcases hne with ⟨z0, hz0⟩
  rcases hs a ⟨z0, by simpa [Fin.snoc] using hz0⟩ with ⟨y, hy, hmin⟩
  exact ⟨y, by simpa [Fin.snoc] using hy, fun z => by simpa [Fin.snoc] using hmin z⟩

lemma zfc_choice (hM : M ⊨ ZFC) (a : M)
    (hdisj : ∀ x : M, SMem x a → (∃ z : M, SMem z x) ∧
      ∀ y : M, SMem y a → (∃ z : M, SMem z x ∧ SMem z y) → x = y) :
    ∃ c : M, ∀ x : M, SMem x a →
      ∃ z : M, (SMem z x ∧ SMem z c) ∧ ∀ z' : M, (SMem z' x ∧ SMem z' c) → z' = z := by
  have hs := zfc_mem_base zfcChoice (by simp) hM
  simp only [zfcChoice, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_vMem, vEq, BoundedFormula.realize_bdEqual, realize_bv] at hs
  have hh : ∀ x : M, SMem x a →
      (∃ z : M, SMem z x) ∧ ∀ y : M, SMem y a → (∃ z : M, SMem z x ∧ SMem z y) → x = y := hdisj
  rcases hs a (fun x hx => by
    rcases hh x (by simpa [Fin.snoc] using hx) with ⟨⟨z, hz⟩, hy⟩
    refine ⟨⟨z, by simpa [Fin.snoc] using hz⟩, fun y hya ⟨w, hwx, hwy⟩ => ?_⟩
    simpa [Fin.snoc] using hy y (by simpa [Fin.snoc] using hya)
      ⟨w, by simpa [Fin.snoc] using hwx, by simpa [Fin.snoc] using hwy⟩) with ⟨c, hc⟩
  refine ⟨c, fun x hx => ?_⟩
  rcases hc x (by simpa [Fin.snoc] using hx) with ⟨z, ⟨hzx, hzc⟩, hu⟩
  refine ⟨z, ⟨by simpa [Fin.snoc] using hzx, by simpa [Fin.snoc] using hzc⟩,
    fun z' ⟨hz'x, hz'c⟩ => ?_⟩
  have h4 := hu z' ⟨by simpa [Fin.snoc] using hz'x, by simpa [Fin.snoc] using hz'c⟩
  simpa [Fin.snoc] using h4

lemma zfc_sep (hM : M ⊨ ZFC) {n : ℕ} {P : (Fin (n + 1) → M) → Prop}
    (hP : IsFO (L := setLang) P) (u : Fin n → M) (a : M) :
    ∃ s : M, ∀ z : M, SMem z s ↔ (SMem z a ∧ P (Fin.snoc u z)) := by
  rcases hP with ⟨φ, hφ⟩
  have hmemS : zfcSeparation n φ ∈ ZFC := Or.inl (Or.inr ⟨n, φ, rfl⟩)
  have hs : M ⊨ zfcSeparation n φ := Theory.Model.realize_of_mem _ hmemS
  simp only [zfcSeparation, realize_closeAll, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_iff, BoundedFormula.realize_inf,
    realize_vMem, realize_substVars] at hs
  rcases hs u a with ⟨s, hss⟩
  refine ⟨s, fun z => ?_⟩
  have hz := hss z
  simp only [Fin.snoc_last, Fin.snoc_castSucc] at hz
  refine hz.trans (and_congr_right fun _ => (hφ _).trans ?_)
  have heq : (Fin.snoc (Fin.snoc (Fin.snoc u a) s) z ∘
      Fin.lastCases (Fin.last (n + 2))
        (fun i : Fin n => Fin.castSucc (Fin.castSucc (Fin.castSucc i)))) = Fin.snoc u z := by
    funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  rw [heq]

lemma zfc_rep (hM : M ⊨ ZFC) {n : ℕ} {P : (Fin (n + 2) → M) → Prop}
    (hP : IsFO (L := setLang) P) (u : Fin n → M) (a : M)
    (hfun : ∀ x : M, SMem x a →
      ∃ y : M, P (Fin.snoc (Fin.snoc u x) y) ∧
        ∀ y' : M, P (Fin.snoc (Fin.snoc u x) y') → y' = y) :
    ∃ b : M, ∀ y : M, SMem y b ↔ ∃ x : M, SMem x a ∧ P (Fin.snoc (Fin.snoc u x) y) := by
  rcases hP with ⟨φ, hφ⟩
  have hmemR : zfcReplacement n φ ∈ ZFC := Or.inr ⟨n, φ, rfl⟩
  have hs : M ⊨ zfcReplacement n φ := Theory.Model.realize_of_mem _ hmemR
  simp only [zfcReplacement, realize_closeAll, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_iff,
    BoundedFormula.realize_inf, realize_vMem, realize_substVars, vEq,
    BoundedFormula.realize_bdEqual, realize_bv] at hs
  have hhyp := hs u a fun x hx => by
    simp only [Fin.snoc_last, Fin.snoc_castSucc] at hx
    rcases hfun x hx with ⟨y, hy, hun⟩
    refine ⟨y, ?_, fun y' hy' => ?_⟩
    · refine (hφ _).mpr ?_
      convert hy using 1
      funext i
      refine Fin.lastCases ?_ (Fin.lastCases ?_ fun j => ?_) i <;> simp
    · simp only [Fin.snoc_last, Fin.snoc_castSucc]
      apply hun y'
      have hy'' := (hφ _).mp hy'
      convert hy'' using 1
      funext i
      refine Fin.lastCases ?_ (Fin.lastCases ?_ fun j => ?_) i <;> simp
  rcases hhyp with ⟨b, hb⟩
  refine ⟨b, fun y => ?_⟩
  have hby := hb y
  simp only [Fin.snoc_last, Fin.snoc_castSucc] at hby
  refine hby.trans (exists_congr fun x => and_congr_right fun _ => (hφ _).trans ?_)
  have heq : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc u a) b) y) x ∘
      Fin.lastCases (Fin.castSucc (Fin.last (n + 2)))
        (Fin.lastCases (Fin.last (n + 3))
          (fun j : Fin n => Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.castSucc j)))))) =
      Fin.snoc (Fin.snoc u x) y := by
    funext i
    refine Fin.lastCases ?_ (Fin.lastCases ?_ fun j => ?_) i <;> simp
  rw [heq]

/-! ### Part 3: Ordinals, Kuratowski pairs, and von Neumann rank in `ZFC` -/

/-- Proper subset in `setLang`. -/
def SSub (x y : M) : Prop := ∀ z : M, SMem z x → SMem z y
def SSSub (x y : M) : Prop := SSub x y ∧ y ≠ x

/-- Von Neumann ordinal (matching `fPreord` under Extensionality and Foundation). -/
def SOrd (α : M) : Prop :=
  ∀ β : M, SMem β α → SSSub β α ∧ ∀ γ : M, SMem γ β → SSSub γ β

def SIsEmpty (e : M) : Prop := ∀ z : M, ¬ SMem z e
def SIsPair (p a b : M) : Prop := ∀ z : M, SMem z p ↔ (z = a ∨ z = b)
def SIsKPair (p a b : M) : Prop :=
  ∃ s t : M, SIsPair s a a ∧ SIsPair t a b ∧ SIsPair p s t
def SIsSucc (s x : M) : Prop := ∀ z : M, SMem z s ↔ (SMem z x ∨ z = x)
def SIsUnion (u a : M) : Prop := ∀ z : M, SMem z u ↔ ∃ y : M, SMem y a ∧ SMem z y

/-- Local rank witness: a set `f` of Kuratowski pairs `⟨z, β⟩` whose domain is transitive and
satisfies `β = min {δ : SOrd δ ∧ ∀ q ∈ z, f(q) ∈ δ}` at every `⟨z, β⟩ ∈ f`. -/
def SRankWitness (f : M) : Prop :=
  (∀ z b₁ b₂ p₁ p₂ : M,
    SIsKPair p₁ z b₁ → SMem p₁ f → SIsKPair p₂ z b₂ → SMem p₂ f → b₁ = b₂) ∧
  (∀ z b p q : M,
    SIsKPair p z b → SMem p f → SMem q z →
      ∃ c r : M, SIsKPair r q c ∧ SMem r f) ∧
  (∀ z b p : M,
    SIsKPair p z b → SMem p f →
      SOrd b ∧
      (∀ q c r : M, SMem q z → SIsKPair r q c → SMem r f → SMem c b) ∧
      (∀ d : M, SOrd d →
        (∀ q c r : M, SMem q z → SIsKPair r q c → SMem r f → SMem c d) →
        SMem b d ∨ b = d))

/-- First-order definable von Neumann rank graph `rank(x) = α`. -/
def SRank (x α : M) : Prop :=
  ∃ f p : M, SRankWitness f ∧ SIsKPair p x α ∧ SMem p f

lemma zfc_succ (hM : M ⊨ ZFC) (x : M) : ∃ s : M, SIsSucc s x := by
  rcases zfc_pair hM x x with ⟨sx, hsx⟩
  rcases zfc_pair hM x sx with ⟨p, hp⟩
  rcases zfc_union hM p with ⟨u, hu⟩
  refine ⟨u, fun z => (hu z).trans ?_⟩
  constructor
  · rintro ⟨y, hyp, hzy⟩
    rcases (hp y).mp hyp with rfl | rfl
    · exact Or.inl hzy
    · exact Or.inr (((hsx z).mp hzy).elim id id)
  · rintro (hzx | rfl)
    · exact ⟨x, (hp x).mpr (Or.inl rfl), hzx⟩
    · exact ⟨sx, (hp sx).mpr (Or.inr rfl), (hsx z).mpr (Or.inl rfl)⟩

lemma zfc_kpair (hM : M ⊨ ZFC) (a b : M) : ∃ p : M, SIsKPair p a b := by
  rcases zfc_pair hM a a with ⟨s, hs⟩
  rcases zfc_pair hM a b with ⟨t, ht⟩
  rcases zfc_pair hM s t with ⟨p, hp⟩
  exact ⟨p, s, t, hs, ht, hp⟩

lemma kpair_ext (hM : M ⊨ ZFC) {p₁ p₂ a b : M}
    (h₁ : SIsKPair p₁ a b) (h₂ : SIsKPair p₂ a b) : p₁ = p₂ := by
  rcases h₁ with ⟨s₁, t₁, hs₁, ht₁, hp₁⟩
  rcases h₂ with ⟨s₂, t₂, hs₂, ht₂, hp₂⟩
  have hs : s₁ = s₂ := zfc_ext hM fun z => (hs₁ z).trans (hs₂ z).symm
  have ht : t₁ = t₂ := zfc_ext hM fun z => (ht₁ z).trans (ht₂ z).symm
  subst hs; subst ht
  exact zfc_ext hM fun z => (hp₁ z).trans (hp₂ z).symm

lemma kpair_inj {p a₁ b₁ a₂ b₂ : M}
    (h₁ : SIsKPair p a₁ b₁) (h₂ : SIsKPair p a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  rcases h₁ with ⟨s₁, t₁, hs₁, ht₁, hp₁⟩
  rcases h₂ with ⟨s₂, t₂, hs₂, ht₂, hp₂⟩
  have hs₂_in : s₂ = s₁ ∨ s₂ = t₁ := (hp₁ s₂).mp ((hp₂ s₂).mpr (Or.inl rfl))
  have ha₁ : a₁ = a₂ := by
    rcases hs₂_in with rfl | rfl
    · exact (((hs₁ a₂).mp ((hs₂ a₂).mpr (Or.inl rfl))).elim id id).symm
    · exact ((hs₂ a₁).mp ((ht₁ a₁).mpr (Or.inl rfl))).elim id id
  subst ha₁
  refine ⟨rfl, ?_⟩
  have ht₁_in : t₁ = s₂ ∨ t₁ = t₂ := (hp₂ t₁).mp ((hp₁ t₁).mpr (Or.inr rfl))
  have ht₂_in : t₂ = s₁ ∨ t₂ = t₁ := (hp₁ t₂).mp ((hp₂ t₂).mpr (Or.inr rfl))
  rcases ht₁_in with rfl | rfl
  · have hb₁ : b₁ = a₁ := ((hs₂ b₁).mp ((ht₁ b₁).mpr (Or.inr rfl))).elim id id
    subst hb₁
    rcases ht₂_in with rfl | rfl
    · exact (((hs₁ b₂).mp ((ht₂ b₂).mpr (Or.inr rfl))).elim id id).symm
    · exact (((hs₂ b₂).mp ((ht₂ b₂).mpr (Or.inr rfl))).elim id id).symm
  · rcases (ht₁ b₂).mp ((ht₂ b₂).mpr (Or.inr rfl)) with rfl | h
    · rcases (ht₂ b₁).mp ((ht₁ b₁).mpr (Or.inr rfl)) with h' | h' <;> exact h'
    · exact h.symm

lemma smem_irrefl (hM : M ⊨ ZFC) (a : M) : ¬ SMem a a := by
  intro ha
  rcases zfc_pair hM a a with ⟨s, hs⟩
  rcases zfc_foundation hM s ⟨a, (hs a).mpr (Or.inl rfl)⟩ with ⟨y, hys, hmin⟩
  have hya : y = a := ((hs y).mp hys).elim id id
  subst hya
  exact hmin y ⟨hys, ha⟩

lemma sord_of_mem {α β : M} (hα : SOrd α) (h : SMem β α) : SOrd β := by
  intro γ hγ
  refine ⟨(hα β h).2 γ hγ, ?_⟩
  have hγα : SMem γ α := (hα β h).1.1 γ hγ
  exact (hα γ hγα).2

lemma sord_trans {α β γ : M} (hγ : SOrd γ) (h₁ : SMem α β) (h₂ : SMem β γ) : SMem α γ :=
  (hγ β h₂).1.1 α h₁

lemma sord_empty : ∀ {e : M}, SIsEmpty e → SOrd e :=
  fun he β hβ => False.elim (he β hβ)

lemma sord_succ (hM : M ⊨ ZFC) {α s : M} (hα : SOrd α) (hs : SIsSucc s α) : SOrd s := by
  intro β hβ
  have hβs : SSub β s := by
    rcases (hs β).mp hβ with hβα | rfl
    · exact fun z hz => (hs z).mpr (Or.inl (sord_trans hα hz hβα))
    · exact fun z hz => (hs z).mpr (Or.inl hz)
  have hne : s ≠ β := fun heq => smem_irrefl hM β (heq ▸ hβ)
  refine ⟨⟨hβs, hne⟩, ?_⟩
  rcases (hs β).mp hβ with hβα | rfl
  · exact (hα β hβα).2
  · exact fun γ hγ => (hα γ hγ).1

lemma sord_trichotomy (hM : M ⊨ ZFC) {α β : M} (hα : SOrd α) (hβ : SOrd β) :
    SMem α β ∨ α = β ∨ SMem β α := by
  by_contra hnc
  rcases zfc_succ hM α with ⟨sα, hsα⟩
  rcases zfc_succ hM β with ⟨sβ, hsβ⟩
  have hsα_ord : SOrd sα := sord_succ hM hα hsα
  have hsβ_ord : SOrd sβ := sord_succ hM hβ hsβ
  have hfoA : IsFO (L := setLang) (M := M) (k := 2)
      (fun xs => ∃ y : M, SMem y (xs 0) ∧ ¬ (SMem (xs 1) y ∨ xs 1 = y ∨ SMem y (xs 1))) := by
    refine IsFO.ex (IsFO.and (IsFO.smem 2 0) (IsFO.not
      (IsFO.or (IsFO.smem 1 2) (IsFO.or (IsFO.eq 1 2) (IsFO.smem 2 1)))))
  rcases zfc_sep hM hfoA (fun _ => sβ) sα with ⟨A, hA⟩
  have hαA : SMem α A := (hA α).mpr
    ⟨(hsα α).mpr (Or.inr rfl), β, (hsβ β).mpr (Or.inr rfl), by simpa [Fin.snoc] using hnc⟩
  rcases zfc_foundation hM A ⟨α, hαA⟩ with ⟨α₀, hα₀A, hα₀min⟩
  rcases (hA α₀).mp hα₀A with ⟨hα₀s, hα₀ex⟩
  simp only [Fin.snoc] at hα₀ex
  have hfoB : IsFO (L := setLang) (M := M) (k := 2)
      (fun xs => ¬ (SMem (xs 0) (xs 1) ∨ xs 0 = xs 1 ∨ SMem (xs 1) (xs 0))) :=
    IsFO.not (IsFO.or (IsFO.smem 0 1) (IsFO.or (IsFO.eq 0 1) (IsFO.smem 1 0)))
  rcases zfc_sep hM hfoB (fun _ => α₀) sβ with ⟨B, hB⟩
  rcases hα₀ex with ⟨β₁, hβ₁s, hβ₁nc⟩
  rcases zfc_foundation hM B ⟨β₁, (hB β₁).mpr ⟨hβ₁s, by simpa [Fin.snoc] using hβ₁nc⟩⟩
    with ⟨β₀, hβ₀B, hβ₀min⟩
  rcases (hB β₀).mp hβ₀B with ⟨hβ₀s, hβ₀nc⟩
  simp only [Fin.snoc] at hβ₀nc
  have hα₀_ord : SOrd α₀ := sord_of_mem hsα_ord hα₀s
  have hβ₀_ord : SOrd β₀ := sord_of_mem hsβ_ord hβ₀s
  have hsub₁ : SSub α₀ β₀ := by
    intro x hx
    have hxs : SMem x sα := sord_trans hsα_ord hx hα₀s
    have hxcomp : SMem x β₀ ∨ x = β₀ ∨ SMem β₀ x := by
      by_contra h
      exact hα₀min x ⟨(hA x).mpr ⟨hxs, ⟨β₀, hβ₀s, h⟩⟩, hx⟩
    rcases hxcomp with h | rfl | h
    · exact h
    · exact False.elim (hβ₀nc (Or.inr (Or.inr hx)))
    · exact False.elim (hβ₀nc (Or.inr (Or.inr (sord_trans hα₀_ord h hx))))
  have hsub₂ : SSub β₀ α₀ := by
    intro y hy
    have hys : SMem y sβ := sord_trans hsβ_ord hy hβ₀s
    have hycomp : SMem α₀ y ∨ α₀ = y ∨ SMem y α₀ := by
      by_contra h
      exact hβ₀min y ⟨(hB y).mpr ⟨hys, by simpa [Fin.snoc] using h⟩, hy⟩
    rcases hycomp with h | rfl | h
    · exact False.elim (hβ₀nc (Or.inl (sord_trans hβ₀_ord h hy)))
    · exact False.elim (hβ₀nc (Or.inl hy))
    · exact h
  exact hβ₀nc (Or.inr (Or.inl (zfc_ext hM fun z => ⟨hsub₁ z, hsub₂ z⟩)))

lemma sord_sup (hM : M ⊨ ZFC) (R : M) (hR : ∀ γ : M, SMem γ R → SOrd γ) :
    ∃ μ : M, SOrd μ ∧ (∀ γ : M, SMem γ R → SMem γ μ) ∧
      ∀ δ : M, SOrd δ → (∀ γ : M, SMem γ R → SMem γ δ) → SMem μ δ ∨ μ = δ := by
  have hfoSucc : IsFO (L := setLang) (M := M) (k := 2) (fun xs => SIsSucc (xs 1) (xs 0)) :=
    IsFO.all (IsFO.iff (IsFO.smem 2 1) (IsFO.or (IsFO.smem 2 0) (IsFO.eq 2 0)))
  rcases zfc_rep hM (n := 0) hfoSucc default R (fun γ _ => by
    rcases zfc_succ hM γ with ⟨s, hs⟩
    exact ⟨s, by simpa [Fin.snoc] using hs, fun s' hs' =>
      zfc_ext hM fun z => ((by simpa [Fin.snoc] using hs' : SIsSucc s' γ) z).trans (hs z).symm⟩)
    with ⟨S, hS⟩
  rcases zfc_union hM S with ⟨μ, hμ⟩
  have hmem_μ : ∀ z : M, SMem z μ ↔ ∃ γ : M, SMem γ R ∧ (SMem z γ ∨ z = γ) := by
    intro z
    rw [hμ z]
    constructor
    · rintro ⟨s, hsS, hzs⟩
      rcases (hS s).mp hsS with ⟨γ, hγR, hγs⟩
      have hss : SIsSucc s γ := by simpa [Fin.snoc] using hγs
      exact ⟨γ, hγR, (hss z).mp hzs⟩
    · rintro ⟨γ, hγR, hzγ⟩
      rcases zfc_succ hM γ with ⟨s, hs⟩
      exact ⟨s, (hS s).mpr ⟨γ, hγR, by simpa [Fin.snoc] using hs⟩, (hs z).mpr hzγ⟩
  have hμ_ord : SOrd μ := by
    intro β hβ
    rcases (hmem_μ β).mp hβ with ⟨γ, hγR, hβγ⟩
    have hγo : SOrd γ := hR γ hγR
    have hβo : SOrd β := by rcases hβγ with h | rfl; exact sord_of_mem hγo h; exact hγo
    have hsub : SSub β μ := fun z hz => (hmem_μ z).mpr ⟨γ, hγR, Or.inl (by
      rcases hβγ with h | rfl; exact sord_trans hγo hz h; exact hz)⟩
    exact ⟨⟨hsub, fun heq => smem_irrefl hM β (heq ▸ hβ)⟩, fun z hz => (hβo z hz).1⟩
  refine ⟨μ, hμ_ord, fun γ hγR => (hmem_μ γ).mpr ⟨γ, hγR, Or.inr rfl⟩, fun δ hδ hle => ?_⟩
  have hsub : SSub μ δ := by
    intro z hz
    rcases (hmem_μ z).mp hz with ⟨γ, hγR, h | rfl⟩
    · exact sord_trans hδ h (hle γ hγR)
    · exact hle z hγR
  rcases sord_trichotomy hM hμ_ord hδ with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact False.elim (smem_irrefl hM δ (hsub δ h))

/-! ### Explicit syntactic formula `fRank` in `setLang` and its realization -/

def fSIsPair {k : ℕ} (ip ia ib : Fin k) : setLang.BoundedFormula Empty k :=
  let wk : Fin k → Fin (k + 1) := Fin.castSucc
  let iz : Fin (k + 1) := Fin.last k
  BoundedFormula.all ((vMem iz (wk ip)).iff (vEq iz (wk ia) ⊔ vEq iz (wk ib)))

def fSIsKPair {k : ℕ} (ip ia ib : Fin k) : setLang.BoundedFormula Empty k :=
  let wk : Fin k → Fin (k + 2) := fun i => Fin.castSucc (Fin.castSucc i)
  let is_ : Fin (k + 2) := Fin.castSucc (Fin.last k)
  let it_ : Fin (k + 2) := Fin.last (k + 1)
  BoundedFormula.ex (BoundedFormula.ex
    (fSIsPair is_ (wk ia) (wk ia) ⊓
      (fSIsPair it_ (wk ia) (wk ib) ⊓ fSIsPair (wk ip) is_ it_)))

def fSSSub {k : ℕ} (ix iy : Fin k) : setLang.BoundedFormula Empty k :=
  BoundedFormula.all ((vMem (Fin.last k) (Fin.castSucc ix)).imp
      (vMem (Fin.last k) (Fin.castSucc iy))) ⊓
    (vEq iy ix).not

def fSOrd {k : ℕ} (iα : Fin k) : setLang.BoundedFormula Empty k :=
  let iα₁ : Fin (k + 1) := Fin.castSucc iα
  let iβ₁ : Fin (k + 1) := Fin.last k
  let iβ₂ : Fin (k + 2) := Fin.castSucc iβ₁
  let iγ₂ : Fin (k + 2) := Fin.last (k + 1)
  BoundedFormula.all ((vMem iβ₁ iα₁).imp
    (fSSSub iβ₁ iα₁ ⊓ BoundedFormula.all ((vMem iγ₂ iβ₂).imp (fSSSub iγ₂ iβ₂))))

def fSRankWitness {k : ℕ} (if_ : Fin k) : setLang.BoundedFormula Empty k :=
  let c1 : setLang.BoundedFormula Empty k :=
    let if5 : Fin (k + 5) := Fin.castAdd 5 if_
    let iz : Fin (k + 5) := Fin.castAdd 4 (Fin.last k)
    let ib1 : Fin (k + 5) := Fin.castAdd 3 (Fin.last (k + 1))
    let ib2 : Fin (k + 5) := Fin.castAdd 2 (Fin.last (k + 2))
    let ip1 : Fin (k + 5) := Fin.castAdd 1 (Fin.last (k + 3))
    let ip2 : Fin (k + 5) := Fin.last (k + 4)
    BoundedFormula.all (BoundedFormula.all (BoundedFormula.all
      (BoundedFormula.all (BoundedFormula.all
        ((fSIsKPair ip1 iz ib1).imp ((vMem ip1 if5).imp
          ((fSIsKPair ip2 iz ib2).imp ((vMem ip2 if5).imp (vEq ib1 ib2)))))))))
  let c2 : setLang.BoundedFormula Empty k :=
    let if4 : Fin (k + 4) := Fin.castAdd 4 if_
    let iz : Fin (k + 4) := Fin.castAdd 3 (Fin.last k)
    let ib : Fin (k + 4) := Fin.castAdd 2 (Fin.last (k + 1))
    let ip : Fin (k + 4) := Fin.castAdd 1 (Fin.last (k + 2))
    let iq : Fin (k + 4) := Fin.last (k + 3)
    let if6 : Fin (k + 6) := Fin.castAdd 2 if4
    let iq6 : Fin (k + 6) := Fin.castAdd 2 iq
    let ic : Fin (k + 6) := Fin.castAdd 1 (Fin.last (k + 4))
    let ir : Fin (k + 6) := Fin.last (k + 5)
    BoundedFormula.all (BoundedFormula.all (BoundedFormula.all (BoundedFormula.all
      ((fSIsKPair ip iz ib).imp ((vMem ip if4).imp ((vMem iq iz).imp
        (BoundedFormula.ex (BoundedFormula.ex (fSIsKPair ir iq6 ic ⊓ vMem ir if6)))))))))
  let boundCond : ∀ {m : ℕ}, Fin m → Fin m → Fin m → setLang.BoundedFormula Empty m :=
    fun {m} jz jf jbd =>
      let jz3 : Fin (m + 3) := Fin.castAdd 3 jz
      let jf3 : Fin (m + 3) := Fin.castAdd 3 jf
      let jbd3 : Fin (m + 3) := Fin.castAdd 3 jbd
      let jq : Fin (m + 3) := Fin.castAdd 2 (Fin.last m)
      let jc : Fin (m + 3) := Fin.castAdd 1 (Fin.last (m + 1))
      let jr : Fin (m + 3) := Fin.last (m + 2)
      BoundedFormula.all (BoundedFormula.all (BoundedFormula.all
        ((vMem jq jz3).imp ((fSIsKPair jr jq jc).imp ((vMem jr jf3).imp (vMem jc jbd3))))))
  let c3 : setLang.BoundedFormula Empty k :=
    let if3 : Fin (k + 3) := Fin.castAdd 3 if_
    let iz : Fin (k + 3) := Fin.castAdd 2 (Fin.last k)
    let ib : Fin (k + 3) := Fin.castAdd 1 (Fin.last (k + 1))
    let ip : Fin (k + 3) := Fin.last (k + 2)
    let if4 : Fin (k + 4) := Fin.castSucc if3
    let iz4 : Fin (k + 4) := Fin.castSucc iz
    let ib4 : Fin (k + 4) := Fin.castSucc ib
    let id_ : Fin (k + 4) := Fin.last (k + 3)
    BoundedFormula.all (BoundedFormula.all (BoundedFormula.all
      ((fSIsKPair ip iz ib).imp ((vMem ip if3).imp
        (fSOrd ib ⊓
          (boundCond iz if3 ib ⊓
            BoundedFormula.all
              ((fSOrd id_).imp ((boundCond iz4 if4 id_).imp (vMem ib4 id_ ⊔ vEq ib4 id_)))))))))
  c1 ⊓ (c2 ⊓ c3)

/-- Explicit parameter-free formula `fRank(x, α)` in `setLang` defining `rank(x) = α`. -/
def fRank : setLang.BoundedFormula Empty 2 :=
  BoundedFormula.ex (BoundedFormula.ex
    (fSRankWitness 2 ⊓ (fSIsKPair 3 0 1 ⊓ vMem 3 2)))

lemma realize_fSIsPair {k : ℕ} (ip ia ib : Fin k) (xs : Fin k → M) :
    (fSIsPair ip ia ib).Realize Empty.elim xs ↔ SIsPair (xs ip) (xs ia) (xs ib) := by
  simp [fSIsPair, SIsPair, realize_vMem, vEq, realize_bv]

lemma realize_fSIsKPair {k : ℕ} (ip ia ib : Fin k) (xs : Fin k → M) :
    (fSIsKPair ip ia ib).Realize Empty.elim xs ↔ SIsKPair (xs ip) (xs ia) (xs ib) := by
  simp [fSIsKPair, SIsKPair, realize_fSIsPair]

lemma realize_fSSSub {k : ℕ} (ix iy : Fin k) (xs : Fin k → M) :
    (fSSSub ix iy).Realize Empty.elim xs ↔ SSSub (xs ix) (xs iy) := by
  simp [fSSSub, SSSub, SSub, realize_vMem, vEq, realize_bv]

lemma realize_fSOrd {k : ℕ} (iα : Fin k) (xs : Fin k → M) :
    (fSOrd iα).Realize Empty.elim xs ↔ SOrd (xs iα) := by
  simp [fSOrd, SOrd, realize_vMem, realize_fSSSub]

lemma realize_fSRankWitness {k : ℕ} (if_ : Fin k) (xs : Fin k → M) :
    (fSRankWitness if_).Realize Empty.elim xs ↔ SRankWitness (xs if_) := by
  have hcA : ∀ {m : ℕ} (ys : Fin m → M) (a : M) (i : Fin m),
      Fin.snoc (α := fun _ => M) ys a (Fin.castAdd 1 i) = ys i := fun ys a i =>
    Fin.snoc_castSucc (α := fun _ => M) a ys i
  have hcA2 : ∀ {m : ℕ} (ys : Fin m → M) (a b : M) (i : Fin m),
      Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ys a) b (Fin.castAdd 2 i) = ys i :=
    fun ys a b i => by
      change Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ys a) b
        (Fin.castSucc (Fin.castSucc i)) = ys i; simp
  have hcA3 : ∀ {m : ℕ} (ys : Fin m → M) (a b c : M) (i : Fin m),
      Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ys a) b) c
        (Fin.castAdd 3 i) = ys i := fun ys a b c i => by
    change Fin.snoc (α := fun _ => M)
      (Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ys a) b) c
      (Fin.castSucc (Fin.castSucc (Fin.castSucc i))) = ys i; simp
  have hcA4 : ∀ {m : ℕ} (ys : Fin m → M) (a b c d : M) (i : Fin m),
      Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M)
        (Fin.snoc (α := fun _ => M) ys a) b) c) d (Fin.castAdd 4 i) = ys i :=
    fun ys a b c d i => by
      change Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M)
        (Fin.snoc (α := fun _ => M) ys a) b) c) d
        (Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.castSucc i)))) = ys i; simp
  have hcA5 : ∀ {m : ℕ} (ys : Fin m → M) (a b c d e : M) (i : Fin m),
      Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M)
        (Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ys a) b) c) d) e
        (Fin.castAdd 5 i) = ys i := fun ys a b c d e i => by
    change Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M)
      (Fin.snoc (α := fun _ => M) (Fin.snoc (α := fun _ => M) ys a) b) c) d) e
      (Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.castSucc i))))) = ys i; simp
  simp only [fSRankWitness, SRankWitness, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_imp,
    BoundedFormula.realize_sup, realize_fSIsKPair, realize_vMem, realize_fSOrd,
    vEq, BoundedFormula.realize_bdEqual, realize_bv,
    hcA, hcA2, hcA3, hcA4, hcA5, Fin.snoc_last, Fin.snoc_castSucc]

lemma realize_fRank (xs : Fin 2 → M) :
    fRank.Realize Empty.elim xs ↔ SRank (xs 0) (xs 1) := by
  simp only [fRank, SRank, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_fSRankWitness, realize_fSIsKPair, realize_vMem]
  rfl

lemma IsFO.srank {k : ℕ} (ix iα : Fin k) :
    IsFO (L := setLang) (M := M) (fun xs => SRank (xs ix) (xs iα)) :=
  IsFO.comp (pair2 ix iα) ⟨fRank, realize_fRank⟩

lemma IsFO.skpair {k : ℕ} (ip ia ib : Fin k) :
    IsFO (L := setLang) (M := M) (fun xs => SIsKPair (xs ip) (xs ia) (xs ib)) :=
  ⟨fSIsKPair ip ia ib, realize_fSIsKPair ip ia ib⟩

lemma IsFO.sord {k : ℕ} (iα : Fin k) :
    IsFO (L := setLang) (M := M) (fun xs => SOrd (xs iα)) :=
  ⟨fSOrd iα, realize_fSOrd iα⟩

lemma IsFO.ssucc {k : ℕ} (is_ ix : Fin k) :
    IsFO (L := setLang) (M := M) (fun xs => SIsSucc (xs is_) (xs ix)) :=
  (IsFO.all (M := M) (IsFO.iff (IsFO.smem (Fin.last k) (Fin.castSucc is_))
    (IsFO.or (IsFO.smem (Fin.last k) (Fin.castSucc ix))
      (IsFO.eq (Fin.last k) (Fin.castSucc ix))))).congr fun _ => by
    simp [SIsSucc]

lemma IsFO.sempty {k : ℕ} (ie : Fin k) :
    IsFO (L := setLang) (M := M) (fun xs => SIsEmpty (xs ie)) :=
  (IsFO.all (M := M) (IsFO.not (IsFO.smem (Fin.last k) (Fin.castSucc ie)))).congr fun _ => by
    simp [SIsEmpty]

lemma IsFO.sunion {k : ℕ} (iu ia : Fin k) :
    IsFO (L := setLang) (M := M) (fun xs => SIsUnion (xs iu) (xs ia)) :=
  (IsFO.all (M := M) (IsFO.iff (IsFO.smem (Fin.last k) (Fin.castSucc iu))
    (IsFO.ex (IsFO.and
      (IsFO.smem (Fin.last (k + 1)) (Fin.castSucc (Fin.castSucc ia)))
      (IsFO.smem (Fin.castSucc (Fin.last k)) (Fin.last (k + 1))))))).congr fun _ => by
    simp [SIsUnion]

/-! ### Uniqueness and existence of `SRank` and transitive closure in `ZFC` -/

lemma srank_witness_agree (hM : M ⊨ ZFC) {f₁ f₂ : M}
    (hf₁ : SRankWitness f₁) (hf₂ : SRankWitness f₂) :
    ∀ {z b₁ b₂ p₁ p₂ : M},
      SIsKPair p₁ z b₁ → SMem p₁ f₁ → SIsKPair p₂ z b₂ → SMem p₂ f₂ → b₁ = b₂ := by
  intro z₀ b₁₀ b₂₀ p₁₀ p₂₀ hp₁₀ hm₁₀ hp₂₀ hm₂₀
  by_contra hne
  rcases zfc_union hM f₁ with ⟨u₁, hu₁⟩
  rcases zfc_union hM u₁ with ⟨d₁, hd₁⟩
  have hmem_d₁ : ∀ {z b p : M}, SIsKPair p z b → SMem p f₁ → SMem z d₁ := by
    intro z b p ⟨s, t, hs, _, hp⟩ hpf
    exact (hd₁ z).mpr ⟨s, (hu₁ s).mpr ⟨p, hpf, (hp s).mpr (Or.inl rfl)⟩, (hs z).mpr (Or.inl rfl)⟩
  have hfo : IsFO (L := setLang) (M := M) (k := 3)
      (fun xs => ∃ b₁ b₂ p₁ p₂ : M,
        SIsKPair p₁ (xs 2) b₁ ∧ SMem p₁ (xs 0) ∧
        SIsKPair p₂ (xs 2) b₂ ∧ SMem p₂ (xs 1) ∧ b₁ ≠ b₂) :=
    IsFO.ex (IsFO.ex (IsFO.ex (IsFO.ex
      (IsFO.and (IsFO.skpair 5 2 3) (IsFO.and (IsFO.smem 5 0)
        (IsFO.and (IsFO.skpair 6 2 4) (IsFO.and (IsFO.smem 6 1) (IsFO.not (IsFO.eq 3 4)))))))))
  rcases zfc_sep hM hfo (pair2 f₁ f₂) d₁ with ⟨D, hD⟩
  have hz₀D : SMem z₀ D := (hD z₀).mpr ⟨hmem_d₁ hp₁₀ hm₁₀, by
    exact ⟨b₁₀, b₂₀, p₁₀, p₂₀, hp₁₀, hm₁₀, hp₂₀, hm₂₀, hne⟩⟩
  rcases zfc_foundation hM D ⟨z₀, hz₀D⟩ with ⟨z, hzD, hzmin⟩
  rcases (hD z).mp hzD with ⟨_, b₁, b₂, p₁, p₂, hp₁, hm₁, hp₂, hm₂, hbne⟩
  rcases hf₁.2.2 z b₁ p₁ hp₁ hm₁ with ⟨ho₁, hlt₁, hmin₁⟩
  rcases hf₂.2.2 z b₂ p₂ hp₂ hm₂ with ⟨ho₂, hlt₂, hmin₂⟩
  have hle₁ : SMem b₁ b₂ ∨ b₁ = b₂ := hmin₁ b₂ ho₂ fun q c₁ r₁ hqz hr₁ hmr₁ => by
    rcases hf₂.2.1 z b₂ p₂ q hp₂ hm₂ hqz with ⟨c₂, r₂, hr₂, hmr₂⟩
    have hc : c₁ = c₂ := by
      by_contra hcne
      exact hzmin q ⟨(hD q).mpr ⟨hmem_d₁ hr₁ hmr₁,
        ⟨c₁, c₂, r₁, r₂, hr₁, hmr₁, hr₂, hmr₂, hcne⟩⟩, hqz⟩
    exact hc ▸ hlt₂ q c₂ r₂ hqz hr₂ hmr₂
  have hle₂ : SMem b₂ b₁ ∨ b₂ = b₁ := hmin₂ b₁ ho₁ fun q c₂ r₂ hqz hr₂ hmr₂ => by
    rcases hf₁.2.1 z b₁ p₁ q hp₁ hm₁ hqz with ⟨c₁, r₁, hr₁, hmr₁⟩
    have hc : c₁ = c₂ := by
      by_contra hcne
      exact hzmin q ⟨(hD q).mpr ⟨hmem_d₁ hr₁ hmr₁,
        ⟨c₁, c₂, r₁, r₂, hr₁, hmr₁, hr₂, hmr₂, hcne⟩⟩, hqz⟩
    exact hc ▸ hlt₁ q c₁ r₁ hqz hr₁ hmr₁
  rcases hle₁ with h1 | h1
  · rcases hle₂ with h2 | h2
    · exact smem_irrefl hM b₁ (sord_trans ho₁ h1 h2)
    · exact hbne h2.symm
  · exact hbne h1

lemma srank_unique (hM : M ⊨ ZFC) {x α₁ α₂ : M}
    (h₁ : SRank x α₁) (h₂ : SRank x α₂) : α₁ = α₂ := by
  rcases h₁ with ⟨f₁, p₁, hf₁, hp₁, hm₁⟩
  rcases h₂ with ⟨f₂, p₂, hf₂, hp₂, hm₂⟩
  exact srank_witness_agree hM hf₁ hf₂ hp₁ hm₁ hp₂ hm₂

lemma srank_ord {x α : M} (h : SRank x α) : SOrd α := by
  rcases h with ⟨f, p, hf, hp, hm⟩
  exact (hf.2.2 x α p hp hm).1

/-- Finite von Neumann ordinal in `ZFC`. -/
def SIsNat (n : M) : Prop :=
  SOrd n ∧ (SIsEmpty n ∨ ∃ k : M, SIsSucc n k) ∧
    ∀ m : M, SMem m n → SIsEmpty m ∨ ∃ k : M, SIsSucc m k

lemma sisnat_empty {e : M} (he : SIsEmpty e) : SIsNat e :=
  ⟨sord_empty he, Or.inl he, fun m hm => False.elim (he m hm)⟩

lemma sisnat_succ (hM : M ⊨ ZFC) {n s : M} (hn : SIsNat n) (hs : SIsSucc s n) : SIsNat s :=
  ⟨sord_succ hM hn.1 hs, Or.inr ⟨n, hs⟩, fun m hm => by
    rcases (hs m).mp hm with hmn | rfl
    · exact hn.2.2 m hmn
    · exact hn.2.1⟩

lemma sisnat_of_mem {n m : M} (hn : SIsNat n) (hm : SMem m n) : SIsNat m :=
  ⟨sord_of_mem hn.1 hm, hn.2.2 m hm, fun k hk => hn.2.2 k (sord_trans hn.1 hk hm)⟩

lemma IsFO.snat {k : ℕ} (in_ : Fin k) :
    IsFO (L := setLang) (M := M) (fun xs => SIsNat (xs in_)) := by
  have zos : ∀ {l : ℕ} (j : Fin l), IsFO (L := setLang) (M := M)
      (fun ys : Fin l → M => SIsEmpty (ys j) ∨ ∃ u : M, SIsSucc (ys j) u) :=
    fun {l} j => IsFO.or (IsFO.sempty j)
      ((IsFO.ex (M := M) (IsFO.ssucc (Fin.castSucc j) (Fin.last l))).congr fun _ => by simp)
  exact IsFO.and (IsFO.sord in_) (IsFO.and (zos in_)
    ((IsFO.all (M := M) (IsFO.imp (IsFO.smem (Fin.last k) (Fin.castSucc in_))
      (zos (Fin.last k)))).congr fun _ => by simp))

/-- A finite iteration table `g` up to `n` with `g(0) = {x₀}` and `g(k+1) = ⋃ g(k)`. -/
def STCAttempt (x₀ n g : M) : Prop :=
  (∀ k a₁ a₂ p₁ p₂ : M,
    SIsKPair p₁ k a₁ → SMem p₁ g → SIsKPair p₂ k a₂ → SMem p₂ g → a₁ = a₂) ∧
  (∀ k : M, (∃ a p : M, SIsKPair p k a ∧ SMem p g) ↔ (SMem k n ∨ k = n)) ∧
  (∀ e s₀ p : M, SIsEmpty e → SIsPair s₀ x₀ x₀ → SIsKPair p e s₀ → SMem p g) ∧
  (∀ k sk a b p₁ p₂ : M,
    SMem k n → SIsSucc sk k →
    SIsKPair p₁ k a → SMem p₁ g → SIsKPair p₂ sk b → SMem p₂ g → SIsUnion b a)

lemma IsFO.stcAttempt {k : ℕ} (ix in_ ig : Fin k) :
    IsFO (L := setLang) (M := M) (fun xs => STCAttempt (xs ix) (xs in_) (xs ig)) := by
  have c1 : IsFO (L := setLang) (M := M) (fun xs : Fin k → M =>
      ∀ m a₁ a₂ p₁ p₂ : M,
        SIsKPair p₁ m a₁ → SMem p₁ (xs ig) → SIsKPair p₂ m a₂ → SMem p₂ (xs ig) → a₁ = a₂) := by
    let ig5 : Fin (k + 5) :=
      Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.castSucc ig))))
    let im : Fin (k + 5) := Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.last k))))
    let ia1 : Fin (k + 5) := Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.last (k + 1))))
    let ia2 : Fin (k + 5) := Fin.castSucc (Fin.castSucc (Fin.last (k + 2)))
    let ip1 : Fin (k + 5) := Fin.castSucc (Fin.last (k + 3))
    let ip2 : Fin (k + 5) := Fin.last (k + 4)
    exact (IsFO.all (M := M) (IsFO.all (IsFO.all (IsFO.all (IsFO.all
      (IsFO.imp (IsFO.skpair ip1 im ia1) (IsFO.imp (IsFO.smem ip1 ig5)
        (IsFO.imp (IsFO.skpair ip2 im ia2)
          (IsFO.imp (IsFO.smem ip2 ig5) (IsFO.eq ia1 ia2)))))))))).congr
      fun _ => by simp [ig5, im, ia1, ia2, ip1, ip2]
  have c2 : IsFO (L := setLang) (M := M) (fun xs : Fin k → M =>
      ∀ m : M, (∃ a p : M, SIsKPair p m a ∧ SMem p (xs ig)) ↔ (SMem m (xs in_) ∨ m = xs in_)) := by
    have hex : IsFO (L := setLang) (M := M) (fun ys : Fin (k + 1) → M =>
        ∃ a p : M, SIsKPair p (ys (Fin.last k)) a ∧ SMem p (ys (Fin.castSucc ig))) :=
      (IsFO.ex (M := M) (IsFO.ex (IsFO.and
        (IsFO.skpair (Fin.last (k + 2))
          (Fin.castSucc (Fin.castSucc (Fin.last k))) (Fin.castSucc (Fin.last (k + 1))))
        (IsFO.smem (Fin.last (k + 2)) (Fin.castSucc (Fin.castSucc (Fin.castSucc ig))))))).congr
        fun _ => by simp
    exact (IsFO.all (M := M) (IsFO.iff hex
      (IsFO.or (IsFO.smem (Fin.last k) (Fin.castSucc in_))
        (IsFO.eq (Fin.last k) (Fin.castSucc in_))))).congr fun _ => by simp
  have c3 : IsFO (L := setLang) (M := M) (fun xs : Fin k → M =>
      ∀ e s₀ p : M, SIsEmpty e → SIsPair s₀ (xs ix) (xs ix) →
        SIsKPair p e s₀ → SMem p (xs ig)) := by
    let ix3 : Fin (k + 3) := Fin.castSucc (Fin.castSucc (Fin.castSucc ix))
    let ig3 : Fin (k + 3) := Fin.castSucc (Fin.castSucc (Fin.castSucc ig))
    let ie : Fin (k + 3) := Fin.castSucc (Fin.castSucc (Fin.last k))
    let is0 : Fin (k + 3) := Fin.castSucc (Fin.last (k + 1))
    let ip : Fin (k + 3) := Fin.last (k + 2)
    exact (IsFO.all (M := M) (IsFO.all (IsFO.all
      (IsFO.imp (IsFO.sempty ie)
        (IsFO.imp ⟨fSIsPair is0 ix3 ix3, realize_fSIsPair is0 ix3 ix3⟩
          (IsFO.imp (IsFO.skpair ip ie is0) (IsFO.smem ip ig3))))))).congr
      fun _ => by simp [ix3, ig3, ie, is0, ip]
  have c4 : IsFO (L := setLang) (M := M) (fun xs : Fin k → M =>
      ∀ m sm a b p₁ p₂ : M, SMem m (xs in_) → SIsSucc sm m →
        SIsKPair p₁ m a → SMem p₁ (xs ig) → SIsKPair p₂ sm b → SMem p₂ (xs ig) →
        SIsUnion b a) := by
    let w6 : Fin k → Fin (k + 6) := fun j =>
      Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.castSucc j)))))
    let im : Fin (k + 6) :=
      Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.last k)))))
    let ism : Fin (k + 6) :=
      Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.last (k + 1)))))
    let ia : Fin (k + 6) := Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.last (k + 2))))
    let ib : Fin (k + 6) := Fin.castSucc (Fin.castSucc (Fin.last (k + 3)))
    let ip1 : Fin (k + 6) := Fin.castSucc (Fin.last (k + 4))
    let ip2 : Fin (k + 6) := Fin.last (k + 5)
    exact (IsFO.all (M := M) (IsFO.all (IsFO.all (IsFO.all (IsFO.all (IsFO.all
      (IsFO.imp (IsFO.smem im (w6 in_)) (IsFO.imp (IsFO.ssucc ism im)
        (IsFO.imp (IsFO.skpair ip1 im ia) (IsFO.imp (IsFO.smem ip1 (w6 ig))
          (IsFO.imp (IsFO.skpair ip2 ism ib) (IsFO.imp (IsFO.smem ip2 (w6 ig))
            (IsFO.sunion ib ia))))))))))))).congr
      fun _ => by simp [w6, im, ism, ia, ib, ip1, ip2]
  exact IsFO.and c1 (IsFO.and c2 (IsFO.and c3 c4))

lemma stc_attempt_step (hM : M ⊨ ZFC) {x₀ n sn g : M}
    (hn : SOrd n) (hsn : SIsSucc sn n) (hg : STCAttempt x₀ n g) :
    ∃ g' : M, STCAttempt x₀ sn g' := by
  rcases (hg.2.1 n).mpr (Or.inr rfl) with ⟨an, pn, hpn, hmpn⟩
  rcases zfc_union hM an with ⟨bn, hbn⟩
  rcases zfc_kpair hM sn bn with ⟨psn, hpsn⟩
  rcases zfc_pair hM psn psn with ⟨spsn, hspsn⟩
  rcases zfc_pair hM g spsn with ⟨pr, hpr⟩
  rcases zfc_union hM pr with ⟨g', hg'⟩
  have hmem : ∀ p : M, SMem p g' ↔ (SMem p g ∨ p = psn) := by
    intro p; rw [hg' p]
    constructor
    · rintro ⟨y, hy, hpy⟩
      rcases (hpr y).mp hy with rfl | rfl
      · exact Or.inl hpy
      · exact Or.inr (((hspsn p).mp hpy).elim id id)
    · rintro (hpg | rfl)
      · exact ⟨g, (hpr g).mpr (Or.inl rfl), hpg⟩
      · exact ⟨spsn, (hpr spsn).mpr (Or.inr rfl), (hspsn p).mpr (Or.inl rfl)⟩
  have hnot_sn : ∀ a p : M, SIsKPair p sn a → ¬ SMem p g := by
    intro a p hp hpg
    rcases (hg.2.1 sn).mp ⟨a, p, hp, hpg⟩ with h | h
    · exact smem_irrefl hM n (sord_trans hn ((hsn n).mpr (Or.inr rfl)) h)
    · exact smem_irrefl hM n (h ▸ (hsn n).mpr (Or.inr rfl))
  refine ⟨g', ?_, ?_, ?_, ?_⟩
  · intro k a₁ a₂ p₁ p₂ hp₁ hm₁ hp₂ hm₂
    rcases (hmem p₁).mp hm₁ with h₁ | rfl <;> rcases (hmem p₂).mp hm₂ with h₂ | rfl
    · exact hg.1 k a₁ a₂ p₁ p₂ hp₁ h₁ hp₂ h₂
    · rcases kpair_inj hp₂ hpsn with ⟨rfl, rfl⟩; exact False.elim (hnot_sn a₁ p₁ hp₁ h₁)
    · rcases kpair_inj hp₁ hpsn with ⟨rfl, rfl⟩; exact False.elim (hnot_sn a₂ p₂ hp₂ h₂)
    · exact (kpair_inj hp₁ hp₂).2
  · intro k
    constructor
    · rintro ⟨a, p, hp, hmp⟩
      rcases (hmem p).mp hmp with hpg | rfl
      · exact Or.inl ((hsn k).mpr ((hg.2.1 k).mp ⟨a, p, hp, hpg⟩))
      · exact Or.inr (kpair_inj hp hpsn).1
    · rintro (hksn | rfl)
      · rcases (hg.2.1 k).mpr ((hsn k).mp hksn) with ⟨a, p, hp, hpg⟩
        exact ⟨a, p, hp, (hmem p).mpr (Or.inl hpg)⟩
      · exact ⟨bn, psn, hpsn, (hmem psn).mpr (Or.inr rfl)⟩
  · intro e s₀ p he hs₀ hp
    exact (hmem p).mpr (Or.inl (hg.2.2.1 e s₀ p he hs₀ hp))
  · intro k sk a b p₁ p₂ hksn hsk hp₁ hm₁ hp₂ hm₂
    have hk_in : SMem k n ∨ k = n := (hsn k).mp hksn
    have hm₁g : SMem p₁ g := by
      rcases (hmem p₁).mp hm₁ with h | rfl
      · exact h
      · rcases kpair_inj hp₁ hpsn with ⟨rfl, _⟩
        exact False.elim (smem_irrefl hM k hksn)
    rcases hk_in with hkn | rfl
    · have hsk_ne : sk ≠ sn := by
        intro heq; subst heq
        rcases (hsk n).mp ((hsn n).mpr (Or.inr rfl)) with h | h
        · exact smem_irrefl hM n (sord_trans hn h hkn)
        · exact smem_irrefl hM n (h ▸ hkn)
      have hm₂g : SMem p₂ g := by
        rcases (hmem p₂).mp hm₂ with h | rfl
        · exact h
        · exact False.elim (hsk_ne (kpair_inj hp₂ hpsn).1)
      exact hg.2.2.2 k sk a b p₁ p₂ hkn hsk hp₁ hm₁g hp₂ hm₂g
    · have hsk_eq : sk = sn := zfc_ext hM fun z => (hsk z).trans (hsn z).symm
      subst hsk_eq
      have ha : a = an := hg.1 k a an p₁ pn hp₁ hm₁g hpn hmpn
      have hb : b = bn := by
        rcases (hmem p₂).mp hm₂ with h | rfl
        · exact False.elim (hnot_sn b p₂ hp₂ h)
        · exact (kpair_inj hp₂ hpsn).2
      subst ha; subst hb; exact hbn

lemma stc_attempt_exists (hM : M ⊨ ZFC) (x₀ n : M) (hn : SIsNat n) :
    ∃ g : M, STCAttempt x₀ n g := by
  by_contra hne
  rcases zfc_succ hM n with ⟨sn, hsn⟩
  have hsn_nat : SIsNat sn := sisnat_succ hM hn hsn
  have hfo : IsFO (L := setLang) (M := M) (k := 2)
      (fun xs => ¬ ∃ g : M, STCAttempt (xs 0) (xs 1) g) :=
    IsFO.not (IsFO.ex (IsFO.stcAttempt 0 1 2))
  rcases zfc_sep hM hfo (fun _ => x₀) sn with ⟨B, hB⟩
  rcases zfc_foundation hM B ⟨n, (hB n).mpr ⟨(hsn n).mpr (Or.inr rfl), by
    simpa [Fin.snoc] using hne⟩⟩ with ⟨m, hmB, hmmin⟩
  rcases (hB m).mp hmB with ⟨hmsn, hmno⟩
  simp only [Fin.snoc] at hmno
  have hmnat : SIsNat m := sisnat_of_mem hsn_nat hmsn
  rcases hmnat.2.1 with hem | ⟨k, hmk⟩
  · rcases zfc_pair hM x₀ x₀ with ⟨s₀, hs₀⟩
    rcases zfc_kpair hM m s₀ with ⟨p₀, hp₀⟩
    rcases zfc_pair hM p₀ p₀ with ⟨g₀, hg₀⟩
    apply hmno
    refine ⟨g₀, ?_, ?_, ?_, ?_⟩
    · intro k a₁ a₂ p₁ p₂ hp₁ hm₁ hp₂ hm₂
      have h1 : p₁ = p₀ := ((hg₀ p₁).mp hm₁).elim id id
      have h2 : p₂ = p₀ := ((hg₀ p₂).mp hm₂).elim id id
      subst h1; subst h2; exact (kpair_inj hp₁ hp₂).2
    · intro k
      constructor
      · rintro ⟨a, p, hp, hmp⟩
        have : p = p₀ := ((hg₀ p).mp hmp).elim id id
        subst this; exact Or.inr (kpair_inj hp hp₀).1
      · rintro (hkm | rfl)
        · exact False.elim (hem k hkm)
        · exact ⟨s₀, p₀, hp₀, (hg₀ p₀).mpr (Or.inl rfl)⟩
    · intro e s₀' p he hs₀' hp
      have he' : e = m := zfc_ext hM fun z => ⟨fun h => False.elim (he z h),
        fun h => False.elim (hem z h)⟩
      have hs' : s₀' = s₀ := zfc_ext hM fun z => (hs₀' z).trans (hs₀ z).symm
      subst he'; subst hs'
      exact (hg₀ p).mpr (Or.inl (kpair_ext hM hp hp₀))
    · intro k _ _ _ _ _ hkm; exact False.elim (hem k hkm)
  · have hkm : SMem k m := (hmk k).mpr (Or.inr rfl)
    have hksn : SMem k sn := sord_trans hsn_nat.1 hkm hmsn
    have hkg : ∃ g : M, STCAttempt x₀ k g := by
      by_contra hkno
      exact hmmin k ⟨(hB k).mpr ⟨hksn, by simpa [Fin.snoc] using hkno⟩, hkm⟩
    rcases hkg with ⟨g, hg⟩
    exact hmno (stc_attempt_step hM (sisnat_of_mem hmnat hkm).1 hmk hg)

lemma stc_attempt_unique (hM : M ⊨ ZFC) {x₀ n g₁ g₂ : M}
    (hn : SIsNat n) (hg₁ : STCAttempt x₀ n g₁) (hg₂ : STCAttempt x₀ n g₂)
    {a₁ a₂ p₁ p₂ : M} (hp₁ : SIsKPair p₁ n a₁) (hm₁ : SMem p₁ g₁)
    (hp₂ : SIsKPair p₂ n a₂) (hm₂ : SMem p₂ g₂) : a₁ = a₂ := by
  by_contra hne
  rcases zfc_succ hM n with ⟨sn, hsn⟩
  have hsn_nat : SIsNat sn := sisnat_succ hM hn hsn
  have hfo : IsFO (L := setLang) (M := M) (k := 3)
      (fun xs => ∃ b₁ b₂ q₁ q₂ : M,
        SIsKPair q₁ (xs 2) b₁ ∧ SMem q₁ (xs 0) ∧
        SIsKPair q₂ (xs 2) b₂ ∧ SMem q₂ (xs 1) ∧ b₁ ≠ b₂) :=
    IsFO.ex (IsFO.ex (IsFO.ex (IsFO.ex
      (IsFO.and (IsFO.skpair 5 2 3) (IsFO.and (IsFO.smem 5 0)
        (IsFO.and (IsFO.skpair 6 2 4) (IsFO.and (IsFO.smem 6 1) (IsFO.not (IsFO.eq 3 4)))))))))
  rcases zfc_sep hM hfo (pair2 g₁ g₂) sn with ⟨B, hB⟩
  rcases zfc_foundation hM B ⟨n, (hB n).mpr ⟨(hsn n).mpr (Or.inr rfl),
    ⟨a₁, a₂, p₁, p₂, hp₁, hm₁, hp₂, hm₂, hne⟩⟩⟩ with ⟨m, hmB, hmmin⟩
  rcases (hB m).mp hmB with ⟨hmsn, b₁, b₂, q₁, q₂, hq₁, hmq₁, hq₂, hmq₂, hbne⟩
  have hmnat : SIsNat m := sisnat_of_mem hsn_nat hmsn
  rcases hmnat.2.1 with hem | ⟨k, hmk⟩
  · rcases zfc_pair hM x₀ x₀ with ⟨s₀, hs₀⟩
    rcases zfc_kpair hM m s₀ with ⟨q₀, hq₀⟩
    have h1 : b₁ = s₀ := hg₁.1 m b₁ s₀ q₁ q₀ hq₁ hmq₁ hq₀ (hg₁.2.2.1 m s₀ q₀ hem hs₀ hq₀)
    have h2 : b₂ = s₀ := hg₂.1 m b₂ s₀ q₂ q₀ hq₂ hmq₂ hq₀ (hg₂.2.2.1 m s₀ q₀ hem hs₀ hq₀)
    exact hbne (h1.trans h2.symm)
  · have hkm : SMem k m := (hmk k).mpr (Or.inr rfl)
    have hkn : SMem k n := by
      rcases (hsn m).mp hmsn with hmn | rfl
      · exact sord_trans hn.1 hkm hmn
      · exact hkm
    rcases (hg₁.2.1 k).mpr (Or.inl hkn) with ⟨c₁, r₁, hr₁, hmr₁⟩
    rcases (hg₂.2.1 k).mpr (Or.inl hkn) with ⟨c₂, r₂, hr₂, hmr₂⟩
    have hc : c₁ = c₂ := by
      by_contra hcne
      exact hmmin k ⟨(hB k).mpr ⟨(hsn k).mpr (Or.inl hkn),
        ⟨c₁, c₂, r₁, r₂, hr₁, hmr₁, hr₂, hmr₂, hcne⟩⟩, hkm⟩
    subst hc
    have hu₁ := hg₁.2.2.2 k m c₁ b₁ r₁ q₁ hkn hmk hr₁ hmr₁ hq₁ hmq₁
    have hu₂ := hg₂.2.2.2 k m c₁ b₂ r₂ q₂ hkn hmk hr₂ hmr₂ hq₂ hmq₂
    exact hbne (zfc_ext hM fun z => (hu₁ z).trans (hu₂ z).symm)

lemma zfc_trans_closure (hM : M ⊨ ZFC) (x₀ : M) :
    ∃ T : M, SMem x₀ T ∧ ∀ x y : M, SMem x T → SMem y x → SMem y T := by
  rcases zfc_infinity hM with ⟨w, ⟨e₀, he₀, he₀w⟩, hwstep⟩
  rcases zfc_sep hM (n := 0) (IsFO.snat 0) default w with ⟨om, hom⟩
  have hom_nat : ∀ n : M, SMem n om → SIsNat n := fun n hn =>
    by simpa [Fin.snoc] using ((hom n).mp hn).2
  have he₀_om : SMem e₀ om := (hom e₀).mpr ⟨he₀w, by simpa [Fin.snoc] using sisnat_empty he₀⟩
  have hom_step : ∀ n : M, SMem n om → ∃ sn : M, SIsSucc sn n ∧ SMem sn om := by
    intro n hn
    rcases hwstep n ((hom n).mp hn).1 with ⟨sn, hsn, hsnw⟩
    exact ⟨sn, hsn, (hom sn).mpr ⟨hsnw, by
      simpa [Fin.snoc] using sisnat_succ hM (hom_nat n hn) hsn⟩⟩
  have hfo : IsFO (L := setLang) (M := M) (k := 3)
      (fun xs => ∃ g p : M, STCAttempt (xs 0) (xs 1) g ∧ SIsKPair p (xs 1) (xs 2) ∧ SMem p g) :=
    IsFO.ex (IsFO.ex (IsFO.and (IsFO.stcAttempt 0 1 3)
      (IsFO.and (IsFO.skpair 4 1 2) (IsFO.smem 4 3))))
  rcases zfc_rep hM (n := 1) hfo (fun _ => x₀) om (fun n hn => by
    have hnn : SIsNat n := hom_nat n hn
    rcases stc_attempt_exists hM x₀ n hnn with ⟨g, hg⟩
    rcases (hg.2.1 n).mpr (Or.inr rfl) with ⟨a, p, hp, hpg⟩
    refine ⟨a, ⟨g, p, hg, hp, hpg⟩, fun a' ha' => ?_⟩
    rcases ha' with ⟨g', p', hg', hp', hpg'⟩
    exact stc_attempt_unique hM hnn hg' hg hp' hpg' hp hpg) with ⟨F, hF⟩
  rcases zfc_union hM F with ⟨T, hT⟩
  refine ⟨T, ?_, ?_⟩
  · rcases stc_attempt_exists hM x₀ e₀ (sisnat_empty he₀) with ⟨g₀, hg₀⟩
    rcases zfc_pair hM x₀ x₀ with ⟨s₀, hs₀⟩
    rcases zfc_kpair hM e₀ s₀ with ⟨p₀, hp₀⟩
    have hmp₀ := hg₀.2.2.1 e₀ s₀ p₀ he₀ hs₀ hp₀
    have hs₀F : SMem s₀ F := (hF s₀).mpr ⟨e₀, he₀_om, ⟨g₀, p₀, hg₀, hp₀, hmp₀⟩⟩
    exact (hT x₀).mpr ⟨s₀, hs₀F, (hs₀ x₀).mpr (Or.inl rfl)⟩
  · intro x y hxT hyx
    rcases (hT x).mp hxT with ⟨a, haF, hxa⟩
    rcases (hF a).mp haF with ⟨n, hnom, hna⟩
    have hna' : ∃ g p : M, STCAttempt x₀ n g ∧ SIsKPair p n a ∧ SMem p g := by
      simpa [Fin.snoc] using hna
    rcases hna' with ⟨g, p, hg, hp, hpg⟩
    rcases hom_step n hnom with ⟨sn, hsn, hsnom⟩
    rcases stc_attempt_step hM (hom_nat n hnom).1 hsn hg with ⟨g', hg'⟩
    rcases (hg'.2.1 sn).mpr (Or.inr rfl) with ⟨b, q, hq, hqg'⟩
    rcases (hg'.2.1 n).mpr (Or.inl ((hsn n).mpr (Or.inr rfl))) with ⟨a', p', hp', hp'g'⟩
    have hub : SIsUnion b a' :=
      hg'.2.2.2 n sn a' b p' q ((hsn n).mpr (Or.inr rfl)) hsn hp' hp'g' hq hqg'
    have hfoR : IsFO (L := setLang) (M := M) (k := 2)
        (fun xs => ∃ k c : M, (SMem k (xs 0) ∨ k = xs 0) ∧ SIsKPair (xs 1) k c) :=
      IsFO.ex (IsFO.ex (IsFO.and (IsFO.or (IsFO.smem 2 0) (IsFO.eq 2 0)) (IsFO.skpair 1 2 3)))
    rcases zfc_sep hM hfoR (fun _ => n) g' with ⟨gr, hgr⟩
    have hgr_att : STCAttempt x₀ n gr := by
      refine ⟨fun k c₁ c₂ r₁ r₂ hr₁ hm₁ hr₂ hm₂ =>
        hg'.1 k c₁ c₂ r₁ r₂ hr₁ ((hgr r₁).mp hm₁).1 hr₂ ((hgr r₂).mp hm₂).1,
        fun k => ⟨fun ⟨c, r, hr, hmr⟩ => by
          rcases (by simpa [Fin.snoc] using ((hgr r).mp hmr).2 :
            ∃ k' c' : M, (SMem k' n ∨ k' = n) ∧ SIsKPair r k' c') with ⟨k', c', hk', hr'⟩
          exact (kpair_inj hr hr').1 ▸ hk',
          fun hk => by
            rcases (hg'.2.1 k).mpr (Or.inl ((hsn k).mpr hk)) with ⟨c, r, hr, hmr⟩
            exact ⟨c, r, hr, (hgr r).mpr ⟨hmr, ⟨k, c, hk, hr⟩⟩⟩⟩,
        fun e s₀ r he hs₀ hr => (hgr r).mpr ⟨hg'.2.2.1 e s₀ r he hs₀ hr, by
          have hen : SMem e n ∨ e = n := by
            rcases sord_trichotomy hM (sord_empty he) (hom_nat n hnom).1 with h | h | h
            · exact Or.inl h
            · exact Or.inr h
            · exact False.elim (he n h)
          exact ⟨e, s₀, hen, hr⟩⟩,
        fun k sk c d r₁ r₂ hkn hsk hr₁ hm₁ hr₂ hm₂ =>
          hg'.2.2.2 k sk c d r₁ r₂ ((hsn k).mpr (Or.inl hkn)) hsk
            hr₁ ((hgr r₁).mp hm₁).1 hr₂ ((hgr r₂).mp hm₂).1⟩
    have hp'gr : SMem p' gr := (hgr p').mpr ⟨hp'g', ⟨n, a', Or.inr rfl, hp'⟩⟩
    have haeq : a' = a := stc_attempt_unique hM (hom_nat n hnom) hgr_att hg hp' hp'gr hp hpg
    subst haeq
    have hbF : SMem b F := (hF b).mpr ⟨sn, hsnom, ⟨g', q, hg', hq, hqg'⟩⟩
    exact (hT y).mpr ⟨b, hbF, (hub y).mpr ⟨x, hxa, hyx⟩⟩

lemma zfc_rank_exists (hM : M ⊨ ZFC) (x₀ : M) : ∃ α : M, SRank x₀ α := by
  by_contra hno
  rcases zfc_trans_closure hM x₀ with ⟨T, hx₀T, hTtr⟩
  rcases zfc_sep hM (n := 0) (IsFO.not (IsFO.ex (IsFO.srank 0 1))) default T with ⟨B, hB⟩
  rcases zfc_foundation hM B ⟨x₀, (hB x₀).mpr ⟨hx₀T, by simpa [Fin.snoc] using hno⟩⟩
    with ⟨x, hxB, hxmin⟩
  rcases (hB x).mp hxB with ⟨hxT, hxno⟩
  simp only [Fin.snoc] at hxno
  have hq_rank : ∀ q : M, SMem q x → ∃ γ : M, SRank q γ := by
    intro q hqx
    by_contra hqno
    exact hxmin q ⟨(hB q).mpr ⟨hTtr x q hxT hqx, by simpa [Fin.snoc] using hqno⟩, hqx⟩
  rcases zfc_rep hM (n := 0) (IsFO.srank 0 1) default x (fun q hqx => by
    rcases hq_rank q hqx with ⟨γ, hγ⟩
    exact ⟨γ, by simpa [Fin.snoc] using hγ, fun γ' hγ' =>
      srank_unique hM (by simpa [Fin.snoc] using hγ') hγ⟩) with ⟨R, hR⟩
  have hR_ord : ∀ γ : M, SMem γ R → SOrd γ := by
    intro γ hγR
    rcases (hR γ).mp hγR with ⟨q, _, hqγ⟩
    exact srank_ord (by simpa [Fin.snoc] using hqγ : SRank q γ)
  rcases sord_sup hM R hR_ord with ⟨αx, hαx_ord, hαx_gt, hαx_min⟩
  rcases zfc_sep hM (n := 0) (IsFO.ex (IsFO.srank 0 1)) default T with ⟨D, hD⟩
  have hfoPair : IsFO (L := setLang) (M := M) (k := 2)
      (fun xs => ∃ β : M, SRank (xs 0) β ∧ SIsKPair (xs 1) (xs 0) β) :=
    IsFO.ex (IsFO.and (IsFO.srank 0 2) (IsFO.skpair 1 0 2))
  rcases zfc_rep hM (n := 0) hfoPair default D (fun z hzD => by
    have hz : ∃ β : M, SRank z β := by simpa [Fin.snoc] using ((hD z).mp hzD).2
    rcases hz with ⟨β, hβ⟩
    rcases zfc_kpair hM z β with ⟨p, hp⟩
    refine ⟨p, by simpa [Fin.snoc] using ⟨β, hβ, hp⟩, fun p' hp' => ?_⟩
    rcases (by simpa [Fin.snoc] using hp' : ∃ β' : M, SRank z β' ∧ SIsKPair p' z β')
      with ⟨β', hβ', hp''⟩
    have : β' = β := srank_unique hM hβ' hβ
    subst this; exact kpair_ext hM hp'' hp) with ⟨f₀, hf₀⟩
  rcases zfc_kpair hM x αx with ⟨px, hpx⟩
  rcases zfc_pair hM px px with ⟨spx, hspx⟩
  rcases zfc_pair hM f₀ spx with ⟨pr, hpr⟩
  rcases zfc_union hM pr with ⟨fx, hfx⟩
  have hmem_fx : ∀ p : M, SMem p fx ↔
      (∃ z β : M, SMem z T ∧ SRank z β ∧ SIsKPair p z β) ∨ p = px := by
    intro p; rw [hfx p]
    constructor
    · rintro ⟨y, hy, hpy⟩
      rcases (hpr y).mp hy with rfl | rfl
      · rcases (hf₀ p).mp hpy with ⟨z, hzD, hzp⟩
        rcases (by simpa [Fin.snoc] using hzp : ∃ β : M, SRank z β ∧ SIsKPair p z β)
          with ⟨β, hβ, hp⟩
        exact Or.inl ⟨z, β, ((hD z).mp hzD).1, hβ, hp⟩
      · exact Or.inr (((hspx p).mp hpy).elim id id)
    · rintro (⟨z, β, hzT, hβ, hp⟩ | rfl)
      · exact ⟨f₀, (hpr f₀).mpr (Or.inl rfl), (hf₀ p).mpr
          ⟨z, (hD z).mpr ⟨hzT, by simpa [Fin.snoc] using ⟨β, hβ⟩⟩,
            by simpa [Fin.snoc] using ⟨β, hβ, hp⟩⟩⟩
      · exact ⟨spx, (hpr spx).mpr (Or.inr rfl), (hspx p).mpr (Or.inl rfl)⟩
  have hpair_fx : ∀ {z b p : M}, SIsKPair p z b → SMem p fx →
      (SMem z T ∧ SRank z b) ∨ (z = x ∧ b = αx) := by
    intro z b p hp hmp
    rcases (hmem_fx p).mp hmp with ⟨z', β', hz'T, hβ', hp'⟩ | rfl
    · rcases kpair_inj hp hp' with ⟨rfl, rfl⟩; exact Or.inl ⟨hz'T, hβ'⟩
    · exact Or.inr (kpair_inj hp hpx)
  have hsub_rank : ∀ {z b q : M}, SRank z b → SMem q z →
      ∃ c : M, SRank q c ∧ SMem c b := by
    intro z b q ⟨g, p, hg, hp, hpg⟩ hqz
    rcases hg.2.1 z b p q hp hpg hqz with ⟨c, r, hr, hrg⟩
    exact ⟨c, ⟨g, r, hg, hr, hrg⟩, (hg.2.2 z b p hp hpg).2.1 q c r hqz hr hrg⟩
  have hfx_wit : SRankWitness fx := by
    refine ⟨?_, ?_, ?_⟩
    · intro z b₁ b₂ p₁ p₂ hp₁ hm₁ hp₂ hm₂
      rcases hpair_fx hp₁ hm₁ with ⟨_, h₁⟩ | ⟨rfl, rfl⟩ <;>
        rcases hpair_fx hp₂ hm₂ with ⟨_, h₂⟩ | ⟨heq, rfl⟩
      · exact srank_unique hM h₁ h₂
      · exact False.elim (hxno ⟨b₁, heq ▸ h₁⟩)
      · exact False.elim (hxno ⟨b₂, h₂⟩)
      · rfl
    · intro z b p q hp hmp hqz
      rcases hpair_fx hp hmp with ⟨hzT, hzb⟩ | ⟨rfl, rfl⟩
      · rcases hsub_rank hzb hqz with ⟨c, hqc, _⟩
        rcases zfc_kpair hM q c with ⟨r, hr⟩
        exact ⟨c, r, hr, (hmem_fx r).mpr (Or.inl ⟨q, c, hTtr z q hzT hqz, hqc, hr⟩)⟩
      · rcases hq_rank q hqz with ⟨c, hqc⟩
        rcases zfc_kpair hM q c with ⟨r, hr⟩
        exact ⟨c, r, hr, (hmem_fx r).mpr (Or.inl ⟨q, c, hTtr z q hxT hqz, hqc, hr⟩)⟩
    · intro z b p hp hmp
      rcases hpair_fx hp hmp with ⟨hzT, hzb⟩ | ⟨rfl, rfl⟩
      · rcases hzb with ⟨g, pg, hg, hpg, hmpg⟩
        rcases hg.2.2 z b pg hpg hmpg with ⟨hbo, hblt, hbmin⟩
        refine ⟨hbo, fun q c r hqz hr hmr => ?_, fun d hdo hd => hbmin d hdo fun q c r hqz hr hmr => ?_⟩
        · rcases hpair_fx hr hmr with ⟨_, hqc⟩ | ⟨rfl, rfl⟩
          · rcases hg.2.1 z b pg q hpg hmpg hqz with ⟨c', r', hr', hmr'⟩
            have : c = c' := srank_unique hM hqc ⟨g, r', hg, hr', hmr'⟩
            exact this ▸ hblt q c' r' hqz hr' hmr'
          · rcases hg.2.1 z b pg q hpg hmpg hqz with ⟨c', r', hr', hmr'⟩
            exact False.elim (hxno ⟨c', g, r', hg, hr', hmr'⟩)
        · have hqc : SRank q c := ⟨g, r, hg, hr, hmr⟩
          rcases zfc_kpair hM q c with ⟨rf, hrf⟩
          exact hd q c rf hqz hrf ((hmem_fx rf).mpr (Or.inl ⟨q, c, hTtr z q hzT hqz, hqc, hrf⟩))
      · refine ⟨hαx_ord, fun q c r hqz hr hmr => ?_, fun d hdo hd => hαx_min d hdo fun c hcR => ?_⟩
        · rcases hpair_fx hr hmr with ⟨_, hqc⟩ | ⟨rfl, rfl⟩
          · exact hαx_gt c ((hR c).mpr ⟨q, hqz, by simpa [Fin.snoc] using hqc⟩)
          · exact False.elim (smem_irrefl hM q hqz)
        · rcases (hR c).mp hcR with ⟨q, hqz, hqc⟩
          have hqc' : SRank q c := by simpa [Fin.snoc] using hqc
          rcases zfc_kpair hM q c with ⟨rf, hrf⟩
          exact hd q c rf hqz hrf ((hmem_fx rf).mpr (Or.inl ⟨q, c, hTtr z q hxT hqz, hqc', hrf⟩))
  exact hxno ⟨αx, fx, px, hfx_wit, hpx, (hmem_fx px).mpr (Or.inr rfl)⟩

lemma srank_spec (hM : M ⊨ ZFC) (x : M) :
    ∀ {α : M}, SRank x α →
      SOrd α ∧ (∀ q γ : M, SMem q x → SRank q γ → SMem γ α) ∧
      (∀ δ : M, SOrd δ → (∀ q γ : M, SMem q x → SRank q γ → SMem γ δ) →
        SMem α δ ∨ α = δ) := by
  intro α ⟨f, p, hf, hp, hmp⟩
  rcases hf.2.2 x α p hp hmp with ⟨ho, hlt, hmin⟩
  refine ⟨ho, fun q γ hqx hqγ => ?_, fun δ hδ hle => hmin δ hδ fun q γ r hqx hr hmr =>
    hle q γ hqx ⟨f, r, hf, hr, hmr⟩⟩
  rcases hf.2.1 x α p q hp hmp hqx with ⟨γ', r, hr, hmr⟩
  have : γ = γ' := srank_unique hM hqγ ⟨f, r, hf, hr, hmr⟩
  exact this ▸ hlt q γ' r hqx hr hmr

lemma srank_of_sord (hM : M ⊨ ZFC) {α : M} (hα : SOrd α) : SRank α α := by
  by_contra hno
  rcases zfc_succ hM α with ⟨sα, hsα⟩
  have hsα_ord : SOrd sα := sord_succ hM hα hsα
  rcases zfc_sep hM (n := 0) (IsFO.not (IsFO.srank 0 0)) default sα with ⟨B, hB⟩
  rcases zfc_foundation hM B ⟨α, (hB α).mpr ⟨(hsα α).mpr (Or.inr rfl), by
    simpa [Fin.snoc] using hno⟩⟩ with ⟨β, hβB, hβmin⟩
  rcases (hB β).mp hβB with ⟨hβs, hβno⟩
  simp only [Fin.snoc] at hβno
  have hβ_ord : SOrd β := sord_of_mem hsα_ord hβs
  rcases zfc_rank_exists hM β with ⟨r, hr⟩
  rcases srank_spec hM β hr with ⟨_, hlt, hmin⟩
  have hih : ∀ q : M, SMem q β → SRank q q := fun q hq => by
    by_contra hqn
    exact hβmin q ⟨(hB q).mpr ⟨sord_trans hsα_ord hq hβs, by simpa [Fin.snoc] using hqn⟩, hq⟩
  have hle : SMem r β ∨ r = β := hmin β hβ_ord fun q γ hq hqγ =>
    (srank_unique hM hqγ (hih q hq)) ▸ hq
  rcases hle with hrb | rfl
  · exact smem_irrefl hM r (hlt r r hrb (hih r hrb))
  · exact hβno hr

/-- Existence of the cumulative stage `V_{α+1} = {q : rank(q) ≤ α}` in `ZFC`. -/
lemma zfc_stage_exists (hM : M ⊨ ZFC) {α : M} (hα : SOrd α) :
    ∃ V : M, ∀ q : M, SMem q V ↔ ∃ γ : M, SRank q γ ∧ (SMem γ α ∨ γ = α) := by
  have hleFO : ∀ {k : ℕ} (iq iβ : Fin k), IsFO (L := setLang) (M := M)
      (fun xs : Fin k → M => ∃ γ : M, SRank (xs iq) γ ∧ (SMem γ (xs iβ) ∨ γ = xs iβ)) :=
    fun {k} iq iβ => (IsFO.ex (M := M) (IsFO.and (IsFO.srank (Fin.castSucc iq) (Fin.last k))
      (IsFO.or (IsFO.smem (Fin.last k) (Fin.castSucc iβ))
        (IsFO.eq (Fin.last k) (Fin.castSucc iβ))))).congr fun _ => by simp
  have hstageFO : ∀ {k : ℕ} (iβ iV : Fin k), IsFO (L := setLang) (M := M)
      (fun xs : Fin k → M =>
        ∀ q : M, SMem q (xs iV) ↔ ∃ γ : M, SRank q γ ∧ (SMem γ (xs iβ) ∨ γ = xs iβ)) :=
    fun {k} iβ iV => (IsFO.all (M := M) (IsFO.iff (IsFO.smem (Fin.last k) (Fin.castSucc iV))
      (hleFO (Fin.last k) (Fin.castSucc iβ)))).congr fun _ => by simp
  by_contra hno
  rcases zfc_succ hM α with ⟨sα, hsα⟩
  have hsα_ord : SOrd sα := sord_succ hM hα hsα
  rcases zfc_sep hM (n := 0) (IsFO.not (IsFO.ex (hstageFO 0 1))) default sα with ⟨B, hB⟩
  rcases zfc_foundation hM B ⟨α, (hB α).mpr ⟨(hsα α).mpr (Or.inr rfl), by
    simpa [Fin.snoc] using hno⟩⟩ with ⟨β, hβB, hβmin⟩
  rcases (hB β).mp hβB with ⟨hβs, hβno⟩
  simp only [Fin.snoc] at hβno
  have hβ_ord : SOrd β := sord_of_mem hsα_ord hβs
  have hih : ∀ δ : M, SMem δ β →
      ∃ V : M, ∀ q : M, SMem q V ↔ ∃ γ : M, SRank q γ ∧ (SMem γ δ ∨ γ = δ) := by
    intro δ hδ
    by_contra hδn
    exact hβmin δ ⟨(hB δ).mpr ⟨sord_trans hsα_ord hδ hβs, by simpa [Fin.snoc] using hδn⟩, hδ⟩
  rcases zfc_rep hM (n := 0) (hstageFO 0 1) default β (fun δ hδ => by
    rcases hih δ hδ with ⟨V, hV⟩
    exact ⟨V, hV, fun V' hV' => zfc_ext hM fun q => (hV' q).trans (hV q).symm⟩) with ⟨F, hF⟩
  rcases zfc_union hM F with ⟨U, hU⟩
  rcases zfc_powerset hM U with ⟨P, hP⟩
  apply hβno
  refine ⟨P, fun q => (hP q).trans ?_⟩
  have hmem_U : ∀ w : M, SMem w U ↔ ∃ γ : M, SRank w γ ∧ SMem γ β := by
    intro w; rw [hU w]
    constructor
    · rintro ⟨V, hVF, hwV⟩
      rcases (hF V).mp hVF with ⟨δ, hδβ, hδV⟩
      have hV' : ∀ q, SMem q V ↔ ∃ γ, SRank q γ ∧ (SMem γ δ ∨ γ = δ) := by
        simpa [Fin.snoc] using hδV
      rcases (hV' w).mp hwV with ⟨γ, hwγ, hγδ | rfl⟩
      · exact ⟨γ, hwγ, sord_trans hβ_ord hγδ hδβ⟩
      · exact ⟨γ, hwγ, hδβ⟩
    · rintro ⟨γ, hwγ, hγβ⟩
      rcases hih γ hγβ with ⟨V, hV⟩
      exact ⟨V, (hF V).mpr ⟨γ, hγβ, by simpa [Fin.snoc] using hV⟩,
        (hV w).mpr ⟨γ, hwγ, Or.inr rfl⟩⟩
  constructor
  · intro hq
    rcases zfc_rank_exists hM q with ⟨rq, hrq⟩
    refine ⟨rq, hrq, (srank_spec hM q hrq).2.2 β hβ_ord fun w γ hwq hwγ => ?_⟩
    rcases (hmem_U w).mp (hq w hwq) with ⟨γ', hwγ', hγ'β⟩
    exact (srank_unique hM hwγ hwγ') ▸ hγ'β
  · rintro ⟨rq, hrq, hrqβ⟩ w hwq
    rcases zfc_rank_exists hM w with ⟨rw_, hrw⟩
    have hlt : SMem rw_ rq := (srank_spec hM q hrq).2.1 w rw_ hwq hrw
    refine (hmem_U w).mpr ⟨rw_, hrw, ?_⟩
    rcases hrqβ with h | rfl
    · exact sord_trans hβ_ord hlt h
    · exact hlt

end ZFCModel

/-! ### Part 4: Developing `OPTheory` and interpreting `ZFC` in `OPTheory` -/

def OPred {N : Type u} [opLang.Structure N] (P x : N) : Prop :=
  Language.Structure.RelMap (L := opLang) (n := 2) () (pair2 P x)

def OXi {N : Type u} [opLang.Structure N] (P : N) : N :=
  Language.Structure.funMap (L := opLang) (n := 1) () (fun _ => P)

section OPModel

variable {N : Type u} [opLang.Structure N]

def OSub (Q P : N) : Prop := ∀ x : N, OPred Q x → OPred P x
def OSSub (Q P : N) : Prop := OSub Q P ∧ P ≠ Q
def OCoPred (Q P : N) : Prop := ∀ x : N, OPred Q x ↔ OPred P x
def OPreord (α : N) : Prop :=
  ∀ β : N, OPred α β → OSSub β α ∧ ∀ γ : N, OPred β γ → OSSub γ β
def OExt (α : N) : Prop := ∀ γ : N, OCoPred γ α → γ = α
def OOrd (α : N) : Prop := OPreord α ∧ OExt α
def OLt (α β : N) : Prop := OOrd α ∧ OOrd β ∧ OPred β α
def OLe (α β : N) : Prop := OLt α β ∨ (OOrd α ∧ OOrd β ∧ α = β)

lemma realize_fXi {k : ℕ} {v : Empty → N} (t : opLang.Term (Empty ⊕ Fin k)) (xs : Fin k → N) :
    (fXi t).realize (Sum.elim v xs) = OXi (t.realize (Sum.elim v xs)) := rfl

lemma realize_fPred {k : ℕ} {v : Empty → N}
    (t₁ t₂ : opLang.Term (Empty ⊕ Fin k)) (xs : Fin k → N) :
    (fPred t₁ t₂).Realize v xs ↔
      OPred (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) := by
  change Language.Structure.RelMap (L := opLang) (n := 2) ()
      ((Term.realize (Sum.elim v xs)) ∘ pair2 t₁ t₂) ↔ _
  rw [pair2_comp]; rfl

lemma realize_fCoPred {k : ℕ} {v : Empty → N}
    (t₁ t₂ : opLang.Term (Empty ⊕ Fin k)) (xs : Fin k → N) :
    (fCoPred t₁ t₂).Realize v xs ↔
      OCoPred (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) := by
  simp [fCoPred, OCoPred, realize_fPred, realize_wkTerm, realize_bv]

lemma realize_fSSub {k : ℕ} {v : Empty → N}
    (t₁ t₂ : opLang.Term (Empty ⊕ Fin k)) (xs : Fin k → N) :
    (fSSub t₁ t₂).Realize v xs ↔
      OSSub (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) := by
  simp [fSSub, fSub, OSSub, OSub, realize_fPred, realize_wkTerm, realize_bv]

lemma realize_fOrd {k : ℕ} {v : Empty → N}
    (t : opLang.Term (Empty ⊕ Fin k)) (xs : Fin k → N) :
    (fOrd t).Realize v xs ↔ OOrd (t.realize (Sum.elim v xs)) := by
  simp [fOrd, fPreord, fExt, OOrd, OPreord, OExt, realize_fPred, realize_fSSub,
    realize_fCoPred, realize_wkTerm, realize_bv]

lemma realize_fOrdLt {k : ℕ} {v : Empty → N}
    (t₁ t₂ : opLang.Term (Empty ⊕ Fin k)) (xs : Fin k → N) :
    (fOrdLt t₁ t₂).Realize v xs ↔
      OLt (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) := by
  simp [fOrdLt, OLt, realize_fOrd, realize_fPred]

lemma realize_fOrdLe {k : ℕ} {v : Empty → N}
    (t₁ t₂ : opLang.Term (Empty ⊕ Fin k)) (xs : Fin k → N) :
    (fOrdLe t₁ t₂).Realize v xs ↔
      OLe (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) := by
  simp [fOrdLe, OLe, realize_fOrdLt, realize_fOrd]

lemma opt_mem_base (σ : opLang.Sentence)
    (h : σ ∈ ({opOrders, opOrdering, opInfinity, opExtensionality, opChoice} :
      Set opLang.Sentence)) (hN : N ⊨ OPTheory) : N ⊨ σ :=
  have hmem : σ ∈ OPTheory := Or.inl (Or.inl h)
  Theory.Model.realize_of_mem σ hmem

lemma opt_ext (hN : N ⊨ OPTheory) {P Q : N} (h : ∀ x : N, OPred P x ↔ OPred Q x) : P = Q := by
  have hs := opt_mem_base opExtensionality (by simp) hN
  simp only [opExtensionality, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, realize_fCoPred, vEq, BoundedFormula.realize_bdEqual,
    realize_bv] at hs
  exact hs P Q (fun x => by simpa [Fin.snoc] using h x)

lemma opt_ordering (hN : N ⊨ OPTheory) (P : N) :
    OOrd (OXi P) ∧ (∀ q : N, OPred P q → OLt (OXi q) (OXi P)) ∧
      ∀ α : N, OOrd α → (∀ q : N, OPred P q → OLt (OXi q) α) → OLe (OXi P) α := by
  have hs := opt_mem_base opOrdering (by simp) hN
  simp only [opOrdering, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_inf, BoundedFormula.realize_imp, realize_fOrd, realize_fOrdLt,
    realize_fOrdLe, realize_fPred, realize_fXi, realize_bv] at hs
  rcases hs P with ⟨h1, h2, h3⟩
  refine ⟨by simpa [Fin.snoc] using h1,
    fun q hq => by simpa [Fin.snoc] using h2 q (by simpa [Fin.snoc] using hq),
    fun α hα hall => by
      simpa [Fin.snoc] using h3 α ⟨by simpa [Fin.snoc] using hα,
        fun q hq => by simpa [Fin.snoc] using hall q (by simpa [Fin.snoc] using hq)⟩⟩

lemma opt_infinity (hN : N ⊨ OPTheory) :
    ∃ lam : N, OOrd lam ∧ (∃ e : N, (∀ x : N, ¬ OPred e x) ∧ OLt e lam) ∧
      ∀ α : N, OLt α lam → ∃ β : N, OLt α β ∧ OLt β lam := by
  have hs := opt_mem_base opInfinity (by simp) hN
  simp only [opInfinity, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_all, BoundedFormula.realize_inf, BoundedFormula.realize_imp,
    BoundedFormula.realize_not, realize_fOrd, realize_fOrdLt, realize_fPred, realize_bv] at hs
  rcases hs with ⟨lam, hlo, ⟨e, he, hel⟩, hst⟩
  refine ⟨lam, by simpa [Fin.snoc] using hlo,
    ⟨e, fun x => by simpa [Fin.snoc] using he x, by simpa [Fin.snoc] using hel⟩,
    fun α hα => ?_⟩
  rcases hst α (by simpa [Fin.snoc] using hα) with ⟨β, h1, h2⟩
  exact ⟨β, by simpa [Fin.snoc] using h1, by simpa [Fin.snoc] using h2⟩

lemma opt_choice (hN : N ⊨ OPTheory) (A : N)
    (hdisj : ∀ X : N, OPred A X → (∃ z : N, OPred X z) ∧
      ∀ Y : N, OPred A Y → (∃ z : N, OPred X z ∧ OPred Y z) → X = Y) :
    ∃ C : N, ∀ X : N, OPred A X →
      ∃ z : N, (OPred X z ∧ OPred C z) ∧ ∀ z' : N, (OPred X z' ∧ OPred C z') → z' = z := by
  have hs := opt_mem_base opChoice (by simp) hN
  simp only [opChoice, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_fPred, vEq, BoundedFormula.realize_bdEqual, realize_bv] at hs
  rcases hs A (fun X hX => by
    rcases hdisj X (by simpa [Fin.snoc] using hX) with ⟨⟨z, hz⟩, hY⟩
    refine ⟨⟨z, by simpa [Fin.snoc] using hz⟩, fun Y hYA ⟨w, hwX, hwY⟩ => ?_⟩
    simpa [Fin.snoc] using hY Y (by simpa [Fin.snoc] using hYA)
      ⟨w, by simpa [Fin.snoc] using hwX, by simpa [Fin.snoc] using hwY⟩) with ⟨C, hC⟩
  refine ⟨C, fun X hX => ?_⟩
  rcases hC X (by simpa [Fin.snoc] using hX) with ⟨z, ⟨hzX, hzC⟩, hu⟩
  refine ⟨z, ⟨by simpa [Fin.snoc] using hzX, by simpa [Fin.snoc] using hzC⟩,
    fun z' ⟨hz'X, hz'C⟩ => ?_⟩
  simpa [Fin.snoc] using hu z' ⟨by simpa [Fin.snoc] using hz'X, by simpa [Fin.snoc] using hz'C⟩

lemma opt_comp (hN : N ⊨ OPTheory) {n : ℕ} {P : (Fin (n + 2) → N) → Prop}
    (hP : IsFO (L := opLang) P) (u : Fin n → N) {α : N} (hα : OOrd α) :
    ∃ S : N, ∀ q : N, OPred S q ↔ (OLe (OXi q) α ∧ P (Fin.snoc (Fin.snoc u α) q)) := by
  rcases hP with ⟨ψ, hψ⟩
  have hmemC : opComprehension n ψ ∈ OPTheory := Or.inl (Or.inr ⟨n, ψ, rfl⟩)
  have hs : N ⊨ opComprehension n ψ := Theory.Model.realize_of_mem _ hmemC
  simp only [opComprehension, realize_closeAll, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_iff,
    BoundedFormula.realize_inf, realize_fOrd, realize_fPred, realize_fOrdLe,
    realize_fXi, realize_bv, realize_substVars] at hs
  rcases hs u α (by simpa using hα) with ⟨S, hS⟩
  refine ⟨S, fun q => ?_⟩
  have hq := hS q
  simp only [Fin.snoc_last, Fin.snoc_castSucc] at hq
  refine hq.trans (and_congr_right fun _ => (hψ _).trans ?_)
  have heq : (Fin.snoc (Fin.snoc (Fin.snoc u α) S) q ∘
      Fin.lastCases (Fin.last (n + 2))
        (Fin.lastCases (Fin.castSucc (Fin.castSucc (Fin.last n)))
          (fun j : Fin n => Fin.castSucc (Fin.castSucc (Fin.castSucc j))))) =
      Fin.snoc (Fin.snoc u α) q := by
    funext i; refine Fin.lastCases ?_ (Fin.lastCases ?_ fun j => ?_) i <;> simp
  rw [heq]

lemma opt_inacc (hN : N ⊨ OPTheory) {n : ℕ} {F : (Fin (n + 2) → N) → Prop}
    (hF : IsFO (L := opLang) F) (u : Fin n → N)
    (htot : ∀ q : N, ∃ y : N, F (Fin.snoc (Fin.snoc u q) y) ∧
      ∀ y' : N, F (Fin.snoc (Fin.snoc u q) y') → y' = y)
    (P : N) :
    ∃ α : N, OOrd α ∧ ∀ q y : N, OPred P q → F (Fin.snoc (Fin.snoc u q) y) → ¬ OLe α y := by
  rcases hF with ⟨φ, hφ⟩
  have hmemI : opInaccessibility n φ ∈ OPTheory := Or.inr ⟨n, φ, rfl⟩
  have hs : N ⊨ opInaccessibility n φ := Theory.Model.realize_of_mem _ hmemI
  simp only [opInaccessibility, realize_closeAll, BoundedFormula.realize_imp,
    BoundedFormula.realize_not, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_fOrd, realize_fPred, realize_fOrdLe,
    realize_substVars, vEq, BoundedFormula.realize_bdEqual, realize_bv] at hs
  have hnb := hs u fun q => by
    rcases htot q with ⟨y, hy, hun⟩
    refine ⟨y, (hφ _).mpr hy, fun y' hy' => ?_⟩
    simp only [Fin.snoc_last, Fin.snoc_castSucc]
    apply hun y'
    have hcomp : (Fin.snoc (Fin.snoc (Fin.snoc u q) y) y' ∘
        Fin.lastCases (Fin.last (n + 2))
          (Fin.lastCases (Fin.castSucc (Fin.castSucc (Fin.last n)))
            (fun j : Fin n => Fin.castSucc (Fin.castSucc (Fin.castSucc j))))) =
        Fin.snoc (Fin.snoc u q) y' := by
      funext i; refine Fin.lastCases ?_ (Fin.lastCases ?_ fun j => ?_) i <;> simp
    exact (hφ _).mp (hcomp ▸ hy')
  by_contra hall
  push Not at hall
  apply hnb
  refine ⟨P, fun α hα => ?_⟩
  simp only [Fin.snoc_last] at hα
  rcases hall α hα with ⟨q, y, hPq, hFqy, hle⟩
  refine ⟨q, by simpa only [Fin.snoc_last, Fin.snoc_castSucc] using hPq, y, ?_,
    by simpa only [Fin.snoc_last, Fin.snoc_castSucc] using hle⟩
  refine (hφ _).mpr ?_
  convert hFqy using 1
  funext i; refine Fin.lastCases ?_ (Fin.lastCases ?_ fun j => ?_) i <;> simp

lemma IsFO.opred {k : ℕ} (iP ix : Fin k) :
    IsFO (L := opLang) (M := N) (fun xs => OPred (xs iP) (xs ix)) :=
  ⟨fPred (bv iP) (bv ix), realize_fPred (bv iP) (bv ix)⟩

lemma IsFO.oord {k : ℕ} (iα : Fin k) :
    IsFO (L := opLang) (M := N) (fun xs => OOrd (xs iα)) :=
  ⟨fOrd (bv iα), realize_fOrd (bv iα)⟩

lemma IsFO.olt_xi {k : ℕ} (iq is_ : Fin k) :
    IsFO (L := opLang) (M := N) (fun xs => OLt (OXi (xs iq)) (xs is_)) :=
  ⟨fOrdLt (fXi (bv iq)) (bv is_), realize_fOrdLt (fXi (bv iq)) (bv is_)⟩

lemma IsFO.oxi_eq {k : ℕ} (iq iy : Fin k) :
    IsFO (L := opLang) (M := N) (fun xs => OXi (xs iq) = xs iy) :=
  ⟨Term.bdEqual (fXi (bv iq)) (bv iy), fun _ => Iff.rfl⟩

lemma olt_irrefl {α : N} : ¬ OLt α α := fun ⟨⟨hp, _⟩, _, h⟩ => (hp α h).1.2 rfl

lemma olt_trans {α β γ : N} (h₁ : OLt α β) (h₂ : OLt β γ) : OLt α γ :=
  ⟨h₁.1, h₂.2.1, (h₂.2.1.1 β h₂.2.2).1.1 α h₁.2.2⟩

lemma ole_trans {α β γ : N} (h₁ : OLe α β) (h₂ : OLe β γ) : OLe α γ := by
  rcases h₁ with h₁ | ⟨_, _, rfl⟩
  · rcases h₂ with h₂ | ⟨_, _, rfl⟩
    · exact Or.inl (olt_trans h₁ h₂)
    · exact Or.inl h₁
  · exact h₂

lemma olt_of_olt_of_ole {α β γ : N} (h₁ : OLt α β) (h₂ : OLe β γ) : OLt α γ := by
  rcases h₂ with h₂ | ⟨_, _, rfl⟩
  · exact olt_trans h₁ h₂
  · exact h₁

lemma olt_of_ole_of_olt {α β γ : N} (h₁ : OLe α β) (h₂ : OLt β γ) : OLt α γ := by
  rcases h₁ with h₁ | ⟨_, _, rfl⟩
  · exact olt_trans h₁ h₂
  · exact h₂

lemma oord_of_pred (hN : N ⊨ OPTheory) {α β : N} (hα : OOrd α) (h : OPred α β) : OOrd β :=
  ⟨fun γ hγ => ⟨(hα.1 β h).2 γ hγ, (hα.1 γ ((hα.1 β h).1.1 γ hγ)).2⟩,
    fun _ hco => opt_ext hN hco⟩

/-- Key well-ordering schema for `OOrd` in `OPTheory`: every nonempty first-order definable
class of ordinals has a unique least element (establishing both well-foundedness and linearity
of `OLt` without assuming Foundation). -/
lemma opt_ord_least (hN : N ⊨ OPTheory) {n : ℕ} {Q : (Fin (n + 1) → N) → Prop}
    (hQ : IsFO (L := opLang) Q) (u : Fin n → N) {s₀ : N}
    (hs₀ : OOrd s₀) (hQs₀ : Q (Fin.snoc u s₀)) :
    ∃ μ : N, OOrd μ ∧ Q (Fin.snoc u μ) ∧
      ∀ s : N, OOrd s → Q (Fin.snoc u s) → OLe μ s := by
  have hψ : IsFO (L := opLang) (M := N) (k := n + 2)
      (fun xs => ∀ s : N, OOrd s →
        Q (Fin.snoc (fun i : Fin n => xs (Fin.castSucc (Fin.castSucc i))) s) →
        OLt (OXi (xs (Fin.last (n + 1)))) s) := by
    let σ : Fin (n + 1) → Fin (n + 3) :=
      Fin.lastCases (Fin.last (n + 2))
        (fun i => Fin.castSucc (Fin.castSucc (Fin.castSucc i)))
    refine (IsFO.all (M := N) (IsFO.imp (IsFO.oord (Fin.last (n + 2)))
      (IsFO.imp (IsFO.comp σ hQ)
        (IsFO.olt_xi (Fin.castSucc (Fin.last (n + 1))) (Fin.last (n + 2)))))).congr
      fun xs => forall_congr' fun s => by
        have heq : Fin.snoc xs s ∘ σ =
            Fin.snoc (fun i : Fin n => xs (Fin.castSucc (Fin.castSucc i))) s := by
          funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [σ]
        simp [heq]
  rcases opt_comp hN hψ u hs₀ with ⟨L, hL⟩
  rcases opt_ordering hN L with ⟨hμ_ord, hL_lt, hL_min⟩
  have hsnoc_u : ∀ (a b : N),
      (fun i : Fin n => Fin.snoc (α := fun _ => N) (Fin.snoc (α := fun _ => N) u a) b
        (Fin.castSucc (Fin.castSucc i))) = u := by
    intro a b; funext i; simp
  have hle : ∀ s : N, OOrd s → Q (Fin.snoc u s) → OLe (OXi L) s := by
    intro s hs hQs
    refine hL_min s hs fun q hLq => ?_
    have hq := ((hL q).mp hLq).2 s hs
    rw [hsnoc_u] at hq
    have hql : Fin.snoc (α := fun _ => N) (Fin.snoc (α := fun _ => N) u s₀) q
        (Fin.last (n + 1)) = q := Fin.snoc_last _ _
    rw [hql] at hq
    exact hq hQs
  refine ⟨OXi L, hμ_ord, ?_, hle⟩
  by_contra hnotQ
  have hLL : OPred L L := by
    refine (hL L).mpr ⟨hle s₀ hs₀ hQs₀, fun s hs hQs => ?_⟩
    rw [hsnoc_u] at hQs
    rcases hle s hs hQs with hlt | ⟨_, _, heq⟩
    · simpa only [Fin.snoc_last] using hlt
    · exact False.elim (hnotQ (heq ▸ hQs))
  exact olt_irrefl (hL_lt L hLL)

lemma opt_ord_trichotomy (hN : N ⊨ OPTheory) {α β : N} (hα : OOrd α) (hβ : OOrd β) :
    OLt α β ∨ α = β ∨ OLt β α := by
  have hQ : IsFO (L := opLang) (M := N) (k := 3) (fun xs => xs 2 = xs 0 ∨ xs 2 = xs 1) :=
    IsFO.or (IsFO.eq 2 0) (IsFO.eq 2 1)
  rcases opt_ord_least hN hQ (pair2 α β) hα (by simp [Fin.snoc]) with ⟨μ, _, hμ, hmin⟩
  have hμ' : μ = α ∨ μ = β := by simpa [Fin.snoc] using hμ
  rcases hμ' with rfl | rfl
  · rcases hmin β hβ (by simp [Fin.snoc]) with h | ⟨_, _, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rcases hmin α hα (by simp [Fin.snoc]) with h | ⟨_, _, h⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h.symm)

lemma opt_xi_ord (hN : N ⊨ OPTheory) {α : N} (hα : OOrd α) : OXi α = α := by
  by_contra hne
  have hQ : IsFO (L := opLang) (M := N) (k := 1) (fun xs => ¬ OXi (xs 0) = xs 0) :=
    IsFO.not (IsFO.oxi_eq 0 0)
  rcases opt_ord_least hN (n := 0) hQ default hα (by simpa [Fin.snoc] using hne)
    with ⟨μ, hμ, hμne, hmin⟩
  have hμne' : OXi μ ≠ μ := by simpa [Fin.snoc] using hμne
  have hih : ∀ q : N, OPred μ q → OXi q = q := by
    intro q hq
    have hqo : OOrd q := oord_of_pred hN hμ hq
    by_contra hqne
    rcases hmin q hqo (by simpa [Fin.snoc] using hqne) with hlt | ⟨_, _, heq⟩
    · exact olt_irrefl (olt_trans ⟨hqo, hμ, hq⟩ hlt)
    · exact olt_irrefl ⟨hqo, hqo, heq ▸ hq⟩
  rcases opt_ordering hN μ with ⟨_, hlt, hle⟩
  have hμle : OLe (OXi μ) μ := hle μ hμ fun q hq => by
    rw [hih q hq]; exact ⟨oord_of_pred hN hμ hq, hμ, hq⟩
  rcases hμle with hlt' | ⟨_, _, heq⟩
  · have hfix : OXi (OXi μ) = OXi μ := hih (OXi μ) hlt'.2.2
    have := hlt (OXi μ) hlt'.2.2
    rw [hfix] at this
    exact olt_irrefl this
  · exact hμne' heq

lemma opt_succ_ord (hN : N ⊨ OPTheory) {α : N} (hα : OOrd α) :
    ∃ s : N, OOrd s ∧ (∀ q : N, OPred s q ↔ (OPred α q ∨ q = α)) ∧ OLt α s ∧
      ∀ β : N, OLt α β → OLe s β := by
  have hψ : IsFO (L := opLang) (M := N) (k := 2)
      (fun xs => OPred (xs 0) (xs 1) ∨ xs 1 = xs 0) :=
    IsFO.or (IsFO.opred 0 1) (IsFO.eq 1 0)
  rcases opt_comp hN (n := 0) hψ default hα with ⟨s, hs⟩
  have hsmem : ∀ q : N, OPred s q ↔ (OPred α q ∨ q = α) := by
    intro q
    refine (hs q).trans ⟨fun h => by simpa [Fin.snoc] using h.2, fun h => ⟨?_, by
      simpa [Fin.snoc] using h⟩⟩
    rcases h with hqα | rfl
    · have hqo := oord_of_pred hN hα hqα
      rw [opt_xi_ord hN hqo]; exact Or.inl ⟨hqo, hα, hqα⟩
    · rw [opt_xi_ord hN hα]; exact Or.inr ⟨hα, hα, rfl⟩
  have hso : OOrd s := by
    refine ⟨fun β hβ => ?_, fun _ hco => opt_ext hN hco⟩
    have hβo : OOrd β := by
      rcases (hsmem β).mp hβ with h | rfl
      · exact oord_of_pred hN hα h
      · exact hα
    have hsub : OSub β s := fun z hz => (hsmem z).mpr (Or.inl (by
      rcases (hsmem β).mp hβ with h | rfl
      · exact (hα.1 β h).1.1 z hz
      · exact hz))
    have hne : s ≠ β := fun heq => olt_irrefl ⟨hβo, hβo, heq ▸ hβ⟩
    exact ⟨⟨hsub, hne⟩, fun γ hγ => (hβo.1 γ hγ).1⟩
  refine ⟨s, hso, hsmem, ⟨hα, hso, (hsmem α).mpr (Or.inr rfl)⟩, fun β hαβ => ?_⟩
  rw [← opt_xi_ord hN hso]
  refine (opt_ordering hN s).2.2 β hαβ.2.1 fun q hsq => ?_
  rcases (hsmem q).mp hsq with hqα | rfl
  · have hqo := oord_of_pred hN hα hqα
    rw [opt_xi_ord hN hqo]; exact olt_trans ⟨hqo, hα, hqα⟩ hαβ
  · rw [opt_xi_ord hN hα]; exact hαβ

/-- The canonical `setLang`-structure on `N` with `x ∈ y ⇔ y[x]`. -/
abbrev setStructOfOP (N : Type u) [opLang.Structure N] : setLang.Structure N where
  funMap {_} f := Empty.elim f
  RelMap {k} :=
    match k with
    | 2 => fun _ xs => OPred (xs 1) (xs 0)
    | 0 => Empty.elim
    | 1 => Empty.elim
    | _ + 3 => Empty.elim

lemma translate_set_to_op :
    ∀ {k : ℕ} (φ : setLang.BoundedFormula Empty k),
      ∃ φ' : opLang.BoundedFormula Empty k,
        ∀ (M : Type u) [opLang.Structure M] (xs : Fin k → M),
          φ'.Realize Empty.elim xs ↔
            @BoundedFormula.Realize setLang M (setStructOfOP M) Empty k φ Empty.elim xs
  | _, BoundedFormula.falsum => ⟨BoundedFormula.falsum, fun _ _ _ => Iff.rfl⟩
  | _, BoundedFormula.equal (Term.var (Sum.inr i)) (Term.var (Sum.inr j)) =>
      ⟨vEq i j, fun _ _ _ => Iff.rfl⟩
  | _, BoundedFormula.equal (Term.var (Sum.inl e)) _ => Empty.elim e
  | _, BoundedFormula.equal _ (Term.var (Sum.inl e)) => Empty.elim e
  | _, BoundedFormula.equal (Term.func f _) _ => Empty.elim f
  | _, BoundedFormula.equal _ (Term.func f _) => Empty.elim f
  | _, @BoundedFormula.rel _ _ _ 2 () ts => by
      cases h0 : ts 0 with
      | var v0 =>
          cases v0 with
          | inl e => exact Empty.elim e
          | inr i =>
              cases h1 : ts 1 with
              | var v1 =>
                  cases v1 with
                  | inl e => exact Empty.elim e
                  | inr j =>
                      refine ⟨fPred (bv j) (bv i), fun M _ xs => ?_⟩
                      rw [realize_fPred, realize_bv, realize_bv]
                      change OPred (xs j) (xs i) ↔
                        OPred (@Term.realize setLang M (setStructOfOP M) _
                            (Sum.elim Empty.elim xs) (ts 1))
                          (@Term.realize setLang M (setStructOfOP M) _
                            (Sum.elim Empty.elim xs) (ts 0))
                      rw [h0, h1]; rfl
              | func f _ => exact Empty.elim f
      | func f _ => exact Empty.elim f
  | _, @BoundedFormula.rel _ _ _ 0 r _ => Empty.elim r
  | _, @BoundedFormula.rel _ _ _ 1 r _ => Empty.elim r
  | _, @BoundedFormula.rel _ _ _ (_ + 3) r _ => Empty.elim r
  | _, BoundedFormula.imp f₁ f₂ => by
      rcases translate_set_to_op f₁ with ⟨g₁, hg₁⟩
      rcases translate_set_to_op f₂ with ⟨g₂, hg₂⟩
      exact ⟨g₁.imp g₂, fun M _ xs => imp_congr (hg₁ M xs) (hg₂ M xs)⟩
  | _, BoundedFormula.all f => by
      rcases translate_set_to_op f with ⟨g, hg⟩
      exact ⟨g.all, fun M _ xs => forall_congr' fun a => hg M (Fin.snoc xs a)⟩

lemma setStructOfOP_models_ZFC (hN : N ⊨ OPTheory) :
    @Theory.Model setLang N (setStructOfOP N) ZFC := by
  let _ : setLang.Structure N := setStructOfOP N
  have hmem : ∀ x y : N, SMem x y ↔ OPred y x := fun _ _ => Iff.rfl
  rw [Theory.model_iff]
  intro σ hσ
  have hcomp_sub : ∀ (a : N) {k : ℕ} {Q : (Fin (k + 1) → N) → Prop},
      IsFO (L := opLang) (M := N) Q → ∀ u : Fin k → N,
      ∃ s : N, ∀ z : N, OPred s z ↔ (OPred a z ∧ Q (Fin.snoc u z)) := by
    intro a k Q hQ u
    have hα : OOrd (OXi a) := (opt_ordering hN a).1
    let τ : Fin (k + 1) → Fin (k + 3) :=
      Fin.lastCases (Fin.last (k + 2))
        (fun i => Fin.castSucc (Fin.castSucc (Fin.castSucc i)))
    have hψ : IsFO (L := opLang) (M := N) (k := (k + 1) + 2)
        (fun xs => OPred (xs (Fin.castSucc (Fin.castSucc (Fin.last k))))
            (xs (Fin.last (k + 2))) ∧ Q (xs ∘ τ)) :=
      IsFO.and (IsFO.opred (Fin.castSucc (Fin.castSucc (Fin.last k))) (Fin.last (k + 2)))
        (IsFO.comp τ hQ)
    rcases opt_comp hN (n := k + 1) hψ (Fin.snoc u a) hα with ⟨s, hs⟩
    refine ⟨s, fun z => (hs z).trans ?_⟩
    have hτ : Fin.snoc (Fin.snoc (Fin.snoc u a) (OXi a)) z ∘ τ = Fin.snoc u z := by
      funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [τ]
    simp only [Fin.snoc_last, Fin.snoc_castSucc, hτ]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨Or.inl ((opt_ordering hN a).2.1 z h.1), h⟩⟩
  rcases hσ with (hbase | ⟨n, φ, rfl⟩) | ⟨n, φ, rfl⟩
  · rcases hbase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- zfcExtensionality
      simp only [zfcExtensionality, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
        BoundedFormula.realize_imp, BoundedFormula.realize_iff, realize_vMem, vEq,
        BoundedFormula.realize_bdEqual, realize_bv, hmem]
      intro a b h; exact opt_ext hN fun z => by simpa [Fin.snoc] using h z
    · -- zfcEmpty
      simp only [zfcEmpty, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
        BoundedFormula.realize_all, BoundedFormula.realize_not, realize_vMem, hmem]
      rcases opt_infinity hN with ⟨_, _, ⟨e, he, _⟩, _⟩
      exact ⟨e, fun z => by simpa [Fin.snoc] using he z⟩
    · -- zfcPairing
      simp only [zfcPairing, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
        BoundedFormula.realize_ex, BoundedFormula.realize_iff, BoundedFormula.realize_sup,
        realize_vMem, vEq, BoundedFormula.realize_bdEqual, realize_bv, hmem]
      intro a b
      have ha := (opt_ordering hN a).1
      have hb := (opt_ordering hN b).1
      have ⟨μ, hμ, hle_a, hle_b⟩ :
          ∃ μ : N, OOrd μ ∧ OLe (OXi a) μ ∧ OLe (OXi b) μ := by
        rcases opt_ord_trichotomy hN ha hb with h | h | h
        · exact ⟨OXi b, hb, Or.inl h, Or.inr ⟨hb, hb, rfl⟩⟩
        · exact ⟨OXi a, ha, Or.inr ⟨ha, ha, rfl⟩, h ▸ Or.inr ⟨ha, ha, rfl⟩⟩
        · exact ⟨OXi a, ha, Or.inr ⟨ha, ha, rfl⟩, Or.inl h⟩
      have hψ : IsFO (L := opLang) (M := N) (k := 4) (fun xs => xs 3 = xs 0 ∨ xs 3 = xs 1) :=
        IsFO.or (IsFO.eq 3 0) (IsFO.eq 3 1)
      rcases opt_comp hN (n := 2) hψ (pair2 a b) hμ with ⟨p, hp⟩
      refine ⟨p, fun z => ?_⟩
      have hz := hp z
      have hiff : OPred p z ↔ (z = a ∨ z = b) := by
        refine hz.trans ⟨fun ⟨_, h⟩ => by simpa [Fin.snoc] using h, fun h => ⟨?_, by
          simpa [Fin.snoc] using h⟩⟩
        rcases h with rfl | rfl; exact hle_a; exact hle_b
      simpa [Fin.snoc] using hiff
    · -- zfcUnion
      simp only [zfcUnion, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
        BoundedFormula.realize_ex, BoundedFormula.realize_iff, BoundedFormula.realize_inf,
        realize_vMem, hmem]
      intro a
      have ha := (opt_ordering hN a).1
      have hψ : IsFO (L := opLang) (M := N) (k := 3)
          (fun xs => ∃ y : N, OPred (xs 0) y ∧ OPred y (xs 2)) :=
        IsFO.ex (IsFO.and (IsFO.opred 0 3) (IsFO.opred 3 2))
      rcases opt_comp hN (n := 1) hψ (fun _ => a) ha with ⟨u, hu⟩
      refine ⟨u, fun z => ?_⟩
      have hiff : OPred u z ↔ ∃ y : N, OPred a y ∧ OPred y z := by
        refine (hu z).trans ⟨fun ⟨_, h⟩ => by simpa [Fin.snoc] using h, fun ⟨y, hay, hyz⟩ =>
          ⟨Or.inl (olt_trans ((opt_ordering hN y).2.1 z hyz) ((opt_ordering hN a).2.1 y hay)),
            by simpa [Fin.snoc] using ⟨y, hay, hyz⟩⟩⟩
      simpa [Fin.snoc] using hiff
    · -- zfcPowerset
      simp only [zfcPowerset, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
        BoundedFormula.realize_ex, BoundedFormula.realize_iff, BoundedFormula.realize_imp,
        realize_vMem, hmem]
      intro a
      have ha := (opt_ordering hN a).1
      have hψ : IsFO (L := opLang) (M := N) (k := 3)
          (fun xs => ∀ w : N, OPred (xs 2) w → OPred (xs 0) w) :=
        IsFO.all (IsFO.imp (IsFO.opred 2 3) (IsFO.opred 0 3))
      rcases opt_comp hN (n := 1) hψ (fun _ => a) ha with ⟨p, hp⟩
      refine ⟨p, fun z => ?_⟩
      have hiff : OPred p z ↔ ∀ w : N, OPred z w → OPred a w := by
        refine (hp z).trans ⟨fun ⟨_, h⟩ => by simpa [Fin.snoc] using h, fun hsub =>
          ⟨(opt_ordering hN z).2.2 (OXi a) ha fun w hzw =>
            (opt_ordering hN a).2.1 w (hsub w hzw), by simpa [Fin.snoc] using hsub⟩⟩
      simpa [Fin.snoc] using hiff
    · -- zfcInfinity
      simp only [zfcInfinity, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
        BoundedFormula.realize_all, BoundedFormula.realize_inf, BoundedFormula.realize_imp,
        BoundedFormula.realize_iff, BoundedFormula.realize_sup, BoundedFormula.realize_not,
        realize_vMem, vEq, BoundedFormula.realize_bdEqual, realize_bv, hmem]
      rcases opt_infinity hN with ⟨lam, hlam, ⟨e, he, helam⟩, hstep⟩
      refine ⟨lam, ⟨e, fun z => by simpa [Fin.snoc] using he z,
        by simpa [Fin.snoc] using helam.2.2⟩, fun x hx => ?_⟩
      have hxlam : OPred lam x := by simpa [Fin.snoc] using hx
      have hxo : OOrd x := oord_of_pred hN hlam hxlam
      rcases hstep x ⟨hxo, hlam, hxlam⟩ with ⟨β, hxβ, hβlam⟩
      rcases opt_succ_ord hN hxo with ⟨s, _, hsmem, _, hsle⟩
      have hslam : OLt s lam := olt_of_ole_of_olt (hsle β hxβ) hβlam
      exact ⟨s, fun z => by simpa [Fin.snoc] using hsmem z,
        by simpa [Fin.snoc] using hslam.2.2⟩
    · -- zfcFoundation
      simp only [zfcFoundation, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
        BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
        BoundedFormula.realize_not, realize_vMem, hmem]
      intro a ⟨z₀, hz₀⟩
      have hz₀a : OPred a z₀ := by simpa [Fin.snoc] using hz₀
      have hQ : IsFO (L := opLang) (M := N) (k := 2)
          (fun xs => ∃ y : N, OPred (xs 0) y ∧ OXi y = xs 1) :=
        IsFO.ex (IsFO.and (IsFO.opred 0 2) (IsFO.oxi_eq 2 1))
      rcases opt_ord_least hN (n := 1) hQ (fun _ => a) (opt_ordering hN z₀).1
        (by simpa [Fin.snoc] using ⟨z₀, hz₀a, rfl⟩) with ⟨μ, _, hμ, hmin⟩
      rcases (by simpa [Fin.snoc] using hμ : ∃ y : N, OPred a y ∧ OXi y = μ) with ⟨y, hya, hyμ⟩
      refine ⟨y, by simpa [Fin.snoc] using hya, fun z => ?_⟩
      simp only [Fin.snoc]
      rintro ⟨hza, hyz⟩
      have hlt : OLt (OXi z) μ := hyμ ▸ (opt_ordering hN y).2.1 z hyz
      have hle : OLe μ (OXi z) := hmin (OXi z) (opt_ordering hN z).1
        (by simpa [Fin.snoc] using ⟨z, hza, rfl⟩)
      exact olt_irrefl (olt_of_olt_of_ole hlt hle)
    · -- zfcChoice
      simp only [zfcChoice, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
        BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
        realize_vMem, vEq, BoundedFormula.realize_bdEqual, realize_bv, hmem]
      intro A hA
      rcases opt_choice hN A (fun X hX => by
        rcases hA X (by simpa [Fin.snoc] using hX) with ⟨⟨z, hz⟩, hY⟩
        refine ⟨⟨z, by simpa [Fin.snoc] using hz⟩, fun Y hYA ⟨w, hwX, hwY⟩ => ?_⟩
        simpa [Fin.snoc] using hY Y (by simpa [Fin.snoc] using hYA)
          ⟨w, by simpa [Fin.snoc] using hwX, by simpa [Fin.snoc] using hwY⟩) with ⟨C, hC⟩
      refine ⟨C, fun X hX => ?_⟩
      rcases hC X (by simpa [Fin.snoc] using hX) with ⟨z, ⟨hzX, hzC⟩, hu⟩
      refine ⟨z, ⟨by simpa [Fin.snoc] using hzX, by simpa [Fin.snoc] using hzC⟩,
        fun z' ⟨hz'X, hz'C⟩ => ?_⟩
      simpa [Fin.snoc] using hu z' ⟨by simpa [Fin.snoc] using hz'X, by simpa [Fin.snoc] using hz'C⟩
  · -- zfcSeparation
    simp only [zfcSeparation, realize_closeAll, BoundedFormula.realize_all,
      BoundedFormula.realize_ex, BoundedFormula.realize_iff, BoundedFormula.realize_inf,
      realize_vMem, realize_substVars, hmem]
    rcases translate_set_to_op φ with ⟨φ', hφ'⟩
    intro u a
    rcases hcomp_sub a ⟨φ', hφ' N⟩ u with ⟨s, hs⟩
    refine ⟨s, fun z => ?_⟩
    simp only [Fin.snoc_last, Fin.snoc_castSucc]
    refine (hs z).trans (and_congr_right fun _ => ?_)
    have heq : (Fin.snoc (Fin.snoc (Fin.snoc u a) s) z ∘
        Fin.lastCases (Fin.last (n + 2))
          (fun j : Fin n => Fin.castSucc (Fin.castSucc (Fin.castSucc j)))) = Fin.snoc u z := by
      funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    rw [heq]
  · -- zfcReplacement
    simp only [zfcReplacement, realize_closeAll, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_iff,
      BoundedFormula.realize_inf, realize_vMem, realize_substVars, vEq,
      BoundedFormula.realize_bdEqual, realize_bv, hmem]
    rcases translate_set_to_op φ with ⟨φ', hφ'⟩
    have hP : IsFO (L := opLang) (M := N) (k := n + 2)
        (fun xs => φ.Realize Empty.elim xs) := ⟨φ', hφ' N⟩
    intro u a hfun
    have hfun' : ∀ x : N, OPred a x →
        ∃ y : N, φ.Realize Empty.elim (Fin.snoc (Fin.snoc u x) y) ∧
          ∀ y' : N, φ.Realize Empty.elim (Fin.snoc (Fin.snoc u x) y') → y' = y := by
      intro x hx
      rcases hfun x (by simpa using hx) with ⟨y, hy, hun⟩
      refine ⟨y, ?_, fun y' hy' => ?_⟩
      · convert hy using 1
        funext i; refine Fin.lastCases ?_ (Fin.lastCases ?_ fun j => ?_) i <;> simp
      · have h := hun y' (by
          convert hy' using 1
          funext i; refine Fin.lastCases ?_ (Fin.lastCases ?_ fun j => ?_) i <;> simp)
        simpa using h
    let iaF : Fin (n + 3) := Fin.castSucc (Fin.castSucc (Fin.last n))
    let iqF : Fin (n + 3) := Fin.castSucc (Fin.last (n + 1))
    let irF : Fin (n + 3) := Fin.last (n + 2)
    let τF : Fin (n + 2) → Fin (n + 4) :=
      Fin.lastCases (Fin.last (n + 3))
        (Fin.lastCases (Fin.castSucc iqF)
          (fun i => Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.castSucc i)))))
    let Fpred : (Fin ((n + 1) + 2) → N) → Prop := fun xs =>
      (OPred (xs iaF) (xs iqF) ∧
        ∃ y : N, φ.Realize Empty.elim (Fin.snoc xs y ∘ τF) ∧ OXi y = xs irF) ∨
      (¬ OPred (xs iaF) (xs iqF) ∧ OXi (xs iaF) = xs irF)
    have hF : IsFO (L := opLang) (M := N) (k := (n + 1) + 2) Fpred :=
      IsFO.or (IsFO.and (IsFO.opred iaF iqF)
        ((IsFO.ex (M := N) (IsFO.and (IsFO.comp τF hP)
          (IsFO.oxi_eq (Fin.last (n + 3)) (Fin.castSucc irF)))).congr fun _ => by simp))
        (IsFO.and (IsFO.not (IsFO.opred iaF iqF)) (IsFO.oxi_eq iaF irF))
    have hτF : ∀ (q r y : N),
        Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc u a) q) r) y ∘ τF = Fin.snoc (Fin.snoc u q) y := by
      intro q r y; funext i
      refine Fin.lastCases ?_ (Fin.lastCases ?_ fun j => ?_) i <;> simp [τF, iqF]
    have htot : ∀ q : N, ∃ r : N, Fpred (Fin.snoc (Fin.snoc (Fin.snoc u a) q) r) ∧
        ∀ r' : N, Fpred (Fin.snoc (Fin.snoc (Fin.snoc u a) q) r') → r' = r := fun q => by
      by_cases haq : OPred a q
      · rcases hfun' q haq with ⟨y, hy, hun⟩
        refine ⟨OXi y, Or.inl ⟨by simp [iaF, iqF, haq], y, by rwa [hτF], by simp [irF]⟩,
          fun r' hr' => ?_⟩
        rcases hr' with ⟨_, y', hy', hr'eq⟩ | ⟨hnaq, _⟩
        · rw [hτF] at hy'
          have : OXi y' = r' := by simpa [irF] using hr'eq
          rw [← this, hun y' hy']
        · exact False.elim (hnaq (by simp [iaF, iqF, haq]))
      · refine ⟨OXi a, Or.inr ⟨by simp [iaF, iqF, haq], by simp [iaF, irF]⟩, fun r' hr' => ?_⟩
        rcases hr' with ⟨haq', _⟩ | ⟨_, hr'eq⟩
        · exact False.elim (haq (by simpa [iaF, iqF] using haq'))
        · exact (by simpa [iaF, irF] using hr'eq : OXi a = r').symm
    rcases opt_inacc hN (n := n + 1) hF (Fin.snoc u a) htot a with ⟨α, hα, hbd⟩
    let τG : Fin (n + 2) → Fin (n + 4) :=
      Fin.lastCases (Fin.castSucc (Fin.last (n + 2)))
        (Fin.lastCases (Fin.last (n + 3))
          (fun i => Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.castSucc i)))))
    have hψ : IsFO (L := opLang) (M := N) (k := (n + 1) + 2)
        (fun xs => ∃ x : N,
          OPred (xs (Fin.castSucc (Fin.castSucc (Fin.last n)))) x ∧
          φ.Realize Empty.elim (Fin.snoc xs x ∘ τG)) :=
      (IsFO.ex (M := N) (IsFO.and
        (IsFO.opred (Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.last n))))
          (Fin.last (n + 3))) (IsFO.comp τG hP))).congr fun _ => by simp
    have hτG : ∀ (y x : N),
        Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc u a) α) y) x ∘ τG = Fin.snoc (Fin.snoc u x) y := by
      intro y x; funext i
      refine Fin.lastCases ?_ (Fin.lastCases ?_ fun j => ?_) i <;> simp [τG]
    rcases opt_comp hN (n := n + 1) hψ (Fin.snoc u a) hα with ⟨b, hb⟩
    refine ⟨b, fun y => ?_⟩
    simp only [Fin.snoc_last, Fin.snoc_castSucc]
    have hiff : OPred b y ↔ ∃ x : N, OPred a x ∧
        φ.Realize Empty.elim (Fin.snoc (Fin.snoc u x) y) := by
      refine (hb y).trans ⟨fun ⟨_, x, hax, hxy⟩ =>
        ⟨x, by simpa only [Fin.snoc_last, Fin.snoc_castSucc] using hax, by rwa [hτG] at hxy⟩,
        fun ⟨x, hax, hxy⟩ => ⟨?_, x,
          by simpa only [Fin.snoc_last, Fin.snoc_castSucc] using hax, by rwa [hτG]⟩⟩
      have hnot : ¬ OLe α (OXi y) := hbd x (OXi y) hax
        (Or.inl ⟨by simp [iaF, iqF, hax], y, by rwa [hτF], by simp [irF]⟩)
      rcases opt_ord_trichotomy hN (opt_ordering hN y).1 hα with h | h | h
      · exact Or.inl h
      · exact False.elim (hnot (Or.inr ⟨hα, (opt_ordering hN y).1, h.symm⟩))
      · exact False.elim (hnot (Or.inl h))
    refine hiff.trans (exists_congr fun x => and_congr_right fun _ => ?_)
    have heq : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc u a) b) y) x ∘
        Fin.lastCases (Fin.castSucc (Fin.last (n + 2)))
          (Fin.lastCases (Fin.last (n + 3))
            (fun j : Fin n => Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.castSucc j)))))) =
        Fin.snoc (Fin.snoc u x) y := by
      funext i; refine Fin.lastCases ?_ (Fin.lastCases ?_ fun j => ?_) i <;> simp
    exact Iff.of_eq (congrArg (φ.Realize Empty.elim) heq.symm)

/-- In any model `N ⊨ OPTheory`, `SRank` (computed in `setStructOfOP N`) coincides identically
with the primitive order function `OXi`. -/
lemma opt_srank_iff_xi (hN : N ⊨ OPTheory) (P α : N) :
    @SRank N (setStructOfOP N) P α ↔ OXi P = α := by
  have hZ : @Theory.Model setLang N (setStructOfOP N) ZFC := setStructOfOP_models_ZFC hN
  let _ : setLang.Structure N := setStructOfOP N
  have hsord_iff : ∀ β : N, SOrd β ↔ OOrd β := fun β =>
    ⟨fun h => ⟨h, fun _ hco => opt_ext hN hco⟩, fun h => h.1⟩
  have hsuff : ∀ x : N, SRank x (OXi x) := by
    intro x
    rcases zfc_rank_exists hZ x with ⟨r, hr⟩
    suffices h : r = OXi x by exact h ▸ hr
    by_contra hne
    have hQ : IsFO (L := opLang) (M := N) (k := 1)
        (fun xs => ∃ y r' : N, OXi y = xs 0 ∧ SRank y r' ∧ ¬ r' = xs 0) := by
      rcases translate_set_to_op fRank with ⟨fRank', hfRank'⟩
      have hR : IsFO (L := opLang) (M := N) (k := 3) (fun xs => SRank (xs 1) (xs 2)) :=
        IsFO.comp (pair2 1 2) ⟨fRank', fun ys => (hfRank' N ys).trans (realize_fRank ys)⟩
      exact IsFO.ex (IsFO.ex (IsFO.and (IsFO.oxi_eq 1 0)
        (IsFO.and hR (IsFO.not (IsFO.eq 2 0)))))
    rcases opt_ord_least hN (n := 0) hQ default (opt_ordering hN x).1
      ⟨x, r, rfl, hr, hne⟩ with ⟨μ, hμ, ⟨y, r', hyμ, hyr', hr'ne⟩, hmin⟩
    have h0μ : Fin.snoc (α := fun _ => N) default μ 0 = μ := Fin.snoc_last _ _
    rw [h0μ] at hyμ hr'ne
    have hih : ∀ q : N, OPred y q → SRank q (OXi q) := by
      intro q hq
      rcases zfc_rank_exists hZ q with ⟨rq, hrq⟩
      have heq : rq = OXi q := by
        by_contra hqne
        have hlt : OLt (OXi q) μ := hyμ ▸ (opt_ordering hN y).2.1 q hq
        have hle := hmin (OXi q) (opt_ordering hN q).1 ⟨q, rq, rfl, hrq, hqne⟩
        exact olt_irrefl (olt_of_olt_of_ole hlt hle)
      exact heq ▸ hrq
    rcases srank_spec hZ y hyr' with ⟨hr'o, hr'lt, hr'min⟩
    rcases opt_ordering hN y with ⟨_, hylt, hymin⟩
    have h1 : OPred μ r' ∨ r' = μ := hr'min μ ((hsord_iff μ).mpr hμ) fun q γ hqy hqγ => by
      have hγq : γ = OXi q := srank_unique hZ hqγ (hih q hqy)
      have hltq : OLt (OXi q) μ := hyμ ▸ (opt_ordering hN y).2.1 q hqy
      exact hγq ▸ hltq.2.2
    have h2 : OLe μ r' := by
      rw [← hyμ]
      exact hymin r' ((hsord_iff r').mp hr'o) fun q hqy =>
        ⟨(opt_ordering hN q).1, (hsord_iff r').mp hr'o, hr'lt q (OXi q) hqy (hih q hqy)⟩
    rcases h1 with h1 | h1
    · rcases h2 with h2 | ⟨_, _, h2⟩
      · exact olt_irrefl (olt_trans ⟨(hsord_iff r').mp hr'o, hμ, h1⟩ h2)
      · exact hr'ne h2.symm
    · exact hr'ne h1
  exact ⟨fun h => srank_unique hZ (hsuff P) h, fun h => h ▸ hsuff P⟩

end OPModel

/-! ### Part 5: Interpreting `OPTheory` in `ZFC` -/

/-- The canonical `opLang`-structure on a model `M ⊨ ZFC` with `P[x] ⇔ x ∈ P` and
`ξ(P) = rank(P)`. -/
noncomputable abbrev opStructOfZFC (M : Type u) [setLang.Structure M] (hM : M ⊨ ZFC) :
    opLang.Structure M where
  funMap {k} :=
    match k with
    | 1 => fun _ xs => Classical.choose (zfc_rank_exists hM (xs 0))
    | 0 => Empty.elim
    | _ + 2 => Empty.elim
  RelMap {k} :=
    match k with
    | 2 => fun _ xs => SMem (xs 1) (xs 0)
    | 0 => Empty.elim
    | 1 => Empty.elim
    | _ + 3 => Empty.elim

lemma opStructOfZFC_xi {M : Type u} [setLang.Structure M] (hM : M ⊨ ZFC) (P : M) :
    SRank P (@OXi M (opStructOfZFC M hM) P) :=
  Classical.choose_spec (zfc_rank_exists hM P)

lemma opStructOfZFC_xi_eq {M : Type u} [setLang.Structure M] (hM : M ⊨ ZFC) {P α : M} :
    @OXi M (opStructOfZFC M hM) P = α ↔ SRank P α :=
  ⟨fun h => h ▸ opStructOfZFC_xi hM P, fun h => srank_unique hM (opStructOfZFC_xi hM P) h⟩

lemma translate_op_term {k : ℕ} (t : opLang.Term (Empty ⊕ Fin k)) :
    ∃ θ : setLang.BoundedFormula Empty (k + 1),
      ∀ (M : Type u) [setLang.Structure M] (hM : M ⊨ ZFC) (xs : Fin k → M) (y : M),
        θ.Realize Empty.elim (Fin.snoc xs y) ↔
          @Term.realize opLang M (opStructOfZFC M hM) _ (Sum.elim Empty.elim xs) t = y := by
  induction t with
  | var v =>
      cases v with
      | inl e => exact Empty.elim e
      | inr i =>
          exact ⟨vEq (Fin.castSucc i) (Fin.last k), fun _ _ _ xs y => by
            simp [vEq, realize_bv, Term.realize]⟩
  | func f ts ih =>
      rename_i l
      match l, f with
      | 0, f => exact Empty.elim f
      | _ + 2, f => exact Empty.elim f
      | 1, () =>
          rcases ih 0 with ⟨θ₀, hθ₀⟩
          let σ₀ : Fin (k + 1) → Fin (k + 2) :=
            Fin.lastCases (Fin.last (k + 1)) (fun i => Fin.castSucc (Fin.castSucc i))
          let σr : Fin 2 → Fin (k + 2) :=
            pair2 (Fin.last (k + 1)) (Fin.castSucc (Fin.last k))
          refine ⟨BoundedFormula.ex (substVars σ₀ θ₀ ⊓ substVars σr fRank),
            fun M _ hM xs y => ?_⟩
          rw [BoundedFormula.realize_ex]
          have hval : ∀ z : M,
              (substVars σ₀ θ₀ ⊓ substVars σr fRank).Realize Empty.elim
                (Fin.snoc (Fin.snoc xs y) z) ↔
              (@Term.realize opLang M (opStructOfZFC M hM) _ (Sum.elim Empty.elim xs) (ts 0) = z ∧
                @OXi M (opStructOfZFC M hM) z = y) := by
            intro z
            rw [BoundedFormula.realize_inf, realize_substVars, realize_substVars, realize_fRank]
            have hc : Fin.snoc (Fin.snoc xs y) z ∘ σ₀ = Fin.snoc xs z := by
              funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [σ₀]
            rw [hc, hθ₀ M hM xs z]
            have hsr : Fin.snoc (Fin.snoc xs y) z ∘ σr = pair2 z y := by
              funext i; refine Fin.cases ?_ (fun j => ?_) i
              · simp [σr]
              · rw [Subsingleton.elim j 0]
                exact (Fin.snoc_castSucc (α := fun _ => M) z (Fin.snoc xs y) (Fin.last k)).trans
                  (Fin.snoc_last (α := fun _ => M) y xs)
            rw [hsr]
            exact and_congr_right fun _ => (opStructOfZFC_xi_eq hM).symm
          simp only [hval]
          have hfunc : @Term.realize opLang M (opStructOfZFC M hM) _ (Sum.elim Empty.elim xs)
              (Term.func (L := opLang) (l := 1) () ts) =
              @OXi M (opStructOfZFC M hM)
                (@Term.realize opLang M (opStructOfZFC M hM) _ (Sum.elim Empty.elim xs) (ts 0)) :=
            congrArg (@Language.Structure.funMap opLang M (opStructOfZFC M hM) 1 ())
              (funext fun i => by rw [Subsingleton.elim i 0])
          rw [hfunc]
          exact ⟨fun ⟨_, h1, h2⟩ => by rw [h1, h2], fun h => ⟨_, rfl, h⟩⟩

lemma translate_op_to_set :
    ∀ {k : ℕ} (ψ : opLang.BoundedFormula Empty k),
      ∃ ψ' : setLang.BoundedFormula Empty k,
        ∀ (M : Type u) [setLang.Structure M] (hM : M ⊨ ZFC) (xs : Fin k → M),
          ψ'.Realize Empty.elim xs ↔
            @BoundedFormula.Realize opLang M (opStructOfZFC M hM) Empty k ψ Empty.elim xs
  | _, BoundedFormula.falsum => ⟨BoundedFormula.falsum, fun _ _ _ _ => Iff.rfl⟩
  | k, BoundedFormula.equal t₁ t₂ => by
      rcases translate_op_term t₁ with ⟨θ₁, hθ₁⟩
      rcases translate_op_term t₂ with ⟨θ₂, hθ₂⟩
      refine ⟨BoundedFormula.ex (θ₁ ⊓ θ₂), fun M instM hM xs => ?_⟩
      rw [@BoundedFormula.realize_ex setLang M instM]
      have heq : ∀ y : M, (θ₁ ⊓ θ₂).Realize Empty.elim (Fin.snoc xs y) ↔
          (@Term.realize opLang M (opStructOfZFC M hM) _ (Sum.elim Empty.elim xs) t₁ = y ∧
            @Term.realize opLang M (opStructOfZFC M hM) _ (Sum.elim Empty.elim xs) t₂ = y) :=
        fun y => (@BoundedFormula.realize_inf setLang M instM _ _ _ _ _ _).trans
          (and_congr (hθ₁ M hM xs y) (hθ₂ M hM xs y))
      simp only [heq]
      exact ⟨fun ⟨_, h1, h2⟩ => h1.trans h2.symm, fun h => ⟨_, rfl, h.symm⟩⟩
  | k, @BoundedFormula.rel _ _ _ 2 () ts => by
      rcases translate_op_term (ts 0) with ⟨θ₀, hθ₀⟩
      rcases translate_op_term (ts 1) with ⟨θ₁, hθ₁⟩
      let σ₀ : Fin (k + 1) → Fin (k + 2) :=
        Fin.lastCases (Fin.castSucc (Fin.last k)) (fun i => Fin.castSucc (Fin.castSucc i))
      let σ₁ : Fin (k + 1) → Fin (k + 2) :=
        Fin.lastCases (Fin.last (k + 1)) (fun i => Fin.castSucc (Fin.castSucc i))
      refine ⟨BoundedFormula.ex (BoundedFormula.ex
        (substVars σ₀ θ₀ ⊓ (substVars σ₁ θ₁ ⊓
          vMem (Fin.last (k + 1)) (Fin.castSucc (Fin.last k))))),
        fun M instM hM xs => ?_⟩
      rw [@BoundedFormula.realize_ex setLang M instM]
      have hinner : ∀ a : M,
          (BoundedFormula.ex (substVars σ₀ θ₀ ⊓ (substVars σ₁ θ₁ ⊓
            vMem (Fin.last (k + 1)) (Fin.castSucc (Fin.last k))))).Realize Empty.elim
              (Fin.snoc xs a) ↔
          ∃ b : M,
            @Term.realize opLang M (opStructOfZFC M hM) _ (Sum.elim Empty.elim xs) (ts 0) = a ∧
            @Term.realize opLang M (opStructOfZFC M hM) _ (Sum.elim Empty.elim xs) (ts 1) = b ∧
            SMem b a := by
        intro a
        rw [@BoundedFormula.realize_ex setLang M instM]
        refine exists_congr fun b => ?_
        rw [@BoundedFormula.realize_inf setLang M instM,
          @BoundedFormula.realize_inf setLang M instM,
          @realize_substVars setLang M instM, @realize_substVars setLang M instM,
          @realize_vMem M instM]
        have hc0 : Fin.snoc (Fin.snoc xs a) b ∘ σ₀ = Fin.snoc xs a := by
          funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [σ₀]
        have hc1 : Fin.snoc (Fin.snoc xs a) b ∘ σ₁ = Fin.snoc xs b := by
          funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [σ₁]
        rw [hc0, hc1, @hθ₀ M instM hM xs a, @hθ₁ M instM hM xs b]
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
      simp only [hinner]
      change (∃ a b : M, _ = a ∧ _ = b ∧ SMem b a) ↔
        SMem (@Term.realize opLang M (opStructOfZFC M hM) _ (Sum.elim Empty.elim xs) (ts 1))
          (@Term.realize opLang M (opStructOfZFC M hM) _ (Sum.elim Empty.elim xs) (ts 0))
      exact ⟨fun ⟨_, _, h0, h1, hm⟩ => by rw [h0, h1]; exact hm,
        fun hm => ⟨_, _, rfl, rfl, hm⟩⟩
  | _, @BoundedFormula.rel _ _ _ 0 r _ => Empty.elim r
  | _, @BoundedFormula.rel _ _ _ 1 r _ => Empty.elim r
  | _, @BoundedFormula.rel _ _ _ (_ + 3) r _ => Empty.elim r
  | _, BoundedFormula.imp f₁ f₂ => by
      rcases translate_op_to_set f₁ with ⟨g₁, hg₁⟩
      rcases translate_op_to_set f₂ with ⟨g₂, hg₂⟩
      exact ⟨g₁.imp g₂, fun M _ hM xs => imp_congr (hg₁ M hM xs) (hg₂ M hM xs)⟩
  | _, BoundedFormula.all f => by
      rcases translate_op_to_set f with ⟨g, hg⟩
      exact ⟨g.all, fun M _ hM xs => forall_congr' fun a => hg M hM (Fin.snoc xs a)⟩

lemma opStructOfZFC_models_OPT {M : Type u} [setLang.Structure M] (hM : M ⊨ ZFC) :
    @Theory.Model opLang M (opStructOfZFC M hM) OPTheory := by
  let instOP : opLang.Structure M := opStructOfZFC M hM
  have hpred : ∀ P x : M, @OPred M instOP P x ↔ SMem x P := fun _ _ => Iff.rfl
  have hoord : ∀ α : M, @OOrd M instOP α ↔ SOrd α := fun α =>
    ⟨fun h => h.1, fun h => ⟨h, fun _ hco => zfc_ext hM hco⟩⟩
  have holt : ∀ α β : M, @OLt M instOP α β ↔ (SOrd α ∧ SOrd β ∧ SMem α β) := fun α β => by
    simp [OLt, hoord, hpred]
  have hole : ∀ α β : M, @OLe M instOP α β ↔ (SOrd α ∧ SOrd β ∧ (SMem α β ∨ α = β)) := by
    intro α β; simp only [OLe, holt, hoord]; tauto
  have hxi : ∀ P : M, SRank P (@OXi M instOP P) := opStructOfZFC_xi hM
  rw [@Theory.model_iff opLang M instOP OPTheory]
  intro σ hσ
  rcases hσ with (hbase | ⟨n, ψ, rfl⟩) | ⟨n, φ, rfl⟩
  · rcases hbase with rfl | rfl | rfl | rfl | rfl
    · -- opOrders
      let _ : opLang.Structure M := instOP
      simp only [opOrders, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
        BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_fOrd,
        BoundedFormula.realize_bdEqual, realize_fXi, realize_bv, hoord]
      intro P; exact ⟨OXi P, by simpa [Fin.snoc] using srank_ord (hxi P), by simp [Fin.snoc]⟩
    · -- opOrdering
      let _ : opLang.Structure M := instOP
      simp only [opOrdering, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
        BoundedFormula.realize_inf, BoundedFormula.realize_imp, realize_fOrd,
        realize_fOrdLt, realize_fOrdLe, realize_fPred, realize_fXi, realize_bv,
        hoord, holt, hole, hpred]
      intro P
      rcases srank_spec hM P (hxi P) with ⟨hPo, hPlt, hPmin⟩
      refine ⟨by simpa [Fin.snoc] using hPo,
        fun q hq => by
          have hq' : SMem q P := by simpa [Fin.snoc] using hq
          simpa [Fin.snoc] using
            (⟨srank_ord (hxi q), hPo, hPlt q (OXi q) hq' (hxi q)⟩ :
              SOrd (OXi q) ∧ SOrd (OXi P) ∧ SMem (OXi q) (OXi P)),
        fun α ⟨hα, hall⟩ => ?_⟩
      have hα' : SOrd α := by simpa [Fin.snoc] using hα
      have hle : SMem (OXi P) α ∨ OXi P = α := hPmin α hα' fun q γ hqP hqγ => by
        have heq : γ = OXi q := srank_unique hM hqγ (hxi q)
        subst heq
        have h3 := hall q (by simpa [Fin.snoc] using hqP)
        exact (by simpa [Fin.snoc] using h3 : SOrd (OXi q) ∧ SOrd α ∧ SMem (OXi q) α).2.2
      simpa [Fin.snoc] using (⟨hPo, hα', hle⟩ : SOrd (OXi P) ∧ SOrd α ∧ _)
    · -- opInfinity
      let _ : opLang.Structure M := instOP
      simp only [opInfinity, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
        BoundedFormula.realize_all, BoundedFormula.realize_inf, BoundedFormula.realize_imp,
        BoundedFormula.realize_not, realize_fOrd, realize_fOrdLt, realize_fPred, realize_bv,
        hoord, holt, hpred]
      rcases zfc_infinity hM with ⟨w, ⟨e₀, he₀, he₀w⟩, hwstep⟩
      rcases zfc_sep hM (n := 0) (IsFO.snat 0) default w with ⟨om, hom⟩
      have hom_nat : ∀ x : M, SMem x om → SIsNat x := fun x hx =>
        by simpa [Fin.snoc] using ((hom x).mp hx).2
      have he₀_om : SMem e₀ om := (hom e₀).mpr
        ⟨he₀w, by simpa [Fin.snoc] using sisnat_empty he₀⟩
      have hom_step : ∀ x : M, SMem x om → ∃ s : M, SIsSucc s x ∧ SMem s om := fun x hx => by
        rcases hwstep x ((hom x).mp hx).1 with ⟨s, hs, hsw⟩
        exact ⟨s, hs, (hom s).mpr ⟨hsw, by
          simpa [Fin.snoc] using sisnat_succ hM (hom_nat x hx) hs⟩⟩
      have hom_ord : SOrd om := by
        intro β hβ
        have hβn : SIsNat β := hom_nat β hβ
        have hsub : SSub β om := by
          intro γ hγ
          by_contra hγn
          rcases zfc_succ hM β with ⟨sβ, hsβ⟩
          have hfo : IsFO (L := setLang) (M := M) (k := 2)
              (fun xs => ∃ z : M, SMem z (xs 1) ∧ ¬ SMem z (xs 0)) :=
            IsFO.ex (IsFO.and (IsFO.smem 2 1) (IsFO.not (IsFO.smem 2 0)))
          rcases zfc_sep hM hfo (fun _ => om) sβ with ⟨B, hB⟩
          rcases zfc_foundation hM B ⟨β, (hB β).mpr ⟨(hsβ β).mpr (Or.inr rfl), by
            simpa [Fin.snoc] using ⟨γ, hγ, hγn⟩⟩⟩ with ⟨m, hmB, hmmin⟩
          rcases (hB m).mp hmB with ⟨hms, hmbad⟩
          rcases (by simpa [Fin.snoc] using hmbad : ∃ z, SMem z m ∧ ¬ SMem z om)
            with ⟨z, hzm, hzn⟩
          have hmn : SIsNat m := sisnat_of_mem (sisnat_succ hM hβn hsβ) hms
          have hznat : SIsNat z := sisnat_of_mem hmn hzm
          rcases hznat.2.1 with hze | ⟨k, hzk⟩
          · have : z = e₀ := zfc_ext hM fun t =>
              ⟨fun h => False.elim (hze t h), fun h => False.elim (he₀ t h)⟩
            exact hzn (this ▸ he₀_om)
          · have hkz : SMem k z := (hzk k).mpr (Or.inr rfl)
            have hkom : SMem k om := by
              by_contra hkn
              exact hmmin z ⟨(hB z).mpr ⟨sord_trans (sisnat_succ hM hβn hsβ).1 hzm hms,
                by simpa [Fin.snoc] using ⟨k, hkz, hkn⟩⟩, hzm⟩
            rcases hom_step k hkom with ⟨sk, hsk, hskom⟩
            have : z = sk := zfc_ext hM fun t => (hzk t).trans (hsk t).symm
            exact hzn (this ▸ hskom)
        exact ⟨⟨hsub, fun heq => smem_irrefl hM β (heq ▸ hβ)⟩, fun γ hγ => (hβn.1 γ hγ).1⟩
      refine ⟨om, by simpa [Fin.snoc] using hom_ord,
        ⟨e₀, fun z => by simpa [Fin.snoc] using he₀ z,
          by simpa [Fin.snoc] using (⟨sord_empty he₀, hom_ord, he₀_om⟩ : SOrd e₀ ∧ _)⟩,
        fun α hα => ?_⟩
      have hα' : SOrd α ∧ SOrd om ∧ SMem α om := by simpa [Fin.snoc] using hα
      rcases hom_step α hα'.2.2 with ⟨β, hβ, hβom⟩
      have hβo : SOrd β := (hom_nat β hβom).1
      exact ⟨β, by simpa [Fin.snoc] using (⟨hα'.1, hβo, (hβ α).mpr (Or.inr rfl)⟩ : SOrd α ∧ _),
        by simpa [Fin.snoc] using (⟨hβo, hom_ord, hβom⟩ : SOrd β ∧ _)⟩
    · -- opExtensionality
      let _ : opLang.Structure M := instOP
      simp only [opExtensionality, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
        BoundedFormula.realize_imp, realize_fCoPred, vEq, BoundedFormula.realize_bdEqual,
        realize_bv, OCoPred, hpred]
      intro P Q h; exact zfc_ext hM fun z => by simpa [Fin.snoc] using h z
    · -- opChoice
      let _ : opLang.Structure M := instOP
      simp only [opChoice, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
        BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
        realize_fPred, vEq, BoundedFormula.realize_bdEqual, realize_bv, hpred]
      intro A hA
      rcases zfc_choice hM A (fun x hx => by
        rcases hA x (by simpa [Fin.snoc] using hx) with ⟨⟨z, hz⟩, hy⟩
        refine ⟨⟨z, by simpa [Fin.snoc] using hz⟩, fun y hya ⟨w, hwx, hwy⟩ => ?_⟩
        simpa [Fin.snoc] using hy y (by simpa [Fin.snoc] using hya)
          ⟨w, by simpa [Fin.snoc] using hwx, by simpa [Fin.snoc] using hwy⟩) with ⟨c, hc⟩
      refine ⟨c, fun x hx => ?_⟩
      rcases hc x (by simpa [Fin.snoc] using hx) with ⟨z, ⟨hzx, hzc⟩, hu⟩
      refine ⟨z, ⟨by simpa [Fin.snoc] using hzx, by simpa [Fin.snoc] using hzc⟩,
        fun z' ⟨hz'x, hz'c⟩ => ?_⟩
      simpa [Fin.snoc] using hu z' ⟨by simpa [Fin.snoc] using hz'x, by simpa [Fin.snoc] using hz'c⟩
  · -- opComprehension
    rcases translate_op_to_set ψ with ⟨ψ', hψ'⟩
    let _ : opLang.Structure M := instOP
    simp only [opComprehension, realize_closeAll, BoundedFormula.realize_all,
      BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_iff,
      BoundedFormula.realize_inf, realize_fOrd, realize_fPred, realize_fOrdLe,
      realize_fXi, realize_bv, realize_substVars, hoord, hole, hpred]
    intro u α hα
    have hα' : SOrd α := by simpa using hα
    rcases zfc_stage_exists hM hα' with ⟨V, hV⟩
    rcases zfc_sep hM (n := n + 1) ⟨ψ', hψ' M hM⟩ (Fin.snoc u α) V with ⟨P, hP⟩
    refine ⟨P, fun q => ?_⟩
    simp only [Fin.snoc_last, Fin.snoc_castSucc]
    refine (hP q).trans ?_
    have hViff : SMem q V ↔ (SOrd (OXi q) ∧ SOrd α ∧ (SMem (OXi q) α ∨ OXi q = α)) := by
      rw [hV q]
      exact ⟨fun ⟨γ, hqγ, hle⟩ =>
        ⟨srank_ord (hxi q), hα', (srank_unique hM (hxi q) hqγ) ▸ hle⟩,
        fun ⟨_, _, hle⟩ => ⟨OXi q, hxi q, hle⟩⟩
    refine and_congr hViff ?_
    have heq : (Fin.snoc (Fin.snoc (Fin.snoc u α) P) q ∘
        Fin.lastCases (Fin.last (n + 2))
          (Fin.lastCases (Fin.castSucc (Fin.castSucc (Fin.last n)))
            (fun j : Fin n => Fin.castSucc (Fin.castSucc (Fin.castSucc j))))) =
        Fin.snoc (Fin.snoc u α) q := by
      funext i; refine Fin.lastCases ?_ (Fin.lastCases ?_ fun j => ?_) i <;> simp
    rw [heq]
  · -- opInaccessibility
    rcases translate_op_to_set φ with ⟨φ', hφ'⟩
    let _ : opLang.Structure M := instOP
    simp only [opInaccessibility, realize_closeAll, BoundedFormula.realize_imp,
      BoundedFormula.realize_not, BoundedFormula.realize_all, BoundedFormula.realize_ex,
      BoundedFormula.realize_inf, realize_fOrd, realize_fPred, realize_fOrdLe,
      realize_substVars, vEq, BoundedFormula.realize_bdEqual, realize_bv,
      hoord, hole, hpred]
    rintro u htot ⟨P, hunb⟩
    have htot' : ∀ q : M, ∃ y : M,
        φ'.Realize Empty.elim (Fin.snoc (Fin.snoc u q) y) ∧
        ∀ y' : M, φ'.Realize Empty.elim (Fin.snoc (Fin.snoc u q) y') → y' = y := by
      intro q
      rcases htot q with ⟨y, hy, hun⟩
      refine ⟨y, (hφ' M hM _).mpr hy, fun y' hy' => ?_⟩
      have hy'' := (hφ' M hM _).mp hy'
      have hcomp : (Fin.snoc (Fin.snoc (Fin.snoc u q) y) y' ∘
          Fin.lastCases (Fin.last (n + 2))
            (Fin.lastCases (Fin.castSucc (Fin.castSucc (Fin.last n)))
              (fun j : Fin n => Fin.castSucc (Fin.castSucc (Fin.castSucc j))))) =
          Fin.snoc (Fin.snoc u q) y' := by
        funext i; refine Fin.lastCases ?_ (Fin.lastCases ?_ fun j => ?_) i <;> simp
      simpa only [Fin.snoc_last, Fin.snoc_castSucc] using hun y' (hcomp.symm ▸ hy'')
    rcases zfc_rep hM (n := n) ⟨φ', fun _ => Iff.rfl⟩ u P (fun q _ => htot' q) with ⟨B, hB⟩
    rcases zfc_rank_exists hM B with ⟨α, hα⟩
    rcases srank_spec hM B hα with ⟨hαo, hαlt, _⟩
    rcases hunb α (by simpa only [Fin.snoc_last] using hαo) with ⟨q, hqP, y, hφqy, hle⟩
    simp only [Fin.snoc_last, Fin.snoc_castSucc] at hqP hle
    have hφ'' : @BoundedFormula.Realize opLang M instOP _ _ φ Empty.elim
        (Fin.snoc (Fin.snoc u q) y) := by
      convert hφqy using 1
      funext i; refine Fin.lastCases ?_ (Fin.lastCases ?_ fun j => ?_) i <;> simp
    have hyB : SMem y B := (hB y).mpr ⟨q, hqP, (hφ' M hM _).mpr hφ''⟩
    have hylt : SMem y α := hαlt y y hyB (srank_of_sord hM hle.2.1)
    rcases hle.2.2 with hαy | heq
    · exact smem_irrefl hM y (sord_trans hle.2.1 hylt hαy)
    · exact smem_irrefl hM y (heq ▸ hylt)

/-! ### Part 6: Packaging the bi-interpretation `BiInterpretable.{u} OPTheory ZFC` -/

/-- Translation `τ : opLang → setLang` interpreting `OPTheory` in `ZFC`. -/
def opInZFC : Translation opLang setLang where
  dom := vEq 0 0
  eqRel := vEq 0 1
  rel {k} :=
    match k with
    | 2 => fun _ => vMem 1 0
    | 0 => Empty.elim
    | 1 => Empty.elim
    | _ + 3 => Empty.elim
  funGraph {k} :=
    match k with
    | 1 => fun _ => fRank
    | 0 => Empty.elim
    | _ + 2 => Empty.elim

/-- Translation `σ : setLang → opLang` interpreting `ZFC` in `OPTheory`. -/
def zfcInOP : Translation setLang opLang where
  dom := vEq 0 0
  eqRel := vEq 0 1
  rel {k} :=
    match k with
    | 2 => fun _ => fPred (bv 1) (bv 0)
    | 0 => Empty.elim
    | 1 => Empty.elim
    | _ + 3 => Empty.elim
  funGraph {_} f := Empty.elim f

/-- Equivalence between `M` and `τ.QuotDom M` when `τ.dom` is `x = x` and `τ.eqRel` is `x = y`. -/
def idQuotEquiv {L₁ L₂ : FirstOrder.Language} (τ : Translation L₁ L₂)
    (M : Type u) [L₂.Structure M]
    (hdom : τ.dom = vEq 0 0) (heq : τ.eqRel = vEq 0 1) :
    M ≃ τ.QuotDom M where
  toFun x := Quot.mk (τ.Eqv M) ⟨x, by
    change τ.dom.Realize Empty.elim (fun _ => x); rw [hdom]; rfl⟩
  invFun := Quot.lift (fun a : τ.Carrier M => a.1) (fun a b h => by
    change τ.eqRel.Realize Empty.elim (pair2 a.1 b.1) at h
    rw [heq] at h; exact h)
  left_inv _ := rfl
  right_inv := Quot.ind fun _ => congrArg (Quot.mk (τ.Eqv M)) (Subtype.ext rfl)

lemma equiv_models {L : FirstOrder.Language} {A B : Type u} [L.Structure A] [L.Structure B]
    {T : L.Theory} (e : A ≃[L] B) (hA : A ⊨ T) : B ⊨ T := by
  rw [Theory.model_iff] at hA ⊢
  intro φ hφ
  exact (StrongHomClass.realize_sentence e φ).mp (hA φ hφ)

lemma idQuot_eq_iff {L₁ L₂ : FirstOrder.Language} (τ : Translation L₁ L₂)
    (M : Type u) [L₂.Structure M] (heq : τ.eqRel = vEq 0 1)
    (a b : τ.Carrier M) :
    Quot.mk (τ.Eqv M) a = Quot.mk (τ.Eqv M) b ↔ a.1 = b.1 := by
  constructor
  · intro h
    exact congrArg (Quot.lift (fun c : τ.Carrier M => c.1)
      (fun c d hcd => by
        change τ.eqRel.Realize Empty.elim (pair2 c.1 d.1) at hcd
        rw [heq] at hcd; exact hcd)) h
  · intro h; exact congrArg (Quot.mk (τ.Eqv M)) (Subtype.ext h)

lemma fin2_eq_pair2 {α : Type*} (f : Fin 2 → α) : f = pair2 (f 0) (f 1) := by
  funext i; refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.elim0 k) j) i <;> rfl

lemma snoc1_eq_pair2 {α : Type*} (f : Fin 1 → α) (a : α) :
    Fin.snoc f a = pair2 (f 0) a := by
  rw [fin2_eq_pair2 (Fin.snoc f a)]; rfl

lemma opInZFC_isInterpretation : IsInterpretation.{u} OPTheory ZFC opInZFC := by
  intro M _ hM
  rcases zfc_empty hM with ⟨e₀, _⟩
  have heqv : ∀ a b : opInZFC.Carrier M, opInZFC.Eqv M a b ↔ a.1 = b.1 :=
    fun _ _ => Iff.rfl
  have hadm : opInZFC.Admissible M := by
    refine ⟨⟨⟨e₀, rfl⟩⟩,
      ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩, ?_, ?_, ?_⟩
    · intro k R xs ys hxy hrel
      have : (fun i => (xs i).1) = (fun i => (ys i).1) := funext hxy
      exact this ▸ hrel
    · intro k f xs ys a b hxy hab hfg
      have hx : (fun i => (xs i).1) = (fun i => (ys i).1) := funext hxy
      have ha : a.1 = b.1 := hab
      rw [← hx, ← ha]; exact hfg
    · intro k f xs
      match k, f with
      | 1, () =>
          rcases zfc_rank_exists hM (xs 0).1 with ⟨α, hα⟩
          refine ⟨⟨α, rfl⟩, ?_, fun b hb => ?_⟩
          · change fRank.Realize Empty.elim _
            rw [snoc1_eq_pair2, realize_fRank]; exact hα
          · change fRank.Realize Empty.elim _ at hb
            rw [snoc1_eq_pair2, realize_fRank] at hb
            exact srank_unique hM hα hb
  refine ⟨hadm, ?_⟩
  let eqv := idQuotEquiv opInZFC M rfl rfl
  let instM := opStructOfZFC M hM
  let instQ : opLang.Structure (opInZFC.QuotDom M) :=
    { funMap := fun f xs => eqv (@Language.Structure.funMap opLang M instM _ f (fun i => eqv.symm (xs i)))
      RelMap := fun R xs => @Language.Structure.RelMap opLang M instM _ R (fun i => eqv.symm (xs i)) }
  have hind : opInZFC.InducesStructure M instQ := by
    refine ⟨?_, ?_⟩
    · intro k R xs
      match k, R with
      | 2, () =>
          change SMem (xs 1).1 (xs 0).1 ↔ (vMem 1 0).Realize Empty.elim (fun i => (xs i).1)
          exact (realize_vMem (M := M) 1 0 (fun i => (xs i).1)).symm
    · intro k f xs a
      match k, f with
      | 1, () =>
          change eqv (@OXi M instM (xs 0).1) = Quot.mk _ a ↔
            fRank.Realize Empty.elim (Fin.snoc (fun i => (xs i).1) a.1)
          rw [snoc1_eq_pair2, @realize_fRank M _]
          exact (idQuot_eq_iff opInZFC M rfl ⟨@OXi M instM (xs 0).1, rfl⟩ a).trans
            (opStructOfZFC_xi_eq hM)
  have hiso : @Language.Equiv opLang M (opInZFC.QuotDom M) instM instQ :=
    { toEquiv := eqv
      map_fun' := fun f xs => by
        change eqv (@Language.Structure.funMap opLang M instM _ f xs) =
          eqv (@Language.Structure.funMap opLang M instM _ f (fun i => eqv.symm (eqv (xs i))))
        simp
      map_rel' := fun R xs => by
        change @Language.Structure.RelMap opLang M instM _ R (fun i => eqv.symm (eqv (xs i))) ↔
          @Language.Structure.RelMap opLang M instM _ R xs
        simp }
  have hmod : @Theory.Model opLang (opInZFC.QuotDom M) instQ OPTheory := by
    let _ : opLang.Structure M := instM
    let _ : opLang.Structure (opInZFC.QuotDom M) := instQ
    exact equiv_models hiso (opStructOfZFC_models_OPT hM)
  exact ⟨instQ, hind, hmod⟩

lemma zfcInOP_isInterpretation : IsInterpretation.{u} ZFC OPTheory zfcInOP := by
  intro N _ hN
  rcases opt_infinity hN with ⟨lam, _⟩
  have hadm : zfcInOP.Admissible N := by
    refine ⟨⟨⟨lam, rfl⟩⟩,
      ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩, ?_, ?_, ?_⟩
    · intro k R xs ys hxy hrel
      have : (fun i => (xs i).1) = (fun i => (ys i).1) := funext hxy
      exact this ▸ hrel
    · intro _ f; exact Empty.elim f
    · intro _ f; exact Empty.elim f
  refine ⟨hadm, ?_⟩
  let eqv := idQuotEquiv zfcInOP N rfl rfl
  let instN := setStructOfOP N
  let instQ : setLang.Structure (zfcInOP.QuotDom N) :=
    { funMap := fun f => Empty.elim f
      RelMap := fun R xs => @Language.Structure.RelMap setLang N instN _ R (fun i => eqv.symm (xs i)) }
  have hind : zfcInOP.InducesStructure N instQ := by
    refine ⟨?_, fun f => Empty.elim f⟩
    intro k R xs
    match k, R with
    | 2, () =>
        change OPred (xs 1).1 (xs 0).1 ↔
          (fPred (bv 1) (bv 0)).Realize Empty.elim (fun i => (xs i).1)
        exact (realize_fPred (N := N) (bv 1) (bv 0) (fun i => (xs i).1)).symm
  have hiso : @Language.Equiv setLang N (zfcInOP.QuotDom N) instN instQ :=
    { toEquiv := eqv
      map_fun' := fun f => Empty.elim f
      map_rel' := fun R xs => by
        change @Language.Structure.RelMap setLang N instN _ R (fun i => eqv.symm (eqv (xs i))) ↔
          @Language.Structure.RelMap setLang N instN _ R xs
        simp }
  have hmod : @Theory.Model setLang (zfcInOP.QuotDom N) instQ ZFC := by
    let _ : setLang.Structure N := instN
    let _ : setLang.Structure (zfcInOP.QuotDom N) := instQ
    exact equiv_models hiso (setStructOfOP_models_ZFC hN)
  exact ⟨instQ, hind, hmod⟩

lemma equiv_realize_bf {L : FirstOrder.Language} {A B : Type u} [L.Structure A] [L.Structure B]
    {k : ℕ} (e : A ≃[L] B) (φ : L.BoundedFormula Empty k) (xs : Fin k → A) :
    φ.Realize Empty.elim (e ∘ xs) ↔ φ.Realize Empty.elim xs := by
  have h := StrongHomClass.realize_boundedFormula e φ (v := Empty.elim) (xs := xs)
  rwa [Subsingleton.elim ((e : A → B) ∘ Empty.elim) Empty.elim] at h

lemma compIso_OPT : DefinesCompIso.{u} OPTheory opInZFC zfcInOP (vEq 0 1) := by
  intro N _ hN inst₂ hind₂ inst₁ hind₁
  let e₁ : N ≃ zfcInOP.QuotDom N := idQuotEquiv zfcInOP N rfl rfl
  let e₂ : zfcInOP.QuotDom N ≃ @Translation.QuotDom opLang setLang opInZFC (zfcInOP.QuotDom N) inst₂ :=
    @idQuotEquiv opLang setLang opInZFC (zfcInOP.QuotDom N) inst₂ rfl rfl
  let hrel₂ : @Language.Equiv setLang N (zfcInOP.QuotDom N) (setStructOfOP N) inst₂ :=
    @Language.Equiv.mk setLang N (zfcInOP.QuotDom N) (setStructOfOP N) inst₂ e₁
      (fun f => Empty.elim f)
      (fun {k} R xs => by
        match k, R with
        | 2, () =>
            exact (hind₂.1 (k := 2) () (fun i => ⟨xs i, rfl⟩)).trans
              (realize_fPred (bv 1) (bv 0) xs))
  have hfun_iso : ∀ (x₀ : N),
      @Language.Structure.funMap opLang _ inst₁ 1 () (fun _ => e₂ (e₁ x₀)) =
        e₂ (e₁ (OXi x₀)) := by
    intro x₀
    let cxs : Fin 1 → @Translation.Carrier opLang setLang opInZFC (zfcInOP.QuotDom N) inst₂ :=
      fun _ => ⟨e₁ x₀, rfl⟩
    let ca : @Translation.Carrier opLang setLang opInZFC (zfcInOP.QuotDom N) inst₂ :=
      ⟨e₁ (OXi x₀), rfl⟩
    refine (hind₁.2 (k := 1) () cxs ca).mpr ?_
    have hf : (opInZFC.funGraph (k := 1) ()) = fRank := rfl
    rw [hf, snoc1_eq_pair2]
    have hpair : pair2 ((cxs 0).1) ca.1 = hrel₂ ∘ pair2 x₀ (OXi x₀) := by
      funext i; refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
    rw [hpair]
    exact (@equiv_realize_bf setLang N (zfcInOP.QuotDom N) (setStructOfOP N) inst₂ 2
      hrel₂ fRank (pair2 x₀ (OXi x₀))).mpr
      ((@realize_fRank N (setStructOfOP N) (pair2 x₀ (OXi x₀))).mpr
        ((opt_srank_iff_xi hN x₀ (OXi x₀)).mpr rfl))
  refine ⟨{
    toEquiv := e₁.trans e₂
    map_fun' := fun {k} f xs => by
      match k, f with
      | 1, () =>
          have hxs : xs = (fun _ : Fin 1 => xs 0) :=
            funext fun i => by rw [Subsingleton.elim i 0]
          have harg : ((e₂ ∘ e₁) ∘ xs) = (fun _ : Fin 1 => e₂ (e₁ (xs 0))) :=
            funext fun i => by rw [Subsingleton.elim i 0]; rfl
          change e₂ (e₁ (Language.Structure.funMap (L := opLang) (n := 1) () xs)) =
            @Language.Structure.funMap opLang _ inst₁ 1 () ((e₂ ∘ e₁) ∘ xs)
          rw [harg, hfun_iso (xs 0)]
          exact congrArg (fun t => e₂ (e₁ (Language.Structure.funMap (L := opLang) (n := 1) () t)))
            hxs
    map_rel' := fun {k} R xs => by
      match k, R with
      | 2, () =>
          let cxs : Fin 2 → @Translation.Carrier opLang setLang opInZFC (zfcInOP.QuotDom N) inst₂ :=
            fun i => ⟨e₁ (xs i), rfl⟩
          have h1 : @Language.Structure.RelMap opLang _ inst₁ 2 ()
              (fun i => Quot.mk _ (cxs i)) ↔
              @BoundedFormula.Realize setLang (zfcInOP.QuotDom N) inst₂ _ _ (vMem 1 0)
                Empty.elim (fun i => e₁ (xs i)) := hind₁.1 (k := 2) () cxs
          have hp := hind₂.1 (k := 2) () (pair2 (⟨xs 1, rfl⟩ : zfcInOP.Carrier N) ⟨xs 0, rfl⟩)
          have hp' : @SMem (zfcInOP.QuotDom N) inst₂ (e₁ (xs 1)) (e₁ (xs 0)) ↔
              OPred (xs 0) (xs 1) := by
            have hr := @realize_fPred N _ 2 Empty.elim (bv 1) (bv 0)
              (fun i => (pair2 (⟨xs 1, rfl⟩ : zfcInOP.Carrier N) ⟨xs 0, rfl⟩ i).1)
            have hfn : (fun i : Fin 2 => Quot.mk (zfcInOP.Eqv N)
                (pair2 (⟨xs 1, rfl⟩ : zfcInOP.Carrier N) ⟨xs 0, rfl⟩ i)) =
                pair2 (e₁ (xs 1)) (e₁ (xs 0)) := by
              funext i; refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
            exact (Iff.of_eq (congrArg (@Language.Structure.RelMap setLang _ inst₂ 2 ())
              hfn.symm)).trans (hp.trans hr)
          have h2 := (@realize_vMem (zfcInOP.QuotDom N) inst₂ 2 Empty.elim 1 0
            (fun i => e₁ (xs i))).trans hp'
          have hxs : Language.Structure.RelMap (L := opLang) (n := 2) () xs ↔ OPred (xs 0) (xs 1) :=
            by change Language.Structure.RelMap (L := opLang) (n := 2) () xs ↔
                Language.Structure.RelMap (L := opLang) (n := 2) () (pair2 (xs 0) (xs 1))
               rw [← fin2_eq_pair2 xs]
          exact h1.trans (h2.trans hxs.symm) }, ?_⟩
  intro a b c hc
  have hq := @idQuot_eq_iff opLang setLang opInZFC (zfcInOP.QuotDom N) inst₂ rfl ⟨e₁ a, rfl⟩ c
  refine hq.trans ?_
  rw [hc]
  exact idQuot_eq_iff zfcInOP N rfl ⟨a, rfl⟩ b

lemma compIso_ZFC : DefinesCompIso.{u} ZFC zfcInOP opInZFC (vEq 0 1) := by
  intro M _ hM inst₂ hind₂ inst₁ hind₁
  let e₁ : M ≃ opInZFC.QuotDom M := idQuotEquiv opInZFC M rfl rfl
  let e₂ : opInZFC.QuotDom M ≃ @Translation.QuotDom setLang opLang zfcInOP (opInZFC.QuotDom M) inst₂ :=
    @idQuotEquiv setLang opLang zfcInOP (opInZFC.QuotDom M) inst₂ rfl rfl
  refine ⟨{
    toEquiv := e₁.trans e₂
    map_fun' := fun f => Empty.elim f
    map_rel' := fun {k} R xs => by
      match k, R with
      | 2, () =>
          let cxs : Fin 2 → @Translation.Carrier setLang opLang zfcInOP (opInZFC.QuotDom M) inst₂ :=
            fun i => ⟨e₁ (xs i), rfl⟩
          have h1 : @Language.Structure.RelMap setLang _ inst₁ 2 ()
              (fun i => Quot.mk _ (cxs i)) ↔
              @BoundedFormula.Realize opLang (opInZFC.QuotDom M) inst₂ _ _ (fPred (bv 1) (bv 0))
                Empty.elim (fun i => e₁ (xs i)) := hind₁.1 (k := 2) () cxs
          have hp := hind₂.1 (k := 2) () (pair2 (⟨xs 1, rfl⟩ : opInZFC.Carrier M) ⟨xs 0, rfl⟩)
          have hp' : @OPred (opInZFC.QuotDom M) inst₂ (e₁ (xs 1)) (e₁ (xs 0)) ↔
              SMem (xs 0) (xs 1) := by
            have hr := @realize_vMem M _ 2 Empty.elim 1 0
              (fun i => (pair2 (⟨xs 1, rfl⟩ : opInZFC.Carrier M) ⟨xs 0, rfl⟩ i).1)
            have hfn : (fun i : Fin 2 => Quot.mk (opInZFC.Eqv M)
                (pair2 (⟨xs 1, rfl⟩ : opInZFC.Carrier M) ⟨xs 0, rfl⟩ i)) =
                pair2 (e₁ (xs 1)) (e₁ (xs 0)) := by
              funext i; refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
            exact (Iff.of_eq (congrArg (@Language.Structure.RelMap opLang _ inst₂ 2 ())
              hfn.symm)).trans (hp.trans hr)
          have h2 := (@realize_fPred (opInZFC.QuotDom M) inst₂ 2 Empty.elim (bv 1) (bv 0)
            (fun i => e₁ (xs i))).trans hp'
          have hxs : Language.Structure.RelMap (L := setLang) (n := 2) () xs ↔ SMem (xs 0) (xs 1) :=
            by change Language.Structure.RelMap (L := setLang) (n := 2) () xs ↔
                Language.Structure.RelMap (L := setLang) (n := 2) () (pair2 (xs 0) (xs 1))
               rw [← fin2_eq_pair2 xs]
          exact h1.trans (h2.trans hxs.symm) }, ?_⟩
  intro a b c hc
  have hq := @idQuot_eq_iff setLang opLang zfcInOP (opInZFC.QuotDom M) inst₂ rfl ⟨e₁ a, rfl⟩ c
  refine hq.trans ?_
  rw [hc]
  exact idQuot_eq_iff opInZFC M rfl ⟨a, rfl⟩ b

theorem main_proof : BiInterpretable.{u} OPTheory ZFC :=
  ⟨opInZFC, zfcInOP, vEq 0 1, vEq 0 1,
    opInZFC_isInterpretation, zfcInOP_isInterpretation, compIso_OPT, compIso_ZFC⟩

end OMA.P_mo_416326

/-- The first-order theory of ordered higher-order predication (with Extensionality and Choice) is
bi-interpretable with `ZFC`. -/
theorem OMA.solution : type_of% @OMA.S_mo_416326.main :=
  OMA.P_mo_416326.main_proof
