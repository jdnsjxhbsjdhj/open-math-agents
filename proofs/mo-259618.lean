import OMAStatements.S_mo_259618

/-!
Source: https://mathoverflow.net/questions/259618
Credit: @Kay0k1

Degeneration at page r is equivalent to the existence of a filtered homotopy h with dhd = d that lowers
the filtration by at most r - 1 and for which dh and hd preserve the filtration. Such homotopies can be
tensored.
-/

open scoped TensorProduct

namespace OMA.S_mo_259618

namespace FilteredComplex

variable {k : Type*} [Field k] {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

lemma sgn_apply (X : FilteredComplex k V) (x : V) : X.sgn x = (2 : k) • X.e x - x := rfl

lemma sgn_sgn (X : FilteredComplex k V) (x : V) : X.sgn (X.sgn x) = x := by
  simp only [sgn_apply, map_sub, map_smul, X.e_e]
  module

lemma d_sgn (X : FilteredComplex k V) (x : V) : X.d (X.sgn x) = - X.sgn (X.d x) := by
  simp only [sgn_apply, map_sub, map_smul, X.d_e]
  module

lemma sgn_mem (X : FilteredComplex k V) {p : ℤ} {x : V} (hx : x ∈ X.F p) : X.sgn x ∈ X.F p :=
  sub_mem (Submodule.smul_mem _ _ (X.e_mem p x hx)) hx

lemma dr_eq_zero_iff (X : FilteredComplex k V) (r : ℕ) (p : ℤ) : X.dr r p = 0 ↔
    ∀ x ∈ X.F p, X.d x ∈ X.F (p + r) → ∃ z ∈ X.F (p + 1), X.d x - X.d z ∈ X.F (p + r + 1) := by
  constructor
  · intro h x hx hdx
    have h1 := LinearMap.congr_fun h (Submodule.Quotient.mk ⟨x, hx, hdx⟩)
    have h2 := (Submodule.Quotient.mk_eq_zero _).1 h1
    have h3 : X.d x ∈ X.B r (p + r) := h2
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 h3
    obtain ⟨z, hz, rfl⟩ := hv.2
    refine ⟨z, ?_, ?_⟩
    · have : p + (r : ℤ) - r + 1 = p + 1 := by ring
      rw [this] at hz
      exact hz
    · rw [← huv, add_sub_cancel_right]
      exact hu.1
  · intro h
    refine LinearMap.ext fun y => ?_
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    change X.d x ∈ X.B r (p + r)
    obtain ⟨z, hz, hz'⟩ := h x hx.1 hx.2
    have h4 : X.d x = (X.d x - X.d z) + X.d z := by abel
    rw [h4]
    refine add_mem (Submodule.mem_sup_left ⟨hz', ?_⟩) (Submodule.mem_sup_right ⟨?_, z, ?_, rfl⟩)
    · change X.d (X.d x - X.d z) ∈ X.F _
      rw [map_sub, X.d_d, X.d_d, sub_zero]
      exact zero_mem _
    · have h5 : X.d z = X.d x - (X.d x - X.d z) := by abel
      rw [h5]
      exact sub_mem hx.2 (X.anti (by omega) hz')
    · have : p + (r : ℤ) - r + 1 = p + 1 := by ring
      rw [this]
      exact hz

lemma dr_ne_zero_iff (X : FilteredComplex k V) (r : ℕ) (p : ℤ) : X.dr r p ≠ 0 ↔
    ∃ x ∈ X.F p, X.d x ∈ X.F (p + r) ∧ ∀ z ∈ X.F (p + 1), X.d x - X.d z ∉ X.F (p + r + 1) := by
  rw [Ne, dr_eq_zero_iff]
  push Not
  rfl

lemma deg_iff (X : FilteredComplex k V) (r : ℕ) : X.DegeneratesAt r ↔
    ∀ q : ℤ, ∀ x, X.d x ∈ X.F q → ∃ z ∈ X.F (q - r + 1), X.d z = X.d x := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := X.top
    obtain ⟨b, hb⟩ := X.bot
    have key : ∀ n : ℕ, ∀ q : ℤ, b - n ≤ q → ∀ x, X.d x ∈ X.F q →
        ∃ z ∈ X.F (q - r + 1), X.d z = X.d x := by
      intro n
      induction n with
      | zero =>
        intro q hq x hx
        have h1 : X.d x ∈ X.F b := X.anti (by simpa using hq) hx
        rw [hb, Submodule.mem_bot] at h1
        exact ⟨0, zero_mem _, by rw [map_zero, h1]⟩
      | succ n ih =>
        intro q hq
        have inner : ∀ m : ℕ, ∀ x ∈ X.F (q - r + 1 - m), X.d x ∈ X.F q →
            ∃ z ∈ X.F (q - r + 1), X.d z = X.d x := by
          intro m
          induction m with
          | zero =>
            intro x hx _
            exact ⟨x, by simpa using hx, rfl⟩
          | succ m ihm =>
            intro x hx hdx
            have e1 : q - r + 1 - ((m + 1 : ℕ) : ℤ) + ((r + m : ℕ) : ℤ) = q := by push_cast; ring
            have h2 := (X.dr_eq_zero_iff (r + m) (q - r + 1 - ((m + 1 : ℕ) : ℤ))).1
              (h _ (by omega) _) x hx (by rw [e1]; exact hdx)
            rw [e1] at h2
            obtain ⟨z, hz, hz'⟩ := h2
            obtain ⟨z1, hz1, hz1'⟩ := ih (q + 1) (by push_cast at hq ⊢; omega) (x - z)
              (by rw [map_sub]; exact hz')
            have h3 : X.d z ∈ X.F q := by
              have h5 : X.d z = X.d x - (X.d x - X.d z) := by abel
              rw [h5]
              exact sub_mem hdx (X.anti (by omega) hz')
            obtain ⟨z2, hz2, hz2'⟩ := ihm z (X.anti (by push_cast; omega) hz) h3
            refine ⟨z1 + z2, add_mem (X.anti (by omega) hz1) hz2, ?_⟩
            rw [map_add, hz1', hz2', map_sub]
            abel
        intro x hx
        refine inner (q - r + 1 - a).toNat x (X.anti (a := _) (b := a) ?_ ?_) hx
        · have := Int.self_le_toNat (q - r + 1 - a)
          omega
        · rw [ha]
          trivial
    intro q x hx
    refine key (b - q).toNat q ?_ x hx
    have := Int.self_le_toNat (b - q)
    omega
  · intro h s hs p
    rw [dr_eq_zero_iff]
    intro x _ hdx
    obtain ⟨z, hz, hz'⟩ := h (p + s) x hdx
    refine ⟨z, X.anti (by omega) hz, ?_⟩
    rw [hz', sub_self]
    exact zero_mem _

/-- A linear section that respects a finite filtration. -/
lemma filtered_section {U : Type*} [AddCommGroup U] [Module k U] (F : ℤ → Submodule k V)
    (hF : Antitone F) {a b : ℤ} (ha : F a = ⊤) (hb : F b = ⊥) (g : V →ₗ[k] U) :
    ∃ s : U →ₗ[k] V, ∀ p, ∀ x ∈ F p, s (g x) ∈ F p ∧ g (s (g x)) = g x := by
  have key : ∀ n : ℕ, ∃ s : U →ₗ[k] V, ∀ p, b - n ≤ p → ∀ x ∈ F p,
      s (g x) ∈ F p ∧ g (s (g x)) = g x := by
    intro n
    induction n with
    | zero =>
      refine ⟨0, fun p hp x hx => ?_⟩
      have h1 : x ∈ F b := hF (by simpa using hp) hx
      rw [hb, Submodule.mem_bot] at h1
      subst h1
      simp
    | succ n ih =>
      obtain ⟨s, hs⟩ := ih
      set p := b - ((n + 1 : ℕ) : ℤ) with hp
      -- a section over the step p
      let g' : F p →ₗ[k] (F p).map g := (g.domRestrict (F p)).codRestrict _
        fun x => Submodule.mem_map_of_mem x.2
      have hg' : LinearMap.range g' = ⊤ := by
        rw [LinearMap.range_eq_top]
        rintro ⟨_, x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩
      obtain ⟨t', ht'⟩ := g'.exists_rightInverse_of_surjective hg'
      obtain ⟨t, ht⟩ := LinearMap.exists_extend ((F p).subtype ∘ₗ t')
      have ht1 : ∀ y (hy : y ∈ (F p).map g), t y ∈ F p ∧ g (t y) = y := by
        intro y hy
        have h1 : t y = (t' ⟨y, hy⟩ : V) := LinearMap.congr_fun ht ⟨y, hy⟩
        have h2 := congrArg Subtype.val (LinearMap.congr_fun ht' ⟨y, hy⟩)
        rw [h1]
        exact ⟨(t' ⟨y, hy⟩).2, h2⟩
      obtain ⟨π, hπ⟩ := LinearMap.exists_extend (LinearMap.id : (F (p + 1)).map g →ₗ[k] _)
      have hπ1 : ∀ y (hy : y ∈ (F (p + 1)).map g), (π y : U) = y := fun y hy =>
        congrArg Subtype.val (LinearMap.congr_fun hπ ⟨y, hy⟩)
      let q : U →ₗ[k] U := ((F (p + 1)).map g).subtype ∘ₗ π
      have hq : ∀ y, q y ∈ (F (p + 1)).map g := fun y => (π y).2
      have hq1 : ∀ y ∈ (F (p + 1)).map g, q y = y := hπ1
      refine ⟨s ∘ₗ q + t ∘ₗ (LinearMap.id - q), fun j hj x hx => ?_⟩
      have e1 : (s ∘ₗ q + t ∘ₗ (LinearMap.id - q) : U →ₗ[k] V) (g x) = s (q (g x)) + t (g x - q (g x)) := rfl
      rw [e1]
      rcases hj.eq_or_lt with h1 | h1
      · subst h1
        have hle : F (p + 1) ≤ F p := hF (by omega)
        obtain ⟨u, hu, hu'⟩ := hq (g x)
        have h2 := hs (p + 1) (by push_cast at hp; omega) u hu
        have h3 := ht1 (g x - q (g x)) (by
          rw [← hu', ← map_sub]
          exact Submodule.mem_map_of_mem (sub_mem hx (hle hu)))
        refine ⟨add_mem ?_ h3.1, ?_⟩
        · rw [← hu']
          exact hle h2.1
        · rw [map_add, h3.2, ← hu', h2.2]
          abel
      · have h2 : g x ∈ (F (p + 1)).map g :=
          Submodule.mem_map_of_mem (hF (by omega) hx)
        rw [hq1 _ h2, sub_self, map_zero, add_zero]
        exact hs j (by push_cast at hp; omega) x hx
  obtain ⟨s, hs⟩ := key (b - a).toNat
  refine ⟨s, fun p x hx => ?_⟩
  have h0 := Int.self_le_toNat (b - a)
  by_cases h1 : a ≤ p
  · exact hs p (by omega) x hx
  · have h2 : F p = ⊤ := top_le_iff.1 (ha ▸ hF (by omega : p ≤ a))
    have h3 := hs a (by omega) x (by rw [ha]; trivial)
    refine ⟨?_, h3.2⟩
    rw [h2]
    trivial

/-- The filtered homotopy of a complex that degenerates at page `r`. -/
lemma homotopy (X : FilteredComplex k V) {r : ℕ} (hX : X.DegeneratesAt r) :
    ∃ h : V →ₗ[k] V, (∀ x, X.d (h (X.d x)) = X.d x) ∧ (∀ x, h (X.sgn x) = - X.sgn (h x)) ∧
      (∀ p, ∀ x ∈ X.F p, h x ∈ X.F (p - r + 1)) ∧ (∀ p, ∀ x ∈ X.F p, X.d (h x) ∈ X.F p) ∧
      (∀ p, ∀ x ∈ X.F p, h (X.d x) ∈ X.F p) := by
  rw [deg_iff] at hX
  obtain ⟨a, ha⟩ := X.top
  obtain ⟨b, hb⟩ := X.bot
  obtain ⟨s, hs⟩ := filtered_section X.F X.anti ha hb X.d
  obtain ⟨t, ht⟩ := filtered_section X.F X.anti ha hb (LinearMap.range X.d).mkQ
  have memtop : ∀ x, x ∈ X.F a := fun x => by rw [ha]; trivial
  have e_d : ∀ x, X.e (X.d x) = X.d (x - X.e x) := fun x => by
    rw [map_sub, X.d_e]
    abel
  -- the projection to the boundaries
  let P : V →ₗ[k] V := LinearMap.id - t ∘ₗ (LinearMap.range X.d).mkQ
  have hP : ∀ x, P x = x - t ((LinearMap.range X.d).mkQ x) := fun x => rfl
  have P1 : ∀ x, ∃ y, X.d y = P x := by
    intro x
    have h1 : (LinearMap.range X.d).mkQ (P x) = 0 := by
      rw [hP, map_sub, (ht a x (memtop x)).2, sub_self]
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
    exact h1
  have P2 : ∀ x, P (X.d x) = X.d x := by
    intro x
    have h1 : (LinearMap.range X.d).mkQ (X.d x) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨x, rfl⟩
    rw [hP, h1, map_zero, sub_zero]
  have P3 : ∀ p, ∀ x ∈ X.F p, P x ∈ X.F p := fun p x hx => sub_mem hx (ht p x hx).1
  let g : V →ₗ[k] V := s ∘ₗ P
  have hg : ∀ x, g x = s (P x) := fun x => rfl
  have g1 : ∀ x, X.d (g x) = P x := by
    intro x
    obtain ⟨y, hy⟩ := P1 x
    rw [hg, ← hy, (hs a y (memtop y)).2]
  have g2 : ∀ p, ∀ x ∈ X.F p, g x ∈ X.F (p - r + 1) := by
    intro p x hx
    obtain ⟨y, hy⟩ := P1 x
    obtain ⟨z, hz, hz'⟩ := hX p y (by rw [hy]; exact P3 p x hx)
    rw [hg, ← hy, ← hz']
    exact (hs _ z hz).1
  have g3 : ∀ p, ∀ x ∈ X.F p, g (X.d x) ∈ X.F p := by
    intro p x hx
    rw [hg, P2]
    exact (hs p x hx).1
  -- its odd part
  let h : V →ₗ[k] V := X.e ∘ₗ g ∘ₗ (LinearMap.id - X.e) + (LinearMap.id - X.e) ∘ₗ g ∘ₗ X.e
  have hh : ∀ x, h x = X.e (g (x - X.e x)) + (g (X.e x) - X.e (g (X.e x))) := fun x => rfl
  have dh : ∀ x, X.d (h x) = P (x - X.e x) - X.e (P (x - X.e x)) + X.e (P (X.e x)) := by
    intro x
    rw [hh, map_add, X.d_e, map_sub X.d (g (X.e x)), X.d_e, g1, g1]
    abel
  refine ⟨h, fun x => ?_, fun x => ?_, fun p x hx => ?_, fun p x hx => ?_, fun p x hx => ?_⟩
  · rw [dh, e_d, ← map_sub, P2, P2, sub_sub_cancel, e_d, e_d]
    simp only [map_sub, X.e_e, X.d_e]
    abel
  · simp only [hh, sgn_apply, map_sub, map_smul, map_add, X.e_e]
    module
  · rw [hh]
    have h1 := g2 p _ (sub_mem hx (X.e_mem p x hx))
    have h2 := g2 p _ (X.e_mem p x hx)
    exact add_mem (X.e_mem _ _ h1) (sub_mem h2 (X.e_mem _ _ h2))
  · rw [dh]
    have h1 := P3 p _ (sub_mem hx (X.e_mem p x hx))
    have h2 := P3 p _ (X.e_mem p x hx)
    exact add_mem (sub_mem h1 (X.e_mem _ _ h1)) (X.e_mem _ _ h2)
  · have h1 := g3 p _ (sub_mem hx (X.e_mem p x hx))
    have h2 := g3 p _ (X.e_mem p x hx)
    have e2 : X.d x - X.e (X.d x) = X.d (X.e x) := (X.d_e x).symm
    rw [hh, e2, e_d]
    exact add_mem (X.e_mem _ _ h2) (sub_mem h1 (X.e_mem _ _ h1))

section tensor

variable (X : FilteredComplex k V) (Y : FilteredComplex k W)

lemma tensorF_mem {a b n : ℤ} (h : a + b = n) {x : V} {y : W} (hx : x ∈ X.F a) (hy : y ∈ Y.F b) :
    x ⊗ₜ[k] y ∈ X.tensorF Y n := by
  have h1 : b = n - a := by omega
  subst h1
  exact (le_iSup (fun a : ℤ => Submodule.map₂ (TensorProduct.mk k V W) (X.F a) (Y.F (n - a))) a)
    (Submodule.apply_mem_map₂ _ hx hy)

lemma tensorF_le {n : ℤ} {S : Submodule k (V ⊗[k] W)}
    (h : ∀ a b, a + b = n → ∀ x ∈ X.F a, ∀ y ∈ Y.F b, x ⊗ₜ[k] y ∈ S) : X.tensorF Y n ≤ S :=
  iSup_le fun a => Submodule.map₂_le.2 fun x hx y hy => h a (n - a) (by omega) x hx y hy

lemma tensorD_tmul (x : V) (y : W) :
    X.tensorD Y (x ⊗ₜ y) = X.d x ⊗ₜ y + X.sgn x ⊗ₜ Y.d y := rfl

lemma tensorE_tmul (x : V) (y : W) :
    X.tensorE Y (x ⊗ₜ y) = X.e x ⊗ₜ Y.e y + (x - X.e x) ⊗ₜ (y - Y.e y) := rfl

lemma sgn_e (x : V) : X.sgn (X.e x) = X.e x := by
  rw [sgn_apply, X.e_e]
  module

lemma e_sgn (x : V) : X.e (X.sgn x) = X.e x := by
  rw [sgn_apply, map_sub, map_smul, X.e_e]
  module

/-- The tensor product of two filtered complexes. -/
def tensor : FilteredComplex k (V ⊗[k] W) where
  d := X.tensorD Y
  e := X.tensorE Y
  F := X.tensorF Y
  d_d t := by
    induction t with
    | zero => simp
    | add s t hs ht => rw [map_add, map_add, hs, ht, add_zero]
    | tmul x y =>
      rw [tensorD_tmul, map_add, tensorD_tmul, tensorD_tmul, X.d_d, Y.d_d, X.d_sgn,
        TensorProduct.zero_tmul, TensorProduct.tmul_zero, TensorProduct.neg_tmul]
      abel
  e_e t := by
    induction t with
    | zero => simp
    | add s t hs ht => rw [map_add, map_add, hs, ht]
    | tmul x y =>
      rw [tensorE_tmul, map_add, tensorE_tmul, tensorE_tmul]
      simp [X.e_e, Y.e_e]
  d_e t := by
    induction t with
    | zero => simp
    | add s t hs ht =>
      simp only [map_add, hs, ht]
      abel
    | tmul x y =>
      rw [tensorE_tmul, tensorD_tmul, map_add, map_add, tensorD_tmul, tensorD_tmul, tensorE_tmul,
        tensorE_tmul]
      simp only [map_sub, X.d_e, Y.d_e, sgn_e, e_sgn]
      simp only [sgn_apply, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
      simp only [← TensorProduct.smul_tmul', two_smul]
      abel
  anti := by
    intro m n hmn
    refine X.tensorF_le Y fun a b hab x hx y hy => ?_
    exact X.tensorF_mem Y (a := a - (n - m)) (b := b) (by omega) (X.anti (by omega) hx) hy
  d_mem n t ht := by
    have h : X.tensorF Y n ≤ (X.tensorF Y n).comap (X.tensorD Y) := by
      refine X.tensorF_le Y fun a b hab x hx y hy => ?_
      rw [Submodule.mem_comap, tensorD_tmul]
      exact add_mem (X.tensorF_mem Y hab (X.d_mem _ _ hx) hy)
        (X.tensorF_mem Y hab (X.sgn_mem hx) (Y.d_mem _ _ hy))
    exact h ht
  e_mem n t ht := by
    have h : X.tensorF Y n ≤ (X.tensorF Y n).comap (X.tensorE Y) := by
      refine X.tensorF_le Y fun a b hab x hx y hy => ?_
      rw [Submodule.mem_comap, tensorE_tmul]
      exact add_mem (X.tensorF_mem Y hab (X.e_mem _ _ hx) (Y.e_mem _ _ hy))
        (X.tensorF_mem Y hab (sub_mem hx (X.e_mem _ _ hx)) (sub_mem hy (Y.e_mem _ _ hy)))
    exact h ht
  top := by
    obtain ⟨a, ha⟩ := X.top
    obtain ⟨b, hb⟩ := Y.top
    refine ⟨a + b, top_le_iff.1 fun t _ => ?_⟩
    induction t with
    | zero => exact zero_mem _
    | add s t hs ht => exact add_mem (hs trivial) (ht trivial)
    | tmul x y => exact X.tensorF_mem Y rfl (by rw [ha]; trivial) (by rw [hb]; trivial)
  bot := by
    obtain ⟨a, ha⟩ := X.bot
    obtain ⟨b, hb⟩ := Y.bot
    refine ⟨a + b, le_bot_iff.1 (X.tensorF_le Y fun a' b' hab x hx y hy => ?_)⟩
    rw [Submodule.mem_bot]
    by_cases h : a ≤ a'
    · have h1 : x ∈ X.F a := X.anti h hx
      rw [ha, Submodule.mem_bot] at h1
      rw [h1, TensorProduct.zero_tmul]
    · have h1 : y ∈ Y.F b := Y.anti (by omega) hy
      rw [hb, Submodule.mem_bot] at h1
      rw [h1, TensorProduct.tmul_zero]

lemma functional {q : ℤ} (h : X.LimitNonzero q) :
    ∃ w ∈ X.F q, X.d w = 0 ∧ ∃ ψ : V →ₗ[k] k, ψ w = 1 ∧ (∀ x, ψ (X.d x) = 0) ∧
      ∀ x ∈ X.F (q + 1), ψ x = 0 := by
  obtain ⟨w, hw, hdw, hno⟩ := h
  refine ⟨w, hw, hdw, ?_⟩
  have h1 : w ∉ X.F (q + 1) ⊔ LinearMap.range X.d := by
    intro h2
    obtain ⟨u, hu, v, ⟨z, rfl⟩, huv⟩ := Submodule.mem_sup.1 h2
    refine hno z ?_
    rw [← huv, add_sub_cancel_right]
    exact hu
  obtain ⟨f, hf, hf'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h1 inferInstance
  have h2 : ∀ x ∈ X.F (q + 1) ⊔ LinearMap.range X.d, f x = 0 := by
    intro x hx
    have : f x ∈ (X.F (q + 1) ⊔ LinearMap.range X.d).map f := Submodule.mem_map_of_mem hx
    rw [hf', Submodule.mem_bot] at this
    exact this
  refine ⟨(f w)⁻¹ • f, ?_, fun x => ?_, fun x hx => ?_⟩
  · simp [hf]
  · rw [LinearMap.smul_apply, h2 _ (Submodule.mem_sup_right ⟨x, rfl⟩), smul_zero]
  · rw [LinearMap.smul_apply, h2 _ (Submodule.mem_sup_left hx), smul_zero]

lemma left_nonzero (r : ℕ) (p q : ℤ) (hX : X.dr r p ≠ 0) (hY : Y.LimitNonzero q) :
    (X.tensor Y).dr r (p + q) ≠ 0 := by
  rw [dr_ne_zero_iff] at hX ⊢
  obtain ⟨x, hx, hdx, hno⟩ := hX
  obtain ⟨w, hw, hdw, ψ, hψ, hψd, hψF⟩ := Y.functional hY
  have hD : (X.tensor Y).d (x ⊗ₜ w) = X.d x ⊗ₜ w := by
    change X.tensorD Y (x ⊗ₜ w) = _
    rw [tensorD_tmul, hdw, TensorProduct.tmul_zero, add_zero]
  let Φ : V ⊗[k] W →ₗ[k] V := TensorProduct.lift ((LinearMap.lsmul k V).flip.compl₂ ψ)
  have hΦ : ∀ v y, Φ (v ⊗ₜ y) = ψ y • v := fun v y => by simp [Φ]
  have hΦd : ∀ t, Φ ((X.tensor Y).d t) = X.d (Φ t) := by
    intro t
    induction t with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul v y =>
      change Φ (X.tensorD Y (v ⊗ₜ y)) = _
      rw [tensorD_tmul, map_add, hΦ, hΦ, hΦ, hψd, zero_smul, add_zero, map_smul]
  have hΦF : ∀ n, ∀ t ∈ (X.tensor Y).F n, Φ t ∈ X.F (n - q) := by
    intro n t ht
    have h : X.tensorF Y n ≤ (X.F (n - q)).comap Φ := by
      refine X.tensorF_le Y fun a b hab v hv y hy => ?_
      rw [Submodule.mem_comap, hΦ]
      by_cases h1 : b ≤ q
      · exact Submodule.smul_mem _ _ (X.anti (by omega) hv)
      · rw [hψF y (Y.anti (by omega) hy), zero_smul]
        exact zero_mem _
    exact h ht
  refine ⟨x ⊗ₜ w, X.tensorF_mem Y rfl hx hw, ?_, fun z hz hz' => ?_⟩
  · rw [hD]
    exact X.tensorF_mem Y (by ring) hdx hw
  · have h1 := hΦF _ z hz
    have h2 := hΦF _ _ hz'
    rw [map_sub, hΦd z, hD, hΦ, hψ, one_smul] at h2
    refine hno (Φ z) ?_ ?_
    · rwa [show p + q + 1 - q = p + 1 by ring] at h1
    · rwa [show p + q + (r : ℤ) + 1 - q = p + r + 1 by ring] at h2

lemma right_nonzero (r : ℕ) (p q : ℤ) (hX : X.LimitNonzero q) (hY : Y.dr r p ≠ 0) :
    (X.tensor Y).dr r (q + p) ≠ 0 := by
  rw [dr_ne_zero_iff] at hY ⊢
  obtain ⟨x, hx, hdx, hno⟩ := hY
  obtain ⟨w, hw, hdw, ψ, hψ, hψd, hψF⟩ := X.functional hX
  have hD : (X.tensor Y).d (X.sgn w ⊗ₜ x) = w ⊗ₜ Y.d x := by
    change X.tensorD Y (X.sgn w ⊗ₜ x) = _
    rw [tensorD_tmul, X.d_sgn, hdw, map_zero, neg_zero, TensorProduct.zero_tmul, zero_add, X.sgn_sgn]
  let Φ : (V →ₗ[k] k) → (V ⊗[k] W →ₗ[k] W) := fun ψ => TensorProduct.lift ((LinearMap.lsmul k W).comp ψ)
  have hΦ : ∀ ψ v y, Φ ψ (v ⊗ₜ y) = ψ v • y := fun ψ v y => by simp [Φ]
  have hΦd : ∀ t, Φ ψ ((X.tensor Y).d t) = Y.d (Φ (ψ ∘ₗ X.sgn) t) := by
    intro t
    induction t with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul v y =>
      change Φ ψ (X.tensorD Y (v ⊗ₜ y)) = _
      rw [tensorD_tmul, map_add, hΦ, hΦ, hΦ, hψd, zero_smul, zero_add, map_smul]
      rfl
  have hΦF : ∀ ψ : V →ₗ[k] k, (∀ x ∈ X.F (q + 1), ψ x = 0) → ∀ n, ∀ t ∈ (X.tensor Y).F n,
      Φ ψ t ∈ Y.F (n - q) := by
    intro ψ hψF n t ht
    have h : X.tensorF Y n ≤ (Y.F (n - q)).comap (Φ ψ) := by
      refine X.tensorF_le Y fun a b hab v hv y hy => ?_
      rw [Submodule.mem_comap, hΦ]
      by_cases h1 : a ≤ q
      · exact Submodule.smul_mem _ _ (Y.anti (by omega) hy)
      · rw [hψF v (X.anti (by omega) hv), zero_smul]
        exact zero_mem _
    exact h ht
  refine ⟨X.sgn w ⊗ₜ x, X.tensorF_mem Y rfl (X.sgn_mem hw) hx, ?_, fun z hz hz' => ?_⟩
  · rw [hD]
    exact X.tensorF_mem Y (by ring) hw hdx
  · have h1 := hΦF (ψ ∘ₗ X.sgn) (fun x hx => hψF _ (X.sgn_mem hx)) _ z hz
    have h2 := hΦF ψ hψF _ _ hz'
    rw [map_sub, hΦd z, hD, hΦ, hψ, one_smul] at h2
    refine hno (Φ (ψ ∘ₗ X.sgn) z) ?_ ?_
    · rwa [show q + p + 1 - q = p + 1 by ring] at h1
    · rwa [show q + p + (r : ℤ) + 1 - q = p + r + 1 by ring] at h2

lemma tensor_deg {r : ℕ} (hX : X.DegeneratesAt r) (hY : Y.DegeneratesAt r) :
    (X.tensor Y).DegeneratesAt r := by
  obtain ⟨h, h1, h2, h3, h4, h5⟩ := X.homotopy hX
  obtain ⟨g, g1, g2, g3, g4, g5⟩ := Y.homotopy hY
  let π : V →ₗ[k] V := LinearMap.id - X.d ∘ₗ h - h ∘ₗ X.d
  let ρ : W →ₗ[k] W := LinearMap.id - Y.d ∘ₗ g - g ∘ₗ Y.d
  have hπ : ∀ x, π x = x - X.d (h x) - h (X.d x) := fun x => rfl
  have hρ : ∀ x, ρ x = x - Y.d (g x) - g (Y.d x) := fun x => rfl
  have dπ : ∀ x, X.d (π x) = 0 := fun x => by rw [hπ, map_sub, map_sub, X.d_d, h1]; abel
  have πd : ∀ x, π (X.d x) = 0 := fun x => by rw [hπ, X.d_d, h1, map_zero]; abel
  have dρ : ∀ x, Y.d (ρ x) = 0 := fun x => by rw [hρ, map_sub, map_sub, Y.d_d, g1]; abel
  have πs : ∀ x, X.sgn (π (X.sgn x)) = π x := fun x => by
    rw [hπ, h2, map_neg, X.d_sgn, X.d_sgn, map_neg, h2, neg_neg, neg_neg, ← map_sub, ← map_sub,
      X.sgn_sgn]
    rfl
  have πF : ∀ p, ∀ x ∈ X.F p, π x ∈ X.F p := fun p x hx =>
    sub_mem (sub_mem hx (h4 p x hx)) (h5 p x hx)
  let N : V ⊗[k] W →ₗ[k] V ⊗[k] W :=
    TensorProduct.map h LinearMap.id + TensorProduct.map (X.sgn ∘ₗ π) g
  have hN : ∀ x y, N (x ⊗ₜ y) = h x ⊗ₜ y + X.sgn (π x) ⊗ₜ g y := fun x y => rfl
  let D := (X.tensor Y).d
  have hD : ∀ x y, D (x ⊗ₜ y) = X.d x ⊗ₜ y + X.sgn x ⊗ₜ Y.d y := fun x y => rfl
  have key : ∀ t, D (N t) + N (D t) = t - TensorProduct.map π ρ t := by
    intro t
    induction t with
    | zero => simp
    | add s t hs ht =>
      simp only [map_add]
      rw [show D (N s) + D (N t) + (N (D s) + N (D t)) = (D (N s) + N (D s)) + (D (N t) + N (D t)) by
        abel, hs, ht]
      abel
    | tmul x y =>
      rw [hN, hD, map_add, map_add, hD, hD, hN, hN, TensorProduct.map_tmul, X.sgn_sgn, X.d_sgn, dπ,
        πd, πs, h2, map_zero, neg_zero, TensorProduct.zero_tmul,
        TensorProduct.neg_tmul]
      have e1 : x ⊗ₜ[k] y = X.d (h x) ⊗ₜ y + h (X.d x) ⊗ₜ y + π x ⊗ₜ y := by
        rw [← TensorProduct.add_tmul, ← TensorProduct.add_tmul, hπ]
        congr 1
        abel
      have e2 : π x ⊗ₜ[k] y = π x ⊗ₜ Y.d (g y) + π x ⊗ₜ g (Y.d y) + π x ⊗ₜ ρ y := by
        rw [← TensorProduct.tmul_add, ← TensorProduct.tmul_add, hρ]
        congr 1
        abel
      rw [e1, e2]
      abel
  have hDρ : ∀ t, D (TensorProduct.map π ρ t) = 0 := by
    intro t
    induction t with
    | zero => simp
    | add s t hs ht => rw [map_add, map_add, hs, ht, add_zero]
    | tmul x y =>
      rw [TensorProduct.map_tmul, hD, dπ, dρ, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
        add_zero]
  have hDD : ∀ t, D (D t) = 0 := (X.tensor Y).d_d
  rw [deg_iff]
  intro n t ht
  refine ⟨N (D t), ?_, ?_⟩
  · have h6 : X.tensorF Y n ≤ (X.tensorF Y (n - r + 1)).comap N := by
      refine X.tensorF_le Y fun a b hab x hx y hy => ?_
      rw [Submodule.mem_comap, hN]
      exact add_mem (X.tensorF_mem Y (by omega) (h3 _ _ hx) hy)
        (X.tensorF_mem Y (by omega) (X.sgn_mem (πF _ _ hx)) (g3 _ _ hy))
    exact h6 ht
  · have h7 := congrArg D (key t)
    rw [map_add, hDD, zero_add, map_sub, hDρ, sub_zero] at h7
    exact h7

lemma bound (n : ℕ) (h0 : X.F 0 = ⊤) (h1 : X.F (n + 1) = ⊥) : X.DegeneratesAt (n + 1) := by
  intro s hs p
  rw [dr_eq_zero_iff]
  intro x _ hdx
  by_cases hp : 0 ≤ p
  · have h2 : X.d x ∈ X.F (n + 1) := X.anti (by omega) hdx
    rw [h1, Submodule.mem_bot] at h2
    exact ⟨0, zero_mem _, by rw [h2, map_zero, sub_zero]; exact zero_mem _⟩
  · have h2 : x ∈ X.F 0 := by rw [h0]; trivial
    exact ⟨x, X.anti (by omega) h2, by rw [sub_self]; exact zero_mem _⟩

end tensor

end FilteredComplex

end OMA.S_mo_259618

open OMA.S_mo_259618 OMA.S_mo_259618.FilteredComplex

theorem OMA.solution : type_of% @OMA.S_mo_259618.main := by
  intro k _ V W _ _ _ _ X Y
  refine ⟨X.tensor Y, ⟨rfl, rfl, rfl⟩, X.left_nonzero Y, fun r p q => X.right_nonzero Y r p q,
    fun r p q hX hY => ⟨fun h => ⟨fun s hs i => ?_, fun s hs i => ?_⟩, fun h => X.tensor_deg Y h.1 h.2⟩,
    fun r => X.tensor_deg Y, X.bound⟩
  · by_contra hne
    exact X.left_nonzero Y s i q hne hY (h s hs _)
  · by_contra hne
    exact X.right_nonzero Y s i p hX hne (h s hs _)
