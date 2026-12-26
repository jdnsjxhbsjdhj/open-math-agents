import OMAStatements.S_mo_214794

open OMA.S_mo_214794

namespace OMA.P_mo_214794

variable {h : ℕ}

theorem map_cm {G H : Type} [Group G] [Group H] (f : G →* H) (x y : G) : f (cm x y) = cm (f x) (f y) := by
  simp [cm]

def dl (h : ℕ) : Surf (h + 2) := cm (a 0) (b 0)

def tw (u : Surf (h + 2)) (x : Fin (h + 2) × Bool) : Surf (h + 2) :=
  if x.1 = 0 then u * PresentedGroup.of x * u⁻¹ else PresentedGroup.of x

theorem lift_rel {G : Type} [Group G] {g : ℕ} (f : Fin g × Bool → G) :
    FreeGroup.lift f (relator g) = (List.ofFn fun i : Fin g => cm (f (i, false)) (f (i, true))).prod := by
  unfold relator
  rw [map_list_prod, List.map_ofFn]
  congr 1
  congr 1
  funext i
  simp [cm]

theorem rel_one (g : ℕ) : (List.ofFn fun i : Fin g => cm (a i : Surf g) (b i)).prod = 1 := by
  have h1 : FreeGroup.lift (fun x : Fin g × Bool => (PresentedGroup.of x : Surf g)) (relator g) = 1 := by
    have : FreeGroup.lift (fun x : Fin g × Bool => (PresentedGroup.of x : Surf g))
        = PresentedGroup.mk {relator g} := by
      ext x; simp [PresentedGroup.of]
    rw [this]
    exact PresentedGroup.one_of_mem (Set.mem_singleton _)
  rw [lift_rel] at h1
  exact h1

theorem tw_rel (u : Surf (h + 2)) (hu : u * dl h * u⁻¹ = dl h) :
    ∀ r ∈ ({relator (h + 2)} : Set (FreeGroup (Fin (h + 2) × Bool))), FreeGroup.lift (tw u) r = 1 := by
  intro r hr
  rw [Set.mem_singleton_iff.1 hr, lift_rel, ← rel_one (h + 2)]
  congr 1
  congr 1
  funext i
  by_cases hi : i = 0
  · subst hi
    simp only [tw, if_true]
    have : u * dl h * u⁻¹ = cm (u * PresentedGroup.of ((0 : Fin (h + 2)), false) * u⁻¹)
        (u * PresentedGroup.of ((0 : Fin (h + 2)), true) * u⁻¹) := by
      simp only [dl, a, b, cm]; group
    rw [← this, hu]; rfl
  · simp only [tw, if_neg hi]; rfl

def twh (u : Surf (h + 2)) (hu : u * dl h * u⁻¹ = dl h) : Surf (h + 2) →* Surf (h + 2) :=
  PresentedGroup.toGroup (tw_rel u hu)

theorem twh_of (u : Surf (h + 2)) (hu) (x) : twh u hu (PresentedGroup.of x) = tw u x :=
  PresentedGroup.toGroup.of _

theorem twh_dl (u : Surf (h + 2)) (hu) : twh u hu (dl h) = dl h := by
  conv_rhs => rw [← hu]
  simp only [dl, a, b, cm, map_mul, map_inv, twh_of, tw, if_true]
  group

theorem hp (h : ℕ) : dl h * dl h * (dl h)⁻¹ = dl h := by group
theorem hm (h : ℕ) : (dl h)⁻¹ * dl h * (dl h)⁻¹⁻¹ = dl h := by group

theorem comp1 : (twh (dl h) (hp h)).comp (twh (dl h)⁻¹ (hm h)) = MonoidHom.id _ := by
  apply PresentedGroup.ext
  intro x
  simp only [MonoidHom.comp_apply, MonoidHom.id_apply, twh_of]
  by_cases hx : x.1 = 0
  · simp only [tw, if_pos hx, map_mul, map_inv, twh_dl, twh_of]; group
  · simp only [tw, if_neg hx, twh_of]

theorem comp2 : (twh (dl h)⁻¹ (hm h)).comp (twh (dl h) (hp h)) = MonoidHom.id _ := by
  apply PresentedGroup.ext
  intro x
  simp only [MonoidHom.comp_apply, MonoidHom.id_apply, twh_of]
  by_cases hx : x.1 = 0
  · simp only [tw, if_pos hx, map_mul, map_inv, twh_dl, twh_of]; group
  · simp only [tw, if_neg hx, twh_of]

def T (h : ℕ) : MulAut (Surf (h + 2)) :=
  MonoidHom.toMulEquiv (twh (dl h) (hp h)) (twh (dl h)⁻¹ (hm h)) comp2 comp1

theorem T_of (x) : T h (PresentedGroup.of x) = tw (dl h) x := twh_of _ (hp h) _
theorem T_dl : T h (dl h) = dl h := twh_dl _ (hp h)
theorem T_a0 : T h (a 0) = dl h * a 0 * (dl h)⁻¹ := by
  unfold a; rw [T_of]; simp [tw]

theorem T_ab (x : Surf (h + 2)) : Abelianization.of (T h x) = Abelianization.of x := by
  have : (Abelianization.of.comp (T h).toMonoidHom) = (Abelianization.of : Surf (h + 2) →* _) := by
    apply PresentedGroup.ext
    intro x
    change Abelianization.of (T h (PresentedGroup.of x)) = _
    rw [T_of]
    by_cases hx : x.1 = 0
    · simp only [tw, if_pos hx, map_mul, map_inv]; exact mul_inv_cancel_comm _ _
    · simp only [tw, if_neg hx]
  exact DFunLike.congr_fun this x

/-- Dihedral representation. -/
def rg (h : ℕ) (x : Fin (h + 2) × Bool) : DihedralGroup 0 :=
  if x.1 = 0 then (if x.2 then DihedralGroup.r 1 else DihedralGroup.sr 0)
  else if x.1 = 1 then (if x.2 then DihedralGroup.r (-1) else DihedralGroup.sr 0) else 1

theorem rg_rel : ∀ r ∈ ({relator (h + 2)} : Set (FreeGroup (Fin (h + 2) × Bool))),
    FreeGroup.lift (rg h) r = 1 := by
  intro r hr
  rw [Set.mem_singleton_iff.1 hr, lift_rel, List.ofFn_succ, List.ofFn_succ]
  have h0 : (List.ofFn fun i : Fin h => cm (rg h (i.succ.succ, false)) (rg h (i.succ.succ, true)))
      = List.ofFn fun _ : Fin h => (1 : DihedralGroup 0) := by
    congr 1
  rw [h0]
  have h1 : (Fin.succ 0 : Fin (h + 2)) = 1 := rfl
  have h2 : (1 : Fin (h + 2)) ≠ 0 := by simp
  rw [h1]
  simp only [rg, if_neg h2, if_true, List.prod_cons, List.ofFn_const, List.prod_replicate, one_pow,
    cm, Bool.false_eq_true, if_false, DihedralGroup.inv_r, DihedralGroup.inv_sr,
    DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr, DihedralGroup.r_mul_r, mul_one]
  rfl

def rho (h : ℕ) : Surf (h + 2) →* DihedralGroup 0 := PresentedGroup.toGroup rg_rel
theorem rho_of (x) : rho h (PresentedGroup.of x) = rg h x := PresentedGroup.toGroup.of _

def sgf : DihedralGroup 0 → Multiplicative (ZMod 2)
  | .r _ => 1
  | .sr _ => Multiplicative.ofAdd 1

def sg : DihedralGroup 0 →* Multiplicative (ZMod 2) :=
  MonoidHom.mk' sgf (by rintro (i | i) (j | j) <;> simp [sgf] <;> rfl)

def chi (h : ℕ) : Surf (h + 2) →* Multiplicative (ZMod 2) := sg.comp (rho h)

def cs : ZMod 0 →+* ℚ := (Int.castRingHom ℚ : ℤ →+* ℚ)

def rot : DihedralGroup 0 → ZMod 0
  | .r i => i
  | .sr _ => 0

theorem isrot (d : DihedralGroup 0) (hd : sg d = 1) : d = .r (rot d) := by
  rcases d with i | i
  · rfl
  · exact absurd hd (by change Multiplicative.ofAdd (1 : ZMod 2) ≠ 1; decide)

def lam (h : ℕ) : (chi h).ker →* Multiplicative ℚ :=
  MonoidHom.mk' (fun k => Multiplicative.ofAdd cs (rot (rho h k))) (by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    have h1 := isrot _ (MonoidHom.mem_ker.1 hx)
    have h2 := isrot _ (MonoidHom.mem_ker.1 hy)
    simp only [Subgroup.coe_mul, map_mul]
    rw [h1, h2, DihedralGroup.r_mul_r]
    exact (congrArg Multiplicative.ofAdd (map_add cs _ _)).trans (ofAdd_add _ _))

theorem Tpow_a0 (n : ℕ) : (T h ^ n) (a 0) = dl h ^ n * a 0 * (dl h ^ n)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', MulAut.mul_apply, ih, map_mul, map_mul, map_inv, map_pow, T_dl, T_a0, pow_succ]
    group

theorem Tpow_a1 (n : ℕ) : (T h ^ n) (a 1) = a 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', MulAut.mul_apply, ih]
    unfold a; rw [T_of]; simp [tw]

theorem pres (φ : MulAut (Surf (h + 2))) (hφ : ∀ x, Abelianization.of (φ x) = Abelianization.of x) :
    Preserves φ (chi h).ker := by
  intro x
  have h1 : ∀ y, chi h y = Abelianization.lift (chi h) (Abelianization.of y) := fun y => by simp
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, h1, hφ, ← h1]

theorem rho_a0 : rho h (a 0) = .sr 0 := by unfold a; rw [rho_of]; simp [rg]
theorem rho_a1 : rho h (a 1) = .sr 0 := by unfold a; rw [rho_of]; simp [rg]
theorem rho_b0 : rho h (b 0) = .r 1 := by unfold b; rw [rho_of]; simp [rg]
theorem rho_dl : rho h (dl h) = .r (-2) := by
  unfold dl
  rw [map_cm, rho_a0, rho_b0]
  rfl
theorem rho_dln (n : ℕ) : rho h (dl h ^ n) = .r (Int.cast (-2 * (n : ℤ)) : ZMod 0) := by
  induction n with
  | zero => rw [pow_zero, map_one, DihedralGroup.one_def]; simp; try rfl
  | succ n ih =>
    rw [pow_succ, map_mul, ih, rho_dl, DihedralGroup.r_mul_r]
    congr 1
    push_cast; ring

theorem nontriv (n : ℕ) (hn : n ≠ 0) : ¬ TrivialOnH1 (T h ^ n) (chi h).ker := by
  intro H
  have hab : ∀ (n : ℕ) (x : Surf (h + 2)), Abelianization.of ((T h ^ n) x) = Abelianization.of x := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih => intro x; rw [pow_succ', MulAut.mul_apply, T_ab, ih]
  have h1 : rho h (a 0 * a 1) = 1 := by rw [map_mul, rho_a0, rho_a1]; rfl
  have hk : a 0 * a 1 ∈ (chi h).ker := by
    rw [MonoidHom.mem_ker]
    change sg (rho h (a 0 * a 1)) = 1
    rw [h1, map_one]
  have hk' := (pres (T h ^ n) (hab n) _).2 hk
  have h2 : rho h ((T h ^ n) (a 0 * a 1)) = .r (Int.cast (-4 * (n : ℤ)) : ZMod 0) := by
    rw [map_mul, Tpow_a0, Tpow_a1, map_mul, map_mul, map_mul, map_inv, rho_dln, rho_a0, rho_a1,
      DihedralGroup.inv_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]
    congr 1
    push_cast; ring
  have h3 := H (lam h) ⟨_, hk⟩ ⟨_, hk'⟩ rfl
  have h4 : cs (rot (rho h ((T h ^ n) (a 0 * a 1)))) = cs (rot (rho h (a 0 * a 1))) :=
    Multiplicative.ofAdd.injective h3
  rw [h1, h2] at h4
  have h6 : cs (Int.cast (-4 * (n : ℤ)) : ZMod 0) = cs 0 := h4
  rw [map_intCast, map_zero] at h6
  have h5 : (-4 * n : ℤ) = 0 := by exact_mod_cast h6
  omega

theorem idx : (chi h).ker.index = 2 := by
  rw [Subgroup.index_ker]
  have : (chi h).range = ⊤ := by
    rw [MonoidHom.range_eq_top]
    intro y
    have h0 : chi h (a 0) = Multiplicative.ofAdd 1 := by
      change sg (rho h (a 0)) = _
      rw [rho_a0]; rfl
    have : y = 1 ∨ y = Multiplicative.ofAdd 1 := by revert y; decide
    rcases this with rfl | rfl
    · exact ⟨1, map_one _⟩
    · exact ⟨_, h0⟩
  rw [this, Subgroup.card_top]
  simp

theorem main : ∀ g : ℕ, ∀ hg : 2 ≤ g, ∃ K : Subgroup (Surf g), K.index = 2 ∧
    ∃ T : MulAut (Surf g),
      (∀ i : Fin g, i.1 = 0 → T (a i) = cm (a i) (b i) * a i * (cm (a i) (b i))⁻¹ ∧
        T (b i) = cm (a i) (b i) * b i * (cm (a i) (b i))⁻¹) ∧
      (∀ i : Fin g, i.1 ≠ 0 → T (a i) = a i ∧ T (b i) = b i) ∧
      Preserves T K ∧ (∀ x, Abelianization.of (T x) = Abelianization.of x) ∧
      (∀ n : ℕ, n ≠ 0 → ¬ TrivialOnH1 (T ^ n) K) ∧
      (∀ Γ : Subgroup (MulAut (Surf g)), Γ.FiniteIndex → ∃ φ ∈ Γ, Preserves φ K ∧
        (∀ x, Abelianization.of (φ x) = Abelianization.of x) ∧ ¬ TrivialOnH1 φ K) := by
  intro g hg
  obtain ⟨h, rfl⟩ : ∃ h, g = h + 2 := ⟨g - 2, by omega⟩
  have hab : ∀ (n : ℕ) (x : Surf (h + 2)), Abelianization.of ((T h ^ n) x) = Abelianization.of x := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih => intro x; rw [pow_succ', MulAut.mul_apply, T_ab, ih]
  refine ⟨(chi h).ker, idx, T h, ?_, ?_, pres _ T_ab, T_ab, nontriv, ?_⟩
  · intro i hi
    obtain rfl : i = 0 := Fin.ext hi
    exact ⟨by unfold a b; rw [T_of]; simp [tw, dl, a, b], by unfold a b; rw [T_of]; simp [tw, dl, a, b]⟩
  · intro i hi
    have hi' : i ≠ 0 := fun h => hi (by rw [h]; rfl)
    exact ⟨by unfold a; rw [T_of]; simp [tw, hi'], by unfold b; rw [T_of]; simp [tw, hi']⟩
  · intro Γ hΓ
    obtain ⟨n, hn, -, hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hΓ.index_ne_zero (T h)
    exact ⟨_, hm, pres _ (hab n), hab n, nontriv n (by omega)⟩

end OMA.P_mo_214794

theorem OMA.solution : type_of% @OMA.S_mo_214794.main := by
  exact OMA.P_mo_214794.main
