import OMAStatements.S_mo_272861

namespace OMA.S_mo_272861

/-! ### Group algebra -/

theorem d206_inv_mul_cl (G : GroupData) (a b : G.carrier) : G.mul (G.inv a) (G.mul a b) = b := by
  rw [← G.mul_assoc, G.inv_mul, G.one_mul]

theorem d206_mul_inv_cl (G : GroupData) (a b : G.carrier) : G.mul a (G.mul (G.inv a) b) = b := by
  rw [← G.mul_assoc, G.mul_inv, G.one_mul]

theorem d206_inv_eq (G : GroupData) (a b : G.carrier) (h : G.mul a b = G.one) : G.inv a = b := by
  have := congrArg (G.mul (G.inv a)) h
  rw [d206_inv_mul_cl, G.mul_one] at this
  exact this.symm

theorem d206_inv_inv (G : GroupData) (a : G.carrier) : G.inv (G.inv a) = a :=
  d206_inv_eq G _ _ (G.inv_mul a)

theorem d206_inv_mul (G : GroupData) (a b : G.carrier) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  apply d206_inv_eq
  rw [G.mul_assoc, d206_mul_inv_cl, G.mul_inv]

theorem d206_inv_one (G : GroupData) : G.inv G.one = G.one :=
  d206_inv_eq G _ _ (G.one_mul _)

theorem d206_cancel_right (G : GroupData) (a b c : G.carrier) (h : G.mul a c = G.mul b c) : a = b := by
  have := congrArg (fun x => G.mul x (G.inv c)) h
  simp only [G.mul_assoc, G.mul_inv, G.mul_one] at this
  exact this

theorem d206_cancel_left (G : GroupData) (a b c : G.carrier) (h : G.mul c a = G.mul c b) : a = b := by
  have := congrArg (G.mul (G.inv c)) h
  rw [d206_inv_mul_cl, d206_inv_mul_cl] at this
  exact this

theorem d206_conj_mul (G : GroupData) (a b t : G.carrier) :
    G.mul (G.mul (G.mul a b) t) (G.inv (G.mul a b)) =
      G.mul (G.mul a (G.mul (G.mul b t) (G.inv b))) (G.inv a) := by
  rw [d206_inv_mul]
  simp only [G.mul_assoc]

theorem d206_conj_mul' (G : GroupData) (a b t : G.carrier) :
    G.mul (G.mul (G.inv (G.mul a b)) t) (G.mul a b) =
      G.mul (G.mul (G.inv b) (G.mul (G.mul (G.inv a) t) a)) b := by
  rw [d206_inv_mul]
  simp only [G.mul_assoc]

theorem d206_theta_one (C : CartanPolarPair) : C.theta C.G.one = C.G.one := by
  have h := C.theta_mul C.G.one C.G.one
  rw [C.G.one_mul] at h
  have := congrArg (C.G.mul (C.G.inv (C.theta C.G.one))) h
  rw [C.G.inv_mul, d206_inv_mul_cl] at this
  exact this.symm

theorem d206_theta_inv (C : CartanPolarPair) (a : C.G.carrier) :
    C.theta (C.G.inv a) = C.G.inv (C.theta a) := by
  symm
  apply d206_inv_eq
  rw [← C.theta_mul, C.G.mul_inv, d206_theta_one]

/-- Normalizers of `T` are closed under products and inverses. -/
theorem d206_normG_mul (C : CartanPolarPair) (a b : C.G.carrier) (ha : InNormG C a) (hb : InNormG C b) :
    InNormG C (C.G.mul a b) := by
  intro t ht
  rw [d206_conj_mul, d206_conj_mul']
  exact ⟨(ha _ (hb t ht).1).1, (hb _ (ha t ht).2).2⟩

theorem d206_normG_inv (C : CartanPolarPair) (a : C.G.carrier) (ha : InNormG C a) :
    InNormG C (C.G.inv a) := by
  intro t ht
  rw [d206_inv_inv]
  exact ⟨(ha t ht).2, (ha t ht).1⟩

theorem d206_normG_T (C : CartanPolarPair) (a : C.G.carrier) (ha : C.inT a) : InNormG C a := by
  intro t ht
  exact ⟨C.inT_mul _ _ (C.inT_mul _ _ ha ht) (C.inT_inv _ ha),
    C.inT_mul _ _ (C.inT_mul _ _ (C.inT_inv _ ha) ht) ha⟩

theorem d206_theta_T (C : CartanPolarPair) (t : C.G.carrier) : C.inT (C.theta t) → C.inT t := by
  intro h
  have := C.inT_theta _ h
  rw [C.theta_invol] at this
  exact this

theorem d206_normG_theta (C : CartanPolarPair) (n : C.G.carrier) (hn : InNormG C n) :
    InNormG C (C.theta n) := by
  intro t ht
  have h1 := hn (C.theta t) (C.inT_theta _ ht)
  constructor
  · apply d206_theta_T
    rw [C.theta_mul, C.theta_mul, d206_theta_inv, C.theta_invol]
    exact h1.1
  · apply d206_theta_T
    rw [C.theta_mul, C.theta_mul, d206_theta_inv, C.theta_invol]
    exact h1.2

theorem d206_pillar1 : ∀ C : CartanPolarPair,
      (∀ k1 p1 k2 p2, InK C k1 → C.inP p1 → InK C k2 → C.inP p2 →
        C.G.mul k1 p1 = C.G.mul k2 p2 → k1 = k2 ∧ p1 = p2) ∧
      (∀ k, InNormK C k → InNormG C k) ∧
      (∀ k1 k2, InNormK C k1 → InNormK C k2 → (SameCosetTK C k1 k2 ↔ SameCosetT C k1 k2)) ∧
      (∀ n, InNormG C n → ∃ k p, InNormK C k ∧ C.inP p ∧ C.inT p ∧
        n = C.G.mul k p ∧ SameCosetT C n k) ∧
      (∀ k1 k2, InNormK C k1 → InNormK C k2 → InNormK C (C.G.mul k1 k2)) ∧
      (∀ n1 n2 k1 k2, InNormG C n1 → InNormG C n2 → InNormK C k1 → InNormK C k2 →
        SameCosetT C n1 k1 → SameCosetT C n2 k2 →
        SameCosetT C (C.G.mul n1 n2) (C.G.mul k1 k2)) := by
  intro C
  have G := C.G
  -- `inv (theta (k p)) * (k p) = p * p` for `k` in `K`, `p` in `P`
  have hsq : ∀ k p, InK C k → C.inP p →
      C.G.mul (C.G.inv (C.theta (C.G.mul k p))) (C.G.mul k p) = C.G.mul p p := by
    intro k p hk hp
    rw [C.theta_mul, hk, C.inP_theta p hp, d206_inv_mul, d206_inv_inv, C.G.mul_assoc,
      d206_inv_mul_cl]
  have hnK : ∀ k, InNormK C k → InNormG C k := by
    intro k ⟨hk, hkn⟩
    exact C.normK_preserves_T k hk (fun t ht htt => ⟨(hkn t ⟨ht, htt⟩).1.1, (hkn t ⟨ht, htt⟩).2.1⟩)
  refine ⟨?_, hnK, ?_, ?_, ?_, ?_⟩
  · intro k1 p1 k2 p2 hk1 hp1 hk2 hp2 h
    have e := hsq k1 p1 hk1 hp1
    rw [h, hsq k2 p2 hk2 hp2] at e
    have hp : p1 = p2 := C.inP_sq_inj _ _ hp1 hp2 e.symm
    subst hp
    exact ⟨d206_cancel_right C.G _ _ _ h, rfl⟩
  · intro k1 k2 ⟨hk1, _⟩ ⟨hk2, _⟩
    have hK : InK C (C.G.mul (C.G.inv k1) k2) := by
      show C.theta _ = _
      rw [C.theta_mul, d206_theta_inv, hk1, hk2]
    exact ⟨fun h => h.1, fun h => ⟨h, hK⟩⟩
  · intro n hn
    obtain ⟨k, p, hk, hp, hnkp⟩ := C.polar_exists n
    have hpp : InNormG C (C.G.mul p p) := by
      have e := hsq k p hk hp
      rw [← hnkp] at e
      rw [← e]
      exact d206_normG_mul C _ _ (d206_normG_inv C _ (d206_normG_theta C n hn)) hn
    have hpT : C.inT p := C.pos_norm_in_T p hp hpp
    have hkn : InNormG C k := by
      have : k = C.G.mul n (C.G.inv p) := by
        rw [hnkp, C.G.mul_assoc, C.G.mul_inv, C.G.mul_one]
      rw [this]
      exact d206_normG_mul C _ _ hn (d206_normG_T C _ (C.inT_inv _ hpT))
    refine ⟨k, p, ⟨hk, ?_⟩, hp, hpT, hnkp, ?_⟩
    · intro t ⟨ht, htt⟩
      refine ⟨⟨(hkn t ht).1, ?_⟩, ⟨(hkn t ht).2, ?_⟩⟩
      · show C.theta _ = _
        rw [C.theta_mul, C.theta_mul, d206_theta_inv, hk, htt]
      · show C.theta _ = _
        rw [C.theta_mul, C.theta_mul, d206_theta_inv, hk, htt]
    · show C.inT (C.G.mul (C.G.inv n) k)
      rw [hnkp, d206_inv_mul, C.G.mul_assoc, C.G.inv_mul, C.G.mul_one]
      exact C.inT_inv _ hpT
  · intro k1 k2 ⟨hk1, hn1⟩ ⟨hk2, hn2⟩
    refine ⟨?_, ?_⟩
    · show C.theta _ = _
      rw [C.theta_mul, hk1, hk2]
    · intro t ht
      rw [d206_conj_mul, d206_conj_mul']
      exact ⟨hn1 _ (hn2 t ht).1 |>.1, hn2 _ (hn1 t ht).2 |>.2⟩
  · intro n1 n2 k1 k2 _ hn2 _ _ h1 h2
    show C.inT (C.G.mul (C.G.inv (C.G.mul n1 n2)) (C.G.mul k1 k2))
    have e : C.G.mul (C.G.inv (C.G.mul n1 n2)) (C.G.mul k1 k2) =
        C.G.mul (C.G.mul (C.G.mul (C.G.inv n2) (C.G.mul (C.G.inv n1) k1)) n2)
          (C.G.mul (C.G.inv n2) k2) := by
      rw [d206_inv_mul]
      simp only [C.G.mul_assoc, d206_mul_inv_cl]
    rw [e]
    exact C.inT_mul _ _ (hn2 _ h1).2 h2

theorem d206_card_ne (W : FinGrp) : (W.card : Rat) ≠ 0 := by
  obtain ⟨m, hm⟩ : ∃ m, W.card = m + 1 := ⟨W.card - 1, by have := W.card_pos; omega⟩
  rw [hm]
  have : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 := by grind
  rw [this]
  grind

theorem d206_sum_const {A : GradedQAlg} {d : Nat} (y : A.deg d) :
    ∀ n : Nat, finSumQ (A := A) (n := n) (fun _ => y) = A.smul d (n : Rat) y
  | 0 => (A.zero_smul d y).symm
  | n + 1 => by
    show A.add d (finSumQ (A := A) (n := n) (fun _ => y)) y = _
    rw [d206_sum_const y n]
    have : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by grind
    rw [this, A.add_smul, A.one_smul]

theorem d206_smul_cancel (A : GradedQAlg) (d : Nat) (c : Rat) (hc : c ≠ 0) (x : A.deg d) :
    A.smul d c⁻¹ (A.smul d c x) = x := by
  rw [← A.smul_mul, Rat.inv_mul_cancel _ hc, A.one_smul]

theorem d206_smul_cancel' (A : GradedQAlg) (d : Nat) (c : Rat) (hc : c ≠ 0) (x : A.deg d) :
    A.smul d c (A.smul d c⁻¹ x) = x := by
  rw [← A.smul_mul, Rat.mul_inv_cancel _ hc, A.one_smul]

theorem d206_D_inj (D : CompactTransferData) (d : Nat) (x1 x2 : D.HBK.deg d)
    (h : D.rhoK.toFun d x1 = D.rhoK.toFun d x2) : x1 = x2 := by
  have e := congrArg (D.tau d) h
  rw [D.tau_rho, D.tau_rho] at e
  have e2 := congrArg (D.HBK.smul d (D.WK.card : Rat)⁻¹) e
  rw [d206_smul_cancel _ _ _ (d206_card_ne D.WK), d206_smul_cancel _ _ _ (d206_card_ne D.WK)] at e2
  exact e2

theorem d206_D_img (D : CompactTransferData) (d : Nat) (y : D.HBTK.deg d) :
    (∃ x, D.rhoK.toFun d x = y) ↔ IsWInvariant D.actK y := by
  constructor
  · intro ⟨x, hx⟩
    rw [← hx]
    exact D.rho_inv d x
  · intro hy
    refine ⟨D.tau d (D.HBTK.smul d (D.WK.card : Rat)⁻¹ y), ?_⟩
    rw [D.rho_tau]
    have : (fun w : Fin D.WK.card => D.actK.act d w (D.HBTK.smul d (D.WK.card : Rat)⁻¹ y)) =
        fun _ => D.HBTK.smul d (D.WK.card : Rat)⁻¹ y := by
      funext w
      rw [D.actK.act_smul, hy w]
    rw [this, d206_sum_const, d206_smul_cancel' _ _ _ (d206_card_ne D.WK)]

theorem d206_pillar2 : ∀ D : CompactTransferData,
      (∀ d x1 x2, D.rhoK.toFun d x1 = D.rhoK.toFun d x2 → x1 = x2) ∧
      (∀ d (y : D.HBTK.deg d), (∃ x, D.rhoK.toFun d x = y) ↔ IsWInvariant D.actK y) ∧
      (∀ R : ReductiveRetraction D,
        (∀ d x1 x2, R.rhoG.toFun d x1 = R.rhoG.toFun d x2 → x1 = x2) ∧
        (∀ d (y : R.HBT.deg d), (∃ x, R.rhoG.toFun d x = y) ↔ IsWInvariant R.actG y)) := by
  intro D
  refine ⟨d206_D_inj D, d206_D_img D, fun R => ⟨?_, ?_⟩⟩
  · intro d x1 x2 h
    have e := congrArg (R.alphaT.toFun d) h
    rw [R.comm_sq, R.comm_sq] at e
    have e2 := congrArg (R.alphaGInv.toFun d) (d206_D_inj D d _ _ e)
    rw [R.alphaG_left, R.alphaG_left] at e2
    exact e2
  · intro d y
    constructor
    · intro ⟨x, hx⟩ w
      apply (show ∀ a b, R.alphaT.toFun d a = R.alphaT.toFun d b → a = b from fun a b hab => by
        have := congrArg (R.alphaTInv.toFun d) hab
        rw [R.alphaT_left, R.alphaT_left] at this
        exact this)
      rw [← R.isoW_right w, R.alphaT_equiv, ← hx, R.comm_sq]
      exact D.rho_inv d _ _
    · intro hy
      have hinv : IsWInvariant D.actK (R.alphaT.toFun d y) := by
        intro w
        rw [← R.alphaT_equiv, hy]
      obtain ⟨x, hx⟩ := (d206_D_img D d _).2 hinv
      refine ⟨R.alphaGInv.toFun d x, ?_⟩
      have := congrArg (R.alphaTInv.toFun d) hx
      rw [R.alphaT_left, ← R.alphaG_right d x, ← R.comm_sq, R.alphaT_left] at this
      exact this

theorem d206_m_ext (a b : Monom2) (h1 : a.swap = b.swap) (h2 : a.d1 = b.d1) (h3 : a.d2 = b.d2) :
    a = b := by
  cases a
  cases b
  simp only at h1 h2 h3
  subst h1
  subst h2
  subst h3
  rfl

def d206_monG : GroupData where
  carrier := Monom2
  one := monom2One
  mul := monom2Mul
  inv := monom2Inv
  mul_assoc := fun a b c => by
    apply d206_m_ext
    · show xor (xor a.swap b.swap) c.swap = xor a.swap (xor b.swap c.swap)
      cases a.swap <;> cases b.swap <;> cases c.swap <;> rfl
    · cases ha : a.swap <;> cases hb : b.swap <;> simp [monom2Mul, ha, hb, Rat.mul_assoc]
    · cases ha : a.swap <;> cases hb : b.swap <;> simp [monom2Mul, ha, hb, Rat.mul_assoc]
  one_mul := fun a => by
    apply d206_m_ext
    · show xor false a.swap = a.swap
      cases a.swap <;> rfl
    · simp [monom2Mul, monom2One]
    · simp [monom2Mul, monom2One]
  mul_one := fun a => by
    apply d206_m_ext
    · show xor a.swap false = a.swap
      cases a.swap <;> rfl
    · cases ha : a.swap <;> simp [monom2Mul, monom2One, ha]
    · cases ha : a.swap <;> simp [monom2Mul, monom2One, ha]
  inv_mul := fun a => by
    have h1 := a.d1_ne
    have h2 := a.d2_ne
    apply d206_m_ext
    · show xor a.swap a.swap = false
      cases a.swap <;> rfl
    · cases ha : a.swap <;> simp [monom2Mul, monom2Inv, monom2One, ha] <;> grind
    · cases ha : a.swap <;> simp [monom2Mul, monom2Inv, monom2One, ha] <;> grind
  mul_inv := fun a => by
    have h1 := a.d1_ne
    have h2 := a.d2_ne
    apply d206_m_ext
    · show xor a.swap a.swap = false
      cases a.swap <;> rfl
    · cases ha : a.swap <;> simp [monom2Mul, monom2Inv, monom2One, ha] <;> grind
    · cases ha : a.swap <;> simp [monom2Mul, monom2Inv, monom2One, ha] <;> grind

def d206_sg (x : Rat) : Rat := if 0 < x then 1 else -1

theorem d206_sg_pos (x : Rat) (h : x ≠ 0) : 0 < d206_sg x * x := by
  unfold d206_sg
  split <;> grind

theorem d206_sg_ne (x : Rat) : d206_sg x ≠ 0 := by
  unfold d206_sg
  split <;> grind

theorem d206_sg_inv (x : Rat) : (d206_sg x)⁻¹ = d206_sg x := by
  unfold d206_sg
  split <;> grind

theorem d206_sg_sq (x : Rat) : d206_sg x * (d206_sg x * x) = x := by
  unfold d206_sg
  split <;> grind

def d206_mk (s : Bool) (a b : Rat) (ha : a ≠ 0) (hb : b ≠ 0) : Monom2 := ⟨s, a, b, ha, hb⟩

def d206_polar : CartanPolarPair where
  G := d206_monG
  theta := monom2Theta
  theta_mul := fun a b => by
    have := a.d1_ne
    have := a.d2_ne
    have := b.d1_ne
    have := b.d2_ne
    apply d206_m_ext
    · rfl
    · cases ha : a.swap <;> simp [monom2Mul, monom2Theta, d206_monG, ha] <;> grind
    · cases ha : a.swap <;> simp [monom2Mul, monom2Theta, d206_monG, ha] <;> grind
  theta_invol := fun a => by
    apply d206_m_ext
    · rfl
    · exact Rat.inv_inv _
    · exact Rat.inv_inv _
  inP := fun p => p.swap = false ∧ 0 < p.d1 ∧ 0 < p.d2
  inP_one := ⟨rfl, by show (0 : Rat) < 1; decide, by show (0 : Rat) < 1; decide⟩
  inP_theta := fun p ⟨hs, _, _⟩ => by
    apply d206_m_ext
    · rfl
    · show p.d1⁻¹ = (monom2Inv p).d1
      simp [monom2Inv, hs]
    · show p.d2⁻¹ = (monom2Inv p).d2
      simp [monom2Inv, hs]
  inP_sq_inj := fun p q ⟨hp, hp1, hp2⟩ ⟨hq, hq1, hq2⟩ h => by
    have e1 : (monom2Mul p p).d1 = (monom2Mul q q).d1 := congrArg Monom2.d1 h
    have e2 : (monom2Mul p p).d2 = (monom2Mul q q).d2 := congrArg Monom2.d2 h
    simp [monom2Mul, hp, hq] at e1 e2
    have sq : ∀ a c : Rat, 0 < a → 0 < c → a * a = c * c → a = c := by
      intro a c ha hc h
      have h2 : (a - c) * (a + c) = 0 := by grind
      have h3 : a + c ≠ 0 := by grind
      have h4 : a - c = (a - c) * (a + c) * (a + c)⁻¹ := by grind
      grind
    exact d206_m_ext _ _ (hp.trans hq.symm) (sq _ _ hp1 hq1 e1) (sq _ _ hp2 hq2 e2)
  polar_exists := fun g => by
    have h1 := g.d1_ne
    have h2 := g.d2_ne
    cases hs : g.swap
    · refine ⟨d206_mk false (d206_sg g.d1) (d206_sg g.d2) (d206_sg_ne _) (d206_sg_ne _),
        d206_mk false (d206_sg g.d1 * g.d1) (d206_sg g.d2 * g.d2)
          (Rat.ne_of_gt (d206_sg_pos _ h1)) (Rat.ne_of_gt (d206_sg_pos _ h2)), ?_, ⟨rfl, d206_sg_pos _ h1, d206_sg_pos _ h2⟩, ?_⟩
      · apply d206_m_ext
        · rfl
        · exact d206_sg_inv _
        · exact d206_sg_inv _
      · apply d206_m_ext
        · show g.swap = xor false false
          rw [hs]; rfl
        · show g.d1 = d206_sg g.d1 * (d206_sg g.d1 * g.d1)
          rw [d206_sg_sq]
        · show g.d2 = d206_sg g.d2 * (d206_sg g.d2 * g.d2)
          rw [d206_sg_sq]
    · refine ⟨d206_mk true (d206_sg g.d1) (d206_sg g.d2) (d206_sg_ne _) (d206_sg_ne _),
        d206_mk false (d206_sg g.d2 * g.d2) (d206_sg g.d1 * g.d1)
          (Rat.ne_of_gt (d206_sg_pos _ h2)) (Rat.ne_of_gt (d206_sg_pos _ h1)), ?_, ⟨rfl, d206_sg_pos _ h2, d206_sg_pos _ h1⟩, ?_⟩
      · apply d206_m_ext
        · rfl
        · exact d206_sg_inv _
        · exact d206_sg_inv _
      · apply d206_m_ext
        · show g.swap = xor true false
          rw [hs]; rfl
        · show g.d1 = d206_sg g.d1 * (d206_sg g.d1 * g.d1)
          rw [d206_sg_sq]
        · show g.d2 = d206_sg g.d2 * (d206_sg g.d2 * g.d2)
          rw [d206_sg_sq]
  inT := fun t => t.swap = false
  inT_one := rfl
  inT_mul := fun a b ha hb => by
    show xor a.swap b.swap = false
    rw [ha, hb]; rfl
  inT_inv := fun a ha => ha
  inT_theta := fun t ht => ht
  normK_preserves_T := fun k _ _ t ht => by
    constructor
    · show xor (xor k.swap t.swap) k.swap = false
      rw [ht]; cases k.swap <;> rfl
    · show xor (xor k.swap t.swap) k.swap = false
      rw [ht]; cases k.swap <;> rfl
  pos_norm_in_T := fun p ⟨hp, _, _⟩ _ => hp

theorem d206_pillar3a : ∃ C : CartanPolarPair,
        C.G.carrier = Monom2 ∧
        ∃ h : C.G.carrier = Monom2,
          (∀ a, h ▸ C.theta (h.symm ▸ a) = monom2Theta a) ∧
          (∀ a b, h ▸ C.G.mul (h.symm ▸ a) (h.symm ▸ b) = monom2Mul a b) ∧
          (∀ a, h ▸ C.G.inv (h.symm ▸ a) = monom2Inv a) ∧
          (h ▸ C.G.one = monom2One) ∧
          InNormK C (h.symm ▸ monom2Swap) ∧
          ¬ C.inT (h.symm ▸ monom2Swap) := by
  refine ⟨d206_polar, rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, rfl, ?_, ?_⟩
  · have hs : InK d206_polar monom2Swap := by
      apply d206_m_ext
      · rfl
      · show (1 : Rat)⁻¹ = 1
        grind
      · show (1 : Rat)⁻¹ = 1
        grind
    refine ⟨hs, fun t ⟨ht, htt⟩ => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
    · show xor (xor true t.swap) true = false
      have : t.swap = false := ht
      rw [this]; rfl
    · show d206_polar.theta _ = _
      rw [d206_polar.theta_mul, d206_polar.theta_mul, d206_theta_inv, hs, htt]
    · show xor (xor true t.swap) true = false
      have : t.swap = false := ht
      rw [this]; rfl
    · show d206_polar.theta _ = _
      rw [d206_polar.theta_mul, d206_polar.theta_mul, d206_theta_inv, hs, htt]
  · intro h
    exact Bool.noConfusion (h : true = false)

def d206_alg : GradedQAlg where
  deg := HomogPoly2
  zero := fun _ _ => 0
  add := fun _ f g i => f i + g i
  neg := fun _ f i => -f i
  smul := fun _ q f i => q * f i
  one := fun _ => 1
  mul := fun f g => poly2Mul f g
  add_comm := fun _ x y => funext fun i => Rat.add_comm _ _
  add_assoc := fun _ x y z => funext fun i => Rat.add_assoc _ _ _
  zero_add := fun _ x => funext fun i => by grind
  add_neg_cancel := fun _ x => funext fun i => Rat.add_neg_cancel _
  smul_add := fun _ q x y => funext fun i => Rat.mul_add _ _ _
  add_smul := fun _ q r x => funext fun i => Rat.add_mul _ _ _
  smul_mul := fun _ q r x => funext fun i => Rat.mul_assoc _ _ _
  one_smul := fun _ x => funext fun i => by grind
  zero_smul := fun _ x => funext fun i => by grind

def d206_z2 : FinGrp where
  card := 2
  card_pos := by decide
  one := ⟨0, by decide⟩
  mul := fun a b => ⟨(a.val + b.val) % 2, Nat.mod_lt _ (by decide)⟩
  inv := fun a => a
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul := by decide
  mul_inv := by decide

def d206_idHom : GradedQAlgHom d206_alg d206_alg where
  toFun := fun _ x => x
  map_zero := fun _ => rfl
  map_add := fun _ _ _ => rfl
  map_smul := fun _ _ _ => rfl
  map_one := rfl
  map_mul := fun _ _ => rfl

def d206_trivAct : GradedWAction d206_z2 d206_alg where
  act := fun _ _ x => x
  act_one := fun _ _ => rfl
  act_mul := fun _ _ _ _ => rfl
  act_add := fun _ _ _ _ => rfl
  act_smul := fun _ _ _ _ => rfl
  act_zero := fun _ _ => rfl

def d206_ctd : CompactTransferData where
  WK := d206_z2
  HBK := d206_alg
  HBTK := d206_alg
  actK := d206_trivAct
  rhoK := d206_idHom
  tau := fun d y => d206_alg.smul d 2 y
  tau_smul := fun _ q y => funext fun i => by
    show (2 : Rat) * (q * y i) = q * (2 * y i)
    grind
  tau_rho := fun _ x => funext fun i => by
    show (2 : Rat) * x i = ((2 : Nat) : Rat) * x i
    rfl
  rho_tau := fun _ y => funext fun i => by
    show (2 : Rat) * y i = 0 + y i + y i
    grind
  rho_inv := fun _ _ _ => rfl

def d206_rr : ReductiveRetraction d206_ctd where
  WG := d206_z2
  HBG := d206_alg
  HBT := d206_alg
  actG := d206_trivAct
  rhoG := d206_idHom
  isoW := fun w => w
  isoWInv := fun w => w
  isoW_left := fun _ => rfl
  isoW_right := fun _ => rfl
  alphaG := d206_idHom
  alphaGInv := d206_idHom
  alphaG_left := fun _ _ => rfl
  alphaG_right := fun _ _ => rfl
  alphaT := d206_idHom
  alphaTInv := d206_idHom
  alphaT_left := fun _ _ => rfl
  alphaT_right := fun _ _ => rfl
  comm_sq := fun _ _ => rfl
  alphaT_equiv := fun _ _ _ => rfl

theorem d206_pillar3c : ∃ (D : CompactTransferData) (R : ReductiveRetraction D),
        D.WK.card = 2 ∧ R.WG.card = 2 ∧ R.HBT.deg = HomogPoly2 :=
  ⟨d206_ctd, d206_rr, rfl, rfl, rfl⟩

/-! ### Finite sums of rationals -/

theorem d206_fs_zero : ∀ (n : Nat) (f : Fin n → Rat), (∀ i, f i = 0) → finSumRat f = 0
  | 0, _, _ => rfl
  | n + 1, f, h => by
    show finSumRat (fun i : Fin n => f ⟨i.val, _⟩) + f ⟨n, _⟩ = 0
    rw [d206_fs_zero n _ (fun i => h _), h]
    grind

theorem d206_fs_single : ∀ (n : Nat) (f : Fin n → Rat) (i0 : Fin n),
    (∀ i : Fin n, i.val ≠ i0.val → f i = 0) → finSumRat f = f i0
  | 0, _, i0, _ => absurd i0.isLt (by omega)
  | n + 1, f, i0, h => by
    show finSumRat (fun i : Fin n => f ⟨i.val, _⟩) + f ⟨n, _⟩ = f i0
    by_cases hi : i0.val = n
    · rw [d206_fs_zero n _ (fun i => h _ (by show i.val ≠ i0.val; have := i.isLt; omega))]
      have : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = i0 := Fin.ext hi.symm
      rw [this]
      grind
    · rw [d206_fs_single n (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        ⟨i0.val, by have := i0.isLt; omega⟩ (fun i hne => h _ hne),
        h ⟨n, Nat.lt_succ_self n⟩ (by show n ≠ i0.val; omega)]
      grind

theorem d206_fs_add : ∀ (n : Nat) (f g : Fin n → Rat),
    finSumRat (fun i => f i + g i) = finSumRat f + finSumRat g
  | 0, _, _ => by show (0 : Rat) = 0 + 0; grind
  | n + 1, f, g => by
    show finSumRat (fun i : Fin n => f ⟨i.val, _⟩ + g ⟨i.val, _⟩) + (f ⟨n, _⟩ + g ⟨n, _⟩) =
      (finSumRat (fun i : Fin n => f ⟨i.val, _⟩) + f ⟨n, _⟩) +
        (finSumRat (fun i : Fin n => g ⟨i.val, _⟩) + g ⟨n, _⟩)
    rw [d206_fs_add n]
    grind

theorem d206_fs_mul : ∀ (n : Nat) (c : Rat) (f : Fin n → Rat),
    finSumRat (fun i => c * f i) = c * finSumRat f
  | 0, _, _ => by show (0 : Rat) = _ * 0; grind
  | n + 1, c, f => by
    show finSumRat (fun i : Fin n => c * f ⟨i.val, _⟩) + c * f ⟨n, _⟩ =
      c * (finSumRat (fun i : Fin n => f ⟨i.val, _⟩) + f ⟨n, _⟩)
    rw [d206_fs_mul n]
    grind

theorem d206_fs_congr (n : Nat) (f g : Fin n → Rat) (h : ∀ i, f i = g i) :
    finSumRat f = finSumRat g := by
  have : f = g := funext h
  rw [this]

/-! ### Coefficients extended by zero -/

def d206_ext {d : Nat} (f : HomogPoly2 d) (n : Nat) : Rat := if h : n < d + 1 then f ⟨n, h⟩ else 0

theorem d206_ext_lt {d : Nat} (f : HomogPoly2 d) (i : Fin (d + 1)) : d206_ext f i.val = f i := by
  unfold d206_ext
  rw [dif_pos i.isLt]

theorem d206_ext_ge {d : Nat} (f : HomogPoly2 d) (n : Nat) (h : d + 1 ≤ n) : d206_ext f n = 0 := by
  unfold d206_ext
  rw [dif_neg (by omega)]

theorem d206_mulC1 {d : Nat} (f : HomogPoly2 d) (k : Nat) :
    d206_ext (poly2Mul f poly2C1) k = d206_ext f k + (if 1 ≤ k then d206_ext f (k - 1) else 0) := by
  by_cases hk : k < d + 1 + 1
  · rw [d206_ext_lt _ ⟨k, hk⟩]
    show finSumRat _ = _
    have e : ∀ i : Fin (d + 1), (if h : i.val ≤ k ∧ k - i.val < 1 + 1 then
        f i * poly2C1 ⟨k - i.val, h.2⟩ else 0) =
        (if i.val = k then f i else 0) + (if i.val + 1 = k then f i else 0) := by
      intro i
      by_cases h1 : i.val = k
      · rw [dif_pos (by omega), if_pos h1, if_neg (by omega)]
        show f i * 1 = f i + 0
        grind
      · by_cases h2 : i.val + 1 = k
        · rw [dif_pos (by omega), if_neg h1, if_pos h2]
          show f i * 1 = 0 + f i
          grind
        · rw [dif_neg (by omega), if_neg h1, if_neg h2]
          grind
    rw [d206_fs_congr _ _ _ e, d206_fs_add]
    congr 1
    · by_cases hk2 : k < d + 1
      · rw [d206_fs_single _ _ ⟨k, hk2⟩ (fun i hi => by rw [if_neg hi]), if_pos rfl, d206_ext_lt _ ⟨k, hk2⟩]
      · rw [d206_fs_zero _ _ (fun i => by rw [if_neg (by have := i.isLt; omega)]), d206_ext_ge _ _ (by omega)]
    · by_cases hk1 : 1 ≤ k
      · rw [if_pos hk1, d206_fs_single _ _ ⟨k - 1, by omega⟩
          (fun i hi => by rw [if_neg (by show ¬ (i.val + 1 = k); simp at hi; omega)]),
          if_pos (by show k - 1 + 1 = k; omega), d206_ext_lt _ ⟨k - 1, by omega⟩]
      · rw [if_neg hk1, d206_fs_zero _ _ (fun i => by rw [if_neg (by omega)])]
  · rw [d206_ext_ge _ _ (by omega), d206_ext_ge _ _ (by omega), if_pos (by omega),
      d206_ext_ge _ _ (by omega)]
    grind

theorem d206_mulC2 {d : Nat} (f : HomogPoly2 d) (k : Nat) :
    d206_ext (poly2Mul f poly2C2) k = (if 1 ≤ k then d206_ext f (k - 1) else 0) := by
  by_cases hk : k < d + 2 + 1
  · rw [d206_ext_lt _ ⟨k, hk⟩]
    show finSumRat _ = _
    have e : ∀ i : Fin (d + 1), (if h : i.val ≤ k ∧ k - i.val < 2 + 1 then
        f i * poly2C2 ⟨k - i.val, h.2⟩ else 0) = (if i.val + 1 = k then f i else 0) := by
      intro i
      by_cases h2 : i.val + 1 = k
      · rw [dif_pos (by omega), if_pos h2]
        show f i * (if k - i.val = 1 then 1 else 0) = f i
        rw [if_pos (by omega)]
        grind
      · rw [if_neg h2]
        by_cases h3 : i.val ≤ k ∧ k - i.val < 2 + 1
        · rw [dif_pos h3]
          show f i * (if k - i.val = 1 then 1 else 0) = 0
          rw [if_neg (by omega)]
          grind
        · rw [dif_neg h3]
    rw [d206_fs_congr _ _ _ e]
    by_cases hk1 : 1 ≤ k
    · by_cases hk2 : k - 1 < d + 1
      · rw [if_pos hk1, d206_fs_single _ _ ⟨k - 1, hk2⟩
          (fun i hi => by rw [if_neg (by show ¬ (i.val + 1 = k); simp at hi; omega)]),
          if_pos (by show k - 1 + 1 = k; omega), d206_ext_lt _ ⟨k - 1, hk2⟩]
      · rw [if_pos hk1, d206_ext_ge _ _ (by omega),
          d206_fs_zero _ _ (fun i => by rw [if_neg (by have := i.isLt; omega)])]
    · rw [if_neg hk1, d206_fs_zero _ _ (fun i => by rw [if_neg (by omega)])]
  · rw [d206_ext_ge _ _ (by omega), if_pos (by omega), d206_ext_ge _ _ (by omega)]

def d206_Sym {d : Nat} (f : HomogPoly2 d) : Prop := ∀ k, k ≤ d → d206_ext f k = d206_ext f (d - k)

theorem d206_sym_c1 {d : Nat} (f : HomogPoly2 d) (hf : d206_Sym f) : d206_Sym (poly2Mul f poly2C1) := by
  intro k hk
  rw [d206_mulC1, d206_mulC1]
  by_cases h0 : k = 0
  · subst h0
    rw [if_neg (by omega), if_pos (by omega), d206_ext_ge f (d + 1 - 0) (by omega),
      show d + 1 - 0 - 1 = d - 0 by omega, ← hf 0 (by omega)]
    grind
  · by_cases hd : k = d + 1
    · subst hd
      rw [if_pos (by omega), if_neg (by omega), d206_ext_ge f (d + 1) (by omega),
        show d + 1 - 1 = d - 0 by omega, show d + 1 - (d + 1) = 0 by omega, ← hf 0 (by omega)]
      grind
    · rw [if_pos (by omega), if_pos (by omega), hf k (by omega), hf (k - 1) (by omega),
        show d + 1 - k = d - (k - 1) by omega, show d - (k - 1) - 1 = d - k by omega]
      grind

theorem d206_sym_c2 {d : Nat} (f : HomogPoly2 d) (hf : d206_Sym f) : d206_Sym (poly2Mul f poly2C2) := by
  intro k hk
  rw [d206_mulC2, d206_mulC2]
  by_cases h0 : k = 0
  · subst h0
    rw [if_neg (by omega), if_pos (by omega), d206_ext_ge f _ (by omega)]
  · by_cases hd : k = d + 2
    · subst hd
      rw [if_pos (by omega), if_neg (by omega), d206_ext_ge f _ (by omega)]
    · rw [if_pos (by omega), if_pos (by omega), hf (k - 1) (by omega),
        show d + 2 - k - 1 = d - (k - 1) by omega]

theorem d206_sym_pow : ∀ a : Nat, d206_Sym (poly2C1Pow a)
  | 0 => fun k hk => by
    have : k = 0 := by omega
    subst this
    rfl
  | a + 1 => d206_sym_c1 _ (d206_sym_pow a)

theorem d206_pow0 : ∀ a : Nat, d206_ext (poly2C1Pow a) 0 = 1
  | 0 => rfl
  | a + 1 => by
    show d206_ext (poly2Mul (poly2C1Pow a) poly2C1) 0 = 1
    rw [d206_mulC1, d206_pow0 a, if_neg (by omega)]
    grind

theorem d206_M_sym (a : Nat) : ∀ b : Nat, d206_Sym (poly2ChernMonom a b)
  | 0 => d206_sym_pow a
  | b + 1 => d206_sym_c2 _ (d206_M_sym a b)

theorem d206_M_low (a : Nat) : ∀ b : Nat,
    (∀ i, i < b → d206_ext (poly2ChernMonom a b) i = 0) ∧ d206_ext (poly2ChernMonom a b) b = 1
  | 0 => ⟨fun i hi => absurd hi (by omega), d206_pow0 a⟩
  | b + 1 => by
    have ih := d206_M_low a b
    constructor
    · intro i hi
      show d206_ext (poly2Mul (poly2ChernMonom a b) poly2C2) i = 0
      rw [d206_mulC2]
      by_cases h1 : 1 ≤ i
      · rw [if_pos h1]
        exact ih.1 _ (by omega)
      · rw [if_neg h1]
    · show d206_ext (poly2Mul (poly2ChernMonom a b) poly2C2) (b + 1) = 1
      rw [d206_mulC2, if_pos (by omega), show b + 1 - 1 = b by omega]
      exact ih.2

theorem d206_basis_eq (d : Nat) (j : Fin (d / 2 + 1)) (i : Fin (d + 1)) :
    chernBasisInPoly2 d j i = d206_ext (poly2ChernMonom (d - 2 * j.val) j.val) i.val := by
  unfold chernBasisInPoly2 d206_ext
  rw [dif_pos (by have := j.isLt; have := i.isLt; omega)]

theorem d206_basis_low (d : Nat) (j : Fin (d / 2 + 1)) (i : Fin (d + 1)) (h : i.val < j.val) :
    chernBasisInPoly2 d j i = 0 := by
  rw [d206_basis_eq]
  exact (d206_M_low _ _).1 _ h

theorem d206_basis_diag (d : Nat) (j : Fin (d / 2 + 1)) (i : Fin (d + 1)) (h : i.val = j.val) :
    chernBasisInPoly2 d j i = 1 := by
  rw [d206_basis_eq, h]
  exact (d206_M_low _ _).2

theorem d206_basis_sym (d : Nat) (j : Fin (d / 2 + 1)) (i : Fin (d + 1)) :
    chernBasisInPoly2 d j ⟨d - i.val, by omega⟩ = chernBasisInPoly2 d j i := by
  rw [d206_basis_eq, d206_basis_eq]
  have hj : 2 * j.val ≤ d := by have := j.isLt; omega
  have := d206_M_sym (d - 2 * j.val) j.val i.val (by have := i.isLt; omega)
  rw [this, show d - 2 * j.val + 2 * j.val - i.val = d - i.val by omega]

theorem d206_split_sub (d : Nat) (p q : ChernPoly2 d) (i : Fin (d + 1)) :
    chernSplit d (fun j => p j - q j) i = chernSplit d p i - chernSplit d q i := by
  show finSumRat _ = finSumRat _ - finSumRat _
  have e : ∀ j : Fin (d / 2 + 1), (p j - q j) * chernBasisInPoly2 d j i =
      p j * chernBasisInPoly2 d j i + (-1) * (q j * chernBasisInPoly2 d j i) := fun j => by grind
  rw [d206_fs_congr _ _ _ e, d206_fs_add, d206_fs_mul]
  grind

theorem d206_split_inj (d : Nat) (p q : ChernPoly2 d) (h : chernSplit d p = chernSplit d q) : p = q := by
  have hr : ∀ i, chernSplit d (fun j => p j - q j) i = 0 := fun i => by
    rw [d206_split_sub, h]
    grind
  have key : ∀ m : Nat, ∀ j : Fin (d / 2 + 1), j.val < m → p j - q j = 0 := by
    intro m
    induction m with
    | zero => intro j hj; omega
    | succ m ih =>
      intro j hj
      by_cases hjm : j.val < m
      · exact ih j hjm
      · have hjv : j.val = m := by omega
        have hi : j.val < d + 1 := by have := j.isLt; omega
        have e := hr ⟨j.val, hi⟩
        have e2 : chernSplit d (fun j => p j - q j) ⟨j.val, hi⟩ =
            (p j - q j) * chernBasisInPoly2 d j ⟨j.val, hi⟩ := by
          apply d206_fs_single
          intro j' hj'
          by_cases hlt : j'.val < j.val
          · show (p j' - q j') * _ = 0
            rw [ih j' (by omega)]
            grind
          · show (p j' - q j') * _ = 0
            rw [d206_basis_low d j' ⟨j.val, hi⟩ (by show j.val < j'.val; omega)]
            grind
        rw [e2, d206_basis_diag d j ⟨j.val, hi⟩ rfl] at e
        grind
  funext j
  have := key (j.val + 1) j (by omega)
  grind

theorem d206_split_sym (d : Nat) (p : ChernPoly2 d) : poly2Swap (chernSplit d p) = chernSplit d p := by
  funext i
  show finSumRat _ = finSumRat _
  apply d206_fs_congr
  intro j
  rw [d206_basis_sym]

theorem d206_split_surj (d : Nat) (f : HomogPoly2 d) (hf : poly2Swap f = f) :
    ∃ p : ChernPoly2 d, chernSplit d p = f := by
  have hfs : ∀ i : Fin (d + 1), f ⟨d - i.val, by omega⟩ = f i := fun i => congrFun hf i
  have main : ∀ t : Nat, ∀ g : HomogPoly2 d, poly2Swap g = g →
      (∀ i : Fin (d + 1), i.val < d / 2 + 1 - t → g i = 0) → ∃ p : ChernPoly2 d, chernSplit d p = g := by
    intro t
    induction t with
    | zero =>
      intro g hg hz
      refine ⟨fun _ => 0, ?_⟩
      funext i
      have hgi : g i = 0 := by
        by_cases hi : i.val < d / 2 + 1
        · exact hz i hi
        · have := congrFun hg i
          rw [← this]
          exact hz _ (by show d - i.val < d / 2 + 1 - 0; omega)
      rw [hgi]
      exact d206_fs_zero _ _ (fun j => by grind)
    | succ t ih =>
      intro g hg hz
      by_cases ht : d / 2 + 1 ≤ t
      · exact ih g hg (fun i hi => by omega)
      · let m : Fin (d / 2 + 1) := ⟨d / 2 - t, by omega⟩
        have hm : d / 2 - t < d + 1 := by omega
        let c : Rat := g ⟨d / 2 - t, hm⟩
        let g' : HomogPoly2 d := fun i => g i - c * chernBasisInPoly2 d m i
        have hg' : poly2Swap g' = g' := by
          funext i
          show g ⟨d - i.val, _⟩ - c * chernBasisInPoly2 d m ⟨d - i.val, _⟩ = g i - c * _
          rw [d206_basis_sym, show g ⟨d - i.val, by omega⟩ = g i from congrFun hg i]
        obtain ⟨q, hq⟩ := ih g' hg' (by
          intro i hi
          show g i - c * chernBasisInPoly2 d m i = 0
          by_cases hlt : i.val < d / 2 - t
          · rw [hz i (by omega), d206_basis_low d m i hlt]
            grind
          · have hieq : i = ⟨d / 2 - t, hm⟩ := Fin.ext (by show i.val = d / 2 - t; omega)
            rw [d206_basis_diag d m i (by show i.val = d / 2 - t; omega), hieq]
            grind)
        refine ⟨fun j => q j + (if j.val = m.val then c else 0), ?_⟩
        funext i
        show finSumRat _ = g i
        have e : ∀ j : Fin (d / 2 + 1), (q j + (if j.val = m.val then c else 0)) * chernBasisInPoly2 d j i =
            q j * chernBasisInPoly2 d j i + (if j.val = m.val then c else 0) * chernBasisInPoly2 d j i :=
          fun j => by grind
        rw [d206_fs_congr _ _ _ e, d206_fs_add,
          d206_fs_single _ (fun j => (if j.val = m.val then c else 0) * chernBasisInPoly2 d j i) m
            (fun j hj => by show (if j.val = m.val then c else 0) * _ = 0; rw [if_neg hj]; grind),
          if_pos rfl]
        have := congrFun hq i
        show chernSplit d q i + c * chernBasisInPoly2 d m i = g i
        rw [this]
        show g i - c * chernBasisInPoly2 d m i + c * chernBasisInPoly2 d m i = g i
        grind
  exact main (d / 2 + 1) f hf (fun i hi => by omega)

theorem d206_pillar3b : ∀ d : Nat,
        (∀ p1 p2 : ChernPoly2 d, chernSplit d p1 = chernSplit d p2 → p1 = p2) ∧
        (∀ f : HomogPoly2 d, (∃ p : ChernPoly2 d, chernSplit d p = f) ↔ poly2Swap f = f) := by
  intro d
  refine ⟨d206_split_inj d, fun f => ⟨?_, d206_split_surj d f⟩⟩
  intro ⟨p, hp⟩
  rw [← hp]
  exact d206_split_sym d p

theorem d206_all : type_of% @main :=
  ⟨d206_pillar1, d206_pillar2, d206_pillar3a, d206_pillar3b, d206_pillar3c⟩

end OMA.S_mo_272861

theorem OMA.solution : type_of% @OMA.S_mo_272861.main := OMA.S_mo_272861.d206_all
