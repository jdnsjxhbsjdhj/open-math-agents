import OMAStatements.S_mo_304511
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_304511

theorem coker {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (g : A →+ B) (f : B →+ C) (hf : Function.Surjective f)
    (h : ∀ y, f y = 0 ↔ ∃ x, g x = y) : Nonempty (B ⧸ g.range ≃+ C) := by
  have e : g.range = f.ker := by
    ext y
    rw [AddMonoidHom.mem_ker, h y, AddMonoidHom.mem_range]
  rw [e]
  exact ⟨QuotientAddGroup.quotientKerEquivOfSurjective f hf⟩

theorem Lpow (n : ℤ) : ((L ^ n : Kˣ) : K) = 1 + (n : K) * DualNumber.eps := by
  have h1 : ((L : Kˣ) : K) = 1 + DualNumber.eps := rfl
  have h2 : ((L⁻¹ : Kˣ) : K) = 1 - DualNumber.eps := rfl
  have h3 : (DualNumber.eps : K) * DualNumber.eps = 0 := DualNumber.eps_mul_eps
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, Units.val_mul, ih, h1]
    push_cast
    linear_combination (i : K) * h3
  | pred i ih =>
    rw [zpow_sub_one, Units.val_mul, ih, h2]
    push_cast
    linear_combination (i : K) * h3

/-- element of K with given coordinates -/
def mk (a b : ℤ) : K := (a, b)

theorem mk_fst (a b : ℤ) : (mk a b).fst = a := rfl
theorem mk_snd (a b : ℤ) : (mk a b).snd = b := rfl

theorem mk_eq {a b c d : ℤ} : mk a b = mk c d ↔ a = c ∧ b = d := Prod.mk_inj

theorem zero_eq : (0 : K) = mk 0 0 := rfl

theorem g3 (n a b : ℤ) : glue3 n (a, b) = mk (a - b) (-(n * b)) := by
  change (a : K) - ((L ^ n : Kˣ) : K) * (b : K) = _
  rw [Lpow]
  apply TrivSqZeroExt.ext
  · simp [mk_fst]
  · simp [mk_snd, mul_comm]

theorem g12 (s : ℤˣ) (n a b : ℤ) : glue12 s n (mk a b) =
    mk (a - s * a) (b - s * b - s * n * a) := by
  change mk a b - ((s : ℤ) : K) * ((L ^ n : Kˣ) : K) * mk a b = _
  rw [Lpow]
  apply TrivSqZeroExt.ext
  · simp [mk_fst]
  · simp [mk_fst, mk_snd]
    ring

def pr1 : K →+ ℤ := AddMonoidHom.fst ℤ ℤ
def pr2 : K →+ ℤ := AddMonoidHom.snd ℤ ℤ
def cst (m : ℕ) : ℤ →+ ZMod m := Int.castAddHom _

theorem cst0 (m : ℕ) (a : ℤ) : cst m a = 0 ↔ (m : ℤ) ∣ a :=
  CharP.intCast_eq_zero_iff (ZMod m) m a

theorem csts (m : ℕ) : Function.Surjective (cst m) := ZMod.intCast_surjective

theorem c3 (n : ℤ) : Nonempty (K ⧸ (glue3 n).range ≃+ ZMod n.natAbs) := by
  refine coker _ ((cst _).comp pr2) ?_ ?_
  · intro t
    obtain ⟨y, rfl⟩ := csts _ t
    exact ⟨mk 0 y, rfl⟩
  · rintro ⟨x, y⟩
    change cst _ y = 0 ↔ ∃ p, glue3 n p = mk x y
    rw [cst0, Int.natAbs_dvd]
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨(x - c, -c), ?_⟩
      rw [g3]
      exact mk_eq.2 ⟨by ring, by ring⟩
    · rintro ⟨⟨a, b⟩, h⟩
      rw [g3] at h
      exact ⟨-b, by linarith [(mk_eq.1 h).2]⟩

theorem cd (n : ℤ) : Nonempty (ℤ ⧸ (d3 n).range ≃+ ZMod n.natAbs) := by
  refine coker _ (cst _) (csts _) ?_
  intro y
  rw [cst0, Int.natAbs_dvd]
  exact ⟨fun ⟨c, h⟩ => ⟨c, h.symm⟩, fun ⟨c, h⟩ => ⟨c, h.symm⟩⟩

theorem k3 (n a b : ℤ) : (a, b) ∈ (glue3 n).ker ↔ a = b ∧ n * b = 0 := by
  rw [AddMonoidHom.mem_ker, g3, zero_eq, mk_eq, sub_eq_zero, neg_eq_zero]

theorem ker3 (n : ℤ) : Nonempty ((glue3 n).ker ≃+ (d3 n).ker) :=
  ⟨{ toFun := fun p => ⟨p.1.2, ((k3 n p.1.1 p.1.2).1 p.2).2⟩
     invFun := fun b => ⟨(b.1, b.1), (k3 n _ _).2 ⟨rfl, b.2⟩⟩
     left_inv := fun p => Subtype.ext (Prod.ext ((k3 n p.1.1 p.1.2).1 p.2).1.symm rfl)
     right_inv := fun _ => rfl
     map_add' := fun _ _ => rfl }⟩

theorem k1 (n : ℤ) (hn : n ≠ 0) (a b : ℤ) : mk a b ∈ (glue12 1 n).ker ↔ a = 0 := by
  rw [AddMonoidHom.mem_ker, g12, zero_eq, mk_eq]
  simp [hn]

theorem ker1 (n : ℤ) (hn : n ≠ 0) : Nonempty ((glue12 1 n).ker ≃+ ℤ) :=
  ⟨{ toFun := fun p => pr2 p.1
     invFun := fun b => ⟨mk 0 b, (k1 n hn _ _).2 rfl⟩
     left_inv := fun p => Subtype.ext (Prod.ext ((k1 n hn p.1.1 p.1.2).1 p.2).symm rfl)
     right_inv := fun _ => rfl
     map_add' := fun _ _ => rfl }⟩

theorem c1 (n : ℤ) : Nonempty (K ⧸ (glue12 1 n).range ≃+ ℤ × ZMod n.natAbs) := by
  refine coker _ (pr1.prod ((cst _).comp pr2)) ?_ ?_
  · rintro ⟨x, t⟩
    obtain ⟨y, rfl⟩ := csts _ t
    exact ⟨mk x y, rfl⟩
  · rintro ⟨x, y⟩
    change (x, cst _ y) = ((0, 0) : ℤ × ZMod n.natAbs) ↔ ∃ p, glue12 1 n p = mk x y
    rw [Prod.mk_inj, cst0, Int.natAbs_dvd]
    constructor
    · rintro ⟨rfl, c, rfl⟩
      refine ⟨mk (-c) 0, ?_⟩
      rw [g12]
      exact mk_eq.2 ⟨by simp, by simp⟩
    · rintro ⟨⟨a, b⟩, h⟩
      have h := mk_eq.1 ((g12 1 n a b).symm.trans h)
      simp only [Units.val_one] at h
      exact ⟨by linarith [h.1], -a, by linarith [h.2]⟩

theorem gm (n a b : ℤ) : glue12 (-1) n (mk a b) = mk (2 * a) (2 * b + n * a) := by
  rw [g12]
  exact mk_eq.2 ⟨by simp; ring, by simp; ring⟩

theorem kerm (n : ℤ) : (glue12 (-1) n).ker = ⊥ := by
  rw [eq_bot_iff]
  rintro ⟨a, b⟩ h
  have h := mk_eq.1 ((gm n a b).symm.trans h)
  obtain rfl : a = 0 := by omega
  obtain rfl : b = 0 := by simpa using h.2
  exact rfl

theorem ce (n : ℤ) (hn : Even n) :
    Nonempty (K ⧸ (glue12 (-1) n).range ≃+ ZMod 2 × ZMod 2) := by
  obtain ⟨m, rfl⟩ := hn
  refine coker _ (((cst 2).comp pr1).prod ((cst 2).comp pr2)) ?_ ?_
  · rintro ⟨s, t⟩
    obtain ⟨x, rfl⟩ := csts _ s
    obtain ⟨y, rfl⟩ := csts _ t
    exact ⟨mk x y, rfl⟩
  · rintro ⟨x, y⟩
    change (cst 2 x, cst 2 y) = ((0, 0) : ZMod 2 × ZMod 2) ↔
      ∃ p, glue12 (-1) (m + m) p = mk x y
    rw [Prod.mk_inj, cst0, cst0]
    constructor
    · rintro ⟨⟨a, rfl⟩, c, rfl⟩
      refine ⟨mk a (c - m * a), ?_⟩
      rw [gm]
      exact mk_eq.2 ⟨by simp, by push_cast; ring⟩
    · rintro ⟨⟨a, b⟩, h⟩
      have h := mk_eq.1 ((gm _ a b).symm.trans h)
      exact ⟨⟨a, by push_cast; linarith [h.1]⟩, b + m * a, by push_cast; linarith [h.2]⟩

theorem co (n : ℤ) (hn : Odd n) :
    Nonempty (K ⧸ (glue12 (-1) n).range ≃+ ZMod 4) := by
  obtain ⟨m, rfl⟩ := hn
  refine coker _ ((cst 4).comp ((2 : ℤ) • pr2 - (2 * m + 1) • pr1)) ?_ ?_
  · intro t
    obtain ⟨x, rfl⟩ := csts _ t
    refine ⟨mk (-(2 * m + 1) * x) 0, ?_⟩
    change cst 4 (2 * 0 - (2 * m + 1) * (-(2 * m + 1) * x)) = _
    rw [← sub_eq_zero, ← map_sub, cst0]
    exact ⟨(m * m + m) * x, by push_cast; ring⟩
  · rintro ⟨x, y⟩
    change cst 4 (2 * y - (2 * m + 1) * x) = 0 ↔
      ∃ p, glue12 (-1) (2 * m + 1) p = mk x y
    rw [cst0]
    push_cast
    constructor
    · rintro ⟨c, h⟩
      obtain ⟨a, rfl⟩ : (2 : ℤ) ∣ x := ⟨y - m * x - 2 * c, by linarith⟩
      refine ⟨mk a c, ?_⟩
      rw [gm]
      exact mk_eq.2 ⟨rfl, by linarith⟩
    · rintro ⟨⟨a, b⟩, h⟩
      have h := mk_eq.1 ((gm _ a b).symm.trans h)
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨b, by ring⟩

end OMA_Helpers

open OMA.S_mo_304511 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_304511.main := by
  refine ⟨?_, Lpow, fun n => ⟨ker3 n, ?_, ?_, c3 n⟩, fun n hn => ⟨ker1 n hn, c1 n⟩, ⟨?_, ?_⟩,
    fun n => ⟨kerm n, ce n, co n⟩⟩
  · intro A _ I l s k hl x hx
    have h : s * l * x - s * x = s * (x * (l - 1)) := by ring
    rw [h, pow_succ]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hx hl)
  · obtain ⟨e⟩ := c3 n
    obtain ⟨f⟩ := cd n
    exact ⟨e.trans f.symm⟩
  · intro hn
    rw [eq_bot_iff]
    rintro ⟨a, b⟩ h
    obtain ⟨rfl, h⟩ := (k3 n a b).1 h
    obtain rfl : a = 0 := by simpa [hn] using h
    exact rfl
  · rw [eq_bot_iff]
    intro a h
    have h : (1 - ((-1 : ℤˣ) : ℤ)) * a = 0 := h
    simpa using h
  · refine coker _ (cst 2) (csts 2) ?_
    intro y
    rw [cst0]
    exact ⟨fun ⟨c, h⟩ => ⟨c, h.symm⟩, fun ⟨c, h⟩ => ⟨c, h.symm⟩⟩
