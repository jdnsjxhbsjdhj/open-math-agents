import OMAStatements.S_mo_194775
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_194775 Function

variable {A : Type*} [Group A] (D : Descent A)

def Tw (_ : Descent A) := A

def tw (a : A) : Tw D := a

theorem ax1 (a : A) : 1 * a * (D.σ 1)⁻¹ = a := by simp

theorem ax2 (g h a : A) :
    g * h * a * (D.σ (g * h))⁻¹ = g * (h * a * (D.σ h)⁻¹) * (D.σ g)⁻¹ := by simp [mul_assoc]

instance : MulAction A (Tw D) where
  smul g (a : A) := g * a * (D.σ g)⁻¹
  one_smul := ax1 D
  mul_smul := ax2 D

theorem key (g a b : A) : g * a = b * D.σ g ↔ g • tw D a = tw D b :=
  mul_inv_eq_iff_eq_mul.symm

theorem arr (a b : A) : Nonempty (Arrows D a b) ↔ tw D b ∈ MulAction.orbit A (tw D a) :=
  nonempty_subtype.trans (exists_congr (key D · a b))

theorem part1_ex [Finite A] : ∃ n : ℕ, Nonempty (Forms D (Fin n)) := by
  haveI : Finite (Tw D) := ‹Finite A›
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Quotient (MulAction.orbitRel A (Tw D)))
  refine ⟨n, ⟨⟨fun i => (e.symm i).out, fun _ => isOfFinOrder_of_finite _,
    fun a _ => ⟨e (.mk _ (tw D a)), (arr D _ _).2 ?_⟩, fun i j h => ?_⟩⟩⟩
  · rw [Equiv.symm_apply_apply]
    exact (MulAction.orbitRel A (Tw D)).symm' (Quotient.mk_out _)
  · have : Quotient.mk (MulAction.orbitRel A (Tw D)) (e.symm j).out = .mk _ (e.symm i).out :=
      Quotient.sound ((arr D _ _).1 h)
    simp at this
    exact this.symm

theorem part1_mass [Finite A] {I : Type*} [Fintype I] (R : Forms D I) : mass D R = 1 := by
  haveI : Finite (Tw D) := ‹Finite A›
  have hA : (Nat.card A : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have h1 i : (Nat.card (Arrows D (R.rep i) (R.rep i)) : ℚ)⁻¹ =
      Nat.card (MulAction.orbit A (tw D (R.rep i))) / Nat.card A := by
    have e : Nat.card (MulAction.orbit A (tw D (R.rep i))) *
        Nat.card (Arrows D (R.rep i) (R.rep i)) = Nat.card A := by
      rw [← Nat.card_prod]
      exact Nat.card_congr ((Equiv.prodCongr (.refl _) (.subtypeEquivRight (key D · _ _))).trans
        (MulAction.orbitProdStabilizerEquivGroup A _))
    rw [← e, Nat.cast_mul, div_mul_cancel_left₀ (Nat.cast_ne_zero.2
      (left_ne_zero_of_mul (e.trans_ne Nat.card_pos.ne')))]
  have h2 : Nat.card (Σ i, MulAction.orbit A (tw D (R.rep i))) = Nat.card A := by
    refine Nat.card_congr (.ofBijective (·.2.1) ⟨?_, fun a => ?_⟩)
    · rintro ⟨i, x, hx⟩ ⟨j, y, hy⟩ (rfl : x = y)
      obtain rfl := R.unique i j ((arr D _ _).2
        (MulAction.orbit_eq_iff.2 hx ▸ MulAction.mem_orbit_symm.1 hy))
      rfl
    · obtain ⟨i, hi⟩ := R.covers a (isOfFinOrder_of_finite _)
      exact ⟨⟨i, a, (arr D _ _).1 hi⟩, rfl⟩
  rw [mass, Finset.sum_congr rfl fun i _ => h1 i, ← Finset.sum_div, div_eq_one_iff_eq hA, ← h2,
    Nat.card_sigma, Nat.cast_sum]

theorem build {G : Type} [CommGroup G] (s : G →* G) (m : ℕ) (hm : 0 < m)
    (hs : ∀ x, s^[m] x = x) (a b : ℕ) (hb : 0 < b) (r : Fin a → G)
    (hc : Nat.card {g // s g = g} = b) (cov : ∀ x, ∃ i g, g * r i = x * s g)
    (uniq : ∀ i j g, g * r i = r j * s g → i = j) :
    ∃ (G : Type) (_ : CommGroup G) (D : Descent G) (R : Forms D (Fin a)),
      ∀ i, Nat.card (Arrows D (R.rep i) (R.rep i)) = b := by
  have bij : Bijective s := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    refine ⟨fun x y h => ?_, fun x => ⟨s^[k] x, ?_⟩⟩
    · rw [← hs x, ← hs y, iterate_succ_apply, iterate_succ_apply, h]
    · rw [← iterate_succ_apply' s k x, hs]
  let D : Descent G := ⟨m, hm, .ofBijective s bij, 1, map_one _, fun g => (hs g).trans (by simp)⟩
  have desc : ∀ x, descends D x := by
    intro x
    have it : ∀ k y, (x * s ·)^[k] y = (x * s ·)^[k] 1 * s^[k] y := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        intro y
        rw [iterate_succ_apply', ih y, iterate_succ_apply', iterate_succ_apply', map_mul, mul_assoc]
    have hN : s ((x * s ·)^[m] 1) = (x * s ·)^[m] 1 := by
      have h1 := iterate_succ_apply' (x * s ·) m 1
      rw [iterate_succ_apply, it m, hs] at h1
      simp only [map_one, mul_one] at h1
      rw [mul_comm] at h1
      exact (mul_left_cancel h1).symm
    let H := s.eqLocus (.id G)
    have : Finite H := Nat.finite_of_card_ne_zero (hc.trans_ne hb.ne')
    show IsOfFinOrder ((x * s ·)^[m] 1 * 1)
    rw [mul_one]
    exact H.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨_, hN⟩ : H))
  exact ⟨G, inferInstance, D, ⟨r, fun _ => desc _, fun x _ => (cov x).imp fun _ ⟨g, h⟩ => ⟨g, h⟩,
    fun i j ⟨g, h⟩ => uniq i j g h⟩, fun i => (Nat.card_congr (.subtypeEquivRight fun g => by
      rw [mul_comm, mul_right_inj, eq_comm]; rfl)).trans hc⟩

variable {M : Type} [AddCommGroup M] {n : ℕ}

variable (M n) in
def per : AddSubgroup (ℕ → M) where
  carrier := {v | (∀ i, v (i + n) = v i) ∧ ∑ i ∈ Finset.range n, v i = 0}
  zero_mem' := by simp
  add_mem' := fun ⟨h1, h2⟩ ⟨h3, h4⟩ =>
    ⟨fun i => by simp [h1, h3], by simp [Finset.sum_add_distrib, h2, h4]⟩
  neg_mem' := fun ⟨h1, h2⟩ => ⟨fun i => by simp [h1], by simp [h2]⟩

theorem sum_shift {v : ℕ → M} (h : ∀ i, v (i + n) = v i) :
    ∑ i ∈ Finset.range n, v (i + 1) = ∑ i ∈ Finset.range n, v i := by
  have h1 := Finset.sum_range_succ v n
  rw [Finset.sum_range_succ', ← h 0, zero_add] at h1
  exact add_right_cancel h1

variable (M n) in
def sh : per M n →+ per M n where
  toFun v := ⟨fun i => v.1 (i + 1), fun i => by simp only [add_right_comm _ n, v.2.1],
    by rw [sum_shift v.2.1]; exact v.2.2⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem sh_iter (k : ℕ) (v : per M n) (i : ℕ) : ((sh M n)^[k] v).1 i = v.1 (i + k) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply']
    show ((sh M n)^[k] v).1 (i + 1) = _
    rw [ih, show i + 1 + k = i + (k + 1) by omega]

theorem sh_per (v : per M n) : IsPeriodicPt (sh M n) n v :=
  Subtype.ext (funext fun i => (sh_iter n v i).trans (v.2.1 i))

theorem prim (v : per M n) :
    ∃ g : ℕ → M, (∀ i, g (i + n) = g i) ∧ ∀ i, g (i + 1) = g i + v.1 i := by
  refine ⟨fun i => ∑ j ∈ Finset.range i, v.1 j, fun i => ?_, fun i => Finset.sum_range_succ _ _⟩
  induction i with
  | zero => simpa using v.2.2
  | succ i ih =>
    simp only at ih ⊢
    rw [add_right_comm, Finset.sum_range_succ, ih, Finset.sum_range_succ, v.2.1]

theorem solve (v : per M n) (g : ℕ → M)
    (h1 : ∀ i, g (i + n) = g i) (h2 : ∀ i, g (i + 1) = g i + v.1 i) (c : M)
    (hc : ∑ i ∈ Finset.range n, g i = n • c) : ∃ h : per M n, h + v = sh M n h := by
  refine ⟨⟨fun i => g i - c, fun i => by simp [h1], by simp [hc]⟩, ?_⟩
  ext i
  show g i - c + v.1 i = g (i + 1) - c
  rw [h2]; abel

theorem const {g : ℕ → M} (h : ∀ i, g (i + 1) = g i) (i : ℕ) : g i = g 0 := by
  induction i <;> simp [*]

theorem fix_iff (v : per M n) (h : sh M n v = v) : ∃ c : M, n • c = 0 ∧ ∀ i, v.1 i = c := by
  have h1 := const (g := v.1) (congrFun (congrArg Subtype.val h))
  have := v.2.2
  rw [Finset.sum_congr rfl fun i _ => h1 i] at this
  exact ⟨_, by simpa using this, h1⟩

def sp (a : ℕ) (t : ℤ) (i : ℕ) : ℤ := if a ∣ i then t else 0

theorem sp_per (a : ℕ) (t : ℤ) (i : ℕ) : sp a t (i + a) = sp a t i := by simp [sp]

theorem sp_sum (a : ℕ) (ha : 0 < a) (t : ℤ) : ∑ i ∈ Finset.range a, sp a t i = t :=
  (Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 ha) fun i hi h0 =>
    if_neg fun h => h0 (Nat.eq_zero_of_dvd_of_lt h (Finset.mem_range.1 hi))).trans
    (if_pos (dvd_zero a))

def rp (a : ℕ) (t : ℤ) : per ℤ a :=
  ⟨fun i => sp a t (i + 1) - sp a t i, fun i => by simp only [add_right_comm _ a, sp_per],
    by rw [Finset.sum_sub_distrib, sum_shift (sp_per a t), sub_self]⟩

theorem root (b : ℕ) (hb : 0 < b) (x : Additive ℂˣ) : ∃ c : Additive ℂˣ, x = b • c := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((Additive.toMul x : ℂˣ) : ℂ) hb
  have h0 : z ≠ 0 := fun h => (Additive.toMul x).ne_zero (by rw [← hz, h, zero_pow hb.ne'])
  exact ⟨.ofMul (Units.mk0 z h0), Additive.toMul.injective (Units.ext (by simp [hz]))⟩

theorem fixcard (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    Nat.card {g : per ℤ a × per (Additive ℂˣ) b // (sh _ _ g.1, sh _ _ g.2) = g} = b := by
  haveI : NeZero b := ⟨hb.ne'⟩
  refine Eq.trans ?_ (Complex.card_rootsOfUnity b)
  symm
  refine Nat.card_congr (.ofBijective (fun u => ⟨(0, ⟨fun _ => .ofMul u.1, fun _ => rfl, ?_⟩), rfl⟩)
    ⟨fun u w h => Subtype.ext (congrFun (congrArg (·.1.2.1) h) 0), ?_⟩)
  · rw [Finset.sum_const, Finset.card_range, ← ofMul_pow, (mem_rootsOfUnity b u.1).1 u.2]; rfl
  · rintro ⟨⟨v, w⟩, h⟩
    obtain ⟨c, hc, hv⟩ := fix_iff v (congrArg Prod.fst h)
    obtain ⟨d, hd, hw⟩ := fix_iff w (congrArg Prod.snd h)
    obtain rfl := (smul_eq_zero.1 hc).resolve_left ha.ne'
    exact ⟨⟨Additive.toMul d, (mem_rootsOfUnity b _).2 hd⟩, Subtype.ext (Prod.ext
      (Subtype.ext (funext fun i => (hv i).symm)) (Subtype.ext (funext fun i => (hw i).symm)))⟩

theorem part2 (a b : ℕ) (hb : 0 < b) :
    ∃ (G : Type) (_ : CommGroup G) (D : Descent G) (R : Forms D (Fin a)),
      ∀ i, Nat.card (Arrows D (R.rep i) (R.rep i)) = b := by
  rcases a.eq_zero_or_pos with rfl | ha
  · refine ⟨Multiplicative ℤ, inferInstance, ⟨2, two_pos, .refl _, .ofAdd 1, rfl, by simp⟩,
      ⟨Fin.elim0, (·.elim0), fun (x : ℤ) hx => ?_, (·.elim0)⟩, (·.elim0)⟩
    obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.1 hx
    have : n • (x + (x + 0) + 1) = 0 := h
    simp at this <;> omega
  refine build (G := Multiplicative (per ℤ a × per (Additive ℂˣ) b))
    (AddMonoidHom.toMultiplicative (.prodMap (sh _ _) (sh _ _))) (a * b) (Nat.mul_pos ha hb)
    (fun x => ?_) a b hb (fun i => .ofAdd (rp a i, 0)) (fixcard a b ha hb) ?_ ?_
  · show (Prod.map (sh _ _) (sh _ _))^[a * b] x = x
    rw [Prod.map_iterate]
    exact Prod.ext ((sh_per x.1).mul_const b) ((sh_per x.2).const_mul a)
  · rintro ⟨v, w⟩
    obtain ⟨g, g1, g2⟩ := prim (-v)
    obtain ⟨k, k1, k2⟩ := prim (-w)
    obtain ⟨d, hd⟩ := root b hb (∑ i ∈ Finset.range b, k i)
    obtain ⟨y, hy⟩ := solve _ k k1 k2 d hd
    have ha' : (0 : ℤ) < a := by exact_mod_cast ha
    set S := ∑ i ∈ Finset.range a, g i with hS
    obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg (-S) ha'.ne')
    obtain ⟨x, hx⟩ := solve (-v + rp a t) (fun i => g i + sp a t i)
      (fun i => by simp only [g1, sp_per])
      (fun i => by
        show g (i + 1) + _ = g i + _ + ((-v).1 i + (sp a t (i + 1) - sp a t i))
        rw [g2]; ring) (-((-S) / a)) (by
        rw [Finset.sum_add_distrib, sp_sum a ha, ← hS]
        have := Int.emod_add_mul_ediv (-S) a
        simp only [nsmul_eq_mul]
        linarith)
    refine ⟨⟨t, by have := Int.emod_lt_of_pos (-S) ha'; omega⟩, .ofAdd (x, y), Prod.ext ?_ ?_⟩
    · show x + rp a t = v + sh _ _ x
      rw [← hx]; abel
    · show y + 0 = w + sh _ _ y
      rw [← hy]; abel
  · intro i j g h
    have h2 := const (g := fun n => g.1.1 n + sp a j n - sp a i n) fun n => by
      have : g.1.1 n + (sp a i (n + 1) - sp a i n) = sp a j (n + 1) - sp a j n + g.1.1 (n + 1) :=
        congrFun (congrArg Subtype.val (congrArg Prod.fst h)) n
      show g.1.1 (n + 1) + _ - _ = _
      linarith
    have h3 : ∑ n ∈ Finset.range a, (g.1.1 n + sp a j n - sp a i n) =
        ∑ n ∈ Finset.range a, (g.1.1 0 + sp a j 0 - sp a i 0) :=
      Finset.sum_congr rfl fun n _ => h2 n
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, g.1.2.2, sp_sum a ha, sp_sum a ha,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, zero_add] at h3
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt (Nat.modEq_iff_dvd.2 ⟨_, h3⟩) i.2 j.2)

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_194775.main := by
  refine ⟨fun D => ⟨part1_ex D, part1_mass D⟩, fun a b hb => ?_⟩
  obtain ⟨G, i, D, R, h⟩ := part2 a b hb
  have hm : OMA.S_mo_194775.mass D R = a / b := by
    simp [OMA.S_mo_194775.mass, h, div_eq_mul_inv]
  refine ⟨G, i, D, R, fun hab => not_finite_iff_infinite.1 fun _ => hab ?_, h, hm⟩
  exact_mod_cast (div_eq_one_iff_eq (by positivity)).1 (hm.symm.trans (part1_mass D R))
