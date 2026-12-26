import OMAStatements.S_mo_404156

open OMA.S_mo_404156

namespace OMA.P404156

open TensorProduct

section limit
variable (R : Type) [CommRing R] (F : Type) [AddCommGroup F] [Module R F]
  (M : ℕ → Type) [∀ n, AddCommGroup (M n)] [∀ n, Module R (M n)] (f : ∀ n, M (n + 1) →ₗ[R] M n)

theorem mem_towerLim (x : ∀ n, M n) : x ∈ towerLim R M f ↔ ∀ n, f n (x (n + 1)) = x n := by
  unfold towerLim
  rw [LinearMap.mem_ker]
  constructor
  · intro h n
    exact sub_eq_zero.mp (congrFun h n)
  · intro h
    funext n
    exact sub_eq_zero.mpr (h n)

/-- the coordinates of a tensor in a basis of the right factor are natural in the left factor -/
theorem nat_coord {κ : Type} [DecidableEq κ] (C : Module.Basis κ R F) {N N' : Type} [AddCommGroup N] [Module R N]
    [AddCommGroup N'] [Module R N'] (g : N →ₗ[R] N') (x : N ⊗[R] F) (i : κ) :
    TensorProduct.equivFinsuppOfBasisRight C (g.rTensor F x) i =
      g (TensorProduct.equivFinsuppOfBasisRight C x i) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul m n =>
    rw [LinearMap.rTensor_tmul, TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply,
      TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, map_smul]
  | add x y hx hy =>
    simp only [map_add, Finsupp.add_apply, hx, hy]

theorem repr_sum {κ : Type} [Fintype κ] [DecidableEq κ] (C : Module.Basis κ R F) {N : Type} [AddCommGroup N]
    [Module R N] (x : N ⊗[R] F) :
    x = ∑ i, (TensorProduct.equivFinsuppOfBasisRight C x i) ⊗ₜ[R] C i := by
  have h := (TensorProduct.equivFinsuppOfBasisRight (M := N) C).symm_apply_apply x
  rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply, Finsupp.sum_fintype _ _ (by intro i; simp)] at h
  exact h.symm

theorem lim_tensor [Module.Free R F] [Module.Finite R F] :
    Function.Injective (limTensorMap R F M f) ∧
    ∀ y : ∀ n, M n ⊗[R] F, y ∈ LinearMap.range (limTensorMap R F M f) ↔
      y ∈ towerLim R (fun n => M n ⊗[R] F) (fun n => (f n).rTensor F) := by
  classical
  haveI := Module.Free.ChooseBasisIndex.fintype R F
  let C := Module.Free.chooseBasis R F
  let π : ∀ n, towerLim R M f →ₗ[R] M n := fun n =>
    (LinearMap.proj (R := R) (φ := M) n).comp (towerLim R M f).subtype
  have hcomp : ∀ n, (f n).comp (π (n + 1)) = π n := by
    intro n
    apply LinearMap.ext
    intro u
    exact (mem_towerLim R M f _).mp u.2 n
  have hcan : ∀ (x : (↥(towerLim R M f)) ⊗[R] F) (n : ℕ),
      limTensorMap R F M f x n = (π n).rTensor F x := fun x n => rfl
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have h0 : ∀ i, TensorProduct.equivFinsuppOfBasisRight C x i = 0 := by
      intro i
      apply Subtype.ext
      funext n
      have h1 := nat_coord R F C (π n) x i
      rw [← hcan, hx] at h1
      have h2 : TensorProduct.equivFinsuppOfBasisRight C ((0 : ∀ n, M n ⊗[R] F) n) i = 0 := by
        simp
      rw [h2] at h1
      exact h1.symm
    rw [repr_sum R F C x]
    apply Finset.sum_eq_zero
    intro i _
    rw [h0 i, TensorProduct.zero_tmul]
  · intro y
    rw [mem_towerLim]
    constructor
    · rintro ⟨x, rfl⟩ n
      rw [hcan, hcan, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hcomp]
    · intro hy
      have hz : ∀ i, (fun n => TensorProduct.equivFinsuppOfBasisRight C (y n) i) ∈ towerLim R M f := by
        intro i
        rw [mem_towerLim]
        intro n
        rw [← nat_coord R F C (f n) (y (n + 1)) i, hy n]
      refine ⟨∑ i, (⟨_, hz i⟩ : towerLim R M f) ⊗ₜ[R] C i, ?_⟩
      funext n
      have h2 := repr_sum R F C (y n)
      rw [hcan, map_sum]
      simp only [LinearMap.rTensor_tmul]
      exact h2.symm

end limit

section witt
variable {p : ℕ} [Fact p.Prime]

theorem dvd_iff_coeff_zero {A : Type} [CommRing A] [CharP A p] [PerfectRing A p] (x : WittVector p A) :
    (p : WittVector p A) ∣ x ↔ x.coeff 0 = 0 := by
  rw [← Ideal.mem_span_singleton]
  exact WittVector.mem_span_p_iff_coeff_zero_eq_zero x

theorem eq_zero_of_forall_dvd {A : Type} [CommRing A] [CharP A p] [PerfectRing A p] (z : WittVector p A)
    (h : ∀ n : ℕ, (p : WittVector p A) ^ n ∣ z) : z = 0 := by
  ext n
  have h1 := h (n + 1)
  rw [← Ideal.mem_span_singleton, WittVector.mem_span_p_pow_iff_le_coeff_eq_zero] at h1
  rw [h1 n (Nat.lt_succ_self n)]
  simp

theorem lim_exists {A : Type} [CommRing A] [CharP A p] [PerfectRing A p] (s : ℕ → WittVector p A)
    (hs : ∀ n, (p : WittVector p A) ^ n ∣ s (n + 1) - s n) :
    ∃ a, ∀ n, (p : WittVector p A) ^ n ∣ s n - a := by
  have hc : ∀ m n, m ≤ n → (p : WittVector p A) ^ m ∣ s m - s n := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      have h1 : (p : WittVector p A) ^ m ∣ s (n + 1) - s n := (pow_dvd_pow _ hmn).trans (hs n)
      have e : s m - s (n + 1) = (s m - s n) - (s (n + 1) - s n) := by ring
      rw [e]
      exact dvd_sub ih h1
  obtain ⟨a, ha⟩ := IsPrecomplete.prec' (I := Ideal.span {(p : WittVector p A)}) s (by
    intro m n hmn
    rw [SModEq.sub_mem]
    simp only [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact hc m n hmn)
  refine ⟨a, fun n => ?_⟩
  have h2 := ha n
  rw [SModEq.sub_mem] at h2
  simpa only [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using h2

variable {k L : Type} [Field k] [Field L] [CharP k p] [CharP L p] [PerfectRing k p] [PerfectRing L p]
  [Algebra k L] {ι : Type} [Fintype ι] (b : Module.Basis ι k L)

theorem cc_term (c : WittVector p k) (i : ι) :
    (WittVector.map (algebraMap k L) c * WittVector.teichmuller p (b i)).coeff 0 = c.coeff 0 • b i := by
  have h : ∀ z : WittVector p L, z.coeff 0 = WittVector.constantCoeff z := fun z => rfl
  rw [h, map_mul, ← h, ← h, WittVector.map_coeff, WittVector.teichmuller_coeff_zero, Algebra.smul_def]

theorem cc_sum (a : ι → WittVector p k) :
    (∑ i, WittVector.map (algebraMap k L) (a i) * WittVector.teichmuller p (b i)).coeff 0 =
      ∑ i, (a i).coeff 0 • b i := by
  have h : ∀ z : WittVector p L, z.coeff 0 = WittVector.constantCoeff z := fun z => rfl
  rw [h, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← h]
  exact cc_term b (a i) i

/-- one step of the approximation: modulo `p` every element is a combination of the Teichmuller lifts -/
theorem step (y : WittVector p L) :
    ∃ a : ι → WittVector p k, ∃ y' : WittVector p L,
      y = ∑ i, WittVector.map (algebraMap k L) (a i) * WittVector.teichmuller p (b i) + (p : WittVector p L) * y' := by
  have h : (p : WittVector p L) ∣ y - ∑ i, WittVector.map (algebraMap k L)
      (WittVector.teichmuller p (b.repr (y.coeff 0) i)) * WittVector.teichmuller p (b i) := by
    rw [dvd_iff_coeff_zero]
    have h0 : ∀ z w : WittVector p L, (z - w).coeff 0 = z.coeff 0 - w.coeff 0 := by
      intro z w
      exact map_sub (WittVector.constantCoeff : WittVector p L →+* L) z w
    rw [h0, cc_sum b]
    simp only [WittVector.teichmuller_coeff_zero]
    rw [b.sum_repr, sub_self]
  obtain ⟨y', hy'⟩ := h
  exact ⟨fun i => WittVector.teichmuller p (b.repr (y.coeff 0) i), y', by rw [← hy']; ring⟩

/-- the Teichmuller lifts of a basis generate -/
theorem surj (y : WittVector p L) :
    ∃ a : ι → WittVector p k,
      y = ∑ i, WittVector.map (algebraMap k L) (a i) * WittVector.teichmuller p (b i) := by
  choose stp nxt hstep using step (p := p) b
  let Y : ℕ → WittVector p L := fun n => nxt^[n] y
  let s : ℕ → ι → WittVector p k := fun n i => ∑ m ∈ Finset.range n, (p : WittVector p k) ^ m * stp (Y m) i
  have hs : ∀ n i, s (n + 1) i = s n i + (p : WittVector p k) ^ n * stp (Y n) i := by
    intro n i
    exact Finset.sum_range_succ _ n
  have hY : ∀ n, Y (n + 1) = nxt (Y n) := by
    intro n
    exact Function.iterate_succ_apply' nxt n y
  have key : ∀ n, y = ∑ i, WittVector.map (algebraMap k L) (s n i) * WittVector.teichmuller p (b i) +
      (p : WittVector p L) ^ n * Y n := by
    intro n
    induction n with
    | zero =>
      have e : ∀ i, s 0 i = 0 := fun i => Finset.sum_range_zero _
      simp only [e, map_zero, zero_mul, Finset.sum_const_zero, pow_zero, one_mul, zero_add]
      rfl
    | succ n ih =>
      have e : ∀ i, WittVector.map (algebraMap k L) (s (n + 1) i) * WittVector.teichmuller p (b i) =
          WittVector.map (algebraMap k L) (s n i) * WittVector.teichmuller p (b i) +
          (p : WittVector p L) ^ n * (WittVector.map (algebraMap k L) (stp (Y n) i) *
            WittVector.teichmuller p (b i)) := by
        intro i
        rw [hs, map_add, map_mul, map_pow, map_natCast]
        ring
      rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_add_distrib, ← Finset.mul_sum, hY]
      have h1 := hstep (Y n)
      have e2 : ∑ i, WittVector.map (algebraMap k L) (s n i) * WittVector.teichmuller p (b i) +
          (p : WittVector p L) ^ n * ∑ i, WittVector.map (algebraMap k L) (stp (Y n) i) *
            WittVector.teichmuller p (b i) + (p : WittVector p L) ^ (n + 1) * nxt (Y n) =
          ∑ i, WittVector.map (algebraMap k L) (s n i) * WittVector.teichmuller p (b i) +
          (p : WittVector p L) ^ n * (∑ i, WittVector.map (algebraMap k L) (stp (Y n) i) *
            WittVector.teichmuller p (b i) + (p : WittVector p L) * nxt (Y n)) := by
        ring
      rw [e2, ← h1]
      exact ih
  have hlim : ∀ i, ∃ a, ∀ n, (p : WittVector p k) ^ n ∣ s n i - a := by
    intro i
    apply lim_exists (fun n => s n i)
    intro n
    exact ⟨stp (Y n) i, by rw [hs]; ring⟩
  choose a ha using hlim
  refine ⟨a, ?_⟩
  have hz : y - ∑ i, WittVector.map (algebraMap k L) (a i) * WittVector.teichmuller p (b i) = 0 := by
    apply eq_zero_of_forall_dvd
    intro n
    have e : y - ∑ i, WittVector.map (algebraMap k L) (a i) * WittVector.teichmuller p (b i) =
        ∑ i, WittVector.map (algebraMap k L) (s n i - a i) * WittVector.teichmuller p (b i) +
          (p : WittVector p L) ^ n * Y n := by
      have h1 := key n
      have e3 : ∑ i, WittVector.map (algebraMap k L) (s n i - a i) * WittVector.teichmuller p (b i) =
          ∑ i, WittVector.map (algebraMap k L) (s n i) * WittVector.teichmuller p (b i) -
          ∑ i, WittVector.map (algebraMap k L) (a i) * WittVector.teichmuller p (b i) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_sub, sub_mul]
      rw [e3]
      nth_rewrite 1 [h1]
      ring
    rw [e]
    apply dvd_add
    · apply Finset.dvd_sum
      intro i _
      obtain ⟨c, hc⟩ := ha i n
      rw [hc, map_mul, map_pow, map_natCast, mul_assoc]
      exact dvd_mul_right _ _
    · exact dvd_mul_right _ _
  exact sub_eq_zero.mp hz

/-- a relation between the Teichmuller lifts has all coefficients divisible by `p` -/
theorem indep_one (a : ι → WittVector p k)
    (h : ∑ i, WittVector.map (algebraMap k L) (a i) * WittVector.teichmuller p (b i) = 0) (i : ι) :
    (p : WittVector p k) ∣ a i := by
  rw [dvd_iff_coeff_zero]
  have h1 := cc_sum (p := p) b a
  rw [h] at h1
  have h2 : ∑ i, (a i).coeff 0 • b i = 0 := by
    rw [← h1]
    simp
  exact Fintype.linearIndependent_iff.mp b.linearIndependent (fun i => (a i).coeff 0) h2 i

theorem indep_pow (n : ℕ) : ∀ (a : ι → WittVector p k),
    ∑ i, WittVector.map (algebraMap k L) (a i) * WittVector.teichmuller p (b i) = 0 →
    ∀ i, (p : WittVector p k) ^ n ∣ a i := by
  induction n with
  | zero =>
    intro a _ i
    simp
  | succ n ih =>
    intro a h i
    have h1 := indep_one b a h
    choose a' ha' using h1
    have h2 : (p : WittVector p L) *
        ∑ i, WittVector.map (algebraMap k L) (a' i) * WittVector.teichmuller p (b i) = 0 := by
      rw [← h, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [ha' j, map_mul, map_natCast, mul_assoc]
    have h3 : ∑ i, WittVector.map (algebraMap k L) (a' i) * WittVector.teichmuller p (b i) = 0 := by
      rcases mul_eq_zero.mp h2 with h4 | h4
      · exact absurd h4 (WittVector.p_nonzero p L)
      · exact h4
    obtain ⟨c, hc⟩ := ih a' h3 i
    exact ⟨c, by rw [ha' i, hc]; ring⟩

/-- the Teichmuller lifts of a basis are independent -/
theorem indep (a : ι → WittVector p k)
    (h : ∑ i, WittVector.map (algebraMap k L) (a i) * WittVector.teichmuller p (b i) = 0) (i : ι) :
    a i = 0 :=
  eq_zero_of_forall_dvd (a i) (fun n => indep_pow b n a h i)

end witt

end OMA.P404156

open OMA.P404156 in
theorem OMA.solution : type_of% @OMA.S_mo_404156.main := by
  intro p _ k L _ _ _ _ _ _ _
  letI inst : Algebra (WittVector p k) (WittVector p L) := (WittVector.map (algebraMap k L)).toAlgebra
  haveI : PerfectField k := PerfectRing.toPerfectField k p
  haveI : PerfectField L := Algebra.IsAlgebraic.perfectField k
  haveI : PerfectRing L p := PerfectField.toPerfectRing p
  let b := Module.finBasis k L
  let e : Fin (Module.finrank k L) → WittVector p L := fun i => WittVector.teichmuller p (b i)
  have hsmul : ∀ (a : WittVector p k) (x : WittVector p L),
      a • x = WittVector.map (algebraMap k L) a * x := fun a x => rfl
  have hli : LinearIndependent (WittVector p k) e := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    simp only [hsmul] at ha
    exact indep b a ha i
  have hsp : ⊤ ≤ Submodule.span (WittVector p k) (Set.range e) := by
    intro y _
    rw [Submodule.mem_span_range_iff_exists_fun]
    obtain ⟨a, ha⟩ := surj (p := p) b y
    refine ⟨a, ?_⟩
    simp only [hsmul]
    exact ha.symm
  let B := Module.Basis.mk hli hsp
  haveI hfree : Module.Free (WittVector p k) (WittVector p L) := Module.Free.of_basis B
  haveI hfin : Module.Finite (WittVector p k) (WittVector p L) := Module.Finite.of_basis B
  refine ⟨⟨hfree, hfin, ?_⟩, ?_⟩
  · rw [Module.finrank_eq_card_basis B, Fintype.card_fin]
  · intro M _ _ f
    exact lim_tensor (WittVector p k) (WittVector p L) M f
