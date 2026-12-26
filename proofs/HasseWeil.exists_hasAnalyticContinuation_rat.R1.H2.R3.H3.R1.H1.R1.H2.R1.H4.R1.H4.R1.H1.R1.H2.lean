import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @drdedge

/-!
# Patching finite actions with varying scalar lifts

One nonprincipal ultrafilter selects limits of matrix entries and of scalar
witnesses. The latter move with the precision. To evaluate the limiting
action on them, use finite generation of the kernel at each fixed precision.
Its generators eventually vanish for the approximating actions. Thus the
necessary uniform control follows from the ring hypotheses.
-/

namespace MatrixLimit

open Filter IsLocalRing

section Compact

variable {R : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
  [Finite (ResidueField R)] [IsAdicComplete (maximalIdeal R) R]

private lemma compact (u : Ultrafilter ℕ) (x : ℕ → R) :
    ∃ a : R, ∀ k : ℕ, ∀ᶠ n in (u : Filter ℕ), x n - a ∈ maximalIdeal R ^ k := by
  classical
  have chooseResidue (k : ℕ) :
      ∃ b : R, ∀ᶠ n in (u : Filter ℕ), x n - b ∈ maximalIdeal R ^ k := by
    let I := maximalIdeal R ^ k
    letI : Finite (R ⧸ I) := finite_quotient_iff.mpr ⟨k, le_rfl⟩
    let q := Ideal.Quotient.mk I
    obtain ⟨z, hz⟩ := Ultrafilter.eq_pure_of_finite (u.map (fun n => q (x n)))
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine ⟨b, ?_⟩
    have ev : ∀ᶠ n in (u : Filter ℕ), q (x n) = q b := by
      have h : {q b} ∈ u.map (fun n => q (x n)) := by
        rw [hz, Ultrafilter.mem_pure]
        exact Set.mem_singleton _
      exact Ultrafilter.mem_map.mp h
    exact ev.mono fun _ h => Ideal.Quotient.eq.mp h
  choose f hf using chooseResidue
  have cauchy : ∀ {m n : ℕ}, m ≤ n →
      f m ≡ f n [SMOD (maximalIdeal R ^ m • ⊤ : Submodule R R)] := by
    intro m n h
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    obtain ⟨a, ha, hb⟩ := ((hf m).and (hf n)).exists
    have hh := (maximalIdeal R ^ m).sub_mem (Ideal.pow_le_pow_right h hb) ha
    rwa [sub_sub_sub_cancel_left] at hh
  obtain ⟨a, ha⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete (maximalIdeal R) R) cauchy
  refine ⟨a, fun k => ?_⟩
  specialize ha k
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at ha
  filter_upwards [hf k] with n hn
  simpa only [sub_add_sub_cancel] using (maximalIdeal R ^ k).add_mem hn ha

private lemma closed (u : Ultrafilter ℕ) (J : Ideal R) (z : ℕ → R) (a : R)
    (hz : ∀ n, z n ∈ J)
    (ha : ∀ k : ℕ, ∀ᶠ n in (u : Filter ℕ), z n - a ∈ maximalIdeal R ^ k) :
    a ∈ J := by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply IsHausdorff.haus' (I := maximalIdeal R)
  intro k
  rw [SModEq.zero]
  obtain ⟨n, hn⟩ := (ha k).exists
  have hx : a - z n ∈ maximalIdeal R ^ k := by
    rw [← neg_sub]
    exact (maximalIdeal R ^ k).neg_mem hn
  have hh := Submodule.smul_mem_smul hx
    (show (1 : R ⧸ J) ∈ (⊤ : Submodule R (R ⧸ J)) from Submodule.mem_top)
  change Ideal.Quotient.mk J (a - z n) * (1 : R ⧸ J) ∈ _ at hh
  rwa [mul_one, map_sub,
    Ideal.Quotient.eq_zero_iff_mem.mpr (hz n), sub_zero] at hh

/-- Evaluation of a moving argument in a finite target. -/
private lemma evaluate {C : Type} [Ring C] [Finite C] (u : Ultrafilter ℕ)
    (g : ℕ → R →+* C) (φ : R →+* C)
    (hg : ∀ b, ∀ᶠ n in (u : Filter ℕ), g n b = φ b)
    (z : ℕ → R) (a : R)
    (ha : ∀ k : ℕ, ∀ᶠ n in (u : Filter ℕ), z n - a ∈ maximalIdeal R ^ k) :
    ∀ᶠ n in (u : Filter ℕ), g n (z n) = φ a := by
  let I := RingHom.ker φ
  have hf : Finite (R ⧸ I) :=
    Finite.of_injective _ (RingHom.kerLift_injective φ)
  obtain ⟨k, hk⟩ := finite_quotient_iff.mp hf
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian I
  have ev : ∀ᶠ n in (u : Filter ℕ), ∀ b ∈ (s : Set R), g n b = φ b :=
    (eventually_all_finite s.finite_toSet).mpr fun b _ => hg b
  filter_upwards [ev, ha k, hg a] with n h hdiff he
  have hi : I ≤ RingHom.ker (g n) := by
    rw [← hs, Ideal.span_le]
    intro b hb
    rw [SetLike.mem_coe, RingHom.mem_ker, h b hb]
    apply RingHom.mem_ker.mp
    change b ∈ I
    rw [← hs]
    exact Submodule.subset_span hb
  have hh := RingHom.mem_ker.mp (hi (hk hdiff))
  rw [map_sub, sub_eq_zero] at hh
  exact hh.trans he

end Compact

private lemma map_scalar {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (d : ℕ) (a : R) :
    f.mapMatrix (Matrix.scalar (Fin d) a) = Matrix.scalar (Fin d) (f a) := by
  ext i j
  by_cases he : i = j <;>
    simp [RingHom.mapMatrix_apply, Matrix.scalar_apply, Matrix.diagonal_apply, he]

private lemma separate {A : Type} [CommRing A] [IsLocalRing A]
    [IsAdicComplete (maximalIdeal A) A] {d : ℕ} (X Y : Matrix (Fin d) (Fin d) A)
    (h : ∀ k : ℕ, (Ideal.Quotient.mk (maximalIdeal A ^ k)).mapMatrix X =
      (Ideal.Quotient.mk (maximalIdeal A ^ k)).mapMatrix Y) : X = Y := by
  ext i j
  apply (IsHausdorff.eq_iff_smodEq (I := maximalIdeal A)).mpr
  intro k
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  apply Ideal.Quotient.eq.mp
  exact congrArg (fun M => M i j) (h k)

end MatrixLimit

open Filter IsLocalRing MatrixLimit

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1.H2 := by
  classical
  intro A B _ _ _ _ _ _ _ _ _ _ d K J actions
  let Q := fun k : ℕ => A ⧸ maximalIdeal A ^ k
  let q := fun k : ℕ => Ideal.Quotient.mk (maximalIdeal A ^ k)
  let π : ∀ k : ℕ, Matrix (Fin d) (Fin d) A →+* Matrix (Fin d) (Fin d) (Q k) :=
    fun k => (q k).mapMatrix
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have large (k : ℕ) : ∀ᶠ n in (u : Filter ℕ), k ≤ n :=
    (eventually_ge_atTop k).filter_mono (Ultrafilter.of_le _)
  choose ρ hs hk using actions
  have reps (n : ℕ) (b : B) (i j : Fin d) : ∃ x : A, q n x = ρ n b i j :=
    Ideal.Quotient.mk_surjective _
  choose t ht using reps
  choose x hx using fun b i j => compact u (fun n => t n b i j)
  let F : B → Matrix (Fin d) (Fin d) A := fun b => Matrix.of (x b)
  let g : ∀ k : ℕ, ℕ → B →+* Matrix (Fin d) (Fin d) (Q k) :=
    fun k n => if h : k ≤ n then
      (Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := maximalIdeal A) h)).mapMatrix.comp (ρ n)
    else ρ k
  have approx (k : ℕ) (b : B) :
      ∀ᶠ n in (u : Filter ℕ), g k n b = π k (F b) := by
    have ev : ∀ᶠ n in (u : Filter ℕ), ∀ i j, t n b i j - x b i j ∈ maximalIdeal A ^ k :=
      eventually_all.mpr fun i => eventually_all.mpr fun j => hx b i j k
    filter_upwards [large k, ev] with n hn he
    dsimp only [g]
    rw [dif_pos hn]
    ext i j
    change (Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := maximalIdeal A) hn))
      (ρ n b i j) = q k (x b i j)
    rw [← ht, Ideal.Quotient.factor_mk]
    exact Ideal.Quotient.eq.mpr (he i j)
  let ψ : B →+* Matrix (Fin d) (Fin d) A :=
    { toFun := F
      map_one' := by
        apply separate
        intro k
        obtain ⟨n, hn⟩ := (approx k 1).exists
        change π k (F 1) = π k 1
        rw [← hn, map_one, map_one]
      map_zero' := by
        apply separate
        intro k
        obtain ⟨n, hn⟩ := (approx k 0).exists
        change π k (F 0) = π k 0
        rw [← hn, map_zero, map_zero]
      map_mul' := by
        intro a b
        apply separate
        intro k
        obtain ⟨n, hn, ha, hb⟩ := ((approx k (a*b)).and ((approx k a).and (approx k b))).exists
        change π k (F (a*b)) = π k (F a * F b)
        rw [map_mul, ← hn, ← ha, ← hb, map_mul]
      map_add' := by
        intro a b
        apply separate
        intro k
        obtain ⟨n, hn, ha, hb⟩ := ((approx k (a+b)).and ((approx k a).and (approx k b))).exists
        change π k (F (a+b)) = π k (F a + F b)
        rw [map_add, ← hn, ← ha, ← hb, map_add] }
  have lift (I : Ideal B) (z : ℕ → B) (hz : ∀ n, z n ∈ I) (M : Matrix (Fin d) (Fin d) A)
      (hm : ∀ k, ∀ᶠ n in (u : Filter ℕ), g k n (z n) = π k M) :
      ∃ a ∈ I, ψ a = M := by
    obtain ⟨a, ha⟩ := compact u z
    refine ⟨a, closed u I z a hz ha, separate _ _ fun k => ?_⟩
    letI : Finite (Q k) := finite_quotient_iff.mpr ⟨k, le_rfl⟩
    have ev := evaluate u (g k) ((π k).comp ψ) (approx k) z a ha
    obtain ⟨n, h₁, h₂⟩ := (ev.and (hm k)).exists
    exact h₁.symm.trans h₂
  refine ⟨ψ, ?_, ?_⟩
  · intro a
    choose b hb using fun n => hs n (q n a)
    obtain ⟨z, _, hz⟩ := lift ⊤ b (fun _ => Submodule.mem_top) (Matrix.scalar (Fin d) a) (by
      intro k
      filter_upwards [large k] with n hn
      dsimp only [g, π]
      rw [dif_pos hn, RingHom.comp_apply, hb, map_scalar, map_scalar]
      rfl)
    exact ⟨z, hz⟩
  · intro b hb i j
    choose z hz he using fun n => hk n b hb i j
    apply lift J z hz
    intro k
    filter_upwards [large k, approx k b] with n hn h
    dsimp only [g, π] at h ⊢
    rw [dif_pos hn, RingHom.comp_apply] at h
    rw [dif_pos hn, RingHom.comp_apply, he, map_scalar, map_scalar]
    exact congrArg (Matrix.scalar (Fin d)) (congrArg (fun M => M i j) h)
