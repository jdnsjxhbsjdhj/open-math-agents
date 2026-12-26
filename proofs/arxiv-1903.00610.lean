import OMAStatements.S_arxiv_1903_00610
import Mathlib

section

open scoped TensorProduct
open OMA.S_arxiv_1903_00610

variable {R M N P : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [AddCommGroup P] [Module R P] (𝔪 : Ideal R) (μ : M →ₗ[R] N →ₗ[R] P)
  (H_M : AddSubgroup M) (H_N : AddSubgroup N) (H_P : AddSubgroup P)

theorem jsMono {i j : ℕ} (h : i ≤ j) : 𝔪 ^ j • (⊤ : Submodule R M) ≤ 𝔪 ^ i • ⊤ :=
  Submodule.smul_mono_left (Ideal.pow_le_pow_right h)

theorem jsGraded (H : AddSubgroup M) (s : ℕ) :
    SeparatesJets 𝔪 H s ↔
        ∀ i ≤ s, ∀ m ∈ 𝔪 ^ i • (⊤ : Submodule R M),
          ∃ h ∈ H, h ∈ 𝔪 ^ i • (⊤ : Submodule R M) ∧
            m - h ∈ 𝔪 ^ (i + 1) • (⊤ : Submodule R M) := by
  refine ⟨fun hs i hi m hm => (hs m).imp fun h ⟨hH, hd⟩ =>
    ⟨hH, by simpa using sub_mem hm (jsMono 𝔪 (by omega) hd), jsMono 𝔪 (by omega) hd⟩,
    fun hg m => ?_⟩
  have key : ∀ i ≤ s + 1, ∃ h ∈ H, m - h ∈ 𝔪 ^ i • (⊤ : Submodule R M) := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨0, H.zero_mem, by simp⟩
    | succ i ih =>
      intro hi
      obtain ⟨h, hH, hd⟩ := ih (by omega)
      obtain ⟨h', hH', -, hd'⟩ := hg i (by omega) _ hd
      exact ⟨h + h', add_mem hH hH', by rwa [← sub_sub]⟩
  exact key _ le_rfl

theorem jsMul {j k : ℕ} {x : M} {y : N} (hx : x ∈ 𝔪 ^ j • (⊤ : Submodule R M))
    (hy : y ∈ 𝔪 ^ k • (⊤ : Submodule R N)) : μ x y ∈ 𝔪 ^ (j + k) • (⊤ : Submodule R P) := by
  refine Submodule.smul_induction_on hx (fun r hr m _ => ?_) fun a b ha hb => by
    simpa using add_mem ha hb
  refine Submodule.smul_induction_on hy (fun t ht n _ => ?_) fun a b ha hb => by
    simpa using add_mem ha hb
  rw [LinearMap.map_smul₂, map_smul, smul_smul, pow_add]
  exact Submodule.smul_mem_smul (Ideal.mul_mem_mul hr ht) trivial

theorem jsSep (hs : Function.Surjective (TensorProduct.lift μ))
    (hμ : ∀ h₁ ∈ H_M, ∀ h₂ ∈ H_N, μ h₁ h₂ ∈ H_P) (a b : ℕ) (ha : SeparatesJets 𝔪 H_M a)
    (hb : SeparatesJets 𝔪 H_N b) : SeparatesJets 𝔪 H_P (a + b) := by
  rw [jsGraded]
  intro i hi z hz
  obtain ⟨j, k, hj, hk, rfl⟩ : ∃ j k, j ≤ a ∧ k ≤ b ∧ i = j + k := ⟨min i a, i - min i a, by omega⟩
  have : z ∈ H_P ⊔ (𝔪 ^ (j + k + 1) • (⊤ : Submodule R P)).toAddSubgroup := by
    refine Submodule.smul_induction_on hz (fun r hr p _ => ?_) fun _ _ => add_mem
    obtain ⟨w, rfl⟩ := hs p
    refine TensorProduct.induction_on w (by simp) (fun m n => ?_) fun u v hu hv => by
      rw [map_add, smul_add]; exact add_mem hu hv
    rw [pow_add] at hr
    refine Submodule.mul_induction_on hr (fun u hu v hv => ?_) fun _ _ h1 h2 => by
      rw [add_smul]; exact add_mem h1 h2
    have hy : v • n ∈ 𝔪 ^ k • (⊤ : Submodule R N) := Submodule.smul_mem_smul hv trivial
    obtain ⟨h1, h1H, h1m, h1d⟩ :=
      (jsGraded 𝔪 H_M a).1 ha j hj (u • m) (Submodule.smul_mem_smul hu trivial)
    obtain ⟨h2, h2H, -, h2d⟩ := (jsGraded 𝔪 H_N b).1 hb k hk _ hy
    have e : (u * v) • TensorProduct.lift μ (m ⊗ₜ n) =
        μ h1 h2 + (μ (u • m - h1) (v • n) + μ h1 (v • n - h2)) := by
      simp; module
    exact e ▸ AddSubgroup.add_mem_sup (hμ h1 h1H h2 h2H)
      (add_mem (Nat.add_right_comm j 1 k ▸ jsMul 𝔪 μ h1d hy) (jsMul 𝔪 μ h1m h2d :))
  obtain ⟨h, hh, t, ht, rfl⟩ := AddSubgroup.mem_sup.1 this
  exact ⟨h, hh, by simpa using sub_mem hz (jsMono (M := P) 𝔪 (j + k).le_succ ht),
    by simpa using ht⟩

theorem jsJo (h : ∀ a b : ℕ, SeparatesJets 𝔪 H_M a → SeparatesJets 𝔪 H_N b →
      SeparatesJets 𝔪 H_P (a + b))
    (hM : SeparatesJets 𝔪 H_M 0) (hN : SeparatesJets 𝔪 H_N 0) :
    jetOrder 𝔪 H_M + jetOrder 𝔪 H_N ≤ jetOrder 𝔪 H_P := by
  rw [jetOrder, jetOrder, sSup_eq_iSup, sSup_eq_iSup]
  apply ENat.biSup_add_biSup_le
  · exact ⟨_, 0, rfl, hM⟩
  · exact ⟨_, 0, rfl, hN⟩
  rintro _ ⟨a, rfl, ha⟩ _ ⟨b, rfl, hb⟩
  exact le_sSup ⟨_, by simp, h a b ha hb⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_00610.main := by
  refine ⟨fun _ _ _ _ _ => jsGraded, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ M _ _ N _ _ 𝔪 H_M H_N
    have h := jsSep 𝔪 (TensorProduct.mk R M N) H_M H_N (tensorImg H_M H_N)
      (fun z => ⟨z, by rw [TensorProduct.lift_mk]; rfl⟩)
      fun h₁ a h₂ b => AddSubgroup.subset_closure ⟨h₁, a, h₂, b, rfl⟩
    exact ⟨h, jsJo 𝔪 _ _ _ h⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ 𝔪 μ _ _ _ hs hμ
    have h := jsSep 𝔪 μ _ _ _ hs hμ
    exact ⟨h, jsJo 𝔪 _ _ _ h⟩
  · intro R _ _ _ _ 𝔪 S _ _ hSS hH m n
    rw [← hSS m n]
    intro Hm Hn Hmn
    exact jsJo 𝔪 _ _ _ (jsSep 𝔪 ((TensorProduct.mk R _ _).compr₂ (Submodule.mulMap' (S m) (S n)))
      Hm Hn Hmn (by rw [TensorProduct.lift_mk_compr₂]; exact Submodule.mulMap'_surjective _ _)
      fun x hx y hy => hH m n _ hx _ hy)
  · intro f hf hb L
    have hu : Subadditive fun n => -(f n : ℝ) := fun a b => by
      linarith [show (f a : ℝ) + f b ≤ f (a + b) by exact_mod_cast hf a b]
    have hle : ∀ k : ℕ, 1 ≤ k → (f k : ℝ) / k ≤ L := fun k hk => le_ciSup hb ⟨k, hk⟩
    have hbb : BddBelow (Set.range fun n => -(f n : ℝ) / n) := ⟨min (-L) 0, by
      rintro _ ⟨_ | n, rfl⟩
      · simp
      · have := hle (n + 1) (by omega)
        simp only [neg_div]
        linarith [min_le_left (-L) 0]⟩
    have ht := (hu.tendsto_lim hbb).neg
    simp only [neg_div, neg_neg] at ht
    have : Nonempty {k : ℕ // 1 ≤ k} := ⟨⟨1, le_rfl⟩⟩
    have e : -hu.lim = L := le_antisymm (le_of_tendsto ht (Filter.eventually_atTop.2 ⟨1, hle⟩))
      (ciSup_le fun k => le_neg.2 ((hu.lim_le_div hbb (by have := k.2; omega)).trans_eq
        (neg_div _ _)))
    exact ⟨e ▸ ht, by simpa using hle 1 le_rfl⟩
  · open Polynomial in
    intro 𝔪 H
    have iff : ∀ m s, SeparatesJets 𝔪 (H m) s ↔ s ≤ m := by
      intro m s
      simp only [SeparatesJets, 𝔪, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton]
      constructor
      · intro h
        by_contra hc
        obtain ⟨q, hq : q.natDegree ≤ m, hd⟩ := h (X ^ (m + 1))
        have := X_pow_dvd_iff.1 hd (m + 1) (by omega)
        simp [coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < m + 1)] at this
      · intro h p
        refine ⟨p % X ^ (s + 1), ?_, _,
          sub_eq_iff_eq_add'.2 (EuclideanDomain.mod_add_div _ _).symm⟩
        have := natDegree_mod_lt p (q := X ^ (s + 1)) (by simp)
        simp at this
        change _ ≤ m
        omega
    have jv : ∀ m, jetOrder 𝔪 (H m) = m := fun m => IsGreatest.csSup_eq
      ⟨⟨m, rfl, (iff m m).2 le_rfl⟩, by rintro _ ⟨n, rfl, hn⟩; exact_mod_cast (iff m n).1 hn⟩
    exact fun m n => ⟨(iff m 0).2 m.zero_le, jv m, by simp [jv]⟩

end
