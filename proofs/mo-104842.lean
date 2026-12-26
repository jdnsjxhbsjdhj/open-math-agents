import OMAStatements.S_mo_104842

namespace OMA.S_mo_104842

variable {K : Type} [Field K] [MulSemiringAction Z K]

lemma mem_supp {S : Set ℤ} {x : Laurent K} :
    x ∈ supp K S ↔ ∀ n : ℤ, n ∉ S → x.coeff (Multiplicative.ofAdd n) = 0 := Iff.rfl

lemma single_mem {S : Set ℤ} {n : ℤ} (hn : n ∈ S) (a : K) :
    (SkewMonoidAlgebra.single (Multiplicative.ofAdd n) a : Laurent K) ∈ supp K S := by
  intro m hm
  rw [SkewMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
  intro h
  exact hm (Multiplicative.ofAdd.injective h ▸ hn)

/-- Induction on elements with support in S. -/
lemma supp_induction {S : Set ℤ} {p : Laurent K → Prop} (h0 : p 0)
    (hadd : ∀ x y, p x → p y → p (x + y))
    (hs : ∀ n ∈ S, ∀ a : K, p (SkewMonoidAlgebra.single (Multiplicative.ofAdd n) a))
    {x : Laurent K} (hx : x ∈ supp K S) : p x := by
  have e : x = ∑ g ∈ x.support, SkewMonoidAlgebra.single g (x.coeff g) := by
    conv_lhs => rw [← SkewMonoidAlgebra.sum_single x]
    rfl
  rw [e]
  refine Finset.sum_induction _ p hadd h0 fun g hg => ?_
  have hg' : x.coeff g ≠ 0 := SkewMonoidAlgebra.mem_support_iff.1 hg
  have : Multiplicative.toAdd g ∈ S := by
    by_contra hcon
    exact hg' (hx (Multiplicative.toAdd g) hcon)
  exact hs _ this _

lemma mul_mem {S T U : Set ℤ} (h : ∀ i ∈ S, ∀ j ∈ T, i + j ∈ U) {x y : Laurent K}
    (hx : x ∈ supp K S) (hy : y ∈ supp K T) : x * y ∈ supp K U := by
  refine supp_induction (p := fun x => x * y ∈ supp K U) ?_ ?_ ?_ hx
  · simp
  · intro a b ha hb; rw [add_mul]; exact add_mem ha hb
  · intro i hi a
    refine supp_induction
      (p := fun y => SkewMonoidAlgebra.single (Multiplicative.ofAdd i) a * y ∈ supp K U)
      ?_ ?_ ?_ hy
    · simp
    · intro c d hc hd; rw [mul_add]; exact add_mem hc hd
    · intro j hj b
      rw [SkewMonoidAlgebra.single_mul_single, ← ofAdd_add]
      exact single_mem (h i hi j hj) _

lemma tau_mem {S : Set ℤ} {n : ℤ} (hn : n ∈ S) : tau K n ∈ supp K S := single_mem hn 1

lemma tau_mul (m n : ℤ) : tau K m * tau K n = tau K (m + n) := by
  unfold tau
  rw [SkewMonoidAlgebra.single_mul_single, ← ofAdd_add]
  simp

lemma tau_zero : tau K 0 = 1 := rfl

lemma supp_mono {S T : Set ℤ} (h : S ⊆ T) : supp K S ≤ supp K T :=
  fun _ hx n hn => hx n fun hS => hn (h hS)

lemma supp_inter (S T : Set ℤ) : supp K S ⊓ supp K T = supp K (S ∩ T) := by
  ext x
  constructor
  · rintro ⟨h1, h2⟩ n hn
    by_cases h : n ∈ S
    · exact h2 n fun hT => hn ⟨h, hT⟩
    · exact h1 n h
  · intro h
    exact ⟨supp_mono Set.inter_subset_left h, supp_mono Set.inter_subset_right h⟩

lemma supp_split {S T : Set ℤ} {x : Laurent K} (hx : x ∈ supp K (S ∪ T)) :
    ∃ y ∈ supp K S, ∃ z ∈ supp K T, x = y + z := by
  refine supp_induction (p := fun x => ∃ y ∈ supp K S, ∃ z ∈ supp K T, x = y + z) ?_ ?_ ?_ hx
  · exact ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
  · rintro a b ⟨y, hy, z, hz, rfl⟩ ⟨y', hy', z', hz', rfl⟩
    exact ⟨y + y', add_mem hy hy', z + z', add_mem hz hz', by abel⟩
  · rintro n (hn | hn) a
    · exact ⟨_, single_mem hn a, 0, zero_mem _, by simp⟩
    · exact ⟨0, zero_mem _, _, single_mem hn a, by simp⟩

lemma supp_sup (S T : Set ℤ) : supp K S ⊔ supp K T = supp K (S ∪ T) := by
  apply le_antisymm
  · exact sup_le (supp_mono Set.subset_union_left) (supp_mono Set.subset_union_right)
  · intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := supp_split hx
    exact Submodule.add_mem_sup hy hz

/-- Coefficients at a finite set of degrees. -/
noncomputable def coeffs (F : Finset ℤ) : Laurent K →ₗ[K] (F → K) where
  toFun x n := x.coeff (Multiplicative.ofAdd (n : ℤ))
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp

lemma coeffs_surj (F : Finset ℤ) (v : F → K) :
    ∃ x ∈ supp K (F : Set ℤ), coeffs F x = v := by
  classical
  refine ⟨∑ n : F, SkewMonoidAlgebra.single (Multiplicative.ofAdd (n : ℤ)) (v n),
    Submodule.sum_mem _ fun n _ => single_mem n.2 _, ?_⟩
  rw [map_sum]
  ext m
  rw [Finset.sum_apply, Finset.sum_eq_single m]
  · simp [coeffs]
  · intro b _ hb
    have : (b : ℤ) ≠ m := fun h => hb (Subtype.ext h)
    simp [coeffs, this]
  · simp

lemma finrank_supp (F : Finset ℤ) :
    Module.finrank K (supp K (F : Set ℤ)) = F.card ∧ Module.Finite K (supp K (F : Set ℤ)) := by
  have hb : Function.Bijective ((coeffs F).comp (supp K (F : Set ℤ)).subtype) := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨x, hx⟩ h
      apply Subtype.ext
      apply SkewMonoidAlgebra.ext
      intro g
      by_cases hg : Multiplicative.toAdd g ∈ F
      · exact congrFun h ⟨_, hg⟩
      · exact hx (Multiplicative.toAdd g) (by simpa using hg)
    · intro v
      obtain ⟨x, hx, h⟩ := coeffs_surj F v
      exact ⟨⟨x, hx⟩, h⟩
  let e := LinearEquiv.ofBijective _ hb
  exact ⟨by rw [e.finrank_eq]; simp, Module.Finite.equiv e.symm⟩

lemma finrank_quot (F : Finset ℤ) (S : Set ℤ) (hS : S = (F : Set ℤ)ᶜ) :
    Module.finrank K (Laurent K ⧸ supp K S) = F.card ∧
      Module.Finite K (Laurent K ⧸ supp K S) := by
  have hk : LinearMap.ker (coeffs (K := K) F) = supp K S := by
    ext x
    rw [LinearMap.mem_ker, mem_supp]
    constructor
    · intro h n hn
      have : n ∈ F := by simpa [hS] using hn
      exact congrFun h ⟨n, this⟩
    · intro h
      ext n
      exact h n (by simp [hS])
  have hs : LinearMap.range (coeffs (K := K) F) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro v
    obtain ⟨x, _, h⟩ := coeffs_surj F v
    exact ⟨x, h⟩
  let e := (Submodule.quotEquivOfEq _ _ hk.symm).trans
    ((coeffs (K := K) F).quotKerEquivOfSurjective (LinearMap.range_eq_top.1 hs))
  exact ⟨by rw [e.finrank_eq]; simp, Module.Finite.equiv e.symm⟩

lemma H0_eq (n : ℤ) : H0 K n = supp K ((Finset.Icc 0 n : Finset ℤ) : Set ℤ) := by
  unfold H0 M0 Minf
  rw [supp_inter]
  congr 1
  ext i; simp

lemma rank_H0 (n : ℤ) :
    Module.finrank K (H0 K n) = (n + 1).toNat ∧ Module.Finite K (H0 K n) := by
  rw [H0_eq]
  have := finrank_supp (K := K) (Finset.Icc 0 n)
  simpa using this

lemma rank_H1 (n : ℤ) :
    Module.finrank K (H1 K n) = (-n - 1).toNat ∧ Module.Finite K (H1 K n) := by
  have h : M0 K ⊔ Minf K n = supp K ({i | 0 ≤ i} ∪ {i | i ≤ n}) := supp_sup _ _
  unfold H1
  rw [h]
  have := finrank_quot (K := K) (Finset.Ioo n 0) ({i | 0 ≤ i} ∪ {i | i ≤ n}) (by
    ext i; simp; omega)
  have e : (0 - n - 1).toNat = (-n - 1).toNat := by congr 1; ring
  simpa [e] using this

lemma const_mul_tau (b : K) (n : ℤ) :
    const b * tau K n = SkewMonoidAlgebra.single (Multiplicative.ofAdd n) b := by
  unfold const tau
  rw [SkewMonoidAlgebra.single_mul_single]
  simp

lemma shift {S T : Set ℤ} (n : ℤ) (h : ∀ i, i ∈ S ↔ i + n ∈ T) (x : Laurent K) :
    x ∈ supp K T ↔ ∃ y ∈ supp K S, x = y * tau K n := by
  constructor
  · intro hx
    refine ⟨x * tau K (-n), ?_, ?_⟩
    · refine mul_mem (T := {-n}) ?_ hx (tau_mem rfl)
      rintro i hi j rfl
      rw [h]; simpa using hi
    · rw [mul_assoc, tau_mul]; simp [tau_zero]
  · rintro ⟨y, hy, rfl⟩
    refine mul_mem (T := {n}) ?_ hy (tau_mem rfl)
    rintro i hi j rfl
    exact (h i).1 hi

end OMA.S_mo_104842

open OMA.S_mo_104842 in
theorem OMA.solution : type_of% @OMA.S_mo_104842.main := by
  intro K _ _
  refine ⟨⟨?_, tau_mul, tau_zero, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨rank_H0, rank_H1, ?_⟩,
    ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro a
    rw [const_mul_tau]
    unfold const tau
    rw [SkewMonoidAlgebra.single_mul_single]
    simp
  · intro n x
    exact shift n (fun i => by simp) x
  · rw [← tau_zero]; exact tau_mem (by simp)
  · intro x hx y hy
    exact mul_mem (fun i hi j hj => by simp at *; omega) hx hy
  · rw [← tau_zero]; exact tau_mem (by simp)
  · intro x hx y hy
    exact mul_mem (fun i hi j hj => by simp at *; omega) hx hy
  · intro n
    rw [(rank_H0 n).1, (rank_H1 n).1]
    omega
  · intro m n x hx y hy
    rw [H0_eq] at *
    exact mul_mem (fun i hi j hj => by simp at *; omega) hx hy
  · intro x
    constructor
    · intro hx
      rw [H0_eq] at hx
      have hx' : x ∈ supp K ({0} ∪ {1}) := supp_mono (by intro i hi; simp at *; omega) hx
      refine supp_induction (p := fun x => ∃ a b : K, x = const a + const b * tau K 1)
        ?_ ?_ ?_ hx'
      · exact ⟨0, 0, by simp [const]⟩
      · rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
        refine ⟨a + c, b + d, ?_⟩
        simp only [const, SkewMonoidAlgebra.single_add, add_mul]
        abel
      · rintro n (hn | hn) a
        · obtain rfl : n = 0 := hn
          exact ⟨a, 0, by simp [const]⟩
        · obtain rfl : n = 1 := hn
          exact ⟨0, a, by rw [const_mul_tau]; simp [const]⟩
    · rintro ⟨a, b, rfl⟩
      rw [H0_eq, const_mul_tau]
      exact add_mem (single_mem (n := 0) (by simp) a) (single_mem (by simp) b)
  · intro n hn x
    constructor
    · intro hx
      rw [H0_eq] at hx
      have hx' : x ∈ supp K ((Finset.Icc 0 n : Finset ℤ) ∪ (Finset.Icc 1 (n + 1) : Finset ℤ)) :=
        supp_mono (by intro i hi; simp at *; omega) hx
      obtain ⟨y, hy, z, hz, rfl⟩ := supp_split hx'
      obtain ⟨g, hg, rfl⟩ := (shift (S := ((Finset.Icc 0 n : Finset ℤ) : Set ℤ)) 1
        (fun i => by simp) z).1 hz
      exact ⟨y, by rw [H0_eq]; exact hy, g, by rw [H0_eq]; exact hg, rfl⟩
    · rintro ⟨f, hf, g, hg, rfl⟩
      rw [H0_eq] at *
      refine add_mem (supp_mono (by intro i hi; simp at *; omega) hf) ?_
      exact mul_mem (T := {1}) (fun i hi j hj => by simp at *; omega) hg (tau_mem rfl)
  · intro x
    constructor
    · intro hx
      refine supp_induction (p := fun x => ∃ n : ℕ, x ∈ H0 K n) ?_ ?_ ?_ hx
      · exact ⟨0, zero_mem _⟩
      · rintro a b ⟨n, ha⟩ ⟨m, hb⟩
        rw [H0_eq] at ha hb
        refine ⟨max n m, ?_⟩
        rw [H0_eq]
        exact add_mem (supp_mono (by intro i hi; simp at *; omega) ha)
          (supp_mono (by intro i hi; simp at *; omega) hb)
      · intro n hn a
        refine ⟨n.toNat, ?_⟩
        rw [H0_eq]
        exact single_mem (by simp at *; omega) a
    · rintro ⟨n, hx⟩
      exact hx.1
  · intro x
    constructor
    · intro hx
      refine supp_induction (p := fun x => ∃ n : ℕ, ∃ y ∈ H0 K n, x = y * tau K (-n))
        ?_ ?_ ?_ hx
      · exact ⟨0, 0, zero_mem _, by simp⟩
      · rintro a b ⟨n, y, hy, rfl⟩ ⟨m, z, hz, rfl⟩
        rw [H0_eq] at hy hz
        refine ⟨n + m, y * tau K m + z * tau K n, ?_, ?_⟩
        · rw [H0_eq]
          refine add_mem ?_ ?_
          · exact mul_mem (T := {(m : ℤ)}) (fun i hi j hj => by simp at *; omega) hy (tau_mem rfl)
          · exact mul_mem (T := {(n : ℤ)}) (fun i hi j hj => by simp at *; omega) hz (tau_mem rfl)
        · rw [add_mul, mul_assoc, mul_assoc, tau_mul, tau_mul]
          congr 3 <;> push_cast <;> ring
      · intro n hn a
        refine ⟨(-n).toNat, SkewMonoidAlgebra.single (Multiplicative.ofAdd 0) a, ?_, ?_⟩
        · rw [H0_eq]
          exact single_mem (by simp) a
        · have : (-((-n).toNat : ℤ)) = n := by simp at hn; omega
          rw [this]
          exact (const_mul_tau a n).symm
    · rintro ⟨n, y, hy, rfl⟩
      rw [H0_eq] at hy
      exact mul_mem (T := {-(n : ℤ)}) (fun i hi j hj => by simp at *; omega) hy (tau_mem rfl)
