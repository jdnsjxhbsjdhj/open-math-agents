import OMAStatements.S_mo_344770

open OMA.S_mo_344770

namespace OMA.P344770

abbrev G := ℚ × ℚ × ℚ

variable {k : Type} [Field k]

/-- elements supported on a submonoid -/
noncomputable def sub (k : Type) [Field k] (S : AddSubmonoid G) : Subring (C k) where
  carrier := {x | ∀ m, x.coeff m ≠ 0 → m ∈ S}
  zero_mem' := by intro m h; simp at h
  one_mem' := by
    intro m h
    have h2 : m ∈ (1 : C k).coeff.support := Finsupp.mem_support_iff.2 h
    have := AddMonoidAlgebra.support_coeff_one_subset h2
    rw [Finset.mem_zero] at this
    rw [this]; exact S.zero_mem
  add_mem' := by
    intro x z hx hz m h
    by_cases h1 : x.coeff m = 0
    · by_cases h2 : z.coeff m = 0
      · exact absurd (by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h1, h2, add_zero]) h
      · exact hz m h2
    · exact hx m h1
  neg_mem' := by
    intro x hx m h
    refine hx m fun h0 => h ?_
    rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, h0, neg_zero]
  mul_mem' := by
    classical
    intro x z hx hz m h
    have h2 : m ∈ (x * z).coeff.support := Finsupp.mem_support_iff.2 h
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset x z h2)
    exact S.add_mem (hx a (Finsupp.mem_support_iff.1 ha)) (hz b (Finsupp.mem_support_iff.1 hb))

theorem mem_sub {S : AddSubmonoid G} {x : C k} : x ∈ sub k S ↔ ∀ m, x.coeff m ≠ 0 → m ∈ S := Iff.rfl

theorem single_mem {S : AddSubmonoid G} {m : G} (hm : m ∈ S) (r : k) :
    (AddMonoidAlgebra.single m r : C k) ∈ sub k S := by
  classical
  intro n hn
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hn
  by_cases h : m = n
  · rwa [← h]
  · rw [if_neg h] at hn; exact absurd rfl hn

theorem sub_mono {S T : AddSubmonoid G} (h : S ≤ T) : sub k S ≤ sub k T := fun _ hx m hm => h (hx m hm)

theorem expand (x : C k) : x = ∑ m ∈ x.coeff.support, AddMonoidAlgebra.single m (x.coeff m) := by
  apply AddMonoidAlgebra.coeff_injective
  rw [AddMonoidAlgebra.coeff_sum]
  simp_rw [AddMonoidAlgebra.coeff_single]
  exact (Finsupp.sum_single x.coeff).symm

theorem mem_of_singles {S : AddSubmonoid G} (R : Subring (C k))
    (h : ∀ m ∈ S, ∀ r : k, (AddMonoidAlgebra.single m r : C k) ∈ R) : sub k S ≤ R := by
  intro x hx
  rw [expand x]
  exact R.sum_mem fun m hm => h m (hx m (Finsupp.mem_support_iff.1 hm)) _

theorem ringOn_eq (S : AddSubmonoid G) : ringOn k (S : Set G) = sub k S := by
  apply le_antisymm
  · refine Subring.closure_le.2 ?_
    rintro x ⟨m, hm, r, rfl⟩
    exact single_mem hm r
  · exact mem_of_singles _ fun m hm r => Subring.subset_closure ⟨m, hm, r, rfl⟩

theorem single_mul (m n : G) (r s : k) : (AddMonoidAlgebra.single m r : C k) * AddMonoidAlgebra.single n s =
    AddMonoidAlgebra.single (m + n) (r * s) := AddMonoidAlgebra.single_mul_single ..

theorem mon_pow (a b c : ℚ) (n : ℕ) : mon k a b c ^ n = AddMonoidAlgebra.single (n • (a, b, c)) 1 := by
  unfold mon
  rw [AddMonoidAlgebra.single_pow, one_pow]

theorem smul_mk (n : ℕ) (a b c : ℚ) : n • ((a, b, c) : G) = (n * a, n * b, n * c) := by
  simp [nsmul_eq_mul]

theorem adjoin_eq {S S' : AddSubmonoid G} (h1 : S ≤ S') (h2 : ((0, -1, 0) : G) ∈ S')
    (h3 : ∀ m ∈ S', ∃ n : ℕ, m + n • ((0, 1, 0) : G) ∈ S) : adjoin (sub k S) (gInv k) = sub k S' := by
  apply le_antisymm
  · refine Subring.closure_le.2 (Set.union_subset (sub_mono h1) ?_)
    rintro _ rfl
    exact single_mem h2 1
  · refine mem_of_singles _ fun m hm r => ?_
    obtain ⟨n, hn⟩ := h3 m hm
    have : (AddMonoidAlgebra.single m r : C k) =
        AddMonoidAlgebra.single (m + n • ((0, 1, 0) : G)) r * gInv k ^ n := by
      rw [show gInv k ^ n = _ from mon_pow 0 (-1) 0 n, single_mul, mul_one, add_assoc, ← smul_add]
      have h0 : ((0, 1, 0) : G) + (0, -1, 0) = 0 := by
        rw [Prod.mk_add_mk, Prod.mk_add_mk]; norm_num
      rw [h0, smul_zero, add_zero]
    have h5 : gInv k ∈ adjoin (sub k S) (gInv k) := Subring.subset_closure (Or.inr (Set.mem_singleton _))
    have h6 : (AddMonoidAlgebra.single (m + n • ((0, 1, 0) : G)) r : C k) ∈ adjoin (sub k S) (gInv k) :=
      Subring.subset_closure (Or.inl (single_mem hn r))
    rw [this]
    exact (adjoin (sub k S) (gInv k)).mul_mem h6 ((adjoin (sub k S) (gInv k)).pow_mem h5 n)

theorem pi_mul_coeff (n : ℕ) (x : C k) (m : G) :
    (ϖ k ^ n * x).coeff (n • ((1, 0, 0) : G) + m) = x.coeff m := by
  rw [show ϖ k ^ n = _ from mon_pow 1 0 0 n, AddMonoidAlgebra.coeff_single_mul_apply,
    neg_add_cancel_left, one_mul]

theorem pi_mul_mem {S : AddSubmonoid G} (n : ℕ) (x : C k) :
    ϖ k ^ n * x ∈ sub k S ↔ ∀ m, x.coeff m ≠ 0 → n • ((1, 0, 0) : G) + m ∈ S := by
  constructor
  · intro h m hm
    exact h _ (by rwa [pi_mul_coeff])
  · intro h m hm
    have e : m = n • ((1, 0, 0) : G) + (m - n • ((1, 0, 0) : G)) := by abel
    rw [e] at hm ⊢
    rw [pi_mul_coeff] at hm
    exact h _ hm

theorem tate {S T : AddSubmonoid G} (h1 : S ≤ T) (h2 : ((1, 0, 0) : G) ∈ S) (h3 : ((-1, 0, 0) : G) ∈ T)
    (h4 : ∀ m ∈ T, ∃ n : ℕ, n • ((1, 0, 0) : G) + m ∈ S) (h5 : ∀ m ∈ S, 0 ≤ m.1) :
    IsTate (sub k T) (sub k S) (ϖ k) where
  le := sub_mono h1
  mem := single_mem h2 1
  unit := by
    refine ⟨mon k (-1) 0 0, single_mem h3 1, ?_⟩
    unfold ϖ mon
    rw [single_mul, mul_one, AddMonoidAlgebra.one_def]
    congr 1
    simp
  localized := by
    intro x hx
    choose! f hf using h4
    refine ⟨x.coeff.support.sup f, (pi_mul_mem _ _).2 fun m hm => ?_⟩
    have hle : f m ≤ x.coeff.support.sup f := Finset.le_sup (Finsupp.mem_support_iff.2 hm)
    have e : (x.coeff.support.sup f) • ((1, 0, 0) : G) + m =
        (x.coeff.support.sup f - f m) • ((1, 0, 0) : G) + (f m • ((1, 0, 0) : G) + m) := by
      rw [← add_assoc, ← add_smul, Nat.sub_add_cancel hle]
    rw [e]
    exact S.add_mem (S.nsmul_mem h2 _) (hf m (hx m hm))
  separated := by
    intro x hx
    by_contra hne
    have : ∃ m, x.coeff m ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (AddMonoidAlgebra.coeff_injective (Finsupp.ext hall))
    obtain ⟨m, hm⟩ := this
    obtain ⟨n, hn⟩ := exists_nat_gt m.1
    obtain ⟨z, hz, rfl⟩ := hx n
    have e : m = n • ((1, 0, 0) : G) + (m - n • ((1, 0, 0) : G)) := by abel
    rw [e, pi_mul_coeff] at hm
    have := h5 _ (hz _ hm)
    simp at this
    linarith

section Frob
variable (p : ℕ) [Fact p.Prime] [CharP k p]

instance : CharP (C k) p := charP_of_injective_algebraMap (algebraMap k (C k)).injective p

theorem smul_inj (m n : G) : p • m = p • n ↔ m = n := by
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  constructor
  · intro h
    have h' : (p : ℚ) • m = (p : ℚ) • n := by rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, h]
    exact smul_right_injective _ hp h'
  · rintro rfl; rfl

theorem frob_coeff (x : C k) (m : G) : (x ^ p).coeff (p • m) = x.coeff m ^ p := by
  classical
  have key : ∀ s : Finset G, ∀ f : G → k,
      ((∑ n ∈ s, (AddMonoidAlgebra.single n (f n) : C k)) ^ p).coeff (p • m) =
        (∑ n ∈ s, (AddMonoidAlgebra.single n (f n) : C k)).coeff m ^ p := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [(Fact.out : p.Prime).ne_zero]
    | insert n s hn ih =>
      rw [Finset.sum_insert hn, add_pow_char, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, Finsupp.add_apply, add_pow_char, ih, AddMonoidAlgebra.single_pow,
        AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
      congr 1
      by_cases h : n = m
      · rw [if_pos h, if_pos (by rw [h])]
      · rw [if_neg h, if_neg (fun h' => h ((smul_inj p n m).1 h')), zero_pow (Fact.out : p.Prime).ne_zero]
  rw [expand x]
  exact key _ _

theorem frob_iter (x : C k) (m : G) (e : ℕ) : (x ^ p ^ e).coeff (p ^ e • m) = x.coeff m ^ p ^ e := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ, pow_mul, pow_mul, mul_comm (p ^ e) p, mul_smul, frob_coeff, ih]

theorem pb_eq {S T U : AddSubmonoid G} (h1 : T ≤ U) (h2 : ∀ m ∈ T, ((1, 0, 0) : G) + m ∈ S)
    (h3 : ∀ m ∈ U, (∃ n : ℕ, ∀ e : ℕ, n • ((1, 0, 0) : G) + p ^ e • m ∈ S) → m ∈ T) :
    powerBounded (sub k U) (sub k S) (ϖ k) = sub k T := by
  ext x
  constructor
  · rintro ⟨hx, n, hn⟩ m hm
    refine h3 m (hx m hm) ⟨n, fun e => ?_⟩
    refine (pi_mul_mem n _).1 (hn (p ^ e)) _ ?_
    rw [frob_iter]
    exact pow_ne_zero _ hm
  · intro hx
    refine ⟨sub_mono h1 hx, 1, fun m => (pi_mul_mem _ _).2 fun q hq => ?_⟩
    rw [one_smul]
    exact h2 q ((sub k T).pow_mem hx m q hq)

theorem perfect [PerfectRing k p] {U : AddSubmonoid G} (hU : ∀ m : G, p • m ∈ U ↔ m ∈ U) :
    ∀ x ∈ sub k U, ∃! z, z ∈ sub k U ∧ z ^ p = x := by
  have hp0 := (Fact.out : p.Prime).ne_zero
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp0
  intro x hx
  have hr : ∀ m : G, p • ((p : ℚ)⁻¹ • m) = m := by
    intro m
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ hpq, one_smul]
  have hs : ∀ s : Finset G, (∀ m ∈ s, m ∈ U) → ∀ f : G → k, ∃ z, z ∈ sub k U ∧
      z ^ p = ∑ n ∈ s, (AddMonoidAlgebra.single n (f n) : C k) := by
    classical
    intro s hs f
    induction s using Finset.induction_on with
    | empty => exact ⟨0, Subring.zero_mem _, by simp [hp0]⟩
    | insert n s hn ih =>
      obtain ⟨z, hz, hz'⟩ := ih fun m hm => hs m (Finset.mem_insert_of_mem hm)
      obtain ⟨r, hr'⟩ := (PerfectRing.bijective_frobenius (R := k) (p := p)).2 (f n)
      refine ⟨AddMonoidAlgebra.single ((p : ℚ)⁻¹ • n) r + z, Subring.add_mem _ (single_mem ?_ r) hz, ?_⟩
      · rw [← hU, hr]; exact hs n (Finset.mem_insert_self _ _)
      · rw [add_pow_char, hz', Finset.sum_insert hn, AddMonoidAlgebra.single_pow, hr]
        have hr2 : r ^ p = f n := hr'
        rw [hr2]
  obtain ⟨z, hz, hz'⟩ := hs x.coeff.support (fun m hm => hx m (Finsupp.mem_support_iff.1 hm)) x.coeff
  rw [← expand x] at hz'
  refine ⟨z, ⟨hz, hz'⟩, ?_⟩
  rintro w ⟨-, hw⟩
  apply AddMonoidAlgebra.coeff_injective
  ext m
  have : w.coeff m ^ p = z.coeff m ^ p := by rw [← frob_coeff, ← frob_coeff, hw, hz']
  exact frobenius_inj k p this

end Frob

/-- the powers of an integral element lie in a finitely generated module -/
theorem span_pow {R : Subring (C k)} {x : C k} (hx : IsIntegral R x) (U : Subring (C k)) (hR : R ≤ U) (hU : x ∈ U) :
    ∃ t : Finset (C k), (∀ z ∈ t, z ∈ U) ∧ ∀ W : AddSubgroup (C k),
      (∀ r ∈ R, ∀ z ∈ t, r * z ∈ W) → ∀ m : ℕ, x ^ m ∈ W := by
  obtain ⟨t, ht⟩ := hx.fg_adjoin_singleton
  refine ⟨t, fun z hz => ?_, fun W hW m => ?_⟩
  · have h1 : z ∈ Submodule.span R (t : Set (C k)) := Submodule.subset_span hz
    rw [ht] at h1
    have h2 : z ∈ Algebra.adjoin R ({x} : Set (C k)) := h1
    refine Algebra.adjoin_induction (p := fun z _ => z ∈ U) ?_ ?_ ?_ ?_ h2
    · rintro _ rfl; exact hU
    · intro r; exact hR r.2
    · intro a b _ _ ha hb; exact U.add_mem ha hb
    · intro a b _ _ ha hb; exact U.mul_mem ha hb
  · have h2 : x ^ m ∈ Algebra.adjoin R ({x} : Set (C k)) :=
      (Algebra.adjoin R ({x} : Set (C k))).pow_mem (Algebra.subset_adjoin (Set.mem_singleton x)) m
    have h1 : x ^ m ∈ Submodule.span R (t : Set (C k)) := by rw [ht]; exact h2
    have key : ∀ z ∈ Submodule.span R (t : Set (C k)), ∀ r ∈ R, r * z ∈ W := by
      intro z hz
      refine Submodule.span_induction (p := fun z _ => ∀ r ∈ R, r * z ∈ W) ?_ ?_ ?_ ?_ hz
      · intro z hz r hr; exact hW r hr z hz
      · intro r _; rw [mul_zero]; exact W.zero_mem
      · intro a b _ _ ha hb r hr; rw [mul_add]; exact W.add_mem (ha r hr) (hb r hr)
      · intro s a _ ha r hr
        have : r * (s • a) = (r * s.1) * a := by rw [mul_assoc]; rfl
        rw [this]
        exact ha _ (R.mul_mem hr s.2)
    have := key _ h1 1 R.one_mem
    rwa [one_mul] at this

theorem integral_pb {A' R : Subring (C k)} {q x : C k} (h : IsTate A' R q) (hx : x ∈ A') (hi : IsIntegral R x) :
    x ∈ powerBounded A' R q := by
  obtain ⟨t, ht, hW⟩ := span_pow hi A' h.le hx
  choose! f hf using h.localized
  refine ⟨hx, t.sup f, fun m => ?_⟩
  let W : AddSubgroup (C k) := R.toAddSubgroup.comap (AddMonoidHom.mulLeft (q ^ t.sup f))
  refine hW W ?_ m
  intro r hr z hz
  show q ^ t.sup f * (r * z) ∈ R
  have : q ^ t.sup f * (r * z) = q ^ (t.sup f - f z) * r * (q ^ f z * z) := by
    rw [← Nat.sub_add_cancel (Finset.le_sup hz : f z ≤ t.sup f), pow_add, Nat.add_sub_cancel]
    ring
  rw [this]
  exact R.mul_mem (R.mul_mem (R.pow_mem h.mem _) hr) (hf z (ht z hz))

/-! ### the monoids -/

def SA : AddSubmonoid G where
  carrier := {m | 0 ≤ m.2.1 ∧ 0 ≤ m.2.2}
  zero_mem' := ⟨le_refl _, le_refl _⟩
  add_mem' := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨add_nonneg h1 h3, add_nonneg h2 h4⟩

theorem cs {a s c a' s' c' : ℚ} (ha : 0 ≤ a) (hs : 0 ≤ s) (ha' : 0 ≤ a') (hs' : 0 ≤ s')
    (h : c ^ 2 ≤ a * s) (h' : c' ^ 2 ≤ a' * s') : (c + c') ^ 2 ≤ (a + a') * (s + s') := by
  have h1 : (2 * (c * c')) ^ 2 ≤ (a * s' + a' * s) ^ 2 := by
    have := mul_le_mul h h' (sq_nonneg _) (mul_nonneg ha hs)
    nlinarith [sq_nonneg (a * s' - a' * s)]
  have h2 := abs_le_of_sq_le_sq h1 (by positivity)
  nlinarith [(abs_le.1 h2).2]

def SA0 : AddSubmonoid G where
  carrier := {m | 0 ≤ m.1 ∧ 0 ≤ m.2.1 ∧ 0 ≤ m.2.2 ∧ m.2.2 ^ 2 ≤ m.1 * (m.2.1 + m.2.2)}
  zero_mem' := by simp
  add_mem' := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ ⟨h1, h2, h3, h4⟩ ⟨h1', h2', h3', h4'⟩
    refine ⟨add_nonneg h1 h1', add_nonneg h2 h2', add_nonneg h3 h3', ?_⟩
    have := cs h1 (add_nonneg h2 h3) h1' (add_nonneg h2' h3') h4 h4'
    show (c + c') ^ 2 ≤ (a + a') * ((b + b') + (c + c'))
    calc _ ≤ _ := this
      _ = _ := by ring

def SB : AddSubmonoid G where
  carrier := {m | 0 ≤ m.2.2}
  zero_mem' := by show (0 : ℚ) ≤ 0; exact le_refl _
  add_mem' := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h1 h3
    change 0 ≤ c at h1
    change 0 ≤ c' at h3
    show 0 ≤ c + c'
    exact add_nonneg h1 h3

def SBo : AddSubmonoid G where
  carrier := {m | 0 ≤ m.1 ∧ 0 ≤ m.2.2}
  zero_mem' := ⟨le_refl _, le_refl _⟩
  add_mem' := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨add_nonneg h1 h3, add_nonneg h2 h4⟩

def SB0 : AddSubmonoid G where
  carrier := {m | 0 ≤ m.1 ∧ 0 ≤ m.2.2 ∧ (m.1 = 0 → m.2.2 = 0)}
  zero_mem' := ⟨le_refl _, le_refl _, fun _ => rfl⟩
  add_mem' := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ ⟨h1, h2, h5⟩ ⟨h3, h4, h6⟩
    refine ⟨add_nonneg h1 h3, add_nonneg h2 h4, fun h => ?_⟩
    simp only [Prod.mk_add_mk] at *
    rw [h5 (by linarith), h6 (by linarith), add_zero]

theorem A_eq : A k = sub k SA := ringOn_eq SA
theorem A0_eq : A₀ k = sub k SA0 := ringOn_eq SA0

theorem mem_SA {a b c : ℚ} : ((a, b, c) : G) ∈ SA ↔ 0 ≤ b ∧ 0 ≤ c := Iff.rfl
theorem mem_SA0 {a b c : ℚ} : ((a, b, c) : G) ∈ SA0 ↔ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ c ^ 2 ≤ a * (b + c) := Iff.rfl
theorem mem_SB {a b c : ℚ} : ((a, b, c) : G) ∈ SB ↔ 0 ≤ c := Iff.rfl
theorem mem_SBo {a b c : ℚ} : ((a, b, c) : G) ∈ SBo ↔ 0 ≤ a ∧ 0 ≤ c := Iff.rfl
theorem mem_SB0 {a b c : ℚ} : ((a, b, c) : G) ∈ SB0 ↔ 0 ≤ a ∧ 0 ≤ c ∧ (a = 0 → c = 0) := Iff.rfl

theorem B_eq : B k = sub k SB := by
  unfold B
  rw [A_eq]
  refine adjoin_eq (fun m h => h.2) (by rw [mem_SB]) ?_
  rintro ⟨a, b, c⟩ h
  obtain ⟨n, hn⟩ := exists_nat_ge (-b)
  refine ⟨n, ?_⟩
  rw [smul_mk, Prod.mk_add_mk, Prod.mk_add_mk, mem_SA]
  rw [mem_SB] at h
  exact ⟨by linarith, by linarith⟩

theorem SA0_zero {a b c : ℚ} (h : ((a, b, c) : G) ∈ SA0) (ha : a = 0) : c = 0 := by
  rw [mem_SA0, ha, zero_mul] at h
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h.2.2.2 (sq_nonneg c))

theorem B0_eq : B₀ k = sub k SB0 := by
  unfold B₀
  rw [A0_eq]
  refine adjoin_eq ?_ (by rw [mem_SB0]; simp) ?_
  · rintro ⟨a, b, c⟩ h
    exact ⟨h.1, h.2.2.1, SA0_zero h⟩
  rintro ⟨a, b, c⟩ h
  rw [mem_SB0] at h
  obtain ⟨ha, hc, h0⟩ := h
  rcases ha.eq_or_lt with ha' | ha'
  · obtain ⟨n, hn⟩ := exists_nat_ge (-b)
    refine ⟨n, ?_⟩
    rw [smul_mk, Prod.mk_add_mk, Prod.mk_add_mk, mem_SA0, h0 ha'.symm, ← ha']
    refine ⟨by simp, by linarith, by simp, by simp⟩
  · obtain ⟨n, hn⟩ := exists_nat_ge (|b| + c ^ 2 / a)
    refine ⟨n, ?_⟩
    have h1 : 0 ≤ c ^ 2 / a := by positivity
    have h2 := neg_abs_le b
    have h3 := abs_nonneg b
    rw [smul_mk, Prod.mk_add_mk, Prod.mk_add_mk, mem_SA0]
    refine ⟨by linarith, by linarith, by linarith, ?_⟩
    have h4 : c ^ 2 = a * (c ^ 2 / a) := by field_simp
    have h5 : a * (c ^ 2 / a) ≤ a * (b + n + c) := mul_le_mul_of_nonneg_left (by linarith) ha
    simp only [mul_zero, mul_one, add_zero]
    linarith

theorem tateA : IsTate (A k) (A₀ k) (ϖ k) := by
  rw [A_eq, A0_eq]
  refine tate (fun m h => ⟨h.2.1, h.2.2.1⟩) (by rw [mem_SA0]; norm_num) (by rw [mem_SA]; norm_num) ?_
    (fun m h => h.1)
  rintro ⟨a, b, c⟩ h
  rw [mem_SA] at h
  obtain ⟨n, hn⟩ := exists_nat_ge (|a| + c)
  have h2 := neg_abs_le a
  have h3 := abs_nonneg a
  refine ⟨n, ?_⟩
  rw [smul_mk, Prod.mk_add_mk, Prod.mk_add_mk, mem_SA0]
  obtain ⟨hb, hc⟩ := h
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  have h5 : c * (b + c) ≤ (n + a) * (b + c) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  simp only [mul_zero, mul_one, zero_add]
  nlinarith [mul_nonneg hb hc]

theorem tateB : IsTate (B k) (B₀ k) (ϖ k) := by
  rw [B_eq, B0_eq]
  refine tate (fun m h => h.2.1) (by rw [mem_SB0]; norm_num) (by rw [mem_SB]) ?_ (fun m h => h.1)
  rintro ⟨a, b, c⟩ h
  rw [mem_SB] at h
  obtain ⟨n, hn⟩ := exists_nat_gt (-a)
  refine ⟨n, ?_⟩
  rw [smul_mk, Prod.mk_add_mk, Prod.mk_add_mk, mem_SB0]
  refine ⟨by linarith, by linarith, fun h' => ?_⟩
  exfalso; linarith

/-- a bound that survives division by all powers of `p` -/
theorem limit (p : ℕ) [Fact p.Prime] {u v : ℚ} (h : ∀ e : ℕ, 0 ≤ u + (p : ℚ) ^ e * v) : 0 ≤ v := by
  by_contra hv
  push Not at hv
  have hp : (1 : ℚ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt (u / -v) hp
  rw [div_lt_iff₀ (by linarith)] at he
  have := h e
  linarith

theorem smul_mk' (p e : ℕ) (n : ℕ) (a b c : ℚ) : n • ((1, 0, 0) : G) + p ^ e • ((a, b, c) : G) =
    (n + (p : ℚ) ^ e * a, (p : ℚ) ^ e * b, (p : ℚ) ^ e * c) := by
  rw [smul_mk, smul_mk, Prod.mk_add_mk, Prod.mk_add_mk]
  push_cast
  simp

theorem pbA (p : ℕ) [Fact p.Prime] [CharP k p] : powerBounded (A k) (A₀ k) (ϖ k) = A₀ k := by
  rw [A_eq, A0_eq]
  have hp : (0 : ℚ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine pb_eq p (fun m h => ⟨h.2.1, h.2.2.1⟩) (fun m h => SA0.add_mem (by rw [mem_SA0]; norm_num) h) ?_
  rintro ⟨a, b, c⟩ h ⟨n, hn⟩
  rw [mem_SA] at h
  simp_rw [smul_mk', mem_SA0] at hn
  rw [mem_SA0]
  refine ⟨limit p fun e => (hn e).1, h.1, h.2, ?_⟩
  have : 0 ≤ a * (b + c) - c ^ 2 := by
    refine limit p (u := n * (b + c)) fun e => ?_
    have h1 := (hn e).2.2.2
    have hq : (0 : ℚ) < (p : ℚ) ^ e := by positivity
    refine nonneg_of_mul_nonneg_right (a := (p : ℚ) ^ e) ?_ hq
    nlinarith
  linarith

theorem pbB (p : ℕ) [Fact p.Prime] [CharP k p] : powerBounded (B k) (B₀ k) (ϖ k) = sub k SBo := by
  rw [B_eq, B0_eq]
  refine pb_eq p (fun m h => h.2) ?_ ?_
  · rintro ⟨a, b, c⟩ h
    rw [mem_SBo] at h
    rw [Prod.mk_add_mk, Prod.mk_add_mk, mem_SB0]
    exact ⟨by linarith, by linarith, fun h' => by exfalso; linarith⟩
  · rintro ⟨a, b, c⟩ h ⟨n, hn⟩
    simp_rw [smul_mk', mem_SB0] at hn
    exact ⟨limit p fun e => (hn e).1, h⟩

theorem intA (p : ℕ) [Fact p.Prime] [CharP k p] : integralClosureIn (A k) (A₀ k) = A₀ k := by
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    rw [← pbA p]
    exact integral_pb tateA h1 h2
  · intro h
    exact ⟨tateA.le h, isIntegral_algebraMap (x := (⟨x, h⟩ : A₀ k))⟩

/-- elements with bounded exponent of `y` in the part with `a = 0` -/
noncomputable def W (k : Type) [Field k] (D : ℚ) : AddSubgroup (C k) where
  carrier := {x | ∀ m, x.coeff m ≠ 0 → 0 ≤ m.1 ∧ (m.1 = 0 → m.2.2 ≤ D)}
  zero_mem' := by intro m h; simp at h
  add_mem' := by
    intro x z hx hz m h
    by_cases h1 : x.coeff m = 0
    · by_cases h2 : z.coeff m = 0
      · exact absurd (by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h1, h2, add_zero]) h
      · exact hz m h2
    · exact hx m h1
  neg_mem' := by
    intro x hx m h
    refine hx m fun h0 => h ?_
    rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, h0, neg_zero]

theorem intB (p : ℕ) [Fact p.Prime] [CharP k p] : Bplus k = sub k SB0 := by
  classical
  have hB0 : adjoin (A₀ k) (gInv k) = sub k SB0 := B0_eq
  unfold Bplus
  rw [hB0]
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : x ∈ sub k SBo := by
      have := integral_pb (tateB (k := k)) h1 (by rw [B0_eq]; exact h2)
      rwa [pbB p] at this
    obtain ⟨t, ht, hW⟩ := span_pow h2 (sub k SBo) (sub_mono fun m h => ⟨h.1, h.2.1⟩) h3
    let F : Finset G := t.biUnion fun z => z.coeff.support
    obtain ⟨D, hD⟩ : ∃ D : ℚ, ∀ m ∈ F, m.2.2 ≤ D := by
      obtain ⟨D, hD⟩ := (F.image fun m => m.2.2).bddAbove
      exact ⟨D, fun m hm => hD (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hm))⟩
    have hpow := hW (W k D) (by
      intro r hr z hz m hm
      have h2 : m ∈ (r * z).coeff.support := Finsupp.mem_support_iff.2 hm
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset r z h2)
      have ha' := hr a (Finsupp.mem_support_iff.1 ha)
      have hb' := ht z hz b (Finsupp.mem_support_iff.1 hb)
      have hb'' := hD b (Finset.mem_biUnion.2 ⟨z, hz, hb⟩)
      obtain ⟨a1, a2, a3⟩ := a
      obtain ⟨b1, b2, b3⟩ := b
      rw [mem_SB0] at ha'
      rw [mem_SBo] at hb'
      simp only [Prod.mk_add_mk] at hb'' ⊢
      refine ⟨by linarith, fun h => ?_⟩
      rw [ha'.2.2 (by linarith), zero_add]
      exact hb'')
    rintro ⟨a, b, c⟩ hm
    have h4 := h3 _ hm
    rw [mem_SBo] at h4
    rw [mem_SB0]
    refine ⟨h4.1, h4.2, fun h0 => le_antisymm ?_ h4.2⟩
    have : 0 ≤ -c := by
      refine limit p (u := D) fun e => ?_
      have h5 := hpow (p ^ e) (p ^ e • (a, b, c)) (by rw [frob_iter]; exact pow_ne_zero _ hm)
      rw [smul_mk] at h5
      have h6 := h5.2 (by simp [h0])
      push_cast at h6
      linarith
    linarith
  · intro h
    refine ⟨?_, isIntegral_algebraMap (x := (⟨x, h⟩ : sub k SB0))⟩
    rw [B_eq]
    exact sub_mono (S := SB0) (T := SB) (fun m h => h.2.1) h

end OMA.P344770

open OMA.P344770 in
theorem OMA.solution : type_of% @OMA.S_mo_344770.main := by
  intro p _ k _ _ _
  have hy : y k ∈ sub k SBo := single_mem (by rw [mem_SBo]; norm_num) 1
  refine ⟨tateA, pbA p, intA p, CharP.cast_eq_zero _ p, ?_, ?_, ?_, tateB, ?_, ?_, ?_, ?_, ?_⟩
  · rw [A_eq]
    refine perfect p ?_
    rintro ⟨a, b, c⟩
    have hp : (0 : ℚ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    rw [smul_mk, mem_SA, mem_SA, mul_nonneg_iff_of_pos_left hp, mul_nonneg_iff_of_pos_left hp]
  · rw [A0_eq]
    exact single_mem (by rw [mem_SA0]; norm_num) 1
  · unfold g gInv mon
    rw [single_mul, mul_one, AddMonoidAlgebra.one_def]
    congr 1
    simp
  · rw [pbB p]
    exact congrArg _ (ringOn_eq SBo).symm
  · rw [intB p]
    exact congrArg _ (ringOn_eq SB0).symm
  · rw [pbB p, intB p]
    exact sub_mono (S := SB0) (T := SBo) fun m h => ⟨h.1, h.2.1⟩
  · rw [pbB p]; exact hy
  · rw [intB p]
    intro h
    have := h (0, 0, 1) (by simp [y, mon])
    rw [mem_SB0] at this
    exact one_ne_zero (this.2.2 rfl)
