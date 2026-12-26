import OMAStatements.S_mo_102996

/-!
Source: https://mathoverflow.net/questions/102996
Credit: @Cameron-Lyons (Codex)

After a shear, the affine equation becomes v+v^q = (r-r^(q²)) y^q.
Off the vanishing locus of this coefficient, apply inverse Frobenius.
On the vanishing locus, the nonzero possibilities for v are exactly the
additional blowup centers, each with one affine line of choices of y.
-/

namespace OMA.S_mo_102996
noncomputable section

variable {K : Type} [Field K] {p q : ℕ} [Fact p.Prime] [CharP K p]

def slope (q : ℕ) (d : Option K) : K :=
  d.elim 0 fun r => r - r^q^2

abbrev Row (q : ℕ) (d : Option K) :=
  {w : K × K // w.1 + w.1^q = slope q d * w.2^q}

/-- The triangular change of variables in the two affine charts. -/
def straighten (n : ℕ) (d : Option K) : {z // lineEquation (p^n) d z} ≃ Row (p^n) d :=
  Equiv.subtypeEquiv ⟨fun z => (z.1 - (d.getD 0)^(p^n) * z.2, z.2),
    fun z => (z.1 + (d.getD 0)^(p^n) * z.2, z.2), fun _ => by simp, fun _ => by simp⟩
    fun ⟨x, y⟩ => by
      rcases d with _ | r
      · simp [slope, lineEquation, phi, zero_pow (NeZero.ne (p^n))]
      · simp only [lineEquation, phi, one_pow, one_mul, Equiv.coe_fn_mk, Option.getD_some,
          slope, Option.elim_some, sub_pow_char_pow, mul_pow, ← pow_mul, pow_two (p^n)]
        constructor <;> intro h <;> linear_combination h

lemma isSpecial (d : Option K) : special q d ↔ slope q d = 0 := by
  cases d <;> simp [special, slope, sub_eq_zero]; exact eq_comm

/-- A nonzero root of `v + v^q` is exactly a root of `v^(q-1) = -1`. -/
lemma centerRoot (hq : 2 ≤ q) (x : K) : x^(q-1) = -1 ↔ x ≠ 0 ∧ x + x^q = 0 := by
  rw [← mul_pow_sub_one (by omega : q ≠ 0) x, ← mul_one_add]
  by_cases h : x = 0 <;> simp [h, zero_pow (by omega : q - 1 ≠ 0), add_eq_zero_iff_eq_neg']

/-- The zero root gives the old line. Every nonzero root gives one extra line. -/
def onSpecial [DecidableEq K] (d : Option K) (hq : 2 ≤ q) (hd : slope q d = 0) :
    Row q d ≃ K ⊕ (Centers q d × K) where
  toFun z := if h : z.1.1 = 0 then .inl z.1.2 else
    .inr (⟨z.1.1, (isSpecial d).2 hd, (centerRoot hq _).2 ⟨h, by simpa [hd] using z.2⟩⟩, z.1.2)
  invFun
    | .inl y => ⟨(0, y), by simp [hd, zero_pow (show q ≠ 0 by omega)]⟩
    | .inr (v, y) => ⟨(v, y), by simp [hd, (centerRoot hq _).1 v.2.2]⟩
  left_inv z := by by_cases h : z.1.1 = 0 <;> simp [h, Subtype.ext_iff, Prod.ext_iff]
  right_inv
    | .inl _ => by simp
    | .inr (v, _) => by simp [(centerRoot hq _).1 v.2.2]

/-- With nonzero coefficient the free variable determines a unique point. -/
def offSpecial (d : Option K) (hd : slope q d ≠ 0)
    (e : K ≃+* K) (he : ∀ a : K, e a = a^q) :
    Row q d ≃ K ⊕ (Centers q d × K) where
  toFun z := .inl z.1.1
  invFun
    | .inl v => ⟨(v, e.symm ((v + v^q) / slope q d)), by
        dsimp
        rw [← he (e.symm _), e.apply_symm_apply, mul_div_cancel₀ _ hd]⟩
    | .inr (v, _) => (hd ((isSpecial d).1 v.2.1)).elim
  left_inv z := Subtype.ext <| Prod.ext rfl <| by simp [z.2, hd, e.symm_apply_eq, he, -map_pow]
  right_inv
    | .inl _ => rfl
    | .inr (v, _) => (hd ((isSpecial d).1 v.2.1)).elim

/-- No trace formulas or point-count estimates are needed. -/
def pointBijection [PerfectRing K p] (n : ℕ) (hn : 2 ≤ p^n) :
    Xpoints (p^n) K ≃ Ypoints (p^n) K := by
  classical
  exact .sumCongr (.refl _) (.sigmaCongrRight fun d => (straighten n d).trans <|
    if h : slope (p^n) d = 0 then onSpecial d hn h
    else offSpecial d h (iterateFrobeniusEquiv K p n) fun _ => rfl)

lemma smooth (hq : 3 ≤ q) (h : (q:K)^2 ≠ 1) : goodReduction q K := by
  have h2 : 1 < q^2 := by nlinarith
  have hq1 : q - 1 ≠ 0 := by omega
  have R (a x : K) (ha : dx q a x = 0) (hx : dx q x a = 0) : a = 0 := by
    unfold dx at ha hx
    rw [← mul_pow_sub_one (by omega : q ≠ 0) a, ← mul_pow_sub_one (by omega : q ≠ 0) x] at *
    have : a * x * a^(q-1) * ((q:K)^2 - 1) = 0 := by linear_combination q * a * hx - x * ha
    rcases eq_or_ne x 0 with rfl | hx0
    · simpa [zero_pow hq1, pow_eq_zero_iff hq1] using ha
    · simpa [hx0, h, sub_eq_zero, pow_eq_zero_iff hq1] using this
  refine ⟨fun a b x y e₁ e₂ e₃ e₄ => ⟨R a x e₁ e₂, R b y e₃ e₄, R x a e₂ e₁, R y b e₄ e₃⟩,
    fun r hr => ?_, fun v hv => mul_ne_zero (sub_ne_zero.2 fun e => h (by simp [e]))
      (pow_ne_zero _ ((centerRoot (by omega) v).1 hv).1)⟩
  rcases mul_right_eq_self₀.1 ((mul_pow_sub_one (by omega : q^2 ≠ 0) r).trans hr) with e | rfl
  · simp [e, h, sub_eq_zero]
  · simp [zero_pow (by omega : q^2 - 1 ≠ 0)]

def surviving (m : ℕ) (d : ℤ) : Set (Laurent m d) :=
  {a | ∀ i, a.1 i < 0}

/-- Remove precisely the monomials coming from a coordinate omission. -/
def topBasis (m : ℕ) (d : ℤ) : TopCech m d ≃ₗ[ℂ] (surviving m d →₀ ℂ) := by
  refine (Submodule.quotientEquivOfIsCompl _ _ ?_).trans (Finsupp.supportedEquivFinsupp _)
  rw [coboundaries, ← Finsupp.supported_iUnion,
    show ⋃ i, {a : Laurent m d | 0 ≤ a.1 i} = (surviving m d)ᶜ by ext; simp [surviving]]
  exact ⟨Finsupp.disjoint_supported_supported disjoint_compl_left,
    Finsupp.codisjoint_supported_supported isCompl_compl.symm.2⟩

def degreeIndices (m n : ℕ) :=
  (Finset.univ : Finset (Fin m)).finsuppAntidiag n

/-- Subtract one from each absolute exponent to obtain a weak composition. -/
def toExponents (m n : ℕ) : degreeIndices m n ≃ surviving m (-((m:ℤ)+n)) where
  toFun b := ⟨⟨fun i => -((b.1 i : ℤ) + 1), by
    rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Nat.cast_sum,
      (Finset.mem_finsuppAntidiag.1 b.2).1]
    simp [add_comm]⟩, fun i => by dsimp; omega⟩
  invFun a := ⟨Finsupp.equivFunOnFinite.symm fun i => (-a.1.1 i - 1).toNat, by
    have h (i) : ((-a.1.1 i - 1).toNat : ℤ) = -a.1.1 i - 1 := by have := a.2 i; omega
    refine Finset.mem_finsuppAntidiag.2 ⟨Nat.cast_injective (R := ℤ) ?_, Finset.subset_univ _⟩
    simp only [Finsupp.coe_equivFunOnFinite_symm, Nat.cast_sum, h]
    simp [Finset.sum_sub_distrib, a.1.2]⟩
  left_inv b := by ext; simp
  right_inv a := by
    ext i
    have := a.2 i
    simp
    omega

lemma top_dim (m n : ℕ) : Module.finrank ℂ (TopCech m (-((m:ℤ)+n))) = (m+n-1).choose n := by
  rw [((topBasis _ _).trans (Finsupp.domLCongr (toExponents m n).symm)).finrank_eq,
    Module.finrank_finsupp_self, Fintype.card_coe]
  simp [degreeIndices, Finset.card_finsuppAntidiag_nat_eq_choose]

lemma plane_vanishing : Module.finrank ℂ (TopCech 3 0) = 0 := by
  have : IsEmpty (surviving 3 0) :=
    ⟨fun a => (Finset.sum_neg (fun i _ => a.2 i) Finset.univ_nonempty).ne a.1.2⟩
  rw [(topBasis 3 0).finrank_eq]
  exact Module.finrank_zero_of_subsingleton

lemma hypersurface_dim (hq : 3 ≤ q) :
    Module.finrank ℂ (TopCech 4 (-((q:ℤ)+1))) = q.choose 3 := by
  rw [show (q:ℤ)+1 = ↑(4:ℕ) + ↑(q-3) by omega, top_dim,
    show 4 + (q-3) - 1 = q by omega, Nat.choose_symm hq]

lemma binomial_growth (q : ℕ) : q ≤ q.choose 3 + 2 := by
  induction q with
  | zero => simp
  | succ q ih =>
    have := @Nat.choose_pos q 2
    change q + 1 ≤ q.choose 2 + q.choose 3 + 2
    omega

lemma matched (n : ℕ) (hp : 3 ≤ p^n) : exampleAt p (p^n) := by
  have hn : n ≠ 0 := by rintro rfl; simp at hp
  have hbad (L : Type) [Field L] [CharP L p] : ((p^n:ℕ):L)^2 ≠ 1 := by simp [zero_pow hn]
  refine ⟨hp, ?_, fun _ _ => smooth hp, fun L _ _ _ => ⟨smooth hp (hbad L),
    ⟨pointBijection n (by omega)⟩, Nat.card_congr (pointBijection n (by omega))⟩,
    hypersurface_dim hp, plane_vanishing, ?_⟩
  · rw [← ZMod.natCast_eq_zero_iff]
    simp [Nat.cast_sub (by nlinarith : 1 ≤ (p^n)^2), zero_pow hn]
  · rw [hypersurface_dim hp, plane_vanishing]
    exact Nat.choose_pos hp

end
end OMA.S_mo_102996

theorem OMA.solution : type_of% @OMA.S_mo_102996.main := by
  intro p hp
  refine ⟨OMA.S_mo_102996.matched, fun b => ?_⟩
  have := Nat.lt_pow_self (n := b+2) hp.out.one_lt
  have h : 3 ≤ p^(b+2) := by omega
  refine ⟨b+2, OMA.S_mo_102996.matched _ h, ?_⟩
  rw [OMA.S_mo_102996.plane_vanishing, OMA.S_mo_102996.hypersurface_dim h]
  have := OMA.S_mo_102996.binomial_growth (p^(b+2))
  omega
