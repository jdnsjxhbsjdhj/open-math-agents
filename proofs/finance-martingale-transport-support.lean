import OMAStatements.S_finance_martingale_transport_support

/-!
# Thirteen quadrics that do not admit the conjectured real affine perturbations

The question after Theorem 2.18 of H. De March, arXiv:1805.09469, §2.3.
Statement by @SkylerIreland. Proof by @brownjasonlee with Codex.

In twelve coordinates x and one more z, start with sᵢ xᵢ² − z²,
where the first six signs are negative. The final form is H + t z²
for an integer quadratic form H and small t > 0. In the chart z = 1
the first twelve forms define a sign cube of complex directions.
Choose t tending to zero avoiding the finitely many exceptional values.

* BW through BF count distinct complex roots. Evaluate each degree both
  on a finite set of roots and on the cube at infinity. Reducing squares
  bounds the dimension from above. Multiples of the last equation give
  independent kernel vectors by sign-character orthogonality. Telescoping
  the resulting inequalities and interpolating gives the bound 2^d.
* Transfer and Normal translate and dilate the putative all-real systems.
  The normalized affine data have a nonzero limit along a subsequence.
* Analytic modules use a holomorphic implicit branch in every direction
  killed by H. Maximum modulus applied to a reciprocal forces two linear
  equations there on the limit of the affine coefficients.
* Rank modules certify 182 independent real constraints including the
  translation gauge. Packed integer arithmetic verifies an inverse modulo
  3. Hence the limit must vanish, a contradiction.
-/


/-! ## CoreDM -/

section
namespace DM
open Filter Topology
variable {ι : Type} [Fintype ι]

def quad (H : Option ι → Option ι → ℝ) (y : Option ι → ℂ) : ℂ :=
  ∑ i, ∑ j, H i j * y i * y j

def dot (a : Option ι → ℝ) (y : Option ι → ℂ) : ℂ := ∑ j, a j * y j

def lhs (H : Option ι → Option ι → ℝ) (y : Option ι → ℂ) (f : Option ι → ℂ) : ℂ :=
  f none - ∑ i : ι, y (some i) * dot (H (some i)) y * f (some i)

def direction (s : ι → ℝ) (y : Option ι → ℂ) : Prop :=
  y none = 1 ∧ ∀ i, (s i : ℂ) * y (some i) ^ 2 = 1

def fiber (s : ι → ℝ) (H : Option ι → Option ι → ℝ) (t : ℝ)
    (a : Option ι → Option ι → ℝ) (b : Option ι → ℝ) (K : ℂ) (y : Option ι → ℂ) : Prop :=
  y none = 1 ∧
  (∀ i, (s i : ℂ) * y (some i) ^ 2 - 1 + t * (K * dot (a (some i)) y + K^2 * b (some i)) = 0) ∧
  quad H y + t * (1 + K * dot (a none) y + K^2 * b none) = 0

def rigid (s : ι → ℝ) (H : Option ι → Option ι → ℝ) (u : ι) : Prop :=
  ∀ (a : Option ι → Option ι → ℝ) (b : Option ι → ℝ),
    (∀ i, a (some i) (some i) = 0) → a (some u) none = 0 →
    (∀ y, direction s y → quad H y = 0 →
      lhs H y (fun i => dot (a i) y) = 0 ∧ lhs H y (fun i => (b i : ℂ)) = 0) →
    a = 0 ∧ b = 0

end DM
end

/-! ## EqDM -/

section
namespace DM
variable {ι : Type} [Fintype ι]

def eqn (s : ι → ℝ) (H : Option ι → Option ι → ℝ) (t : ℝ)
    (a : Option ι → Option ι → ℝ) (b : Option ι → ℝ) (x : Option ι → ℂ) : Prop :=
  (∀ i, (s i : ℂ) * x (some i) ^ 2 - x none ^ 2 + dot (a (some i)) x + b (some i) = 0) ∧
  quad H x + t * x none ^ 2 + dot (a none) x + b none = 0

def many (s : ι → ℝ) (H : Option ι → Option ι → ℝ) (t : ℝ)
    (a : Option ι → Option ι → ℝ) (b : Option ι → ℝ) : Prop :=
  ∃ x : Fin (2^(Fintype.card ι + 1)) → Option ι → ℂ, Function.Injective x ∧
  (∀ j i, (x j i).im = 0) ∧ (∀ j, eqn s H t a b (x j))

end DM
end

/-! ## LiteT -/

section
namespace DM
open OMA.S_finance_martingale_transport_support MvPolynomial

def claim : Prop := ∀ d : ℕ, 1 ≤ d → ∀ q : Fin d → MvPolynomial (Fin d) ℝ,
    (∀ i, (q i).IsHomogeneous 2) → (∀ z : Fin d → ℂ, (∀ i, aeval z (q i) = 0) → z = 0) →
      ∃ P : Fin d → MvPolynomial (Fin d) ℝ, (∀ i, (P i).totalDegree ≤ 1) ∧
        (solutions fun i => q i + P i).encard = 2 ^ d ∧
          ∀ y ∈ solutions (fun i => q i + P i), IsNondegenerate (fun i => q i + P i) y

end DM
end

/-! ## BW -/

section
open Module Submodule
namespace DM.Bez
noncomputable section
variable {ι γ : Type} [Fintype ι] [Fintype γ]
open Finset
variable [DecidableEq ι]
abbrev Cube (ι : Type) := ι → Bool
def bit (w : ι → ℂ) (i : ι) (b : Cube ι) : ℂ := if b i then w i else - w i
def wal (w : ι → ℂ) (a : Finset ι) : Cube ι → ℂ := ∏ i ∈ a, bit w i

def sw (i : ι) (b : Cube ι) : Cube ι :=
  fun j => if j = i then !(b j) else b j

omit [Fintype ι] in
theorem toggle (w : ι → ℂ) (a : Finset ι) (i : ι) (b : Cube ι) :
    wal w a (sw i b) = if i ∈ a then -wal w a b else wal w a b := by
  have hn (s : Finset ι) (h : i ∉ s) : wal w s (sw i b) = wal w s b := by
    simp only [wal, prod_apply]
    exact prod_congr rfl fun j hj => by
      have hij : j ≠ i := by rintro rfl; contradiction
      simp [bit, sw, hij]
  split
  next h =>
    have e := hn (a.erase i) (notMem_erase i a)
    have ew : wal w a = bit w i * wal w (a.erase i) := (mul_prod_erase _ _ h).symm
    rw [ew, Pi.mul_apply, Pi.mul_apply, e]
    cases hbi : b i <;> simp [bit, sw, hbi]
  next h => exact hn _ h

theorem walLI (w : ι → ℂ) (hw : ∀ i, w i ≠ 0) : LinearIndependent ℂ (wal w) := by
  classical
  have non (a : Finset ι) (b : Cube ι) : wal w a b ≠ 0 := by
    simp only [wal, prod_apply]
    exact prod_ne_zero_iff.mpr fun i _ => by unfold bit; split <;> simp [hw]
  have orth (a c : Finset ι) (hac : a ≠ c) :
      ∑ b : Cube ι, wal w a b / wal w c b = 0 := by
    obtain ⟨i, hi⟩ : ∃ i, ¬(i ∈ a ↔ i ∈ c) := by
      by_contra! h
      exact hac (Finset.ext h)
    let e : Equiv.Perm (Cube ι) := Function.Involutive.toPerm (sw i) (by
      intro b
      funext j
      by_cases hj : j = i <;> simp [sw, hj])
    let f (b : Cube ι) := wal w a b / wal w c b
    have flip (b : Cube ι) : f (e b) = - f b := by
      change wal w a (sw i b) / wal w c (sw i b) = -(_/_)
      rw [toggle, toggle]
      by_cases h : i ∈ a
      · have g : i ∉ c := fun e' => hi (iff_of_true h e')
        simp [h, g, neg_div]
      · have g : i ∈ c := by by_contra g; exact hi (iff_of_false h g)
        simp [h, g, div_neg]
    have he := Equiv.sum_comp e f
    simp only [flip, sum_neg_distrib] at he
    change ∑ b, f b = 0
    exact (mul_eq_zero.mp (show 2 * ∑ b, f b = (0:ℂ) by linear_combination -he)).resolve_left (by norm_num)
  rw [Fintype.linearIndependent_iff]
  intro g hg c
  have eq : ∑ a, g a * (∑ b : Cube ι, wal w a b / wal w c b) = 0 := by
    simp_rw [Finset.mul_sum, ← mul_div_assoc]
    rw [sum_comm]
    refine sum_eq_zero fun b _ => ?_
    have hb := congrFun hg b
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hb
    rw [← sum_div, hb, zero_div]
  rw [sum_eq_single c (fun a _ h => by rw [orth a c h, mul_zero]) (by simp)] at eq
  simp only [div_self (non c _), sum_const, card_univ, nsmul_eq_mul, mul_one] at eq
  exact (mul_eq_zero.mp eq).resolve_right (by exact_mod_cast (Fintype.card_ne_zero (α := Cube ι)))
end
end DM.Bez
end

/-! ## BB -/

section
open Module Submodule
namespace DM.Bez
noncomputable section
variable {ι γ : Type} [Fintype ι] [DecidableEq ι] [Fintype γ]

/- Evaluate homogeneous functions on both the proposed roots (w=1)
and the sign cube cut out by the first equations at infinity (z=1,w=0). -/
abbrev Space (γ ι : Type) := (γ → ℂ) × (Cube ι → ℂ)
abbrev Faces (ι : Type) (k : ℕ) := {a : Finset ι // a.card < k}
def valCount (ι : Type) [Fintype ι] (k : ℕ) := Fintype.card (Faces ι k)
def cut : Space γ ι →ₗ[ℂ] (γ → ℂ) := LinearMap.fst ℂ _ _
def back : (γ → ℂ) →ₗ[ℂ] Space γ ι := LinearMap.inl ℂ _ _
def col (x : Option ι → Space γ ι) (k : ℕ) (a : Finset ι) : Space γ ι :=
  (∏ i ∈ a, x (some i)) * x none ^ (k - a.card)
def W (x : Option ι → Space γ ι) : ℕ → Submodule ℂ (Space γ ι)
 | 0 => ⊥
 | k+1 => ((W x k).map cut).map back ⊔ span ℂ (Set.range fun a : Faces ι (k+1) => col x k a)
def R (x : Option ι → Space γ ι) (k : ℕ) := (W x k).map cut
variable (x : Option ι → Space γ ι)
omit [DecidableEq ι] in
theorem upper (k : ℕ) :
    finrank ℂ (W x (k+1)) ≤ finrank ℂ (R x k) + valCount ι (k+1) := by
  let l : Submodule ℂ (Space γ ι) := (R x k).map back
  let v := fun a : Faces ι (k+1) => col x k a
  let r := span ℂ (Set.range v)
  have h1 : finrank ℂ l ≤ finrank ℂ (R x k) := finrank_map_le back _
  have h2 : finrank ℂ r ≤ valCount ι (k+1) := finrank_range_le_card (R := ℂ) v
  have h3 := finrank_sup_add_finrank_inf_eq l r
  change finrank ℂ ↥(l ⊔ r) ≤ _
  omega

omit [Fintype ι] [DecidableEq ι] [Fintype γ] in
theorem col_mem {a : Finset ι} {k : ℕ} (h : a.card ≤ k) :
    col x k a ∈ W x (k+1) := by
  rw [W]
  exact mem_sup_right (subset_span ⟨(⟨a, Nat.lt_succ_of_le h⟩ : Faces ι (k+1)), rfl⟩)

omit [Fintype ι] [DecidableEq ι] [Fintype γ] in
theorem drop_mem {k : ℕ} {p : Space γ ι} (hp : p ∈ W x k) :
    (p.1, (0 : Cube ι → ℂ)) ∈ W x (k+1) := by
  rw [W]
  exact mem_sup_left (mem_map.mpr ⟨p.1, mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩)

omit [Fintype ι] [DecidableEq ι] [Fintype γ] in
theorem start : (1 : Space γ ι) ∈ W x 1 := by
  simpa [col] using col_mem x (a := ∅) (k := 0) (by simp)

theorem rank_lower (k : ℕ) {w : ι → ℂ} (hw : ∀ i, w i ≠ 0)
    (c : Cube ι → ℂ) (hc : ∀ d, c d ≠ 0)
    (hin : ∀ a : Faces ι k, (0, c * wal w a) ∈ W x (k+2)) :
    finrank ℂ (R x (k+2)) + valCount ι k ≤ finrank ℂ (W x (k+2)) := by
  let f := (cut (ι := ι) (γ := γ)).domRestrict (W x (k+2))
  let v : Faces ι k → LinearMap.ker f :=
    fun a => ⟨⟨(0, c * wal w a), hin a⟩, rfl⟩
  let u : LinearMap.ker f →ₗ[ℂ] (Cube ι → ℂ) :=
    (LinearMap.mulLeft ℂ (fun i => (c i)⁻¹)).comp <|
    (LinearMap.snd ℂ (γ → ℂ) (Cube ι → ℂ)).comp <|
    (W x (k+2)).subtype.comp (LinearMap.ker f).subtype
  have hv : LinearIndependent ℂ v := by
    apply LinearIndependent.of_comp u
    have ht : u ∘ v = wal w ∘ (Subtype.val : Faces ι k → Finset ι) := by
      funext a b
      change (c b)⁻¹ * (c b * wal w a b) = _
      rw [inv_mul_cancel_left₀ (hc b)]
      rfl
    rw [ht]
    exact (walLI w hw).comp _ Subtype.val_injective
  have he : LinearMap.range f = R x (k+2) := LinearMap.range_domRestrict _ _
  rw [← he, ← f.finrank_range_add_finrank_ker]
  exact Nat.add_le_add_left hv.fintype_card_le_finrank _
end
end DM.Bez
end

/-! ## BC -/

section
open Module Submodule
namespace DM.Bez
noncomputable section
variable {ι γ : Type} [DecidableEq ι]

variable (x : Option ι → Space γ ι)

def Step (k : ℕ) := ∀ p ∈ W x k, ∀ i, x i * p ∈ W x (k+1)
def Reduce := ∀ k, Step x k → ∀ p ∈ W x k, ∀ i, x (some i) ^ 2 * p ∈ W x (k+2)

theorem wc_mul (red : Reduce x) (k : ℕ) : Step x k := by
  induction k with
  | zero =>
    intro p h i
    simp [W] at h
    rw [h, mul_zero]
    exact zero_mem _
  | succ k ih =>
    intro p hp i
    rw [W] at hp
    obtain ⟨v, hv, w, hw, rfl⟩ := mem_sup.mp hp
    rw [mul_add]
    refine add_mem ?_ ?_
    · obtain ⟨_, hh, rfl⟩ := mem_map.mp hv
      obtain ⟨q, hq, rfl⟩ := mem_map.mp hh
      change ((x i).1 * q.1, (x i).2 * 0) ∈ _
      rw [mul_zero]
      exact drop_mem x (ih q hq i)
    clear hp
    induction hw using Submodule.span_induction with
    | zero =>
        rw [mul_zero]
        exact zero_mem _
    | add _ _ _ _ ha hb =>
        rw [mul_add]
        exact add_mem ha hb
    | smul c _ _ h =>
        rw [mul_smul_comm]
        exact smul_mem _ c h
    | mem _ h =>
        obtain ⟨⟨a,ha⟩, rfl⟩ := h
        change a.card < k+1 at ha
        change x i * col x k a ∈ _
        cases i with
        | none =>
          have ee : x none * col x k a = col x (k+1) a := by
            unfold col
            rw [show k+1-a.card = k-a.card+1 by omega, pow_succ]
            ring
          rw [ee]
          exact col_mem x (by omega)
        | some i =>
          by_cases hi : i ∈ a
          · have hh := Finset.card_erase_add_one hi
            obtain ⟨l,rfl⟩ : ∃ l, k = l+1 := ⟨k-1, by omega⟩
            have ee : x (some i) * col x (l+1) a =
                x (some i)^2 * col x l (a.erase i) := by
              unfold col
              rw [show l+1-a.card = l-(a.erase i).card by omega,
                ← Finset.mul_prod_erase a (fun j => x (some j)) hi]
              ring
            rw [ee]
            exact red _ ih _ (col_mem x (by omega)) i
          · have hh := Finset.card_insert_of_notMem hi
            have ee : x (some i) * col x k a = col x (k+1) (insert i a) := by
              unfold col
              rw [Finset.prod_insert hi, hh, Nat.add_sub_add_right, mul_assoc]
            rw [ee]
            exact col_mem x (by omega)

end
end DM.Bez
end

/-! ## BD -/

section
open Module Submodule
namespace DM.Bez
noncomputable section
variable {ι γ : Type} [Fintype ι] [DecidableEq ι] [Fintype γ]

variable (x : Option ι → Space γ ι)

theorem r_full (red : Reduce x) (inj : Function.Injective (fun j i => (x i).1 j)) :
    R x (Fintype.card γ) = ⊤ := by
  classical
  have grow {k : ℕ} (f : γ → ℂ) (hf : f ∈ R x k) (i : Option ι) (a b : ℂ) :
      (fun j => ((x i).1 j - a) * f j / b) ∈ R x (k+1) := by
    obtain ⟨p,hp,rfl⟩ := mem_map.mp hf
    refine mem_map.mpr ⟨b⁻¹ • (x i * p - a • (p.1, (0 : Cube ι → ℂ))),
      smul_mem _ _ (sub_mem (wc_mul x red k p hp i) (smul_mem _ _ (drop_mem x hp))), ?_⟩
    funext j
    change b⁻¹ * ((x i).1 j * p.1 j - a * p.1 j) = ((x i).1 j - a) * p.1 j / b
    ring
  have interp (j : γ) (s : Finset γ) (hj : j ∉ s) :
      ∃ f ∈ R x (s.card+1), f j = 1 ∧ ∀ l ∈ s, f l = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, mem_map.mpr ⟨1, start x, rfl⟩, rfl, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨hja,hjs⟩ : j ≠ a ∧ j ∉ s := by simpa using hj
      obtain ⟨i, hi⟩ : ∃ i, (x i).1 j ≠ (x i).1 a := by
        by_contra! h
        exact hja (inj (funext h))
      obtain ⟨f, hf, h1, h0⟩ := ih hjs
      rw [Finset.card_insert_of_notMem ha]
      refine ⟨_, grow f hf i ((x i).1 a) ((x i).1 j - (x i).1 a), ?_, ?_⟩
      · rw [h1,mul_one,div_self (sub_ne_zero.mpr hi)]
      · intro l hl
        rcases Finset.mem_insert.mp hl with rfl|h
        · simp
        · simp [h0 l h]
  have sing (j : γ) : Pi.single j (1 : ℂ) ∈ R x (Fintype.card γ) := by
    obtain ⟨f, hf, h1,h0⟩ := interp j (Finset.univ.erase j) (Finset.notMem_erase _ _)
    rw [Finset.card_erase_add_one (Finset.mem_univ j), Finset.card_univ] at hf
    have he : Pi.single j (1 : ℂ) = f := by
      funext l
      by_cases e : l=j
      · simp [e, h1]
      · simp [e, h0 l (by simp [e])]
    exact he.symm ▸ hf
  apply eq_top_iff.mpr
  intro g _
  have e : g = ∑ j, g j • Pi.single j (1 : ℂ) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [e]
  exact sum_mem fun i _ => smul_mem _ _ (sing i)

theorem count (red : Reduce x) (inj : Function.Injective (fun j i => (x i).1 j))
    (ker : ∀ k, finrank ℂ (R x (k+2)) + valCount ι k ≤ finrank ℂ (W x (k+2))) :
    Fintype.card γ ≤ 2 ^ (Fintype.card ι + 1) := by
  have iz : valCount ι 0 = 0 := by
    let _ : IsEmpty (Faces ι 0) := ⟨fun a => Nat.not_lt_zero _ a.2⟩
    exact Fintype.card_eq_zero
  have ir : finrank ℂ (R x 0) = 0 := by
    refine Nat.eq_zero_of_le_zero ((finrank_map_le cut (W x 0)).trans ?_)
    have hh : Subsingleton ↥(W x 0) := by rw [W]; infer_instance
    rw [Module.finrank_zero_of_subsingleton]
  have recu (n : ℕ) : finrank ℂ (R x n) ≤ valCount ι n + valCount ι (n-1) := by
    induction n with
    | zero => simp [ir]
    | succ n h =>
      have u := upper x n
      cases n with
      | zero =>
        have h1 : finrank ℂ (R x (0+1)) ≤ finrank ℂ (W x (0+1)) := finrank_map_le _ _
        omega
      | succ n =>
        have hh : finrank ℂ (R x (n+1+1)) + valCount ι n ≤ finrank ℂ (W x (n+1+1)) := ker n
        simp only [Nat.add_sub_cancel] at h ⊢
        omega
  have ub (k : ℕ) : valCount ι k ≤ 2 ^ Fintype.card ι := by
    rw [← Fintype.card_finset]
    exact Fintype.card_le_of_injective (Subtype.val : Faces ι k → Finset ι) Subtype.val_injective
  have h := recu (Fintype.card γ)
  rw [r_full x red inj, finrank_top, finrank_pi] at h
  rw [pow_succ, mul_two]
  exact h.trans (Nat.add_le_add (ub _) (ub _))
end
end DM.Bez
end

/-! ## BE -/

section
open Module Submodule
namespace DM.Bez
noncomputable section
variable {ι γ : Type} [Fintype ι] [DecidableEq ι] [Fintype γ]

def yi (w : ι → ℂ) (d : Cube ι) : Option ι → ℂ
 | none => 1
 | some i => bit w i d

def vx (f : γ → Option ι → ℂ) (w : ι → ℂ) (i : Option ι) : Space γ ι :=
  (fun j => f j i, fun d => yi w d i)

variable (f : γ → Option ι → ℂ) (w : ι → ℂ)
omit [Fintype γ] [DecidableEq ι] in
theorem lin_mem (k : ℕ) (h : Step (vx f w) k) {p : Space γ ι} (hp : p ∈ W (vx f w) k)
    (a : Option ι → ℝ) (b : ℝ) :
    ((fun j => (dot a (f j) + b) * p.1 j), (0 : Cube ι → ℂ)) ∈ W (vx f w) (k+2) := by
  let l := (∑ i, (a i : ℂ) • (vx f w i * p)) + (b : ℂ) • (p.1, (0 : Cube ι → ℂ))
  have hl : l ∈ W (vx f w) (k+1) := by
    exact add_mem (sum_mem fun i _ => smul_mem _ _ (h p hp i))
      (smul_mem _ _ (drop_mem _ hp))
  have he : l.1 = fun j => (dot a (f j) + b) * p.1 j := by
    funext j
    simp [l, dot, vx, Prod.fst_sum, Finset.sum_apply, add_mul, Finset.sum_mul, mul_assoc]
  rw [← he]
  exact drop_mem _ hl

omit [Fintype γ] [Fintype ι] [DecidableEq ι] in
theorem zstep (x : Option ι → Space γ ι) (k : ℕ) {p : Space γ ι} (hp : p ∈ W x k) :
    x none * p ∈ W x (k+1) := by
  induction k generalizing p with
  | zero =>
    simp [W] at hp
    rw [hp,mul_zero]
    exact zero_mem _
  | succ k ih =>
    rw [W] at hp
    obtain ⟨v,hv,w,hw,rfl⟩ := mem_sup.mp hp
    rw [mul_add]
    refine add_mem ?_ ?_
    · obtain ⟨_,hh,rfl⟩ := mem_map.mp hv
      obtain ⟨q,hq,rfl⟩ := mem_map.mp hh
      change ((x none).1 * q.1, (x none).2 * 0) ∈ _
      rw [mul_zero]
      exact drop_mem x (ih hq)
    clear hp
    induction hw using Submodule.span_induction with
    | zero => rw [mul_zero]; exact zero_mem _
    | add _ _ _ _ ha hb => rw [mul_add]; exact add_mem ha hb
    | smul c _ _ h => rw [mul_smul_comm]; exact smul_mem _ c h
    | mem _ h =>
        obtain ⟨⟨a, ha⟩, rfl⟩ := h
        change a.card < k+1 at ha
        change x none * col x k a ∈ _
        have ee : x none * col x k a = col x (k+1) a := by
          unfold col
          rw [show k+1-a.card = k-a.card+1 by omega, pow_succ]
          ring
        rw [ee]
        exact col_mem x (by omega)

variable (s : ι → ℝ) (H : Option ι → Option ι → ℝ) (t : ℝ)
  (a : Option ι → Option ι → ℝ) (b : Option ι → ℝ)

omit [Fintype γ] [DecidableEq ι] in
theorem red_eval (hw : ∀ i, (s i : ℂ) * w i ^ 2 = 1)
    (hf : ∀ j, eqn s H t a b (f j)) : Reduce (vx f w) := by
  intro k h p hp i
  have hn : (s i : ℂ) ≠ 0 := left_ne_zero_of_mul_eq_one (hw i)
  have he : (s i : ℂ) • (vx f w (some i)^2 * p) =
      vx f w none * (vx f w none * p) -
      ((fun j => (dot (a (some i)) (f j) + b (some i)) * p.1 j), (0 : Cube ι → ℂ)) := by
    ext1
    · funext j
      change (s i : ℂ) * (f j (some i)^2 * p.1 j) =
        f j none * (f j none * p.1 j) - (_ + _) * p.1 j
      linear_combination p.1 j * (hf j).1 i
    · funext d
      change (s i : ℂ) * (bit w i d ^ 2 * p.2 d) = 1 * (1 * p.2 d) - 0
      unfold bit
      split <;> simp [← mul_assoc, hw i]
  have mem : vx f w none * (vx f w none * p) ∈ W (vx f w) (k+2) := by
    -- Use the leading z-column directly instead by separating z-closure.
    exact zstep _ _ (h p hp none)
  have hh := smul_mem _ ((s i : ℂ)⁻¹) (show (s i : ℂ) • (vx f w (some i)^2 * p) ∈
      W (vx f w) (k+2) from he.symm ▸ sub_mem mem (lin_mem f w k h hp _ _))
  rwa [inv_smul_smul₀ hn] at hh
end
end DM.Bez
end

/-! ## BF -/

section
open Module Submodule
namespace DM.Bez
noncomputable section
variable {ι γ : Type} [Fintype ι] [DecidableEq ι] [Fintype γ]

variable (f : γ → Option ι → ℂ) (w : ι → ℂ)
variable (s : ι → ℝ) (H : Option ι → Option ι → ℝ) (t : ℝ)
  (a : Option ι → Option ι → ℝ) (b : Option ι → ℝ)

omit [Fintype γ] in
theorem final_mem (hw : ∀ i, (s i : ℂ) * w i ^ 2 = 1)
    (hf : ∀ j, eqn s H t a b (f j)) {k : ℕ} {p : Space γ ι} (hp : p ∈ W (vx f w) k) :
    ((0 : γ → ℂ), (fun d => quad H (yi w d) + t) * p.2) ∈ W (vx f w) (k+2) := by
  let x := vx f w
  have h := wc_mul x (red_eval f w s H t a b hw hf)
  let l : Space γ ι :=
    (∑ i, ∑ j, (H i j : ℂ) • (x i * (x j * p))) + (t : ℂ) • (x none * (x none * p)) +
    ((fun j => (dot (a none) (f j) + b none) * p.1 j), 0)
  have hl : l ∈ W x (k+2) := by
    apply add_mem _ (lin_mem f w k (h k) hp _ _)
    apply add_mem
    · exact sum_mem fun i _ => sum_mem fun j _ =>
        smul_mem _ _ (h _ _ (h _ _ hp j) i)
    · exact smul_mem _ _ (h _ _ (h _ _ hp none) none)
  have he : l = ((0 : γ → ℂ), (fun d => quad H (yi w d) + t) * p.2) := by
    ext1
    · funext r
      have ee := congrArg (fun z => z * p.1 r) (hf r).2
      simp only [l, x, vx, Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Prod.fst_mul,
        Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, Pi.zero_apply]
      simp only [quad, add_mul, Finset.sum_mul, sq, mul_assoc,zero_mul] at ee
      simpa only [add_mul, add_assoc] using ee
    · funext d
      simp [l, x, vx, quad, Prod.snd_sum, Finset.sum_apply, Finset.sum_mul, add_mul, mul_assoc,
        show yi w d none = 1 from rfl]
  rw [← he]
  exact hl

theorem bound (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hg : ∀ y, direction s y → quad H y + (t : ℂ) ≠ 0)
    (inj : Function.Injective f) (hf : ∀ j, eqn s H t a b (f j)) :
    Fintype.card γ ≤ 2 ^ (Fintype.card ι + 1) := by
  let u (i : ι) : ℂ := if s i = 1 then 1 else Complex.I
  have hw (i : ι) : (s i : ℂ) * u i ^ 2 = 1 := by
    rcases hs i with h|h <;> norm_num [u,h,Complex.I_sq]
  have hn (i : ι) : u i ≠ 0 := by
    intro e
    simpa [e] using hw i
  have hd (d : Cube ι) : direction s (yi u d) := by
    refine ⟨rfl, fun i => ?_⟩
    simp only [yi, bit]
    split <;> simpa using hw i
  have hred := red_eval f u s H t a b hw hf
  refine count (vx f u) hred inj fun k => ?_
  refine rank_lower _ k hn _ (fun d => hg _ (hd d)) ?_
  rintro ⟨A,hA⟩
  change A.card < k at hA
  obtain ⟨l,rfl⟩ : ∃ l, k = l+1 := ⟨k-1, by omega⟩
  have hm := final_mem f u s H t a b hw hf (col_mem (vx f u) (a := A) (k := l) (by omega))
  have he : (col (vx f u) l A).2 = wal u A := by
    funext d
    simp [col, wal, vx, Prod.snd_prod, Finset.prod_apply, yi]
  rw [he] at hm
  exact hm

theorem all_real (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hg : ∀ y, direction s y → quad H y + (t : ℂ) ≠ 0)
    (hm : many s H t a b) (x : Option ι → ℂ) (hx : eqn s H t a b x) :
    ∀ i, (x i).im = 0 := by
  obtain ⟨F, hF, hr, hp⟩ := hm
  intro i
  by_contra h
  let G : Option (Fin (2^(Fintype.card ι+1))) → Option ι → ℂ := fun j => Option.elim j x F
  have hne (j) : F j ≠ x := by intro e; exact h (e ▸ hr j i)
  have hi : Function.Injective G := by
    rintro (_|j) (_|l) e
    · rfl
    · exact (hne l e.symm).elim
    · exact (hne j e).elim
    · exact congrArg some (hF e)
  have he : ∀ j, eqn s H t a b (G j) := by
    rintro (_|j)
    · exact hx
    · exact hp j
  have hu := bound G s H t a b hs hg hi he
  rw [Fintype.card_option, Fintype.card_fin] at hu
  exact Nat.not_succ_le_self _ hu
end
end DM.Bez
end

/-! ## Transfer -/

section
namespace DM
open OMA.S_finance_martingale_transport_support MvPolynomial
noncomputable section
variable {ι : Type} [Fintype ι] {d : ℕ}

private lemma aff_rows_t (e : Option ι ≃ Fin d) (p : MvPolynomial (Fin d) ℝ)
    (hp : p.totalDegree ≤ 1) :
    ∃ (a : Option ι → ℝ) (b : ℝ), ∀ y : Fin d → ℝ,
      (↑(eval y p) : ℂ) = dot a (fun i => y (e i)) + b := by
  classical
  have hmon (m : Fin d →₀ ℕ) (hm : m ∈ p.support) :
      ∃ (a : Option ι → ℝ) (b : ℝ), ∀ y : Fin d → ℝ,
        (↑(eval y (monomial m (coeff m p))) : ℂ) = dot a (fun i => y (e i)) + b := by
    have hd : m.sum (fun _ j => j) ≤ 1 := (Finset.le_sup hm).trans hp
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hd
    by_cases hz : ∀ i, m i = 0
    · have h0 : m = 0 := by ext i; exact hz i
      subst m
      exact ⟨0,coeff 0 p,fun y => by simp [monomial_zero', dot]⟩
    push Not at hz
    obtain ⟨i,hi⟩ := hz
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hd
    have ho : m = Finsupp.single i 1 := by
      ext j
      by_cases hj : j = i
      · subst j
        rw [Finsupp.single_eq_same]
        omega
      · rw [Finsupp.single_eq_of_ne hj]
        have hle : m j ≤ ∑ k ∈ Finset.univ.erase i, m k :=
          Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (by simp [hj])
        omega
    subst m
    refine ⟨Pi.single (e.symm i) (coeff (Finsupp.single i 1) p),0,fun y => ?_⟩
    rw [eval_monomial, Finsupp.prod_single_index (by simp), dot, Finset.sum_eq_single (e.symm i)]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  choose! a b hab using hmon
  refine ⟨fun j => ∑ m ∈ p.support, a m j, ∑ m ∈ p.support, b m, ?_⟩
  intro y
  conv_lhs => rw [p.as_sum]
  simp only [map_sum, Complex.ofReal_sum, dot, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := p.support), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m hm => hab m hm y

private def base_t (s : ι → ℝ) (H : Option ι → Option ι → ℝ)
    (t : ℝ) (e : Option ι ≃ Fin d) : Option ι → MvPolynomial (Fin d) ℝ
  | some i => C (s i) * (X (e (some i))) ^ 2 - (X (e none))^2
  | none => (∑ i, ∑ j, C (H i j) * (X (e i) * X (e j))) + C t * (X (e none))^2

private lemma homogeneous_t (s : ι → ℝ) (H : Option ι → Option ι → ℝ)
    (t : ℝ) (e : Option ι ≃ Fin d) (i : Option ι) : (base_t s H t e i).IsHomogeneous 2 := by
  have hs (j : Fin d) : ((X j : MvPolynomial (Fin d) ℝ)^2).IsHomogeneous 2 :=
    (isHomogeneous_X ℝ j).pow 2
  cases i with
  | some i => exact ((hs _).C_mul _).sub (hs _)
  | none =>
    refine IsHomogeneous.add ?_ ((hs _).C_mul _)
    refine IsHomogeneous.sum _ _ _ fun i _ => IsHomogeneous.sum _ _ _ fun j _ => ?_
    exact ((isHomogeneous_X ℝ _).mul (isHomogeneous_X ℝ _)).C_mul _

private lemma zero_t (s : ι → ℝ) (H : Option ι → Option ι → ℝ) (t : ℝ)
    (e : Option ι ≃ Fin d) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hgood : ∀ y, direction s y → quad H y + (t : ℂ) ≠ 0) (z : Fin d → ℂ)
    (hz : ∀ i, aeval z (base_t s H t e i) = 0) : z = 0 := by
  have h1 (i : ι) : (s i : ℂ) * (z (e (some i)))^2 - (z (e none))^2 = 0 := by
    simpa [base_t, Complex.coe_algebraMap] using hz (some i)
  have h2 : quad H (z ∘ e) + t * (z (e none))^2 = 0 := by
    simpa [base_t, quad, Complex.coe_algebraMap, mul_assoc] using hz none
  by_cases h0 : z (e none) = 0
  · funext j
    obtain ⟨i,rfl⟩ := e.surjective j
    cases i with
    | none => exact h0
    | some i =>
      rcases hs i with h | h <;> simpa [h0, h] using h1 i
  let y := fun i => z (e i) / z (e none)
  have dy : direction s y := by
    refine ⟨div_self h0, fun i => ?_⟩
    unfold y
    rw [div_pow, ← mul_div_assoc, (sub_eq_zero.mp (h1 i)), div_self (pow_ne_zero _ h0)]
  have he : quad H y = quad H (z ∘ e) / (z (e none))^2 := by
    simp only [quad, y, Finset.sum_div, Function.comp_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    field_simp
  exfalso
  apply hgood _ dy
  rw [he, div_add' _ _ _ (pow_ne_zero _ h0), h2, zero_div]

theorem transfer (h : claim) (s : ι → ℝ) (H : Option ι → Option ι → ℝ)
    (t : ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hgood : ∀ y, direction s y → quad H y + (t : ℂ) ≠ 0) :
    ∃ a b, many s H t a b := by
  classical
  let n := Fintype.card ι + 1
  let e : Option ι ≃ Fin n := Fintype.equivFinOfCardEq (Fintype.card_option)
  let Q := fun j => base_t s H t e (e.symm j)
  have hQ : ∀ i, (Q i).IsHomogeneous 2 := fun _ => homogeneous_t _ _ _ _ _
  have hzero : ∀ z : Fin n → ℂ, (∀ i, aeval z (Q i) = 0) → z = 0 := by
    intro z hz
    apply zero_t s H t e hs hgood z
    intro i
    simpa [Q] using hz (e i)
  obtain ⟨P,hP,hcard,_⟩ := h n (Nat.succ_pos _) Q hQ hzero
  choose a b hab using fun i => aff_rows_t e (P (e i)) (hP (e i))
  let S := solutions fun i => Q i + P i
  have hnat : S.encard = ↑(2^n : ℕ) := by simpa [S] using hcard
  let _ := (Set.finite_of_encard_eq_coe hnat).fintype
  have hcount : Fintype.card S = 2 ^ n := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_def, hnat, ENat.toNat_natCast]
  let w : Fin (2^n) ≃ S := (Fintype.equivFinOfCardEq hcount).symm
  let x := fun j i => ((w j).val (e i) : ℂ)
  refine ⟨a,b,x,?_,?_,?_⟩
  · intro j k he
    apply w.injective
    apply Subtype.ext
    funext i
    obtain ⟨l,rfl⟩ := e.surjective i
    exact Complex.ofReal_injective (congrFun he l)
  · intro j i
    exact Complex.ofReal_im _
  intro j
  have hj (i : Option ι) : (↑(eval (w j).val (base_t s H t e i)) : ℂ) +
      (dot (a i) (x j) + b i) = 0 := by
    have hp : eval (w j).val (Q (e i) + P (e i)) = 0 := (w j).property (e i)
    rw [map_add] at hp
    simpa only [Q, Equiv.symm_apply_apply, Complex.ofReal_add, hab, Complex.ofReal_zero]
      using congrArg Complex.ofReal hp
  constructor
  · intro i
    simpa [base_t, x, ← add_assoc] using hj (some i)
  · simpa [base_t, quad, x, ← add_assoc, mul_assoc] using hj none

end
end DM
end

/-! ## Normal -/

section
namespace DM
open Filter Topology
noncomputable section
variable {ι : Type} [Fintype ι]

private def vC (r : Option ι → ℝ) : Option ι → ℂ := fun i => r i

private lemma dot_shift_n (a r : Option ι → ℝ) (y : Option ι → ℂ) :
    dot a (y + vC r) = dot a y + (↑(∑ i, a i * r i) : ℂ) := by
  simp only [dot, Pi.add_apply, vC, Complex.ofReal_sum, Complex.ofReal_mul,
    mul_add, Finset.sum_add_distrib]

private lemma dot_add_n (a b : Option ι → ℝ) (y : Option ι → ℂ) :
    dot (a + b) y = dot a y + dot b y := by
  simp only [dot, Pi.add_apply, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]

private lemma dot_single_n [DecidableEq ι] (i : Option ι) (x : ℝ) (y : Option ι → ℂ) :
    dot (Pi.single i x) y = x * y i := by
  classical
  unfold dot
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

private def grad_n (H : Option ι → Option ι → ℝ) (r : Option ι → ℝ) :
    Option ι → ℝ := fun i => ∑ j, 2 * H i j * r j

private lemma quad_shift_n (H : Option ι → Option ι → ℝ)
    (hH : ∀ i j, H i j = H j i) (r : Option ι → ℝ) (y : Option ι → ℂ) :
    quad H (y + vC r) = quad H y + dot (grad_n H r) y +
      (↑(∑ i, ∑ j, H i j * r i * r j) : ℂ) := by
  let M : Option ι → Option ι → ℂ := fun i j => H i j * y i * r j
  have hM : (∑ i, ∑ j, M i j) = ∑ i, ∑ j, M j i := Finset.sum_comm
  have hG : dot (grad_n H r) y = (∑ i, ∑ j, M i j) + (∑ i, ∑ j, M j i) := by
    rw [← hM]
    simp only [dot, grad_n, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold M
    ring
  rw [hG]
  simp only [quad, Pi.add_apply, vC, Complex.ofReal_sum, Complex.ofReal_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold M
  rw [hH j i]
  ring

private lemma remove_diag_n (s : ι → ℝ) (H : Option ι → Option ι → ℝ)
    (u : ι) (hs : ∀ i, s i = 1 ∨ s i = -1) (hH : ∀ i j, H i j = H j i)
    (t : ℝ) {a : Option ι → Option ι → ℝ} {b : Option ι → ℝ} (hm : many s H t a b) :
    ∃ a' b', many s H t a' b' ∧ (∀ i, a' (some i) (some i) = 0) ∧ a' (some u) none = 0 := by
  classical
  let r : Option ι → ℝ := fun
    | none => a (some u) none / 2
    | some i => -(s i * a (some i) (some i)) / 2
  let a' : Option ι → Option ι → ℝ := fun
    | none => a none + grad_n H r + Pi.single none (2*t*r none)
    | some i => a (some i) + Pi.single (some i) (2*s i*r (some i)) +
      Pi.single none (-2*r none)
  let b' : Option ι → ℝ := fun
    | none => b none + (∑ j, a none j * r j) +
      (∑ i, ∑ j, H i j * r i * r j) + t * r none ^ 2
    | some i => b (some i) + (∑ j, a (some i) j * r j) + s i*r (some i)^2 - r none^2
  refine ⟨a', b', ?_, ?_, ?_⟩
  · obtain ⟨x, hx, hre, heq⟩ := hm
    refine ⟨fun j => x j - vC r, fun i j hij => hx (sub_left_inj.mp hij), ?_, ?_⟩
    · intro j i
      simp [vC, hre]
    intro j
    let y := x j - vC r
    have h := heq j
    rw [show x j = y + vC r by simp [y]] at h
    change eqn s H t a' b' y
    constructor
    · intro i
      have hh := h.1 i
      rw [dot_shift_n] at hh
      simp only [Pi.add_apply, vC] at hh
      simp only [a', b', dot_add_n, dot_single_n, Complex.ofReal_add, Complex.ofReal_sub,
        Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_neg]
      linear_combination hh
    · have hh := h.2
      rw [quad_shift_n H hH, dot_shift_n] at hh
      simp only [Pi.add_apply, vC] at hh
      simp only [a', b', dot_add_n, dot_single_n, Complex.ofReal_add, Complex.ofReal_mul,
        Complex.ofReal_pow, Complex.ofReal_ofNat]
      linear_combination hh
  · intro i
    rcases hs i with hi | hi <;> simp [a', r, hi] <;> ring
  · simp [a', r]
    ring

private lemma many_nonzero_n {s : ι → ℝ} {H : Option ι → Option ι → ℝ}
    (u : ι) (hs : ∀ i, s i = 1 ∨ s i = -1) (hu : s u = -1)
    {t : ℝ} {a : Option ι → Option ι → ℝ} {b : Option ι → ℝ} (hm : many s H t a b) :
    ¬ (a = 0 ∧ b = 0) := by
  rintro ⟨rfl,rfl⟩
  obtain ⟨x,hx,hre,heq⟩ := hm
  have hz : ∀ j, x j = 0 := by
    intro j
    have hh := congrArg Complex.re ((heq j).1 u)
    simp [hu, dot, pow_two, hre] at hh
    have h0 : x j none = 0 := by
      apply Complex.ext
      · simp only [Complex.zero_re]
        nlinarith [sq_nonneg (x j (some u)).re]
      · exact hre j _
    funext i
    cases i with
    | none => exact h0
    | some i =>
        have hi := (heq j).1 i
        rcases hs i with h | h <;> simpa [h, h0, dot] using hi
  have h2 : 1 < 2 ^ (Fintype.card ι + 1) := by
    exact one_lt_pow₀ (by decide) (Nat.succ_ne_zero _)
  have hn := hx ((hz ⟨0, by omega⟩).trans (hz ⟨1, h2⟩).symm)
  exact Nat.zero_ne_one (congrArg Fin.val hn)

private lemma many_rescale_n {s : ι → ℝ} {H : Option ι → Option ι → ℝ}
    {t : ℝ} {a : Option ι → Option ι → ℝ} {b : Option ι → ℝ} (hm : many s H t a b)
    (d : ℝ) (hd : d ≠ 0) : many s H t (d • a) ((d^2) • b) := by
  obtain ⟨x, hx, hre, heq⟩ := hm
  refine ⟨fun j i => d * x j i, ?_, ?_, ?_⟩
  · intro i j hij
    apply hx
    funext k
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hd) (congrFun hij k)
  · intro i k
    simp [hre]
  intro j
  have hdot (i : Option ι) :
      dot ((d • a) i) (fun k => d * x j k) = (d : ℂ)^2 * dot (a i) (x j) := by
    simp only [dot, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hquad : quad H (fun k => d * x j k) = (d : ℂ)^2 * quad H (x j) := by
    simp only [quad, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  constructor
  · intro i
    rw [hdot, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow]
    linear_combination (d : ℂ)^2 * (heq j).1 i
  · rw [hquad, hdot, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow]
    linear_combination (d : ℂ)^2 * (heq j).2

private lemma scale_norm_n {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] (a : E) (b : F) (hn : ¬ (a = 0 ∧ b = 0)) :
    ∃ d : ℝ, d ≠ 0 ∧ ‖(d • a, (d^2) • b)‖ = 1 := by
  let m := max ‖a‖ (Real.sqrt ‖b‖)
  have hm : 0 < m := by
    by_cases h : a = 0
    · have hb : b ≠ 0 := fun hb => hn ⟨h,hb⟩
      exact lt_of_lt_of_le (Real.sqrt_pos.2 (norm_pos_iff.mpr hb)) (le_max_right _ _)
    exact lt_of_lt_of_le (norm_pos_iff.mpr h) (le_max_left _ _)
  refine ⟨m⁻¹, inv_ne_zero hm.ne', ?_⟩
  rw [Prod.norm_def]
  dsimp only
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hm).le,
    Real.norm_of_nonneg (sq_nonneg _)]
  have ha : ‖a‖ ≤ m := le_max_left _ _
  have hb : ‖b‖ ≤ m^2 := by
    rw [← Real.sq_sqrt (norm_nonneg b)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) _
  apply le_antisymm
  · apply max_le
    · rw [← div_eq_inv_mul, div_le_iff₀ hm, one_mul]
      exact ha
    rw [inv_pow, ← div_eq_inv_mul, div_le_iff₀ (by positivity), one_mul]
    exact hb
  rcases le_total ‖a‖ (Real.sqrt ‖b‖) with h | h
  · apply le_max_of_le_right
    have he : m^2 = ‖b‖ := by rw [show m = _ from max_eq_right h, Real.sq_sqrt (norm_nonneg _)]
    rw [inv_pow, he, inv_mul_cancel₀ (by rw [← he]; positivity)]
  · apply le_max_of_le_left
    rw [← show m = _ from max_eq_left h, inv_mul_cancel₀ hm.ne']

private lemma normal_single_n (s : ι → ℝ) (H : Option ι → Option ι → ℝ)
    (u : ι) (hs : ∀ i, s i = 1 ∨ s i = -1) (hH : ∀ i j, H i j = H j i)
    (hu : s u = -1) (t : ℝ) (ht : 0 < t) (hm : ∃ a b, many s H t a b) :
    ∃ x : (Option ι → Option ι → ℝ) × (Option ι → ℝ),
      ‖x‖ = 1 ∧ (∀ i, x.1 (some i) (some i) = 0) ∧ x.1 (some u) none = 0 ∧
      many s H t (t • x.1) (t • x.2) := by
  obtain ⟨a₀,b₀,h₀⟩ := hm
  obtain ⟨a,b,h,hdiag,hfirst⟩ := remove_diag_n s H u hs hH t h₀
  have hneq := many_nonzero_n u hs hu h
  have hn : ¬ (t⁻¹ • a = 0 ∧ t⁻¹ • b = 0) := by
    simpa [smul_eq_zero, ht.ne'] using hneq
  obtain ⟨d,hd,hnorm⟩ := scale_norm_n _ _ hn
  refine ⟨(d • t⁻¹ • a, (d^2) • t⁻¹ • b), hnorm, ?_, ?_, ?_⟩
  · intro i
    simp [hdiag]
  · simp [hfirst]
  · dsimp only
    rw [smul_comm t d, smul_inv_smul₀ ht.ne', smul_comm t (d^2), smul_inv_smul₀ ht.ne']
    exact many_rescale_n h d hd

theorem normalize (s : ι → ℝ) (H : Option ι → Option ι → ℝ)
    (u : ι) (hs : ∀ i, s i = 1 ∨ s i = -1) (hH : ∀ i j, H i j = H j i)
    (hu : s u = -1) (tp : ℕ → ℝ) (_htp : Tendsto tp atTop (𝓝 0)) (hpp : ∀ n, 0 < tp n)
    (hm : ∀ n, ∃ a b, many s H (tp n) a b) :
    ∃ (r : ℕ → ℕ) (a : ℕ → Option ι → Option ι → ℝ) (b : ℕ → Option ι → ℝ)
      (A : Option ι → Option ι → ℝ) (B : Option ι → ℝ),
      StrictMono r ∧ Tendsto a atTop (𝓝 A) ∧ Tendsto b atTop (𝓝 B) ∧
      (∀ i, A (some i) (some i) = 0) ∧ A (some u) none = 0 ∧
      ¬(A = 0 ∧ B = 0) ∧ ∀ n, many s H (tp (r n)) (tp (r n) • a n) (tp (r n) • b n) := by
  choose x hx using fun n => normal_single_n s H u hs hH hu (tp n) (hpp n) (hm n)
  have hmem : ∀ n, x n ∈ Metric.sphere 0 1 := by
    intro n
    simpa [Metric.mem_sphere] using (hx n).1
  obtain ⟨⟨A,B⟩, hAB, r, hr, hl⟩ := (isCompact_sphere _ _).tendsto_subseq hmem
  have ha := hl.fst_nhds
  have hb := hl.snd_nhds
  refine ⟨r, fun n => (x (r n)).1, fun n => (x (r n)).2, A, B, hr, ha, hb,
    ?_, ?_, ?_, fun n => (hx (r n)).2.2.2⟩
  · intro i
    apply tendsto_nhds_unique ((ha.apply_nhds (some i)).apply_nhds (some i))
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => ((hx (r n)).2.1 i).symm)
  · apply tendsto_nhds_unique ((ha.apply_nhds (some u)).apply_nhds none)
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hx (r n)).2.2.1.symm)
  · rintro ⟨rfl,rfl⟩
    simp [Prod.norm_def] at hAB

end
end DM
end

/-! ## Good -/

section
namespace DM
open Filter Topology
variable {ι : Type} [Fintype ι]

theorem goodSeq (s : ι → ℝ) (H : Option ι → Option ι → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 0) ∧ (∀ n, 0 < t n) ∧
      ∀ n y, direction s y → quad H y + (t n : ℂ) ≠ 0 := by
  let D : Set ℂ := {1, -1, Complex.I, -Complex.I}
  have hD : D.Finite := by unfold D; simp
  have hfin : {y | direction s y}.Finite := by
    apply (Set.Finite.pi' (t := fun _ : Option ι => D) (fun _ => hD)).subset
    intro y hy j
    change direction s y at hy
    cases j with
    | none => simp [D, hy.1]
    | some i =>
      have e := hy.2 i
      rcases hs i with hp | hm
      · have e1 : y (some i)^2 = (1 : ℂ)^2 := by simpa [hp] using e
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp e1 with h|h <;> simp [D,h]
      · have ei : y (some i)^2 = Complex.I^2 := by
          rw [Complex.I_sq]
          simpa [hm, neg_eq_iff_eq_neg] using e
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp ei with h|h <;> simp [D,h]
  let f : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hf : Tendsto f atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp : ∀ n, 0 < f n := by intro n; unfold f; positivity
  have ev : ∀ᶠ n in atTop, ∀ y ∈ {y | direction s y}, quad H y + (f n : ℂ) ≠ 0 := by
    apply hfin.eventually_all.mpr
    intro y _
    by_cases h0 : quad H y = 0
    · exact Eventually.of_forall fun n => by
        rw [h0, zero_add]
        exact_mod_cast (hp n).ne'
    · have tc : Tendsto (fun n => (f n : ℂ)) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp hf
      exact (tc.const_add (quad H y)).eventually_ne (by simpa using h0)
  obtain ⟨N,hN⟩ := eventually_atTop.1 ev
  have tt : Tendsto (fun n : ℕ => n + N) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n N) tendsto_id
  exact ⟨fun n => f (n+N), hf.comp tt, fun n => hp _, fun n => hN _ (Nat.le_add_left N n)⟩

private theorem rescale_quad (H : Option ι → Option ι → ℝ) (K : ℂ) (y : Option ι → ℂ) :
    quad H (fun j => y j / K) = quad H y / K^2 := by
  simp only [quad, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem rescale_dot (a : Option ι → Option ι → ℝ) (t : ℝ) (K : ℂ)
    (y : Option ι → ℂ) (i : Option ι) :
    dot ((t • a) i) (fun j => y j / K) = t * dot (a i) y / K := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem realFiber (s : ι → ℝ) (H : Option ι → Option ι → ℝ) (t : ℝ)
    (a : Option ι → Option ι → ℝ) (b : Option ι → ℝ)
    (hg : ∀ y, direction s y → quad H y + (t : ℂ) ≠ 0)
    (h : ∀ x, eqn s H t (t • a) (t • b) x → ∀ i, (x i).im = 0) :
    ∀ K y, fiber s H t a b K y → ∀ i, (y i).im = 0 := by
  intro K y hf i
  have hn : K ≠ 0 := by
    intro e
    subst K
    have hd : direction s y := ⟨hf.1, fun j => by simpa [sub_eq_zero] using hf.2.1 j⟩
    exact hg y hd (by simpa using hf.2.2)
  have hr : ∀ j, (y j / K).im = 0 := by
    apply h (fun j => y j / K)
    constructor
    · intro j
      simp only [rescale_dot, hf.1]
      simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
      field_simp
      linear_combination hf.2.1 j
    · simp only [rescale_quad, hf.1, rescale_dot]
      simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
      field_simp
      linear_combination hf.2.2
  have he : y i = (y i / K) / (y none / K) := by rw [hf.1]; field_simp
  rw [he, Complex.div_im, hr, hr]
  simp

end DM
end

/-! ## AnalyticLimit -/

section
namespace DM
open Filter Topology Metric

/-- Compactness turns joint eventual properties into uniform eventual properties. -/
private theorem compact_eventually {P : ℕ → ℂ → Prop} {S : Set ℂ} (hs : IsCompact S)
    (h : ∀ z ∈ S, ∀ᶠ w : ℕ × ℂ in atTop ×ˢ 𝓝 z, P w.1 w.2) :
    ∀ᶠ n in atTop, ∀ z ∈ S, P n z := by
  refine hs.induction_on (p := fun T => ∀ᶠ n in atTop, ∀ z ∈ T, P n z) ?_ ?_ ?_ ?_
  · simp
  · exact fun _ _ sst ht => ht.mono fun _ hn z hz => hn z (sst hz)
  · exact fun _ _ ht hu => (ht.and hu).mono fun _ hn z hz =>
      hz.elim (hn.1 z) (hn.2 z)
  · intro z hz
    obtain ⟨p, hp, q, hq, hpq⟩ := eventually_prod_iff.mp (h z hz)
    exact ⟨{x | q x}, mem_nhdsWithin_of_mem_nhds hq, hp.mono (fun _ hn _ hw => hpq hn hw)⟩

private theorem quadratic_root {a b : ℂ} (h : ¬ (a = 0 ∧ b = 0)) :
    ∃ z : ℂ, 1 + z * a + z ^ 2 * b = 0 := by
  by_cases hb : b = 0
  · have ha : a ≠ 0 := fun ha => h ⟨ha,hb⟩
    exact ⟨-a⁻¹, by simp [hb, ha]⟩
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (a ^ 2 - 4 * b) (by decide : 0 < 2)
  refine ⟨(x - a) / (2*b), ?_⟩
  field_simp
  linear_combination hx

/-- If holomorphic nonvanishing functions on growing disks converge locally uniformly to a
quadratic with constant term one, both other coefficients vanish. -/
theorem analytic_limit {a b : ℂ} (F : ℕ → ℂ → ℂ)
    (hF : ∀ z : ℂ, ∀ᶠ w : ℕ × ℂ in atTop ×ˢ 𝓝 z,
      DifferentiableAt ℂ (F w.1) w.2 ∧ F w.1 w.2 ≠ 0)
    (ht : ∀ z : ℂ, Tendsto (fun w : ℕ × ℂ => F w.1 w.2) (atTop ×ˢ 𝓝 z)
      (𝓝 (1 + z * a + z ^ 2 * b))) : a = 0 ∧ b = 0 := by
  by_contra h
  obtain ⟨z,hz⟩ := quadratic_root h
  let r := dist (-(a/b) - z) z + 1
  have hr : 0 < r := by unfold r; positivity
  let f : ℂ → ℂ := fun w => 1 + w * a + w ^ 2 * b
  have hfree : ∀ w ∈ sphere z r, f w ≠ 0 := by
    intro w hw hw0
    have hwz : w - z ≠ 0 := sub_ne_zero.mpr <| by
      intro he
      rw [mem_sphere, he, dist_self] at hw
      exact hr.ne hw
    have hmul : (w - z) * (a + (w + z) * b) = 0 := by
      unfold f at hw0
      linear_combination hw0 - hz
    have hab := (mul_eq_zero.mp hmul).resolve_left hwz
    have hb : b ≠ 0 := by
      intro h0
      exact h ⟨by simpa [h0] using hab, h0⟩
    have he : w = -(a/b) - z := by field_simp; linear_combination hab
    rw [mem_sphere, he] at hw
    exact (lt_add_one _).ne hw
  have hc : Continuous f := by unfold f; fun_prop
  obtain ⟨M, hM⟩ := (isCompact_sphere z r).bddAbove_image (hc.continuousOn.inv₀ hfree).norm
  have hbdy : ∀ᶠ n in atTop, ∀ w ∈ sphere z r, ‖(F n w)⁻¹‖ < M+1 := by
    refine compact_eventually (isCompact_sphere _ _) ?_
    intro w hw
    have ht' : Tendsto (fun u : ℕ × ℂ => F u.1 u.2) (atTop ×ˢ 𝓝 w) (𝓝 (f w)) := ht w
    exact ((ht'.inv₀ (hfree w hw)).norm).eventually
      (gt_mem_nhds (lt_of_le_of_lt (hM ⟨w, hw, rfl⟩) (lt_add_one _)))
  have htop : ∀ᶠ n in atTop, ‖F n z‖ * (M+1) < 1 := by
    have tl : Tendsto (fun n : ℕ => F n z) atTop (𝓝 0) := by
      rw [← hz]
      exact (ht z).comp (tendsto_id.prodMk tendsto_const_nhds)
    exact (tl.norm.mul_const (M+1)).eventually (gt_mem_nhds (by simp))
  have hcl := compact_eventually (P := fun n w => DifferentiableAt ℂ (F n) w ∧ F n w ≠ 0)
    (isCompact_closedBall z r) (fun w _ => hF w)
  obtain ⟨n,hn,hb,htopn⟩ := (hcl.and (hbdy.and htop)).exists
  have hd : DifferentiableOn ℂ (F n)⁻¹ (closure (ball z r)) := by
    rw [closure_ball _ hr.ne']
    exact fun w hw => ((hn w hw).1.inv (hn w hw).2).differentiableWithinAt
  have hm : ‖(F n z)⁻¹‖ ≤ M+1 := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball) hd.diffContOnCl
    · rw [frontier_ball _ hr.ne']
      exact fun w hw => (hb w hw).le
    · exact subset_closure (mem_ball_self hr)
  have hnz := (hn z (mem_closedBall_self hr.le)).2
  have hle := mul_le_mul_of_nonneg_left hm (norm_nonneg (F n z))
  rw [← norm_mul, mul_inv_cancel₀ hnz, norm_one] at hle
  exact htopn.not_ge hle

end DM
end

/-! ## AnalyticIft -/

section
namespace DM
open Filter Topology

abbrev LocalE (ι : Type) := (ι → ι → ℂ) × (ι → ℂ)

variable {ι : Type} [Fintype ι]

private theorem mul_fderiv_zero {f g : LocalE ι → ℂ}
    (hf : DifferentiableAt ℂ f 0) (hg : DifferentiableAt ℂ g 0)
    (ef : f 0 = 0) (eg : g 0 = 0) :
    HasFDerivAt (fun x => f x * g x) (0 : LocalE ι →L[ℂ] ℂ) 0 := by
  have h := hf.hasFDerivAt.fun_mul hg.hasFDerivAt
  have hz : f 0 • fderiv ℂ g 0 + g 0 • fderiv ℂ f 0 = (0 : LocalE ι →L[ℂ] ℂ) := by
    apply ContinuousLinearMap.ext
    intro v
    simp [ef, eg]
  rw [hz] at h
  exact h

/-- Invert the diagonal system in all small perturbations simultaneously. -/
theorem diag_inverse (d : ι → ℂ) :
    ∃ U : LocalE ι → (ι → ℂ), U 0 = 0 ∧ ContinuousAt U 0 ∧
      ∀ᶠ x in 𝓝 (0 : LocalE ι), DifferentiableAt ℂ U x ∧
        ∀ i, U x i + d i * (U x i * U x i) + ∑ j, x.1 i j * U x j = x.2 i := by
  let R : LocalE ι → (ι → ℂ) := fun x i => d i * (x.2 i * x.2 i) + ∑ j, x.1 i j * x.2 j
  let G : LocalE ι → LocalE ι := fun x => x + (0, R x)
  have hR : HasFDerivAt R (0 : LocalE ι →L[ℂ] (ι → ℂ)) 0 := by
    rw [hasFDerivAt_pi']
    intro i
    have ha := mul_fderiv_zero (ι := ι) (f := fun x => x.2 i) (g := fun x => x.2 i)
      (by fun_prop) (by fun_prop) rfl rfl
    have hb : ∀ j ∈ (Finset.univ : Finset ι), HasFDerivAt
        (fun x : LocalE ι => x.1 i j * x.2 j) (0 : LocalE ι →L[ℂ] ℂ) 0 := by
      intro j _
      exact mul_fderiv_zero (f := fun x => x.1 i j) (g := fun x => x.2 j)
        (by fun_prop) (by fun_prop) rfl rfl
    convert (ha.const_mul (d i)).fun_add (HasFDerivAt.fun_sum hb) using 1
    apply ContinuousLinearMap.ext
    intro v
    simp
  have hG : HasFDerivAt G (ContinuousLinearEquiv.refl ℂ (LocalE ι)).toContinuousLinearMap 0 := by
    have hh := (hasFDerivAt_const (𝕜 := ℂ) (0 : ι → ι → ℂ) (0 : (LocalE ι))).prodMk hR
    convert (hasFDerivAt_id (𝕜 := ℂ) (0 : LocalE ι)).fun_add hh using 1 <;> try rfl
    apply ContinuousLinearMap.ext
    intro v
    simp
  have hc : ContDiffAt ℂ 1 G 0 := by
    have cr : ContDiff ℂ 1 R := by rw [contDiff_pi]; intro i; unfold R; fun_prop
    unfold G
    have cr' := cr.contDiffAt (x := 0)
    fun_prop
  have G0 : G 0 = 0 := by ext <;> simp [G,R]
  let V := hc.localInverse hG one_ne_zero
  have vi : V 0 = 0 := by simpa only [G0] using hc.localInverse_apply_image hG one_ne_zero
  have vc : ContDiffAt ℂ 1 V 0 := by simpa only [G0] using hc.to_localInverse hG one_ne_zero
  have vr : ∀ᶠ x in 𝓝 (0 : LocalE ι), G (V x) = x := by
    have hs : HasStrictFDerivAt G (ContinuousLinearEquiv.refl ℂ (LocalE ι)).toContinuousLinearMap 0 :=
      hc.hasStrictFDerivAt' hG one_ne_zero
    have ht : ∀ᶠ x in 𝓝 (G 0), G (V x) = x := hs.eventually_right_inverse
    rwa [G0] at ht
  refine ⟨fun x => (V x).2, by dsimp only; rw [vi]; rfl, vc.continuousAt.snd, ?_⟩
  filter_upwards [vr, vc.eventually (by simp)] with x hx hcx
  refine ⟨(hcx.differentiableAt one_ne_zero).snd, ?_⟩
  intro i
  have h1 : (V x).1 = x.1 := by simpa [G] using congrArg Prod.fst hx
  simpa [G, R, h1, add_assoc] using congrFun (congrArg Prod.snd hx) i

end DM
end

/-! ## AnalyticBranch -/

section
namespace DM
open Filter Topology

variable {ι : Type} [Fintype ι]

def pert (a : Option ι → Option ι → ℝ) (b : Option ι → ℝ)
    (K : ℂ) (y : Option ι → ℂ) (i : Option ι) : ℂ := K * dot (a i) y + K^2 * b i

theorem pert_tendsto {a : ℕ → Option ι → Option ι → ℝ} {b : ℕ → Option ι → ℝ}
    {A : Option ι → Option ι → ℝ} {B : Option ι → ℝ}
    (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B)) {k : ℂ}
    {Y : ℕ × ℂ → Option ι → ℂ} {y : Option ι → ℂ}
    (hY : Tendsto Y (atTop ×ˢ 𝓝 k) (𝓝 y)) (i : Option ι) :
    Tendsto (fun w : ℕ × ℂ => pert (a w.1) (b w.1) w.2 (Y w) i)
      (atTop ×ˢ 𝓝 k) (𝓝 (pert A B k y i)) := by
  unfold pert dot
  refine (tendsto_snd.mul (tendsto_finsetSum _ (fun j _ => ?_))).add
    ((tendsto_snd.pow 2).mul ((Complex.continuous_ofReal.tendsto _).comp
      ((tendsto_pi_nhds.mp hb i).comp tendsto_fst)))
  exact ((Complex.continuous_ofReal.tendsto _).comp
    ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ha i) j).comp tendsto_fst)).mul
     (tendsto_pi_nhds.mp hY j)

private def shift (y : Option ι → ℂ) (u : ι → ℂ) : Option ι → ℂ
  | none => y none
  | some i => y (some i) + u i

private theorem dot_shift (a : Option ι → ℝ) (y : Option ι → ℂ) (u : ι → ℂ) :
    dot a (shift y u) = dot a y + ∑ j, a (some j) * u j := by
  simp only [dot, Fintype.sum_option, shift, mul_add, Finset.sum_add_distrib, add_assoc]

private noncomputable def param (y : Option ι → ℂ) (t : ℝ) (a : Option ι → Option ι → ℝ)
    (b : Option ι → ℝ) (K : ℂ) : LocalE ι :=
  (fun i j => y (some i) / 2 * t * K * a (some i) (some j),
   fun i => -(y (some i) / 2 * t * pert a b K y (some i)))

private theorem shift_solves {s : ι → ℝ} {y : Option ι → ℂ} (hy : direction s y)
    (t : ℝ) (a : Option ι → Option ι → ℝ) (b : Option ι → ℝ) (K : ℂ)
    (u : ι → ℂ) (i : ι)
    (hu : u i + (s i * y (some i) / 2) * (u i * u i) +
          ∑ j, (param y t a b K).1 i j * u j = (param y t a b K).2 i) :
    (s i : ℂ) * shift y u (some i) ^ 2 - 1 + t * pert a b K (shift y u) (some i) = 0 := by
  have hm : (∑ j, (param y t a b K).1 i j * u j) =
      y (some i) / 2 * t * K * (∑ j, (a (some i) (some j) : ℂ) * u j) := by
    simp only [param, Finset.mul_sum, mul_assoc]
  rw [hm] at hu
  have ht : u i + (s i * y (some i) / 2) * (u i * u i) +
      y (some i) / 2 * t * pert a b K (shift y u) (some i) = 0 := by
    unfold pert
    rw [dot_shift]
    simp only [param, pert] at hu
    linear_combination hu
  rw [shift]
  linear_combination 2 * s i * y (some i) * ht +
    (1 - (s i : ℂ) * u i ^ 2 - t * pert a b K (shift y u) (some i)) * hy.2 i

theorem analytic_branch (s : ι → ℝ) (t : ℕ → ℝ)
    (a : ℕ → Option ι → Option ι → ℝ) (b : ℕ → Option ι → ℝ)
    (A : Option ι → Option ι → ℝ) (B : Option ι → ℝ)
    (ht : Tendsto t atTop (𝓝 0)) (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B))
    (y : Option ι → ℂ) (hy : direction s y) :
    ∃ Y : ℕ → ℂ → Option ι → ℂ, ∀ k : ℂ,
      Tendsto (fun w : ℕ × ℂ => Y w.1 w.2) (atTop ×ˢ 𝓝 k) (𝓝 y) ∧
      ∀ᶠ w : ℕ × ℂ in atTop ×ˢ 𝓝 k, DifferentiableAt ℂ (Y w.1) w.2 ∧
        Y w.1 w.2 none = 1 ∧ ∀ i, (s i : ℂ) * Y w.1 w.2 (some i) ^ 2 - 1 +
          t w.1 * pert (a w.1) (b w.1) w.2 (Y w.1 w.2) (some i) = 0 := by
  obtain ⟨U,hU,hc,hsol⟩ := diag_inverse (fun i => s i * y (some i) / 2)
  let P := fun n => param y (t n) (a n) (b n)
  refine ⟨fun n z => shift y (U (P n z)), fun k => ?_⟩
  have htk : Tendsto (fun w : ℕ × ℂ => (t w.1 : ℂ)) (atTop ×ˢ 𝓝 k) (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp
      (ht.comp (tendsto_fst (g := 𝓝 k)))
  have hP : Tendsto (fun w : ℕ × ℂ => P w.1 w.2) (atTop ×ˢ 𝓝 k) (𝓝 0) := by
    change Tendsto _ _ (𝓝 ((0 : ι → ι → ℂ), (0 : ι → ℂ)))
    apply Tendsto.prodMk_nhds
    · refine tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr fun j => ?_)
      have hai : Tendsto (fun w : ℕ × ℂ => (a w.1 (some i) (some j) : ℂ))
          (atTop ×ˢ 𝓝 k) (𝓝 (A (some i) (some j))) :=
        (Complex.continuous_ofReal.tendsto _).comp
          ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ha (some i)) (some j)).comp tendsto_fst)
      simpa [P, param] using (((htk.const_mul (y (some i) / 2)).mul tendsto_snd).mul hai)
    · refine tendsto_pi_nhds.mpr (fun i => ?_)
      simpa [P,param] using ((htk.const_mul (y (some i) / 2)).mul
        (pert_tendsto ha hb (k := k) (y := y) tendsto_const_nhds (some i))).neg
  constructor
  · have hUP := hc.tendsto.comp hP
    rw [hU] at hUP
    apply tendsto_pi_nhds.mpr
    rintro (_ | i)
    · exact tendsto_const_nhds
    · simpa [shift] using (tendsto_pi_nhds.mp hUP i).const_add (y (some i))
  · filter_upwards [hP.eventually hsol] with w hw
    refine ⟨?_, hy.1, fun i => shift_solves hy _ _ _ _ _ i (hw.2 i)⟩
    have hpf : DifferentiableAt ℂ (P w.1) w.2 := by unfold P param pert; fun_prop
    have hu := hw.1.comp w.2 hpf
    apply differentiableAt_pi.mpr
    rintro (_ | i)
    · exact differentiableAt_const _
    · exact (differentiableAt_pi.mp hu i).const_add _

end DM
end

/-! ## AnalyticPolar -/

section
namespace DM
open Filter Topology
variable {ι : Type} [Fintype ι]

private theorem dot_sym (H : Option ι → Option ι → ℝ) (symm : ∀ i j, H i j = H j i)
    (x y : Option ι → ℂ) :
    (∑ i, x i * dot (H i) y) = ∑ i, y i * dot (H i) x := by
  simp only [dot, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [symm j i]
  ring

private theorem dot_quad (H : Option ι → Option ι → ℝ) (y : Option ι → ℂ) :
    quad H y = ∑ i, y i * dot (H i) y := by
  simp only [quad, dot, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem polar_quad (H : Option ι → Option ι → ℝ) (symm : ∀ i j, H i j = H j i)
    (x y : Option ι → ℂ) (hy : quad H y = 0) (hn : x none = y none) (t : ℂ) :
    quad H x / t = ∑ i : ι, ((x (some i) - y (some i)) / t) *
      (dot (H (some i)) x + dot (H (some i)) y) := by
  have h : quad H x = ∑ i, (x i - y i) * (dot (H i) x + dot (H i) y) := by
    simp only [sub_mul, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [← dot_quad H y, hy, ← dot_quad H x, dot_sym H symm x y]
    ring
  rw [h, Fintype.sum_option, hn, sub_self, zero_mul, zero_add, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem quotient_limit_aux (s y c : ℂ) (hy : s * y ^ 2 = 1) :
    s * (y + y) ≠ 0 ∧ -c / (s * (y + y)) = -(y * c) / 2 := by
  have hm : y * (s * (y + y)) = 2 := by linear_combination 2 * hy
  have hn : s * (y + y) ≠ 0 := fun h => by rw [h, mul_zero] at hm; norm_num at hm
  refine ⟨hn, (div_eq_iff hn).mpr ?_⟩
  linear_combination c / 2 * hm

theorem quotient_limit (s : ι → ℝ) (t : ℕ → ℝ)
    (a : ℕ → Option ι → Option ι → ℝ) (b : ℕ → Option ι → ℝ)
    (A : Option ι → Option ι → ℝ) (B : Option ι → ℝ)
    (hp : ∀ n, 0 < t n) (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B))
    (y : Option ι → ℂ) (hy : direction s y)
    (k : ℂ) (Y : ℕ × ℂ → Option ι → ℂ)
    (hY : Tendsto Y (atTop ×ˢ 𝓝 k) (𝓝 y)) (i : ι)
    (he : ∀ᶠ w : ℕ × ℂ in atTop ×ˢ 𝓝 k, (s i : ℂ) * Y w (some i) ^ 2 - 1 +
          t w.1 * pert (a w.1) (b w.1) w.2 (Y w) (some i) = 0) :
    Tendsto (fun w => (Y w (some i) - y (some i)) / t w.1) (atTop ×ˢ 𝓝 k)
      (𝓝 (-(y (some i) * pert A B k y (some i)) / 2)) := by
  obtain ⟨hne,hlim⟩ := quotient_limit_aux _ _ (pert A B k y (some i)) (hy.2 i)
  have hden := ((tendsto_pi_nhds.mp hY (some i)).add_const (y (some i))).const_mul (s i : ℂ)
  rw [← hlim]
  refine (((pert_tendsto ha hb hY (some i)).neg).div hden hne).congr' ?_
  filter_upwards [he, hden.eventually_ne hne] with w hw hwne
  have ht : (t w.1 : ℂ) ≠ 0 := by exact_mod_cast (hp w.1).ne'
  simp only [Pi.div_apply]
  rw [div_eq_div_iff hwne ht]
  linear_combination hy.2 i - hw

end DM
end

/-! ## Analytic -/

section
namespace DM
open Filter Topology
variable {ι : Type} [Fintype ι]

private theorem first_variation (H : Option ι → Option ι → ℝ)
    (A : Option ι → Option ι → ℝ) (B : Option ι → ℝ) (y : Option ι → ℂ) (k : ℂ) :
    (∑ i : ι, (-(y (some i) * pert A B k y (some i)) / 2) *
       (dot (H (some i)) y + dot (H (some i)) y)) + (1 + pert A B k y none)
      = 1 + k * lhs H y (fun i => dot (A i) y) + k^2 * lhs H y (fun i => (B i : ℂ)) := by
  simp only [pert, lhs, mul_sub, Finset.mul_sum]
  have h : (∑ i : ι, (-(y (some i) * (k * dot (A (some i)) y + k^2 * B (some i))) / 2) *
        (dot (H (some i)) y + dot (H (some i)) y)) =
      - (∑ i : ι, k * (y (some i) * dot (H (some i)) y * dot (A (some i)) y)) -
        ∑ i : ι, k^2 * (y (some i) * dot (H (some i)) y * B (some i)) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h]
  ring

omit [Fintype ι] in
private theorem imaginary_branch {s : ι → ℝ} {y : Option ι → ℂ} (hy : direction s y)
    (u : ι) (hu : s u = -1) : (y (some u)).im ≠ 0 := by
  intro hi
  have hs := congrArg Complex.re (hy.2 u)
  simp [hu, pow_two, Complex.mul_re, hi] at hs
  nlinarith [sq_nonneg (y (some u)).re]

/-- All-real fibers force both coefficients of the limiting equation on any nonreal branch
to vanish. The holomorphic functions used here are the final equation divided by t. -/
theorem obstruction {ι : Type} [Fintype ι] (s : ι → ℝ) (H : Option ι → Option ι → ℝ)
    (symm : ∀ i j, H i j = H j i) (t : ℕ → ℝ)
    (a : ℕ → Option ι → Option ι → ℝ) (b : ℕ → Option ι → ℝ)
    (A : Option ι → Option ι → ℝ) (B : Option ι → ℝ)
    (ht : Tendsto t atTop (𝓝 0)) (hp : ∀ n, 0 < t n)
    (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B))
    (hreal : ∀ n K y, fiber s H (t n) (a n) (b n) K y → ∀ i, (y i).im = 0)
    (u : ι) (hu : s u = -1) (y : Option ι → ℂ) (hy : direction s y)
    (hq : quad H y = 0) :
    lhs H y (fun i => dot (A i) y) = 0 ∧ lhs H y (fun i => (B i : ℂ)) = 0 := by
  obtain ⟨Y,hY⟩ := analytic_branch s t a b A B ht ha hb y hy
  let F : ℕ → ℂ → ℂ := fun n K => quad H (Y n K) / t n +
    (1 + pert (a n) (b n) K (Y n K) none)
  apply analytic_limit F
  · intro k
    have hi := (Complex.continuous_im.tendsto _).comp
      (tendsto_pi_nhds.mp (hY k).1 (some u))
    filter_upwards [(hY k).2, hi.eventually_ne (imaginary_branch hy u hu)] with w hw hwne
    constructor
    · have hdiff := hw.1
      unfold F quad pert dot
      fun_prop
    · intro he
      apply hwne
      apply hreal w.1 w.2 (Y w.1 w.2) _ (some u)
      refine ⟨hw.2.1, hw.2.2, ?_⟩
      have ht' : (t w.1 : ℂ) ≠ 0 := by exact_mod_cast (hp w.1).ne'
      unfold F pert at he
      field_simp at he
      linear_combination he
  · intro k
    rw [← first_variation]
    have hdot : ∀ i, Tendsto (fun w : ℕ × ℂ => dot (H i) (Y w.1 w.2))
        (atTop ×ˢ 𝓝 k) (𝓝 (dot (H i) y)) := by
      intro i
      unfold dot
      exact tendsto_finsetSum _ fun j _ =>
        (tendsto_pi_nhds.mp (hY k).1 j).const_mul _
    have hquot := fun i => quotient_limit s t a b A B hp ha hb y hy k _ (hY k).1 i
      ((hY k).2.mono fun _ hw => hw.2.2 i)
    have hpol := tendsto_finsetSum Finset.univ (fun i _ =>
      (hquot i).mul ((hdot (some i)).add_const (dot (H (some i)) y)))
    have hlast := (pert_tendsto ha hb (hY k).1 none).const_add 1
    apply (hpol.add hlast).congr'
    filter_upwards [(hY k).2] with w hw
    unfold F
    rw [polar_quad H symm _ y hq (hw.2.1.trans hy.1.symm)]

end DM
end

/-! ## RankPack -/

section
namespace DM.Atlas

def ns (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => ns f n + f n

def tests (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && tests f n

lemma tested {f : ℕ → Bool} {n : ℕ} (h : tests f n = true) (i : ℕ) (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [tests, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl | hl
    · exact ih h.2 hl
    · exact hl.symm ▸ h.1

lemma ns_sum (f : ℕ → ℕ) (n : ℕ) : ns f n = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp [ns]
  | succ n ih => rw [ns, ih, Fin.sum_univ_castSucc]; rfl

def dig (t j : ℕ) : ℕ := (t / 1024^j) % 1024

lemma dig_sum {n : ℕ} (f : Fin n → ℕ) (hb : ∀ i, f i < 1024) (j : Fin n) :
    dig (∑ i, f i * 1024^i.val) j.val = f j := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, ← mul_assoc, ← Finset.sum_mul]
    induction j using Fin.cases with
    | zero =>
      simp only [dig, Fin.val_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_right]
      exact Nat.mod_eq_of_lt (hb _)
    | succ j =>
      change dig _ (j.val + 1) = _
      rw [dig, pow_succ', ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_right _ _ (by decide : 0 < 1024), Nat.div_eq_of_lt (hb _), zero_add]
      exact ih (fun i => f i.succ) (fun i => hb _) j

def mod3 (x : ℤ) : ℕ := (x % 3).toNat

lemma mod3_lt (x : ℤ) : mod3 x < 3 := by
  unfold mod3
  omega

lemma mod3_cast (x : ℤ) : (mod3 x : ZMod 3) = (x : ZMod 3) := by
  have e := congrArg (Int.castRingHom (ZMod 3)) (Int.emod_add_mul_ediv x 3)
  simp only [Int.coe_castRingHom, Int.cast_add, Int.cast_mul, Int.cast_ofNat] at e
  have h : (3 : ZMod 3) = 0 := by decide
  rw [h, zero_mul, add_zero] at e
  rw [mod3, ← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (3 : ℤ) ≠ 0))]
  exact e

def coeff (v k : ℕ) := (v / 3^k) % 3

def packed (R : ℕ → ℕ → ℤ) (n i : ℕ) :=
  ns (fun j => mod3 (R i j) * 1024^j) n

def checkInv (n : ℕ) (P V : ℕ → ℕ) (i : ℕ) : Bool :=
  let t := ns (fun k => coeff (V i) k * P k) n
  tests (fun j => dig t j % 3 == if i == j then 1 else 0) n

lemma full {n : ℕ} (hn : n ≤ 200) (R : ℕ → ℕ → ℤ) (P V : ℕ → ℕ)
    (hp : ∀ i : Fin n, P i = packed R n i)
    (hc : ∀ i : Fin n, checkInv n P V i = true)
    (v : Fin n → ℝ) (hv : ∀ i : Fin n, (∑ j : Fin n, (R i j : ℝ) * v j) = 0) : v = 0 := by
  let M : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => R i j
  let N : Matrix (Fin n) (Fin n) (ZMod 3) := Matrix.of fun i j => ↑(coeff (V i) j)
  have hl : N * (Int.castRingHom (ZMod 3)).mapMatrix M = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    let C := fun l : Fin n => ∑ k : Fin n, coeff (V i) k * mod3 (R k l)
    have hbound (l : Fin n) : C l < 1024 := by
      have e : C l ≤ n * 4 := by
        simpa only [Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
          (Finset.sum_le_card_nsmul Finset.univ (fun k : Fin n => coeff (V i) k * mod3 (R k l)) 4
            (fun k _ => Nat.mul_le_mul (by unfold coeff; omega : coeff (V i) k ≤ 2)
              (Nat.le_of_lt_succ (mod3_lt _))))
      omega
    have eq : ns (fun k => coeff (V i) k * P k) n = ∑ l, C l * 1024^l.val := by
      rw [ns_sum]
      simp only [hp, packed, ns_sum, C, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    have e := tested (hc i) j.val j.isLt
    simp only [eq, dig_sum C hbound, beq_iff_eq] at e
    have e' := congrArg (Nat.cast : ℕ → ZMod 3) e
    have em : ((C j % 3 : ℕ) : ZMod 3) = ↑(C j) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_mod _ _)
    rw [em] at e'
    simp only [C, Nat.cast_sum, Nat.cast_mul, mod3_cast, Fin.val_inj] at e'
    simp only [N, M, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Int.coe_castRingHom]
    simpa only [apply_ite (Nat.cast : ℕ → ZMod 3), Nat.cast_one, Nat.cast_zero] using e'
  have hm := Matrix.det_ne_zero_of_left_inverse hl
  rw [← RingHom.map_det] at hm
  have hz : M.det ≠ 0 := fun h => hm (by rw [h, map_zero])
  have hu : IsUnit ((Int.castRingHom ℝ).mapMatrix M) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det, isUnit_iff_ne_zero]
    change (↑M.det : ℝ) ≠ 0
    exact_mod_cast hz
  apply Matrix.mulVec_injective_of_isUnit hu
  rw [Matrix.mulVec_zero]
  funext i
  exact hv i

end DM.Atlas
end

/-! ## RankData -/

section
namespace DM.Atlas

def hdata : ℕ := 475499327432707841248661887413568661270568953219341745317961207028819511431912023595375377480460641305

def labels (i : ℕ) : ℕ :=
  (if i < 91 then (if i < 45 then (if i < 22 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 0 else 1) else (if i < 3 then 2 else (if i < 4 then 3 else 4))) else (if i < 8 then (if i < 6 then 5 else (if i < 7 then 6 else 7)) else (if i < 9 then 8 else (if i < 10 then 9 else 10)))) else (if i < 16 then (if i < 13 then (if i < 12 then 11 else 12) else (if i < 14 then 57 else (if i < 15 then 77 else 389))) else (if i < 19 then (if i < 17 then 525 else (if i < 18 then 557 else 601)) else (if i < 20 then 645 else (if i < 21 then 845 else 1069))))) else (if i < 33 then (if i < 27 then (if i < 24 then (if i < 23 then 1157 else 1605) else (if i < 25 then 1825 else (if i < 26 then 2061 else 2181))) else (if i < 30 then (if i < 28 then 2361 else (if i < 29 then 2413 else 2637)) else (if i < 31 then 2829 else (if i < 32 then 2861 else 3373)))) else (if i < 39 then (if i < 36 then (if i < 34 then 3685 else (if i < 35 then 3705 else 3937)) else (if i < 37 then 3969 else (if i < 38 then 4477 else 4733))) else (if i < 42 then (if i < 40 then 5681 else (if i < 41 then 5693 else 5717)) else (if i < 43 then 5737 else (if i < 44 then 5749 else 5769)))))) else (if i < 68 then (if i < 56 then (if i < 50 then (if i < 47 then (if i < 46 then 5909 else 5929) else (if i < 48 then 6517 else (if i < 49 then 6537 else 6741))) else (if i < 53 then (if i < 51 then 6793 else (if i < 52 then 6953 else 6985)) else (if i < 54 then 7005 else (if i < 55 then 7285 else 7465)))) else (if i < 62 then (if i < 59 then (if i < 57 then 7477 else (if i < 58 then 7517 else 8233)) else (if i < 60 then 8265 else (if i < 61 then 8285 else 8533))) else (if i < 65 then (if i < 63 then 8585 else (if i < 64 then 8821 else 9233)) else (if i < 66 then 9597 else (if i < 67 then 9749 else 9801))))) else (if i < 79 then (if i < 73 then (if i < 70 then (if i < 69 then 9809 else 10121) else (if i < 71 then 10621 else (if i < 72 then 10877 else 11793))) else (if i < 76 then (if i < 74 then 12157 else (if i < 75 then 12321 else 12353)) else (if i < 77 then 12641 else (if i < 78 then 12897 else 13369)))) else (if i < 85 then (if i < 82 then (if i < 80 then 13389 else (if i < 81 then 13657 else 13701)) else (if i < 83 then 13857 else (if i < 84 then 13945 else 14149))) else (if i < 88 then (if i < 86 then 14177 else (if i < 87 then 14405 else 14433)) else (if i < 89 then 14625 else (if i < 90 then 14657 else 14693))))))) else (if i < 136 then (if i < 113 then (if i < 102 then (if i < 96 then (if i < 93 then (if i < 92 then 14713 else 14881) else (if i < 94 then 14913 else (if i < 95 then 14949 else 15373))) else (if i < 99 then (if i < 97 then 15449 else (if i < 98 then 15493 else 15673)) else (if i < 100 then 16001 else (if i < 101 then 58 else 78)))) else (if i < 107 then (if i < 104 then (if i < 103 then 390 else 526) else (if i < 105 then 558 else (if i < 106 then 602 else 646))) else (if i < 110 then (if i < 108 then 846 else (if i < 109 then 1070 else 1158)) else (if i < 111 then 1606 else (if i < 112 then 1826 else 2062))))) else (if i < 124 then (if i < 118 then (if i < 115 then (if i < 114 then 2182 else 2362) else (if i < 116 then 2414 else (if i < 117 then 2638 else 2830))) else (if i < 121 then (if i < 119 then 2862 else (if i < 120 then 3374 else 3686)) else (if i < 122 then 3706 else (if i < 123 then 3938 else 3970)))) else (if i < 130 then (if i < 127 then (if i < 125 then 4478 else (if i < 126 then 4734 else 5682)) else (if i < 128 then 5694 else (if i < 129 then 5718 else 5738))) else (if i < 133 then (if i < 131 then 5750 else (if i < 132 then 5770 else 5910)) else (if i < 134 then 5930 else (if i < 135 then 6518 else 6538)))))) else (if i < 159 then (if i < 147 then (if i < 141 then (if i < 138 then (if i < 137 then 6742 else 6794) else (if i < 139 then 6954 else (if i < 140 then 6986 else 7006))) else (if i < 144 then (if i < 142 then 7286 else (if i < 143 then 7466 else 7478)) else (if i < 145 then 7518 else (if i < 146 then 8234 else 8266)))) else (if i < 153 then (if i < 150 then (if i < 148 then 8286 else (if i < 149 then 8534 else 8586)) else (if i < 151 then 8822 else (if i < 152 then 8842 else 9234))) else (if i < 156 then (if i < 154 then 9598 else (if i < 155 then 9750 else 9802)) else (if i < 157 then 9810 else (if i < 158 then 10122 else 10622))))) else (if i < 170 then (if i < 164 then (if i < 161 then (if i < 160 then 11794 else 12158) else (if i < 162 then 12322 else (if i < 163 then 12354 else 12642))) else (if i < 167 then (if i < 165 then 12898 else (if i < 166 then 13370 else 13390)) else (if i < 168 then 13658 else (if i < 169 then 13702 else 59)))) else (if i < 176 then (if i < 173 then (if i < 171 then 79 else (if i < 172 then 391 else 527)) else (if i < 174 then 559 else (if i < 175 then 1071 else 1607))) else (if i < 179 then (if i < 177 then 2063 else (if i < 178 then 4479 else 5683)) else (if i < 180 then 6519 else (if i < 181 then 60 else 80))))))))

def packData (i : ℕ) : ℕ :=
  (if i < 91 then (if i < 45 then (if i < 22 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 1 else 1427247692705959881058285969449495136382746624) else (if i < 3 then 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376 else (if i < 4 then 2907354897182427562197295231552018137414565442749272241125960796722557152453591693304764202855054262243050086425064711734138406514458624 else 4149515568880992958512407863691161151012446232242436899995657329690652811412908146399707048947103794288197886611300789182395151075411775307886874834113963687061181803401509523685376))) else (if i < 8 then (if i < 6 then 5922386521532855740161817506647119732883018558947359509044845726112560091729648156474603305162988578607512400425457279991804428268870599332596921062626576000993556884845161077691136496092218188572933193945756793025561702170624 else (if i < 7 then 8452712498170643941637436558664265704301557216577944354047371344426782440907597751590676094202515006314790319892114058862117560952042968596008623655407033230534186943984081346699704282822823056848387726531379014466368452684024987821414350380272583623832617294363807973376 else 12064114410120881697684249086315471354100504503497011563593230129923244688987454586741947156276531487416450850028801674329627080999958126358211839195533902044386710183415792069701368078118158360793576698212191168580174892152827542937880954483101341506291035205862448784848059094859987648259778470316291228729945882624)) else (if i < 9 then 17218479456385750618067377696052635483579924745448689921733236816400740691241745619397484537236046173286370919031961587788584927290816661024991609882728717344659503471655990880884679896520055123906467064419056526231345685268240569209892573766037966584735183775739433978714578587782701380797240772477647874555986712746271362892227516205318914435913511141036261376 else (if i < 10 then 24575035076031532940358863281171583396862164147378487942089323084932863705153155551273299050859187979893325543804038430078305262125740610916914468281515728284177656562930325407009649795460549623129347865486683822075371033321613774814250441157764590635478446405722768942801809692339226498418395421557914209354777209846758457620718934602205875948117269489017484345079171921967862732705803577354684039245594624 else 35074662110434038747627587960280857993524015880330828824075798024790963850563322203657080886584969261653150406795437517399294548941469959754171038918004700847889956485329097264486802711583462946536682184340138629451355458264946342525383619389314960644665052551751442335509249173361130355796109709885580674313954210217657847432626760733004753275317192133674703563372783297041993227052663333668509952000175053355529058880434182538386715523683713208549376)))) else (if i < 16 then (if i < 13 then (if i < 12 then 50060230569558135212431628928682526259691134039460815810331716074629761771557983390553818374167023440260324632212760613697929558751778013854201042351643901275191155815322032647169449125057132011174703395922737443048896632527613416545276681598247097983334656149637794735001607176471416597954362144309433769755744215523467898829493072622084478202646418184630056606675288227247150356732873355000701668655288707824182302925356048201426039442593915862206757472935450273141443127305575402191617601306624 else 1329227995784915872903807060280344576) else (if i < 14 then 71518190559698664086989536136636692550696083069906789906310942867295562842455013439819238864309850840197919029929412804991476305862932094804906583837079225004948517592682529508035186276675935537681609819779166189324855907046199141183638289581518536350352761503897692240578181619988438739764710546647528831289796666150805708888278508081406606898877132529032739963685766552116474976896957349025760441768775555484282682836635040177147030472913619224227299887617702047189179072253987425434302328921071551028141719814791021827920862337882399967234 else (if i < 15 then 71518190559698664086989536136636692550696083069906789906310942867295562842455013439819238864309850840197919060322123269671445297850088469404117287432878617742481611887328532014091449771109625380189515019399508069559999391670796876473575422609337521937471265394075832495458161260418610650675899258033574520199270591298765770711671718889206492540205024589596151603453069282500616475397147043952233397252695070081538708696415579721770461192981279372734008255621186452162652765552509001276388890373820224220373805091644762686807538711089280714754 else 71518190559698664148961099934550685029795009720681387498549874322203914364780722424495456103128215331370637760730140533561714510431032522930494186874674932052352665352513085274651541911186188287010490394235446485476909079367815868620479420743956054861164285070229381397315612566333306601631806600632041792013897368276432204556471993299761285315683321252995422744011924502912857681403593867885296958968339241350624133153238154462818955294312854459801490099320837973665162873717603112409190542128658659209116017251284680887681378613142107455488))) else (if i < 19 then (if i < 17 then 71518190559698727545870865200564991147996973463094724358976752693447521703981013748265691414315089801029999180911430906844377240503201445345329602955508410811147748128297696267896152659522707559762037032922327785304978169368545253233262864003118403162079943299439217620380587137804302078571257686855385470683651351871678298747795273570122694896969165947979346741982879459461036718129974999357187041679716332795838564849710016318725830950650714520242384694661190993275120175769738432658796301881083928800226718294578863425877207606787263430656 else (if i < 18 then 71518190559698727545870865200564991147996973463094724358976752736910335817714964830404772501552857754878660651067975618684836820193590847347870481583974540846678298928051265623018877194787075670143307262974622362523910080837312518313936373241059176170613234327198336674468109661002482341872019549797491135627573730932104456699100786355323984455890399246835150245336453333328753146388317628452208619912519312368839743910026934550013316571774690250791548060566778759553794471384829046788044955792935168002543485301704232740619351076792514379776 else 71518190559698727545870865200564991147996973463094724358976752780330664449065449993578321169057408449069809872894872283382054998603486465283261755989129261401667999665920211795351678640235727729819069313229259766335244599635912501621146495183879843346358461751897233190274787076200830396188388447424327784238124348894905179474982157941442190899439239315536812243991149635644652967296670385124792685313291925626582454277798215012077406526305125618944867074531311817436989184575541930268639864011356354890444573730117989077170520313320704049152)) else (if i < 20 then 71518190559698727545870865200564991147996973463094724358976752693447521703981013748265691414315089801030030333469395668035944199048127842984590357365588243192970844516352546649199903819246420675874872854935506314502996251571945896763868234975896998957104684225890206027062610507329431899755402227087462925397154116128215509062195420527870727846868918853933886077789584352864760647741723556088267712576121464708428452490338108181966877645925107742702392512279492083234744201732652427060144928426662892405103676793386658834332588969680321904640 else (if i < 21 then 71518190559698727607842428998478983627095900113869321951215684148355873226306722732941908653133454292202686789606323184467227732681488961149423812118300068298819474685896870242891814362079901014004910543414481191542848484109804871349209621892417403976507963147541307839342491229946911157141688190041163227432380466754952222499247261636270038271810902551170438974646725896421703377251542848676426161054298868896108700149182049296238318316114133243143308775001518668098408527704004271011847257420566798233360056612353534440320082782770045125633 else 71518190559763645981470497599214456186807794382566401000516509311908862698100585871839377452634533728938677039934682340715123954851488524183696701614832093158019376077524269432513157633264991724791341217972799981241665224735089699540590652781748587615640740105733719448414369226914613489236727157079462815982470419407348508495101807271173580537659129070590486706990268729997049520014673117474973582825162758244110919352070641690140034070169458873549624622994509810957411498691212714841890586121427117434717432321801809524463128031681801357314))))) else (if i < 33 then (if i < 27 then (if i < 24 then (if i < 23 then 71518190559763645981470497599214456186807794382566401000516509268446048584366634789700296365396765775090046722336102390066231333706025519820416577396445795504311921665825550458694184257724368802409557216020105336172303229868054483787325008985595794120857029971540549384968124204508081127664259246512180497475374376553931273140815590224987981104482318842661332432666521758867675893917619264123077794681848228612666690920818894922906453434232793977791373825449316229330211039861229261868639595027626636191030002835300047072160531270334063576066 else 71518190559763709440351826663142754784108684775754335453273378123543096049274429533352928477520802528202985198696418323059319057428295579464047791721409607064064129911623808734334992344120036367691789571585815583767161489359396474922677713814404353949232041196002119614540832186279361395853936612899879194337111037604827560984279302598546861470111109723512245661845838475918782061233381423991397278230048763592989748758648979802114907733663074115481087908194843578916749731030730308402810154577977005336014298532380968161526418660127242452992) else (if i < 25 then 71518190559763709502323390461056747263207611426528933045512398503284401759689378551657276751067798657844697052677238972393050005580050018680425382524549876613456830361498489303616861724234033016498419960906064891432690780352429848603836688906010308915608100032777803081065766296252553874929136266876884038051566019183165497551878104642358338341917807378495806455534517369946947396749277332322262122515132827427595866241439012218341480576824553635847910597315376599826707378701027713753060994614736796518351468882483069679005919909075447973889 else (if i < 26 then 71518190626240124035494073816266655929140959189678255363999403890712007674565937591811430524737117300273398815835810168032567620490261515143099699063462175076745366895891582283232744205439540410380691918729399685271038926255882052875665418413580891410229600359269667760756877703127522161777321616741986299815042826519204669637075665595177112519193504220583965959817067304373914376658383130797336031462251266779977486473347532915254911796148401823350315365873183137169835826812835993761909264943509677472701197080781239078849355805851601864706 else 71518190626240124035494073816266655929140959189678255363999403890712007674565937591811430524737117300273429968393774929224134579035187912782360453473498310754369999507047873598931358208952823095878338350067721666254895316148353727854578440731255574268859090206178480003641409337294279932266513466021804071571415670992494153516767652684856730118079086472409345332832442089268349103482112022419778704388066973950445777245063806214518133220695439248637369516122290418236585003551011316052644358453578785503950655875914593076344710337100082316290))) else (if i < 30 then (if i < 28 then 71518190626240124097465637614180648408239885840452852956238424270453313384980886610115778798284113429851310231104799953758678359286899889461933741094245480237947256273685104911368417145372504989518336391924759697284647199879146151984412819980445878525608278506636287776828793550993354442145100759654563366538654833287183011751799715726764778953598736359319575219154469528272075913246826803715641972298409960936088296389941879122877137930684913610795442521920983267837116777476318341441196833539647751984498376179128070050041214324004578394112 else (if i < 29 then 71518190626240124097465637614180648408239885840452852956238424313958530163354400341619347356211194666014099877360363341910327007614830266769565633627391093400028564414377054622022170553694349848831705446357592844958870387143780135866074747909064659987085726864939120120819311167125829611076885046835662291582061216326472705077720125686730232754878403744689999051795849485959506143444973849329297725975304059387527108775611708768449156059927865955228888065961052908436270652922239771609842015288569950568733160661839089204872341819747632939008 else 71518190626240187494375402880194954526441849582866189816756272745809055139473732335464062636861153988054688051281321710156388133325051059686639440504148404391191619622838235282179859782545788611234855345499542527394793216567894987065442378384654590444741437724916082395028418925268740265742633837246074100538055681825875189232908426908128858902987464309576167812686962303891441087869208504035170937700000044080464792093236644179099291628135719059596738395033885441208718116581930946098422726124404304088786947926963638463918013153606417514496)) else (if i < 31 then 71518190626240187556346966678108947005540776233640787408995293125550360849888681353768410910408150117632599436098182185638319625966575948687706122066730410347568428995636936135320367176536231427460338666457160831934594556950438724053806689875757592604769447719570174623917513785698836352064277781981527607185061009145195001257626708350983321616899387707731806424727071490104916837118246864582673710372357335798858074025613057973345807532385334418773858490484184456204796990937314166287312717112454094353465717254543469071509496072597333345281 else (if i < 32 then 71518190626240187556346966678108947005540776233640787408995293169013174963622632435907491997645918071481260906254726897478779205656965350690247000672823827833465178179205318097811786320058517349918548944783088170384125636481272725259666488150585110713709259711575253312774970301438480543735903338659375566733796764790028773118841810437178103749119752456020637365656774400706412540554502803578589126841941481026254669308586007951568322668218374832283760636309097773640068693550212132970580404502573547458622613527074933769841908763657346483201 else 71518190626305105991946599076758412044351597153112416262665555870151081380862242822287651924163024605315556153271287596371080275397296487844757681493394570986174805275200652566188289739738250276976770197976873641714520969526187640030972864014499028291873456010069661710925741128872279984734735880262853494014611535970202953893860231094984123379833437798903857884748469305870029337818139852895033033573735126558600843101568148546054091136826778092192659981097272148128033801197956564129398709990932076388860651293136969715645411255400305524736)))) else (if i < 39 then (if i < 36 then (if i < 34 then 71518190626305169388856364342772718162553560895525753123137919336871084518621002861080912221423200458145965742274714110916803619229896715991094776688695917217910413781620630382554734258816927326224383772145661224965591979805066029930511031070703021048005940534510417654103963226066781273769206477187099505226094120470451866721741628776583601518292071359896368444234229007398549989054633752503355681014357907017999069325897883018859175605159166785323365547355810134376967243855042988728823006738299712621062870382751165344439212837189976064000 else (if i < 35 then 71518190626305169388856364342772718162553560895525753123137919249987941813974860264707830411807214132764355493726918644267630706132641524044997726683583534226524379311500530406909580385739741317899019097971111936978155207544958159347530319822597488264727080265044345765818467522008649560056149708309145462883571948125293892554221740061948803820061130789747945448454193540363723922936217104015863374852610443398122715945372516565467774153099018242957009151285842325696806747214612988955036369930634392250654895519038806790270969117208205066240 else 71518190626305169450827928140686710641652487546300350715376895167312770430345189266198113167989894443107785893262424462662697344230506801240102293455217659268010654063924777120719593238996831529297949284607251538879008623207242753853135920069191095091705801457299374219006884910039471544738639948293019873201987538594590201094218477194054486970573781999466394593019823347621519146669988033484638174754012886018272975832541321005690900471866370876725519812472734530915278914288147990428115859185860897748333940250139972757474185630159385659393)) else (if i < 37 then 71518190626305169450827928140686710641652487546300350715376895210817987249157073776638891144086142565660199950266242623710024573855453568545334706974715185108895557637218196878029801600656473749710484027353926955902363505244500659023708140328855667503369904596646402540520073411242262414906938116912193621967087295365629047805810783060326303967524798590908148916065627954056388234093681169172662376407922450160331446688426077554369182731754031327301854243175910098796952852323179578348090280250749182826939318936017806237821772300124221868033 else (if i < 38 then 71518258698153651417607683875633184557400597011157565689978747717239652887538319182882388676969770276570424662730206446350049238752536469037407516998831103077986938152180827264479485941473646874244611113322753387268404767534107105945830404181180238515066866440546560361445547599126909794753328801808606338049949915465750685263265446039085410236604491084625438152764934736777194516168472303778358920496322862721641409629001388578710776224751580397058426409662972326000869476493352853045892895287367821813757799836695975233817249783951222898688 else 71518258698153714814517449141647490675602560753570902550451111140539327434384887707441648251851727757867885442890252895842880003023157421922444493952329578010399961512008218710638957562823526191285925043474966017858276266283080968649059655877928671490850350612078061925907232465795995007240536152153637535300780386910384620514140965022767554157413472377037836625124320302761342922459377548011055085436472638566679634817108044832071432091077676730707978215550257844581299429784573703125929101852668737561982486030939742876592243817802958372864))) else (if i < 42 then (if i < 40 then 71518258698218696708998410604225254311714426001537432193935541925664101014955175811979905265109341801770346840924736082976700239322791941482309975016153337855951760419895258905801005661250793138464077421676991176096076294219811245028037070064993555081046235941968491880172516803691702651998800730148581666899591456254076925906794343535626024220247399597981278052109468069721293590304256027067836333423630334345521455690491962478029804578311913982540052527558393907278585311043552168681819626688579563921917514592885449929996505696246003924992 else (if i < 41 then 71518258698218696708998410604225254311714426001537432193935541925664101055393469460919453210235674124428547193122831639873404132293619174633977228549257519541181184461724392885033782705509929722093711275507522730921252478265590469274822615135980254437923521583786817226620897741022176388156231415717017682020313910301400729221788159175214255251160870406590049065920441777405790207428931520167527682743312951975689101424925315232322943194286247341634372665828006459506508291453951429712485871673125587409407710981545532470516842634702479163392 else 71518258698218696708998410604225254311714426001537432193935541969084429646305660975153453932613892495961496001966211704926296711855598449895300760505881305050437133991281379958838332582724334972414951356872333685626188255623594245615119504984031678046818510236902544130976733794680306842704985576354899272810325365446827105384253241290484033953561585005831393321319223382488120481123628073384706395727055666518503435724530776203466176223311686160990344312542373071985030022193838057126272897251219981706189732142970631366571968044735936856064)) else (if i < 43 then 71518258698218696708998410604225254311714426001537432193935541969084429605867290196216244514444725609571840438600573438717862699153991152156845794289879985842187077181960816992701589840280954434535052960607879466067581227759152863657655099259226211949372212597128506287929746883795996063904253529100081969294432788915253734091644185109055616399727564542227127851500783928474228117920572976562988465521543976081343907006565759268052843754636044914896525944666293264014631143948528996489856959106469491263476082905984658546828339890337097973760 else (if i < 44 then 71518258698218696708998410604225254311714426001537432193935541882201286901221186164841993441350156566055988887349674256298131705373394350064435749998605094750073893846545013796957071847266375515592804437624561543248723413944096993589205359959506366731805191643862719388285498872507655024606057652015473138643121793039523036378897494592669666779883903749619683861413717380755133337883197989903717201948757211488361114007736965786452209633639060996147936931988026135507313158978717082879829296778862022082519543376951199513075845128810177495040 else 71518258698218696708998410604225254311714426001537432193935541882201286901221186164841993441350156566055957765243838805350743992983581437742942356123844720579074493607510409281936635571833078499250656680338290200624658682975078116040711575743274604515623546393057238263791799741269553075702472493578617080437257562683447836889563638890170951466965792464968041607404289191195889001123112172736930713551855167499489283725362970710062625940294297313856334803353479484319949889203649295993545534198232277597137219418821317210981286376118671114240)))))) else (if i < 68 then (if i < 56 then (if i < 50 then (if i < 47 then (if i < 46 then 71518258698218696770969974402139246790813352652312029786174473424035183833270932609194158642121570269384511317655581330517409011923638261214747869718774933922587879105154213573656530732345582705820690848723508934869655704808718267166814228662894854757646448656674843482813308268702873710872113022058440823962787175429821704745424722754865723745917147634549141741499685185771758531006847444617167642058179985346804421839205781652282811562066236062716329026631818307420689808872358866748623857235941401131854942643015011127922690385531540342785 else 71518258698218696770969974402139246790813352652312029786174473424035183792832561830256949223952403382994855693445103289384826761079761103559314839416400210263977614861775719058226407221198467174190559382355677955845811258387474602300047088779761733910727585121689939046943001467079281864611494155704590528923885799987930282988470907582956929734414478424778788740077583485496680458219872076550388054726284983415192049954235384773708806943546667928343571659357137258473564831458262974430272644069076341827909930822267137287154590752868408493057) else (if i < 48 then 71518258764695111366112221555263147935845627066235854307923668647766988846696008539296606887936511089708592791623637565725233259036774370343011532858527403296669810544219439835605777236525358292482502595045037673527156470875679065652696480796088431036291306676514346368851698682999689312312195942669370682586008345105303515273255470125837028199296179788511877354122340399554407882617452803692301374619402281053738231549875544197280374481258074472147223450136083535694189740273187223785014984130995894711131088954398459172502634036615666728960 else (if i < 49 then 71518258764695111366112221555263147935845627066235854307923668647766988846696008539296606887936511089708561669517802114777845546646961458021518138983767029084038641823416755196195987297661049614355919163894706122892245867244275085617496498999224284684644933032810722594871362576278714202818454087987871091604210407521669202660315657394807871871645109072919375478101385791596038650148365655325362897328199717030799547544109606939343302697484492542694037563608870521279227346034189472569023461383220477123099805774785733602607248307313774166016 else 71518258764695174763021986821277454054047590808649191168350547105893738930980774673378302690387121489273492478979430148827627954136073790227949300119566994619834934462538893461356272436638570817073789678523003857674238771543196287456507066159589212136980152844097812705513302592113020674873120125161076918293770769115017022088083117049016130950684321197880965263851686952825103347399463607137484054755146228388404870052020809589996337578640589133765229255323529908103146591393705088626692885880346193408460083376493733222811087262228741619712))) else (if i < 53 then (if i < 51 then 71518258764695174763021986821277454054047590808649191168350547019010596185896299863066842199123385559367954242257057249252075235264056778075590895782188484511864928178266931535303861735586656673746477069038019040673411465034177682084697834035365938397602555630343252025459957386936718376562789821749344750524408786182479015282128075138151506475916694280071876131619503752662959142836601422422667330605021557395104550481590544890508044381060254497083668670486672615069444572365191465406679981664161433811566477315378039738180875573414556860416 else (if i < 52 then 71518258764695174824993550619191446533146517459423788760589478560844493077507675528481797981725632376370652609170152596949116272120868749082490766379206389286673895203650650667184724993980361911274877643847797585679087042513518859441658160364334880798116162663748140639480131337294766480134646207185242031290447744329662977632190415112115525150171673008217009843202250909723667472017043703420571043982813981434637341917125001888681448628639853703056991081153446435305703040695759852664450572708200135971922327222153558143772911374533609391105 else 71518258764695174824993550619191446533146517459423788760589478473918947708222008847743059437941750050540641790107109751950777489300074433962707017904247336951181357336350566211303037903453503962401332948376559239703259325790527871122509360022364865332957436970917665300872140050858238092377437228917876124399142671800258488317888745879886315654842161988481882749242356687549811949725877889977354228328681959726960859925581621744840383998921476826565405658828885138299539806786382365718481090843811241914488624502737943657392223269245433152513)) else (if i < 54 then 71518258764695174824993550619191446533146517459423788760589478473918947708222008847743059437941750050540641820499820216630746481287230808561917721477717671191532324071867094851784501154304238874411107903229264313831522587574372886035172814307959628710623157382177724346051769191765062371795458175181042419890574154663977152173024897626164850628124856780281739701750578206329384642977596546510765392404269159019462799777710525304685023934741239363422465617153452115163905118837499189955164497917049413559636984592408391786093926927679591810049 else (if i < 55 then 71518258764760093198621619219926919092858411728218737180033806952073283260014944718542934676889722132575016388270827727695156372319010836129683025146631910854685824142996646932660637905524363832922254164400337628419006168312347967819822377162575647825678662813703603249325214325835202512349350889350700639455814834052021746492078871546243693750418398221683374672801320508161052774341157035858222665314967811890641024683110852340916757129081839859374379279604929510602407006935074993123908598717913029145657774573761223577421578070888483390466 else 71518258764760093260593183017840911571957338378993334772272827418740134339715560417586021494220600588046707908756726460890997204152149433119567471434041789355698594354619963523899201439150282210574816878896319704114771039371669837291562999616179884671264196764448990316889964250175252472553485911919195786548490936508966201343524566905749161689966665321311379541375915058532411120018016413259150514024654131077389837206428156104874394402850486662375973988262156793252685426254737966164043695843860983445515995143159448074832522034755076620288)))) else (if i < 62 then (if i < 59 then (if i < 57 then 71518258764760093260593183017840911571957338378993334772272827331814588970429893736847282950436718262216728272644358841764194371863437890238255180920216515704013316883064535318915361887906925703590092307037900068294079810035303459281633882788869512144883372538649265807578241423251018074274669583311360359329011895884641936162451496214030373523609337086619673539895243893771552046177023400572867923531148721456084970513802764163508537191272359673946200725872357379896383503110360751818445755473088862138501486698803602849275705412528493297664 else (if i < 58 then 71518258764760093260593183017840911571957338378993334772272827331814588970429893736847282950436718262216697120086394080572627413318511492598994426532553071260557023222836407708498977599474159142390815491137811249714641734182076790144117181721492212318855321508362124638035633135792512552818866946966378546182753503396421659117195623853191304636950210274061271580495286573435276140551631731901271837770448468525673959362723160271773407002401691559618294650600320976042446087144384679663733250972432152463726190406306469170610391741229168590848 else 71587964337605627181091491805116208818922503792018167010194934284835853608146620144809546045234610476129678509654941464665920483277089045476815760386815330953738680028311891389455447284866345148977107153866799007724968268209743603437911416016723315956275629338442627977328844506353459173055760725491763638065962303519771506468854337088413448707939879573646202992272294296764957847885696563628850700875477696954520426886183007155903176530126195932820814517982953378447609926107149748150676276883810262939290183210191286626489117420289831995394)) else (if i < 60 then 71587964337605627181091491805116208818922503792018167010194934241373080862786994797830351349191974037920484590639352307245692912365743043838970142399746243572534485244730503334561725150528258701044894783751854653379410506949865310551786540349014528596480523737571961346504227228699588330086696132723523265492437951088182790838721627639865453925251744726549325043297026401497786490225694670882998763917578980511110430751841097689907175631427579859710446764499273671372349112469117786475092483479356623565113959059115867205264409390103805298690 else (if i < 61 then 71587964337605627181091491805116208818922503792018167010194934241373080862786994797830351349191974037920484560246641842565723920378586669239759438893394046981084923357769536871974178074903770384093945167471802943375898394370664297599979255083516381266371151518372341405569000760788502087860049204575322907623997348030753018257023267957096648866338000240603548557405565166002920751248155411543955046097476256956575052677750655723863625281079778068067094246462805272166201450775648485715386630244418285066901937268897953804096219841888034752514 else 71587964337605627243063055603030201298021430442792764602433954664619561942762761033541172371301753001632062476812471885570638039867391237445307763132618478581274699500449187147111479965743290648826630197791063850950875783525431938510285545694161345505285958874160054933331749841150968946110500811333063092323855759223733035262540578651165227118975841165261511463255751861629978848433341009024765619709744307835640099745425975085828760093260375327913919953126258836272515041517428991559375374909221289641402484038028372280977197184962961342464))) else (if i < 65 then (if i < 63 then 71587964337605627243063055603030201298021430442792764602433954621114386573201943816134699622738970167498395975456212782727624405007267932840036801075086986621449377982395238740282397617156474918489774568825123168323542197964061100520953254469311213333424301989329475074697274609332274734944144999549208119388679466936049503329222788580299045162732797030007311662388039477529733649990769014831949539407764310050496516379924827646036025764751067259156279863692120299856440720784982637280288089685384938419688163886550607317271743138925916454912 else (if i < 64 then 71587964337605690639972820869044507416223394185206101462951803096470128327694789541482983461316010725701742643134188623497977474668449816144014989344267346629735577455511836155777001704715961101982323309447353268813655066862403126290503363997053391365353654140934505905216108516659872283714759453537273997946196185321735078466212685155317664162407925077198393866803799615851110091111208030476424309328618040740401946826911260081588983725973906361637894808702279137006654563535158864191754445979538513902520675510295920119243598566202451951616 else 71587964337670609075572453267693972455034317628127853929696067014341815531716454278029719789561691662455145298175849468740644336277596601826737110721733290195746230800642330116729076911371557365869947198622154523132268177762802121204952031173175764960417373685324616519145970162485337679526787674817335079489275679017151350981108913370883821901990146625836579998732543447868335458970591099767834423082373645845547307708414770430906177904839637220289717247138730676458431632805956105905682115708166014412205094284193800267308623664567332897794)) else (if i < 66 then 71587964337670609137544017065607964934133244278902451521934998556133268349875609344981923028631744076916550724365366825177303358464110089030316853506452431575358043114757498998795177448116244594015599818560695345591424372854654786899991234454070385922948475969457951107452201295949885387691030089837168958821677859458829771692274696829626701370312416140112556108671428644067242671050835797181253096476157050372177741467533463414201000863375019549111502232999539321522505184584762930680265041124864590745002856030253162568196208970264672731136 else (if i < 67 then 71587964337670672534453782331622271052335208021315788382361876883956547098163709154518157617440400109775145686058268367392331525392377923913502038587619188590213995377509461864312344113812424115759720023326400895155165413612784592050809285347174268137450402809036648902310016194150229601378379084446825347095784614506645377940176618931291870812089959548819924164504370397471945439295916042193432029062390165815237951351308440193905221161251677058546648511913209444707636963762680395910062645155704645852941065910256861065807131625035829084160 else 71587964337670672534453782331622271052335208021315788382361876840493774393242454586476172339566930557955607391253157251104686205324909079931089450902924824909251833319074648449238099154052464923913124309865170401941485336762802182523819893538182488162592985343834477994163622900011088742189482750254316147009787667070349627219475237473587448608475615770955746752727722018482199578377976459547439470621201773404866977005209605638926033782680293260710040712308396462125028687698269061087671445788791199456001979764903717563034597510025805037568))))) else (if i < 79 then (if i < 73 then (if i < 70 then (if i < 69 then 71587964337670672534453782331622271052335208021315788382361876840493774393242454586476172339566930557955576238695192489968457306185498922584812580911340207222642038559795940651934625589504532593328340455144705163886835015234950881852219861005032653908898361427439347332845194530270696042069958041678129306135013587234402481986074632681120593033563678610417339526484939018337487868267719747155023753956151713806967040411918021909296038716037508203440061284262513420665803298624048956677947431575477638038726762735529074253564025666348777472000 else 71587964337670672596425346129536263531434134672090385974600808295402125915568163571152389578385295049064494500391378890140430190600294430627678140013113220019331754149697101756191281406584191363704263388399324816439578843607330390730308850037949183515538374800392678376057625786563122692568889604499796215835268931460456265592166468565795721308725427541005923255165074236355653134140451141061397541334851759079374334770708843646447990495891014078864272363941938258879238687180517033980269889257517591816794934499984963377946090554694055232513) else (if i < 71 then 71587964404147087191567593282660164676466409086014210496350003692942577634550723043169993232215337509076271921141767083181006787432471936988048619007751935833899991412226907278073913162378094672455955750450566312244707099472834333622640521632871647768660703872577518631771383088135709778382413622987692631838124506801530413299616408935691001424148831818811790996619073855737202316770181002103855253253776212655277723720672258888126721163205963009483883194512190408153326657165306570265679346750416781513613413929463359713016575967363088777216 else (if i < 72 then 71587964404147150588477358548674470794668372828427547356776882064186184973751014366940228543402211946101740092779535454052082004986143152087386183288490771369767473852434496660643468203112085137330781454420214097492788001718974300740502777694916698492992866317156471765589865133365285928695590606992907763538709419873991403220917996245264078987691598445281028635264980229163853420111250897639935978064021822035516753675959654185540426464401719170143538336859451286404017546586587792465790365345687682322052079795158349192194356874114381119488 else 71587964404212132482958320011252234430780032879362168186291916629859949229294511513331626886263349660386463368058176227873875578057832011319897625801002847295887772708375351124574901869666279088210348126881144864779039361454977506929357861175401497741560821438415885419589411172107009575781721213881394596288873431443510636273918929103193417489344617538585206743059526183677330476227295492956028695333158698382764374360090944017049230854317460108612493695606297879801400237213767610531140404478130935718690521727996590689842201236165061771264))) else (if i < 76 then (if i < 74 then 71587964404212132544929883809166226909878959530136765778530892634067879141498286597097895642697717894114281151442928434365107488307731420270980115682318639980586405893371254489830952084791241026828703528198534628994733901194957241043955249392548105576219493441380812242966471105446969748582538688569888294188905280931016521988562954776539175797285101962061159021832655459633549803169990613131541082999956064094284530817151470115259993702967649594878012112812073854264617559968634207760072514163734703894858388451045735742817554840742694749185 else (if i < 75 then 71588032476060614449738075746198708346528142344219383160893769136281614867675795484610805542697493636021619604865643580442069155377332210191067880242034676575692272339282684304967539146540101298459257335056703792844821624641084185116660753731392807232926710556184278234940344129607423096479341261038973962906871303185868855509948133500846253756674447099829392599987050816402961976293072624931338728883886678054809806329880857982054463677131041440139097392065222086876860004279176827603520464988803448858815840962280543043907056474864494838786 else 71588032476060614449738075746198708346528142344219383160893769223207118828148765651252448277117077559822538431646765633444528356134910360349345143403910876547903095608043329787592228832823436048883234450495999029011815091246307825462804131267304030783459063417436290426654066353804409894867971773569151164522678765714824338666800111735822945719106148854195496363595004963589398389907634086560160618612728166470593204267184358849143816969316079440933316517855263901115348276094541511865274309211969510530040776209115933471591100783152345383938)) else (if i < 77 then 71588032476060614511709639544112700825627068994993980753132745053606443484046124486101088298880173946428819351399855276288013401238689495147401074187402507991149716368634919204957592292689928803533414453926218229995923679252840080165846120935674880308117181368113085176802185309483217735798765920228935197962455855868212873311102005351265162669338601463915311464891909590285068539273627167311240707674411981275222776165769145234423012106272677910246968400401276511357965394951426554956956541098209594315018191014126903668486460361724879962112 else (if i < 78 then 71588032476060677908619404810127006943829032737407317613605108476906118030892693010660347873762131492994128933762875252987153107636158657941978677253741789845856025984544841331386652249856552732985122096394992472695644823297183738133555940861251881912899980515025672212674156362508839846026220995518118893566757324800435044773747247301440021538358322233237984019836082739649734430962429062774605764832146380038507859576128500678082599519380523305331309529140262513682384782622586345221314107088355983427744068191501351465430989928131083632640 else 71588032476125596344219037208776471982639956330558648826229337302734356448236001924561927334184075839698984669887587628178961786439133397354541497712416405669876604353169290340396300896568244344342478451564070714785364634133013042877038833045350036801452498676824779144644000195384320235421108128620725959348142824052209722479867484640712225667995831605092428552054305725438137812456049026702559970056106664559686425432267594126242308933534155468877288607289100141202974937866433194479227881663757852165361461397373669129289213334291185928194)))) else (if i < 85 then (if i < 82 then (if i < 80 then 71588032476125596344219037208776471982639956330558648826229337302734356448236001924561927334184075839698984639494877163498992794451977022755330794206064209099242906855537122041659234475671927104622053329817428615420077222361028149271952143782900600792266149723499886131070777870895304160170087105632578942358910005378923143064058590803318235090302447842481934071788064458334250327898985204238123279756390144898124347344835487841132414395310224626418626398062749713733467099438023377291358382173453693344553088669626488060864865320289240614914 else (if i < 81 then 71588032476125596406190601006690464461738882981333246418468357725980837528211806725271579092815272085340090569963598903448919389628259373683600186295297366002983985896636081315246190637264305363941506851789928678759890673549147393805101476685098029098351263886896071086044141964939625981776353079789250473397077621101705640746438635714394197539178909968129746057305891568922220893165728428710702115548237521442257880658438662916901358798252171207523073510651416834579160658640893512163210380943109496065233832167644983028692609941631196463104 else 71588032476125596406190601006690464461738882981333246418468357682475662158650950942866275607731071969340665371310443516376463835451477679224642218479270307780493179144378827377667186098775540214384553004583697962963275863403227031064090068542917440445322402755965666897166687434951996157500401944206371043480333850938570389229152701261692865856760745183862146078552657316672648790454130440586873265113216360303885177431443426116156877003885141839302874845482221086901886398150554981500583259020630113828638694422226052590835654199329314308096)) else (if i < 83 then 71588032476125659803100366272704770579940846723746583278986206157831403913143796668214559446308112592811891932845099025111672372879723439734917777959465870439760082738557978539791963742523934549022905803846814388425472984623281744359397379670321911807990427580937513408714647060826995823918751340807948712293774705586716804659997788435044143071666386852523472836988745587689363919899599394840964974592324044984987539554170919409243694010962959143325969007431651751822720205984475219419215115488217296932784254671004716991364367648210622087168 else (if i < 84 then 71588032476125659803100366272704770579940846723746583278986206157831403913143796668214559446308112592811923085403063786247901272019133597081194647995795934520287059154580044747512446935502075436552254841875743031298248831079292045891450394399893375234652690309533002344204262127362930255486770103000999867495090451599033179033874175554802745609576073331410682430385975694577093196343977762319821540589622437326818347861483138636321894804666096246898083656928291368505880740999530160676764875718905179779408453565342553102490081096588630949888 else 71588032476125659865071930070618763059039773374521180871225226537572709623558745686518907719855108722453603786825919674445403321031477878951295368717860714848253411474294204199421868675739208022359936863346078399210909402303185518050750172133126150391413521352026781010827264827069615182269692886694286500206120165280335341011634873898073838021397319815447718962139338198028859572883137308404047481975441650625595617538019728250860442283500182688267280292468499801501954697309187676535810262931740382499113521676052242617516463053279974131713))) else (if i < 88 then (if i < 86 then 71588032476125659865071930070618763059039773374521180871225226537572709623558745686518907719855108722453603817218630139180710372424150493843489956687409875824635012721431354489165761995746638128381271371227319563560895542820605918893835181371169030760299617389950832255759239963410334263281092042525071856620573887938288488894283820068722600909334934021938257876329014888008982624811654862192700695292074768558078097952502798734395835341682876243798555713758803197338642807072455957030205518144325456585427622313853801184199058624617099823105 else (if i < 87 then 71588032542602074398242613425828671724973121137670503189712231925000315538435304726599396741109897250264029969464716584894852914123452362906888960216004304715322643472199786279558450724162755827200832552682061570817102700116026245385717969992948051358425452657918257284253114063845013685351459085605138082837027270082617922929333864197212498776978897897979339444440028721411061393532211207914445169208491486568522729853907958359574169947132420713836892402116944865161200826558853392193932836667293252485668651398016513142309402940818339136514 else 71588032542602074398242613425828671724973121137670503189712231925000315538435304726599396741109897250264029999857427049630159965516124977799083548163224407215338021252646744664266416809290039546711529294632290249825743826117422604062510127536812390125314986476264199137829451301103515992615444258200227216176475957611473720489331116072166974758799547382634056702617692218823242137216725335663605854437794272471278456700409507261339435499713122576488725767936231056177116021576365319275457031526921561208619994028752723574796207492758023177218)) else (if i < 89 then 71588032542602074460214177223742664204072047788445100781951252304741621248850253744903745014656893379873841604030202956943570592537966019395413946265300710619152018731685737166487525585089134362652402944350918236100071337564619726786199467856342229008584761649180471162407319607744718497309544506082603003772755540926665797732299422286930288086981387518924854977077532599117187290396855730494475795861617559018336735767403762990809954095683850329332730327176591051867912027554425699986730639879507181282949781805695962266012274089817943310336 else (if i < 90 then 71588032542602074460214177223742664204072047788445100781951252391667125209323223911545387749076477303674760430811325009946029793295544169553691209404804198083360808866029275380870263543061366546371337081376908995365564328712180978761500696657457447313741533917945993248817261785121603502164372874637144368578570231555068851280764053507856252415570524318577256089219362260903373426951298257755080646024890064097796814876272108417871135448549719688584540396250623138277861705948129418037092884349966167358607460516313360183399733612681822732288 else 71588032542602074460214177223742664204072047788445100781951252348246796658849403176248596444867425818531467246119004253849192932312261301553223132646726622791760648160831238570391847107491698654713708908246978123345391201132175752079029594969446717006824651768831145512339764565328453508141508182906341812730092468892406268952838892901260545443986980863046327427976589731997913493975889855949823005934685461274670572406051085960288756115028037285954250622674247655483572588517123976120359520768058127084867610272958461322208564048807323500544))))))) else (if i < 136 then (if i < 113 then (if i < 102 then (if i < 96 then (if i < 93 then (if i < 92 then 71588032542602074460214177223742664204072047788445100781951252304741621248850253744903745014656893379873872756588167718079799491677376176741690816301587078078743988928124436964004794240769561200405897139614502541463292773544825884324048522468153034869069982679698454835408383352685130147783613401746919654473191864530892158127922436135076508079102819423901298628099652323574816458739243764763400244294316190118318263663068889826289971045848194929479183699782250321670697887945150423121438507529083378527770205657548249363575115088724819443712 else 71588032542602137857123942489756970322274011530858437642469100780097363003343099470252028853233933970711143794915501012264465845652384919975690962004399631870403869267158628552741450470232671511101826842174561020872669871528050174859375919968830134726897838556726804369135278050295892614940698041960822281839481036221735678736229083731231602709889340274730444536768515704239952101291815858837436391979835041973343581159410566006369642015210583223515599176004865556148231667599848867839752183767076556076086122690967401917963710562262090514432) else (if i < 94 then 71588032542602137857123942489756970322274011530858437642469100867022866963816069636893671587653517894512062621696623065266925046409963070133968225143903119334612659401502166767124188428204903694820760979200551780138162862675611426846193631376700569563999834080413469321845334861089909972487141445593199562942206588589874204974072905720228218630560189551531260276981218382430869780208992916655342821464775815874434085876682045485241417205117842583479152474395896885167917344943947462570469058752346406506047890963276528266147629129097113763840 else (if i < 95 then 71588032542602137857123942489756970322274011530858437642469100823602538413342248901596880283444466409368769437004302309170088185426680202133500148385825544043012498696304129956645771992635235803163132806070620908117989735095606200163722529688689839257082951931298621585367837641296759978464276753862397007093728825927217400578712643245658553521765704292807777524257432116627396154838783403819887262758489556343346221339968331940360602634473556442746547284260667215431904183624509908129449625775098043275217543266782524479493923860987454160896 else 71588032542667056292723574888406435361084934973682320739069861339904890013631740392757277654794987725456149756300602863241154118244692598147256654986538860319489027904381464795699681948323144286019637331754542854505615803347543228081776155058769670244150029171411630572006265458868910684554653778097445723807511223892681283789373822899472098537777761599467915171475701669383398426630299989374514364827020009029877033587446743678352822265350563874466799327539913171205440849826484379935803088885575477229348239427098630615595038805814866348034))) else (if i < 99 then (if i < 97 then 71588032542667056292723574888406435361084934973682320739069861383410065383192596175162581139879187841455543802395793489122042713876547894966953868347828011796764104169084859601125649017248821949029768425601115392224548552108848332679292973870067667711142603690852484773900430418945144593624895795366306926865337309154192332726307958888503904262336627701372264855317443525160999038156436333893685429014096959336861025418788646865373206648145852251497242661902180142517533596621642101026880910455393417767451720800301192760138975936474688522242 else (if i < 98 then 71588032542667056292723574888406435361084934973682320739069861339904890013631740392757277654794987725456118603742638102049587159699766200507995900576459027937665931516326614414395930788599431169906801509741364325307597721144142584551170784085991074449125288244960642165324225580139682873816897622424670251756244491007326655318249824850696065751485005762140860015856216112994264700907319305636531162276403044171191570842787632987132948392417405721021525064589709342340907669517580107545226508186154911729925168265529707707567310691368843609090 else 71588032542667056354695138686320427840183861624456918331308792794813241535957449377433494893613352216596937115187450398788346229887550476038319787007442299847099717839593236229648415202627384881587739510774782197013649760639881347522958135574006033184072798344033800875139338279138100332281996856852254411625881322034160796641245955556073200942024244428974332674567346738271548291123932280581418557645266084172913003405612718262782427050473061061830694175733908812662106855415932468959681968611764271482734921065480940837627171623842529411072)) else (if i < 100 then 71588032542667119751604903952334733958385825366870255191735671252939950170991148218480885468530497295109164815342067849894431672409005083243754020501846154035136026672566990942529592156023718816278343389251472614536902671397863265125840251574123329557995845056021554162990519827358543865338902256801057376561718038011695398863589646391747623305590242911002264381133017615034949987643757273046525050531075089296608597339714832622988832421261812243904434780748171633583864930763118864625291623317114300476410467564793501335628777678738779275264 else (if i < 101 then 60578321447647683707963188370460313360137798847160117235547557808504712605689840794053051789879842825501437392151844675100197492641580709146692355106755645591955750361217490826239364791795972840855460542167904114470166525231936973520936593370386993907220939595709409336260412970416915459809133893373543207610297581602019587506991627181661413895166848045745185454783614655221052598480487840033767336006091308548671640397230639052226443294406289049692427725168877124476948563978438401299482888738974656668368254944993609730 else 60637364420817840866755362833178366605660889659425062952894890461795863208083267597296527132048270084888656085791523810011635805516961895863691082089306956725087020382378981173727889613759325966127354839022353279508460936121058727633086350773599923494944670449586756326570931040427242577370201166552318843027960814078805415373785714966840481940990788959110155264589169250635637167113186468509641466824376021346764709977869293735528027468253182580165649081634803059870056486178798233363045419355235238782530232132477912065)))) else (if i < 107 then (if i < 104 then (if i < 103 then 60637422192752040827782925745819397066824434476585055872590581660451566689523907336461596727978482403974651838477356294348889749825444265678582876237943086532508184555214293306698557541946371518380325016688279533740664536000757454328380508377978334794887213078583612855326623827287129902122735221765883004431252617764879991295173697898283076080669686964915244540019797713515459006765841399718932473392555817399038741318416934520778860232738437007919707684612527591225579905698332314079179187948324423646569431985096230913 else 60578263732076238929958126460563721031480058769289385280010592414744742242851512705814278913207445049358088399642080336941025125284118542538606594343324578205531388189112991650599111305591782797121491276132330420397204021743717612502009166473904033708863080742780649500352313399600097213460913250597745761027210451276180195556990524159162331752448713700688281996974005453249944354043966611911784550399247288158724939486999772924196084398746832190461049571937439552736525517170500051405486836340774181329297302558588536834) else (if i < 105 then 60578321447592588150702153582245910132051516716647879052233101712417162397210731182865326281466718698349822836062794645992187208153018575729434770352805728692126205052812781201180320437979065491309642070530290741891231248501002425156443360009971575899982822646156585529256590583211087901572433442329730717287202801330979480088962529348822233612543875639812484807208272665161101129422339766003242464833710824952403277015273619266596673788238512290894154900890340897874057088358073668929778793330747854670516650341859066881 else (if i < 106 then 60637364420872936424170332977198356318170826468292272146797797800559355196723070147451313307006134620686958895081703289252945343757162907759178555804861468737756026509293768097243087820964002103635694212260492664614248110672873647547602936454316613547497302935693137324135682856386750615480556955191756243856351640021113127230626438919087773824353406462254397455353712178547696446549608167642032448939044813862514368075161689869432689243602564128181160347133274169229450021227193984110629403607255169002304234484124354562 else 60637422192752040827782925745819397066824434476585055872590581660451566689523939970385997829465246007129122901901461249107495959999919870429279599812982292783515973939801960393081159045875660433329905358382165373774238730598747270996793701666775776457744839225081748477361241821166699040477032815427378032943597772661403018805454642800192880492667049347385249535717439237102574756839280081952938212581715885963151632005702910695567132063610128555816720416120791233407858556197448304159438569001785886612245368217417025537))) else (if i < 110 then (if i < 108 then 60637364420817840866755362833178366605660889659425062952894890461795863208083234899571687318730642818775916261735113664725642290923767863733227600501413323873392998760512458271073083848460664161218711129287027461036834738866634239017604162823133077483604044722488911791678303368873302821248858647196588680020204834178870623395597681246021502830898786710348151755975444955838993981406416456393982640587209735234178342621116234358254878957643364501372971910041669004662793995953701714989715391179717839259141207088847389697 else (if i < 109 then 60578321447592588150702153582245863555358167841137362086989630311800073281123706043378945798860983179966688921792031533594066657694072260581336561726454437140612096154886931415431214739270930123231591768915379879643105221048919229783258551992659217182312772621130458407046383742796331474152998494339859632376014023796845501131464551100988854177670488382168682959531411462889553840630256535453379702225155138335755848590833189044012066000436662050304270893624613634210246608920427407742316786485822871850938290715705213953 else 60637422192752040827782925745819397066824391098700578929971562431761201875293535389538992540624568720845034391459285263671155639948533032202404560051743127925726845072266544911464023914588008672510650860832089947452178069562784640110172728518180384191039783407261784499021466149851548059286741583377137769905807725514267019982912091786071170062685997885986906050801212772035566147196132047537256809897957359711523030508870952070120550659122867137163530650523457216873106845062906406932196797386048205111464863699633702913)) else (if i < 111 then 60578321504010438890985689373204751492643560123759571977961965655735139531435281201449693823971711292141445052910249052142438358511626354079497739353792972027113192193630461052299818405513148235397870495543356563146533442222314677604717566923356879488006947209931576397572695830393401922468085884914495942320227132732948623498779584791255744212507441241698542594094902384536317422694679162579465447018107535894801111182481977759381447942321260187246868047452076032319929565044033711262876022933612111265937979026715968514 else (if i < 112 then 60578263788439101616507190699130113233915262395289348256381617175375448142043385906241240930411651132844955505239979816685506927645809391617715670861334474439419459461051026268270790598646204768935417260221232782317580800882262312313458947640220097089847994710597317735093538387144658228901823620074380041382150158038521359746484481782343718684976309028523992094853284219384268663531404445943741895668455285091136007602306354879325445348416892625074032269499004593527819291447167054716881427959346545196018983058370724866 else 60578263732076238929958126460563721031480015306516680398246583175433662266426024308047762056708657798907881764536982046402809906013538659263575944984946646787857950807552111448097974525726970339106180997412391296366927793841634334384717901036329637516115023931006200548131045382952060695177763731336687201506017784842323129487206463385444814908730449417668213145188950977300716870064643543424592573362770546940452444436146094415345243423742311680717443371794945000760176110432335795483793214034971648143710947407520860162))))) else (if i < 124 then (if i < 118 then (if i < 115 then (if i < 114 then 60637422192752040827782925745819397066824391098700578929971562431761201909512685302379507231062947918061951766679711090284388095838622712613043839830886561324763888225560018438168756083090961016066445094084704567679956057547800745949566667143120265776833600435731461133501774569110212705956993017133318172428089964556006262922537328145253150314065004780429196910921362646693685485908043435393986754467424878612182618306179345111792105433924320038843937231061235038319530981046320848606937051095699381301805863626726180865 else 60578321447647683707963188370460313360137755384470230137215941971743516125882209380810179498743874503189087494875293467168625682665458246453022127617298555442800984302321705467692302836159915018253759685934911817494422700059845075284251844004746873521169617642678120624654933358323157332675906975445263426353291170917095997848743334861662586671296296297888183800902307888207766730876561635917831879177494222888620638271964899355102474019926307063385792184410073202954183165175265345466640139060583352061128211708987312130) else (if i < 116 then 60637422136334190087499389954812814595549793671276372232284658367432282793997324883818988455712938160996267590647771178070635794438765235415259880694222463645820834662629644821133026120475161338565847064062053561245515874360754243300329017658306090027729287626839430177679434082584702516395272536542315258622164725303955596156665753595845266823821180721902510382547999270545752416769652695100151798689536736433982809600967734533179937708623327796462919787332614272773941932532366443929113522806064614564890596533273100288 else (if i < 117 then 60637364420817840866755362833178366605660846281457687350256179951459724610284278496136999928521740303463206547779140397921781088429956525365150641879755072305530022178035196383220852509456445094639840042648008622870235180761230172518402661231662654857973706756126046306564355754805118313295403506414864809507956145182926402590842014096033763357531006311708229005962476684963340439625955235250625894638595378576236303187017019408151086252581877943291492493685631271684830320311508684024031151692002474060331012539722761217 else 60578263732076238929958126460563721031480015306516680398246583175433662266425991610322922243391030532795141940480571901116816391420344627133112463397053013936163929185685572885327330591578523693904770471292665752954277337660992860410838752206295447857171945658196955010536659955387195647213981583578011777107044191812582421040660222855980155082526013791968992502793782670136925257769743228788848683755087730292408850210175462236002316944158460635681375139350671743766456640645990366282765885034680450888915967294792796162))) else (if i < 121 then (if i < 119 then 60578321447592588150702153582198168975839448223791063589377843988316439390740109223651362206011204339169960456481412108611086808038391732445093795262222642360556951790771976799249955922843279152076294522206029213716088774477133819834314014714325307424374723788549748584731666867416571663706452777128527063628832324470998209879399769393190841261543079376686122728585132879984107395855249285212036468524866011807506527213982657337802201549318152847840451169607570284918842605460867024105950633569815053488764252712032273409 else (if i < 120 then 60578321447592588150702153582198122399146099348156320067573153888389328387867986577385309421531518982023486473898975361332457536036943271335582512115959699680803858568495740513394107380696827468332320520773022830789684921769972573456176858249818477561610748980524273652672385741095958773952194347065176360877598914601798143765075336442638988901754655071949169352950477397692192174038660237239046362762712277632892380628714049936134469292727697547116619587903339846750975690041080064042813868015973608418555399980429870081 else 60637364477235691607192833979990582229066926823493594184410130266573223815014198337212590379624125283684002326709797136125217243323165012179488235433006417711126735146793254834456864854336969868055414525680477019767254860257506152403707462870989810568494816636491979355679675946456866995790664455043277135446096506126156841624727202251820049479809354401876131786360212212679487151152359743579109013656291270316990774375008504989343659234282341539214013486531613012938991412454959995933586172912913887559702911817647916034)) else (if i < 122 then 60637422136389285644760424743074958934318542854194458676182683442696086089911865294734321061722405457772298882242678772214532363584588854347066462744872590110765824249214035494153753003907447752740657313179792518151082388964359337615971382463941283827480668356853655659048518603890239728696695893445277980049641964221033549089731704974707111587020257356369094095779497021065408646266658887900598705674171934377263393112955996522221248170972705607627832344369751802521647056563943505704126805889515730476052482045295723521 else (if i < 123 then 60637364477180703553304427071744758808096049865054945248693776410393541719501182427252856967935814855989352970912761518645730790023281160666061937349292189151851394293698059754489430486299135672227636562900664516779308499209634903548767978302571658240003329112854417765678971946186776883493518840659619103688932601051869598122168088673127344762744407423285837184297626376941602744257810535819999598072959016175802713623505753307624249901819109280543915625101195046827444513158887797768487668639653523215240523603139102721 else 60637422192697052774048454193379160130232662896922988108887138759570506723750619738874403964981973293581079564551206141979512250589110615618072235478787920681414324429465262452789015307041038345031863834197404096604648312957326933605421258330401628929208799781631200028654882814077520776462280027477855547466731312202828740347667836465686229029528552686401862150314086052791318878123113800704568030704878549035625405557377260861522308142020175985167561362446442829825831235903712467746769469726355738806620318491926855680)))) else (if i < 130 then (if i < 127 then (if i < 125 then 60637422192696999022285172526629027003603722275390129885058089724050630416624261387232905877756780981307205848834459599800261377802716533450235807152737415120645671346960189182356426635697830671121754547732412291589727548836142505090267720848315230871089685749436051740412229814644019588752488944552310456314845907157297564775330101606944045890812685181043598164717763911603779505908791928805016298198130787969335529831648372921050675687149248071104207702397464796771750962523725409933863092894023553710039908489061466112 else (if i < 126 then 60637422192696999022285172526629026958118670219322922238780888935026366721541151847391495152505175153242717005036511904513395207218558789027623013471834582272386314497429744476383918485979318016971250872312631636942619103474332948260523738650821446571227114978123210278343993415218677215993047059712100380600561564752415034311282348756279232287136991421179327731461794190524261572904605335133845149963276119867745597105467056913431544000285313190961960625289173132638766772367509391307542358338774148321373100604171223040 else 60578321447592641902465435151269896629209301587634347956433121721500977294163577448250260620987411559333201024990608291149378585675655489455717181966152765506639273518556570643686606966338620566681252399359955492922020631483238527682633905823892520318804418566242109417373852083416062225650819904048472807160763421656597563509491248594560658403387967057619492394797809283554382053221312414139254954325626654760445304785165928100228218946569211023302208829412914139474083338469984417160047453775770937455865286497019103233)) else (if i < 128 then 60578321503955397085487936154014334761715106326923608920591847600025441183494255370362711728686537097676534083039033939062780025030330512382602732099498708179117256497674260471221777554853726333320077838209804143812382070917733244816186761392874737754857710763567497685752561008141763334446334849433349001817241954731080466178708734330832038398247927644468375044783786025966194359994453028637806926711668622186168245555592893423901381757244613644770438753529822782199001939941566991200665780417005501050775922186345513985 else (if i < 129 then 60637364420872882672407051408174369821013041597305803242597777717846809529041955576516171711264807619858414209953205884884356020207044738909133063079877944852087902365910581139464865685682249836646025830707068458823595975211193189014028524425644857699669437951700117367096209668840265575364061816547869389461971322228899094113858633060666558967581457917975621052686694208067106942751489494204808994627019039392548705639606975583578509255018358603024969381715569751071543436708251861736733340460376911292037965303261430786 else 60637364477235745358956115646740762023448288686078390223991253916998489802767795813396775323631561188852048301670340430315795697798488654498795277475660442555615776220191154847673815826890573265992889503079223751372725735148547028834736433112197356141608122908852838677633848541411884268739359043700919914607955482132934646088954504895306153085795849950506777652695564212286364574124908030955849505879882674656655286507259188723330307341972540400459361571571607957680288318161769321621332043216906521255070664899988293634))) else (if i < 133 then (if i < 131 then 60637422136389231892997143125163981899353908562554131899814480658427859993359815043726848761342835662337893509845750562836465713553171185746003971577212060018146300487330345611601488958690103764731894570546732254512650409480407683263887089061669576603903283754344355938390561396144300256238682702824608068294191569127217939811734047741368261865827212148800044674321893230151084070692329381813976891754009009933209269923709850294087967697910966321376020733407759960725916869842863054574499332956717355897017525081304205313 else (if i < 132 then 60637422192752094579546207363730374101789155651326718881207956857579540267085655280607452373709589231331527601562885108267905391144615101335666185972994557721674174341610919319810439099898427194039896973186732097216389842468663459711005707134455440068006349921047802537895675029036671047450546476567404541849149170609273854170114678634849326278366877699552335716372757073510636289877386672026041648503874998083573893949710831937530383749058282616278116782963441243004683958145364790868645684422927868929782280470798533633 else 60578263732131280735609815035559724246876673123647219614333496484861205928126052617270961989900802997682578173149471906482959761159204137167824843570461706477448090616194806083489154607815968176839032079986481996022447519099114720982579011440806894659797240905724791007409555288286587699393318325053349309457831519873080244615522014490468544322135318029259744039240198212913270125173111141571071407781560665073338743834365256311519758250270444686971402779267763500935078357719527005582185111908060884246031668907155128320)) else (if i < 134 then 60578263788494143422158879274126116449311920212419806595726972684012886201851892790351126890436692903717943504234301261386966359762053074619573881949500657241065873958370432034172668261502875330588621728202279779963654711756464428469102575697570622396521686616696600922167652578265387703114423566859699136912493057688626803131276289818740010920643797738289301152858310122251135756073905229521579362080595995137043138771527368056965704489445171138756393938569505857266981158474336829446081245819102900075358153241205407744 else (if i < 135 then 60637422136389231892997143125163981899353908562554131899814480658427860027578932322580718138623549306286855636550336170556178212359016007936038813275825960940914558759210251069991608848753910831402623712940321216056669616288823939033870473502064784925730220646368039804543692443688731570356058438896757175851995408394022770138375835772173706171670922815881590406130944504558172892441909452293783263249104353336034141029605867941975210300844022144228251057947246989063305124143895571921650996431880470608823947433121679361 else 60637422192752094579546207363730374101789155651326718881207956857579540232866538001691338784757973692607087869259245765473714603980289548580091047665936746439402924901679911752008335625140605866111016226345227530165317880163125469035087534799792485267076344259509068723424335534725198444307392835720584843577450684228768136834209693314736453849683627844572102454517772577143550916215939456439806215074841070478971945154230778209610474159632616827730963695896053924404743004245469962614072040788779210410223875516043101185)))))) else (if i < 159 then (if i < 147 then (if i < 141 then (if i < 138 then (if i < 137 then 60637364420872882672407051408222064354957784325630706004692329624175144995710804323577690973814323271066609994769758188019401284641318523830228979572973656571843012923788502137558190433494190024967460904657231487264613748902286986216703151450980321012343632680555934435159209418449548067947586999377888119022571200319278193005377205782482241503136542015305067111821261251521148959647014268966988882619377523284496005889375754064110200166089116274686153277063087354858755919516403842125809186134144333675911045177401148418 else 60637422192752094579546207363730374101789155651326718881207956857579540232866505367766937683271210089452616805835140810715108393805813943829394324090897540188395101920123334281386084827220421149104553251859742282972999509720392423950042300815576062105590950489701904163867092298873106138206689348673001129854828834489866283899631511256742040011670072257337010379672747379964930480349538399198418622967915310095902641788455007015501399147697399681038992976583340130197573727028587157000776528383584407975497236569020957697) else (if i < 139 then 60578263788494143422158879274173810983256662940744709357821524590341221600082441711793800138940577241795504334951329695425187022621567286058310450300115113122097546964096501054173116197529267624901892857830624185222433898659729670642843769996204790513801160076039803038380193795114806887139597803720384661342558234106048818853729503744188562362495104806630974984179715202409980716037641114636983836419076680269487863304856497877720002744977941069910686775616664480679125395994671723937513431979924285955232096380373696512 else (if i < 140 then 60578321504010492642748970991115728527608324761191041208323658810528419267634783110209090565917148657076467357010675247599283172514354086599542790114451125413791734196029916738058338684452335361132233445956909181809012357952761890518392714801981056989108936624504865296408943015081549746475748090350119205478544335170585728072186521175795083767758277497144005929453291030495477038330586761216513479300222983959376657030148095964069234971309646406868537883607987765603564018491925385305396905729929737071991923989792425986 else 60637364477180649801541145453833781773131415573455986925670991463819569870028209913452565908085575916463712463662133788471480758283782975751909369909083578219396459685296960454323451270428672072237633769684512924402820839850808648757685106965960978760561059236706665447450900810617753354782414934621007478837487648099744802799797857417664181318099784750472077020586403274051751780467841498917286929295142153948351554899476381479877549655243656697319796393381540834488176898273758350351506993903105888092997918334927242241))) else (if i < 144 then (if i < 142 then 60637422136389231892997143125163981899353865184669574080531033552980131917849351327802137602114769770397626640008624775353805046254061764672175296858162616329722725878782452118486086948756686317479060760362003564917640341538825649738137514098443199544045577702417653289401111310792328352070014408261032036916272455632118114995792591706842176888849470007560664947440358881763394815445820703821874666320336715368176944573755036266497521771349845206906576135817839169611612844703046891953951120918364959236606329914903234561 else (if i < 143 then 60578263788494143422158879274173857559949924890792715219633798791643397623873888611408026844820609498664767068223698383586080683925957773439271639372285783355686445108299443457447815521940922730993250242383923331261099115833955680479701556652257999038727377148158139689237210102428218242690169331888357564397880346928222947241940983380186695163337415817173431625999886498829560349846565310890952863084115442281826844843971034615122510032564066706468553949167169908825019332667515049456145092622612017173707912360384004096 else 60578321447647629956199906752549336325173034209728567128521436776954069573991064505788437783975148738539592651047262967029171219276148677024008328277544471708136853162061562046169163036446135508847355053130867327969321130572200800542107168956150898901131455635418521696218263288946068189085921228343997490614531361253231757993218950092044432200217107118340053242661186993105033272055686885724086527774238932581663327123183705830095050413038909909995010772213336561311898579009443339658515289389325331765577037875723109378)) else (if i < 145 then 60637364477180649801541145453833781773131372195488692199696708830240794601947645104576526387866934595296323790291396306114353088877315766802818185448970663377596000068908886273378621604317994739816645663485793665102102997978258038020476756494818570918674559208863687299889494273649918759682084603122168225329025876865678643964074620908946239978256153601247788133119912798137791409080076333630088283034463806533850962557237407722151345885164503894569746921730815191826470547189300302546134094557308426929812798574918894593 else (if i < 146 then 60578263788494143422210140950277085135936969351359987817420940079211137661552049149471812063582290541686133153996142562613926805800438544074545416752447842360208902157134999670184700928423745676191955255589607194124936461474687855461136344223221769246528144389788025160038696182063573635545484615927366912480792467111594385766318091315016876347622298402600708655630970984617824785353530824689631076837760869747790768365584558393632017513307699932997769912502002686233533218576808095567739901085193811454892340462378549248 else 60578321504010492642748970991115728527608281298501234986656470813746137220435028075699460891385932209256027310935747524180401790946551325276200223819466414012573978594740590961851221680339703805019822553850923678240877557576922915236593498494750025813749103332444448032094254731707624033921245544907577290824782940558622516866195964650595449949050029828981920779376596397185329482216770490582224150552354887956190851812504324034947814661916061830300290031851252651085649247735649784307745997197952413194925178016143247362)))) else (if i < 153 then (if i < 150 then (if i < 148 then 60637364477180649801541145453833781773131372195488692199696708793462345704837129824950682422650561612684591039995547147721779333893591491129487105279591073892377943384984281889071514249141537970157489531413581044259422306707837520980620134946300110411513708131099006678724771683795873754899651062109232104175388490618280491215743648267750090925617102422085008628521426450630669973797957409828878696884433338585911743361454979797440583311715605550272499374043161344870488164894471791949089060553200108703116896527431238657 else (if i < 149 then 60637364420872882672458313084325338507638090821051232866675486041158063891761068446750439171297830321331311336073504670327478411512785176090497004158130238385808812016849149718426087580279764761680303600426019369401637275259286671647036876706896033355241977960953325001335451028783024189962932777447018987826465673545681802503309489630142725880563961049349308884526344620792032090904673016838955118908039212873086752209705375400695072091548174839513621026794300225366761905946772119862059248738253895188715514078022337538 else 60637422192752094579546207363730374101789112273442241938666067589772199564293314961513538576516641979924118305502542008154702087325522979042083985478054239156412247379498064829247132235023921156065155087256406754348318444706943372697673632204887302433749406740975251454514313003930025195073739211005962477513497774073726408551656788850527250376924709275026212452276388150716100596544102213031247924191487676738485716996045651206958673860182498553557906122560297976696002663040578525843717747545879903041187453494166029313)) else (if i < 151 then 60637422136389231892997143125163981899353865184669574080531033589758580814959833973565824736934126608840567274463304340484389939822162577466777118859062915857556709166262415178378884600965814558742450522654145404541670401175641061780459984380686358264948556832929546199637972434758629420756257348449554528555786972039870200186133967521565816052668993149675945633523954583950951419934279049068971587641494626972169292037795182658258639116635877731593613317700000128806815368288483853332375454023559870919700201925984126977 else (if i < 152 then 60637422192752094579546207363730374101789112273442241938666067589772199564293347595437939678003405583078589368926646962913308297499998583792780709053093445407420036764037577013503271173085337824874021155253479633545381840963251285505216165235122690066610974792456150326063617882415445135591786135555263026217680666581536137511072825963978300511464394327477688499715296803651786152957575700066784271275753791652309958614622618803443717877499912811041066773606932432609454659589863943873896587688148369081583115757165741057 else 60578263732076292681721408078474698066444779944031048288627967575022433981014592268965239603147086324486275648035201061642065822499320316857130844062988640888959306822043336982835886217499977365275044000188173759153853193614233383326701402668479663470208890444215080382087477728767768560964500549737871981353845193593596638003613476260729300698227514271401160281490805924314587119570173072425109600770945280284908029654377111586815345888075964324700786461687306616155199057299735150975147414804681176238460996664700175362))) else (if i < 156 then (if i < 154 then 60637422192696999022233910850478058271493664500711412924491669982713369909556866557834870668359086898562097533969039625031086864074117566188757948591866525038388729031882816152233600596998716651435007077641841682650735752951253315350456326226855952181055111688105145804294858733426087587914723888458585507678291274326303632196220012549986796175623030762749635110676404902754819716264576579083602977272653782526575065369464652068097706216011711631593769445434937595374450943808337797521611587267585737511068122602241261568 else (if i < 155 then 60578263732131280735661076711710646265749431367450791592420754546134617107896234849202602046340651990908441102773410086732443151676988315380407447545956314752076056904150295637535234629038109289611433234677892951087992140635233129550717237970371823430944522046664954912258000685506534924257779945453292621651652548890367511397165627941263885080141129077188879748886691861132400933959280578277013240083873791282785187549221132798503877258942031439972098447011614556263844418555002526402180750930243184760372426771450036224 else 60578321504010492642748970991115728527608324761191041208323658773749970370524333162232548300926095903669955855751077789819886880789344812287875276218008377705076424038334055508379302798443613102541878319870552436746677795682576867932209971606237423024711448386158602151807962098922081062574596505823926417154786673713083790621864415358398373928731209444958228379710079864420600377786601508401733336083214893197469243632836921020107405949052627304410218896862399872235437401005677814918945325958078231409624695699023071234)) else (if i < 157 then 60637364420817894618518644451089343640625610834166725961512265622073554946246281828798186062343745566601394355971853525410936283829233171123195650908639685654340637216924761911971076355473615982936072094938528584396564462768877619733321938226237414486329235101713918607297719302589206718739521818249868636914523174208217960838234815152095559151533292151939731490644765640952030960250295842070237394257939255729255030355245220722220043586290311497985572263067523151114580260514926978322735140808710914204873105864875051009 else (if i < 158 then 60637422192752094579546207363730374101789155651326718881207956820801091335756055419790334573440382411897893549548670838011072332939680281155598391273221698696791223929346795356943012035263656750956276576150067836183952058409531977402614156874341463436411631242298278856637955547698377289128887724394797735466747378081647416608515459769008628808565544432837025969363600622452741488029537874117559488530760113797564834482367553612192037634634307795845276756363507223866888961120602200885983839498878861630196388708127605761 else 60637422192696999022233910850525752805438407229036315686586221889041705376225715304865176528103981434795796984158269544527193713756733437854183607865795532484666118263797985116043497345945256413508918471762403739353108719796165319944242542017726140599077838686178060628525519016510321370118751743148125149749189646551109172357972117724888177084568530359268024832024491819514189483156466700617150333676970598784768565885882991071587734999993340763631574703478991063409913493692535599006983085505377162267375218532930289664))))) else (if i < 170 then (if i < 164 then (if i < 161 then (if i < 160 then 60578263732076292681721408078474698066444693018485638525138514095231010583833399058750806467737247452515911437969468804100553457572583198086267400779651064883445838588243360247766218533666755563594160004175049440888510639922524509177858043026713378782509293145891502427622703653669791854571912134894232036679420030222079432417613680012022223125308632940450840254504211288150413462665799711850788587839632842151965390112068955858229963381121640502271107925588640568538716267775839679105961642041768185748282768425946711042 else 60637422192696999022233910850525799473190654703844253022788182780081291008439818362490160955810220696250553474114549355872923081161090958055828499087172537887644012194118261652054827477977879405500542342483204868271790166933946575839452697505664252195117496502728234204154202223073653227488914484131901670329809370960616587450563694316462298238282891419910635192701133288667283029433639173403026492444299991206866917058463817117631930357473731171961135050096396400156289451092187537105535232175259963629705887516366733312) else (if i < 162 then 60578263788439101616507190699130113233915218932516602936246829035633398962066660501268307008003151227188447964116918355312152209597057204412688723904159477672162182038213416734525839445322363214046913002125400217582455548759741046649482273897686586156562972215939858657799833456001464704368214986208675321432440033086233414329197272651094511025920849835078654927981167354260772135172203270101140167591335523325439719722927870095364051328340811165190495086856483384283972838769595354586790409547679985719815542896578266114 else (if i < 163 then 60578321503955450837199956144661287025594301976361674889550267663553956090926318135629433188414023132487584574307965157468640521344626200072101276462697693414412146171904384815704680242529682801398166094592804514548143085724768975060949157293243899082877203670930396576183441263828686005972070012030411008538223487115790205541936135619005905033362676210767250815593218696340037218706495039331466163107187423822592655376533085631718439811904135180471695005343659964617918498400758719078054523180090842223462839732099090433 else 60637364477180703553304427071744758808096049865054945248693776447171990616611665009153861119834560627826352528182466020535600450591843503929761663569354213887365235750553717501486634028488871007361177188912443083375940895074082969442451950599598672025620918739683242884047743246500557618036092931769981018529731963171985374847084396125241569123467346834888133453493283362090548490793890614694283297761973669166065829398805712094380646430263638083896375940286555196134426106700249410994242083347787387964208544110403913729))) else (if i < 167 then (if i < 165 then 60637364477180703553304427071744758808096049865054945248693776447171990616611632375229460018347797024671881464758361065776994240417367899179064939994315007636357412768948985113444824192626825919669777873142741917982789079108671961329366706596026873968286437555300498971536915645695638299251170824859332442218273907407745062134099554135053534802976145044356463722099018087765925830877979335929731280513671277690982774061951084659267973010921535183306957884362861242083385904655799868687139971106794909489725732796377335809 else (if i < 166 then 60578321447647683707963188370460313360137755384470230137215941934965067228771694101122030417597979192781523447485876725338724958101402250968132774499202922102601159361229563705636990418215709883417330227105977489976047952697991731713988147184199788207907246249878867275452784622479265464487949566171359416028321986465600659166367703740084407477803408823372857966863317630875102815830097444194556100685531925885397038410082724979116442189593705946971321701160815350363543061565554413564484733244503898499919180058170755074 else 60637364420817840866755362833178366605660846281457687350256179914681275713173795850373312734283537956148071150883590407218423584389808788409755889706201749770598179375077774675259934809560103073355251256172485655861471695235269334737328852917548395596297859078591503393511397555274842320621128122114864895766518445640549161809187893414441898786370749071031373643002086499860789835926877974040729043839677217955444424768564529872737769427401733448441119444563086098122952102411166860590555219903070118456491541098526671873)) else (if i < 168 then 60637364420872936424221594653349325004795875692037701770952636047975184739550582086972313543613289668335690347626689549440625885291262817236437946529227811823364868873536835756771688026186571409943814804018436179225674451664455661531006133435040662300088646467270938099306196372738238047562341354565807709333433378645766283424418413479057024933081613600353186837609757704739967846835823169350795917468431771800655574291090675222234281057494903046896060695743269130480371158126760919476589730101715213219374187691771955202 else (if i < 169 then 60637422192752040827782925745819397066824391098700578929971562468539650806623200582005351255698166409545879279416430674249734461294393912447167850172919173817079804425010236387963542523896491883373250901196206324366251573782865841884036697730587670202930288915261607728357459417450486267599221217917858840772973206719302630381071269400511707996243606381380930990816894978767887751557400869339345838711767786785001601271359318332601449249680400100635778563566587659680311728141126228340056971672345151952136608976725870593 else 73163108942571733361052267031577250471841191907165420671748333618085518570635938317970199771979888721471315491359831075213212963420348274713731255574994951891792627356806114166007813585639829629213725886582343786137503503737748270421921795188412357393889909143571525757228250290836453769482822986277603469892499826491462560846766295803339878736060552639688295969137686048088135886239978487555280309050628371991709967893759267444719739946876788659864743661388724565296502864085468992057065817256420843664407752428136901865918435192535733306916864)))) else (if i < 176 then (if i < 173 then (if i < 171 then 73163108942571733361052267031577250471841191907165420671748333618085518570635938317970199771979888721471315491359831075213212963420348274713731255574994951891792627356806114166007813585639829629213725886582343786137503503737748270421921795188412357393889909143571525757228250290836453769482822986277603469892499826491462560846766295803329605033127840972681965910772685796788232875127079295621161252363429109006492143127012633178122469166935122465200174493835120121324732565857907301617926371491034762499523456411363503353024981220623008548257792 else (if i < 172 then 73163108942571733361052267031577250471841191907165420671748333618085518570635938317970199771979888721471315491359831075213212963420348274713731255574994951891792627356806114166007813585639829629213725886582343786137503503737748270421921795188412357393889909143571525757228250290836453769482822993437329449511240127596158544265475918483774671778723685000050721546903687386314175726246555124202160643188898822237996325279030336025994020894272264134626994875690164927354796077157363084836756887879082868800906602833560610008563031582623456072564736 else 73163108942571733361052267031577250471841191907165420671748333618085518570635938317970199771979888721471315491359831075213212963420348274713731255574994951891792627356825500450423729937393908718392176451508117343873607308157159826007193675330194671534262333421481229654247021190374927941447989104736119368977268841888738025014443403087900128283553416925028558215019110346136307466308681023277340320725699593469688875774228448957740961463515929653662592710693301061677720778712659500704968425498054526628106421777480036142958335708487011549577216)) else (if i < 174 then 73163108942571733361052267031577250471841191907165420671748333618085518570635938317970199771979888721471315491359831075213212963420348274713731255574994951891792627356825500450423729937393908718392176451508117343873607308157159826007193675330194671534262333421481229654247021190374927941447989104736119368977268841888738025014443403087900128283553416925028558215019110346136307466308681023277340320725699593469688875774231093181616122457911737314894723794852614680409577903589798095886066048662999772011405817489771213528494847058157377909948416 else (if i < 175 then 73163108942571733361052267031577250471841139415209090966757145107377783048427283036079633210315489587081800820382751702029221230059692764152960361164833404764119358436621116461625158402927644711858302351740943592930775402851173611114744672061516087213329819284800365907303800923600840009370338911478689911834294291190357149894356357649744729896871576036716932202741013973281938492416963223103450510350261013100716348071612920754309606612257721213000976020006957777559099603230933481421227408953020859904242294525561116466304576304531110879035392 else 73163108942571733361052267031577250471841139415209090966757145107377783048427283036079633210315489587081800820382751702029221230059692764152960361164833404764119358436659889030456991106435802890215203481592490722311959949155707818885367058743972528393851660421683963126182760735483858156737202053876940894164619136833745326388140873338980662564420506598557210446026175746875902414329647746927525372588936941755435631380257559461808274105118060323338311523275244695561856689794984428906690342232319870663780357073944912411780191346070880341983232))) else (if i < 179 then (if i < 177 then 73163108942571733361052267031577250471841139415209090966757145107377783048427283036117294341986130721278365142351944110043472687058844154017955283650228051507741283447075569963302440428919031684997177426551293844315469689213112717450459399591611982741390720840779646449926156343245481817455492701557155236322007138531550058937440491163180643020276733661395950351172475081194398912269917701987582028048780081969686344399745628207345271016956730942751139889215937856660449454421180636301730029122428668520799248207919970340224806812975433873620992 else (if i < 178 then 73163108942571733361052267031577250471841086923252761261765956596670047526218627754226727780321731586888850471374864736859480980718725462556911094798603796250072047566144084649148225618426894272148626021806473200635433506682414099626731155924509317518031541700365395980463200538083616536205150812207943187890262537125371085236630075865205540693415428896215838451842592336043295017728441832216189138184426376530846805406472972917655073554073448822325251557235631877255337628369150317597919203577770914214005787974901171206519619253361968244850688 else 73163108942571733361052267031577250471841191907165420671748333618085518570635938318007860903650529855667879813329023483227464447440036483678452883618926890505418585406552852626745368687359422285216374221340820758157005067157230915811943668057433737759004540297983881173715313122856071614106574784849048940725657392394001911016977257819701369514389140165602677010008028587613286694080099778528622923329306307987515018836569245613386746942288048094602083796442744982204139779678405494032360116239392230497485353984808109878159478384787705829523456)) else (if i < 180 then 73163108942571733361052267031577250471841191907165420671748333618085518570635938317970199771979888721471315491359831075213213017461421912913184666692069535631800693435313138946464694330079924638227470146775502913008841215380922546588976806905783193107845715742413723367834073440596090334080169139500540938992034119560205997991987453032968929705862654186077304311601883196490374933512807535257565424276255073959861048652294195737945996223604291000286816881570049453701135253491831254766745378233553724229212436186345884460048580635195960551538688 else (if i < 181 then 75322263341282268393128643938384816028502913998302779729989844970789293487243850020928293287770480403736853035456200714546474102232423189540423058056937214398649543895825205133060833256787735777245967198445066393579926161686334251312085076473007409630417492017873474258555467743005780649538368622117019294806998511144105946406468025413889924253637372688473412817379745389253479507215057332052896373529350100911104598110966973832545656003697717371856187178352640 else 75322263341282268393128643938384816028502941018839598829716550529326585357247883060181805677998920775956900539963072844643053679577068982827721292740543346656226774652590080215093795085990347228497039477010607624815065388485660647802784119244683487013811763602805994000478187176302652910981173725996346442369827313982215186985217803617416304120033786679867103186892207173900082992768431089291083934881807008253018691056584137660355430640613723933188784012656640))))))))

def invData (i : ℕ) : ℕ :=
  (if i < 91 then (if i < 45 then (if i < 22 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 1 else 57639245440612202088810018429184419454018387779113337377996760176348049222706584) else (if i < 3 then 427531305408931130686403678668838555779605803830394800284724086617633713372310853 else (if i < 4 then 796149736432496267659256067374083311284864015488594402905289008334890712288911 else 92282445736892656967270870395747740112099395875302913479043961816432850252763844))) else (if i < 8 then (if i < 6 then 143417425502353817108160608057872097244828710755983127441255694818010478939645636 else (if i < 7 then 301226824351008044301650942553531127188956652253945954706466835156925682578979906 else 157878516017775625399484339267400476664996872064252088722141387859778931228457701)) else (if i < 9 then 194156613066826460128858125461492716921173287034023019760113111599185491598685706 else (if i < 10 then 288782826353072977856410953129659685979956707117419549503501118797454824461019780 else 57659931785910514767235260246722260286319112875784112840891926963212013490741130)))) else (if i < 16 then (if i < 13 then (if i < 12 then 38039698278693388751361687235603427892593499827144523819677011283527203068651613 else 531441) else (if i < 14 then 104768311141631597662904330999025960199738048427978748489420636356849888507468436862422 else (if i < 15 then 151110344666144476862636086327576805347969188783289298599440867047568132030309669 else 3))) else (if i < 19 then (if i < 17 then 284708080150299820263226782428248544082077846200427878847251384301328470426247312 else (if i < 18 then 293199651162403811799642781798927473959694206847396245439224519526273412849476765 else 313058210715780943170047305558657749244578350378223937557275420759497240479401469)) else (if i < 20 then 143417425502353817108160608057872097244828743196878521173895141329539319740113419 else (if i < 21 then 129920565874062715745129520190600963848147411604931147398311996452733256040127606 else 74943614010606376615913075543250041877028382748054336497625828086947041046590870))))) else (if i < 33 then (if i < 27 then (if i < 24 then (if i < 23 then 345202756207082755865665122746631950751469461501496520264157792955038160998038547 else 263383628479139927751087860387909394211397663100563051377766762619172841612428110) else (if i < 25 then 281050278192047578956199696552115470732412918839492754826236444480725736871869292 else (if i < 26 then 306679009663513910496175200059653196005231537711616358425514961353490179379978554 else 122430688281709545994513563801246857648324090124356901933147103904578619801447478))) else (if i < 30 then (if i < 28 then 202126889777613515645101106700169784407776718639195871691643233913430190549697257597471 else (if i < 29 then 60555941497773577244205496658699639856395957091287317333413501701428910264636256 else 363879329214676623546663495049381493322677311424743164891308064713073693751903995)) else (if i < 31 then 9 else (if i < 32 then 406403994634070233437281736294660229395397990764075929828088291688993641926792379 else 284777587112477514389473331686728507521722318927414003163987886362876418948548001)))) else (if i < 39 then (if i < 36 then (if i < 34 then 407564491418790253524905552331820653888121568478297948192979948362650079331497858 else (if i < 35 then 63705979830985206868491495267678730767193131041037247153767485639509385722130511 else 134465331756249440193658228074384861748023174039157864137394403221753130588061444)) else (if i < 37 then 316024684309975919274797387447283344494522695779333784932425475271212361202218849 else (if i < 38 then 36975922646655672474457072201212371018062276844982190222956695824372753412021451 else 253600674659313267498458343793235086219350482556601558198822315378747043379605475))) else (if i < 42 then (if i < 40 then 352299889119472252518543433799969100030097526947751084838278606527246899903796092 else (if i < 41 then 372520393261760379192278471989457989111381559690538294418946400738667553574272973 else 104791532403038659510896798527671171466846850379328358364965218452794091262335997611704)) else (if i < 43 then 93589069557240496385996755603962866734503119741417725032857896032227895113790834 else (if i < 44 then 94755393034164744777128618116265466958502648856270350601906636473773885133421048 else 46651631160273405151297580972631939204654830232709959967631447236484423906076897)))))) else (if i < 68 then (if i < 56 then (if i < 50 then (if i < 47 then (if i < 46 then 27 else 313058210715780943170047305558657749244539768419628623896842654505241487384717102) else (if i < 48 then 57912055420429952845320976197423146825079692631676416689244637858703532594613740 else (if i < 49 then 211583628195369157805568240876003973893038364764744349337395192176853336339097287 else 11560799614927137212092289943955810180399397360506951499495189091956753236115592))) else (if i < 53 then (if i < 51 then 357696236466665645235695537409886735294932364336028894154013164018045027523883940 else (if i < 52 then 182887132234093827077955300109718108715113901885418618053200169109011733725068865 else 295017128434266107276696083037250592531335631415543160635469612240994545863287521)) else (if i < 54 then 309251040624172300893508031290705251408640548508409289957191850890407661410664052 else (if i < 55 then 99246639132464176785544668455924587038259940569149757745020276316059689778256094 else 182081780903006460416936636695209080611300900857515969124325644647817834709021761911709)))) else (if i < 62 then (if i < 59 then (if i < 57 then 247988904013318146716079895139048585736513132267787517400056277842814637617869418 else (if i < 58 then 64824681181728057646052132594067158029007223481081305011779852921450954516110708 else 100495010130349742994598232006397530202667865445644137214292226275049730369992110)) else (if i < 60 then 422646651184742757301779784034176686487999443828751460238526169813871483195337251 else (if i < 61 then 81 else 113070592456704852932815936246227412441608447857526816119434484336573033347108422))) else (if i < 65 then (if i < 63 then 88839147336408308924931666507231145875402645178877244151155082444283039397198408 else (if i < 64 then 187424469308435247275025255487263852628326212326884018071789936606883358560142860 else 6319176372416989465142422220701075060941476193859828172824004125806957324313884)) else (if i < 66 then 424831758444242568358090768959815914761427107822250850174057100816653038817687661 else (if i < 67 then 216300175529364938277438844681364745963281925035037288126973461682539111057456669 else 329198142321472208162322075503031838175150230424587609886931191575424024002243533))))) else (if i < 79 then (if i < 73 then (if i < 70 then (if i < 69 then 304319421199375734000648419744588221188932426337950465645240324304176780384582175 else 182083931019803410588047050355268822395292456593752044112801994841886742371509499018124) else (if i < 71 then 233976278881627819807269194199192328865109677275887082174376179554743988259419732 else (if i < 72 then 393043419206393822998293319501944668681656316779384062154967980366556772281743506 else 304117048106282690262830550758050528771966558603590371693970135015560058783111171))) else (if i < 76 then (if i < 74 then 245234407703885911386992577307924442613178477936122505324029905196477725784919161 else (if i < 75 then 86279765733236030033679973553777096158521074431452844860489504860095733339913825 else 243)) else (if i < 77 then 66798458821689950021445987660187448085520834350203664011983040393181364229592171 else (if i < 78 then 357534750260623035096173877197726401878844124693816447760121383412227878775333672 else 215210578079119273860404353042341031315518290755909122887275900585191430767886599)))) else (if i < 85 then (if i < 82 then (if i < 80 then 169204917371966229038866097518497430958990756554154410508319772350056643255584187 else (if i < 81 then 17482887700531673587086629591315177665695659023732949065019265175296455198051823 else 189607781928899126624064018043736293365146781497747441488362974261569443076645803)) else (if i < 83 then 293931500305038920125557639749837935109687646535113657186816655316992662832743639 else (if i < 84 then 187437721844209336652977063904025864534266239821578765418913978073466821965974893991474 else 353478089784016380305106427256877517533783447112227897858156074670289335035685273))) else (if i < 88 then (if i < 86 then 93706952926654143004979945507479276844857473656075660841012220053561582906791331 else (if i < 87 then 324017118730238528849624245434773485071543468655060553832066940091254917249198267 else 230674252367641619239265368447581160553172048318735509672282673336644804340223323)) else (if i < 89 then 140579793654040224254798418694612863948895577600226340722338867176847452305248322 else (if i < 90 then 164466309877786440090260793625723695620949973204625238567430687052552864588533362 else 729))))))) else (if i < 136 then (if i < 113 then (if i < 102 then (if i < 96 then (if i < 93 then (if i < 92 then 137561841264040958991279090858031934058952668119827308735801490734306030645376710 else 112023975008080579542006826497543627813352721193726860002761938500606567166654850) else (if i < 94 then 356382923937624893713819018360985500009860988808514518573625547605136544327409174 else (if i < 95 then 297306433003200573235236564471768398742613980699031969440836599561440536857691643 else 262394439722644527455347716770113412354382456975357202241473257919498999144923789))) else (if i < 99 then (if i < 97 then 184869391674686320764576251320667924149286767882394809348114477495978127690937771 else (if i < 98 then 316177685155038392025883290909112974455859191545557560431162928104568239549224330274731 else 286893559821510835779796346225835060334638159241265753569668211166466417814232811)) else (if i < 100 then 171640906713859692092786444708643100625192036179545694873619590009518961245392754 else (if i < 101 then 263981276950598976536825814254582270469476495322171813498147032174869345818596598 else 169656179783876366546873598776204705757624554322769202068088236003294074435559812)))) else (if i < 107 then (if i < 104 then (if i < 103 then 158405399462493461485748410879765990480633728113916315543206804906676802008057792 else 14077022889542137958859088438609055579267273033578629774816117434236985060224107) else (if i < 105 then 355181603098866517008997018619156586189090051727453128978164282877783373289400930 else (if i < 106 then 2187 else 317208428595266322650636214454889044807617991777318043124812092570774312612894248))) else (if i < 110 then (if i < 108 then 210917297011777523124802796769768844427388328295493605258893038937041920343378642 else (if i < 109 then 375617392677617441312780549107800634632707649786332197743253155226864429613030988 else 292801517857826170984569726811948162349472647583636134916524027685528809248076769)) else (if i < 111 then 282140035623140982991558063212104109466981501819998938084610522371359515358174728 else (if i < 112 then 57560346747793640762662010727335350881140303628716301502675775379913250926712528414682 else 144792196858222094513065390344203816754134761315253320651230429447176886602132856))))) else (if i < 124 then (if i < 118 then (if i < 115 then (if i < 114 then 287811962631302464805093682709784083547734786192723649434872238775160334187228406 else 301844320444580731176076905187084269605467665250851005800356979031277685573300308) else (if i < 116 then 3131965665367790933269248954303459564677429359635735283462592500748624697 else (if i < 117 then 3131965665367790933269248844019174801952497916549786097004858780633154120 else 57851103534094033852111387664410357643887569258816696335561698562027737174990824))) else (if i < 121 then (if i < 119 then 2262807599816186483860906827013157775060780 else (if i < 120 then 228019957023002618572652615532749574624611109894387490423837019512054418467841490 else 6561)) else (if i < 122 then 17523511005092919114766661075923524 else (if i < 123 then 361640764385273202645823402189114013572218708073735101897259767502004088207551793 else 109991853490174308614055796538308023755226438106438951798149331957312836113134536)))) else (if i < 130 then (if i < 127 then (if i < 125 then 176509574096589195474443974924122547052801576048381901501278067670211926942341183 else (if i < 126 then 37412032266932977321197685039507041453069810507704799488493376798993327286625651621 else 201788501100005871844430059160846926801067650663954372971905159149592747692657956)) else (if i < 128 then 138998212546290690897805662426161767414826093759234418486578159567520289563178176 else (if i < 129 then 118784903616438628881030981564064858603599911693610854176767758533400708278336920 else 223577199494505519085474619968702077057142431440454919982380802277790647469401948))) else (if i < 133 then (if i < 131 then 26520551440196078390692456535335298074457390989684350998346788599657765069467162 else (if i < 132 then 173355444564584872958899649325254981515650088480979737634852239190671258920051771 else 250694135199078531340987026162356853323172016060063691828451933350125781426415339)) else (if i < 134 then 214577488205331401585362033063683356953691369087051781001700892202372232397820197 else (if i < 135 then 355181603098866517008997018619156648336229760716919126839180973938006448437210912 else 19683)))))) else (if i < 159 then (if i < 147 then (if i < 141 then (if i < 138 then (if i < 137 then 315341471220695144845526266648098209845852776384272841831590781538939697073418020 else 393835824903214386717674512191261160246221147552652801424334790258228490615157246) else (if i < 139 then 257593105116969324767533063400111063888725420996965402958638720467392259893018890 else (if i < 140 then 43540295161600355020098698941783074185801969927765731643786699934193946909173952325033 else 251941687043133357289320211523060128477813511673108521928821591557698661800403644))) else (if i < 144 then (if i < 142 then 380394882985441306115469207815736372108751579595387566745519722270378396305029859 else (if i < 143 then 175000332756403627877797097210654029673997205207330603007482325338822825922571048 else 176708347557541593152265794269109637123122085080146152148843117151892540579823419)) else (if i < 145 then 391593368096316955173020340469925849929463459787700722840149412507799762530547155 else (if i < 146 then 44291687526289258817516385616671672557378871547119295624808156826525062963071575 else 355181603098866517008997018619156681631633621751566768362289914609838298362725682)))) else (if i < 153 then (if i < 150 then (if i < 148 then 216014100465688296271383454681998543635059179483941731124794347737462766987767001 else (if i < 149 then 378555687798067248477667671556599998536903100749710706791816546105789019192994166 else 95117596007084763200069448662947400000993449829076969701386063698428720734676688)) else (if i < 151 then 59049 else (if i < 152 then 306635514621721022130679748482754361146625276913032888528745624071073097014930215 else 24768745967581218839914763929645120839853138035715124850286140554774116741503723))) else (if i < 156 then (if i < 154 then 58315037743523150822417205408304717062176367047578622457874693498099840459908252766347 else (if i < 155 then 175409157630212398115141346799980623462015226536725866217886131715429625155480967 else 398569139091415140207353741184673520552703456693989027704729217284890620253832581)) else (if i < 157 then 287800969204272942137987694024325885257689980378344265851942958359688476793350831 else (if i < 158 then 203622014976424299422688725320606942417665626993229360075598510765802406209266581 else 140579793654040224254798418694613015002829021949708625940712146719077459556204791))))) else (if i < 170 then (if i < 164 then (if i < 161 then (if i < 160 then 14077022889542137958859088438609055577327725979514774382275402192617622048471962 else 355181603098866517008997018619156620125674275320421157696207901568494734115523227) else (if i < 162 then 216014100465688296271383454681998562880291576157864977663912489542481993130536610 else (if i < 163 then 9798780696934095657016791891976792377579505851214582828028688768688272892793565 else 101893124372477295823361919576539529501889487779346889197441969928740414801673111))) else (if i < 167 then (if i < 165 then 340932838927514132906567394290711948361838085149232919272891722729701451533530424 else (if i < 166 then 177147 else 155905088296185595890355986784033897603205986777667852395565238810441467178477723)) else (if i < 168 then 57453270931305522241363410456360210038360827964159767076553535715281649334823220515215 else (if i < 169 then 383406261630271646768922333786374020566104342303522744319914482798771189599328131 else 410707521692095728775846779977612495466518291904825551905999308981157325097890267)))) else (if i < 176 then (if i < 173 then (if i < 171 then 331144241541427357541841830034908561370589116723055458234939376937272804180735497 else (if i < 172 then 329179995179952648833463348115386088668861465538177176099827889644141785269610774 else 291013964542345137374335469153131901857320515503532065602835750558528486199319877)) else (if i < 174 then 170201728030875777977182168570560724317389981582893961712811725180302006072025924 else (if i < 175 then 78116956900692521639633066336000923458598766252837010306429664700509145386874234 else 241107477043119813221886301932107485439267482689770685157983103377239956719218204))) else (if i < 179 then (if i < 177 then 3398051420464562584037209782988665383608633117579564619789945570053933618901196 else (if i < 178 then 131920552933515511334374125479708586909700512566472523098853732127688145533320775 else 398930747920751467408364378812710869147021546794571696090981707224025261177280514)) else (if i < 180 then 137977415215339480420768603364357093499980310087394363431806091033439326738402168 else (if i < 181 then 347516765838425863069006527533410512331664479298015306100728586191497171994399490 else 57291582148174869373860303219867627882195836599206927943132001121299793115745390112807))))))))

end DM.Atlas
end

/-! ## RankInv -/

section
namespace DM.Atlas

set_option maxRecDepth 8000 in
set_option maxHeartbeats 30000000 in
lemma hchecked : tests (checkInv 182 packData invData) 182 = true := by decide +kernel

lemma hinv (i : Fin 182) : checkInv 182 packData invData i = true :=
  tested hchecked _ i.isLt

end DM.Atlas
end

/-! ## RankRows -/

section
namespace DM.Atlas

def h (i j : ℕ) : ℤ := ((hdata / 4^(13*i+j) % 4 : ℕ) : ℤ) - 1

abbrev Pair := ℤ × ℤ

def scaleInt (a : ℤ) (z : Pair) : Pair := (a*z.1, a*z.2)
def pmul (z w : Pair) : Pair := (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1)
def padd (z w : Pair) : Pair := (z.1+w.1, z.2+w.2)

def ps (f : ℕ → Pair) : ℕ → Pair
  | 0 => (0,0)
  | n+1 => padd (ps f n) (f n)

def root (b i : ℕ) : Pair :=
  if i = 12 then (1,0) else
    let t : ℤ := if (b / 2^i) % 2 = 1 then -1 else 1
    if i < 6 then (0,t) else (t,0)

def valPair (b i : ℕ) : Pair :=
  pmul (root b i) (ps (fun j => scaleInt (h i j) (root b j)) 13)

def factor (b i : ℕ) : Pair :=
  if i = 12 then (1,0) else scaleInt (-1) (valPair b i)

def verified (r : ℕ) : Bool := decide (r < 13) ||
  (ps (valPair ((r - 13) / 4)) 13 == ((0,0) : Pair))

def mainTerm (b m i j : ℕ) : Pair :=
  if m = 0 then
    if j = 13 then (0,0) else pmul (factor b i) (root b j)
  else if j = 13 then factor b i else (0,0)

def projected (e : ℕ) (z : Pair) : ℤ := if e = 0 then z.1 else z.2

def gauge (r : ℕ) : ℕ := if r < 12 then 15*r else 12

def entry (r k : ℕ) : ℤ :=
  if r < 13 then if k = gauge r then 1 else 0 else
  let v := r - 13
  projected (v % 2) (mainTerm (v / 4) (v / 2 % 2) (k / 14) (k % 14))

def raw (i j : ℕ) := entry (labels i) j

lemma hsymmAll : tests (fun i => tests (fun j => h i j == h j i) 13) 13 = true := by
  decide +kernel

end DM.Atlas
end

/-! ## RankTests -/

section
namespace DM.Atlas

def required (i : ℕ) : Bool := verified (labels i) && (packData i == packed raw 182 i)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8000 in
lemma ok0 : tests (fun j => required (j+0)) 13 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8000 in
lemma ok13 : tests (fun j => required (j+13)) 13 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8000 in
lemma ok26 : tests (fun j => required (j+26)) 13 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8000 in
lemma ok39 : tests (fun j => required (j+39)) 13 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8000 in
lemma ok52 : tests (fun j => required (j+52)) 13 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8000 in
lemma ok65 : tests (fun j => required (j+65)) 13 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8000 in
lemma ok78 : tests (fun j => required (j+78)) 13 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8000 in
lemma ok91 : tests (fun j => required (j+91)) 13 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8000 in
lemma ok104 : tests (fun j => required (j+104)) 13 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8000 in
lemma ok117 : tests (fun j => required (j+117)) 13 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8000 in
lemma ok130 : tests (fun j => required (j+130)) 13 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8000 in
lemma ok143 : tests (fun j => required (j+143)) 13 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8000 in
lemma ok156 : tests (fun j => required (j+156)) 13 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8000 in
lemma ok169 : tests (fun j => required (j+169)) 13 = true := by decide +kernel

lemma requiredOf (n k : ℕ) (h : tests (fun j => required (j+k)) n = true)
    (i : ℕ) (hl : k ≤ i) (hu : i < k+n) : required i = true := by
  have e := tested h (i-k) (by omega)
  exact Nat.sub_add_cancel hl ▸ e

lemma allRows (i : ℕ) (hi : i < 182) : required i = true := by
  by_cases h0 : i < 13
  · exact requiredOf 13 0 ok0 i (by omega) h0
  by_cases h13 : i < 26
  · exact requiredOf 13 13 ok13 i (by omega) h13
  by_cases h26 : i < 39
  · exact requiredOf 13 26 ok26 i (by omega) h26
  by_cases h39 : i < 52
  · exact requiredOf 13 39 ok39 i (by omega) h39
  by_cases h52 : i < 65
  · exact requiredOf 13 52 ok52 i (by omega) h52
  by_cases h65 : i < 78
  · exact requiredOf 13 65 ok65 i (by omega) h65
  by_cases h78 : i < 91
  · exact requiredOf 13 78 ok78 i (by omega) h78
  by_cases h91 : i < 104
  · exact requiredOf 13 91 ok91 i (by omega) h91
  by_cases h104 : i < 117
  · exact requiredOf 13 104 ok104 i (by omega) h104
  by_cases h117 : i < 130
  · exact requiredOf 13 117 ok117 i (by omega) h117
  by_cases h130 : i < 143
  · exact requiredOf 13 130 ok130 i (by omega) h130
  by_cases h143 : i < 156
  · exact requiredOf 13 143 ok143 i (by omega) h143
  by_cases h156 : i < 169
  · exact requiredOf 13 156 ok156 i (by omega) h156
  by_cases h169 : i < 182
  · exact requiredOf 13 169 ok169 i (by omega) h169
  omega

lemma rowsOk (i : Fin 182) : verified (labels i) = true ∧ packData i = packed raw 182 i := by
  simpa only [required, Bool.and_eq_true, beq_iff_eq] using allRows i i.isLt

end DM.Atlas
end

/-! ## RankBridge -/

section
namespace DM.Atlas

abbrev Idx := Option (Fin 12)

def enc : Idx → ℕ
  | none => 12
  | some i => i.val

def enc2 : Option Idx → ℕ
  | none => 13
  | some i => enc i

def atoms (p : Pair) : ℂ := ⟨p.1, p.2⟩

lemma atoms_scale (a : ℤ) (p : Pair) :
    atoms (scaleInt a p) = (a : ℂ) * atoms p := by
  apply Complex.ext <;> simp [atoms, scaleInt]

lemma atoms_pmul (p q : Pair) : atoms (pmul p q) = atoms p * atoms q := by
  apply Complex.ext <;> simp [atoms, pmul]

lemma atoms_ps (f : ℕ → Pair) (n : ℕ) :
    atoms (ps f n) = ∑ i : Fin n, atoms (f i) := by
  induction n with
  | zero => apply Complex.ext <;> simp [ps, atoms]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, ps]
    change atoms (padd (ps f n) (f n)) = (∑ i : Fin n, atoms (f i)) + atoms (f n)
    rw [← ih]
    apply Complex.ext <;> simp [padd, atoms]

lemma atoms_ps13 (f : ℕ → Pair) :
    atoms (ps f 13) = ∑ i : Idx, atoms (f (enc i)) := by
  rw [atoms_ps, Fintype.sum_option, Fin.sum_univ_castSucc, add_comm]
  rfl

lemma enc_lt (i : Idx) : enc i < 13 := by
  cases i with
  | none => decide
  | some i => exact Nat.lt_succ_of_lt i.isLt

lemma enc2_lt (i : Option Idx) : enc2 i < 14 := by
  cases i with
  | none => decide
  | some i => exact Nat.lt_succ_of_lt (enc_lt i)

def hR (i j : Idx) : ℝ := ↑(h (enc i) (enc j))
def sR (i : Fin 12) : ℝ := if i.val < 6 then -1 else 1
def pt (b : ℕ) (i : Idx) : ℂ := atoms (root b (enc i))

lemma hR_symm (i j : Idx) : hR i j = hR j i := by
  have h0 := tested (tested hsymmAll _ (enc_lt i)) _ (enc_lt j)
  exact congrArg (Int.cast : ℤ → ℝ) (eq_of_beq h0)

lemma atoms_valPair (b : ℕ) (i : Idx) :
    atoms (valPair b (enc i)) = pt b i * dot (hR i) (pt b) := by
  rw [valPair, atoms_pmul, atoms_ps13]
  simp only [atoms_scale, dot, hR, Complex.ofReal_intCast, pt]

lemma dir_pt (b : ℕ) : direction sR (pt b) := by
  constructor
  · apply Complex.ext <;> simp [pt, root, enc, atoms]
  intro i
  have hn : i.val ≠ 12 := by omega
  by_cases hi : i.val < 6 <;> by_cases hp : b / 2^i.val % 2 = 1 <;>
    apply Complex.ext <;> simp [pt, sR, root, atoms, enc, hn, hi, hp, pow_two]

lemma quad_pt (b : ℕ) (hb : ps (valPair b) 13 = (0,0)) : quad hR (pt b) = 0 := by
  have eq := atoms_ps13 (valPair b)
  rw [hb] at eq
  simp only [atoms_valPair, dot, Finset.mul_sum] at eq
  rw [quad]
  convert eq.symm using 1
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  · apply Complex.ext <;> simp [atoms]

def lambda (b : ℕ) (i : Idx) : ℂ := atoms (factor b (enc i))

lemma lambda_sum (b : ℕ) (f : Idx → ℂ) :
    ∑ i, lambda b i * f i = lhs hR (pt b) f := by
  rw [Fintype.sum_option, lhs]
  have hz : lambda b none = 1 := by apply Complex.ext <;> simp [lambda, factor, enc, atoms]
  rw [hz, one_mul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hh : enc (some i) ≠ 12 := ne_of_lt i.isLt
  rw [lambda, factor, if_neg hh, atoms_scale, atoms_valPair]
  simp

end DM.Atlas
end

/-! ## RankCoordinates -/

section
namespace DM.Atlas

def flatten : (Idx × Option Idx) ≃ Fin 182 :=
  (Equiv.prodCongr finSuccEquivLast.symm
    ((Equiv.optionCongr finSuccEquivLast.symm).trans finSuccEquivLast.symm)).trans
    finProdFinEquiv

lemma flat_val (i : Idx) (j : Option Idx) :
    (flatten (i,j)).val = enc i * 14 + enc2 j := by
  revert i j
  decide +kernel

def read (a : Idx → Idx → ℝ) (c : Idx → ℝ) (i : Idx) : Option Idx → ℝ
  | none => c i
  | some j => a i j

def vect (a : Idx → Idx → ℝ) (c : Idx → ℝ) (k : Fin 182) : ℝ :=
  read a c (flatten.symm k).1 (flatten.symm k).2

lemma vect_flat (a : Idx → Idx → ℝ) (c : Idx → ℝ) (i : Idx) (j : Option Idx) :
    vect a c (flatten (i,j)) = read a c i j := by
  simp only [vect, Equiv.symm_apply_apply]

lemma projectSum (f : Idx → Option Idx → Pair) (v : Idx → Option Idx → ℝ)
    (h : (∑ i, ∑ j, atoms (f i j) * v i j) = 0) (e : ℕ) :
    (∑ i, ∑ j, (projected e (f i j) : ℝ) * v i j) = 0 := by
  by_cases he : e = 0
  · simpa [Complex.re_sum, projected, he, atoms] using congrArg Complex.re h
  · simpa [Complex.im_sum, projected, he, atoms] using congrArg Complex.im h

lemma liftSum (b m : ℕ) (a : Idx → Idx → ℝ) (c : Idx → ℝ)
    (ha : lhs hR (pt b) (fun i => dot (a i) (pt b)) = 0)
    (hc : lhs hR (pt b) (fun i => ↑(c i)) = 0) :
    (∑ i, ∑ j, atoms (mainTerm b m (enc i) (enc2 j)) * read a c i j) = 0 := by
  have h0 : atoms (0, 0) = 0 := by apply Complex.ext <;> simp [atoms]
  have hi (i : Idx) : enc i ≠ 13 := ne_of_lt (enc_lt i)
  by_cases hm : m = 0
  · rw [← ha, ← lambda_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fintype.sum_option]
    simp only [read, enc2, mainTerm, hm, if_true, hi, if_false, h0, zero_mul, zero_add,
      atoms_pmul, dot, Finset.mul_sum, lambda, pt]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · rw [← hc, ← lambda_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fintype.sum_option]
    simp [read, enc2, mainTerm, hm, hi, h0, lambda]

lemma entryMain (r : ℕ) (hr : 13 ≤ r) (i : Idx) (j : Option Idx) :
    entry r (flatten (i,j)).val =
      projected ((r - 13) % 2)
       (mainTerm ((r-13) / 4) ((r-13) / 2 % 2) (enc i) (enc2 j)) := by
  rw [entry, if_neg (Nat.not_lt.mpr hr), flat_val]
  have hh := Nat.mul_add_mod_of_lt (a := enc i) (enc2_lt j)
  have hk : (enc i * 14 + enc2 j) / 14 = enc i := by
    rw [mul_comm, Nat.mul_add_div (by decide : 0 < 14), Nat.div_eq_of_lt (enc2_lt j), add_zero]
  simp only [hk, hh]

lemma rowMain (r : ℕ) (hr : 13 ≤ r) (ho : verified r = true)
    (a : Idx → Idx → ℝ) (c : Idx → ℝ)
    (hc : ∀ y, direction sR y → quad hR y = 0 →
      lhs hR y (fun i => dot (a i) y) = 0 ∧ lhs hR y (fun i => (c i : ℂ)) = 0) :
    (∑ k : Fin 182, (entry r k : ℝ) * vect a c k) = 0 := by
  simp only [verified, decide_eq_true_eq, Bool.or_eq_true, Nat.not_lt.mpr hr, false_or,
    beq_iff_eq] at ho
  obtain ⟨ha,hb⟩ := hc _ (dir_pt _) (quad_pt _ ho)
  have e := projectSum _ _ (liftSum _ ((r-13) / 2 % 2) a c ha hb) ((r-13) % 2)
  rw [← Equiv.sum_comp flatten, Fintype.sum_prod_type]
  simp only [entryMain r hr, vect_flat]
  exact e

end DM.Atlas
end

/-! ## Rank -/

section
namespace DM.Atlas

lemma rowGauge (r : ℕ) (hr : r < 13)
    (a : Idx → Idx → ℝ) (c : Idx → ℝ)
    (ha : ∀ i, a (some i) (some i) = 0) (hu : a (some 0) none = 0) :
    (∑ k : Fin 182, (entry r k : ℝ) * vect a c k) = 0 := by
  have h : ∃ k : Fin 182, k.val = gauge r ∧ vect a c k = 0 := by
    by_cases hi : r < 12
    · let i : Fin 12 := ⟨r,hi⟩
      refine ⟨flatten (some i,some (some i)), ?_, by rw [vect_flat]; exact ha i⟩
      rw [flat_val, gauge, if_pos hi]
      change r * 14 + r = 15*r
      omega
    · refine ⟨flatten (some 0,some none), ?_, by rw [vect_flat]; exact hu⟩
      rw [flat_val, gauge, if_neg hi]
      rfl
  obtain ⟨k, hk, hv⟩ := h
  rw [Finset.sum_eq_single k]
  · rw [hv, mul_zero]
  · intro j _ hj
    have hn : j.val ≠ gauge r := fun e => hj (Fin.ext (e.trans hk.symm))
    simp [entry, hr, hn]
  · simp

lemma rigid_proof : rigid sR hR 0 := by
  intro a c ha hu hm
  have hzero : vect a c = 0 := by
    refine full (n := 182) (by decide) raw packData invData (fun i => (rowsOk i).2) hinv _ ?_
    intro i
    by_cases hr : labels i < 13
    · exact rowGauge _ hr _ _ ha hu
    · exact rowMain _ (Nat.le_of_not_lt hr) (rowsOk i).1 _ _ hm
  constructor
  · funext i j
    have h := congrFun hzero (flatten (i, some j))
    rw [vect_flat] at h
    exact h
  · funext i
    have h := congrFun hzero (flatten (i, none))
    rw [vect_flat] at h
    exact h

end DM.Atlas

namespace DM
open Atlas

theorem certificate : ∃ (s : Fin 12 → ℝ) (H : Option (Fin 12) → Option (Fin 12) → ℝ)
    (u : Fin 12), (∀ i, s i = 1 ∨ s i = -1) ∧ s u = -1 ∧
      (∀ i j, H i j = H j i) ∧ rigid s H u := by
  refine ⟨sR, hR, 0, ?_, by rfl, hR_symm, rigid_proof⟩
  intro i
  unfold sR
  split <;> simp

end DM
end

/-! ## Close -/

section
namespace DM
open Filter Topology

theorem impossible : ¬claim := by
  intro h
  obtain ⟨s, H, u, hs, hu, hH, hr⟩ := certificate
  obtain ⟨tp, ht, hp, hg⟩ := goodSeq s H hs
  have hm := fun n => transfer h s H (tp n) hs (hg n)
  obtain ⟨r, a, b, A, B, hstrict, ha, hb, hd, hz, hn, hmany⟩ :=
    normalize s H u hs hH hu tp ht hp hm
  have hf := fun n => realFiber s H (tp (r n)) (a n) (b n) (hg (r n))
    (Bez.all_real s H (tp (r n)) _ _ hs (hg (r n)) (hmany n))
  exact hn (hr A B hd hz (obstruction s H hH (tp ∘ r) a b A B
    (ht.comp hstrict.tendsto_atTop) (fun n => hp (r n)) ha hb hf u hu))

end DM
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_finance_martingale_transport_support.main) :=
  DM.impossible
