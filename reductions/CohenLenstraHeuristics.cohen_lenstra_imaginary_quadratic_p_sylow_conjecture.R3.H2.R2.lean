import OMAReductions.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R3

-- Reduction CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture.R3.H2.R2 of step CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture.R3.H2
-- Credit: @erubboli

/-!
Conditional factorial moments of a single kernel quotient suffice.
The order t probe is the product of R - p^i for 0 ≤ i < t, where R is
the size of the next layer. It counts ordered independent t-tuples in
that elementary abelian layer. The expected value is the number of
independent tuples in the current layer divided by p^(rt), as a uniform
square matrix kills each fixed tuple with probability p^(-rt).

The group argument bounds the possible next ranks by the current rank r.
The probes then give a finite triangular system. Inverting it uses no
lower bound on the frequency of the preceding history.
-/

namespace OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R3_H2_R2

open CohenLenstraHeuristics Filter Finset
open scoped Classical NumberField Topology

/-- Arithmetic input: one conditional tuple-count estimate per order,
using the actual cardinality without filtering by the next rank. -/
def H1 : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ h : ℕ → ℕ, Antitone h → ∀ j : ℕ,
  let B := p ^ (∑ i ∈ range (j+1), h i)
  let E (d : ℤ) : Prop := ∃ (hs : Squarefree d) (hn : d ≠ 1),
    letI : Fact (Squarefree d) := ⟨hs⟩
    letI : Fact (d ≠ 1) := ⟨hn⟩
    let A := ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0))
    ∀ i < j+1, Nat.card (powMonoidHom (p^(i+1)) : A →* A).ker = p^(∑ u ∈ range (i+1), h u)
  let R (d : ℤ) : ℝ := if hd : Squarefree d ∧ d ≠ 1 then
      letI : Fact (Squarefree d) := ⟨hd.1⟩
      letI : Fact (d ≠ 1) := ⟨hd.2⟩
      let A := ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0))
      (Nat.card (powMonoidHom (p^(j+2)) : A →* A).ker : ℝ) / B
    else 0
  ∀ t ≤ h j, Tendsto (fun X =>
    (∑ d ∈ (imagQuadRadicandsUpTo X).filter E,
      ((∏ i ∈ range t, (R d - (p:ℝ)^i)) -
       (∏ i ∈ range t, ((p:ℝ)^(h j) - (p:ℝ)^i)) / (p:ℝ)^(h j*t))) /
      (imagQuadRadicandsUpTo X).card) atTop (𝓝 0)

/-- Finite identity for the factorial moments of the nullity distribution.
Order zero is the normalization identity. -/
def H2 : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ r t : ℕ, t ≤ r →
  let η (m : ℕ) : ℝ := ∏ i ∈ range m, (1 - 1 / (p : ℝ)^(i+1))
  ∑ s ∈ range (r+1), (∏ i ∈ range t, ((p:ℝ)^s - (p:ℝ)^i)) *
    ((η r)^2 / ((p:ℝ)^(s*s) * (η s)^2 * η (r-s))) =
      (∏ i ∈ range t, ((p:ℝ)^r - (p:ℝ)^i)) / (p:ℝ)^(r*t)

lemma layer {p : ℕ} [Fact p.Prime] (A : Type) [CommGroup A] [Finite A]
    (j r : ℕ) (hj : Nat.card (powMonoidHom (p^(j+1)) : A →* A).ker =
      Nat.card (powMonoidHom (p^j) : A →* A).ker * p^r) :
    ∃ s ≤ r, Nat.card (powMonoidHom (p^(j+2)) : A →* A).ker =
      Nat.card (powMonoidHom (p^(j+1)) : A →* A).ker * p^s := by
  let K (i : ℕ) := (powMonoidHom (p^i) : A →* A).ker
  let f (i : ℕ) : K (i+1) →* A := (powMonoidHom (p^i) : A →* A).comp (K (i+1)).subtype
  have mem (i : ℕ) (x : A) : x ∈ K i ↔ x ^ (p^i) = 1 := Iff.rfl
  have size (i : ℕ) : Nat.card (K (i+1)) = Nat.card (K i) * Nat.card (f i).range := by
    have sub : K i ≤ K (i+1) := by
      intro x hx
      rw [mem, pow_succ, pow_mul, (mem i x).mp hx, one_pow]
    let e : (f i).ker ≃ K i :=
      { toFun := fun x => ⟨x.val.val, x.property⟩
        invFun := fun x => ⟨⟨x.val, sub x.property⟩, x.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (f i).ker,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange (f i)).toEquiv, Nat.card_congr e, mul_comm]
  have incl : (f (j+1)).range ≤ (f j).range := by
    rintro y ⟨x, rfl⟩
    have hx : x.val ^ (p^(j+2)) = 1 := x.property
    have hm : x.val ^ p ∈ K (j+1) := by
      rw [mem, ← pow_mul, ← pow_succ']
      exact hx
    refine ⟨⟨x.val ^ p, hm⟩, ?_⟩
    change (x.val ^ p) ^ (p^j) = x.val ^ (p^(j+1))
    rw [← pow_mul, ← pow_succ']
  have eq : Nat.card (f j).range = p^r :=
    Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := K j)) ((size j).symm.trans hj)
  have dv := Subgroup.card_dvd_of_le incl
  rw [eq] at dv
  obtain ⟨s,hs,he⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp dv
  exact ⟨s,hs,(size (j+1)).trans (by rw [he])⟩

lemma triangular {r : ℕ} (w : ℕ → ℕ → ℝ) (F : ℕ → ℕ → ℝ)
    (vanish : ∀ t s, s < t → w t s = 0)
    (diag : ∀ t, w t t ≠ 0)
    (mom : ∀ t ≤ r, Tendsto (fun X => ∑ s ∈ range (r+1), w t s * F s X) atTop (𝓝 0)) :
    ∀ t ≤ r, Tendsto (F t) atTop (𝓝 0) := by
  suffices aux : ∀ d t : ℕ, t ≤ r → r - t ≤ d → Tendsto (F t) atTop (𝓝 0) from
    fun t ht => aux (r-t) t ht le_rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro t ht hdt
    let I := (range (r+1)).erase t
    have other (s : ℕ) (hs : s ∈ I) : Tendsto (fun X => w t s * F s X) atTop (𝓝 0) := by
      obtain ⟨hne,hs⟩ := mem_erase.mp hs
      have he := mem_range.mp hs
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [vanish t s hlt]
      simpa using (ih (r-s) (by omega) s (by omega) le_rfl).const_mul (w t s)
    have rest : Tendsto (fun X => ∑ s ∈ I, w t s * F s X) atTop (𝓝 0) := by
      simpa using (tendsto_finsetSum (f := fun s X => w t s * F s X) (a := fun _ => 0) I other)
    have diff := ((mom t ht).sub rest).div_const (w t t)
    rw [sub_zero, zero_div] at diff
    refine diff.congr' (Eventually.of_forall fun X => ?_)
    rw [← add_sum_erase _ _ (mem_range.mpr (show t < r+1 by omega))]
    unfold I
    rw [add_sub_cancel_right, mul_div_cancel_left₀ _ (diag t)]

lemma moments {r p : ℕ} (hp : 1 < (p:ℝ)) (B : Finset ℤ) (R : ℤ → ℝ)
    (support : ∀ d ∈ B, ∃ s ≤ r, R d = (p:ℝ)^s) (f : ℝ → ℝ) (q : ℕ → ℝ) (Z : ℝ) :
    (∑ s ∈ range (r+1), f ((p:ℝ)^s) *
      (((B.filter fun d => R d = (p:ℝ)^s).card : ℝ) / Z - q s * (B.card / Z))) =
      (∑ d ∈ B, (f (R d) - ∑ s ∈ range (r+1), f ((p:ℝ)^s) * q s)) / Z := by
  have hit : ∑ s ∈ range (r+1), f ((p:ℝ)^s) * ((B.filter fun d => R d = (p:ℝ)^s).card : ℝ) =
      ∑ d ∈ B, f (R d) := by
    simp_rw [← sum_boole, mul_sum, mul_ite, mul_one, mul_zero]
    rw [sum_comm]
    apply sum_congr rfl
    intro d hd
    obtain ⟨t, ht, he⟩ := support d hd
    rw [sum_eq_single_of_mem t (mem_range.mpr (show t < r+1 by omega))]
    · rw [if_pos he, he]
    · intro s _ hne
      exact if_neg (fun h => hne ((pow_right_strictMono₀ hp).injective (h.symm.trans he)))
  simp_rw [mul_sub, ← mul_div_assoc, ← mul_assoc]
  rw [sum_sub_distrib, ← sum_div, hit, ← sum_div, ← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul]
  ring

theorem main : H1 → H2 → OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R3.H2 := by
  intro h1 h2 p hp hp2 h hh j η E f transition
  have hp' : 1 < p := (Fact.out : p.Prime).one_lt
  have hpR : 1 < (p:ℝ) := by exact_mod_cast hp'
  let B := p ^ (∑ i ∈ range (j+1), h i)
  have hb : 0 < (B:ℝ) := by unfold B; positivity
  let R (d : ℤ) : ℝ := if hd : Squarefree d ∧ d ≠ 1 then
      let : Fact (Squarefree d) := ⟨hd.1⟩
      let : Fact (d ≠ 1) := ⟨hd.2⟩
      let A := ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0))
      (Nat.card (powMonoidHom (p^(j+2)) : A →* A).ker : ℝ) / B
    else 0
  let r := h j
  let D (X : ℕ) := (imagQuadRadicandsUpTo X).filter (E (j+1))
  have supp (X : ℕ) (d : ℤ) (hd : d ∈ D X) : ∃ s ≤ r, R d = (p:ℝ)^s := by
    obtain ⟨hs,hn,hist⟩ := (mem_filter.mp hd).2
    let : Fact (Squarefree d) := ⟨hs⟩
    let : Fact (d ≠ 1) := ⟨hn⟩
    let A := ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0))
    have prev : Nat.card (powMonoidHom (p^j) : A →* A).ker = p^(∑ i ∈ range j, h i) := by
      cases j with
      | zero => simp
      | succ j => exact hist j (by omega)
    have curr : Nat.card (powMonoidHom (p^(j+1)) : A →* A).ker = B := hist j (by omega)
    obtain ⟨s,hs',hk⟩ := layer (p := p) A j r (by rw [prev, curr]; unfold B r; rw [sum_range_succ,pow_add])
    refine ⟨s, hs', ?_⟩
    unfold R
    rw [dif_pos (show Squarefree d ∧ d ≠ 1 from ⟨hs,hn⟩)]
    change (Nat.card (powMonoidHom (p^(j+2)) : A →* A).ker : ℝ) / B = _
    rw [hk, curr, Nat.cast_mul, mul_div_cancel_left₀ _ hb.ne', Nat.cast_pow]
  let q (s : ℕ) := (η r)^2 / ((p:ℝ)^(s*s) * (η s)^2 * η (r-s))
  let F (s X : ℕ) := (((D X).filter fun d => R d = (p:ℝ)^s).card : ℝ) /
    (imagQuadRadicandsUpTo X).card - q s * ((D X).card / (imagQuadRadicandsUpTo X).card : ℝ)
  let w (t s : ℕ) := ∏ i ∈ range t, ((p:ℝ)^s - (p:ℝ)^i)
  have hv (t s : ℕ) (hst : s < t) : w t s = 0 :=
    prod_eq_zero (mem_range.mpr hst) (sub_self _)
  have diag (t : ℕ) : w t t ≠ 0 := prod_ne_zero_iff.mpr fun i hi =>
    sub_ne_zero.mpr ((pow_right_strictMono₀ hpR) (mem_range.mp hi)).ne'
  have hm (t : ℕ) (ht : t ≤ r) : Tendsto (fun X => ∑ s ∈ range (r+1), w t s * F s X)
      atTop (𝓝 0) := by
    refine (h1 p hp2 h hh j t ht).congr' (Eventually.of_forall fun X => ?_)
    have ha := moments hpR (D X) R (supp X)
      (fun x => ∏ i ∈ range t, (x - (p:ℝ)^i)) q (imagQuadRadicandsUpTo X).card
    have hid : ∑ s ∈ range (r+1), w t s * q s = w t r / (p:ℝ)^(r*t) := h2 p hp2 r t ht
    unfold w at hid
    rw [hid] at ha
    exact ha.symm
  have H := triangular w F hv diag hm (h (j+1)) (hh (Nat.le_succ j))
  refine H.congr' (Eventually.of_forall fun X => ?_)
  have hset : ((D X).filter fun d => R d = (p:ℝ)^(h (j+1))) =
      (imagQuadRadicandsUpTo X).filter (E (j+2)) := by
    ext d
    simp only [D, mem_filter]
    constructor
    · rintro ⟨⟨hd,hs,hn,hist⟩,he⟩
      let : Fact (Squarefree d) := ⟨hs⟩
      let : Fact (d ≠ 1) := ⟨hn⟩
      let A := ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0))
      refine ⟨hd,hs,hn,?_⟩
      dsimp only
      intro i hi
      by_cases hlt : i < j+1
      · exact hist i hlt
      have : i = j+1 := by omega
      subst i
      unfold R at he
      rw [dif_pos (show Squarefree d ∧ d ≠ 1 from ⟨hs,hn⟩)] at he
      change (Nat.card (powMonoidHom (p^(j+2)) : A →* A).ker : ℝ) / B = _ at he
      rw [div_eq_iff hb.ne', mul_comm] at he
      rw [sum_range_succ, pow_add p _ (h (j+1))]
      exact_mod_cast he
    · rintro ⟨hd,hs,hn,hist⟩
      let : Fact (Squarefree d) := ⟨hs⟩
      let : Fact (d ≠ 1) := ⟨hn⟩
      let A := ClassGroup (𝓞 (QuadraticAlgebra ℚ d 0))
      refine ⟨⟨hd,hs,hn,fun i hi => hist i (by omega)⟩, ?_⟩
      unfold R
      rw [dif_pos (show Squarefree d ∧ d ≠ 1 from ⟨hs,hn⟩)]
      change (Nat.card (powMonoidHom (p^(j+2)) : A →* A).ker : ℝ) / B = _
      have hlast := hist (j+1) (by omega)
      rw [sum_range_succ,pow_add p _ (h (j+1))] at hlast
      rw [hlast, Nat.cast_mul, Nat.cast_pow p (h (j+1)), mul_div_cancel_left₀ _ hb.ne']
  unfold F
  rw [hset]

end OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R3_H2_R2
