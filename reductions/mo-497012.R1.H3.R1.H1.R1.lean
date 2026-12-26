import OMAReductions.R_mo_497012_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_497012
open LaurentPolynomial (T)

namespace OMA.R_mo_497012_R1_H3_R1_H1_R1

private abbrev L := LaurentPolynomial ℤ

variable {G : Type*}

private theorem linear_apply (A : G → G →₀ L) (f : G →₀ L) (y : G) :
    Finsupp.linearCombination L A f y = ∑ x ∈ f.support, f x * A x y := by
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, smul_eq_mul]

private theorem linear_support (A : G → G →₀ L) (f : G →₀ L) {y : G}
    (h : Finsupp.linearCombination L A f y ≠ 0) :
    ∃ x ∈ f.support, A x y ≠ 0 := by
  classical
  by_contra! hn
  apply h
  rw [linear_apply]
  exact Finset.sum_eq_zero fun x hx => by rw [hn x hx, mul_zero]

private def degreeAtMost (p : L) (d : ℤ) : Prop :=
  ∀ n ∈ p.coeff.support, n ≤ d

private theorem degree_zero (d : ℤ) : degreeAtMost 0 d := by
  simp [degreeAtMost]

private theorem degree_one : degreeAtMost 1 0 := by
  intro n hn
  have hs : (1 : L).coeff.support ⊆ {0} := by
    simpa using LaurentPolynomial.support_C_mul_T (1 : ℤ) 0
  exact le_of_eq (Finset.mem_singleton.mp (hs hn))

private theorem degree_sum {ι : Type*} (s : Finset ι) (f : ι → L) (d : ℤ)
    (h : ∀ i ∈ s, degreeAtMost (f i) d) : degreeAtMost (∑ i ∈ s, f i) d := by
  intro n hn
  by_contra! hdn
  apply Finsupp.mem_support_iff.mp hn
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro i hi
  by_contra hn'
  exact (not_le.mpr hdn) (h i hi n (Finsupp.mem_support_iff.mpr hn'))

private theorem degree_mul {p q : L} {a b : ℤ}
    (hp : degreeAtMost p a) (hq : degreeAtMost q b) : degreeAtMost (p * q) (a + b) := by
  classical
  intro n hn
  obtain ⟨i, hi, j, hj, rfl⟩ :=
    Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset p q hn)
  exact add_le_add (hp i hi) (hq j hj)

private noncomputable def diff (A : G → G →₀ L) : Module.End L (G →₀ L) :=
  Finsupp.linearCombination L (fun x => Finsupp.single x 1 - A x)

/-- The finite geometric sum for the inverse column at a generator of length `len x`. -/
private noncomputable def inverseColumn (len : G → ℕ) (A : G → G →₀ L) (x : G) : G →₀ L :=
  ∑ k ∈ Finset.range (len x + 1), (diff A ^ k) (Finsupp.single x 1)

variable {dom : G → Prop} {len : G → ℕ} {A : G → G →₀ L}

private def Strict (dom : G → Prop) (len : G → ℕ) (A : G → G →₀ L) : Prop :=
  ∀ x, dom x → ∀ y, (Finsupp.single x (1 : L) - A x) y ≠ 0 →
    dom y ∧ len y < len x ∧ degreeAtMost ((Finsupp.single x (1 : L) - A x) y) (-1)

private theorem pow_support (h : Strict dom len A) {x : G} (hx : dom x) :
    ∀ k y, (diff A ^ k) (Finsupp.single x 1) y ≠ 0 → dom y ∧ len y + k ≤ len x := by
  classical
  intro k
  induction k with
  | zero =>
    intro y hy
    simp only [pow_zero, Module.End.one_apply] at hy
    have hyx : y = x := by
      by_contra hne
      exact hy (Finsupp.single_eq_of_ne hne)
    subst y
    exact ⟨hx, by simp⟩
  | succ k ih =>
    intro y hy
    rw [pow_succ', Module.End.mul_apply] at hy
    obtain ⟨z, hz, hzy⟩ := linear_support _ _ hy
    obtain ⟨hzd, hlen⟩ := ih z (Finsupp.mem_support_iff.mp hz)
    obtain ⟨hyd, hlt, _⟩ := h z hzd y hzy
    exact ⟨hyd, by omega⟩

private theorem pow_degree (h : Strict dom len A) {x : G} (hx : dom x) :
    ∀ (k : ℕ) y, degreeAtMost ((diff A ^ k) (Finsupp.single x 1) y) (-(k : ℤ)) := by
  classical
  intro k
  induction k with
  | zero =>
    intro y
    simp only [Nat.cast_zero, neg_zero, pow_zero, Module.End.one_apply]
    by_cases he : y = x
    · simpa [he] using degree_one
    · rw [Finsupp.single_eq_of_ne he]
      exact degree_zero _
  | succ k ih =>
    intro y
    rw [pow_succ', Module.End.mul_apply, diff, linear_apply]
    apply degree_sum
    intro j hj
    have hjd := (pow_support h hx k j (Finsupp.mem_support_iff.mp hj)).1
    by_cases hzero : (Finsupp.single j (1 : L) - A j) y = 0
    · simp only [hzero, mul_zero]
      exact degree_zero _
    · have hbound := (h j hjd y hzero).2.2
      rw [show -(↑(k + 1) : ℤ) = -(k : ℤ) + (-1) by omega]
      exact degree_mul (ih j) hbound

private theorem diff_eq (A : G → G →₀ L) :
    (1 : Module.End L (G →₀ L)) - diff A = Finsupp.linearCombination L A := by
  ext x
  simp [diff, LinearMap.sub_apply, Finsupp.linearCombination_single]

private theorem telescope (D : Module.End L (G →₀ L)) (f : G →₀ L) (n : ℕ) :
    (1 - D) (∑ k ∈ Finset.range n, (D ^ k) f) = f - (D ^ n) f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, map_add, ih, pow_succ', Module.End.mul_apply]
    simp only [LinearMap.sub_apply, Module.End.one_apply]
    abel

private theorem lift_inverse (A B : G → G →₀ L) (f : G →₀ L)
    (h : ∀ i ∈ f.support, Finsupp.linearCombination L A (B i) = Finsupp.single i 1) :
    Finsupp.linearCombination L A (Finsupp.linearCombination L B f) = f := by
  classical
  rw [Finsupp.linearCombination_apply L (v := B), map_finsuppSum]
  simp only [map_smul, Finsupp.sum]
  calc
    _ = ∑ i ∈ f.support, f i • Finsupp.single i 1 :=
      Finset.sum_congr rfl fun i hi => congrArg (f i • ·) (h i hi)
    _ = f := by simp only [Finsupp.smul_single_one]; exact Finsupp.sum_single f

private theorem inject_on_dom (h : Strict dom len A) {f g : G →₀ L}
    (hf : ∀ i, f i ≠ 0 → dom i) (hg : ∀ i, g i ≠ 0 → dom i)
    (he : Finsupp.linearCombination L A f = Finsupp.linearCombination L A g) : f = g := by
  classical
  let v := f - g
  have hdom : ∀ i ∈ v.support, dom i := by
    intro i hi
    by_cases hfi : f i = 0
    · apply hg i
      intro hgi
      exact Finsupp.mem_support_iff.mp hi (by simp [v, hfi, hgi])
    · exact hf i hfi
  have hv : Finsupp.linearCombination L A v = 0 := by simp [v, he]
  rw [← diff_eq, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at hv
  by_contra hne
  have hvne : v ≠ 0 := sub_ne_zero.mpr hne
  have hnonempty := Finsupp.support_nonempty_iff.mpr hvne
  obtain ⟨y, hy, hymax⟩ := Finset.exists_max_image v.support len hnonempty
  have hy' : diff A v y ≠ 0 := hv ▸ Finsupp.mem_support_iff.mp hy
  obtain ⟨x, hx, hxy⟩ := linear_support _ _ hy'
  exact (not_lt_of_ge (hymax x hx)) (h x (hdom x hx) y hxy).2.1

theorem inverse_facts (h : Strict dom len A)
    (hA : ∀ x y, dom x → A x y ≠ 0 → dom y) :
    let K := fun x => inverseColumn len A x
    (∀ x y, dom x → K x y ≠ 0 → dom y) ∧
    (∀ x, dom x → K x x = 1) ∧
    (∀ x y, dom x → y ≠ x → degreeAtMost (K x y) (-1)) ∧
    (∀ x, dom x → Finsupp.linearCombination L A (K x) = Finsupp.single x 1) ∧
    (∀ x, dom x → Finsupp.linearCombination L K (A x) = Finsupp.single x 1) := by
  classical
  intro K
  have Kapply (x y : G) :
      K x y = ∑ k ∈ Finset.range (len x + 1), (diff A ^ k) (Finsupp.single x 1) y := by
    simp only [K, inverseColumn, Finsupp.finsetSum_apply]
  have hdom (x y : G) (hx : dom x) (hy : K x y ≠ 0) : dom y := by
    by_contra hn
    apply hy
    rw [Kapply]
    exact Finset.sum_eq_zero fun k _ => by
      by_contra hne
      exact hn (pow_support h hx k y hne).1
  have hdiag (x : G) (hx : dom x) : K x x = 1 := by
    rw [Kapply, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
    · simp
    · intro k hk hne
      by_contra hz
      have hle := (pow_support h hx k x hz).2
      omega
  have hneg (x y : G) (hx : dom x) (hne : y ≠ x) : degreeAtMost (K x y) (-1) := by
    rw [Kapply]
    apply degree_sum
    intro k hk
    cases k with
    | zero =>
      simp only [pow_zero, Module.End.one_apply, Finsupp.single_eq_of_ne hne]
      exact degree_zero _
    | succ k =>
      intro n hn
      have hh := pow_degree h hx (k + 1) y n hn
      omega
  have hr (x : G) (hx : dom x) : Finsupp.linearCombination L A (K x) = Finsupp.single x 1 := by
    have hn : (diff A ^ (len x + 1)) (Finsupp.single x 1) = 0 := by
      apply Finsupp.ext
      intro y
      simp only [Finsupp.zero_apply]
      by_contra hny
      have hh := (pow_support h hx (len x + 1) y hny).2
      omega
    rw [← diff_eq, show K x = inverseColumn len A x from rfl, inverseColumn, telescope, hn, sub_zero]
  refine ⟨hdom, hdiag, hneg, hr, ?_⟩
  intro x hx
  apply inject_on_dom h
  · intro y hy
    obtain ⟨z, hz, hzy⟩ := linear_support K (A x) hy
    exact hdom z y (hA x z hx (Finsupp.mem_support_iff.mp hz)) hzy
  · intro y hy
    have he : y = x := by
      by_contra hne
      exact hy (Finsupp.single_eq_of_ne hne)
    exact he.symm ▸ hx
  · rw [Finsupp.linearCombination_single, one_smul]
    exact lift_inverse A K (A x) (fun i hi => hr i (hA x i hx (Finsupp.mem_support_iff.mp hi)))

open Classical in
private noncomputable def sphericalBar {r : ℕ} (M : CoxeterMatrix (Fin (r + 1)))
    (w : List (Fin (r + 1))) : M.Group →₀ L :=
  w.foldl (fun c s =>
    c.sum fun x p =>
      let xs := x * M.simple s
      let terms := if IsDominant M xs then
        inverseSimpleTerms x xs true (decide (M.toCoxeterSystem.length x <
          M.toCoxeterSystem.length xs))
      else [(x, 1, 1)]
      terms.foldl (fun acc (y, e, a) =>
        acc + Finsupp.single y (p * LaurentPolynomial.C a * T e)) 0)
    (Finsupp.single 1 1)

open Classical in
private def spherical {r : ℕ} (M : CoxeterMatrix (Fin (r + 1))) (x : M.Group)
    (c : M.Group →₀ L) : Prop :=
  c x = 1 ∧
  (∀ y, y ≠ x →
    if IsDominant M y ∧ bruhatLE M y x then
      ∃ p : Polynomial ℤ, c y = T 1 * p.toLaurent
    else c y = 0) ∧
  c = c.sum (fun y p => LaurentPolynomial.invert p •
    sphericalBar M (Classical.choose (M.toCoxeterSystem.exists_isReduced y)))

private noncomputable def twist {r : ℕ} (M : CoxeterMatrix (Fin (r + 1))) (x : M.Group)
    (c : M.Group →₀ L) : M.Group →₀ L :=
  c.sum fun y p => Finsupp.single y ((-1 : L) ^
    (M.toCoxeterSystem.length x + M.toCoxeterSystem.length y) * LaurentPolynomial.invert p)

theorem twist_apply {r : ℕ} (M : CoxeterMatrix (Fin (r + 1))) (x y : M.Group)
    (c : M.Group →₀ L) :
    twist M x c y = (-1 : L) ^
      (M.toCoxeterSystem.length x + M.toCoxeterSystem.length y) * LaurentPolynomial.invert (c y) := by
  classical
  simp only [twist, Finsupp.sum, Finsupp.finsetSum_apply]
  by_cases hy : y ∈ c.support
  · rw [Finset.sum_eq_single_of_mem y hy]
    · simp
    · intro i hi hiy
      exact Finsupp.single_eq_of_ne hiy.symm
  · have hz := Finsupp.notMem_support_iff.mp hy
    rw [hz, map_zero, mul_zero]
    apply Finset.sum_eq_zero
    intro i hi
    exact Finsupp.single_eq_of_ne (fun he => hy (he.symm ▸ hi))

private def Case (d : AffineType) : Prop :=
  ∀ (M : CoxeterMatrix (Fin (d.rank + 1))), (∀ i j, M.M i j = d.exponent i j) →
    ∃ (b : ℕ) (S K : M.Group → M.Group →₀ L),
      (∀ y, IsDominant M y → spherical M y (S y)) ∧
      (∀ y z, IsDominant M y → K y z ≠ 0 → IsDominant M z) ∧
      (∀ z, IsDominant M z → K z z = 1) ∧
      (∀ y z n, n ∈ (K y z).coeff.support → -(b : ℤ) ≤ n) ∧
      (∀ y z, y ≠ z → ∀ n ∈ (K y z).coeff.support, n < 0) ∧
      let A := fun x => twist M x (S x)
      (∀ y, IsDominant M y → Finsupp.linearCombination L A (K y) = Finsupp.single y 1) ∧
      (∀ x, IsDominant M x → Finsupp.linearCombination L K (A x) = Finsupp.single x 1)

private theorem length_lt_of_bruhat {r : ℕ} {M : CoxeterMatrix (Fin (r + 1))}
    {x y : M.Group} (hne : y ≠ x) (h : bruhatLE M y x) :
    M.toCoxeterSystem.length y < M.toCoxeterSystem.length x := by
  obtain ⟨u, w, hsub, hu, hw, hupy, hwpx⟩ := h
  rw [← hupy, ← hwpx, hu.eq, hw.eq]
  apply lt_of_le_of_ne hsub.length_le
  intro hlen
  have huw : u = w := (List.Sublist.length_eq hsub).mp hlen
  exact hne (hupy.symm.trans (huw ▸ hwpx))

private theorem positive_coeff {p : Polynomial ℤ} {n : ℤ}
    (hn : n ∈ (T 1 * p.toLaurent).coeff.support) : 0 < n := by
  classical
  obtain ⟨i, hi, j, hj, rfl⟩ :=
    Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset _ _ hn)
  have hi' : i = 1 := by
    have hs := LaurentPolynomial.support_C_mul_T (1 : ℤ) 1
    rw [map_one, one_mul] at hs
    exact Finset.mem_singleton.mp (hs hi)
  rw [LaurentPolynomial.support_coeff_toLaurent] at hj
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hj
  rw [hi']
  change 0 < (1 : ℤ) + (j : ℤ)
  omega

private theorem spherical_triangular {r : ℕ} (M : CoxeterMatrix (Fin (r + 1)))
    (S : M.Group → M.Group →₀ L)
    (hS : ∀ x, IsDominant M x → spherical M x (S x)) :
    let A := fun x => twist M x (S x)
    Strict (IsDominant M) M.toCoxeterSystem.length A ∧
      (∀ x y, IsDominant M x → A x y ≠ 0 → IsDominant M y) := by
  classical
  intro A
  have hzero (x y : M.Group) (hz : S x y = 0) : A x y = 0 := by
    simp [A, twist_apply, hz]
  have hdiag (x : M.Group) (hx : IsDominant M x) : A x x = 1 := by
    rw [show A x x = twist M x (S x) x from rfl, twist_apply, (hS x hx).1, map_one, mul_one,
      pow_add, ← pow_two, ← pow_mul]
    simp
  have hbelow (x y : M.Group) (hx : IsDominant M x) (hne : y ≠ x) (hy : A x y ≠ 0) :
      (IsDominant M y ∧ bruhatLE M y x) ∧ ∃ p : Polynomial ℤ, S x y = T 1 * p.toLaurent := by
    have h := (hS x hx).2.1 y hne
    split at h
    · exact ⟨‹IsDominant M y ∧ bruhatLE M y x›, h⟩
    · exact (hy (hzero x y h)).elim
  constructor
  · intro x hx y hy
    have hne : y ≠ x := by
      rintro rfl
      apply hy
      simp [hdiag _ hx]
    rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hne, zero_sub, neg_ne_zero] at hy
    obtain ⟨⟨hyd, hbru⟩, p, hp⟩ := hbelow x y hx hne hy
    refine ⟨hyd, length_lt_of_bruhat hne hbru, ?_⟩
    intro n hn
    have hcoeff := Finsupp.mem_support_iff.mp hn
    rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hne, zero_sub] at hcoeff
    change (-twist M x (S x) y).coeff n ≠ 0 at hcoeff
    rw [twist_apply] at hcoeff
    have hn' : (S x y).coeff (-n) ≠ 0 := by
      intro hz
      rcases neg_one_pow_eq_or L (M.toCoxeterSystem.length x + M.toCoxeterSystem.length y) with h | h <;>
        simp [h, LaurentPolynomial.invert_apply, hz] at hcoeff
    rw [hp] at hn'
    have := positive_coeff (Finsupp.mem_support_iff.mpr hn')
    omega
  · intro x y hx hy
    by_cases hne : y = x
    · exact hne.symm ▸ hx
    · exact (hbelow x y hx hne hy).1.1

def H1 : Prop := Case (.A 0)

def H2 : Prop :=
  ∀ (d : AffineType), d ≠ .A 0 →
    ∀ (M : CoxeterMatrix (Fin (d.rank + 1))), (∀ i j, M.M i j = d.exponent i j) →
      ∃ S : M.Group → M.Group →₀ L, ∀ x, IsDominant M x → spherical M x (S x)

/-- Uniform coefficient cancellation for the explicit inverse columns.
Soergel's Theorem 5.3 relates the inverse spherical rows to antispherical columns
in the translated dominant chamber. -/
def H3 : Prop :=
  ∀ (d : AffineType), d ≠ .A 0 →
    ∀ (M : CoxeterMatrix (Fin (d.rank + 1))), (∀ i j, M.M i j = d.exponent i j) →
      ∀ S : M.Group → M.Group →₀ L, (∀ x, IsDominant M x → spherical M x (S x)) →
        ∃ b : ℕ, ∀ x, IsDominant M x → ∀ y n, n < -(b : ℤ) →
          (inverseColumn M.toCoxeterSystem.length (fun z => twist M z (S z)) x y).coeff n = 0

theorem main : H1 → H2 → H3 → OMA.R_mo_497012_R1_H3_R1.H1 := by
  classical
  intro h1 h2 h3
  change ∀ d, Case d
  intro d
  by_cases hd : d = .A 0
  · subst d
    exact h1
  intro M hm
  obtain ⟨S, hS⟩ := h2 d hd M hm
  obtain ⟨b, hb⟩ := h3 d hd M hm S hS
  let A := fun x => twist M x (S x)
  let J := fun x => inverseColumn M.toCoxeterSystem.length A x
  let K := fun x => if IsDominant M x then J x else 0
  obtain ⟨hstrict, hA⟩ := spherical_triangular M S hS
  obtain ⟨hdom, hdiag, hneg, hAK, hKA⟩ := inverse_facts hstrict hA
  have hK (x : M.Group) (hx : IsDominant M x) : K x = J x := if_pos hx
  refine ⟨b, S, K, hS, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y z hy hz
    rw [hK y hy] at hz
    exact hdom y z hy hz
  · intro z hz
    rw [hK z hz]
    exact hdiag z hz
  · intro y z n hn
    by_cases hy : IsDominant M y
    · rw [hK y hy] at hn
      by_contra! hnb
      exact Finsupp.mem_support_iff.mp hn (hb y hy z n hnb)
    · simp [K, hy] at hn
  · intro y z hyz n hn
    by_cases hy : IsDominant M y
    · rw [hK y hy] at hn
      have := hneg y z hy hyz.symm n hn
      omega
    · simp [K, hy] at hn
  · intro y hy
    rw [hK y hy]
    exact hAK y hy
  · intro x hx
    calc
      Finsupp.linearCombination L K (A x) = Finsupp.linearCombination L J (A x) := by
        simp only [Finsupp.linearCombination_apply, Finsupp.sum]
        exact Finset.sum_congr rfl fun y hy =>
          congrArg (A x y • ·) (hK y (hA x y hx (Finsupp.mem_support_iff.mp hy)))
      _ = _ := hKA x hx

end OMA.R_mo_497012_R1_H3_R1_H1_R1
