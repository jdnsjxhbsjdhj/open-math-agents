import OMAReductions.R_Green68_green_68_variants_bounded_intersection_R2_H2_R1

-- Reduction Green68.green_68.variants.bounded_intersection.R2.H2.R1.H2.R1 of step Green68.green_68.variants.bounded_intersection.R2.H2.R1.H2
-- Credit: @PythonProgrammer77

/-!
# A dual test by projected moments

Source: Ben Green, 100 open problems, comments on Problem 68, p. 33.
We work on the large k branch of the preceding reductions.

H1 is a finite interpolation lemma over arbitrary fields, proved
separately. Peel minimal determining sets for degree d until a nonzero
equation exists on the remainder. The union of the sets peeled off
admits point separators of degree at most twice its size divided by d+2.

H2 asks for just one linear dependence on each positive-density cap,
tested on powers of y-sx up to an order proportional to the size of the
cap. The proportion must be uniform in the density. In small degrees
these powers span the polynomials by interpolation in s. A separator
at a point of nonzero weight contradicts the dependence.

The reduction gives d = 2N and works without the parabolic exception.
-/

namespace OMA.R_Green68_green_68_variants_bounded_intersection_R2_H2_R1_H2_R1

namespace CapSets
noncomputable section
open Green68 Polynomial Finset Filter
open scoped Classical
variable {p k : ℕ} [hp : Fact p.Prime]

lemma card_fiber {A : Finset (Fin 2 → ZMod p)} (ha : MeetsLinesInAtMost k A)
    (f : (Fin 2 → ZMod p) → ZMod p) (b : ZMod p)
    (hc : Collinear (ZMod p) {a | f a = b}) :
    (A.filter fun a => f a = b).card ≤ k := by
  by_contra! h
  obtain ⟨s,hs,hcard⟩ := exists_subset_card_eq (show k+1 ≤ _ from h)
  apply ha s (hs.trans (filter_subset _ _)) hcard
  exact hc.subset (fun _ hx => (mem_filter.mp (hs hx)).2)

lemma vertical_bound {A : Finset (Fin 2 → ZMod p)} (ha : MeetsLinesInAtMost k A)
    (b : ZMod p) : (A.filter fun a => a 0 = b).card ≤ k := by
  apply card_fiber ha (fun a => a 0) b
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨![b,0],![0,1],fun a h => ⟨a 1,?_⟩⟩
  change a 0 = b at h
  change a = a 1 • ![(0:ZMod p),1] + ![b,0]
  ext i
  fin_cases i <;> simp [h]

end
end CapSets

namespace CapMoments
noncomputable section
open Green68 Polynomial Finset
open scoped Classical
variable {p k t : ℕ} [hp : Fact p.Prime]

lemma choose_ne {i : ℕ} (ht : t < p) (hi : i ≤ t) : (t.choose i : (ZMod p)) ≠ 0 := by
  rw [Ne,ZMod.natCast_eq_zero_iff]
  intro h
  apply ht.not_ge (hp.out.dvd_factorial.mp _)
  rw [← Nat.choose_mul_factorial_mul_factorial hi]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _

lemma interpolation (F : Polynomial (ZMod p)) (h : F.natDegree < p) (i : ℕ) :
    (∑ u : (ZMod p), F.eval u * (Lagrange.basis univ id u).coeff i) = F.coeff i := by
  have he := Lagrange.eq_interpolate (s := univ) (v := id) (f := F)
    (Set.injOn_id _) (by rw [card_univ,ZMod.card];exact degree_le_natDegree.trans_lt (by exact_mod_cast h))
  rw [Lagrange.interpolate_apply] at he
  have hh := congrArg (fun G : Polynomial (ZMod p) => G.coeff i) he
  simp only [finsetSum_coeff,coeff_C_mul,id_eq] at hh
  exact hh.symm

end
end CapMoments

namespace CapMoments
noncomputable section
open Green68 MvPolynomial Finset
open scoped Classical
variable {p k t : ℕ} [hp : Fact p.Prime]


lemma cardinal {A : Finset (Fin 2 → ZMod p)} (hA : MeetsLinesInAtMost k A) :
    A.card ≤ p*k := by
  calc
    A.card = ∑ b : (ZMod p), (A.filter fun a => a 0 = b).card := by
      rw [card_eq_sum_card_fiberwise (f := fun a : (Fin 2 → ZMod p) => a 0) (t := univ)
        (fun _ _ => mem_univ _)]
    _ ≤ ∑ _ : (ZMod p), k := sum_le_sum (fun b _ => CapSets.vertical_bound hA b)
    _ = p*k := by simp [ZMod.card]

end
end CapMoments

namespace CapMoments
noncomputable section
open Green68 MvPolynomial Finset
open scoped Classical
variable {p k t : ℕ} [hp : Fact p.Prime]



lemma expand (φ : (MvPolynomial (Fin 2) (ZMod p)) →ₗ[(ZMod p)] (ZMod p)) (m : ℕ) (u : (ZMod p)) :
    φ ((X 1 - C (-u) * X 0 : MvPolynomial (Fin 2) (ZMod p)) ^ m) = ∑ j ∈ range (m+1), u^j *
      (↑(m.choose j) * φ (X 0 ^ j * X 1 ^ (m-j))) := by
  have he : (X 1 - C (-u) * X 0 : MvPolynomial (Fin 2) (ZMod p)) = C u * X 0 + X 1 := by simp [add_comm]
  rw [he,add_pow,map_sum]
  apply sum_congr rfl
  intro j _
  have eq : (C u * X 0)^j * (X 1 : (MvPolynomial (Fin 2) (ZMod p)))^(m-j) * (↑(m.choose j) : (MvPolynomial (Fin 2) (ZMod p))) =
      (u^j * (↑(m.choose j) : (ZMod p))) • ((X 0)^j * X 1^(m-j)) := by
    simp only [Algebra.smul_def,← C_eq_algebraMap,map_mul,map_pow,map_natCast,mul_pow]
    ring
  rw [eq,map_smul,smul_eq_mul,mul_assoc]

lemma probe {n : ℕ} (φ : (MvPolynomial (Fin 2) (ZMod p)) →ₗ[(ZMod p)] (ZMod p)) (h : ∀ (s : (ZMod p)) (m : ℕ), m < p → m ≤ n → φ ((X 1 - C s * X 0) ^ m) = 0)
    (i j : ℕ) (hij : i+j < p) (hij' : i+j ≤ n) : φ (X 0 ^ i * X 1 ^ j) = 0 := by
  let m := i+j
  let B := fun (u : (ZMod p)) => (Lagrange.basis univ id u).coeff i
  let a := fun l => (↑(m.choose l) : (ZMod p)) * φ (X 0 ^ l * X 1 ^ (m-l))
  have hh : (∑ u : (ZMod p), φ ((X 1 - C (-u) * X 0 : MvPolynomial (Fin 2) (ZMod p))^m) * B u) = 0 :=
    sum_eq_zero (fun u _ => by rw [h _ _ hij hij',zero_mul])
  simp_rw [expand,sum_mul] at hh
  rw [sum_comm] at hh
  have he (l : ℕ) (hl : l ∈ range (m+1)) :
      (∑ u : (ZMod p), u^l * a l * B u) = (if i = l then 1 else 0) * a l := by
    have hlt : l < p := (Nat.le_of_lt_succ (mem_range.mp hl)).trans_lt hij
    have hu := interpolation ((Polynomial.X : Polynomial (ZMod p))^l)
      (by rwa [Polynomial.natDegree_X_pow]) i
    simp only [Polynomial.eval_pow,Polynomial.eval_X,Polynomial.coeff_X_pow] at hu
    rw [← hu,sum_mul]
    exact sum_congr rfl (fun u _ => by unfold B;ring)
  rw [sum_congr rfl he,sum_eq_single_of_mem i (mem_range.mpr (by unfold m;omega))
    (fun l _ hn => by rw [if_neg (Ne.symm hn),zero_mul]),if_pos rfl,one_mul] at hh
  have hne := choose_ne hij (show i ≤ i+j by omega)
  unfold a m at hh
  rw [Nat.add_sub_cancel_left] at hh
  exact (mul_eq_zero.mp hh).resolve_left hne

lemma probe_all {n : ℕ} (φ : (MvPolynomial (Fin 2) (ZMod p)) →ₗ[(ZMod p)] (ZMod p)) (h : ∀ (s : (ZMod p)) (m : ℕ), m < p → m ≤ n → φ ((X 1 - C s * X 0) ^ m) = 0)
    (F : (MvPolynomial (Fin 2) (ZMod p))) (hd : F.totalDegree < p) (hn : F.totalDegree ≤ n) : φ F = 0 := by
  rw [F.as_sum,map_sum]
  apply sum_eq_zero
  intro i hi
  have hx := le_totalDegree hi
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_two] at hx
  rw [monomial_eq,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fin.prod_univ_two,
    C_eq_algebraMap,← Algebra.smul_def,map_smul,probe φ h _ _ (hx.trans_lt hd) (hx.trans hn),smul_zero]

end
end CapMoments

open Green68 MvPolynomial Finset CapMoments
open scoped Classical

/-- Simultaneous separators on the exceptional set, valid over any field. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] (d : ℕ) (A : Finset (Fin 2 → K)),
    ∃ B ⊆ A, (∃ F : MvPolynomial (Fin 2) K, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      ∀ x ∈ A, x ∉ B → eval x F = 0) ∧
      ∀ a : Fin 2 → K, ∃ H : MvPolynomial (Fin 2) K, eval a H ≠ 0 ∧
        (∀ x ∈ B, x ≠ a → eval x H = 0) ∧ (d+2)*H.totalDegree ≤ 2*B.card

/-- One nonzero weight vector annihilating low moments of all projections. -/
def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ N : ℕ, k ≤ N ∧
    ∀ δ : ℝ, 0 < δ → ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
      ∀ A : Finset (Fin 2 → ZMod p), MeetsLinesInAtMost k A → δ*p < (A.card:ℝ) →
      ∃ w : (Fin 2 → ZMod p) → ZMod p, (∃ a ∈ A, w a ≠ 0) ∧
        ∀ (s : ZMod p) (m : ℕ), N*m < A.card →
          (∑ x ∈ A, w x * (x 1 - s*x 0)^m) = 0

theorem main : H1 → H2 → OMA.R_Green68_green_68_variants_bounded_intersection_R2_H2_R1.H2 := by
  intro h₁ h₂ k hk
  obtain ⟨N,hN,h⟩ := h₂ k hk
  refine ⟨2*N,fun ε hε => ?_⟩
  obtain ⟨p₀,hp₀⟩ := h ε hε
  refine ⟨p₀,?_⟩
  intro p hp hp' A hA _
  obtain ⟨B,hB,⟨F,hF,hd,hz⟩,he⟩ := h₁ (ZMod p) (2*N) A
  refine ⟨F,hF,hd,?_⟩
  have ho : numOffCurve F A ≤ B.card := by
    apply card_le_card
    intro x hx
    obtain ⟨hx,hn⟩ := mem_filter.mp hx
    exact by_contra (fun h => hn (hz x hx h))
  by_contra! hlt
  have hb : MeetsLinesInAtMost k B := fun C hC => hA C (hC.trans hB)
  obtain ⟨w,⟨a,ha,hw⟩,hm⟩ := hp₀ p hp' B hb (hlt.trans_le (Nat.cast_le.mpr ho))
  obtain ⟨H,hn,hv,hl⟩ := he a
  have hpos : 0 < B.card := card_pos.mpr ⟨a,ha⟩
  have ht : N*H.totalDegree < B.card := by
    by_cases hh : H.totalDegree = 0
    · rwa [hh,mul_zero]
    nlinarith only [hl,show 0 < H.totalDegree by omega]
  have hg : H.totalDegree < p := by
    by_contra! h
    exact ht.not_ge ((cardinal hb).trans (by rw [mul_comm];exact Nat.mul_le_mul hN h))
  let φ : MvPolynomial (Fin 2) (ZMod p) →ₗ[ZMod p] ZMod p :=
    ∑ x ∈ B, w x • (aeval x).toLinearMap
  have hf (P) : φ P = ∑ x ∈ B, w x * eval x P := by
    simp [φ,LinearMap.sum_apply,aeval_eq_eval]
  have hh : φ H = 0 := by
    apply probe_all (n:=H.totalDegree) φ _ H hg le_rfl
    intro s m _ hle
    rw [hf]
    simp only [map_pow,map_sub,map_mul,eval_C,eval_X]
    exact hm s m ((Nat.mul_le_mul_left N hle).trans_lt ht)
  rw [hf,sum_eq_single_of_mem a ha (fun x hx hne => by rw [hv x hx hne,mul_zero])] at hh
  exact mul_ne_zero hw hn hh

end OMA.R_Green68_green_68_variants_bounded_intersection_R2_H2_R1_H2_R1
