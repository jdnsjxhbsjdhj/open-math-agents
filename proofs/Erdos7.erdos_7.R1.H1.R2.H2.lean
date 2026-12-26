import OMAReductions.R_Erdos7_erdos_7_R1_H1_R2
import Mathlib

-- Credit: @mjkang-estrella
/-
Use the construction in the parent reduction. Keep the classes on
the two individual lists. For a mixed divisor d take a class already
covered modulo gcd(d,M). Pulling back by the Chinese remainder
bijection now identifies the uncovered set with a Cartesian product.
-/
namespace Combining
-- These three definitions repeat the private definitions of the reduction.
def moduli (M : ℕ) : Finset ℕ := M.divisors.erase 1

def residue {M : ℕ} (a : ∀ d : moduli M, Fin d.val) (d : ℕ) : ℤ :=
  if hd : d ∈ moduli M then ((a ⟨d, hd⟩).val : ℤ) else 0

def holes (M : ℕ) (r : ℕ → ℤ) : Finset (Fin M) :=
  Finset.univ.filter fun x => ∀ d ∈ moduli M, ¬ (d : ℤ) ∣ (x.val : ℤ) - r d

abbrev Seed (M : ℕ) := ∀ d : moduli M, Fin d.val

variable {M N d : ℕ}

lemma mem : d ∈ moduli M ↔ d ≠ 1 ∧ d ∣ M ∧ M ≠ 0 := by
  rw [moduli,Finset.mem_erase,Nat.mem_divisors]

lemma dp (h : d ∈ moduli M) : 0 < d :=
  Nat.pos_of_dvd_of_pos (mem.mp h).2.1 (Nat.pos_of_ne_zero (mem.mp h).2.2)

def Miss (a : Seed M) (x : ℕ) :=
  ∀ (d : ℕ) (hd : d ∈ moduli M), ¬ (a ⟨d,hd⟩).val ≡ x [MOD d]

lemma hole_iff (a : Seed M) (x : Fin M) :
    x ∈ holes M (residue a) ↔ Miss a x.val := by
  simp only [holes,Finset.mem_filter,Finset.mem_univ,true_and]
  unfold Miss
  apply forall_congr'
  intro d
  apply forall_congr'
  intro hd
  rw [Nat.modEq_iff_dvd,residue,dif_pos hd]

lemma reduce (a : Seed M) (x : ℕ) : Miss a (x % M) ↔ Miss a x := by
  constructor
  · intro hx d hd e
    exact hx d hd (e.trans ((Nat.mod_modEq x M).of_dvd (mem.mp hd).2.1).symm)
  · intro hx d hd e
    exact hx d hd (e.trans ((Nat.mod_modEq x M).of_dvd (mem.mp hd).2.1))

lemma gmem (hd : d ∈ moduli (M*N)) (hn : d ∉ moduli N) : Nat.gcd d M ∈ moduli M := by
  obtain ⟨e,h,k⟩ := mem.mp hd
  have hm : M ≠ 0 := left_ne_zero_of_mul k
  have hl : N ≠ 0 := right_ne_zero_of_mul k
  refine mem.mpr ⟨?_,Nat.gcd_dvd_right _ _,hm⟩
  intro eq
  exact hn (mem.mpr ⟨e,(Nat.coprime_iff_gcd_eq_one.mpr eq).dvd_of_dvd_mul_left h,hl⟩)

def combine (a : Seed M) (b : Seed N) : Seed (M*N) := fun d =>
  if h : d.val ∈ moduli M then a ⟨d.val,h⟩
  else if k : d.val ∈ moduli N then b ⟨d.val,k⟩
  else
    let g := a ⟨Nat.gcd d.val M,gmem d.property k⟩
    ⟨g.val,lt_of_lt_of_le g.isLt (Nat.le_of_dvd (dp d.property) (Nat.gcd_dvd_left _ _))⟩

lemma product_iff (a : Seed M) (b : Seed N) (hm : M ≠ 0) (hn : N ≠ 0)
    (co : M.Coprime N) (x : ℕ) :
    Miss (combine a b) x ↔ Miss a x ∧ Miss b x := by
  constructor
  · intro h
    constructor
    · intro d hd e
      have f := mem.mp hd
      have g : d ∈ moduli (M*N) :=
        mem.mpr ⟨f.1,dvd_mul_of_dvd_left f.2.1 _,mul_ne_zero hm hn⟩
      apply h d g
      simpa only [combine,dif_pos hd] using e
    · intro d hd e
      have f := mem.mp hd
      have g : d ∈ moduli (M*N) :=
        mem.mpr ⟨f.1,dvd_mul_of_dvd_right f.2.1 _,mul_ne_zero hm hn⟩
      have w : d ∉ moduli M := fun h' =>
        f.1 (Nat.eq_one_of_dvd_coprimes co (mem.mp h').2.1 f.2.1)
      apply h d g
      simpa only [combine,dif_neg w,dif_pos hd] using e
  rintro ⟨ha,hb⟩ d hd e
  by_cases h : d ∈ moduli M
  · exact ha d h (by simpa only [combine,dif_pos h] using e)
  by_cases k : d ∈ moduli N
  · exact hb d k (by simpa only [combine,dif_neg h,dif_pos k] using e)
  apply ha _ (gmem hd k)
  simpa only [combine,dif_neg h,dif_neg k] using e.of_dvd (Nat.gcd_dvd_left d M)

theorem result (M N : ℕ) (a : Seed M) (b : Seed N)
    (hm : Odd M) (hn : Odd N) (co : M.Coprime N) :
    ∃ c : Seed (M*N), (holes (M*N) (residue c)).card =
      (holes M (residue a)).card * (holes N (residue b)).card := by
  let f : Fin (M*N) → Fin M × Fin N := fun x =>
    (⟨x.val%M, Nat.mod_lt _ hm.pos⟩, ⟨x.val%N,Nat.mod_lt _ hn.pos⟩)
  have bij : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card f).mpr
    refine ⟨?_, by simp⟩
    intro x y h
    have he : x.val ≡ y.val [MOD M*N] := (Nat.modEq_and_modEq_iff_modEq_mul co).mp
      ⟨congrArg (fun p : Fin M × Fin N => p.1.val) h,
        congrArg (fun p : Fin M × Fin N => p.2.val) h⟩
    exact Fin.ext (he.eq_of_lt_of_lt x.isLt y.isLt)
  refine ⟨combine a b,?_⟩
  rw [← Finset.card_product]
  apply Finset.card_equiv (Equiv.ofBijective f bij)
  intro x
  rw [Finset.mem_product,hole_iff,hole_iff,hole_iff]
  change Miss (combine a b) x.val ↔ Miss a (x.val%M) ∧ Miss b (x.val%N)
  rw [reduce,reduce,product_iff a b hm.pos.ne' hn.pos.ne' co]

end Combining

theorem OMA.solution : OMA.R_Erdos7_erdos_7_R1_H1_R2.H2 :=
  Combining.result
