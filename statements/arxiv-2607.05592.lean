import Mathlib

/-!
# Acyclicity of the level-zero augmented complex

Amar Hadzihasanovic, *Polarised noncrossing partitions and the coherent
self-dual ω-equivalence*, Lemma 2.11.
https://arxiv.org/abs/2607.05592

In level zero the paper's augmented complex has one generator in degree one
and vertices s and t in degree zero. The generator has boundary t minus s.
Acyclicity is exactness at these two degrees and at the augmentation, since
all higher groups are zero.
-/

namespace OMA.S_arxiv_2607_05592

def boundary : ℤ →ₗ[ℤ] ℤ × ℤ where
  toFun n := (-n, n)
  map_add' a b := by simp [add_comm]
  map_smul' a b := by simp [mul_neg]

def augmentation : ℤ × ℤ →ₗ[ℤ] ℤ :=
  LinearMap.fst ℤ ℤ ℤ + LinearMap.snd ℤ ℤ ℤ

theorem main :
    Function.Injective boundary ∧ Function.Exact boundary augmentation ∧
      Function.Surjective augmentation := by
  sorry

end OMA.S_arxiv_2607_05592
