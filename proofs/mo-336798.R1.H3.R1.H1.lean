import OMAReductions.R_mo_336798_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_336798_R1_H3_R1_H1

open OMA.R_mo_336798_R1_H3_R1

private lemma sum_indicator {n : ℕ} (P : Fin n → Prop) [DecidablePred P] :
    (∑ v : Fin n, (if P v then (1 : ℤ) else 0)) = ({v : Fin n | P v}.ncard : ℤ) := by
  rw [Finset.sum_boole, Set.ncard_eq_toFinset_card']
  exact_mod_cast congrArg Finset.card
    (by ext v; simp : Finset.univ.filter P = {v : Fin n | P v}.toFinset)

private lemma exists_nat_of_unique {α : Type*} (P : α → Prop) (f : α → ℕ)
    (h : ∀ a b, P a → P b → f a = f b) : ∃ c : ℕ, ∀ a, P a → f a = c := by
  by_cases hex : ∃ a, P a
  · rcases hex with ⟨a0, ha0⟩
    exact ⟨f a0, fun a ha => h a a0 ha ha0⟩
  · exact ⟨0, fun a ha => (hex ⟨a, ha⟩).elim⟩

private lemma zero_tensor_of_idempotent {n : ℕ} (M : Fin n → Fin n → ℤ) (D : ℤ)
    (hsym : ∀ x y, M x y = M y x)
    (hidem : ∀ x y, ∑ w : Fin n, M x w * M w y = D * M x y)
    (hcub : ∀ x, ∑ y : Fin n, M x y ^ 3 = 0) :
    ∀ x y z : Fin n, ∑ w : Fin n, M x w * M y w * M z w = 0 := by
  let T : Fin n → Fin n → Fin n → ℤ := fun x y z => ∑ w : Fin n, M x w * M y w * M z w
  have hsq : ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, T x y z ^ 2 = 0 := by
    have hstep1 : ∀ x y z : Fin n,
        T x y z ^ 2 = ∑ u : Fin n, ∑ v : Fin n,
          (M x u * M x v) * (M y u * M y v) * (M z u * M z v) := by
      intro x y z
      dsimp [T]
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      ring
    simp_rw [hstep1]
    have hswap1 :
        (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, ∑ u : Fin n, ∑ v : Fin n,
          (M x u * M x v) * (M y u * M y v) * (M z u * M z v)) =
        ∑ u : Fin n, ∑ v : Fin n,
          (∑ x : Fin n, M u x * M x v) *
          (∑ y : Fin n, M u y * M y v) *
          (∑ z : Fin n, M u z * M z v) := by
      have hinner : ∀ u v : Fin n,
          (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n,
            (M x u * M x v) * (M y u * M y v) * (M z u * M z v)) =
          (∑ x : Fin n, M u x * M x v) *
          (∑ y : Fin n, M u y * M y v) *
          (∑ z : Fin n, M u z * M z v) := by
        intro u v
        simp_rw [hsym _ u]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      have hcomm :
          (∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n, ∑ u : Fin n, ∑ v : Fin n,
            (M x u * M x v) * (M y u * M y v) * (M z u * M z v)) =
          ∑ u : Fin n, ∑ v : Fin n, ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n,
            (M x u * M x v) * (M y u * M y v) * (M z u * M z v) := by
        calc
          (∑ x, ∑ y, ∑ z, ∑ u, ∑ v, (M x u * M x v) * (M y u * M y v) * (M z u * M z v))
              = ∑ x, ∑ y, ∑ u, ∑ z, ∑ v, (M x u * M x v) * (M y u * M y v) * (M z u * M z v) := by
                refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
                exact Finset.sum_comm
          _ = ∑ x, ∑ u, ∑ y, ∑ z, ∑ v, (M x u * M x v) * (M y u * M y v) * (M z u * M z v) := by
                refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
          _ = ∑ u, ∑ x, ∑ y, ∑ z, ∑ v, (M x u * M x v) * (M y u * M y v) * (M z u * M z v) :=
                Finset.sum_comm
          _ = ∑ u, ∑ x, ∑ y, ∑ v, ∑ z, (M x u * M x v) * (M y u * M y v) * (M z u * M z v) := by
                refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ =>
                  Finset.sum_congr rfl fun y _ => Finset.sum_comm
          _ = ∑ u, ∑ x, ∑ v, ∑ y, ∑ z, (M x u * M x v) * (M y u * M y v) * (M z u * M z v) := by
                refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ =>
                  Finset.sum_comm
          _ = ∑ u, ∑ v, ∑ x, ∑ y, ∑ z, (M x u * M x v) * (M y u * M y v) * (M z u * M z v) := by
                refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
      rw [hcomm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hinner u v
    rw [hswap1]
    have hD : ∀ u v : Fin n,
        (∑ x : Fin n, M u x * M x v) * (∑ y : Fin n, M u y * M y v) *
          (∑ z : Fin n, M u z * M z v) = D ^ 3 * M u v ^ 3 := by
      intro u v
      rw [hidem u v]
      ring
    simp_rw [hD, ← Finset.mul_sum, hcub, Finset.sum_const_zero, mul_zero]
  intro x y z
  have hx : ∑ y' : Fin n, ∑ z' : Fin n, T x y' z' ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => sq_nonneg _).mp
      hsq x (Finset.mem_univ x)
  have hy : ∑ z' : Fin n, T x y z' ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
      Finset.sum_nonneg fun c _ => sq_nonneg _).mp
      hx y (Finset.mem_univ y)
  have hz : T x y z ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun c _ => sq_nonneg _).mp
      hy z (Finset.mem_univ z)
  exact sq_eq_zero_iff.mp hz

end OMA.P_mo_336798_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_336798_R1_H3_R1.H1 := by
  classical
  intro n G hn ⟨k, lam, mu, r, s, hkpos, hmupos, hsk, hlm, hmk, hkrein, hdeg, hsrg⟩
  refine ⟨⟨k, hdeg⟩, ⟨lam, mu, hsrg⟩, ?_⟩
  let A : Fin n → Fin n → ℤ := fun x y => if G.Adj x y then 1 else 0
  let Id : Fin n → Fin n → ℤ := fun x y => if x = y then 1 else 0
  have hA_sym : ∀ x y : Fin n, A x y = A y x := by
    intro x y; dsimp [A]; simp [G.adj_comm]
  have hI_sym : ∀ x y : Fin n, Id x y = Id y x := by
    intro x y; dsimp [Id]; simp [eq_comm]
  have hA_diag : ∀ x : Fin n, A x x = 0 := by
    intro x; dsimp [A]; simp
  have hsumA : ∀ x : Fin n, ∑ w : Fin n, A x w = (k : ℤ) := by
    intro x
    have : ∑ w : Fin n, A x w = ∑ w : Fin n, A w x :=
      Finset.sum_congr rfl fun w _ => hA_sym x w
    rw [this]
    have hi := OMA.P_mo_336798_R1_H3_R1_H1.sum_indicator (fun v => G.Adj v x)
    rw [hdeg x] at hi
    exact hi
  have hsumI : ∀ x : Fin n, ∑ w : Fin n, Id x w = 1 := by
    intro x; dsimp [Id]; simp
  have hsumIf : ∀ (x : Fin n) (g : Fin n → ℤ), ∑ w : Fin n, Id x w * g w = g x := by
    intro x g
    dsimp [Id]
    simp
  have hsumfI : ∀ (x : Fin n) (g : Fin n → ℤ), ∑ w : Fin n, g w * Id w x = g x := by
    intro x g
    dsimp [Id]
    simp
  have hsumAA : ∀ x y : Fin n,
      ∑ w : Fin n, A x w * A w y = -(r * s) * Id x y + (r + s) * A x y + (mu : ℤ) := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      have hpt : ∀ w : Fin n, A x w * A w x = A x w := by
        intro w
        rw [hA_sym w x]
        dsimp [A]
        by_cases h : G.Adj x w <;> simp [h]
      simp_rw [hpt]
      rw [hsumA x, hA_diag x]
      dsimp [Id]
      simp only [↓reduceIte, mul_one, mul_zero, add_zero]
      linarith
    · have hpt : ∀ w : Fin n, A x w * A w y = if G.Adj w x ∧ G.Adj w y then (1 : ℤ) else 0 := by
        intro w
        rw [hA_sym x w]
        dsimp [A]
        by_cases hx : G.Adj w x <;> by_cases hy : G.Adj w y <;> simp [hx, hy]
      simp_rw [hpt]
      rw [OMA.P_mo_336798_R1_H3_R1_H1.sum_indicator (fun w => G.Adj w x ∧ G.Adj w y)]
      dsimp [Id, A]
      rw [if_neg hxy]
      by_cases hadj : G.Adj x y
      · rw [if_pos hadj, (hsrg x y hxy).1 hadj]
        linarith
      · rw [if_neg hadj, (hsrg x y hxy).2 hadj]
        linarith
  have hmun : (mu : ℤ) * (n : ℤ) = ((k : ℤ) - r) * ((k : ℤ) - s) := by
    let x0 : Fin n := ⟨0, by omega⟩
    have hlhs : ∑ y : Fin n, ∑ w : Fin n, A x0 w * A w y = (k : ℤ) ^ 2 := by
      rw [Finset.sum_comm]
      have : ∀ w : Fin n, ∑ y : Fin n, A x0 w * A w y = A x0 w * (k : ℤ) := by
        intro w
        rw [← Finset.mul_sum, hsumA w]
      simp_rw [this, ← Finset.sum_mul, hsumA x0]
      ring
    have hrhs : ∑ y : Fin n, ∑ w : Fin n, A x0 w * A w y =
        -(r * s) + (r + s) * (k : ℤ) + (mu : ℤ) * (n : ℤ) := by
      simp_rw [hsumAA x0]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hsumI x0, hsumA x0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    linarith
  let c2 : ℤ := (mu : ℤ)
  let c1 : ℤ := s - (k : ℤ)
  let c0 : ℤ := ((k : ℤ) - s) * r
  let M : Fin n → Fin n → ℤ := fun x y => c2 + c1 * A x y + c0 * Id x y
  have hMsym : ∀ x y : Fin n, M x y = M y x := by
    intro x y; dsimp [M]; rw [hA_sym x y, hI_sym x y]
  have hM2 : ∀ x y : Fin n, ∑ w : Fin n, M x w * M w y = ((k : ℤ) - s) * (r - s) * M x y := by
    intro x y
    have hexp : ∀ w : Fin n, M x w * M w y =
        c2 * c2 +
        c2 * c1 * A w y +
        c2 * c0 * Id w y +
        c1 * c2 * A x w +
        c1 * c1 * (A x w * A w y) +
        c1 * c0 * (A x w * Id w y) +
        c0 * c2 * Id x w +
        c0 * c1 * (Id x w * A w y) +
        c0 * c0 * (Id x w * Id w y) := by
      intro w; dsimp [M]; ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hA_col : ∑ w : Fin n, A w y = (k : ℤ) := by
      have : ∑ w : Fin n, A w y = ∑ w : Fin n, A y w :=
        Finset.sum_congr rfl fun w _ => hA_sym w y
      rw [this, hsumA y]
    have hI_col : ∑ w : Fin n, Id w y = 1 := by
      have : ∑ w : Fin n, Id w y = ∑ w : Fin n, Id y w :=
        Finset.sum_congr rfl fun w _ => hI_sym w y
      rw [this, hsumI y]
    rw [hA_col, hI_col, hsumA x, hsumAA x y, hsumfI y (A x), hsumI x, hsumIf x (fun w => A w y),
      hsumIf x (fun w => Id w y)]
    dsimp [M, c0, c1, c2]
    linear_combination (mu : ℤ) * hmun
  have hM3 : ∀ x : Fin n, ∑ y : Fin n, M x y ^ 3 = 0 := by
    intro x
    have hpt : ∀ y : Fin n,
        M x y ^ 3 = c2 ^ 3 + ((c2 + c1) ^ 3 - c2 ^ 3) * A x y +
          ((c2 + c0) ^ 3 - c2 ^ 3) * Id x y := by
      intro y
      dsimp [M, A, Id]
      by_cases hxy : x = y
      · subst hxy
        simp
      · rw [if_neg hxy]
        by_cases hadj : G.Adj x y <;> simp [hadj]
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsumA x, hsumI x]
    dsimp [c0, c1, c2]
    linear_combination
      (mu : ℤ) ^ 2 * hmun +
      (s - (k : ℤ)) * (-(k : ℤ) ^ 2 + 2 * (k : ℤ) * (mu : ℤ) - 3 * (k : ℤ) * r ^ 2 +
        2 * (k : ℤ) * r * s - 2 * (k : ℤ) * r + 3 * (k : ℤ) * s -
        2 * (mu : ℤ) * r + r ^ 2 * s) * hmk +
      ((k : ℤ) * ((k : ℤ) - s) * (r + 1)) * hkrein
  have hT0 : ∀ x y z : Fin n, ∑ w : Fin n, M x w * M y w * M z w = 0 :=
    OMA.P_mo_336798_R1_H3_R1_H1.zero_tensor_of_idempotent M (((k : ℤ) - s) * (r - s))
      hMsym hM2 hM3
  have hsumAAA : ∀ x y z : Fin n,
      ∑ w : Fin n, A x w * A y w * A z w =
        ({v : Fin n | G.Adj v x ∧ G.Adj v y ∧ G.Adj v z}.ncard : ℤ) := by
    intro x y z
    have hpt : ∀ w : Fin n,
        A x w * A y w * A z w = if G.Adj w x ∧ G.Adj w y ∧ G.Adj w z then (1 : ℤ) else 0 := by
      intro w
      rw [hA_sym x w, hA_sym y w, hA_sym z w]
      dsimp [A]
      by_cases hx : G.Adj w x <;> by_cases hy : G.Adj w y <;> by_cases hz : G.Adj w z <;>
        simp [hx, hy, hz]
    simp_rw [hpt]
    exact OMA.P_mo_336798_R1_H3_R1_H1.sum_indicator (fun v => G.Adj v x ∧ G.Adj v y ∧ G.Adj v z)
  have htri_eq : ∀ x y z : Fin n, x ≠ y → y ≠ z → x ≠ z →
      c1 ^ 3 * ({v : Fin n | G.Adj v x ∧ G.Adj v y ∧ G.Adj v z}.ncard : ℤ) +
        (c2 ^ 3 * (n : ℤ) +
         3 * c2 ^ 2 * c1 * (k : ℤ) +
         3 * c2 ^ 2 * c0 +
         c2 * c1 ^ 2 * (3 * (mu : ℤ) + (r + s) * (A x y + A y z + A x z)) +
         2 * c2 * c1 * c0 * (A x y + A y z + A x z) +
         c1 ^ 2 * c0 * (A x y * A y z + A y z * A x z + A x z * A x y)) = 0 := by
    intro x y z hxy hyz hxz
    have ht := hT0 x y z
    have hII_xy : ∀ w : Fin n, Id x w * Id y w = 0 := by
      intro w; dsimp [Id]; by_cases h : x = w
      · subst h; simp [hxy.symm]
      · simp [h]
    have hII_yz : ∀ w : Fin n, Id y w * Id z w = 0 := by
      intro w; dsimp [Id]; by_cases h : y = w
      · subst h; simp [hyz.symm]
      · simp [h]
    have hII_xz : ∀ w : Fin n, Id x w * Id z w = 0 := by
      intro w; dsimp [Id]; by_cases h : x = w
      · subst h; simp [hxz.symm]
      · simp [h]
    have hexp : ∀ w : Fin n, M x w * M y w * M z w =
        c2 ^ 3 +
        c2 ^ 2 * c1 * (A x w + A y w + A z w) +
        c2 ^ 2 * c0 * (Id x w + Id y w + Id z w) +
        c2 * c1 ^ 2 * (A x w * A y w + A y w * A z w + A x w * A z w) +
        c2 * c1 * c0 * (A x w * Id y w + A x w * Id z w + A y w * Id x w +
          A y w * Id z w + A z w * Id x w + A z w * Id y w) +
        c1 ^ 2 * c0 * (A x w * A y w * Id z w + A y w * A z w * Id x w + A x w * A z w * Id y w) +
        c1 ^ 3 * (A x w * A y w * A z w) := by
      intro w
      have h1 := hII_xy w
      have h2 := hII_yz w
      have h3 := hII_xz w
      dsimp [M]
      linear_combination
        (c2 * c0 ^ 2 + c1 * c0 ^ 2 * A z w + c0 ^ 3 * Id z w) * h1 +
        (c2 * c0 ^ 2 + c1 * c0 ^ 2 * A x w) * h2 +
        (c2 * c0 ^ 2 + c1 * c0 ^ 2 * A y w) * h3
    simp_rw [hexp] at ht
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at ht
    have hAA_pair : ∀ u v : Fin n, u ≠ v → ∑ w : Fin n, A u w * A v w = (r + s) * A u v + (mu : ℤ) := by
      intro u v huv
      have : ∑ w : Fin n, A u w * A v w = ∑ w : Fin n, A u w * A w v :=
        Finset.sum_congr rfl fun w _ => by rw [hA_sym v w]
      rw [this, hsumAA u v]
      dsimp [Id]
      rw [if_neg huv]
      ring
    have hAI_pair : ∀ u v : Fin n, ∑ w : Fin n, A u w * Id v w = A u v := by
      intro u v
      have : ∑ w : Fin n, A u w * Id v w = ∑ w : Fin n, Id v w * A u w :=
        Finset.sum_congr rfl fun w _ => mul_comm _ _
      rw [this, hsumIf v (A u)]
    have hAAI_triple : ∀ u v t : Fin n, ∑ w : Fin n, A u w * A v w * Id t w = A u t * A v t := by
      intro u v t
      have : ∑ w : Fin n, A u w * A v w * Id t w = ∑ w : Fin n, Id t w * (A u w * A v w) :=
        Finset.sum_congr rfl fun w _ => mul_comm _ _
      rw [this, hsumIf t (fun w => A u w * A v w)]
    rw [hsumA x, hsumA y, hsumA z, hsumI x, hsumI y, hsumI z,
      hAA_pair x y hxy, hAA_pair y z hyz, hAA_pair x z hxz,
      hAI_pair x y, hAI_pair x z, hAI_pair y x, hAI_pair y z, hAI_pair z x, hAI_pair z y,
      hAAI_triple x y z, hAAI_triple y z x, hAAI_triple x z y,
      hsumAAA x y z, hA_sym y x, hA_sym z x, hA_sym z y] at ht
    linear_combination ht
  have hc1_ne : c1 ^ 3 ≠ 0 := by
    dsimp [c1]
    have : s - (k : ℤ) ≠ 0 := by omega
    exact pow_ne_zero 3 this
  let f : Fin n × Fin n × Fin n → ℕ :=
    fun t => {v : Fin n | G.Adj v t.1 ∧ G.Adj v t.2.1 ∧ G.Adj v t.2.2}.ncard
  have hsame : ∀ x y z x' y' z' : Fin n,
      x ≠ y → y ≠ z → x ≠ z → x' ≠ y' → y' ≠ z' → x' ≠ z' →
      A x y + A y z + A x z = A x' y' + A y' z' + A x' z' →
      A x y * A y z + A y z * A x z + A x z * A x y =
        A x' y' * A y' z' + A y' z' * A x' z' + A x' z' * A x' y' →
      f (x, y, z) = f (x', y', z') := by
    intro x y z x' y' z' hxy hyz hxz hxy' hyz' hxz' he1 he2
    have ha := htri_eq x y z hxy hyz hxz
    have hb := htri_eq x' y' z' hxy' hyz' hxz'
    rw [he1, he2] at ha
    have hmul : c1 ^ 3 * (f (x, y, z) : ℤ) = c1 ^ 3 * (f (x', y', z') : ℤ) := by
      dsimp [f]; linarith
    have heqZ : (f (x, y, z) : ℤ) = (f (x', y', z') : ℤ) := mul_left_cancel₀ hc1_ne hmul
    exact_mod_cast heqZ
  have hA1 : ∀ u v : Fin n, G.Adj u v → A u v = 1 := fun u v h => if_pos h
  have hA0 : ∀ u v : Fin n, ¬ G.Adj u v → A u v = 0 := fun u v h => if_neg h
  have hP0 : ∃ a0 : ℕ, ∀ t : Fin n × Fin n × Fin n,
      (t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 ∧
        ¬ G.Adj t.1 t.2.1 ∧ ¬ G.Adj t.2.1 t.2.2 ∧ ¬ G.Adj t.1 t.2.2) → f t = a0 := by
    apply OMA.P_mo_336798_R1_H3_R1_H1.exists_nat_of_unique
    rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ ⟨hxy, hyz, hxz, h1, h2, h3⟩ ⟨hxy', hyz', hxz', h1', h2', h3'⟩
    apply hsame x y z x' y' z' hxy hyz hxz hxy' hyz' hxz'
    · rw [hA0 x y h1, hA0 y z h2, hA0 x z h3, hA0 x' y' h1', hA0 y' z' h2', hA0 x' z' h3']
    · rw [hA0 x y h1, hA0 y z h2, hA0 x z h3, hA0 x' y' h1', hA0 y' z' h2', hA0 x' z' h3']
  have hP1 : ∃ a1 : ℕ, ∀ t : Fin n × Fin n × Fin n,
      (t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 ∧
        ((G.Adj t.1 t.2.1 ∧ ¬ G.Adj t.2.1 t.2.2 ∧ ¬ G.Adj t.1 t.2.2) ∨
         (¬ G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ ¬ G.Adj t.1 t.2.2) ∨
         (¬ G.Adj t.1 t.2.1 ∧ ¬ G.Adj t.2.1 t.2.2 ∧ G.Adj t.1 t.2.2))) → f t = a1 := by
    apply OMA.P_mo_336798_R1_H3_R1_H1.exists_nat_of_unique
    rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ ⟨hxy, hyz, hxz, hp⟩ ⟨hxy', hyz', hxz', hp'⟩
    have hvals : ∀ u v w : Fin n,
        ((G.Adj u v ∧ ¬ G.Adj v w ∧ ¬ G.Adj u w) ∨
         (¬ G.Adj u v ∧ G.Adj v w ∧ ¬ G.Adj u w) ∨
         (¬ G.Adj u v ∧ ¬ G.Adj v w ∧ G.Adj u w)) →
        A u v + A v w + A u w = 1 ∧ A u v * A v w + A v w * A u w + A u w * A u v = 0 := by
      rintro u v w (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;>
        simp [hA1, hA0, h1, h2, h3]
    have ha := hvals x y z hp
    have hb := hvals x' y' z' hp'
    exact hsame x y z x' y' z' hxy hyz hxz hxy' hyz' hxz' (ha.1.trans hb.1.symm) (ha.2.trans hb.2.symm)
  have hP2 : ∃ a2 : ℕ, ∀ t : Fin n × Fin n × Fin n,
      (t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 ∧
        ((G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ ¬ G.Adj t.1 t.2.2) ∨
         (G.Adj t.1 t.2.1 ∧ ¬ G.Adj t.2.1 t.2.2 ∧ G.Adj t.1 t.2.2) ∨
         (¬ G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ G.Adj t.1 t.2.2))) → f t = a2 := by
    apply OMA.P_mo_336798_R1_H3_R1_H1.exists_nat_of_unique
    rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ ⟨hxy, hyz, hxz, hp⟩ ⟨hxy', hyz', hxz', hp'⟩
    have hvals : ∀ u v w : Fin n,
        ((G.Adj u v ∧ G.Adj v w ∧ ¬ G.Adj u w) ∨
         (G.Adj u v ∧ ¬ G.Adj v w ∧ G.Adj u w) ∨
         (¬ G.Adj u v ∧ G.Adj v w ∧ G.Adj u w)) →
        A u v + A v w + A u w = 2 ∧ A u v * A v w + A v w * A u w + A u w * A u v = 1 := by
      rintro u v w (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;>
        simp [hA1, hA0, h1, h2, h3]
    have ha := hvals x y z hp
    have hb := hvals x' y' z' hp'
    exact hsame x y z x' y' z' hxy hyz hxz hxy' hyz' hxz' (ha.1.trans hb.1.symm) (ha.2.trans hb.2.symm)
  have hP3 : ∃ a3 : ℕ, ∀ t : Fin n × Fin n × Fin n,
      (t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 ∧
        G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ G.Adj t.1 t.2.2) → f t = a3 := by
    apply OMA.P_mo_336798_R1_H3_R1_H1.exists_nat_of_unique
    rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ ⟨hxy, hyz, hxz, h1, h2, h3⟩ ⟨hxy', hyz', hxz', h1', h2', h3'⟩
    apply hsame x y z x' y' z' hxy hyz hxz hxy' hyz' hxz'
    · rw [hA1 x y h1, hA1 y z h2, hA1 x z h3, hA1 x' y' h1', hA1 y' z' h2', hA1 x' z' h3']
    · rw [hA1 x y h1, hA1 y z h2, hA1 x z h3, hA1 x' y' h1', hA1 y' z' h2', hA1 x' z' h3']
  rcases hP0 with ⟨a0, ha0⟩
  rcases hP1 with ⟨a1, ha1⟩
  rcases hP2 with ⟨a2, ha2⟩
  rcases hP3 with ⟨a3, ha3⟩
  exact ⟨a0, a1, a2, a3, fun x y z hxy hyz hxz =>
    ⟨fun h => ha0 (x, y, z) ⟨hxy, hyz, hxz, h⟩,
     fun h => ha1 (x, y, z) ⟨hxy, hyz, hxz, h⟩,
     fun h => ha2 (x, y, z) ⟨hxy, hyz, hxz, h⟩,
     fun h => ha3 (x, y, z) ⟨hxy, hyz, hxz, h⟩⟩⟩
