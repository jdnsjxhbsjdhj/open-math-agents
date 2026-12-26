import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R3
import Mathlib

-- Reduction Arxiv.2607.08366.min_modulus.R2.H2.R3.H2.R1
-- Credit: @bigdegenenergy

/-!
# Combined 2-adic and antipodal descent with 3-fold sumset and parity-split packing

We combine 2-adic halving (for unbalanced parity distributions) and antipodal
merging (for sets containing a pair a half-period apart) into a single descent.
Together with duality on arbitrary residue subsets and the 3-fold sumset and
parity-split packing bounds (`H1`), this eliminates all sizes `n ≤ 6` (with zero
computer tables), eliminates all antipodal pairs from the balanced even case,
and collapses the cap moduli `2 ^ n - 2 ^ v` (`n < 2 ^ v`) to the single tight
modulus `2 ^ n - 2 ^ (Nat.log 2 n + 1)` for non-power-of-two `n ≥ 7`.
-/

namespace OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R3_H2_R1

open Finset Arxiv.«2607.08366»
open scoped Pointwise

/-- General 3-fold sumset and parity-split packing lower bounds for every valid set. -/
def H1 : Prop :=
  (∀ N : ℕ, 0 < N → ∀ A : Finset (ZMod N), IsValidMod A →
    Nat.choose A.card 3 + Nat.choose (A.card + 1) 2 ≤
      (A + A + A).card +
        (if Set.InjOn (fun x : ZMod N => 2 * x) (A : Set (ZMod N)) then 0 else 2)) ∧
  (∀ N : ℕ, 0 < N → N % 2 = 0 → ∀ A A₀ : Finset (ZMod N),
    IsValidMod A → Set.InjOn (fun x : ZMod N => 2 * x) (A : Set (ZMod N)) → A₀ ⊆ A →
    A₀.card * (A.card + 1) ≤
      (A₀ + A.image (fun x : ZMod N => 2 * x)).card + A₀.card * A₀.card)

/-- Odd moduli for `n ≥ 7`: a valid `n`-set modulo an odd `N` needs `2 ^ n ≤ N + 1`. -/
def H2 : Prop :=
  ∀ n N : ℕ, 7 ≤ n → N % 2 = 1 → ∀ A : Finset (ZMod N), A.card = n → IsValidMod A →
    2 ^ n ≤ N + 1

/-- Balanced, antipodal-free even moduli for `n ≥ 7`: `2 ^ n ≤ N`. -/
def H3 : Prop :=
  ∀ n N : ℕ, 7 ≤ n → 0 < N → N % 2 = 0 → ∀ A : Finset (ZMod N), A.card = n → IsValidMod A →
    Set.InjOn (fun x : ZMod N => 2 * x) (A : Set (ZMod N)) →
    2 ≤ (A.filter fun a => a.val % 2 = 0).card →
    2 ≤ (A.filter fun a => a.val % 2 = 1).card →
    2 ^ n ≤ N

/-- Tight cap modulus: no valid `n`-set exists modulo `2 ^ n - 2 ^ (Nat.log 2 n + 1)`
for `n ≥ 7` with `2 ^ Nat.log 2 n < n`. -/
def H4 : Prop :=
  ∀ n : ℕ, 7 ≤ n → 2 ^ Nat.log 2 n < n →
    ∀ A : Finset (ZMod (2 ^ n - 2 ^ (Nat.log 2 n + 1))), A.card = n → ¬ IsValidMod A

section Helpers

private lemma isValidMod_subset {N : ℕ} {A B : Finset (ZMod N)} (hBA : B ⊆ A) (hA : IsValidMod A) :
    IsValidMod B := by
  classical
  intro m hsize hsum b hb
  have h1 : ∑ a ∈ A, (if a ∈ B then m a else 1) = A.card := by
    rw [← Finset.sum_sdiff hBA]
    have e1 : ∑ a ∈ A \ B, (if a ∈ B then m a else 1) = (A \ B).card := by
      rw [Finset.card_eq_sum_ones]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [if_neg (Finset.mem_sdiff.1 ha).2]
    have e2 : ∑ a ∈ B, (if a ∈ B then m a else 1) = B.card := by
      rw [← hsize]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [if_pos ha]
    rw [e1, e2, Finset.card_sdiff_add_card_eq_card hBA]
  have h2 : ∑ a ∈ A, (((if a ∈ B then m a else 1 : ℕ) : ZMod N)) * a = ∑ a ∈ A, a := by
    rw [← Finset.sum_sdiff hBA, ← Finset.sum_sdiff hBA (f := fun a => a)]
    have e1 : ∑ a ∈ A \ B, (((if a ∈ B then m a else 1 : ℕ) : ZMod N)) * a = ∑ a ∈ A \ B, a := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [if_neg (Finset.mem_sdiff.1 ha).2, Nat.cast_one, one_mul]
    have e2 : ∑ a ∈ B, (((if a ∈ B then m a else 1 : ℕ) : ZMod N)) * a = ∑ a ∈ B, a := by
      rw [← hsum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [if_pos ha]
    rw [e1, e2]
  have key := hA (fun a => if a ∈ B then m a else 1) h1 h2 b (hBA hb)
  simpa [hb] using key

private lemma multiset_eq_of_valid {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    (P : Multiset (ZMod N)) (hP : ∀ x ∈ P, x ∈ A)
    (Q : Finset (ZMod N)) (hQ : Q ⊆ A)
    (hcard : P.card = Q.card) (hsum : P.sum = ∑ x ∈ Q, x) :
    P = Q.val := by
  classical
  let m : ZMod N → ℕ := fun x => 1 + P.count x - (if x ∈ Q then 1 else 0)
  have hle : ∀ x, (if x ∈ Q then 1 else 0) ≤ 1 + P.count x := fun x => by split_ifs <;> omega
  have hsum_count : ∑ x ∈ A, P.count x = P.card := by
    rw [← Multiset.toFinset_sum_count_eq P]
    symm
    apply Finset.sum_subset
    · intro x hx; exact hP x (Multiset.mem_toFinset.1 hx)
    · intro x _ hx; exact Multiset.count_eq_zero.2 (fun h => hx (Multiset.mem_toFinset.2 h))
  have hsum_ind : ∑ x ∈ A, (if x ∈ Q then (1 : ℕ) else 0) = Q.card := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hQ]; simp
  have hm_card : ∑ x ∈ A, m x = A.card := by
    have h1 : ∑ x ∈ A, (m x + (if x ∈ Q then 1 else 0)) = ∑ x ∈ A, (1 + P.count x) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [m]; have := hle x; omega
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_ind, hsum_count,
      Finset.sum_const, smul_eq_mul, mul_one] at h1
    omega
  have hsum_P_mul : ∑ x ∈ A, (P.count x : ZMod N) * x = P.sum := by
    have h1 : ∑ x ∈ P.toFinset, (P.count x : ZMod N) * x = P.sum := by
      simpa [nsmul_eq_mul] using (Finset.sum_multiset_count P).symm
    rw [← h1]; symm
    apply Finset.sum_subset
    · intro x hx; exact hP x (Multiset.mem_toFinset.1 hx)
    · intro x _ hx
      rw [Multiset.count_eq_zero.2 (fun h => hx (Multiset.mem_toFinset.2 h))]; simp
  have hsum_Q_mul : ∑ x ∈ A, ((if x ∈ Q then (1 : ℕ) else 0 : ℕ) : ZMod N) * x = ∑ x ∈ Q, x := by
    have : ∀ x ∈ A, ((if x ∈ Q then (1 : ℕ) else 0 : ℕ) : ZMod N) * x =
        if x ∈ Q then x else 0 := fun x _ => by split_ifs <;> simp
    rw [Finset.sum_congr rfl this, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.2 hQ]
  have hm_sum : ∑ x ∈ A, (m x : ZMod N) * x = ∑ x ∈ A, x := by
    have h1 : ∀ x ∈ A, (m x : ZMod N) * x + ((if x ∈ Q then (1 : ℕ) else 0 : ℕ) : ZMod N) * x =
        x + (P.count x : ZMod N) * x := by
      intro x _
      have hx : m x + (if x ∈ Q then 1 else 0) = 1 + P.count x := by
        dsimp only [m]; have := hle x; omega
      have hx' : ((m x : ZMod N) + ((if x ∈ Q then (1 : ℕ) else 0 : ℕ) : ZMod N)) =
          1 + (P.count x : ZMod N) := by
        simpa using congrArg (Nat.cast (R := ZMod N)) hx
      linear_combination x * hx'
    have h2 : ∑ x ∈ A, (m x : ZMod N) * x +
        ∑ x ∈ A, ((if x ∈ Q then (1 : ℕ) else 0 : ℕ) : ZMod N) * x =
        ∑ x ∈ A, x + ∑ x ∈ A, (P.count x : ZMod N) * x := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl h1
    rw [hsum_Q_mul, hsum_P_mul, hsum] at h2
    linear_combination h2
  have hm1 := hv m hm_card hm_sum
  ext x
  by_cases hxA : x ∈ A
  · have hmx := hm1 x hxA
    dsimp only [m] at hmx
    by_cases hxQ : x ∈ Q
    · rw [if_pos hxQ] at hmx
      rw [Multiset.count_eq_one_of_mem Q.nodup hxQ]; omega
    · rw [if_neg hxQ] at hmx
      rw [Multiset.count_eq_zero.2 hxQ]; omega
  · rw [Multiset.count_eq_zero.2 (fun h => hxA (hP x h)),
      Multiset.count_eq_zero.2 (fun h => hxA (hQ h))]

private lemma sidon_of_valid {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    {a b c d : ZMod N} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hcd : c ≠ d) (heq : a + b = c + d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  classical
  have hP : ∀ x ∈ ({a, b} : Multiset (ZMod N)), x ∈ A := by
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  have hQ : ({c, d} : Finset (ZMod N)) ⊆ A := by
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  have hcard : ({a, b} : Multiset (ZMod N)).card = ({c, d} : Finset (ZMod N)).card := by
    rw [Finset.card_pair hcd]; simp
  have hsum : ({a, b} : Multiset (ZMod N)).sum = ∑ x ∈ ({c, d} : Finset (ZMod N)), x := by
    rw [Finset.sum_pair hcd]; simp [heq]
  have hmeq := multiset_eq_of_valid hv {a, b} hP {c, d} hQ hcard hsum
  have hca : a = c ∨ a = d := by
    have : a ∈ ({c, d} : Finset (ZMod N)).val := by rw [← hmeq]; simp
    simpa using this
  rcases hca with rfl | rfl
  · left; exact ⟨rfl, by linear_combination heq⟩
  · right; exact ⟨rfl, by linear_combination heq⟩

private lemma subset_sum_inj {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A) (k : ℕ) :
    Set.InjOn (fun S : Finset (ZMod N) => ∑ x ∈ S, x) (A.powersetCard k : Set (Finset (ZMod N))) := by
  intro S hS T hT hsum
  rw [Finset.mem_coe, Finset.mem_powersetCard] at hS hT
  have hmeq := multiset_eq_of_valid hv S.val (fun x hx => hS.1 hx) T hT.1
    (by rw [Finset.card_val, hS.2, hT.2]) (by simpa using hsum)
  exact Finset.val_injective hmeq

private lemma mul_two_inj_of_odd {N : ℕ} (hodd : N % 2 = 1) :
    Function.Injective (fun x : ZMod N => (2 : ZMod N) * x) := by
  have hcop : Nat.Coprime 2 N := Nat.coprime_two_left.2 (Nat.odd_iff.2 hodd)
  have hu : IsUnit (2 : ZMod N) := (ZMod.isUnit_iff_coprime 2 N).2 hcop
  intro x y hxy
  exact hu.mul_left_cancel hxy

private lemma halves {M : ℕ} (hM : 0 < M) (x : ZMod (2 * M)) :
    2 * x = 0 ↔ x = 0 ∨ x = (M : ZMod (2 * M)) := by
  have : NeZero (2 * M) := ⟨by omega⟩
  have hh : (M : ZMod (2 * M)).val = M := ZMod.val_cast_of_lt (by omega)
  rw [show 2 * x = 0 ↔ -x = x by rw [neg_eq_iff_add_eq_zero, two_mul x], ZMod.neg_eq_self_iff]
  constructor
  · rintro (e | e)
    · exact Or.inl e
    · right; apply ZMod.val_injective (n := 2 * M); omega
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (by omega)

private lemma two_mul_eq_zero_imp {N : ℕ} (hN : 0 < N) {x : ZMod N} (hx : 2 * x = 0) (hne : x ≠ 0) :
    N % 2 = 0 ∧ x = ((N / 2 : ℕ) : ZMod N) := by
  rcases Nat.mod_two_eq_zero_or_one N with hpar | hpar
  · obtain ⟨M, rfl⟩ : ∃ M, N = 2 * M := ⟨N / 2, by omega⟩
    have hM : 0 < M := by omega
    have h := (halves hM x).1 hx |>.resolve_left hne
    exact ⟨hpar, by simpa [Nat.mul_div_right M (by decide : 0 < 2)] using h⟩
  · exfalso
    exact hne (mul_two_inj_of_odd hpar (by simpa using hx))

private lemma card_two_mul_ge {N : ℕ} (hN : 0 < N) {A : Finset (ZMod N)} (hv : IsValidMod A) :
    A.card ≤ (A.image (fun x : ZMod N => 2 * x)).card +
      (if Set.InjOn (fun x : ZMod N => 2 * x) (A : Set (ZMod N)) then 0 else 1) := by
  classical
  by_cases hinj : Set.InjOn (fun x : ZMod N => 2 * x) (A : Set (ZMod N))
  · rw [if_pos hinj, add_zero, Finset.card_image_of_injOn hinj]
  · rw [if_neg hinj]
    simp only [Set.InjOn, not_forall] at hinj
    obtain ⟨a₀, ha₀, b₀, hb₀, heq₀, hne₀⟩ := hinj
    have hdiff₀ : 2 * (a₀ - b₀) = 0 := by linear_combination heq₀
    obtain ⟨_, hval₀⟩ := two_mul_eq_zero_imp hN hdiff₀ (sub_ne_zero.2 hne₀)
    have hinj' : Set.InjOn (fun x : ZMod N => 2 * x) ((A.erase b₀) : Set (ZMod N)) := by
      intro x hx y hy hxy
      by_contra hne
      have hxA : x ∈ A := Finset.mem_of_mem_erase hx
      have hyA : y ∈ A := Finset.mem_of_mem_erase hy
      have hxb₀ : x ≠ b₀ := Finset.ne_of_mem_erase hx
      have hyb₀ : y ≠ b₀ := Finset.ne_of_mem_erase hy
      have hdiff : 2 * (x - y) = 0 := by linear_combination hxy
      obtain ⟨_, hval⟩ := two_mul_eq_zero_imp hN hdiff (sub_ne_zero.2 hne)
      have heq_sub : x - y = a₀ - b₀ := hval.trans hval₀.symm
      have hsum : x + b₀ = a₀ + y := by linear_combination heq_sub
      by_cases hay : a₀ = y
      · subst hay
        have hxb : x = b₀ := by linear_combination hsum + heq₀
        exact hxb₀ hxb
      · rcases sidon_of_valid hv hxA hb₀ ha₀ hyA hay hsum with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hyb₀ h2.symm
        · exact hne h1
    have hsub : (A.erase b₀).image (fun x : ZMod N => 2 * x) ⊆ A.image (fun x : ZMod N => 2 * x) :=
      Finset.image_subset_image (Finset.erase_subset _ _)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj', Finset.card_erase_of_mem hb₀] at hcard
    have hpos : 0 < A.card := Finset.card_pos.2 ⟨b₀, hb₀⟩
    omega

/- Iterated sumsets and general subset duality -/

private def iterSum {N : ℕ} (A : Finset (ZMod N)) : ℕ → Finset (ZMod N)
  | 0 => {0}
  | 1 => A
  | k + 1 => iterSum A k + A

private lemma iterSum_zero {N : ℕ} (A : Finset (ZMod N)) : iterSum A 0 = {0} := rfl
private lemma iterSum_one {N : ℕ} (A : Finset (ZMod N)) : iterSum A 1 = A := rfl
private lemma iterSum_two {N : ℕ} (A : Finset (ZMod N)) : iterSum A 2 = A + A := rfl
private lemma iterSum_three {N : ℕ} (A : Finset (ZMod N)) : iterSum A 3 = A + A + A := rfl

private lemma mem_iterSum_iff {N : ℕ} (A : Finset (ZMod N)) :
    ∀ k x, x ∈ iterSum A k ↔
      ∃ P : Multiset (ZMod N), (∀ a ∈ P, a ∈ A) ∧ P.card = k ∧ P.sum = x := by
  intro k
  induction k with
  | zero =>
    intro x
    simp only [iterSum_zero, Finset.mem_singleton]
    constructor
    · rintro rfl; exact ⟨0, by simp, rfl, rfl⟩
    · rintro ⟨P, _, hc, hs⟩
      rw [Multiset.card_eq_zero.1 hc] at hs; exact hs.symm
  | succ k ih =>
    cases k with
    | zero =>
      intro x
      change x ∈ A ↔ _
      constructor
      · intro hx; exact ⟨{x}, fun a ha => by rw [Multiset.mem_singleton.1 ha]; exact hx,
          Multiset.card_singleton x, Multiset.sum_singleton x⟩
      · rintro ⟨P, hP, hc, hs⟩
        obtain ⟨a, rfl⟩ := Multiset.card_eq_one.1 hc
        simp only [Multiset.sum_singleton] at hs
        subst hs; exact hP a (by simp)
    | succ k' =>
      intro x
      change x ∈ iterSum A (k' + 1) + A ↔ _
      rw [Finset.mem_add]
      constructor
      · rintro ⟨y, hy, a, ha, rfl⟩
        obtain ⟨P, hP, hc, hs⟩ := (ih y).1 hy
        refine ⟨a ::ₘ P, ?_, by simp [hc], by simp [hs, add_comm]⟩
        intro b hb
        rcases Multiset.mem_cons.1 hb with rfl | hb'
        · exact ha
        · exact hP b hb'
      · rintro ⟨P, hP, hc, hs⟩
        have hne : P ≠ 0 := by intro h; simp [h] at hc
        obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
        obtain ⟨Q, rfl⟩ := Multiset.exists_cons_of_mem ha
        refine ⟨Q.sum, (ih Q.sum).2 ⟨Q, fun b hb => hP b (Multiset.mem_cons_of_mem hb),
          by simpa using hc, rfl⟩, a, hP a (Multiset.mem_cons_self a Q), ?_⟩
        rw [← hs, Multiset.sum_cons, add_comm]

private lemma duality_on {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    (U : Finset (ZMod N)) {i : ℕ} (hi : i ≤ A.card) :
    (iterSum A i ∩ U).card +
      (iterSum A (A.card - i) ∩ U.image (fun x => (∑ a ∈ A, a) - x)).card ≤
      U.card + (((A.powersetCard i).image (fun Q => ∑ x ∈ Q, x)) ∩ U).card := by
  classical
  let S : ZMod N := ∑ a ∈ A, a
  let refl : ZMod N → ZMod N := fun x => S - x
  have hrefl_inv : ∀ x, refl (refl x) = x := fun x => by simp [refl]
  have hrefl_inj : Function.Injective refl := Function.LeftInverse.injective hrefl_inv
  let L : Finset (ZMod N) := iterSum A i ∩ U
  let R : Finset (ZMod N) := (iterSum A (A.card - i)).image refl ∩ U
  have hRcard : R.card = (iterSum A (A.card - i) ∩ U.image refl).card := by
    have hmap : R = (iterSum A (A.card - i) ∩ U.image refl).image refl := by
      ext x
      simp only [R, Finset.mem_inter, Finset.mem_image]
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hxU⟩
        exact ⟨y, ⟨hy, ⟨refl y, hxU, hrefl_inv y⟩⟩, rfl⟩
      · rintro ⟨y, ⟨hy, ⟨z, hzU, hzy⟩⟩, rfl⟩
        refine ⟨⟨y, hy, rfl⟩, ?_⟩
        rw [← hzy, hrefl_inv]; exact hzU
    rw [hmap, Finset.card_image_of_injective _ hrefl_inj]
  have hunion : (L ∪ R).card ≤ U.card :=
    Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
  have hinter : L ∩ R ⊆ ((A.powersetCard i).image (fun Q => ∑ x ∈ Q, x)) ∩ U := by
    intro x hx
    simp only [L, R, Finset.mem_inter, Finset.mem_image] at hx ⊢
    obtain ⟨⟨hxL, hxU⟩, ⟨y, hy, hyx⟩, _⟩ := hx
    refine ⟨?_, hxU⟩
    obtain ⟨P, hP, hPc, hPs⟩ := (mem_iterSum_iff A i x).1 hxL
    obtain ⟨Q, hQ, hQc, hQs⟩ := (mem_iterSum_iff A (A.card - i) y).1 hy
    have hPR_mem : ∀ z ∈ P + Q, z ∈ A := by
      intro z hz
      rcases Multiset.mem_add.1 hz with hz | hz
      · exact hP z hz
      · exact hQ z hz
    have hPR_card : (P + Q).card = A.card := by
      rw [Multiset.card_add, hPc, hQc]; omega
    have hPR_sum : (P + Q).sum = ∑ a ∈ A, a := by
      rw [Multiset.sum_add, hPs, hQs]
      dsimp only [refl, S] at hyx
      linear_combination -hyx
    have hPR_eq : P + Q = A.val :=
      multiset_eq_of_valid hv (P + Q) hPR_mem A Finset.Subset.rfl hPR_card hPR_sum
    have hP_le : P ≤ A.val := by
      rw [← hPR_eq]; exact Multiset.le_add_right P Q
    have hP_nodup : P.Nodup := Multiset.nodup_of_le hP_le A.nodup
    refine ⟨⟨P, hP_nodup⟩, Finset.mem_powersetCard.2 ⟨?_, ?_⟩, ?_⟩
    · intro z hz; exact hP z hz
    · exact hPc
    · simp only [Finset.sum, Multiset.map_id']; exact hPs
  have hsum := Finset.card_union_add_card_inter L R
  have hle := Finset.card_le_card hinter
  change L.card + (iterSum A (A.card - i) ∩ U.image refl).card ≤ _
  rw [← hRcard]
  omega

private lemma duality_univ {N : ℕ} [NeZero N] {A : Finset (ZMod N)} (hv : IsValidMod A)
    {i : ℕ} (hi : i ≤ A.card) :
    (iterSum A i).card + (iterSum A (A.card - i)).card ≤ N + Nat.choose A.card i := by
  classical
  have h := duality_on hv (Finset.univ : Finset (ZMod N)) hi
  have himg : (Finset.univ : Finset (ZMod N)).image (fun x => (∑ a ∈ A, a) - x) = Finset.univ := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact ⟨(∑ a ∈ A, a) - x, by abel⟩
  rw [himg, Finset.inter_univ, Finset.inter_univ, Finset.inter_univ, Finset.card_univ, ZMod.card,
    Finset.card_image_of_injOn (subset_sum_inj hv i), Finset.card_powersetCard] at h
  exact h

private lemma card_two_sumset_ge {N : ℕ} (hN : 0 < N) {A : Finset (ZMod N)} (hv : IsValidMod A) :
    Nat.choose A.card 2 + A.card ≤
      (iterSum A 2).card +
        (if Set.InjOn (fun x : ZMod N => 2 * x) (A : Set (ZMod N)) then 0 else 1) := by
  classical
  let S2 := (A.powersetCard 2).image (fun Q => ∑ x ∈ Q, x)
  let D := A.image (fun x : ZMod N => 2 * x)
  have hS2sub : S2 ⊆ iterSum A 2 := by
    intro x hx
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_powersetCard] at hQ
    exact (mem_iterSum_iff A 2 _).2 ⟨Q.val, fun z hz => hQ.1 hz, by simpa using hQ.2,
      Finset.sum_val Q⟩
  have hDsub : D ⊆ iterSum A 2 := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    rw [iterSum_two]
    exact Finset.mem_add.2 ⟨a, ha, a, ha, by ring⟩
  have hdj : Disjoint S2 D := by
    rw [Finset.disjoint_left]
    intro x hxS hxD
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hxS
    obtain ⟨a, ha, heq⟩ := Finset.mem_image.1 hxD
    rw [Finset.mem_powersetCard] at hQ
    have hmeq := multiset_eq_of_valid hv {a, a}
      (fun z hz => by simp at hz; rcases hz with rfl; exact ha) Q hQ.1
      (by simp [hQ.2]) (by simp; linear_combination heq)
    have hcnt : ({a, a} : Multiset (ZMod N)).count a = Q.val.count a := by rw [hmeq]
    have h1 : ({a, a} : Multiset (ZMod N)).count a = 2 := by simp
    have h2 : Q.val.count a ≤ 1 := Multiset.nodup_iff_count_le_one.1 Q.nodup a
    omega
  have hcard : S2.card + D.card ≤ (iterSum A 2).card := by
    rw [← Finset.card_union_of_disjoint hdj]
    exact Finset.card_le_card (Finset.union_subset hS2sub hDsub)
  have hS2 : S2.card = Nat.choose A.card 2 := by
    rw [Finset.card_image_of_injOn (subset_sum_inj hv 2), Finset.card_powersetCard]
  have hD := card_two_mul_ge hN hv
  dsimp only [D] at hcard
  omega

/- Odd moduli and cap moduli for `n ≤ 6` from `H1` -/

private lemma odd_le_six (h1 : H1) :
    ∀ n N : ℕ, n ≤ 6 → N % 2 = 1 → ∀ A : Finset (ZMod N), A.card = n → IsValidMod A →
      2 ^ n ≤ N + 1 := by
  intro n N hn hodd A hA hv
  have hN : 0 < N := by omega
  have : NeZero N := ⟨by omega⟩
  have hinj : Set.InjOn (fun x : ZMod N => 2 * x) (A : Set (ZMod N)) :=
    (mul_two_inj_of_odd hodd).injOn
  have h2 := card_two_sumset_ge hN hv
  rw [if_pos hinj, add_zero, hA] at h2
  have h3 := h1.1 N hN A hv
  rw [if_pos hinj, add_zero, hA, ← iterSum_three] at h3
  interval_cases n
  · norm_num
  · omega
  · have hd := duality_univ hv (i := 1) (by omega)
    rw [hA, iterSum_one, hA] at hd
    simp only [Nat.choose] at hd; norm_num at hd; omega
  · have hd := duality_univ hv (i := 1) (by omega)
    rw [hA, iterSum_one, hA] at hd
    simp only [Nat.choose] at hd h2; norm_num at hd h2; omega
  · have hd := duality_univ hv (i := 2) (by omega)
    rw [hA] at hd
    simp only [Nat.choose] at hd h2; norm_num at hd h2; omega
  · have hd := duality_univ hv (i := 2) (by omega)
    rw [hA] at hd
    simp only [Nat.choose] at hd h2 h3; norm_num at hd h2 h3; omega
  · have hd := duality_univ hv (i := 3) (by omega)
    rw [hA] at hd
    simp only [Nat.choose] at hd h3; norm_num at hd h3; omega

private lemma cap_le_six (h1 : H1) :
    ∀ n v : ℕ, n ≤ 6 → v < n → n < 2 ^ v →
      ∀ A : Finset (ZMod (2 ^ n - 2 ^ v)), A.card = n → ¬ IsValidMod A := by
  intro n v hn hvn hnv A hA hv
  have hN : 0 < 2 ^ n - 2 ^ v := Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by decide) hvn)
  have : NeZero (2 ^ n - 2 ^ v) := ⟨by omega⟩
  have h2 := card_two_sumset_ge hN hv
  have h3 := h1.1 (2 ^ n - 2 ^ v) hN A hv
  rw [hA] at h2 h3
  rw [← iterSum_three] at h3
  have h2' : Nat.choose n 2 + n ≤ (iterSum A 2).card + 1 := by split_ifs at h2 <;> omega
  have h3' : Nat.choose n 3 + Nat.choose (n + 1) 2 ≤ (iterSum A 3).card + 2 := by
    split_ifs at h3 <;> omega
  interval_cases n
  · omega
  · omega
  · have : v = 0 ∨ v = 1 := by omega
    rcases this with rfl | rfl <;> omega
  · have hv2 : v = 2 := by
      have : v = 0 ∨ v = 1 ∨ v = 2 := by omega
      rcases this with rfl | rfl | rfl <;> omega
    subst hv2
    have hd := duality_univ hv (i := 1) (by omega)
    rw [hA, iterSum_one, hA] at hd
    simp only [Nat.choose] at hd h2'; norm_num at hd h2'; omega
  · have hv3 : v = 3 := by
      have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> omega
    subst hv3
    have hd := duality_univ hv (i := 2) (by omega)
    rw [hA] at hd
    simp only [Nat.choose] at hd h2'; norm_num at hd h2'; omega
  · have hv34 : v = 3 ∨ v = 4 := by
      have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> omega
    have hd := duality_univ hv (i := 2) (by omega)
    rw [hA] at hd
    simp only [Nat.choose] at hd h2' h3'; norm_num at hd h2' h3'
    rcases hv34 with rfl | rfl <;> omega
  · have hv345 : v = 3 ∨ v = 4 ∨ v = 5 := by
      have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hd := duality_univ hv (i := 3) (by omega)
    rw [hA] at hd
    simp only [Nat.choose] at hd h3'; norm_num at hd h3'
    rcases hv345 with rfl | rfl | rfl <;> omega

/- Parity-split duality and balanced antipodal-free even moduli for `n ≤ 6` -/

private def bit {N : ℕ} (heven : 2 ∣ N) : ZMod N →+* ZMod 2 := ZMod.castHom heven _

private lemma bit_val {N : ℕ} [NeZero N] (heven : 2 ∣ N) (a : ZMod N) :
    (bit heven a).val = a.val % 2 := by
  have h := congrArg (bit heven) (ZMod.natCast_zmod_val a)
  rw [map_natCast] at h
  rw [← h, ZMod.val_natCast]

private lemma bit_eq_zero_iff {N : ℕ} [NeZero N] (heven : 2 ∣ N) (a : ZMod N) :
    bit heven a = 0 ↔ a.val % 2 = 0 := by
  constructor
  · intro h; have := congrArg ZMod.val h; rwa [bit_val, ZMod.val_zero] at this
  · intro h; apply ZMod.val_injective 2; rw [bit_val, ZMod.val_zero]; exact h

private lemma bit_eq_one_iff {N : ℕ} [NeZero N] (heven : 2 ∣ N) (a : ZMod N) :
    bit heven a = 1 ↔ a.val % 2 = 1 := by
  constructor
  · intro h; have := congrArg ZMod.val h
    rw [bit_val] at this; exact this
  · intro h; apply ZMod.val_injective 2; rw [bit_val]; exact h

private lemma card_parity_univ {M : ℕ} [NeZero (2 * M)] (_hM : 0 < M) (r : ZMod 2) :
    ((Finset.univ : Finset (ZMod (2 * M))).filter (fun x => bit (dvd_mul_right 2 M) x = r)).card = M := by
  classical
  let f : Fin M → ZMod (2 * M) := fun k => ((2 * k.val + r.val : ℕ) : ZMod (2 * M))
  have hinj : Function.Injective f := by
    intro i j hij
    have hi : 2 * i.val + r.val < 2 * M := by have := i.isLt; have := ZMod.val_lt r; omega
    have hj : 2 * j.val + r.val < 2 * M := by have := j.isLt; have := ZMod.val_lt r; omega
    have hval := congrArg ZMod.val hij
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi, ZMod.val_natCast, Nat.mod_eq_of_lt hj] at hval
    exact Fin.ext (by omega)
  have himg : (Finset.univ : Finset (Fin M)).image f =
      (Finset.univ : Finset (ZMod (2 * M))).filter (fun x => bit (dvd_mul_right 2 M) x = r) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨k, rfl⟩
      have hk : 2 * k.val + r.val < 2 * M := by have := k.isLt; have := ZMod.val_lt r; omega
      apply ZMod.val_injective 2
      rw [bit_val, ZMod.val_natCast, Nat.mod_eq_of_lt hk]
      have := ZMod.val_lt r; omega
    · intro hbx
      refine ⟨⟨x.val / 2, by have := ZMod.val_lt x; omega⟩, ?_⟩
      dsimp only [f]
      have hmod : x.val % 2 = r.val := by rw [← bit_val (dvd_mul_right 2 M) x, hbx]
      have heq : 2 * (x.val / 2) + r.val = x.val := by omega
      rw [heq, ZMod.natCast_zmod_val]
  rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

private lemma card_pair_parity_zero {N : ℕ} (heven : 2 ∣ N) (A : Finset (ZMod N)) :
    ((A.powersetCard 2).filter (fun Q => bit heven (∑ x ∈ Q, x) = 0)).card =
      Nat.choose (A.filter (fun x => bit heven x = 0)).card 2 +
      Nat.choose (A.filter (fun x => bit heven x = 1)).card 2 := by
  classical
  let E0 := A.filter (fun x => bit heven x = 0)
  let E1 := A.filter (fun x => bit heven x = 1)
  have hdj : Disjoint (E0.powersetCard 2) (E1.powersetCard 2) := by
    rw [Finset.disjoint_left]
    intro Q hQ0 hQ1
    rw [Finset.mem_powersetCard] at hQ0 hQ1
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (by omega : 0 < Q.card)
    have h0 := (Finset.mem_filter.1 (hQ0.1 hx)).2
    have h1 := (Finset.mem_filter.1 (hQ1.1 hx)).2
    have : (0 : ZMod 2) = 1 := h0.symm.trans h1
    exact zero_ne_one this
  have heq : (A.powersetCard 2).filter (fun Q => bit heven (∑ x ∈ Q, x) = 0) =
      E0.powersetCard 2 ∪ E1.powersetCard 2 := by
    ext Q
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_union]
    constructor
    · rintro ⟨⟨hQA, hQc⟩, hbit⟩
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hQc
      rw [Finset.sum_pair hab, map_add] at hbit
      have haA : a ∈ A := hQA (by simp)
      have hbA : b ∈ A := hQA (by simp)
      have h2 : ∀ u v : ZMod 2, u + v = 0 → (u = 0 ∧ v = 0) ∨ (u = 1 ∧ v = 1) := by decide
      rcases h2 _ _ hbit with ⟨ha0, hb0⟩ | ⟨ha1, hb1⟩
      · left; refine ⟨?_, Finset.card_pair hab⟩
        intro z hz; simp at hz; rcases hz with rfl | rfl <;> exact Finset.mem_filter.2 ⟨‹_›, ‹_›⟩
      · right; refine ⟨?_, Finset.card_pair hab⟩
        intro z hz; simp at hz; rcases hz with rfl | rfl <;> exact Finset.mem_filter.2 ⟨‹_›, ‹_›⟩
    · rintro (⟨hQ0, hQc⟩ | ⟨hQ1, hQc⟩)
      · refine ⟨⟨hQ0.trans (Finset.filter_subset _ _), hQc⟩, ?_⟩
        rw [map_sum]
        exact Finset.sum_eq_zero fun x hx => (Finset.mem_filter.1 (hQ0 hx)).2
      · refine ⟨⟨hQ1.trans (Finset.filter_subset _ _), hQc⟩, ?_⟩
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hQc
        rw [Finset.sum_pair hab, map_add, (Finset.mem_filter.1 (hQ1 (by simp))).2,
          (Finset.mem_filter.1 (hQ1 (by simp))).2]
        decide
  rw [heq, Finset.card_union_of_disjoint hdj, Finset.card_powersetCard, Finset.card_powersetCard]

private lemma card_triple_parity {N : ℕ} (heven : 2 ∣ N) (A : Finset (ZMod N)) (r : ZMod 2) :
    ((A.powersetCard 3).filter (fun Q => bit heven (∑ x ∈ Q, x) = r)).card =
      Nat.choose (A.filter (fun x => bit heven x = r)).card 3 +
      (A.filter (fun x => bit heven x = r)).card *
        Nat.choose (A.filter (fun x => bit heven x = r + 1)).card 2 := by
  classical
  let Er := A.filter (fun x => bit heven x = r)
  let Eo := A.filter (fun x => bit heven x = r + 1)
  have hpart : ∀ x ∈ A, bit heven x = r ∨ bit heven x = r + 1 := by
    intro x _
    have : ∀ u v : ZMod 2, u = v ∨ u = v + 1 := by decide
    exact this _ _
  have hne_r : r ≠ r + 1 := by
    have : ∀ u : ZMod 2, u ≠ u + 1 := by decide
    exact this r
  let T1 := Er.powersetCard 3
  let T2 := (Er ×ˢ Eo.powersetCard 2).image (fun p => insert p.1 p.2)
  have hT2inj : Set.InjOn (fun p : ZMod N × Finset (ZMod N) => insert p.1 p.2)
      ((Er ×ˢ Eo.powersetCard 2 : Finset (ZMod N × Finset (ZMod N))) : Set _) := by
    intro p1 hp1 p2 hp2 heq
    dsimp only at heq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard] at hp1 hp2
    have hp1r : bit heven p1.1 = r := (Finset.mem_filter.1 hp1.1).2
    have hp2r : bit heven p2.1 = r := (Finset.mem_filter.1 hp2.1).2
    have hp1in : p1.1 ∈ insert p2.1 p2.2 := heq ▸ Finset.mem_insert_self _ _
    have hp1eq : p1.1 = p2.1 := by
      rcases Finset.mem_insert.1 hp1in with h | h
      · exact h
      · exact absurd (hp1r.symm.trans (Finset.mem_filter.1 (hp2.2.1 h)).2) hne_r
    have hp1not : p1.1 ∉ p1.2 := fun h => hne_r (hp1r.symm.trans (Finset.mem_filter.1 (hp1.2.1 h)).2)
    have hp2not : p2.1 ∉ p2.2 := fun h => hne_r (hp2r.symm.trans (Finset.mem_filter.1 (hp2.2.1 h)).2)
    have hp2eq : p1.2 = p2.2 := by
      have h := congrArg (fun S => S.erase p1.1) heq
      rw [Finset.erase_insert hp1not, hp1eq, Finset.erase_insert hp2not] at h
      exact h
    exact Prod.ext hp1eq hp2eq
  have hdj : Disjoint T1 T2 := by
    rw [Finset.disjoint_left]
    intro Q hQ1 hQ2
    simp only [T1, Finset.mem_powersetCard] at hQ1
    obtain ⟨⟨a, P⟩, hp, rfl⟩ := Finset.mem_image.1 hQ2
    rw [Finset.mem_product, Finset.mem_powersetCard] at hp
    obtain ⟨b, hb⟩ := Finset.card_pos.1 (by rw [hp.2.2]; decide : 0 < P.card)
    have hbr := (Finset.mem_filter.1 (hQ1.1 (Finset.mem_insert_of_mem hb))).2
    have hbo := (Finset.mem_filter.1 (hp.2.1 hb)).2
    exact hne_r (hbr.symm.trans hbo)
  have hset : (A.powersetCard 3).filter (fun Q => bit heven (∑ x ∈ Q, x) = r) = T1 ∪ T2 := by
    ext Q
    simp only [T1, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_union]
    constructor
    · rintro ⟨⟨hQA, hQc⟩, hbit⟩
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hQc
      have haA : a ∈ A := hQA (by simp)
      have hbA : b ∈ A := hQA (by simp)
      have hcA : c ∈ A := hQA (by simp)
      have hsum_bit : bit heven a + bit heven b + bit heven c = r := by
        have h1 : ∑ x ∈ ({a, b, c} : Finset (ZMod N)), x = a + b + c := by
          simp [Finset.sum_insert, hab, hac, hbc, add_assoc]
        rw [h1, map_add, map_add] at hbit; exact hbit
      have hcase : ∀ u v w t : ZMod 2, u + v + w = t →
          (u = t ∧ v = t ∧ w = t) ∨
          (u = t ∧ v = t + 1 ∧ w = t + 1) ∨
          (v = t ∧ u = t + 1 ∧ w = t + 1) ∨
          (w = t ∧ u = t + 1 ∧ v = t + 1) := by decide
      rcases hcase _ _ _ _ hsum_bit with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · left
        refine ⟨?_, by simp [Finset.card_insert_of_notMem, hab, hac, hbc]⟩
        intro z hz; simp at hz
        rcases hz with rfl | rfl | rfl <;> exact Finset.mem_filter.2 ⟨‹_›, ‹_›⟩
      · right
        refine Finset.mem_image.2 ⟨(a, {b, c}), Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨haA, h1⟩,
          Finset.mem_powersetCard.2 ⟨?_, Finset.card_pair hbc⟩⟩, rfl⟩
        intro z hz; simp at hz; rcases hz with rfl | rfl <;> exact Finset.mem_filter.2 ⟨‹_›, ‹_›⟩
      · right
        refine Finset.mem_image.2 ⟨(b, {a, c}), Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hbA, h1⟩,
          Finset.mem_powersetCard.2 ⟨?_, Finset.card_pair hac⟩⟩, ?_⟩
        · intro z hz; simp at hz; rcases hz with rfl | rfl <;> exact Finset.mem_filter.2 ⟨‹_›, ‹_›⟩
        · ext z; simp [or_left_comm]
      · right
        refine Finset.mem_image.2 ⟨(c, {a, b}), Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hcA, h1⟩,
          Finset.mem_powersetCard.2 ⟨?_, Finset.card_pair hab⟩⟩, ?_⟩
        · intro z hz; simp at hz; rcases hz with rfl | rfl <;> exact Finset.mem_filter.2 ⟨‹_›, ‹_›⟩
        · ext z; simp [or_comm, or_left_comm]
    · rintro (⟨hQ1, hQc⟩ | hQ2)
      · refine ⟨⟨hQ1.trans (Finset.filter_subset _ _), hQc⟩, ?_⟩
        obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hQc
        have hsum : ∑ x ∈ ({a, b, c} : Finset (ZMod N)), x = a + b + c := by
          simp [Finset.sum_insert, hab, hac, hbc, add_assoc]
        rw [hsum, map_add, map_add, (Finset.mem_filter.1 (hQ1 (by simp))).2,
          (Finset.mem_filter.1 (hQ1 (by simp))).2, (Finset.mem_filter.1 (hQ1 (by simp))).2]
        have : ∀ t : ZMod 2, t + t + t = t := by decide
        exact this r
      · obtain ⟨⟨a, P⟩, hp, rfl⟩ := Finset.mem_image.1 hQ2
        rw [Finset.mem_product, Finset.mem_powersetCard] at hp
        have haP : a ∉ P := fun h => hne_r ((Finset.mem_filter.1 hp.1).2.symm.trans
          (Finset.mem_filter.1 (hp.2.1 h)).2)
        refine ⟨⟨Finset.insert_subset (Finset.mem_filter.1 hp.1).1
          (hp.2.1.trans (Finset.filter_subset _ _)), by rw [Finset.card_insert_of_notMem haP, hp.2.2]⟩, ?_⟩
        obtain ⟨b, c, hbc, rfl⟩ := Finset.card_eq_two.1 hp.2.2
        rw [Finset.sum_insert haP, Finset.sum_pair hbc, map_add, map_add,
          (Finset.mem_filter.1 hp.1).2, (Finset.mem_filter.1 (hp.2.1 (by simp))).2,
          (Finset.mem_filter.1 (hp.2.1 (by simp))).2]
        have : ∀ t : ZMod 2, t + ((t + 1) + (t + 1)) = t := by decide
        exact this r
  rw [hset, Finset.card_union_of_disjoint hdj, Finset.card_powersetCard,
    Finset.card_image_of_injOn hT2inj, Finset.card_product, Finset.card_powersetCard]

private lemma card_two_even_ge {N : ℕ} [NeZero N] (heven : 2 ∣ N) {A : Finset (ZMod N)} (hv : IsValidMod A)
    (hinj : Set.InjOn (fun x : ZMod N => 2 * x) (A : Set (ZMod N))) :
    A.card + Nat.choose (A.filter (fun x => bit heven x = 0)).card 2 +
      Nat.choose (A.filter (fun x => bit heven x = 1)).card 2 ≤
      (iterSum A 2 ∩ (Finset.univ : Finset (ZMod N)).filter (fun x => bit heven x = 0)).card := by
  classical
  let U0 := (Finset.univ : Finset (ZMod N)).filter (fun x => bit heven x = 0)
  let S20 := ((A.powersetCard 2).filter (fun Q => bit heven (∑ x ∈ Q, x) = 0)).image (fun Q => ∑ x ∈ Q, x)
  let D := A.image (fun x : ZMod N => 2 * x)
  have hS20sub : S20 ⊆ iterSum A 2 ∩ U0 := by
    intro x hx
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hQ
    refine Finset.mem_inter.2 ⟨(mem_iterSum_iff A 2 _).2
      ⟨Q.val, fun z hz => hQ.1.1 hz, by simpa using hQ.1.2, Finset.sum_val Q⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hQ.2⟩⟩
  have hDsub : D ⊆ iterSum A 2 ∩ U0 := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    refine Finset.mem_inter.2 ⟨?_, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    · rw [iterSum_two]; exact Finset.mem_add.2 ⟨a, ha, a, ha, by ring⟩
    · rw [map_mul, map_ofNat]
      have : (2 : ZMod 2) = 0 := by decide
      rw [this, zero_mul]
  have hdj : Disjoint S20 D := by
    rw [Finset.disjoint_left]
    intro x hxS hxD
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hxS
    obtain ⟨a, ha, heq⟩ := Finset.mem_image.1 hxD
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hQ
    have hmeq := multiset_eq_of_valid hv {a, a}
      (fun z hz => by simp at hz; rcases hz with rfl; exact ha) Q hQ.1.1
      (by simp [hQ.1.2]) (by simp; linear_combination heq)
    have hcnt : ({a, a} : Multiset (ZMod N)).count a = Q.val.count a := by rw [hmeq]
    have h1 : ({a, a} : Multiset (ZMod N)).count a = 2 := by simp
    have h2 : Q.val.count a ≤ 1 := Multiset.nodup_iff_count_le_one.1 Q.nodup a
    omega
  have hcard : S20.card + D.card ≤ (iterSum A 2 ∩ U0).card := by
    rw [← Finset.card_union_of_disjoint hdj]
    exact Finset.card_le_card (Finset.union_subset hS20sub hDsub)
  have hS20 : S20.card =
      Nat.choose (A.filter (fun x => bit heven x = 0)).card 2 +
      Nat.choose (A.filter (fun x => bit heven x = 1)).card 2 := by
    rw [Finset.card_image_of_injOn ((subset_sum_inj hv 2).mono (Finset.filter_subset _ _))]
    exact card_pair_parity_zero heven A
  have hD : D.card = A.card := Finset.card_image_of_injOn hinj
  dsimp only [U0] at hcard
  omega

private lemma card_three_parity_ge {N : ℕ} [NeZero N] (hN : 0 < N) (heven : 2 ∣ N)
    (h1 : H1) {A : Finset (ZMod N)} (hv : IsValidMod A)
    (hinj : Set.InjOn (fun x : ZMod N => 2 * x) (A : Set (ZMod N))) (r : ZMod 2) :
    Nat.choose (A.filter (fun x => bit heven x = r)).card 3 +
      (A.filter (fun x => bit heven x = r)).card *
        Nat.choose (A.filter (fun x => bit heven x = r + 1)).card 2 +
      (A.filter (fun x => bit heven x = r)).card * (A.card + 1) ≤
      (iterSum A 3 ∩ (Finset.univ : Finset (ZMod N)).filter (fun x => bit heven x = r)).card +
      (A.filter (fun x => bit heven x = r)).card * (A.filter (fun x => bit heven x = r)).card := by
  classical
  let Er := A.filter (fun x => bit heven x = r)
  let Ur := (Finset.univ : Finset (ZMod N)).filter (fun x => bit heven x = r)
  let S3r := ((A.powersetCard 3).filter (fun Q => bit heven (∑ x ∈ Q, x) = r)).image (fun Q => ∑ x ∈ Q, x)
  let T := Er + A.image (fun x : ZMod N => 2 * x)
  have hS3r_sub : S3r ⊆ iterSum A 3 ∩ Ur := by
    intro x hx
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hQ
    refine Finset.mem_inter.2 ⟨(mem_iterSum_iff A 3 _).2
      ⟨Q.val, fun z hz => hQ.1.1 hz, by simpa using hQ.1.2, Finset.sum_val Q⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hQ.2⟩⟩
  have hT_sub : T ⊆ iterSum A 3 ∩ Ur := by
    intro x hx
    obtain ⟨a, ha, y, hy, rfl⟩ := Finset.mem_add.1 hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
    have haA : a ∈ A := (Finset.mem_filter.1 ha).1
    have har : bit heven a = r := (Finset.mem_filter.1 ha).2
    refine Finset.mem_inter.2 ⟨(mem_iterSum_iff A 3 _).2
      ⟨{a, b, b}, by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption,
        by simp, by simp; ring⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    rw [map_add, map_mul, map_ofNat, har]
    have : (2 : ZMod 2) = 0 := by decide
    rw [this, zero_mul, add_zero]
  have hdj : Disjoint S3r T := by
    rw [Finset.disjoint_left]
    intro x hxS hxT
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hxS
    obtain ⟨a, ha, y, hy, heq⟩ := Finset.mem_add.1 hxT
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hQ
    have haA : a ∈ A := (Finset.mem_filter.1 ha).1
    have hmeq := multiset_eq_of_valid hv {a, b, b}
      (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> assumption) Q hQ.1.1
      (by simp [hQ.1.2]) (by simp; linear_combination heq)
    have hcnt : ({a, b, b} : Multiset (ZMod N)).count b = Q.val.count b := by rw [hmeq]
    have h1 : 2 ≤ ({a, b, b} : Multiset (ZMod N)).count b := by
      simp [Multiset.count_cons]
    have h2 : Q.val.count b ≤ 1 := Multiset.nodup_iff_count_le_one.1 Q.nodup b
    omega
  have hcard : S3r.card + T.card ≤ (iterSum A 3 ∩ Ur).card := by
    rw [← Finset.card_union_of_disjoint hdj]
    exact Finset.card_le_card (Finset.union_subset hS3r_sub hT_sub)
  have hS3r : S3r.card =
      Nat.choose Er.card 3 + Er.card * Nat.choose (A.filter (fun x => bit heven x = r + 1)).card 2 := by
    rw [Finset.card_image_of_injOn ((subset_sum_inj hv 3).mono (Finset.filter_subset _ _))]
    exact card_triple_parity heven A r
  have hT := h1.2 N hN (Nat.dvd_iff_mod_eq_zero.1 heven) A Er hv hinj (Finset.filter_subset _ _)
  dsimp only [Ur, Er, T] at hcard hS3r hT
  omega

private lemma balanced_le_six (h1 : H1) :
    ∀ n N : ℕ, n ≤ 6 → 0 < N → N % 2 = 0 → ∀ A : Finset (ZMod N), A.card = n → IsValidMod A →
      Set.InjOn (fun x : ZMod N => 2 * x) (A : Set (ZMod N)) →
      2 ≤ (A.filter fun a => a.val % 2 = 0).card →
      2 ≤ (A.filter fun a => a.val % 2 = 1).card →
      2 ^ n ≤ N := by
  classical
  intro n N hn hN hpar A hA hv hinj he0 he1
  obtain ⟨M, rfl⟩ : ∃ M, N = 2 * M := ⟨N / 2, by omega⟩
  have hM : 0 < M := by omega
  have : NeZero (2 * M) := ⟨by omega⟩
  have heven : 2 ∣ 2 * M := dvd_mul_right 2 M
  let E0 := A.filter (fun x => bit heven x = 0)
  let E1 := A.filter (fun x => bit heven x = 1)
  have hE0eq : E0 = A.filter (fun a => a.val % 2 = 0) :=
    Finset.filter_congr fun a _ => bit_eq_zero_iff heven a
  have hE1eq : E1 = A.filter (fun a => a.val % 2 = 1) :=
    Finset.filter_congr fun a _ => bit_eq_one_iff heven a
  have hp2 : 2 ≤ E0.card := by rwa [hE0eq]
  have hq2 : 2 ≤ E1.card := by rwa [hE1eq]
  have hpq : E0.card + E1.card = n := by
    have h := Finset.card_filter_add_card_filter_not (s := A) (fun a : ZMod (2 * M) => a.val % 2 = 0)
    have e : A.filter (fun a : ZMod (2 * M) => ¬ a.val % 2 = 0) = A.filter (fun a => a.val % 2 = 1) :=
      Finset.filter_congr fun a _ => by omega
    rw [e, ← hE0eq, ← hE1eq, hA] at h; exact h
  let U0 := (Finset.univ : Finset (ZMod (2 * M))).filter (fun x => bit heven x = 0)
  let U1 := (Finset.univ : Finset (ZMod (2 * M))).filter (fun x => bit heven x = 1)
  have hU0card : U0.card = M := card_parity_univ hM 0
  have hbitS : bit heven (∑ a ∈ A, a) = (E1.card : ZMod 2) := by
    rw [map_sum, ← Finset.sum_filter_add_sum_filter_not A (fun x => bit heven x = 0)]
    have h0 : ∑ x ∈ A.filter (fun x => bit heven x = 0), bit heven x = 0 :=
      Finset.sum_eq_zero fun x hx => (Finset.mem_filter.1 hx).2
    have h1f : A.filter (fun x => ¬ bit heven x = 0) = E1 := by
      refine Finset.filter_congr fun x _ => ?_
      have : ∀ u : ZMod 2, u ≠ 0 ↔ u = 1 := by decide
      exact this _
    rw [h0, zero_add, h1f]
    have : ∑ x ∈ E1, bit heven x = ∑ _x ∈ E1, (1 : ZMod 2) :=
      Finset.sum_congr rfl fun x hx => (Finset.mem_filter.1 hx).2
    rw [this, Finset.sum_const, nsmul_eq_mul, mul_one]
  have himg_U0 : ∀ r : ZMod 2, bit heven (∑ a ∈ A, a) = r →
      U0.image (fun x => (∑ a ∈ A, a) - x) =
        (Finset.univ : Finset (ZMod (2 * M))).filter (fun x => bit heven x = r) := by
    intro r hr
    ext x
    simp only [U0, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [map_sub, hr, hy, sub_zero]
    · intro hx
      refine ⟨(∑ a ∈ A, a) - x, ?_, by abel⟩
      rw [map_sub, hr, hx, sub_self]
  have hsig_eq : ∀ k, (((A.powersetCard k).image (fun Q => ∑ x ∈ Q, x)) ∩ U0).card =
      ((A.powersetCard k).filter (fun Q => bit heven (∑ x ∈ Q, x) = 0)).card := by
    intro k
    have heq : ((A.powersetCard k).image (fun Q => ∑ x ∈ Q, x)) ∩ U0 =
        ((A.powersetCard k).filter (fun Q => bit heven (∑ x ∈ Q, x) = 0)).image (fun Q => ∑ x ∈ Q, x) := by
      ext x
      simp only [U0, Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨Q, hQ, rfl⟩, hx⟩; exact ⟨Q, ⟨hQ, hx⟩, rfl⟩
      · rintro ⟨Q, ⟨hQ, hx⟩, rfl⟩; exact ⟨⟨Q, hQ, rfl⟩, hx⟩
    rw [heq, Finset.card_image_of_injOn ((subset_sum_inj hv k).mono (Finset.filter_subset _ _))]
  have h20 := card_two_even_ge heven hv hinj
  have h30 := card_three_parity_ge hN heven h1 hv hinj 0
  have h31 := card_three_parity_ge hN heven h1 hv hinj 1
  have hE1_add : A.filter (fun x => bit heven x = (0 : ZMod 2) + 1) =
      A.filter (fun x => bit heven x = 1) := by simp
  have hE0_add : A.filter (fun x => bit heven x = (1 : ZMod 2) + 1) =
      A.filter (fun x => bit heven x = 0) := by
    have : (1 : ZMod 2) + 1 = 0 := by decide
    simp [this]
  rw [hE1_add] at h30
  rw [hE0_add] at h31
  have hn4 : 4 ≤ n := by omega
  interval_cases n
  · -- n = 4, (p, q) = (2, 2)
    have hp : (A.filter (fun x => bit heven x = 0)).card = 2 := by change E0.card = 2; omega
    have hq : (A.filter (fun x => bit heven x = 1)).card = 2 := by change E1.card = 2; omega
    have hr0 : bit heven (∑ a ∈ A, a) = 0 := by rw [hbitS, hq]; decide
    have hd := duality_on hv U0 (i := 2) (by omega)
    rw [himg_U0 0 hr0, hU0card, hsig_eq 2, card_pair_parity_zero heven A, hA] at hd
    rw [hA, hp, hq] at h20
    rw [hp, hq] at hd
    simp only [Nat.choose] at hd h20; norm_num at hd h20
    dsimp only [U0] at hd
    omega
  · -- n = 5, (p, q) in {(3, 2), (2, 3)}
    have hcase : ((A.filter (fun x => bit heven x = 0)).card = 3 ∧
        (A.filter (fun x => bit heven x = 1)).card = 2) ∨
        ((A.filter (fun x => bit heven x = 0)).card = 2 ∧
        (A.filter (fun x => bit heven x = 1)).card = 3) := by
      change (E0.card = 3 ∧ E1.card = 2) ∨ (E0.card = 2 ∧ E1.card = 3); omega
    rcases hcase with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · have hr0 : bit heven (∑ a ∈ A, a) = 0 := by rw [hbitS, hq]; decide
      have hd := duality_on hv U0 (i := 2) (by omega)
      rw [himg_U0 0 hr0, hU0card, hsig_eq 2, card_pair_parity_zero heven A, hA] at hd
      rw [hA, hp, hq] at h20 h30
      rw [hp, hq] at hd
      simp only [Nat.choose] at hd h20 h30; norm_num at hd h20 h30
      dsimp only [U0] at hd
      omega
    · have hr1 : bit heven (∑ a ∈ A, a) = 1 := by rw [hbitS, hq]; decide
      have hd := duality_on hv U0 (i := 2) (by omega)
      rw [himg_U0 1 hr1, hU0card, hsig_eq 2, card_pair_parity_zero heven A, hA] at hd
      rw [hA, hp, hq] at h20 h31
      rw [hp, hq] at hd
      simp only [Nat.choose] at hd h20 h31; norm_num at hd h20 h31
      dsimp only [U0, U1] at hd
      omega
  · -- n = 6, (p, q) in {(4, 2), (3, 3), (2, 4)}
    have hcase : ((A.filter (fun x => bit heven x = 0)).card = 4 ∧
        (A.filter (fun x => bit heven x = 1)).card = 2) ∨
        ((A.filter (fun x => bit heven x = 0)).card = 3 ∧
        (A.filter (fun x => bit heven x = 1)).card = 3) ∨
        ((A.filter (fun x => bit heven x = 0)).card = 2 ∧
        (A.filter (fun x => bit heven x = 1)).card = 4) := by
      change (E0.card = 4 ∧ E1.card = 2) ∨ (E0.card = 3 ∧ E1.card = 3) ∨
        (E0.card = 2 ∧ E1.card = 4); omega
    rcases hcase with ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩
    · have hr0 : bit heven (∑ a ∈ A, a) = 0 := by rw [hbitS, hq]; decide
      have hd := duality_on hv U0 (i := 3) (by omega)
      rw [himg_U0 0 hr0, hU0card, hsig_eq 3, card_triple_parity heven A 0, hE1_add, hA] at hd
      rw [hA, hp, hq] at h30
      rw [hp, hq] at hd
      simp only [Nat.choose] at hd h30; norm_num at hd h30
      dsimp only [U0] at hd
      omega
    · have hr1 : bit heven (∑ a ∈ A, a) = 1 := by rw [hbitS, hq]; decide
      have hd := duality_on hv U0 (i := 3) (by omega)
      rw [himg_U0 1 hr1, hU0card, hsig_eq 3, card_triple_parity heven A 0, hE1_add, hA] at hd
      rw [hA, hp, hq] at h30 h31
      rw [hp, hq] at hd
      simp only [Nat.choose] at hd h30 h31; norm_num at hd h30 h31
      dsimp only [U0, U1] at hd
      omega
    · have hr0 : bit heven (∑ a ∈ A, a) = 0 := by rw [hbitS, hq]; decide
      have hd := duality_on hv U0 (i := 3) (by omega)
      rw [himg_U0 0 hr0, hU0card, hsig_eq 3, card_triple_parity heven A 0, hE1_add, hA] at hd
      rw [hA, hp, hq] at h30
      rw [hp, hq] at hd
      simp only [Nat.choose] at hd h30; norm_num at hd h30
      dsimp only [U0] at hd
      omega

/- Halving and antipodal merging for combined descent -/

private lemma halve {M : ℕ} (hM : 0 < M) (C : Finset (ZMod (2 * M))) (p : ℕ)
    (hp : ∀ a ∈ C, a.val % 2 = p) (hC : IsValidMod C) :
    ∃ C' : Finset (ZMod M), C'.card = C.card ∧ IsValidMod C' := by
  classical
  have : NeZero (2 * M) := ⟨by omega⟩
  have : NeZero M := ⟨by omega⟩
  have hinj : Set.InjOn (fun a : ZMod (2 * M) => ((a.val / 2 : ℕ) : ZMod M))
      (C : Set (ZMod (2 * M))) := by
    intro a ha b hb hab
    have ha2 : a.val / 2 < M := by have := ZMod.val_lt a; omega
    have hb2 : b.val / 2 < M := by have := ZMod.val_lt b; omega
    have hq : a.val / 2 = b.val / 2 := by
      have h := (ZMod.natCast_eq_natCast_iff' _ _ _).1 hab
      rwa [Nat.mod_eq_of_lt ha2, Nat.mod_eq_of_lt hb2] at h
    apply ZMod.val_injective
    have h1 := hp a ha
    have h2 := hp b hb
    omega
  refine ⟨C.image fun a => ((a.val / 2 : ℕ) : ZMod M), Finset.card_image_of_injOn hinj, ?_⟩
  intro m' hsize hsum c' hc'
  obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.1 hc'
  rw [Finset.sum_image hinj, Finset.card_image_of_injOn hinj] at hsize
  rw [Finset.sum_image hinj, Finset.sum_image hinj] at hsum
  have hS : (∑ a ∈ C, m' ((a.val / 2 : ℕ) : ZMod M) * (a.val / 2)) ≡
      (∑ a ∈ C, a.val / 2) [MOD M] := by
    rw [← ZMod.natCast_eq_natCast_iff]; push_cast; exact hsum
  have hval : ∀ a ∈ C, a = ((2 * (a.val / 2) + p : ℕ) : ZMod (2 * M)) := by
    intro a ha
    have h1 := hp a ha
    have h2 : 2 * (a.val / 2) + p = a.val := by omega
    rw [h2, ZMod.natCast_zmod_val]
  refine hC (fun a => m' ((a.val / 2 : ℕ) : ZMod M)) hsize ?_ a₀ ha₀
  have hL : ∑ a ∈ C, ((m' ((a.val / 2 : ℕ) : ZMod M) : ℕ) : ZMod (2 * M)) * a
      = ((∑ a ∈ C, m' ((a.val / 2 : ℕ) : ZMod M) * (2 * (a.val / 2) + p) : ℕ) : ZMod (2 * M)) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Nat.cast_mul]; congr 1; exact hval a ha
  have hR : ∑ a ∈ C, a = ((∑ a ∈ C, (2 * (a.val / 2) + p) : ℕ) : ZMod (2 * M)) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun a ha => hval a ha
  rw [hL, hR, ZMod.natCast_eq_natCast_iff]
  have e1 : ∑ a ∈ C, m' ((a.val / 2 : ℕ) : ZMod M) * (2 * (a.val / 2) + p)
      = 2 * (∑ a ∈ C, m' ((a.val / 2 : ℕ) : ZMod M) * (a.val / 2)) + p * C.card := by
    rw [← hsize, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  have e2 : ∑ a ∈ C, (2 * (a.val / 2) + p) = 2 * (∑ a ∈ C, a.val / 2) + p * C.card := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_comm p]
  rw [e1, e2]
  exact (Nat.ModEq.mul_left' 2 hS).add_right _

private lemma project_kernel {M : ℕ} (hM : 0 < M) (x : ZMod (2 * M))
    (hx : ZMod.castHom (dvd_mul_left M 2) (ZMod M) x = 0) :
    x = 0 ∨ x = (M : ZMod (2 * M)) := by
  have : NeZero (2 * M) := ⟨by omega⟩
  have hval : (x.val : ZMod M) = 0 := by
    have e := congrArg (ZMod.castHom (dvd_mul_left M 2) (ZMod M)) (ZMod.natCast_zmod_val x)
    rw [map_natCast] at e
    exact e.trans hx
  obtain ⟨j, hj⟩ := (ZMod.natCast_eq_zero_iff _ _).1 hval
  have bound := ZMod.val_lt x
  have small : j < 2 := by by_contra! h; nlinarith
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · left; exact (ZMod.val_eq_zero x).1 (by simpa using hj)
  · right; apply ZMod.val_injective (n := 2 * M)
    rw [ZMod.val_cast_of_lt (by omega)]; simpa using hj

private lemma merge_antipodal {M : ℕ} (hM : 0 < M) {A : Finset (ZMod (2 * M))} (hv : IsValidMod A)
    (hnot : ¬ Set.InjOn (fun x : ZMod (2 * M) => 2 * x) (A : Set (ZMod (2 * M)))) :
    ∃ B : Finset (ZMod M), B.card = A.card - 1 ∧ IsValidMod B := by
  classical
  have : NeZero (2 * M) := ⟨by omega⟩
  simp only [Set.InjOn, not_forall] at hnot
  obtain ⟨a₀, ha₀, b₀, hb₀, heq₀, hne₀⟩ := hnot
  let A' := A.image (fun x => x - a₀)
  have hA'card : A'.card = A.card := Finset.card_image_of_injective _ sub_left_injective
  have hv' : IsValidMod A' := OMA.R_Arxiv_2607_08366_min_modulus_R2.valid_translate A a₀ hv
  have h0A' : (0 : ZMod (2 * M)) ∈ A' := Finset.mem_image.2 ⟨a₀, ha₀, sub_self a₀⟩
  have hdiff : 2 * (b₀ - a₀) = 0 := by linear_combination -heq₀
  have hbaM : b₀ - a₀ = (M : ZMod (2 * M)) :=
    (halves hM _).1 hdiff |>.resolve_left (sub_ne_zero.2 (Ne.symm hne₀))
  have hMA' : (M : ZMod (2 * M)) ∈ A' := Finset.mem_image.2 ⟨b₀, hb₀, hbaM⟩
  let t : ZMod (2 * M) := M
  let f := ZMod.castHom (dvd_mul_left M 2) (ZMod M)
  let E := A'.erase t
  have tne : t ≠ 0 := by
    have val : t.val = M := ZMod.val_cast_of_lt (by omega)
    intro he; rw [he, ZMod.val_zero] at val; omega
  have hEcard : E.card = A'.card - 1 := Finset.card_erase_of_mem hMA'
  have hinj : Set.InjOn f (E : Set (ZMod (2 * M))) := by
    intro x hx y hy e
    by_contra ne
    have hxy : x - y = t :=
      (project_kernel hM (x - y) (by change f (x - y) = 0; rw [map_sub, e, sub_self])).resolve_left
        (sub_ne_zero.2 ne)
    have hsum : x + 0 = t + y := by linear_combination hxy
    have hty : t ≠ y := Ne.symm (Finset.ne_of_mem_erase hy)
    rcases sidon_of_valid hv' (Finset.mem_of_mem_erase hx) h0A' hMA' (Finset.mem_of_mem_erase hy)
        hty hsum with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Finset.ne_of_mem_erase hx h1
    · exact ne h1
  refine ⟨E.image f, by rw [Finset.card_image_of_injOn hinj, hEcard, hA'card], ?_⟩
  intro m cnt sum u hu
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hu
  rw [Finset.sum_image hinj, Finset.card_image_of_injOn hinj] at cnt
  rw [Finset.sum_image hinj, Finset.sum_image hinj] at sum
  let w : ZMod (2 * M) → ℕ := fun a => if a = t then 0 else m (f a)
  have wt : w t = 0 := by simp [w]
  have wE : ∀ a ∈ E, w a = m (f a) := fun a ha => if_neg (Finset.ne_of_mem_erase ha)
  have wc : ∑ a ∈ A', w a = E.card := by
    rw [← Finset.sum_erase_add _ _ hMA', wt, add_zero]
    exact (Finset.sum_congr rfl wE).trans cnt
  have ws : ∑ a ∈ A', (w a : ZMod (2 * M)) * a = ∑ a ∈ E, (m (f a) : ZMod (2 * M)) * a := by
    rw [← Finset.sum_erase_add _ _ hMA', wt, Nat.cast_zero, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun a ha => by rw [wE a ha]
  let diff := (∑ a ∈ A', (w a : ZMod (2 * M)) * a) - ∑ a ∈ E, a
  have fd : f diff = 0 := by
    dsimp only [diff]; rw [ws, map_sub, map_sum, map_sum]
    simp only [map_mul, map_natCast, sum, sub_self]
  have lift : ∀ b ∈ A', diff + b = t → ∀ a ∈ A', w a + (if a = b then 1 else 0) = 1 := by
    intro b hb eqn
    apply hv'
    · rw [Finset.sum_add_distrib, wc]
      have hpos := Finset.card_pos.2 (⟨0, h0A'⟩ : A'.Nonempty)
      simp only [Finset.sum_ite_eq', hb, if_true, hEcard]; omega
    · simp only [Nat.cast_add, add_mul, Finset.sum_add_distrib, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', hb, if_true]
      have hfull : (∑ a ∈ E, a) + t = ∑ a ∈ A', a := Finset.sum_erase_add _ _ hMA'
      dsimp only [diff] at eqn
      linear_combination eqn + hfull
  rcases project_kernel hM diff fd with eq0 | eqt
  · have all := lift t hMA' (by rw [eq0, zero_add])
    have hxne := Finset.ne_of_mem_erase hx
    simpa [w, hx, hxne] using all x (Finset.mem_of_mem_erase hx)
  · have bad := lift 0 h0A' (by rw [eqt, add_zero]) t hMA'
    simp [w, tne] at bad

private lemma step_down_even {M : ℕ} (hM : 0 < M) {n : ℕ} {A : Finset (ZMod (2 * M))}
    (hA : A.card = n) (hv : IsValidMod A)
    (hbal_all : ∀ k N : ℕ, 0 < N → N % 2 = 0 → ∀ B : Finset (ZMod N), B.card = k → IsValidMod B →
      Set.InjOn (fun x : ZMod N => 2 * x) (B : Set (ZMod N)) →
      2 ≤ (B.filter fun a => a.val % 2 = 0).card →
      2 ≤ (B.filter fun a => a.val % 2 = 1).card → 2 ^ k ≤ N)
    (hlt : 2 * M < 2 ^ n) :
    ∃ B : Finset (ZMod M), n ≤ B.card + 1 ∧ IsValidMod B := by
  classical
  by_cases hinj : Set.InjOn (fun x : ZMod (2 * M) => 2 * x) (A : Set (ZMod (2 * M)))
  · by_cases hbal : 2 ≤ (A.filter fun a => a.val % 2 = 0).card ∧
        2 ≤ (A.filter fun a => a.val % 2 = 1).card
    · exfalso
      have := hbal_all n (2 * M) (by omega) (by omega) A hA hv hinj hbal.1 hbal.2
      omega
    · have hsplit : (A.filter fun a => a.val % 2 = 0).card +
          (A.filter fun a => a.val % 2 = 1).card = n := by
        have h := Finset.card_filter_add_card_filter_not (s := A)
          (fun a : ZMod (2 * M) => a.val % 2 = 0)
        have e : A.filter (fun a : ZMod (2 * M) => ¬ a.val % 2 = 0) =
            A.filter (fun a => a.val % 2 = 1) := Finset.filter_congr fun a _ => by omega
        rw [e, hA] at h; exact h
      obtain ⟨C, p, hCA, hCp, hCn⟩ : ∃ (C : Finset (ZMod (2 * M))) (p : ℕ),
          C ⊆ A ∧ (∀ a ∈ C, a.val % 2 = p) ∧ n ≤ C.card + 1 := by
        rcases Nat.lt_or_ge (A.filter fun a => a.val % 2 = 1).card 2 with hO | hO
        · exact ⟨_, 0, Finset.filter_subset _ _, fun a ha => (Finset.mem_filter.1 ha).2, by omega⟩
        · have hE : (A.filter fun a => a.val % 2 = 0).card < 2 := by
            by_contra hcon; exact hbal ⟨by omega, hO⟩
          exact ⟨_, 1, Finset.filter_subset _ _, fun a ha => (Finset.mem_filter.1 ha).2, by omega⟩
      obtain ⟨C', hC'card, hC'valid⟩ := halve hM C p hCp (isValidMod_subset hCA hv)
      exact ⟨C', by omega, hC'valid⟩
  · obtain ⟨B, hBcard, hBvalid⟩ := merge_antipodal hM hv hinj
    exact ⟨B, by omega, hBvalid⟩

private lemma descent (hodd_all : ∀ n N : ℕ, N % 2 = 1 → ∀ A : Finset (ZMod N), A.card = n →
      IsValidMod A → 2 ^ n ≤ N + 1)
    (hbal_all : ∀ n N : ℕ, 0 < N → N % 2 = 0 → ∀ A : Finset (ZMod N), A.card = n → IsValidMod A →
      Set.InjOn (fun x : ZMod N => 2 * x) (A : Set (ZMod N)) →
      2 ≤ (A.filter fun a => a.val % 2 = 0).card →
      2 ≤ (A.filter fun a => a.val % 2 = 1).card → 2 ^ n ≤ N) :
    ∀ N : ℕ, 0 < N → ∀ (n : ℕ) (A : Finset (ZMod N)), A.card = n → IsValidMod A →
      ∃ v : ℕ, 2 ^ v ∣ N ∧ 2 ^ n ≤ N + 2 ^ v := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN n A hA hv
    rcases Nat.mod_two_eq_zero_or_one N with hpar | hpar
    · obtain ⟨M, rfl⟩ : ∃ M, N = 2 * M := ⟨N / 2, by omega⟩
      have hM : 0 < M := by omega
      by_cases hle : 2 ^ n ≤ 2 * M
      · exact ⟨0, one_dvd _, by omega⟩
      · obtain ⟨B, hBn, hBv⟩ := step_down_even hM hA hv hbal_all (by omega)
        obtain ⟨v, hv_dvd, hv_le⟩ := ih M (by omega) hM B.card B rfl hBv
        refine ⟨v + 1, ?_, ?_⟩
        · rw [pow_succ, mul_comm]; exact Nat.mul_dvd_mul_left 2 hv_dvd
        · have hpow : 2 ^ n ≤ 2 ^ (B.card + 1) := Nat.pow_le_pow_right (by norm_num) hBn
          rw [pow_succ] at hpow ⊢
          omega
    · exact ⟨0, one_dvd _, by simpa using hodd_all n N hpar A hA hv⟩

private lemma transport_valid {N₁ N₂ : ℕ} (h : N₁ = N₂) (A : Finset (ZMod N₁))
    (hv : IsValidMod A) : ∃ A' : Finset (ZMod N₂), A'.card = A.card ∧ IsValidMod A' := by
  subst h; exact ⟨A, rfl, hv⟩

private lemma cap_all (h1 : H1) (hbal_all : ∀ n N : ℕ, 0 < N → N % 2 = 0 →
      ∀ A : Finset (ZMod N), A.card = n → IsValidMod A →
      Set.InjOn (fun x : ZMod N => 2 * x) (A : Set (ZMod N)) →
      2 ≤ (A.filter fun a => a.val % 2 = 0).card →
      2 ≤ (A.filter fun a => a.val % 2 = 1).card → 2 ^ n ≤ N)
    (h4 : H4) :
    ∀ n v : ℕ, v < n → n < 2 ^ v →
      ∀ A : Finset (ZMod (2 ^ n - 2 ^ v)), A.card = n → ¬ IsValidMod A := by
  intro n
  induction n with
  | zero => intro v hv; omega
  | succ m ih =>
    intro v hvn hnv A hA hv
    by_cases hle6 : m + 1 ≤ 6
    · exact cap_le_six h1 (m + 1) v hle6 hvn hnv A hA hv
    · have h7 : 7 ≤ m + 1 := by omega
      by_cases h2 : 2 * (m + 1) ≤ 2 ^ v
      · have hv_pos : 1 ≤ v := by
          rcases Nat.eq_zero_or_pos v with rfl | hv0
          · simp at h2; omega
          · exact hv0
        let v' := v - 1
        have hv_eq : v = v' + 1 := by omega
        have hv'm : v' < m := by omega
        have hmv' : m < 2 ^ v' := by
          have : 2 ^ v = 2 * 2 ^ v' := by rw [hv_eq, pow_succ, mul_comm]
          omega
        let M := 2 ^ m - 2 ^ v'
        have hM : 0 < M := Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by decide) hv'm)
        have hNeq : 2 ^ (m + 1) - 2 ^ v = 2 * M := by
          dsimp only [M]
          rw [hv_eq, pow_succ, pow_succ, mul_comm (2 ^ m) 2, mul_comm (2 ^ v') 2, ← Nat.mul_sub]
        have hlt : 2 * M < 2 ^ (m + 1) := by
          rw [← hNeq]
          exact Nat.sub_lt (by positivity) (by positivity)
        obtain ⟨A', hA'card, hA'val⟩ := transport_valid hNeq A hv
        obtain ⟨B, hBm, hBv⟩ := step_down_even hM (hA'card.trans hA) hA'val hbal_all hlt
        obtain ⟨B', hB'B, hB'card⟩ := Finset.exists_subset_card_eq (show m ≤ B.card by omega)
        exact ih v' hv'm hmv' B' hB'card (isValidMod_subset hB'B hBv)
      · have hlog_lt : Nat.log 2 (m + 1) < v := by
          by_contra hcon
          have hpow : 2 ^ v ≤ 2 ^ Nat.log 2 (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          have hle := Nat.pow_log_le_self 2 (by omega : m + 1 ≠ 0)
          omega
        have hlt_log2 : v < Nat.log 2 (m + 1) + 2 := by
          have h1' : m + 1 < 2 ^ (Nat.log 2 (m + 1) + 1) := Nat.lt_pow_succ_log_self (by decide) (m + 1)
          have h2' : 2 ^ v < 2 ^ (Nat.log 2 (m + 1) + 2) := by
            rw [pow_succ, mul_comm] at *
            omega
          exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 h2'
        have hv_eq : v = Nat.log 2 (m + 1) + 1 := by omega
        have hnotpow : 2 ^ Nat.log 2 (m + 1) < m + 1 := by
          have hle := Nat.pow_log_le_self 2 (by omega : m + 1 ≠ 0)
          have hne : 2 ^ Nat.log 2 (m + 1) ≠ m + 1 := by
            intro heq
            have : 2 ^ v = 2 * (m + 1) := by rw [hv_eq, pow_succ, mul_comm, heq]
            omega
          omega
        subst hv_eq
        exact h4 (m + 1) h7 hnotpow A hA hv

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R3.H2 := by
  intro h1 h2 h3 h4 n N hn hlo hlt _hdiv A hA _h0 _hgen hv
  have hodd_all : ∀ k M : ℕ, M % 2 = 1 → ∀ B : Finset (ZMod M), B.card = k → IsValidMod B →
      2 ^ k ≤ M + 1 := by
    intro k M hodd B hB hBv
    by_cases hk : k ≤ 6
    · exact odd_le_six h1 k M hk hodd B hB hBv
    · exact h2 k M (by omega) hodd B hB hBv
  have hbal_all : ∀ k M : ℕ, 0 < M → M % 2 = 0 → ∀ B : Finset (ZMod M), B.card = k → IsValidMod B →
      Set.InjOn (fun x : ZMod M => 2 * x) (B : Set (ZMod M)) →
      2 ≤ (B.filter fun a => a.val % 2 = 0).card →
      2 ≤ (B.filter fun a => a.val % 2 = 1).card → 2 ^ k ≤ M := by
    intro k M hM hpar B hB hBv hinj hb0 hb1
    by_cases hk : k ≤ 6
    · exact balanced_le_six h1 k M hk hM hpar B hB hBv hinj hb0 hb1
    · exact h3 k M (by omega) hM hpar B hB hBv hinj hb0 hb1
  have hN : 0 < N := lt_of_lt_of_le (by positivity : 0 < 2 ^ (n - 1)) hlo
  obtain ⟨v, ⟨k, hk⟩, hle⟩ := descent hodd_all hbal_all N hN n A hA hv
  have hlt' : N < 2 ^ n - 2 ^ Nat.log 2 n := hlt
  have hNlt : N < 2 ^ n := lt_trans hlt (minModulus_lt_two_pow n)
  have hlog_le : 2 ^ Nat.log 2 n ≤ 2 ^ n :=
    Nat.pow_le_pow_right (by decide) (le_of_lt (Nat.log_lt_self 2 (by omega)))
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, mul_zero] at hk; omega
    · exact h0
  have hvpos : 0 < 2 ^ v := by positivity
  have hvn : v < n := by
    by_contra hcon
    have h2v : 2 ^ n ≤ 2 ^ v := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 2 ^ v ≤ 2 ^ v * k := Nat.le_mul_of_pos_right _ hkpos
    omega
  have hpow : 2 ^ n = 2 ^ v * 2 ^ (n - v) := by
    rw [← pow_add]; congr 1; omega
  have ha : 2 ^ (n - v) ≤ k + 1 := by
    have : 2 ^ v * 2 ^ (n - v) ≤ 2 ^ v * (k + 1) := by
      rw [← hpow, mul_add, mul_one, ← hk]; exact hle
    exact Nat.le_of_mul_le_mul_left this hvpos
  have hb : k < 2 ^ (n - v) := by
    have : 2 ^ v * k < 2 ^ v * 2 ^ (n - v) := by rw [← hpow, ← hk]; exact hNlt
    exact Nat.lt_of_mul_lt_mul_left this
  have hNeq : N = 2 ^ n - 2 ^ v := by
    have : 2 ^ v * (k + 1) = 2 ^ n := by rw [hpow]; congr 1; omega
    rw [mul_add, mul_one, ← hk] at this; omega
  have hlog : Nat.log 2 n < v := by
    have h2' : 2 ^ Nat.log 2 n < 2 ^ v := by omega
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 h2'
  have hnv : n < 2 ^ v := Nat.lt_pow_of_log_lt (by norm_num) hlog
  subst hNeq
  exact cap_all h1 hbal_all h4 n v hvn hnv A hA hv

end OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R3_H2_R1
