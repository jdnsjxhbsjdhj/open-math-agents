import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R3_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Arxiv_2607_08366_min_modulus_R2_H2_R3_H2_R1_H1

open Finset Arxiv.«2607.08366»
open scoped Pointwise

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

private lemma diff_inj_of_inj2 {N : ℕ} {A B : Finset (ZMod N)} (hBA : B ⊆ A) (hv : IsValidMod A)
    (hinj : Set.InjOn (fun x : ZMod N => 2 * x) (B : Set (ZMod N)))
    {a b c d : ZMod N} (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B) (hd : d ∈ B)
    (hab : a ≠ b) (heq : a - b = c - d) : a = c ∧ b = d := by
  have hsum : a + d = c + b := by linear_combination heq
  by_cases hcb : c = b
  · subst hcb
    by_cases had : a = d
    · subst had
      have h2 : 2 * a = 2 * c := by linear_combination hsum
      exact absurd (hinj ha hc h2) hab
    · rcases sidon_of_valid hv (hBA hc) (hBA hc) (hBA ha) (hBA hd) had hsum.symm with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact absurd h1.symm hab
      · exact absurd h1.symm (by intro h; subst h; exact hab (by linear_combination hsum))
  · rcases sidon_of_valid hv (hBA ha) (hBA hd) (hBA hc) (hBA hb) hcb hsum with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact ⟨h1, h2.symm⟩
    · exact absurd h1 hab

private lemma bonferroni_ordered {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (f : α → β) :
    2 * S.card ≤ 2 * (S.image f).card +
      ((S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ f p.1 = f p.2)).card := by
  classical
  let C := (S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ f p.1 = f p.2)
  have hS : S.card = ∑ v ∈ S.image f, (S.filter (fun x => f x = v)).card := by
    rw [Finset.card_eq_sum_card_image f S]
  have hC : C.card = ∑ v ∈ S.image f,
      ((S.filter (fun x => f x = v)).card * ((S.filter (fun x => f x = v)).card - 1)) := by
    have hbi : C = (S.image f).biUnion (fun v =>
        ((S.filter (fun x => f x = v)) ×ˢ (S.filter (fun x => f x = v))).filter
          (fun p => p.1 ≠ p.2)) := by
      ext ⟨x, y⟩
      simp only [C, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨⟨hx, hy⟩, hne, hxy⟩
        exact ⟨f x, ⟨x, hx, rfl⟩, ⟨⟨hx, rfl⟩, ⟨hy, hxy.symm⟩⟩, hne⟩
      · rintro ⟨v, _, ⟨⟨hx, hfx⟩, ⟨hy, hfy⟩⟩, hne⟩
        exact ⟨⟨hx, hy⟩, hne, hfx.trans hfy.symm⟩
    have hdisj : Set.PairwiseDisjoint (S.image f : Set β) (fun v =>
        ((S.filter (fun x => f x = v)) ×ˢ (S.filter (fun x => f x = v))).filter
          (fun p => p.1 ≠ p.2)) := by
      intro v₁ _ v₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ⟨x, y⟩ h1 h2
      simp only [Finset.mem_filter, Finset.mem_product] at h1 h2
      exact hne (h1.1.1.2.symm.trans h2.1.1.2)
    rw [hbi, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun v _ => ?_
    let F := S.filter (fun x => f x = v)
    change ((F ×ˢ F).filter (fun p => p.1 ≠ p.2)).card = F.card * (F.card - 1)
    have htot := Finset.card_filter_add_card_filter_not (s := F ×ˢ F) (fun p : α × α => p.1 ≠ p.2)
    have hdiag : ((F ×ˢ F).filter (fun p : α × α => ¬ p.1 ≠ p.2)).card = F.card := by
      have heq : (F ×ˢ F).filter (fun p : α × α => ¬ p.1 ≠ p.2) = F.image (fun x => (x, x)) := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_product, not_not, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hx, _⟩, rfl⟩; exact ⟨x, hx, rfl, rfl⟩
        · rintro ⟨z, hz, rfl, rfl⟩; exact ⟨⟨hz, hz⟩, rfl⟩
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
    rw [Finset.card_product, hdiag] at htot
    cases hc : F.card with
    | zero => rw [hc] at htot; omega
    | succ k => rw [hc, Nat.mul_succ] at htot; simp only [Nat.add_sub_cancel]; omega
  have hterm : ∀ v ∈ S.image f,
      2 * (S.filter (fun x => f x = v)).card ≤
        2 + (S.filter (fun x => f x = v)).card * ((S.filter (fun x => f x = v)).card - 1) := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
    have hpos : 1 ≤ (S.filter (fun y => f y = f x)).card :=
      Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨hx, rfl⟩⟩
    set r := (S.filter (fun y => f y = f x)).card
    rcases Nat.eq_or_lt_of_le hpos with hr | hr
    · rw [← hr]
    · have : 2 * (r - 1) ≤ r * (r - 1) := Nat.mul_le_mul_right (r - 1) hr
      omega
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum, ← hS, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    mul_comm _ 2, ← hC] at hsum
  exact hsum

private lemma card_offdiag {α : Type*} [DecidableEq α] (S : Finset α) :
    ((S ×ˢ S).filter (fun p => p.1 ≠ p.2)).card = S.card * (S.card - 1) := by
  classical
  have htot := Finset.card_filter_add_card_filter_not (s := S ×ˢ S) (fun p : α × α => p.1 ≠ p.2)
  have hdiag : ((S ×ˢ S).filter (fun p : α × α => ¬ p.1 ≠ p.2)).card = S.card := by
    have heq : (S ×ˢ S).filter (fun p : α × α => ¬ p.1 ≠ p.2) = S.image (fun x => (x, x)) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, not_not, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hx, _⟩, rfl⟩; exact ⟨x, hx, rfl, rfl⟩
      · rintro ⟨z, hz, rfl, rfl⟩; exact ⟨⟨hz, hz⟩, rfl⟩
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
  rw [Finset.card_product, hdiag] at htot
  cases hc : S.card with
  | zero => rw [hc] at htot; omega
  | succ k => rw [hc, Nat.mul_succ] at htot; simp only [Nat.add_sub_cancel]; omega

private lemma part2 (N : ℕ) (hN : 0 < N) (_heven : N % 2 = 0) (A A₀ : Finset (ZMod N))
    (hv : IsValidMod A) (hinj : Set.InjOn (fun x : ZMod N => 2 * x) (A : Set (ZMod N)))
    (_hsub : A₀ ⊆ A) :
    A₀.card * (A.card + 1) ≤
      (A₀ + A.image (fun x : ZMod N => 2 * x)).card + A₀.card * A₀.card := by
  classical
  let S := A₀ ×ˢ A
  let f : ZMod N × ZMod N → ZMod N := fun p => p.1 + 2 * p.2
  have himg : S.image f = A₀ + A.image (fun x : ZMod N => 2 * x) := by
    ext x
    simp only [S, f, Finset.mem_image, Finset.mem_product, Finset.mem_add]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      exact ⟨a, ha, 2 * b, ⟨b, hb, rfl⟩, rfl⟩
    · rintro ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩
  let C := (S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ f p.1 = f p.2)
  let D := (A₀ ×ˢ A₀).filter (fun p => p.1 ≠ p.2)
  let proj : (ZMod N × ZMod N) × (ZMod N × ZMod N) → ZMod N × ZMod N := fun p => (p.1.1, p.2.1)
  have hmaps : ∀ p ∈ C, proj p ∈ D := by
    intro ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ hp
    simp only [C, S, f, Finset.mem_filter, Finset.mem_product] at hp
    simp only [D, proj, Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨hp.1.1.1, hp.1.2.1⟩, ?_⟩
    intro haeq
    have h2 : 2 * b₁ = 2 * b₂ := by linear_combination hp.2.2 - haeq
    have hbeq : b₁ = b₂ := hinj hp.1.1.2 hp.1.2.2 h2
    exact hp.2.1 (Prod.ext haeq hbeq)
  have hfiber : ∀ d ∈ D, (C.filter (fun p => proj p = d)).card ≤ 2 := by
    intro ⟨a₁, a₂⟩ hd
    simp only [D, Finset.mem_filter, Finset.mem_product] at hd
    let F := C.filter (fun p => proj p = (a₁, a₂))
    let g : ((ZMod N × ZMod N) × (ZMod N × ZMod N)) → ZMod N := fun p => p.2.2 - p.1.2
    have hginj : Set.InjOn g (F : Set _) := by
      intro ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ hp1 ⟨⟨x₁', y₁'⟩, ⟨x₂', y₂'⟩⟩ hp2 hgeq
      simp only [Finset.mem_coe, F, C, S, f, proj, Finset.mem_filter, Finset.mem_product, Prod.mk.injEq] at hp1 hp2
      obtain ⟨rfl, rfl⟩ := hp1.2
      obtain ⟨rfl, rfl⟩ := hp2.2
      have hne : y₂ ≠ y₁ := by
        intro h; apply hd.2; linear_combination hp1.1.2.2 + 2 * h
      have hpair := diff_inj_of_inj2 Finset.Subset.rfl hv hinj
        hp1.1.1.2.2 hp1.1.1.1.2 hp2.1.1.2.2 hp2.1.1.1.2 hne hgeq
      exact Prod.ext (Prod.ext rfl hpair.2) (Prod.ext rfl hpair.1)
    have hcard_img : (F.image g).card ≤ 2 := by
      by_cases hne : (F.image g).Nonempty
      · obtain ⟨d₀, hd₀⟩ := hne
        obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.1 hd₀
        have hsub2 : F.image g ⊆ {g p₀, g p₀ + ((N / 2 : ℕ) : ZMod N)} := by
          intro d hd'
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hd'
          simp only [F, C, S, f, proj, Finset.mem_filter, Finset.mem_product, Prod.mk.injEq] at hp hp₀
          have h2eq : 2 * (g p - g p₀) = 0 := by
            dsimp only [g]
            have h1 := hp.1.2.2
            have h2 := hp₀.1.2.2
            rw [hp.2.1, hp.2.2] at h1
            rw [hp₀.2.1, hp₀.2.2] at h2
            linear_combination h2 - h1
          by_cases h0 : g p - g p₀ = 0
          · simp [sub_eq_zero.1 h0]
          · obtain ⟨_, hval⟩ := two_mul_eq_zero_imp hN h2eq h0
            simp [show g p = g p₀ + ((N / 2 : ℕ) : ZMod N) by linear_combination hval]
        exact (Finset.card_le_card hsub2).trans Finset.card_le_two
      · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp
    rwa [Finset.card_image_of_injOn hginj] at hcard_img
  have hCcard : C.card ≤ 2 * D.card := by
    have h1 := Finset.card_eq_sum_card_fiberwise hmaps
    rw [h1]
    calc ∑ d ∈ D, (C.filter (fun p => proj p = d)).card
        ≤ ∑ _d ∈ D, 2 := Finset.sum_le_sum hfiber
      _ = 2 * D.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hbonf := bonferroni_ordered S f
  change 2 * S.card ≤ 2 * (S.image f).card + C.card at hbonf
  rw [himg, Finset.card_product] at hbonf
  have hDcard : D.card = A₀.card * (A₀.card - 1) := card_offdiag A₀
  rw [hDcard] at hCcard
  have hmul : A₀.card * A₀.card = A₀.card * (A₀.card - 1) + A₀.card := by
    cases hc : A₀.card with
    | zero => simp
    | succ k => simp [Nat.mul_succ]
  have hmul2 : A₀.card * (A.card + 1) = A₀.card * A.card + A₀.card := by ring
  omega

private lemma part1 (N : ℕ) (hN : 0 < N) (A : Finset (ZMod N)) (hv : IsValidMod A) :
    Nat.choose A.card 3 + Nat.choose (A.card + 1) 2 ≤
      (A + A + A).card +
        (if Set.InjOn (fun x : ZMod N => 2 * x) (A : Set (ZMod N)) then 0 else 2) := by
  classical
  let S3 := (A.powersetCard 3).image (fun Q => ∑ x ∈ Q, x)
  let T := A + A.image (fun x : ZMod N => 2 * x)
  have hS3sub : S3 ⊆ A + A + A := by
    intro x hx
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_powersetCard] at hQ
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hQ.2
    have hsum : ∑ y ∈ ({a, b, c} : Finset (ZMod N)), y = a + b + c := by
      simp [Finset.sum_insert, hab, hac, hbc, add_assoc]
    rw [hsum]
    exact Finset.mem_add.2 ⟨a + b, Finset.mem_add.2 ⟨a, hQ.1 (by simp), b, hQ.1 (by simp), rfl⟩,
      c, hQ.1 (by simp), rfl⟩
  have hTsub : T ⊆ A + A + A := by
    intro x hx
    obtain ⟨a, ha, y, hy, rfl⟩ := Finset.mem_add.1 hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
    have heq : a + 2 * b = (a + b) + b := by ring
    rw [heq]
    exact Finset.mem_add.2 ⟨a + b, Finset.mem_add.2 ⟨a, ha, b, hb, rfl⟩, b, hb, rfl⟩
  have hdj : Disjoint S3 T := by
    rw [Finset.disjoint_left]
    intro x hxS hxT
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hxS
    obtain ⟨a, ha, y, hy, heq⟩ := Finset.mem_add.1 hxT
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
    rw [Finset.mem_powersetCard] at hQ
    have hmeq := multiset_eq_of_valid hv {a, b, b}
      (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> assumption) Q hQ.1
      (by simp [hQ.2]) (by simp; linear_combination heq)
    have hcnt : ({a, b, b} : Multiset (ZMod N)).count b = Q.val.count b := by rw [hmeq]
    have h1 : 2 ≤ ({a, b, b} : Multiset (ZMod N)).count b := by
      simp [Multiset.count_cons]
    have h2 : Q.val.count b ≤ 1 := Multiset.nodup_iff_count_le_one.1 Q.nodup b
    omega
  have hS3card : S3.card = Nat.choose A.card 3 := by
    rw [Finset.card_image_of_injOn (subset_sum_inj hv 3), Finset.card_powersetCard]
  have htot : S3.card + T.card ≤ (A + A + A).card := by
    rw [← Finset.card_union_of_disjoint hdj]
    exact Finset.card_le_card (Finset.union_subset hS3sub hTsub)
  have hch2 : 2 * Nat.choose (A.card + 1) 2 = A.card * (A.card + 1) := by
    rw [Nat.choose_two_right]
    simp only [Nat.add_sub_cancel]
    have hev : Even (A.card * (A.card + 1)) := Nat.even_mul_succ_self A.card
    rw [mul_comm (A.card + 1) A.card]
    exact Nat.mul_div_cancel' (even_iff_two_dvd.1 hev)
  by_cases hinj : Set.InjOn (fun x : ZMod N => 2 * x) (A : Set (ZMod N))
  · rw [if_pos hinj, add_zero]
    let S := A ×ˢ A
    let f : ZMod N × ZMod N → ZMod N := fun p => p.1 + 2 * p.2
    have himg : S.image f = T := by
      ext x
      simp only [S, f, T, Finset.mem_image, Finset.mem_product, Finset.mem_add]
      constructor
      · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩; exact ⟨a, ha, 2 * b, ⟨b, hb, rfl⟩, rfl⟩
      · rintro ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩; exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩
    let C := (S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ f p.1 = f p.2)
    let D := (A ×ˢ A).filter (fun p => p.1 ≠ p.2)
    let proj : (ZMod N × ZMod N) × (ZMod N × ZMod N) → ZMod N × ZMod N := fun p => (p.1.2, p.2.2)
    have hmaps : ∀ p ∈ C, proj p ∈ D := by
      intro ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ hp
      simp only [C, S, f, Finset.mem_filter, Finset.mem_product] at hp
      simp only [D, proj, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨hp.1.1.2, hp.1.2.2⟩, ?_⟩
      intro hbeq
      have haeq : a₁ = a₂ := by linear_combination hp.2.2 - 2 * hbeq
      exact hp.2.1 (Prod.ext haeq hbeq)
    have hpinj : Set.InjOn proj (C : Set _) := by
      intro ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ hp1 ⟨⟨a₁', b₁'⟩, ⟨a₂', b₂'⟩⟩ hp2 hpeq
      simp only [proj, Prod.mk.injEq] at hpeq
      obtain ⟨rfl, rfl⟩ := hpeq
      simp only [Finset.mem_coe, C, S, f, Finset.mem_filter, Finset.mem_product] at hp1 hp2
      have hne : a₁ ≠ a₂ := by
        intro haeq
        have h2 : 2 * b₁ = 2 * b₂ := by linear_combination hp1.2.2 - haeq
        exact hp1.2.1 (Prod.ext haeq (hinj hp1.1.1.2 hp1.1.2.2 h2))
      have heq_diff : a₁ - a₂ = a₁' - a₂' := by linear_combination hp1.2.2 - hp2.2.2
      have hpair := diff_inj_of_inj2 Finset.Subset.rfl hv hinj
        hp1.1.1.1 hp1.1.2.1 hp2.1.1.1 hp2.1.2.1 hne heq_diff
      exact Prod.ext (Prod.ext hpair.1 rfl) (Prod.ext hpair.2 rfl)
    have hCcard : C.card ≤ D.card := by
      rw [← Finset.card_image_of_injOn hpinj]
      exact Finset.card_le_card (Finset.image_subset_iff.2 hmaps)
    have hbonf := bonferroni_ordered S f
    change 2 * S.card ≤ 2 * (S.image f).card + C.card at hbonf
    rw [himg, Finset.card_product] at hbonf
    have hDcard : D.card = A.card * (A.card - 1) := card_offdiag A
    rw [hDcard] at hCcard
    have hmul : 2 * (A.card * A.card) = A.card * (A.card + 1) + A.card * (A.card - 1) := by
      cases hc : A.card with
      | zero => simp
      | succ k => simp [Nat.mul_succ, Nat.succ_mul]; ring
    omega
  · rw [if_neg hinj]
    have hnot := hinj
    simp only [Set.InjOn, not_forall] at hnot
    obtain ⟨a₀, ha₀, b₀, hb₀, heq₀, hne₀⟩ := hnot
    have hdiff₀ : 2 * (a₀ - b₀) = 0 := by linear_combination heq₀
    obtain ⟨hpar, hval₀⟩ := two_mul_eq_zero_imp hN hdiff₀ (sub_ne_zero.2 hne₀)
    let M : ZMod N := ((N / 2 : ℕ) : ZMod N)
    have h2M : 2 * M = 0 := by
      have : a₀ - b₀ = M := hval₀
      rw [← this]; exact hdiff₀
    have hMne : M ≠ 0 := by
      dsimp only [M]; rw [← hval₀]; exact sub_ne_zero.2 hne₀
    let B := A.erase b₀
    have hBsub : B ⊆ A := Finset.erase_subset _ _
    have hBcard : B.card = A.card - 1 := Finset.card_erase_of_mem hb₀
    have hApos : 1 ≤ A.card := Finset.card_pos.2 ⟨b₀, hb₀⟩
    have hinjB : Set.InjOn (fun x : ZMod N => 2 * x) (B : Set (ZMod N)) := by
      intro x hx y hy hxy
      by_contra hne
      have hxA : x ∈ A := Finset.mem_of_mem_erase hx
      have hyA : y ∈ A := Finset.mem_of_mem_erase hy
      have hxb₀ : x ≠ b₀ := Finset.ne_of_mem_erase hx
      have hyb₀ : y ≠ b₀ := Finset.ne_of_mem_erase hy
      obtain ⟨_, hval⟩ := two_mul_eq_zero_imp hN (by linear_combination hxy) (sub_ne_zero.2 hne)
      have hsum : x + b₀ = a₀ + y := by
        have : x - y = a₀ - b₀ := hval.trans hval₀.symm
        linear_combination this
      by_cases hay : a₀ = y
      · subst hay; exact hxb₀ (by linear_combination hsum + heq₀)
      · rcases sidon_of_valid hv hxA hb₀ ha₀ hyA hay hsum with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hyb₀ h2.symm
        · exact hne h1
    let S := A ×ˢ B
    let f : ZMod N × ZMod N → ZMod N := fun p => p.1 + 2 * p.2
    have himg : S.image f ⊆ T := by
      intro x hx
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.1 hx
      rw [Finset.mem_product] at hab
      exact Finset.mem_add.2 ⟨a, hab.1, 2 * b, Finset.mem_image.2 ⟨b, hBsub hab.2, rfl⟩, rfl⟩
    let C := (S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ f p.1 = f p.2)
    let D := (B ×ˢ B).filter (fun p => p.1 ≠ p.2)
    let proj : (ZMod N × ZMod N) × (ZMod N × ZMod N) → ZMod N × ZMod N := fun p => (p.1.2, p.2.2)
    have hmaps : ∀ p ∈ C, proj p ∈ D := by
      intro ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ hp
      simp only [C, S, f, Finset.mem_filter, Finset.mem_product] at hp
      simp only [D, proj, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨hp.1.1.2, hp.1.2.2⟩, ?_⟩
      intro hbeq
      have haeq : a₁ = a₂ := by linear_combination hp.2.2 - 2 * hbeq
      exact hp.2.1 (Prod.ext haeq hbeq)
    let Dbad := D.filter (fun d => 2 * (d.2 - d.1) = M)
    have hDbad_card : Dbad.card ≤ 2 := by
      by_cases hne : Dbad.Nonempty
      · obtain ⟨⟨u₀, v₀⟩, h0⟩ := hne
        have hsub2 : Dbad ⊆ {(u₀, v₀), (v₀, u₀)} := by
          intro ⟨u, v⟩ huv
          simp only [Dbad, D, Finset.mem_filter, Finset.mem_product] at h0 huv
          have h2eq : 2 * ((v - u) - (v₀ - u₀)) = 0 := by
            linear_combination huv.2 - h0.2
          by_cases hzero : (v - u) - (v₀ - u₀) = 0
          · have heq : v - u = v₀ - u₀ := sub_eq_zero.1 hzero
            have hpair := diff_inj_of_inj2 hBsub hv hinjB huv.1.1.2 huv.1.1.1 h0.1.1.2 h0.1.1.1
              (Ne.symm huv.1.2) heq
            simp [hpair.1, hpair.2]
          · obtain ⟨_, hval⟩ := two_mul_eq_zero_imp hN h2eq hzero
            have hval' : (v - u) - (v₀ - u₀) = M := hval
            have heq : v - u = u₀ - v₀ := by
              have hM2 : M = 2 * (v₀ - u₀) := h0.2.symm
              linear_combination hval' - hM2 + h2M
            have hpair := diff_inj_of_inj2 hBsub hv hinjB huv.1.1.2 huv.1.1.1 h0.1.1.1 h0.1.1.2
              (Ne.symm huv.1.2) heq
            simp [hpair.1, hpair.2]
        exact (Finset.card_le_card hsub2).trans Finset.card_le_two
      · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp
    have hfiber_good : ∀ d ∈ D, d ∉ Dbad → (C.filter (fun p => proj p = d)).card ≤ 1 := by
      intro ⟨b₁, b₂⟩ hd hnotbad
      refine Finset.card_le_one.2 ?_
      intro ⟨⟨a₁, y₁⟩, ⟨a₂, y₂⟩⟩ hp1 ⟨⟨a₁', y₁'⟩, ⟨a₂', y₂'⟩⟩ hp2
      simp only [C, S, f, proj, Finset.mem_filter, Finset.mem_product, Prod.mk.injEq] at hp1 hp2
      obtain ⟨hy1, hy2⟩ := hp1.2
      obtain ⟨hy1', hy2'⟩ := hp2.2
      rw [hy1, hy2] at hp1
      rw [hy1', hy2'] at hp2
      simp only [Dbad, D, Finset.mem_filter, Finset.mem_product, not_and] at hd hnotbad
      have hne_a : a₁ ≠ a₂ := by
        intro haeq
        have h2 : 2 * b₁ = 2 * b₂ := by linear_combination hp1.1.2.2 - haeq
        exact hd.2 (hinjB hd.1.1 hd.1.2 h2)
      have hsum : a₁ + a₂' = a₁' + a₂ := by linear_combination hp1.1.2.2 - hp2.1.2.2
      by_cases hca : a₁' = a₂
      · subst hca
        by_cases haa : a₁ = a₂'
        · subst haa
          exfalso
          have h2a : 2 * (a₁ - a₁') = 0 := by linear_combination hsum
          obtain ⟨_, hval⟩ := two_mul_eq_zero_imp hN h2a (sub_ne_zero.2 hne_a)
          have hval' : a₁ - a₁' = M := hval
          have : 2 * (b₂ - b₁) = M := by linear_combination -hp1.1.2.2 + hval'
          exact hnotbad ⟨hd.1, hd.2⟩ this
        · exfalso
          rcases sidon_of_valid hv hp1.1.1.2.1 hp1.1.1.2.1 hp1.1.1.1.1 hp2.1.1.2.1 haa
              hsum.symm with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hne_a h1.symm
          · exact hne_a h2.symm
      · rcases sidon_of_valid hv hp1.1.1.1.1 hp2.1.1.2.1 hp2.1.1.1.1 hp1.1.1.2.1 hca hsum with
            ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact Prod.ext (Prod.ext h1 (hy1.trans hy1'.symm)) (Prod.ext h2.symm (hy2.trans hy2'.symm))
        · exact absurd h1 hne_a
    have hfiber_bad : ∀ d ∈ D, (C.filter (fun p => proj p = d)).card ≤ 2 := by
      intro ⟨b₁, b₂⟩ hd
      let F := C.filter (fun p => proj p = (b₁, b₂))
      change F.card ≤ 2
      by_cases hne : F.Nonempty
      · obtain ⟨p₀, hp₀⟩ := hne
        obtain ⟨⟨a₁, y₁⟩, ⟨a₂, y₂⟩⟩ := p₀
        have hsub2 : F ⊆ {((a₁, b₁), (a₂, b₂)), ((a₂, b₁), (a₁, b₂))} := by
          intro ⟨⟨a₁', y₁'⟩, ⟨a₂', y₂'⟩⟩ hp
          simp only [F, C, S, f, proj, Finset.mem_filter, Finset.mem_product, Prod.mk.injEq] at hp hp₀
          obtain ⟨hy1, hy2⟩ := hp₀.2
          obtain ⟨hy1', hy2'⟩ := hp.2
          rw [hy1, hy2] at hp₀
          rw [hy1', hy2'] at hp
          simp only [D, Finset.mem_filter, Finset.mem_product] at hd
          have hne_a : a₁ ≠ a₂ := by
            intro haeq
            have h2 : 2 * b₁ = 2 * b₂ := by linear_combination hp₀.1.2.2 - haeq
            exact hd.2 (hinjB hd.1.1 hd.1.2 h2)
          have hsum : a₁ + a₂' = a₁' + a₂ := by linear_combination hp₀.1.2.2 - hp.1.2.2
          by_cases hca : a₁' = a₂
          · subst hca
            by_cases haa : a₁ = a₂'
            · subst haa; simp [hy1', hy2']
            · exfalso
              rcases sidon_of_valid hv hp₀.1.1.2.1 hp₀.1.1.2.1 hp₀.1.1.1.1 hp.1.1.2.1 haa
                  hsum.symm with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hne_a h1.symm
              · exact hne_a h2.symm
          · rcases sidon_of_valid hv hp₀.1.1.1.1 hp.1.1.2.1 hp.1.1.1.1 hp₀.1.1.2.1 hca hsum with
                ⟨h1, h2⟩ | ⟨h1, _⟩
            · simp [h1, h2, hy1', hy2']
            · exact absurd h1 hne_a
        exact (Finset.card_le_card hsub2).trans Finset.card_le_two
      · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp
    have hCcard : C.card ≤ D.card + Dbad.card := by
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      have hterm : ∀ d ∈ D, (C.filter (fun p => proj p = d)).card ≤
          1 + (if d ∈ Dbad then 1 else 0) := by
        intro d hd
        by_cases hdb : d ∈ Dbad
        · rw [if_pos hdb]; exact hfiber_bad d hd
        · rw [if_neg hdb, add_zero]; exact hfiber_good d hd hdb
      calc ∑ d ∈ D, (C.filter (fun p => proj p = d)).card
          ≤ ∑ d ∈ D, (1 + (if d ∈ Dbad then 1 else 0)) := Finset.sum_le_sum hterm
        _ = D.card + Dbad.card := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
              ← Finset.sum_filter, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.2 (Finset.filter_subset _ _), Finset.sum_const,
              smul_eq_mul, mul_one]
    have hbonf := bonferroni_ordered S f
    change 2 * S.card ≤ 2 * (S.image f).card + C.card at hbonf
    have hTge : (S.image f).card ≤ T.card := Finset.card_le_card himg
    rw [Finset.card_product, hBcard] at hbonf
    have hDcard : D.card = (A.card - 1) * (A.card - 1 - 1) := by
      rw [card_offdiag B, hBcard]
    have hmul : 2 * (A.card * (A.card - 1)) + 4 =
        A.card * (A.card + 1) + ((A.card - 1) * (A.card - 1 - 1) + 2) := by
      cases hc : A.card with
      | zero => omega
      | succ k =>
        cases k with
        | zero => simp
        | succ m =>
          simp only [Nat.add_sub_cancel]
          ring
    omega


end OMA.P_Arxiv_2607_08366_min_modulus_R2_H2_R3_H2_R1_H1

theorem OMA.solution : OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R3_H2_R1.H1 :=
  ⟨OMA.P_Arxiv_2607_08366_min_modulus_R2_H2_R3_H2_R1_H1.part1,
   OMA.P_Arxiv_2607_08366_min_modulus_R2_H2_R3_H2_R1_H1.part2⟩
