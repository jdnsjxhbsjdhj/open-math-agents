import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3_H1_R1_H2_R1
import Mathlib

-- Proof of Erdos1191.erdos_1191.parts.i.R2.H1.R3.H1.R1.H2.R1.H1
-- Credit: @tharunekam

/-!
# Lower density of gap labels in intrinsic power bands

The finite population estimate uses the shifted-window argument of O'Bryant
(arXiv:2606.28651) and the W96 endpoint-energy proof. The Sidon difference
and interval bounds adapt Connor Anderson's canonical R3.H2.R1 (PR 18715);
that dyadic count also credits Ronandt (PR 772). The endpoint code and the
weighted mean come from the parent reduction.

Group actual Sidon marks into equal-width intervals. The pairs cut out
short, distinct gap labels. Summing this count over separated size windows
and using the population-energy estimate forces a positive fraction of
these labels into each fixed power band. Passing from geometric cutoffs to
arbitrary cutoffs gives the asserted lower natural density.
-/

namespace W96RegularEndpoint

namespace CanonicalInput

open Finset

open scoped Classical

lemma sidon_diff_inj {A : Set ℕ} (hA : IsSidon A)
    {a₁ b₁ a₂ b₂ : ℕ} (ha₁ : a₁ ∈ A) (hb₁ : b₁ ∈ A) (ha₂ : a₂ ∈ A) (hb₂ : b₂ ∈ A)
    (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) (heq : b₁ - a₁ = b₂ - a₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hsum : b₁ + a₂ = b₂ + a₁ := by omega
  rcases hA b₁ hb₁ b₂ hb₂ a₂ ha₂ a₁ ha₁ hsum with ⟨hb, ha⟩ | ⟨hba, _⟩
  · exact ⟨ha.symm, hb⟩
  · omega

lemma sidonCount_mul_pred_le {A : Set ℕ} (hA : IsSidon A) (n : ℕ) :
    ((Finset.Icc 1 n).filter (· ∈ A)).card * (((Finset.Icc 1 n).filter (· ∈ A)).card - 1) ≤ 2 * n := by
  let S : Finset ℕ := (Finset.Icc 1 n).filter (· ∈ A)
  let P : Finset (ℕ × ℕ) := (S ×ˢ S).filter (fun p => p.1 < p.2)
  have hP_le : P.card ≤ n := by
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.2 - p.1) (P : Set (ℕ × ℕ)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_coe, P, Finset.mem_filter, Finset.mem_product, S] at hp₁ hp₂
      have ⟨h1, h2⟩ := sidon_diff_inj hA hp₁.1.1.2 hp₁.1.2.2 hp₂.1.1.2 hp₂.1.2.2 hp₁.2 hp₂.2 heq
      exact Prod.ext h1 h2
    have hmaps : Set.MapsTo (fun p : ℕ × ℕ => p.2 - p.1) (P : Set (ℕ × ℕ))
        (Finset.Icc 1 n : Set ℕ) := by
      intro p hp
      simp only [Finset.mem_coe, P, Finset.mem_filter, Finset.mem_product, S,
        Finset.mem_Icc] at hp ⊢
      omega
    have hle := Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => p.2 - p.1) hmaps hinj
    simpa using hle
  have h2P : 2 * P.card = S.card * (S.card - 1) := by
    let Q : Finset (ℕ × ℕ) := (S ×ˢ S).filter (fun p => p.2 < p.1)
    have hdisj : Disjoint P Q := by
      rw [Finset.disjoint_filter]
      intro p _ h1 h2
      omega
    have hunion : P ∪ Q = S.offDiag := by
      ext ⟨a, b⟩
      simp only [P, Q, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
      constructor
      · rintro (⟨⟨ha, hb⟩, hlt⟩ | ⟨⟨ha, hb⟩, hlt⟩)
        · exact ⟨ha, hb, ne_of_lt hlt⟩
        · exact ⟨ha, hb, ne_of_gt hlt⟩
      · rintro ⟨ha, hb, hne⟩
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact Or.inl ⟨⟨ha, hb⟩, hlt⟩
        · exact Or.inr ⟨⟨ha, hb⟩, hlt⟩
    have hPQ : P.card = Q.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [P, Q, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
      · intro p₁ _ p₂ _ h
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro q hq
        simp only [P, Q, Finset.mem_filter, Finset.mem_product] at hq ⊢
        exact ⟨(q.2, q.1), ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩, rfl⟩
    have hoff : S.offDiag.card = S.card * S.card - S.card := Finset.offDiag_card S
    have hcard : P.card + Q.card = S.offDiag.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hmul : S.card * (S.card - 1) = S.card * S.card - S.card := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    omega
  change S.card * (S.card - 1) ≤ 2 * n
  omega

lemma annulus_population_reserve (E D : Finset ℕ) (u L r : ℕ)
    (hr : 0 < r) (hI : ∀ a ∈ E, u ≤ a ∧ a < u+L)
    (hS : IsSidon (E : Set ℕ))
    (hD : ∀ a ∈ E, ∀ b ∈ E, a < b → b-a < r → b-a ∈ D) :
    (r * E.card)^2 ≤ (L+r-1) * (r * E.card + 2 * ∑ d ∈ D, (r-d)) := by
  let Z := Ico u (u+(L+r-1))
  let W (z : ℕ) := E.filter (fun a => a ≤ z ∧ z < a+r)
  have hcount : (∑ z ∈ Z, (W z).card) = r * E.card := by
    have cell (a : ℕ) (ha : a ∈ E) : Z.filter (fun z => a ≤ z ∧ z < a+r) = Ico a (a+r) := by
      ext z
      have := hI a ha
      simp only [Z, mem_filter, mem_Ico]
      omega
    simp_rw [W, card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    calc
      _ = ∑ _a ∈ E, r := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [← Finset.sum_filter, ← card_eq_sum_ones, cell a ha]
        simp
      _ = _ := by simp [Nat.mul_comm]
  let P (z : ℕ) := (W z ×ˢ W z).filter (fun p => p.1 < p.2)
  let T := Z.sigma P
  let U := D.sigma (fun d => range (r-d))
  let label (x : Σ _ : ℕ, ℕ × ℕ) : Σ _ : ℕ, ℕ := ⟨x.2.2-x.2.1, x.1-x.2.2⟩
  have hpair : T.card ≤ U.card := by
    apply card_le_card_of_injOn label
    · rintro ⟨z,a,b⟩ hx
      simp only [T, mem_coe, mem_sigma, P, W, mem_filter, mem_product] at hx
      obtain ⟨_, ⟨⟨ha,haz,hza⟩,⟨hb,hbz,_⟩⟩,hab⟩ := hx
      exact mem_sigma.mpr ⟨hD a ha b hb hab (by omega), mem_range.mpr (by change z-b < r-(b-a); omega)⟩
    · rintro ⟨z,a,b⟩ hx ⟨w,c,e⟩ hy heq
      simp only [T, mem_coe, mem_sigma, P, W, mem_filter, mem_product] at hx hy
      obtain ⟨_, ⟨⟨ha,haz,_⟩,⟨hb,hbz,_⟩⟩,hab⟩ := hx
      obtain ⟨_, ⟨⟨hc,hcw,_⟩,⟨he,hew,_⟩⟩,hce⟩ := hy
      have hd : b-a = e-c := congrArg Sigma.fst heq
      have hs : z-b = w-e := congrArg (fun x : Σ _ : ℕ, ℕ => x.2) heq
      have hadd : b+c = e+a := by omega
      rcases hS b hb e he c hc a ha hadd with ⟨rfl,rfl⟩ | ⟨h,_⟩
      · have : z=w := by omega
        subst w
        rfl
      · omega
  have hc : (∑ z ∈ Z, (W z).card.choose 2) ≤ ∑ d ∈ D, (r-d) := by
    simpa [T,U,P,card_sigma,card_product_filter_lt] using hpair
  have nsq (n : ℕ) : n^2 = n + 2 * n.choose 2 := by
    cases n with
    | zero => decide
    | succ k =>
      have h := Nat.choose_succ_right_eq (k+1) 1
      simp only [Nat.choose_one_right, Nat.add_one_sub_one] at h
      nlinarith
  have hsq : (∑ z ∈ Z, (W z).card ^ 2) ≤ r * E.card + 2 * ∑ d ∈ D, (r-d) := by
    simp_rw [nsq]
    rw [sum_add_distrib, ← mul_sum, hcount]
    omega
  have hcs := sum_mul_sq_le_sq_mul_sq Z (fun _ => (1 : ℕ)) (fun z => (W z).card)
  simp only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one, hcount] at hcs
  have hZ : Z.card = L+r-1 := by simp [Z]
  rw [hZ] at hcs
  exact hcs.trans (Nat.mul_le_mul_left _ hsq)

end CanonicalInput

namespace W96PeakBudget

open Finset

open scoped Classical

theorem gap_families_budget {ι : Type*} (I : Finset ι) (D : ι → Finset ℕ) (h : ℕ)
    (pos : ∀ i ∈ I, ∀ d ∈ D i, 0 < d)
    (unique : ∀ i ∈ I, ∀ j ∈ I, ∀ d ∈ D i, d ∈ D j → i = j) :
    (∑ i ∈ I, ∑ d ∈ D i, (h-d)) ≤ h.choose 2 := by
  classical
  let U := I.sigma (fun i => (D i).sigma (fun d => range (h-d)))
  let V := ((range h) ×ˢ (range h)).filter (fun p => p.1 < p.2)
  let encode (x : Σ _ : ι, Σ _ : ℕ, ℕ) : ℕ × ℕ := (x.2.2, x.2.2 + x.2.1)
  have cap : U.card ≤ V.card := by
    apply card_le_card_of_injOn encode
    · rintro ⟨i,d,z⟩ hx
      simp only [U, mem_coe, mem_sigma, mem_range] at hx
      obtain ⟨hi,hd,hz⟩ := hx
      have hp := pos i hi d hd
      simp only [V, encode, mem_coe, mem_filter, mem_product, mem_range]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨i,d,z⟩ hx ⟨j,e,t⟩ hy eqn
      simp only [U, mem_coe, mem_sigma, mem_range] at hx hy
      change (z,z+d) = (t,t+e) at eqn
      obtain ⟨rfl,he⟩ := Prod.mk.inj eqn
      have : d = e := by omega
      subst e
      obtain rfl := unique i hx.1 j hy.1 d hx.2.1 hy.2.1
      rfl
  simpa [U, V, card_sigma, card_product_filter_lt] using cap

theorem progression_population_budget {ι : Type*} (I : Finset ι) (A : Set ℕ)
    (sid : IsSidon A) (E : ι → Finset ℕ) (base u width weight : ι → ℕ)
    (q h C : ℕ) (hq : 0 < q) (hh : 0 < h)
    (inside : ∀ i ∈ I, ∀ x ∈ E i, u i ≤ x ∧ x < u i + width i)
    (marks : ∀ i ∈ I, ∀ x ∈ E i, base i + q*x ∈ A)
    (apart : ∀ i ∈ I, ∀ j ∈ I, ∀ x ∈ E i, ∀ y ∈ E j,
      base i + q*x = base j + q*y → i = j)
    (weights : ∀ i ∈ I, weight i * (width i + h - 1) ≤ C) :
    (∑ i ∈ I, weight i * (h * (E i).card)^2) ≤
      C * (h * (∑ i ∈ I, (E i).card) + 2 * h.choose 2) := by
  classical
  let D (i : ι) := (Ico 1 h).filter
    (fun d => ∃ x ∈ E i, ∃ y ∈ E i, x < y ∧ y-x = d)
  have gap (i : ι) {d : ℕ} (hd : d ∈ D i) :
      ∃ x ∈ E i, ∃ y ∈ E i, x < y ∧ y-x = d := (mem_filter.mp hd).2
  have pos : ∀ i ∈ I, ∀ d ∈ D i, 0 < d := by
    intro i _ d hd
    exact (mem_Ico.mp (mem_filter.mp hd).1).1
  have unique : ∀ i ∈ I, ∀ j ∈ I, ∀ d ∈ D i, d ∈ D j → i = j := by
    intro i hi j hj d hdi hdj
    obtain ⟨a,ha,b,hb,hab,hd⟩ := gap i hdi
    obtain ⟨x,hx,y,hy,hxy,he⟩ := gap j hdj
    have same : b + x = y + a := by omega
    have mulsame := congrArg (q * ·) same
    simp only [Nat.mul_add] at mulsame
    have pairs : (base i + q*b) + (base j + q*x) =
        (base j + q*y) + (base i + q*a) := by omega
    rcases sid _ (marks i hi b hb) _ (marks j hj y hy)
        _ (marks j hj x hx) _ (marks i hi a ha) pairs with hpair | hpair
    · exact apart i hi j hj b hb y hy hpair.1
    · have larger := Nat.mul_lt_mul_of_pos_left hab hq
      have impossible := hpair.1
      omega
  have localSid (i : ι) (hi : i ∈ I) : IsSidon (E i : Set ℕ) := by
    intro a ha b hb c hc d hd eqn
    have scaled := congrArg (q * ·) eqn
    simp only [Nat.mul_add] at scaled
    have eqn' : (base i + q*a) + (base i + q*c) =
        (base i + q*b) + (base i + q*d) := by omega
    have inj {x y : ℕ} (eq : base i + q*x = base i + q*y) : x = y :=
      Nat.eq_of_mul_eq_mul_left hq (by omega)
    rcases sid _ (marks i hi a ha) _ (marks i hi b hb)
        _ (marks i hi c hc) _ (marks i hi d hd) eqn' with hpair | hpair
    · exact Or.inl ⟨inj hpair.1, inj hpair.2⟩
    · exact Or.inr ⟨inj hpair.1, inj hpair.2⟩
  let reserve (i : ι) := ∑ d ∈ D i, (h-d)
  have fit (i : ι) (hi : i ∈ I) : weight i * (h * (E i).card)^2 ≤
      C * (h * (E i).card + 2 * reserve i) := by
    have pop := CanonicalInput.annulus_population_reserve (E i) (D i)
      (u i) (width i) h hh (inside i hi) (localSid i hi) (by
        intro a ha b hb hab small
        exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, small⟩,a,ha,b,hb,hab,rfl⟩)
    calc
      _ ≤ weight i * ((width i + h - 1) *
          (h * (E i).card + 2 * reserve i)) := Nat.mul_le_mul_left _ pop
      _ = (weight i * (width i + h - 1)) *
          (h * (E i).card + 2 * reserve i) := (Nat.mul_assoc ..).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (weights i hi)
  have tot : (∑ i ∈ I, reserve i) ≤ h.choose 2 := gap_families_budget I D h pos unique
  calc
    _ ≤ ∑ i ∈ I, C * (h * (E i).card + 2 * reserve i) := sum_le_sum fit
    _ = C * (h * (∑ i ∈ I, (E i).card) + 2 * ∑ i ∈ I, reserve i) := by
      rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ tot) _)

theorem cutoff_population_budget (S : Finset ℕ) (sid : IsSidon (S : Set ℕ))
    (I : Finset ℕ) (cut weight : ℕ → ℕ) (inc : StrictMono cut)
    (h C : ℕ) (hh : 0 < h)
    (weights : ∀ i ∈ I, weight i * (cut (i+1)-cut i + h-1) ≤ C) :
    let count := fun x => (S.filter (· ≤ x)).card
    (∑ i ∈ I, weight i * (h * (count (cut (i+1)) - count (cut i)))^2) ≤
      C * (h * (∑ i ∈ I, (count (cut (i+1)) - count (cut i))) + 2 * h.choose 2) := by
  classical
  let E (i : ℕ) := S.filter (fun x => cut i < x ∧ x ≤ cut (i+1))
  have diff (i : ℕ) : (E i).card =
      (S.filter (· ≤ cut (i+1))).card - (S.filter (· ≤ cut i)).card := by
    have sub : S.filter (· ≤ cut i) ⊆ S.filter (· ≤ cut (i+1)) := by
      intro x hx
      obtain ⟨hx, hle⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hx, hle.trans (inc (Nat.lt_succ_self i)).le⟩
    have sets : E i = (S.filter (· ≤ cut (i+1))) \ (S.filter (· ≤ cut i)) := by
      ext x
      by_cases hx : x ∈ S <;> simp [E, hx, and_comm]
    rw [sets, card_sdiff_of_subset sub]
  have inside (i : ℕ) (_ : i ∈ I) (x : ℕ) (hx : x ∈ E i) :
      cut i+1 ≤ x ∧ x < (cut i+1)+(cut (i+1)-cut i) := by
    obtain ⟨_, low, high⟩ := mem_filter.mp hx
    omega
  have marks (i : ℕ) (_ : i ∈ I) (x : ℕ) (hx : x ∈ E i) : 0+1*x ∈ (S : Set ℕ) := by
    simpa using (mem_filter.mp hx).1
  have apart (i : ℕ) (_ : i ∈ I) (j : ℕ) (_ : j ∈ I)
      (x : ℕ) (hx : x ∈ E i) (y : ℕ) (hy : y ∈ E j)
      (eqn : 0+1*x=0+1*y) : i=j := by
    obtain ⟨_, xlow, xhigh⟩ := mem_filter.mp hx
    obtain ⟨_, ylow, yhigh⟩ := mem_filter.mp hy
    have xy : x=y := by simpa using eqn
    rcases lt_trichotomy i j with hij | hij | hij
    · have := inc.monotone (show i+1 ≤ j by omega)
      omega
    · exact hij
    · have := inc.monotone (show j+1 ≤ i by omega)
      omega
  have result := progression_population_budget I (S : Set ℕ) sid E (fun _ => 0)
    (fun i => cut i+1) (fun i => cut (i+1)-cut i) weight 1 h C
    (by decide) hh inside marks apart weights
  simpa only [diff] using result

end W96PeakBudget

namespace W96PeakHardy

open Finset

def mass (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => 4 * mass f k + f (k+1)^2

theorem mass_eq_sum (f : ℕ → ℕ) (k : ℕ) :
    mass f k = ∑ i ∈ range k, 4^(k-(i+1)) * f (i+1)^2 := by
  induction k with
  | zero => simp [mass]
  | succ k ih =>
    rw [mass, ih, mul_sum, sum_range_succ]
    simp only [Nat.sub_self, pow_zero, one_mul]
    apply congrArg (· + f (k+1)^2)
    apply sum_congr rfl
    intro i hi
    have e : (k+1)-(i+1) = (k-(i+1))+1 := by
      have := mem_range.mp hi
      omega
    rw [e, pow_succ]
    ring

end W96PeakHardy

namespace W96PeakQuad

open Finset W96PeakBudget W96PeakHardy

def count (S : Finset ℕ) (x : ℕ) : ℕ := (S.filter (· ≤ x)).card

theorem count_mono (S : Finset ℕ) : Monotone (count S) := by
  intro x y hxy
  apply card_le_card
  intro z hz
  obtain ⟨hz,hle⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hz,hle.trans hxy⟩

theorem count_zero {S : Finset ℕ} (pos : 0 ∉ S) : count S 0=0 := by
  unfold count
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro a ha hle
  have : a=0 := by omega
  exact pos (this ▸ ha)

theorem count_sq {S : Finset ℕ} (sid : IsSidon (S : Set ℕ)) (pos : 0 ∉ S)
    {x : ℕ} (hx : 0<x) : count S x ^ 2 ≤ 4*x := by
  classical
  have eqn (dec : DecidablePred (fun a : ℕ => a ∈ (S : Set ℕ))) :
      (@Finset.filter ℕ (fun a => a ∈ (S : Set ℕ)) dec (Icc 1 x)).card = count S x := by
    unfold count
    apply congrArg Finset.card
    ext a
    simp only [mem_filter, mem_Icc, mem_coe]
    constructor
    · rintro ⟨⟨_,hi⟩,ha⟩
      exact ⟨ha,hi⟩
    · rintro ⟨ha,hi⟩
      have ne : a ≠ 0 := fun e => pos (e ▸ ha)
      exact ⟨⟨by omega,hi⟩,ha⟩
  have bound := CanonicalInput.sidonCount_mul_pred_le sid x
  simp only [eqn] at bound
  rcases lt_or_ge (count S x) 2 with h | h
  · calc
      count S x ^ 2 ≤ (1:ℕ)^2 := Nat.pow_le_pow_left (by omega) 2
      _ = 1 := rfl
      _ ≤ 4*x := by omega
  · have small : count S x ≤ 2 * (count S x-1) := by omega
    have twice := Nat.mul_le_mul_left (count S x) small
    nlinarith only [bound,twice]

def quadCut (H : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => H*4^k

theorem quadCut_strictMono {H : ℕ} (hH : 0<H) : StrictMono (quadCut H) := by
  apply strictMono_nat_of_lt_succ
  intro k
  cases k with
  | zero => simpa [quadCut] using hH
  | succ k =>
    simp only [quadCut, pow_succ]
    have : 0 < H*4^k := by positivity
    nlinarith only [this]

def increment (S : Finset ℕ) (H k : ℕ) := count S (H*4^k) - count S (H*4^(k-1))

private theorem step_mono (S : Finset ℕ) (H k : ℕ) : count S (H*4^k) ≤ count S (H*4^(k+1)) := by
  apply count_mono
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by decide)
  omega

theorem increments_sum (S : Finset ℕ) (H K : ℕ) :
    (∑ i ∈ range K, increment S H (i+1)) + count S H = count S (H*4^K) := by
  induction K with
  | zero => simp
  | succ k ih =>
    have last : increment S H (k+1) = count S (H*4^(k+1)) - count S (H*4^k) := by
      simp only [increment, Nat.add_one_sub_one]
    rw [sum_range_succ,last]
    have he := step_mono S H k
    omega

private theorem pair_bound (h : ℕ) : 2*h.choose 2 ≤ h^2 := by
  cases h with
  | zero => decide
  | succ k =>
    have he := Nat.choose_succ_right_eq (k+1) 1
    simp only [Nat.choose_one_right, Nat.add_one_sub_one] at he
    nlinarith [Nat.zero_le k]

theorem capacity {S : Finset ℕ} (sid : IsSidon (S : Set ℕ)) (pos : 0 ∉ S)
    {H h : ℕ} (hH : 0<H) (hh : 0<h) (K : ℕ) :
    h^2 * (4^K * (count S H)^2 + mass (increment S H) K) ≤
      (4^K*(H+h)) * (h * count S (H*4^K) + h^2) := by
  let cut := quadCut H
  let w (i : ℕ) := 4^(K-i)
  have bound (i : ℕ) (hi : i ∈ range (K+1)) :
      w i*(cut (i+1)-cut i + h-1) ≤ (4^K)*(H+h) := by
    have max : i≤K := by have := mem_range.mp hi; omega
    have hw : w i ≤ 4^K := Nat.pow_le_pow_right (by decide) (Nat.sub_le K i)
    have prod : w i * 4^i = 4^K := by
      change (4:ℕ)^(K-i) * 4^i = 4^K
      rw [←pow_add,Nat.sub_add_cancel max]
    have width : cut (i+1)-cut i + h-1 ≤ H*4^i+h := by
      change H*4^i-quadCut H i + h-1 ≤ _
      omega
    calc
      _ ≤ w i*(H*4^i+h) := Nat.mul_le_mul_left _ width
      _ = H*(w i*4^i)+w i*h := by ring
      _ ≤ H*4^K+4^K*h := by rw [prod]; gcongr
      _ = _ := by ring
  let g (i : ℕ) := count S (cut (i+1)) - count S (cut i)
  have g0 : g 0 = count S H := by simp [g,cut,quadCut,count_zero pos]
  have gs (i : ℕ) : g (i+1) = increment S H (i+1) := by
    simp [g,increment,cut,quadCut]
  have total : (∑ i ∈ range (K+1), g i) = count S (H*4^K) := by
    rw [sum_range_succ',g0]
    simpa only [gs] using increments_sum S H K
  have energy : (∑ i ∈ range (K+1), w i*(h*g i)^2) =
      h^2*(4^K*(count S H)^2+mass (increment S H) K) := by
    rw [sum_range_succ',g0,mass_eq_sum, Nat.mul_add, mul_sum]
    simp only [w, Nat.sub_zero, gs, mul_pow]
    rw [add_comm]
    congr 1
    · ring
    · apply sum_congr rfl
      intro i hi
      ring
  have raw := cutoff_population_budget S sid (range (K+1)) cut w
    (quadCut_strictMono hH) h (4^K*(H+h)) hh bound
  change (∑ i ∈ range (K+1), w i*(h*g i)^2) ≤
    (4^K*(H+h))*(h*(∑ i ∈ range (K+1), g i)+2*h.choose 2) at raw
  rw [energy,total] at raw
  exact raw.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (pair_bound h) _))

end W96PeakQuad

namespace W96PeakEndpointCounts

open Finset

open scoped Classical

noncomputable section

def weight (N x : ℕ) : ℕ := Nat.sqrt (N/(x+1))

end

end W96PeakEndpointCounts

namespace W96PeakEndpointCounts

open Finset

end W96PeakEndpointCounts

namespace W96PeakEndpointUpper

open Finset W96PeakQuad W96PeakHardy W96PeakEndpointCounts

private theorem two_sq (i : ℕ) : ((2:ℕ)^i)^2=4^i := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]; rfl

def shell (S : Finset ℕ) (i : ℕ) := count S (4^(i+1))-count S (4^i)

def band (S : Finset ℕ) (a k : ℕ) :=
  ∑ i ∈ range k, 2^(k-(i+1))*shell S (a+i)

theorem band_add (S : Finset ℕ) (a n k : ℕ) :
    band S a (n+k)=2^k*band S a n+band S (a+n) k := by
  unfold band
  rw [sum_range_add,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro i hi
    have lt := mem_range.mp hi
    rw [show n+k-(i+1)=k+(n-(i+1)) by omega,pow_add]
    ring
  · apply sum_congr rfl
    intro i _
    rw [show n+k-(n+i+1)=k-(i+1) by omega,add_assoc]

theorem band_square {S : Finset ℕ} (sid : IsSidon (S : Set ℕ)) (pos : 0∉S) (n : ℕ) :
    (band S n n)^2 ≤ 6*n*(4^n)^2 := by
  let H : ℕ := 4^n
  have hH : 0<H := by dsimp [H]; positivity
  have p := count_sq sid pos (Nat.mul_pos hH hH)
  have bound : count S (H*H) ≤ 2*H := by
    by_contra! high
    have hl := Nat.pow_le_pow_left (show 2*H+1 ≤ count S (H*H) by omega) 2
    nlinarith only [p,hl,Nat.zero_le H]
  have cap := capacity sid pos hH hH n
  change H^2*(H*(count S H)^2+mass (increment S H) n) ≤
    H*(H+H)*(H*count S (H*H)+H^2) at cap
  have hs : mass (increment S H) n ≤ 6*H^2 := by
    refine Nat.le_of_mul_le_mul_left (c:=H^2) ?_ (by positivity)
    have up := Nat.mul_le_mul_left (2*H^3) bound
    nlinarith only [cap,up,Nat.zero_le (H^3*(count S H)^2)]
  have diff (i : ℕ) : shell S (n+i)=increment S H (i+1) := by
    simp only [shell,increment,H,Nat.add_one_sub_one]
    rw [show n+i+1=n+(i+1) by omega, pow_add (4 : ℕ) n (i+1), pow_add (4 : ℕ) n i]
  let f (i : ℕ) := 2^(n-(i+1))*shell S (n+i)
  have cs := sum_mul_sq_le_sq_mul_sq (range n) (fun _ => (1:ℕ)) f
  have eq : (∑ i ∈ range n, f i^2)=mass (increment S H) n := by
    rw [mass_eq_sum]
    exact sum_congr rfl (fun i _ => by simp only [f,mul_pow,two_sq,diff])
  have c : (band S n n)^2 ≤ n*mass (increment S H) n := by
    change (∑ i ∈ range n, f i)^2 ≤ _
    simpa only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,Nat.cast_id,mul_one,eq] using cs
  exact c.trans (by simpa only [H, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using Nat.mul_le_mul_left n hs)

private theorem split_square (a b : ℕ) : 3*(a+b)^2≤4*a^2+12*b^2 := by
  zify
  nlinarith only [sq_nonneg ((a:ℤ)-3*b)]

private theorem powers_band {S : Finset ℕ} (sid : IsSidon (S:Set ℕ)) (pos : 0∉S) (e : ℕ) :
    let n:=2^e; (band S 0 n)^2 ≤ 64*n*4^n := by
  induction e with
  | zero =>
    have bound := count_sq sid pos (by decide : 0<4)
    have low : shell S 0≤count S 4 := by simp [shell]
    have sq := Nat.pow_le_pow_left low 2
    simp only [pow_zero,pow_one]
    simp only [band,sum_range_one,Nat.sub_self,pow_zero,one_mul,zero_add]
    omega
  | succ e ih =>
    let n : ℕ := 2^e
    change (band S 0 n)^2≤64*n*4^n at ih
    change (band S 0 (2^(e+1)))^2≤64*(2^(e+1))*4^(2^(e+1))
    rw [show 2^(e+1)=n+n by simp [n,pow_succ]; omega,
      band_add,zero_add,pow_add]
    have split := split_square (2^n*band S 0 n) (band S n n)
    rw [mul_pow,two_sq] at split
    have early := Nat.mul_le_mul_left (4^n) ih
    have late := band_square sid pos n
    nlinarith only [split,early,late]

theorem prefix_band_square {S : Finset ℕ} (sid : IsSidon (S:Set ℕ)) (pos : 0∉S) (n : ℕ) :
    (band S 0 n)^2≤128*n*4^n := by
  by_cases hz : n=0
  · simp [hz,band]
  let e := Nat.log 2 n
  have first : 2^e≤n := Nat.pow_log_le_self 2 hz
  have last : n≤2^(e+1) := (Nat.lt_pow_succ_log_self (by decide : 1<2) n).le
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le last
  have upper : n+k≤2*n := by
    rw [←hk,pow_succ]; omega
  have big := powers_band sid pos (e+1)
  change (band S 0 (2^(e+1)))^2≤64*(2^(e+1))*4^(2^(e+1)) at big
  rw [hk,pow_add] at big
  have incl : 2^k*band S 0 n ≤ band S 0 (n+k) := by rw [band_add]; omega
  have scaled := Nat.pow_le_pow_left incl 2
  rw [mul_pow,two_sq] at scaled
  refine Nat.le_of_mul_le_mul_left (c:=4^k) ?_ (by positivity)
  have rhs := Nat.mul_le_mul_right (64*4^n*4^k) upper
  nlinarith only [big,scaled,rhs]

private theorem shell_weight {j k a : ℕ} (hj : j≤k) (ha : 4^j≤a+1) :
    weight (4^k) a ≤ 2^(k-j) := by
  have eq : (4:ℕ)^k=4^j*4^(k-j) := by rw [←pow_add,show j+(k-j)=k by omega]
  have q : 4^k/(a+1)≤4^(k-j) := Nat.div_le_of_le_mul
    (eq.le.trans (Nat.mul_le_mul_right _ ha))
  unfold weight
  rw [←two_sq (k-j)] at q
  exact (Nat.sqrt_le_sqrt q).trans (Nat.sqrt_eq' _).le

private theorem weight_sum_bound (S : Finset ℕ) (k : ℕ) :
    ∀ j≤k, (∑ x ∈ S.filter (·≤4^j), weight (4^k) x) ≤
      2^k*count S 1+2*2^(k-j)*band S 0 j := by
  intro j
  induction j with
  | zero =>
    intro _
    have h := sum_le_sum (s:=S.filter (·≤1)) (fun x _ =>
      shell_weight (k:=k) (j:=0) (a:=x) (by omega) (by simp))
    simpa only [Nat.sub_zero,pow_zero,band,sum_range_zero,mul_zero,add_zero,
      sum_const,nsmul_eq_mul,Nat.cast_id,count,zero_mul,mul_comm] using h
  | succ j ih =>
    intro hj
    let U := S.filter (·≤4^j)
    let V := S.filter (·≤4^(j+1))
    have uv : U⊆V := by
      intro x hx
      obtain ⟨hs,le⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hs,le.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
    have high (x : ℕ) (hx : x∈V \ U) : 4^j≤x+1 := by
      obtain ⟨hv,hu⟩ := mem_sdiff.mp hx
      have hS := (mem_filter.mp hv).1
      have ne : ¬x≤4^j := fun h => hu (mem_filter.mpr ⟨hS,h⟩)
      omega
    have hsum := sum_le_sum (s:=V \ U) (fun x hx =>
      shell_weight (k:=k) (show j≤k by omega) (high x hx))
    have card : (V \ U).card=shell S j := card_sdiff_of_subset uv
    have tail : (∑ x ∈ V \ U, weight (4^k) x) ≤ 2^(k-j)*shell S j := by
      simpa only [sum_const,nsmul_eq_mul,card,Nat.cast_id,mul_comm] using hsum
    have prev := ih (by omega)
    have joined := add_le_add tail prev
    change _+(∑ x ∈ U, weight (4^k) x)≤_ at joined
    rw [sum_sdiff uv] at joined
    have band_succ : band S 0 (j+1)=2*band S 0 j+shell S j := by
      rw [band_add]
      simp [band]
    have pw : (2:ℕ)^(k-j)=2*2^(k-(j+1)) := by
      rw [←pow_succ',show k-(j+1)+1=k-j by omega]
    rw [band_succ]
    rw [pw] at joined
    change (∑ x ∈ V, weight (4^k) x) ≤ _
    nlinarith only [joined]

theorem mark_weight_square {S : Finset ℕ} (sid : IsSidon (S:Set ℕ)) (n : ℕ) :
    (∑ x ∈ S.filter (·≤4^n), weight (4^n) x)^2 ≤ 1042*(n+1)*4^n := by
  classical
  let U := S.erase 0
  have us : IsSidon (U:Set ℕ) := by
    intro a ha b hb c hc d hd eq
    exact sid a (mem_erase.mp ha).2 b (mem_erase.mp hb).2 c (mem_erase.mp hc).2 d (mem_erase.mp hd).2 eq
  have pos : 0∉U := by simp [U]
  have base := count_sq us pos (by decide : 0<1)
  have c1 : count U 1≤2 := by nlinarith only [base]
  have early := weight_sum_bound U n n le_rfl
  simp only [Nat.sub_self,pow_zero,mul_one] at early
  have rangeSum : (∑ x ∈ S.filter (·≤4^n), weight (4^n) x) ≤
      (∑ x ∈ U.filter (·≤4^n), weight (4^n) x)+2^n := by
    have sub : S.filter (·≤4^n) ⊆ insert 0 (U.filter (·≤4^n)) := by
      intro x hx
      by_cases z : x=0
      · simp [z]
      · obtain ⟨hs,low⟩ := mem_filter.mp hx
        exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨z,hs⟩,low⟩)
    have zero : 0∉U.filter (·≤4^n) := by simp [U]
    have bound := sum_le_sum_of_subset_of_nonneg sub
      (f:=weight (4^n)) (by intros; positivity)
    rw [sum_insert zero] at bound
    have w0 := shell_weight (j:=0) (k:=n) (a:=0) (by omega) (by simp)
    simp only [Nat.sub_zero] at w0
    omega
  have b : (∑ x ∈ S.filter (·≤4^n), weight (4^n) x) ≤
      3*2^n+2*band U 0 n := by
    nlinarith only [rangeSum,early,Nat.mul_le_mul_left (2^n) c1]
  have square (a b : ℕ) : (a+b)^2≤2*a^2+2*b^2 := by
    zify
    nlinarith only [sq_nonneg ((a:ℤ)-b)]
  have sq := (Nat.pow_le_pow_left b 2).trans (square _ _)
  rw [mul_pow,mul_pow,two_sq] at sq
  have energy := prefix_band_square us pos n
  nlinarith only [sq,energy,Nat.zero_le ((4:ℕ)^n)]

end W96PeakEndpointUpper

end W96RegularEndpoint


namespace Erdos1191.EndpointTriangle

open Finset

def Mark (b : ℕ → ℕ) (x : ℕ) : Prop :=
  ∃ i, 0 < i ∧ 0 < b i ∧ (x = b i ∨ x = b i+i)

def Consistent (b : ℕ → ℕ) : Prop :=
  ∀ i j x y, 0 < i → 0 < j → 0 < b i → 0 < b j →
    (x = b i ∨ x = b i+i) → (y = b j ∨ y = b j+j) → x < y → b (y-x) = x

private theorem read_gap {b : ℕ → ℕ} (h : Consistent b) {x y : ℕ}
    (hx : Mark b x) (hy : Mark b y) (hlt : x < y) : b (y-x)=x := by
  obtain ⟨i, hi, hbi, he⟩ := hx
  obtain ⟨j, hj, hbj, hf⟩ := hy
  exact h i j x y hi hj hbi hbj he hf hlt

def triangle (E : Finset ℕ) (w : ℕ → ℕ) : ℕ :=
  ∑ x ∈ E, ∑ y ∈ E, if x < y then w x else 0

theorem double_triangle (E : Finset ℕ) (w : ℕ → ℕ) (mono : ∀ x ∈ E, ∀ y ∈ E, x ≤ y → w y ≤ w x) :
    E.card * (∑ x ∈ E, w x) ≤ (∑ x ∈ E, w x) + 2*triangle E w := by
  have point (x) (hx : x ∈ E) (y) (hy : y ∈ E) :
      w x ≤ (if x=y then w x else 0) + (if x<y then w x else 0) +
        (if y<x then w y else 0) := by
    rcases lt_trichotomy x y with lt|eq|gt
    · simp [lt,lt.ne,not_lt_of_ge lt.le]
    · simp [eq]
    · simpa [gt,gt.ne',not_lt_of_ge gt.le] using mono y hy x hx gt.le
  have both := sum_le_sum (s:=E) (fun x hx => sum_le_sum (s:=E) (fun y hy => point x hx y hy))
  have diag : (∑ x ∈ E, ∑ y ∈ E, if x=y then w x else 0) = ∑ x ∈ E, w x := by
    apply sum_congr rfl
    intro x hx
    simp [hx]
  have rev : (∑ x ∈ E, ∑ y ∈ E, if y<x then w y else 0)=triangle E w :=
    sum_comm
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id] at both
  rw [← mul_sum, diag, rev] at both
  unfold triangle at *
  omega

def value (b : ℕ → ℕ) (N : ℕ) := ∑ i ∈ Icc 1 N, Nat.sqrt (N / b i)

theorem triangle_le_gap_sum (b : ℕ → ℕ) (h : Consistent b) (E : Finset ℕ) (N : ℕ)
    (w : ℕ → ℕ) (marks : ∀ x ∈ E, Mark b x)
    (diam : ∀ x ∈ E, ∀ y ∈ E, y-x ≤ N) :
    triangle E w ≤ ∑ i ∈ Icc 1 N, w (b i) := by
  let P := (E ×ˢ E).filter (fun z => z.1 < z.2)
  let gap (z : ℕ × ℕ) := z.2-z.1
  have info (z) (hz : z ∈ P) : z.1∈E ∧ z.2∈E ∧ z.1<z.2 := by
    obtain ⟨hmem,hlt⟩ := mem_filter.mp hz
    exact ⟨(mem_product.mp hmem).1,(mem_product.mp hmem).2,hlt⟩
  have read (z) (hz : z ∈ P) : b (gap z)=z.1 :=
    read_gap h (marks _ (info z hz).1) (marks _ (info z hz).2.1) (info z hz).2.2
  have inj (x) (hx : x ∈ P) (y) (hy : y ∈ P) (he : gap x=gap y) : x=y := by
    have h₁ := read x hx
    have h₂ := read y hy
    have h₃ := (info x hx).2.2
    have h₄ := (info y hy).2.2
    rw [he,h₂] at h₁
    dsimp [gap] at he
    exact Prod.ext (by omega) (by omega)
  have sub : P.image gap ⊆ Icc 1 N := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    have hz₂ := (info z hz).2.2
    have hN := diam z.1 (info z hz).1 z.2 (info z hz).2.1
    exact mem_Icc.mpr (by dsimp [gap]; omega)
  have tri : triangle E w = ∑ z ∈ P, w z.1 := by
    rw [triangle, show P = (E ×ˢ E).filter (fun z => z.1<z.2) from rfl, sum_filter, sum_product]
  calc
    _ = ∑ z ∈ P, w (b (gap z)) := tri.trans (sum_congr rfl (fun z hz => by rw [read z hz]))
    _ = ∑ i ∈ P.image gap, w (b i) := (sum_image (f := fun d => w (b d)) inj).symm
    _ ≤ ∑ i ∈ Icc 1 N, w (b i) := sum_le_sum_of_subset_of_nonneg sub (by intros; exact Nat.zero_le _)

theorem triangle_le_value (b : ℕ → ℕ) (h : Consistent b) (E : Finset ℕ) (N : ℕ)
    (marks : ∀ x ∈ E, Mark b x ∧ x ≤ N) :
    triangle E (fun x => Nat.sqrt (N/x)) ≤ value b N :=
  triangle_le_gap_sum b h E N _ (fun x hx => (marks x hx).1)
    (fun x _ y hy => (Nat.sub_le y x).trans (marks y hy).2)

theorem interval_capacity (b : ℕ → ℕ) (h : Consistent b) (E : Finset ℕ) (L : ℕ)
    (marks : ∀ x ∈ E, Mark b x) (diam : ∀ x ∈ E, ∀ y ∈ E, y-x ≤ L) :
    E.card^2 ≤ E.card + 2*L := by
  have tri := triangle_le_gap_sum b h E L (fun _ => 1) marks diam
  have dbl := double_triangle E (fun _ => 1) (by intros; rfl)
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_one, Nat.card_Icc] at tri dbl
  rw [pow_two]
  omega

noncomputable def markPrefix (b : ℕ → ℕ) (N : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 N).filter (Mark b)

theorem in_prefix {b N x} : x ∈ markPrefix b N ↔ (1 ≤ x ∧ x ≤ N) ∧ Mark b x := by
  classical
  simp only [markPrefix,mem_filter,mem_Icc]

theorem value_rows (b : ℕ → ℕ) (h : Consistent b) (N : ℕ) :
    value b N = ∑ x ∈ markPrefix b N,
      ((markPrefix b (2*N)).filter (fun y => x<y ∧ y≤x+N)).card * Nat.sqrt (N/x) := by
  classical
  let w (x : ℕ) := Nat.sqrt (N/x)
  let E := markPrefix b N
  let G := markPrefix b (2*N)
  let P := (E ×ˢ G).filter (fun z => z.1 < z.2 ∧ z.2 ≤ z.1+N)
  let D := (Icc 1 N).filter (fun i => 0 < b i ∧ b i ≤ N)
  let q (i : ℕ) : ℕ × ℕ := (b i,b i+i)
  have pick : value b N = ∑ i ∈ D, w (b i) := by
    rw [value,show D = (Icc 1 N).filter (fun i => 0 < b i ∧ b i ≤ N) from rfl,sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases cond : 0 < b i ∧ b i ≤ N
    · simp [cond,w]
    · rw [if_neg cond]
      by_cases zero : b i = 0
      · simp [zero]
      · rw [Nat.div_eq_of_lt (by omega : N < b i), Nat.sqrt_zero]
  have inj (i) (_ : i∈D) (j) (_ : j∈D) (e : q i=q j) : i=j := by
    have e₁ := congrArg Prod.fst e
    have e₂ := congrArg Prod.snd e
    dsimp [q] at e₁ e₂
    omega
  have image_eq : D.image q = P := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      obtain ⟨horiz,hb,hbN⟩ := mem_filter.mp hi
      obtain ⟨ipos,iN⟩ := mem_Icc.mp horiz
      have a : Mark b (b i) := ⟨i,ipos,hb,Or.inl rfl⟩
      have c : Mark b (b i+i) := ⟨i,ipos,hb,Or.inr rfl⟩
      change (b i,b i+i) ∈ (E ×ˢ G).filter _
      apply mem_filter.mpr
      refine ⟨mem_product.mpr ⟨in_prefix.mpr ⟨⟨hb,hbN⟩,a⟩,in_prefix.mpr ⟨⟨by omega,by omega⟩,c⟩⟩,?_⟩
      change b i < b i+i ∧ b i+i ≤ b i+N
      omega
    · intro hz
      obtain ⟨hp,lt,hi⟩ := mem_filter.mp hz
      obtain ⟨hx,hy⟩ := mem_product.mp hp
      obtain ⟨⟨lo,xN⟩,xm⟩ := in_prefix.mp hx
      have read := read_gap h xm (in_prefix.mp hy).2 lt
      apply mem_image.mpr
      refine ⟨z.2-z.1,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩,?_⟩
      · rw [read]; exact ⟨lo,xN⟩
      · apply Prod.ext <;> dsimp [q] <;> omega
  calc
    value b N = ∑ i ∈ D, w (b i) := pick
    _ = ∑ p ∈ D.image q, w p.1 := (sum_image (f := fun p : ℕ × ℕ => w p.1) inj).symm
    _ = ∑ x ∈ E, (G.filter (fun y => x<y ∧ y≤x+N)).card*w x := by
      rw [image_eq, show P = (E ×ˢ G).filter (fun z => z.1 < z.2 ∧ z.2 ≤ z.1+N) from rfl, sum_filter,sum_product]
      apply sum_congr rfl
      intro x _
      rw [← sum_filter]
      simp

theorem sandwich (b : ℕ → ℕ) (h : Consistent b) (N : ℕ) :
    let E := markPrefix b N
    let W := ∑ x ∈ E, Nat.sqrt (N/x)
    E.card * W ≤ W + 2*value b N ∧ value b N ≤ (markPrefix b (2*N)).card*W := by
  classical
  intro E W
  let w (x : ℕ) := Nat.sqrt (N/x)
  change E.card * (∑ x ∈ E, w x) ≤ (∑ x ∈ E, w x) + 2*value b N ∧ _
  constructor
  · have mono (x) (hx : x ∈ E) (y) (_hy : y ∈ E) (hxy : x ≤ y) : w y ≤ w x := by
      apply Nat.sqrt_le_sqrt
      apply (Nat.le_div_iff_mul_le (in_prefix.mp hx).1.1).mpr
      exact (Nat.mul_le_mul_left (N/y) hxy).trans (Nat.div_mul_le_self N y)
    have lo := double_triangle E w mono
    have tri := triangle_le_value b h E N (fun x hx => ⟨(in_prefix.mp hx).2,(in_prefix.mp hx).1.2⟩)
    change triangle E w ≤ value b N at tri
    omega
  · rw [value_rows b h N]
    change (∑ x ∈ E, ((markPrefix b (2*N)).filter (fun y => x<y ∧ y≤x+N)).card*w x) ≤
      (markPrefix b (2*N)).card * (∑ x ∈ E, w x)
    rw [mul_sum]
    exact sum_le_sum (fun x _ => Nat.mul_le_mul_right _ (card_filter_le _ _))

end Erdos1191.EndpointTriangle


namespace Erdos1191.DyadicMass

open Finset

end Erdos1191.DyadicMass


namespace Erdos1191.EndpointScale

open Finset EndpointTriangle

noncomputable def count (b : ℕ → ℕ) (k : ℕ) := (markPrefix b (4^k)).card

end Erdos1191.EndpointScale


namespace Erdos1191.RemoteLabels

open Finset EndpointTriangle

theorem block_budget {ι : Type*} (b : ℕ → ℕ) (h : Consistent b) (I : Finset ι)
    (E : ι → Finset ℕ) (W : Finset ℕ) (G : ℕ)
    (marks : ∀ i ∈ I, ∀ x ∈ E i, Mark b x ∧ x∈W)
    (diam : ∀ i ∈ I, ∀ x ∈ E i, ∀ y ∈ E i, y-x≤G)
    (apart : ∀ i ∈ I, ∀ j ∈ I, ∀ x ∈ E i, x∈E j → i=j) :
    let D := (Icc 1 G).filter (fun d => b d∈W)
    let t := ∑ i ∈ I, (E i).card
    (∑ i ∈ I, (E i).card^2) ≤ t+2*D.card ∧ t^2 ≤ I.card*(t+2*D.card) := by
  classical
  intro D t
  let R (i : ι) := (Icc 1 G).filter (fun d => b d∈E i)
  have cell (i) (hi : i∈I) : (E i).card^2 ≤ (E i).card+2*(R i).card := by
    let w (x : ℕ) := if x∈E i then 1 else 0
    have bound := triangle_le_gap_sum b h (E i) G w (fun x hx => (marks i hi x hx).1) (diam i hi)
    have tri : triangle (E i) w = triangle (E i) (fun _ => 1) := by
      unfold triangle
      apply sum_congr rfl
      intro x hx
      simp [w,hx]
    have count : (∑ d ∈ Icc 1 G, w (b d))=(R i).card := by
      dsimp [w,R]
      rw [←sum_filter]; simp
    rw [tri,count] at bound
    have dbl := double_triangle (E i) (fun _ => 1) (by intros; rfl)
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_one] at dbl
    rw [pow_two]; omega
  have size : ∑ i ∈ I, (R i).card ≤ D.card := by
    have inj : (I.sigma R).card ≤ D.card := by
      apply card_le_card_of_injOn (fun z : Σ _ : ι, ℕ => z.2)
      · rintro ⟨i,d⟩ hz
        obtain ⟨hi,hd⟩ := mem_sigma.mp hz
        obtain ⟨range,location⟩ := mem_filter.mp hd
        exact mem_filter.mpr ⟨range,(marks i hi (b d) location).2⟩
      · rintro ⟨i,d⟩ hz ⟨j,e⟩ he eq
        change d=e at eq
        subst e
        obtain ⟨hi,hr⟩ := mem_sigma.mp hz
        obtain ⟨hj,hs⟩ := mem_sigma.mp he
        obtain rfl := apart i hi j hj (b d) (mem_filter.mp hr).2 (mem_filter.mp hs).2
        rfl
    simpa only [card_sigma] using inj
  have raw := sum_le_sum cell
  rw [sum_add_distrib,←mul_sum] at raw
  have cost : (∑ i ∈ I, (E i).card^2) ≤ t+2*D.card :=
    raw.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ size) t)
  have cs : t^2 ≤ I.card*(∑ i ∈ I, (E i).card^2) := by
    simpa [t] using sum_mul_sq_le_sq_mul_sq I (fun _ => (1 : ℕ)) (fun i => (E i).card)
  exact ⟨cost,cs.trans (Nat.mul_le_mul_left _ cost)⟩

end Erdos1191.RemoteLabels


namespace Erdos1191.CodeEnergy

open Finset EndpointTriangle EndpointScale

open W96RegularEndpoint.W96PeakEndpointCounts

open W96RegularEndpoint.W96PeakEndpointUpper

private theorem read {b : ℕ → ℕ} (h : Consistent b) {x y : ℕ}
    (hx : Mark b x) (hy : Mark b y) (xy : x<y) : b (y-x)=x := by
  obtain ⟨i,hi,bi,xi⟩ := hx
  obtain ⟨j,hj,bj,yj⟩ := hy
  exact h i j x y hi hj bi bj xi yj xy

theorem mark_energy (b : ℕ → ℕ) (h : Consistent b) (k : ℕ) :
    (∑ x ∈ markPrefix b (4^k), Nat.sqrt (4^k/x))^2 ≤ 1042*(k+1)*4^k := by
  classical
  let N := (4:ℕ)^k
  let E := markPrefix b N
  let S := E.image (fun x => x-1)
  have liftMark (x) (hx : x∈S) : Mark b (x+1) := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨⟨pos,_⟩,mark⟩ := in_prefix.mp hz
    rwa [Nat.sub_add_cancel pos]
  have gap (x y z t : ℕ) (hx : x∈S) (hy : y∈S) (hz : z∈S) (ht : t∈S)
      (xy : x<y) (zt : z<t) (g : y-x=t-z) : x=z ∧ y=t := by
    have left := read h (liftMark x hx) (liftMark y hy) (show x+1<y+1 by omega)
    have right := read h (liftMark z hz) (liftMark t ht) (show z+1<t+1 by omega)
    simp only [Nat.add_sub_add_right] at left right
    rw [g,right] at left
    omega
  have sid : IsSidon (S : Set ℕ) := by
    intro a ha v hv c hc d hd eq
    rcases lt_trichotomy a v with av|av|va
    · have dc : d<c := by omega
      have pair := gap a v d c ha hv hd hc av dc (by omega)
      exact Or.inr ⟨pair.1,pair.2.symm⟩
    · exact Or.inl ⟨av,by omega⟩
    · have cd : c<d := by omega
      have pair := gap v a c d hv ha hc hd va cd (by omega)
      exact Or.inr ⟨pair.2,pair.1.symm⟩
  have full : S.filter (·≤4^k) = S := by
    ext y
    apply mem_filter.trans
    constructor
    · exact And.left
    · intro hy
      obtain ⟨z,hz,eq⟩ := mem_image.mp hy
      have bound := (in_prefix.mp hz).1.2
      exact ⟨hy,by change z≤4^k at bound; omega⟩
  have w := mark_weight_square sid k
  rw [full] at w
  have sum_eq : (∑ x ∈ S, weight N x) = ∑ x ∈ E, Nat.sqrt (N/x) := by
    unfold S
    rw [sum_image]
    · apply sum_congr rfl
      intro x hx
      simp only [weight,Nat.sub_add_cancel (in_prefix.mp hx).1.1]
    · intro x hx y hy eq
      have xl := (in_prefix.mp hx).1.1
      have yl := (in_prefix.mp hy).1.1
      change x-1=y-1 at eq
      omega
  change (∑ x ∈ S, weight N x)^2 ≤ _ at w
  rwa [sum_eq] at w

theorem value_energy (b : ℕ → ℕ) (h : Consistent b) (k : ℕ) :
    (value b (4^k))^2 ≤ 1042*(k+1)*4^k*(count b (k+1))^2 := by
  let W := ∑ x ∈ markPrefix b (4^k), Nat.sqrt (4^k/x)
  have box := (sandwich b h (4^k)).2
  have cards : (markPrefix b (2*4^k)).card ≤ count b (k+1) := by
    apply card_le_card
    intro x hx
    obtain ⟨⟨pos,small⟩,xm⟩ := in_prefix.mp hx
    exact in_prefix.mpr ⟨⟨pos,by rw [pow_succ]; omega⟩,xm⟩
  have upper : value b (4^k) ≤ W*count b (k+1) :=
    box.trans (by rw [Nat.mul_comm W]; exact Nat.mul_le_mul_right W cards)
  have square := Nat.pow_le_pow_left upper 2
  rw [mul_pow] at square
  exact square.trans (Nat.mul_le_mul_right _ (mark_energy b h k))

theorem count_lower (b : ℕ → ℕ) (h : Consistent b) (k m : ℕ) (lo : 4^k≤ m*value b (4^k)) :
    4^k ≤ 1042*m^2*(k+1)*(count b (k+1))^2 := by
  have sq := Nat.pow_le_pow_left lo 2
  rw [mul_pow] at sq
  have bound := sq.trans (Nat.mul_le_mul_left _ (value_energy b h k))
  have raw : 4^k*4^k ≤ 4^k*(1042*m^2*(k+1)*(count b (k+1))^2) := by
    calc
      _ = ((4:ℕ)^k)^2 := by ring
      _ ≤ _ := bound
      _ = _ := by ring
  by_contra! bad
  exact (Nat.not_lt_of_ge raw) (Nat.mul_lt_mul_of_pos_left bad (Nat.pow_pos (by decide)))

theorem history_energy (profile increment : ℕ → ℚ) (zero : profile 0=0)
    (step : ∀ i, 2*profile (i+1)=profile i+2*increment (i+1)) (k : ℕ) :
    (∑ i ∈ range (k+1), (profile i)^2) + (profile k)^2 ≤
      4*∑ i ∈ range (k+1), (increment i)^2 := by
  induction k with
  | zero => simp [zero,sq_nonneg]
  | succ k ih =>
    rw [sum_range_succ,sum_range_succ (f:=fun i => (increment i)^2)]
    have recurrence := step k
    have eq : 4*(profile (k+1))^2=(profile k+2*increment (k+1))^2 := by
      calc _ = (2*profile (k+1))^2 := by ring
           _ = _ := by rw [recurrence]
    nlinarith only [ih,eq,sq_nonneg (profile k-2*increment (k+1))]

end Erdos1191.CodeEnergy


namespace Erdos1191.GapCells

open Finset EndpointTriangle RemoteLabels

theorem cells (b : ℕ → ℕ) (h : Consistent b) (E : Finset ℕ) (U G : ℕ) (pos : 0<G)
    (marked : ∀ x∈E, Mark b x ∧ x≤U) :
    E.card^2 ≤ (U/G+1)*(E.card+2*((Icc 1 G).filter (fun d => b d∈E)).card) := by
  classical
  let I := range (U/G+1)
  let C (i : ℕ) := E.filter (fun x => x/G=i)
  have lower (i) (_hi : i∈I) (x) (hx : x∈C i) : Mark b x ∧ x∈E := by
    obtain ⟨ex,_⟩ := mem_filter.mp hx
    exact ⟨(marked x ex).1,ex⟩
  have diam (i) (_hi : i∈I) (x) (hx : x∈C i) (y) (hy : y∈C i) : y-x≤G := by
    have same : y/G=x/G := (mem_filter.mp hy).2.trans (mem_filter.mp hx).2.symm
    have decompX := Nat.mod_add_div x G
    have decompY := Nat.mod_add_div y G
    rw [same] at decompY
    have small := Nat.mod_lt y pos
    omega
  have apart (i) (_hi : i∈I) (j) (_hj : j∈I) (x) (hx : x∈C i) (hy : x∈C j) : i=j :=
    (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2
  have bound := (block_budget b h I C E G lower diam apart).2
  have eq : E.card=∑ i∈I,(C i).card := by
    apply card_eq_sum_card_fiberwise
    intro x hx
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (marked x hx).2))
  rw [←eq] at bound
  simpa [I] using bound

theorem family_energy {ι : Type*} (b : ℕ → ℕ) (h : Consistent b) (G : ℕ) (pos : 0<G)
    (I : Finset ι) (E : ι → Finset ℕ) (U : ι → ℕ) (region : Finset ℕ)
    (cutoff : ∀ i∈I,G≤U i)
    (marked : ∀ i∈I, ∀ x∈E i, Mark b x ∧ x≤U i ∧ x∈region)
    (apart : ∀ i∈I, ∀ j∈I, ∀ x∈E i, x∈E j → i=j) :
    let D := (Icc 1 G).filter (fun d => b d∈region)
    (G:ℚ) * (∑ i∈I, ((E i).card:ℚ)^2/U i) ≤
      2*(∑ i∈I, ((E i).card:ℚ)) + 4*D.card := by
  classical
  intro D
  let R (i : ι) := (Icc 1 G).filter (fun d => b d∈E i)
  have single (i) (hi : i∈I) :
      (G:ℚ)*(((E i).card:ℚ)^2/U i) ≤ 2*((E i).card:ℚ)+4*(R i).card := by
    have core := cells b h (E i) (U i) G pos (fun x hx => ⟨(marked i hi x hx).1,(marked i hi x hx).2.1⟩)
    change (E i).card^2 ≤ (U i/G+1)*((E i).card+2*(R i).card) at core
    have size : G*(U i/G+1)≤2*U i := by
      have div := Nat.div_mul_le_self (U i) G
      rw [Nat.mul_comm] at div
      have lower := cutoff i hi
      rw [Nat.mul_add]; omega
    have work : G*(E i).card^2 ≤ U i*(2*(E i).card+4*(R i).card) := by
      calc _ ≤ G*((U i/G+1)*((E i).card+2*(R i).card)) := Nat.mul_le_mul_left G core
           _ = (G*(U i/G+1))*((E i).card+2*(R i).card) := by ring
           _ ≤ (2*U i)*((E i).card+2*(R i).card) := Nat.mul_le_mul_right _ size
           _ = _ := by ring
    have den : 0<(U i:ℚ) := by exact_mod_cast pos.trans_le (cutoff i hi)
    rw [←mul_div_assoc]
    apply (div_le_iff₀ den).mpr
    rw [mul_comm _ (U i:ℚ)]
    exact_mod_cast work
  have capacity : (∑ i∈I, (R i).card) ≤ D.card := by
    have inj : (I.sigma R).card ≤ D.card := by
      apply card_le_card_of_injOn (fun z : Σ _ : ι, ℕ => z.2)
      · rintro ⟨i,d⟩ hz
        obtain ⟨hi,hd⟩ := mem_sigma.mp hz
        obtain ⟨range,member⟩ := mem_filter.mp hd
        exact mem_filter.mpr ⟨range,(marked i hi _ member).2.2⟩
      · rintro ⟨i,d⟩ ha ⟨j,e⟩ hb eq
        change d=e at eq
        subst e
        obtain ⟨hi,hd⟩ := mem_sigma.mp ha
        obtain ⟨hj,he⟩ := mem_sigma.mp hb
        obtain rfl := apart i hi j hj _ (mem_filter.mp hd).2 (mem_filter.mp he).2
        rfl
    simpa only [card_sigma] using inj
  have cap : (∑ i∈I, ((R i).card:ℚ)) ≤ D.card := by exact_mod_cast capacity
  have all := sum_le_sum single
  rw [←mul_sum,sum_add_distrib,←mul_sum,←mul_sum] at all
  linarith only [all,cap]

end Erdos1191.GapCells


namespace Erdos1191.AnnularLabels

open Finset EndpointTriangle EndpointScale

private theorem grow (b : ℕ → ℕ) {a c : ℕ} (le : a≤c) :
    markPrefix b (4^a) ⊆ markPrefix b (4^c) := by
  intro x hx
  obtain ⟨⟨pos,bound⟩,xm⟩ := in_prefix.mp hx
  exact in_prefix.mpr ⟨⟨pos,bound.trans (Nat.pow_le_pow_right (by decide) le)⟩,xm⟩

theorem window (b : ℕ → ℕ) (h : Consistent b) (r k G : ℕ) (pos : 0<G) (size : G≤4^r) :
    let profile (i : ℕ) := ((count b (r+i):ℚ)-count b r)/(2:ℚ)^(r+i)
    let D := (Icc 1 G).filter (fun d => 4^r < b d ∧ b d ≤ 4^(r+k))
    (G:ℚ) * (∑ i∈range (k+1), (profile i)^2) ≤
      8*((count b (r+k):ℚ)-count b r) + 16*D.card := by
  classical
  intro profile D
  let E (i : ℕ) := markPrefix b (4^(r+i+1)) \ markPrefix b (4^(r+i))
  let U (i : ℕ) := (4:ℕ)^(r+i+1)
  let region := Ioc ((4:ℕ)^r) (4^(r+k))
  have count_mono {a c : ℕ} (le : a≤c) : count b a≤count b c := card_le_card (grow b le)
  have card_eq (i) : (E i).card=count b (r+i+1)-count b (r+i) :=
    card_sdiff_of_subset (grow b (by omega))
  have card_q (i) : ((E i).card:ℚ)=(count b (r+i+1):ℚ)-count b (r+i) := by
    rw [card_eq,Nat.cast_sub (count_mono (by omega))]
  have points (i) (x) (hx : x∈E i) : Mark b x ∧ 4^(r+i)<x ∧ x≤4^(r+i+1) := by
    obtain ⟨hi,lo⟩ := mem_sdiff.mp hx
    obtain ⟨⟨xp,small⟩,xm⟩ := in_prefix.mp hi
    exact ⟨xm,by by_contra! le; exact lo (in_prefix.mpr ⟨⟨xp,le⟩,xm⟩),small⟩
  have marked (i) (hi : i∈range k) (x) (hx : x∈E i) : Mark b x ∧ x≤U i ∧ x∈region := by
    obtain ⟨xm,xl,xu⟩ := points i x hx
    exact ⟨xm,xu,mem_Ioc.mpr ⟨(Nat.pow_le_pow_right (by decide) (show r≤r+i by omega)).trans_lt xl,
      xu.trans (Nat.pow_le_pow_right (by decide) (by have := mem_range.mp hi; omega))⟩⟩
  have apart (i) (_hi : i∈range k) (j) (_hj : j∈range k) (x) (hx : x∈E i) (hy : x∈E j) : i=j := by
    have ex (i j : ℕ) (hi : x∈E i) (hj : x∈E j) (lt : i<j) : False := by
      have sep := Nat.pow_le_pow_right (n:=4) (by decide) (show r+i+1≤r+j by omega)
      exact (Nat.not_lt_of_ge ((points _ x hi).2.2.trans sep)) (points _ x hj).2.1
    rcases lt_trichotomy i j with ij|ij|ji
    · exact (ex i j hx hy ij).elim
    · exact ij
    · exact (ex j i hy hx ji).elim
  have base (i) (_hi : i∈range k) : G≤U i :=
    size.trans (Nat.pow_le_pow_right (by decide) (show r≤r+i+1 by omega))
  have gaps := GapCells.family_energy b h G pos (range k) E U region base marked apart
  have labels : ((Icc 1 G).filter (fun d => b d∈region))=D := by
    ext d
    simp [region,D]
  rw [labels] at gaps
  have total (t : ℕ) : (∑ i∈range t, ((E i).card:ℚ))=(count b (r+t):ℚ)-count b r := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [sum_range_succ,ih,card_q,show r+(t+1)=r+t+1 by omega]
      ring
  rw [total] at gaps
  let inc : ℕ → ℚ
    | 0 => 0
    | i+1 => ((E i).card:ℚ)/(2:ℚ)^(r+i+1)
  have recu (i) : 2*profile (i+1)=profile i+2*inc (i+1) := by
    dsimp [profile,inc]
    rw [card_q,show r+(i+1)=r+i+1 by omega,pow_succ]
    field_simp
    ring
  have history := CodeEnergy.history_energy profile inc (by simp [profile]) recu k
  have sum_eq : (∑ i∈range (k+1),(inc i)^2) = ∑ i∈range k, ((E i).card:ℚ)^2/(U i:ℕ) := by
    rw [sum_range_succ']
    have point (i : ℕ) : (inc (i+1))^2=((E i).card:ℚ)^2/(U i:ℕ) := by
      dsimp [inc,U]
      rw [div_pow,←pow_mul,Nat.mul_comm (r+i+1),pow_mul]
      push_cast
      rfl
    simp only [point,inc,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,add_zero]
  rw [sum_eq] at history
  have lower := mul_le_mul_of_nonneg_left (show (∑ i∈range (k+1), (profile i)^2)≤
     4*∑ i∈range k, ((E i).card:ℚ)^2/(U i:ℕ) by linarith only [history,sq_nonneg (profile k)])
     (show 0≤(G:ℚ) by positivity)
  linarith only [gaps,lower]

end Erdos1191.AnnularLabels


namespace Erdos1191.FiniteDensity

open Finset EndpointTriangle EndpointScale

theorem population_square (b : ℕ → ℕ) (h : Consistent b) (r : ℕ) :
    (count b r)^2≤4*4^r := by
  have cap := interval_capacity b h (markPrefix b (4^r)) (4^r) (fun _ hx => (in_prefix.mp hx).2)
    (fun x _ y hy => (Nat.sub_le y x).trans (in_prefix.mp hy).1.2)
  have sub : markPrefix b (4^r) ⊆ Icc 1 (4^r) := fun x hx => mem_Icc.mpr (in_prefix.mp hx).1
  have trivial := card_le_card sub
  simp only [Nat.card_Icc] at trivial
  change (count b r)^2 ≤ count b r+2*4^r at cap
  change count b r≤ 4^r+1-1 at trivial
  omega

private theorem shells {old next Q X V : ℕ} (qpos : 0<Q) (cap : old^2≤4*V)
    (low : X≤Q*next^2) (sep : 16*Q*V≤X) :
    4*X ≤ 16*Q*(next-old)^2 := by
  have prev : (2*old)^2≤16*V := by nlinarith only [cap]
  have square : Q*(2*old)^2 ≤ Q*next^2 :=
    (Nat.mul_le_mul_left Q prev).trans (by nlinarith only [sep,low])
  have far : 2*old≤next := by
    by_contra! bad
    exact (Nat.not_lt_of_ge square) (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left bad (by decide : 2≠0)) qpos)
  have surplus : next≤2*(next-old) := by omega
  have more := Nat.mul_le_mul_left Q (Nat.pow_le_pow_left surplus 2)
  nlinarith only [low,more]

theorem from_means (b : ℕ → ℕ) (h : Consistent b) (r k a G m : ℕ)
    (pos : 0<G) (size : G≤4^r)
    (separate : 16672*m^2*(r+k)≤4^a)
    (means : ∀ i, a≤ i → i<k → 4^(r+i)≤ m*value b (4^(r+i))) :
    let D := (Icc 1 G).filter (fun d => 4^r<b d ∧ b d≤4^(r+k))
    G*(k-a) ≤ 16672*m^2*(r+k)*(8*(count b (r+k)-count b r)+16*D.card) := by
  classical
  intro D
  let Q := 1042*m^2*(r+k)
  let v (i : ℕ) := ((count b (r+i):ℚ)-count b r)/(2:ℚ)^(r+i)
  have mono (j : ℕ) : count b r ≤ count b (r+j) := by
    apply card_le_card
    intro x hx
    obtain ⟨⟨xp,small⟩,xm⟩ := in_prefix.mp hx
    exact in_prefix.mpr ⟨⟨xp,small.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩,xm⟩
  have one (i) (ai : a≤ i) (ik : i<k) : (1:ℚ) ≤ 16*(Q:ℚ)*(v (i+1))^2 := by
    let N := (4:ℕ)^(r+i)
    let Y := count b (r+i+1)
    have lo := CodeEnergy.count_lower b h (r+i) m (means i ai ik)
    have qle : 1042*m^2*(r+i+1) ≤ Q := Nat.mul_le_mul_left _ (by omega)
    have low : N≤Q*Y^2 := lo.trans (Nat.mul_le_mul_right _ qle)
    have qpos : 0<Q := by
      by_contra! z
      have zero : Q=0 := by omega
      rw [zero,Nat.zero_mul] at low
      exact (Nat.not_lt_of_ge low) (Nat.pow_pos (by decide))
    have sep : 16*Q*4^r ≤ N := by
      dsimp [N]
      rw [pow_add,Nat.mul_comm ((4:ℕ)^r)]
      have ord : 16*Q≤4^a := by simpa [Q,←Nat.mul_assoc] using separate
      exact Nat.mul_le_mul_right _ (ord.trans (Nat.pow_le_pow_right (by decide) ai))
    have point := shells qpos (population_square b h r) low sep
    have raw : (4:ℚ)^(r+i+1) ≤ 16*(Q:ℚ)*((Y:ℚ)-(count b r:ℚ))^2 := by
      have cast : (4:ℚ)*(N:ℚ) ≤ 16*(Q:ℚ)*((Y-count b r:ℕ):ℚ)^2 := by exact_mod_cast point
      rw [Nat.cast_sub (show count b r≤Y from mono (i+1))] at cast
      rw [pow_succ, mul_comm ((4:ℚ)^(r+i))]
      simpa [N] using cast
    have denom : ((2:ℚ)^(r+i+1))^2=4^(r+i+1) := by rw [←pow_mul,Nat.mul_comm _ 2,pow_mul]; norm_num
    change 1 ≤ 16*(Q:ℚ)*(((Y:ℚ)-count b r)/(2:ℚ)^(r+i+1))^2
    rw [div_pow,denom,←mul_div_assoc]
    apply (le_div_iff₀ (by positivity)).mpr
    simpa only [one_mul] using raw
  let I := (range k).filter (fun i => a≤ i)
  have num : I.card=k-a := by
    have eq : I=Ico a k := by ext x; simp [I,and_comm]
    rw [eq,Nat.card_Ico]
  have sum_one : ((k-a:ℕ):ℚ) ≤ ∑ i∈I, (16*(Q:ℚ)*(v (i+1))^2) := by
    have work := sum_le_sum (s:=I) (f:=fun _ => (1:ℚ)) (fun i hi =>
      one i (mem_filter.mp hi).2 (mem_range.mp (mem_filter.mp hi).1))
    simpa [num] using work
  have sub : I⊆range k := filter_subset .. 
  have weights := sum_le_sum_of_subset_of_nonneg (f:=fun i => (v (i+1))^2) sub (by intros; positivity)
  have totals : (∑ i∈range k, (v (i+1))^2) = ∑ i∈range (k+1), (v i)^2 := by
    rw [sum_range_succ']
    simp [v]
  rw [totals] at weights
  rw [←mul_sum] at sum_one
  have coeff : 0 ≤ 16*(Q:ℚ) := by positivity
  have work := sum_one.trans (mul_le_mul_of_nonneg_left weights coeff)
  have win := AnnularLabels.window b h r k G pos size
  change (G:ℚ)*(∑ i∈range (k+1), (v i)^2) ≤ 8*((count b (r+k):ℚ)-count b r)+16*D.card at win
  have pay := mul_le_mul_of_nonneg_left win coeff
  have left := mul_le_mul_of_nonneg_left work (show 0≤(G:ℚ) by positivity)
  have rat : (G:ℚ)*(k-a:ℕ) ≤ 16*(Q:ℚ)*(8*((count b (r+k):ℚ)-count b r)+16*D.card) := by
    linarith only [pay,left]
  rw [←Nat.cast_sub (R:=ℚ) (mono k)] at rat
  have nat : G*(k-a)≤16*Q*(8*(count b (r+k)-count b r)+16*D.card) := by exact_mod_cast rat
  simpa [Q,←Nat.mul_assoc] using nat

end Erdos1191.FiniteDensity


namespace Erdos1191.MissingBand

open Finset EndpointTriangle EndpointScale

def labels (b : ℕ → ℕ) (p q t k : ℕ) : Finset ℕ :=
  (Icc 1 (4^(2*q*k))).filter (fun d => 4^(2*p*k)<b d ∧ b d≤4^(2*t*k))

private theorem linear (k : ℕ) : k+1≤2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ]
    omega

private theorem four (k : ℕ) : ((2:ℕ)^k)^2=4^k := by
  rw [←pow_mul,Nat.mul_comm k 2,pow_mul]; rfl

theorem positive_density (b : ℕ → ℕ) (h : Consistent b) (p q t : ℕ)
    (qp : q≤p) (pt : p<t) (tq : t<2*q) (m J : ℕ)
    (means : ∀ n≥J, 4^n≤ m*value b (4^n)) :
    let C := 33344*m^2*t
    ∀ k≥32*C+J+1, 4^(2*q*k) ≤ 32*C*(labels b p q t k).card := by
  intro C k large
  let G := (4:ℕ)^(2*q*k)
  let D := (labels b p q t k).card
  let r := 2*p*k
  let len := (2*(t-p))*k
  let last := 2*t*k
  let F := count b last
  have pos : 0<k := by omega
  have qpos : 0<q := by omega
  have ppos : 0<2*p := by omega
  have finish : r+len=last := by
    dsimp [r,len,last]
    rw [←Nat.add_mul]
    congr 1
    omega
  have lwin : 2*k≤len := Nat.mul_le_mul_right k (by omega : 2≤2*(t-p))
  have rbig : J≤r := (show J≤k by omega).trans (Nat.le_mul_of_pos_left k ppos)
  have gsize : G≤4^r := Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right k (by omega : 2*q≤2*p))
  have sep : 16672*m^2*(r+len)≤4^k := by
    have ck : C≤k := by omega
    have powb : k≤2^k := (Nat.le_succ k).trans (linear k)
    calc _ = C*k := by rw [finish]; dsimp [C,last]; ring
         _ ≤ k^2 := by simpa [pow_two] using Nat.mul_le_mul_right k ck
         _ ≤ (2^k)^2 := Nat.pow_le_pow_left powb 2
         _ = 4^k := four k
  have win := FiniteDensity.from_means b h r len k G m (Nat.pow_pos (by decide)) gsize sep
    (fun i _ _ => means (r+i) (by omega))
  rw [finish] at win
  change G*(len-k)≤16672*m^2*last*(8*(F-count b r)+16*D) at win
  have low : G ≤ C*(8*F+16*D) := by
    have less := (Nat.mul_le_mul_left G (show k≤len-k by omega)).trans win
    have sub := Nat.sub_le F (count b r)
    have subcap := Nat.mul_le_mul_left (16672*m^2*last) (show
      8*(F-count b r)+16*D ≤ 8*F+16*D by omega)
    have go : k*G≤k*(C*(8*F+16*D)) := by
      calc _ = G*k := by ring
           _ ≤ _ := less.trans subcap
           _ = _ := by dsimp [C,last]; ring
    by_contra! bad
    exact (Nat.not_lt_of_ge go) (Nat.mul_lt_mul_of_pos_left bad pos)
  have fbound : F≤2*2^last := by
    have pop := FiniteDensity.population_square b h last
    change F^2 ≤ 4*4^last at pop
    have sq : (2*2^last:ℕ)^2=4*4^last := by rw [mul_pow,four]; rfl
    rw [←sq] at pop
    by_contra! bad
    exact (Nat.not_lt_of_ge pop) (Nat.pow_lt_pow_left bad (by decide : 2≠0))
  have err : 16*C*F≤G := by
    have ct : 32*C≤2^k := (show 32*C≤k by omega).trans ((Nat.le_succ k).trans (linear k))
    have ex : k+last≤2*(2*q*k) := by
      have lim := Nat.mul_le_mul_right k (show 1+2*t≤2*(2*q) by omega)
      dsimp [last]
      nlinarith only [lim]
    calc _ ≤ 16*C*(2*2^last) := Nat.mul_le_mul_left _ fbound
         _ = (32*C)*2^last := by ring
         _ ≤ 2^k*2^last := Nat.mul_le_mul_right _ ct
         _ = 2^(k+last) := (pow_add ..).symm
         _ ≤ 2^(2*(2*q*k)) := Nat.pow_le_pow_right (by decide) ex
         _ = G := by dsimp [G]; rw [pow_mul]; rfl
  change G≤32*C*D
  nlinarith only [low,err]

end Erdos1191.MissingBand


namespace Erdos1191.IntrinsicBand

open Finset EndpointTriangle

def labels (b : ℕ → ℕ) (p q t H : ℕ) :=
  (Icc 1 H).filter (fun d => d^p < (b d)^q ∧ (b d)^q < d^t)

private theorem lin (n : ℕ) : n≤4^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have positive := Nat.pow_pos (a:=4) (n:=n) (by decide)
    rw [pow_succ]; omega

private theorem monotone_card (b : ℕ → ℕ) (p q t : ℕ) : Monotone (fun H => (labels b p q t H).card) := by
  intro H N le
  apply card_le_card
  intro d hd
  obtain ⟨hr,prop⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hr).1,(mem_Icc.mp hr).2.trans le⟩,prop⟩

theorem positive_density (b : ℕ → ℕ) (h : Consistent b) (p q t : ℕ)
    (qp : q≤p) (pt : p<t) (tq : t≤2*q) (m J : ℕ)
    (means : ∀ n≥J, 4^n≤ m*value b (4^n)) :
    ∃ c L : ℕ, 0<c ∧ ∀ H≥L, H≤c*(labels b p q t H).card := by
  classical
  let C := 33344*m^2*(p+t)
  let K := 32*C
  let B := 2*K+1
  let start := K+J+1+B^t
  let A := (4:ℕ)^(4*q)
  have qpos : 0<q := by omega
  have tpos : 0<t := by omega
  have Bpos : 0<B := by dsimp [B]; omega
  have Abig : 1<A := by
    have pow := Nat.pow_lt_pow_left (by decide : 1<4) (show 4*q≠0 by omega)
    simpa [A] using pow
  have local_bound (k : ℕ) (enough : start≤k) :
      A^k≤B*(labels b p q t (A^k)).card := by
    let G := (4:ℕ)^(4*q*k)
    let low := (4:ℕ)^(4*p*k)
    let high := (4:ℕ)^(2*(p+t)*k)
    let D := MissingBand.labels b (2*p) (2*q) (p+t) k
    have kt : K+J+1≤k := by dsimp [start] at enough; omega
    have kpos : 0<k := by omega
    have total := MissingBand.positive_density b h (2*p) (2*q) (p+t)
      (by omega) (by omega) (by omega) m J means k kt
    change 4^(2*(2*q)*k) ≤ K*D.card at total
    have re (z : ℕ) : 2*(2*z)*k=4*z*k := by ring
    rw [re] at total
    have top : G≤K*D.card := total
    have cost : B^t ≤ 4^k := (show B^t≤k by dsimp [start] at enough; omega).trans (lin k)
    have old : G^p=low^q := by
      dsimp [G,low]
      rw [←pow_mul,←pow_mul]
      congr 1
      ring
    have slack : high^q*4^k<G^t := by
      have one : 2*(p+t)*q+1 < 4*q*t := by
        have base := Nat.mul_le_mul_left (2*q) (show p+1≤t by omega)
        nlinarith only [base,qpos]
      have e := Nat.mul_lt_mul_of_pos_right one kpos
      dsimp [high,G]
      rw [←pow_mul,←pow_add,←pow_mul]
      exact Nat.pow_lt_pow_right (by decide) (by nlinarith only [e])
    have sub : D ⊆ Icc 1 (G/B) ∪ labels b p q t G := by
      intro d hd
      obtain ⟨hr,lower,upper⟩ := mem_filter.mp hd
      rw [re] at hr lower
      replace hr : 1≤d ∧ d≤G := mem_Icc.mp hr
      change low<b d at lower
      change b d≤high at upper
      by_cases small : d≤G/B
      · exact mem_union_left _ (mem_Icc.mpr ⟨hr.1,small⟩)
      · have far : G<d*B := (Nat.div_lt_iff_lt_mul Bpos).mp (by omega)
        have initial : d^p<(b d)^q :=
          (Nat.pow_le_pow_left hr.2 p).trans_lt (old ▸ Nat.pow_lt_pow_left lower qpos.ne')
        have right := Nat.mul_le_mul (Nat.pow_le_pow_left upper q) cost
        have large := (right.trans_lt slack).trans_le (Nat.pow_le_pow_left far.le t)
        rw [mul_pow] at large
        have last : (b d)^q<d^t := by
          by_contra! bad
          exact (Nat.not_lt_of_ge (Nat.mul_le_mul_right (B^t) bad)) large
        exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr hr,initial,last⟩)
    have cap := (card_le_card sub).trans (card_union_le ..)
    have cap' : D.card≤G/B+(labels b p q t G).card := by simpa using cap
    have frac : 2*K*(G/B)≤G := by
      have rem := Nat.div_mul_le_self G B
      rw [Nat.mul_comm] at rem
      exact (Nat.mul_le_mul_right _ (show 2*K≤B by dsimp [B]; omega)).trans rem
    have chain := top.trans (Nat.mul_le_mul_left K cap')
    have result : G≤B*(labels b p q t G).card := by
      dsimp [B]
      nlinarith only [chain,frac,Nat.zero_le (labels b p q t G).card]
    simpa [A,G,←pow_mul] using result
  refine ⟨A*B,A^start,Nat.mul_pos (by omega) Bpos,?_⟩
  intro H HH
  have Hpos : 0<H := (Nat.pow_pos (by omega : 0<A)).trans_le HH
  let k := Nat.log A H
  have high : start≤k := Nat.le_log_of_pow_le Abig HH
  have flo : A^k ≤ H := Nat.pow_log_le_self _ Hpos.ne'
  have ceil : H < A^k*A := by
    simpa [k,pow_succ] using Nat.lt_pow_succ_log_self Abig H
  have lower := local_bound k high
  have mono := monotone_card b p q t flo
  calc H ≤ A^k*A := ceil.le
       _ ≤ (B*(labels b p q t (A^k)).card)*A := Nat.mul_le_mul_right A lower
       _ = (A*B)*(labels b p q t (A^k)).card := by ring
       _ ≤ _ := Nat.mul_le_mul_left _ mono

end Erdos1191.IntrinsicBand

theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3_H1_R1_H2_R1.H1 := by
  intro b consistent m J lower p q t qp pt tq
  exact Erdos1191.IntrinsicBand.positive_density b consistent p q t qp pt tq m J lower
