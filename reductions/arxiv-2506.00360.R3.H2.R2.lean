import OMAReductions.R_arxiv_2506_00360_R3
import Mathlib

/-!
Reduction R2 for arxiv-2506.00360.R3.H2 (Tiling the symmetric group by T_n = {1} ∪ transpositions).
Credit: @sbkoth.

Main elementary theorem (`tiles_partition_content_dvd`, proved below with zero representation theory):
If T_n tiles S_n, then for every composition lam of n with nonnegative content sum
  2 * content(lam) = ∑_s (lam_s * (lam_s - 1) - 2 * s * lam_s) ≥ 0,
the tile size |T_n| = 1 + n(n-1)/2 divides ∏_s lam_s!.

Corollary (`tiles_prime_sq_lt`, proved below): every prime divisor p of |T_n| satisfies
(p - 1)^2 < n, by applying `tiles_partition_content_dvd` to lam = ((p - 1)^q, r) where n = q(p - 1) + r.
This eliminates all n < 91 and all n ∈ [4, 999] with |T_n| ∣ n! except n = 91 (|T_91| = 2^12)
and n = 907 (|T_907| = 2^3 · 7 · 11 · 23 · 29).

Split of the remaining survivors:
* H1: n ≥ 4 where |T_n| is a power of 2 and survives the prime and partition-content tests (smallest: n = 91).
* H2: n ≥ 4 where |T_n| has an odd prime divisor and survives the prime and partition-content tests (smallest: n = 907).
-/

namespace OMA.R_arxiv_2506_00360_R3_H2_R2

open OMA.S_arxiv_2506_00360

private def twoContent (lam : List ℕ) : ℤ :=
  ∑ s : Fin lam.length, ((lam.get s : ℤ) * ((lam.get s : ℤ) - 1) - 2 * (s.val : ℤ) * (lam.get s : ℤ))

private def prodFact (lam : List ℕ) : ℕ :=
  (lam.map Nat.factorial).prod

private abbrev Tset (n : ℕ) : Set (SymmetricGroup n) := insert 1 (transpositions n)

def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n →
    (insert 1 (transpositions n)).ncard ∣ n.factorial →
    (∀ p : ℕ, p.Prime → p ∣ (insert 1 (transpositions n)).ncard → (p - 1) ^ 2 < n) →
    (∀ lam : List ℕ, lam.sum = n →
      0 ≤ (∑ s : Fin lam.length, ((lam.get s : ℤ) * ((lam.get s : ℤ) - 1) - 2 * (s.val : ℤ) * (lam.get s : ℤ))) →
      (insert 1 (transpositions n)).ncard ∣ (lam.map Nat.factorial).prod) →
    (∃ k : ℕ, (insert 1 (transpositions n)).ncard = 2 ^ k) →
    ¬ Tiles (insert 1 (transpositions n))

def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n →
    (insert 1 (transpositions n)).ncard ∣ n.factorial →
    (∀ p : ℕ, p.Prime → p ∣ (insert 1 (transpositions n)).ncard → (p - 1) ^ 2 < n) →
    (∀ lam : List ℕ, lam.sum = n →
      0 ≤ (∑ s : Fin lam.length, ((lam.get s : ℤ) * ((lam.get s : ℤ) - 1) - 2 * (s.val : ℤ) * (lam.get s : ℤ))) →
      (insert 1 (transpositions n)).ncard ∣ (lam.map Nat.factorial).prod) →
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ (insert 1 (transpositions n)).ncard) →
    ¬ Tiles (insert 1 (transpositions n))

section PartitionContent

open scoped Classical in
private abbrev Colored (n m : ℕ) (lam : Fin m → ℕ) :=
  { f : Fin n → Fin m // ∀ s : Fin m, (Finset.univ.filter fun i => f i = s).card = lam s }

private lemma colored_nonempty {n m : ℕ} {lam : Fin m → ℕ} (hsum : ∑ s : Fin m, lam s = n) :
    Nonempty (Colored n m lam) := by
  have hcard : Fintype.card (Fin n) = Fintype.card (Σ s : Fin m, Fin (lam s)) := by
    simp [Fintype.card_sigma, hsum]
  let e : Fin n ≃ Σ s : Fin m, Fin (lam s) := Fintype.equivOfCardEq hcard
  refine ⟨⟨fun i => (e i).1, fun s => ?_⟩⟩
  have hbij : (Finset.univ.filter fun i : Fin n => (e i).1 = s).card =
      Fintype.card (Fin (lam s)) := by
    refine Finset.card_bij (fun i hi => by
      have h := (Finset.mem_filter.mp hi).2
      exact h ▸ (e i).2) ?_ ?_ ?_
    · intro _ _; simp
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 := (Finset.mem_filter.mp hi₁).2
      have h2 := (Finset.mem_filter.mp hi₂).2
      apply e.injective
      have hcast : ∀ (x : Σ t : Fin m, Fin (lam t)) (hx : x.1 = s), HEq (hx ▸ x.2 : Fin (lam s)) x.2 := by
        intro ⟨t, b⟩ ht; subst ht; rfl
      refine Sigma.ext (h1.trans h2.symm) ?_
      exact (hcast (e i₁) h1).symm.trans ((heq_of_eq heq).trans (hcast (e i₂) h2))
    · intro a _
      refine ⟨e.symm ⟨s, a⟩, by simp, ?_⟩
      generalize_proofs hp
      have he : e (e.symm ⟨s, a⟩) = ⟨s, a⟩ := e.apply_symm_apply ⟨s, a⟩
      exact eq_of_heq (by
        have hcast : ∀ (x : Σ t : Fin m, Fin (lam t)) (hx : x.1 = s), HEq (hx ▸ x.2 : Fin (lam s)) x.2 := by
          intro ⟨t, b⟩ ht; subst ht; rfl
        exact (hcast _ hp).trans (by rw [he]))
  simpa using hbij

private def compPerm {n m : ℕ} {lam : Fin m → ℕ} (f : Colored n m lam) (p : SymmetricGroup n) :
    Colored n m lam :=
  ⟨fun k => f.1 (p k), fun s => by
    rw [← f.2 s]
    refine Finset.card_bij (fun k _ => p k) ?_ ?_ ?_
    · intro k hk; simpa using hk
    · intro _ _ _ _ h; exact p.injective h
    · intro k hk; exact ⟨p.symm k, by simpa using hk, by simp⟩⟩

private def compSwap {n m : ℕ} {lam : Fin m → ℕ} (f : Colored n m lam) (i j : Fin n) :
    Colored n m lam :=
  compPerm f (Equiv.swap i j)

private lemma card_subtype_eq_filter {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    Fintype.card {a : α // p a} = (Finset.univ.filter p).card :=
  Fintype.card_subtype p

private lemma card_perms_preserving {n m : ℕ} {lam : Fin m → ℕ}
    (f f₀ : Colored n m lam) :
    (Finset.univ.filter fun g : SymmetricGroup n => ∀ i, f.1 (g i) = f₀.1 i).card =
      ∏ s : Fin m, (lam s).factorial := by
  let σ := Σ s : Fin m, Fin (lam s)
  have mkEquiv : ∀ (c : Colored n m lam), {e : Fin n ≃ σ // ∀ i, (e i).1 = c.1 i} := fun c => by
    have he : ∀ s, Nonempty ({i : Fin n // c.1 i = s} ≃ Fin (lam s)) := fun s =>
      ⟨Fintype.equivFinOfCardEq (by simpa [Fintype.card_subtype] using c.2 s)⟩
    let φ : ∀ s, {i : Fin n // c.1 i = s} ≃ Fin (lam s) := fun s => (he s).some
    let e : Fin n ≃ σ :=
      { toFun := fun i => ⟨c.1 i, φ (c.1 i) ⟨i, rfl⟩⟩
        invFun := fun p => ((φ p.1).symm p.2).1
        left_inv := fun i => by change ((φ (c.1 i)).symm (φ (c.1 i) ⟨i, rfl⟩)).1 = i; simp
        right_inv := fun ⟨s, k⟩ => by
          have hs : c.1 ((φ s).symm k).1 = s := ((φ s).symm k).2
          have hpair : ∀ (t : Fin m) (y : {i : Fin n // c.1 i = t}),
              (⟨c.1 y.1, φ (c.1 y.1) ⟨y.1, rfl⟩⟩ : σ) = ⟨t, φ t y⟩ := by
            intro t ⟨y, hy⟩; subst hy; rfl
          change (⟨c.1 ((φ s).symm k).1, φ (c.1 ((φ s).symm k).1) ⟨((φ s).symm k).1, rfl⟩⟩ : σ) = ⟨s, k⟩
          rw [hpair s ((φ s).symm k)]; simp }
    exact ⟨e, fun _ => rfl⟩
  obtain ⟨eA, heA⟩ := mkEquiv f
  obtain ⟨eB, heB⟩ := mkEquiv f₀
  let e1 : {g : SymmetricGroup n // ∀ i, f.1 (g i) = f₀.1 i} ≃
      {h : Equiv.Perm σ // ∀ x : σ, (h x).1 = x.1} :=
    { toFun := fun ⟨g, hg⟩ => ⟨eB.symm.trans (g.trans eA), fun x => by
        simp only [Equiv.trans_apply, heA, hg, ← heB, Equiv.apply_symm_apply]⟩
      invFun := fun ⟨h, hh⟩ => ⟨eB.trans (h.trans eA.symm), fun i => by
        simp only [Equiv.trans_apply, ← heA, Equiv.apply_symm_apply, hh, heB]⟩
      left_inv := fun ⟨g, _⟩ => by apply Subtype.ext; ext i; simp
      right_inv := fun ⟨h, _⟩ => by
        apply Subtype.ext; apply Equiv.ext; intro x; simp }
  let castSnd : ∀ {s : Fin m} (x : σ), x.1 = s → Fin (lam s) := fun x hx => cast (congrArg (fun t => Fin (lam t)) hx) x.2
  have castSnd_heq : ∀ {s : Fin m} (x : σ) (hx : x.1 = s), HEq (castSnd x hx) x.2 := fun x hx => by
    cases x with | mk t a => dsimp at hx; subst hx; rfl
  have sigma_mk_castSnd : ∀ {s : Fin m} (x : σ) (hx : x.1 = s), x = ⟨s, castSnd x hx⟩ := fun x hx =>
    Sigma.ext hx (castSnd_heq x hx).symm
  let e2 : {h : Equiv.Perm σ // ∀ x : σ, (h x).1 = x.1} ≃
      ∀ s : Fin m, Equiv.Perm (Fin (lam s)) :=
    { toFun := fun ⟨h, hh⟩ s =>
        { toFun := fun k => castSnd (h ⟨s, k⟩) (hh ⟨s, k⟩)
          invFun := fun k => castSnd (h.symm ⟨s, k⟩) (by
            have := hh (h.symm ⟨s, k⟩); rw [h.apply_symm_apply] at this; exact this.symm)
          left_inv := fun k => by
            have heq := sigma_mk_castSnd (h ⟨s, k⟩) (hh ⟨s, k⟩)
            have h2 := h.symm_apply_apply ⟨s, k⟩
            rw [heq] at h2
            have hs : (h.symm ⟨s, castSnd (h ⟨s, k⟩) (hh ⟨s, k⟩)⟩).1 = s := by rw [h2]
            exact eq_of_heq ((castSnd_heq _ hs).trans (by rw [h2]))
          right_inv := fun k => by
            have hs : (h.symm ⟨s, k⟩).1 = s := by
              have := hh (h.symm ⟨s, k⟩); rw [h.apply_symm_apply] at this; exact this.symm
            have heq := sigma_mk_castSnd (h.symm ⟨s, k⟩) hs
            have h2 := h.apply_symm_apply ⟨s, k⟩
            rw [heq] at h2
            exact eq_of_heq ((castSnd_heq _ (hh _)).trans (by rw [h2])) }
      invFun := fun π => ⟨
        { toFun := fun ⟨s, k⟩ => ⟨s, π s k⟩
          invFun := fun ⟨s, k⟩ => ⟨s, (π s).symm k⟩
          left_inv := fun ⟨s, k⟩ => by simp
          right_inv := fun ⟨s, k⟩ => by simp },
        fun ⟨_, _⟩ => rfl⟩
      left_inv := fun ⟨h, hh⟩ => by
        apply Subtype.ext; apply Equiv.ext; intro ⟨s, k⟩
        exact (sigma_mk_castSnd (h ⟨s, k⟩) (hh ⟨s, k⟩)).symm
      right_inv := fun π => by
        funext s; apply Equiv.ext; intro k
        exact eq_of_heq (castSnd_heq (⟨s, π s k⟩ : σ) rfl) }
  rw [← Fintype.card_subtype, Fintype.card_congr (e1.trans e2), Fintype.card_pi]
  refine Finset.prod_congr rfl fun s _ => by simp [Fintype.card_perm]

private lemma swap_eq_swap_iff {n : ℕ} {i₁ j₁ i₂ j₂ : Fin n} (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂) :
    Equiv.swap i₁ j₁ = Equiv.swap i₂ j₂ ↔ (i₁ = i₂ ∧ j₁ = j₂) ∨ (i₁ = j₂ ∧ j₁ = i₂) := by
  constructor
  · intro h
    have hi := congrArg (fun p : Equiv.Perm (Fin n) => p i₁) h
    simp only [Equiv.swap_apply_left] at hi
    by_cases h12 : i₁ = i₂
    · left; refine ⟨h12, ?_⟩; subst h12; simpa using hi
    · by_cases h1j : i₁ = j₂
      · right; refine ⟨h1j, ?_⟩; subst h1j; simpa [Equiv.swap_apply_right] using hi
      · exfalso; rw [Equiv.swap_apply_of_ne_of_ne h12 h1j] at hi; exact h₁ hi.symm
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact Equiv.swap_comm _ _

private lemma one_not_mem_transpositions (n : ℕ) : (1 : SymmetricGroup n) ∉ transpositions n := by
  rintro ⟨i, j, hij, h⟩
  have := congrArg (fun p : Equiv.Perm (Fin n) => p i) h
  simp only [Equiv.swap_apply_left, Equiv.Perm.one_apply] at this
  exact hij this.symm

open scoped Classical in
private lemma sum_transpositions_eq_half {n : ℕ} (φ : SymmetricGroup n → ℤ) :
    2 * (∑ t ∈ (transpositions n).toFinset, φ t) =
      ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then φ (Equiv.swap i j) else 0 := by
  classical
  have hrhs : (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then φ (Equiv.swap i j) else 0) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2), φ (Equiv.swap p.1 p.2) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
  rw [hrhs]
  have hfib : (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2), φ (Equiv.swap p.1 p.2)) =
      ∑ t ∈ (transpositions n).toFinset,
        ∑ p ∈ (Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)).filter
          (fun p => Equiv.swap p.1 p.2 = t), φ t := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : Fin n × Fin n => Equiv.swap p.1 p.2)]
    · refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun p hp => ?_
      rw [(Finset.mem_filter.mp hp).2]
    · intro p hp
      have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      exact (Set.mem_toFinset).mpr ⟨p.1, p.2, hne, rfl⟩
  rw [hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  obtain ⟨i, j, hij, rfl⟩ := Set.mem_toFinset.mp ht
  have hset : (Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)).filter
      (fun p => Equiv.swap p.1 p.2 = Equiv.swap i j) = {(i, j), (j, i)} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hab, heq⟩; exact (swap_eq_swap_iff hab hij).mp heq
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨hij, rfl⟩
      · exact ⟨hij.symm, Equiv.swap_comm _ _⟩
  rw [hset, Finset.card_pair (by intro h; exact hij (Prod.mk.inj h).1)]
  norm_num

private lemma card_filter_update {n m : ℕ} (g : Fin n → Fin m) (x : Fin n) (a b : Fin m)
    (hx : g x = a) (hab : a ≠ b) (t : Fin m) :
    (Finset.univ.filter fun k => Function.update g x b k = t).card =
      if t = a then (Finset.univ.filter fun k => g k = a).card - 1
      else if t = b then (Finset.univ.filter fun k => g k = b).card + 1
      else (Finset.univ.filter fun k => g k = t).card := by
  by_cases hta : t = a
  · rw [if_pos hta, hta]
    have hset : (Finset.univ.filter fun k => Function.update g x b k = a) =
        (Finset.univ.filter fun k => g k = a).erase x := by
      ext k; by_cases hkx : k = x <;> simp [hkx, hab.symm]
    rw [hset, Finset.card_erase_of_mem (by simp [hx])]
  · rw [if_neg hta]
    by_cases htb : t = b
    · rw [if_pos htb, htb]
      have hnot : x ∉ Finset.univ.filter fun k => g k = b := by simp [hx, hab]
      have hset : (Finset.univ.filter fun k => Function.update g x b k = b) =
          insert x (Finset.univ.filter fun k => g k = b) := by
        ext k; by_cases hkx : k = x <;> simp [hkx]
      rw [hset, Finset.card_insert_of_notMem hnot]
    · rw [if_neg htb]
      congr 1; ext k; by_cases hkx : k = x
      · subst hkx; simp [hx, Ne.symm hta, Ne.symm htb]
      · simp [hkx]

private lemma diff_color_bound {n m : ℕ} {lam : Fin m → ℕ} (u : Colored n m lam → ℤ)
    {r s : Fin m} (hrs : r ≠ s) :
    (∑ f : Colored n m lam, ∑ i : Fin n, ∑ j : Fin n,
        if f.1 i = r ∧ f.1 j = s then u f * u (compSwap f i j) else 0) ≥
      -(lam s : ℤ) * ∑ f : Colored n m lam, u f * u f := by
  classical
  by_cases hls : lam s = 0
  · simp only [hls, Nat.cast_zero, neg_zero, zero_mul]
    have hzero : ∀ f : Colored n m lam, ∀ j : Fin n, f.1 j ≠ s := by
      intro f j hfj
      have hpos : 0 < (Finset.univ.filter fun k => f.1 k = s).card :=
        Finset.card_pos.mpr ⟨j, by simp [hfj]⟩
      rw [f.2 s, hls] at hpos; omega
    have : (∑ f : Colored n m lam, ∑ i : Fin n, ∑ j : Fin n,
        if f.1 i = r ∧ f.1 j = s then u f * u (compSwap f i j) else 0) = 0 :=
      Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun j _ => by simp [hzero f j]
    omega
  · let lam' : Fin m → ℕ := fun t => if t = r then lam r + 1 else if t = s then lam s - 1 else lam t
    let recolor : ∀ (g : Colored n m lam') (x : Fin n), g.1 x = r → Colored n m lam :=
      fun g x hx => ⟨Function.update g.1 x s, fun t => by
        rw [card_filter_update g.1 x r s hx hrs t, g.2 r, g.2 s, g.2 t]
        by_cases htr : t = r
        · simp [lam', htr]
        · by_cases hts : t = s
          · simp only [lam', htr, hts, ↓reduceIte, hrs.symm]; omega
          · simp [lam', htr, hts]⟩
    let unrecolor : ∀ (f : Colored n m lam) (j : Fin n), f.1 j = s → Colored n m lam' :=
      fun f j hj => ⟨Function.update f.1 j r, fun t => by
        rw [card_filter_update f.1 j s r hj hrs.symm t, f.2 s, f.2 r, f.2 t]
        by_cases htr : t = r
        · simp [lam', htr, hrs]
        · by_cases hts : t = s
          · simp [lam', htr, hts, hrs.symm]
          · simp [lam', htr, hts]⟩
    let G : Colored n m lam' → ℤ := fun g =>
      ∑ x : Fin n, if hx : g.1 x = r then u (recolor g x hx) else 0
    have hsq : (0 : ℤ) ≤ ∑ g : Colored n m lam', G g * G g :=
      Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have hexp : ∑ g : Colored n m lam', G g * G g =
        ∑ g : Colored n m lam', ∑ x : Fin n, ∑ y : Fin n,
          if hx : g.1 x = r then if hy : g.1 y = r then u (recolor g x hx) * u (recolor g y hy) else 0 else 0 := by
      refine Finset.sum_congr rfl fun g _ => ?_
      dsimp [G]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : g.1 x = r
      · simp only [hx, ↓reduceDIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by by_cases hy : g.1 y = r <;> simp [hy]
      · simp [hx]
    have hsplit : (∑ g : Colored n m lam', ∑ x : Fin n, ∑ y : Fin n,
        if hx : g.1 x = r then if hy : g.1 y = r then u (recolor g x hx) * u (recolor g y hy) else 0 else 0) =
        (∑ g : Colored n m lam', ∑ x : Fin n,
          if hx : g.1 x = r then u (recolor g x hx) * u (recolor g x hx) else 0) +
        (∑ g : Colored n m lam', ∑ x : Fin n, ∑ y : Fin n,
          if x ≠ y then
            if hx : g.1 x = r then if hy : g.1 y = r then u (recolor g x hx) * u (recolor g y hy) else 0 else 0
          else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
          ← Finset.add_sum_erase (s := Finset.univ) (f := fun y => if x ≠ y then
            if hx : g.1 x = r then if hy : g.1 y = r then u (recolor g x hx) * u (recolor g y hy) else 0 else 0 else 0) (a := x) (Finset.mem_univ x)]
      rw [if_neg (not_not.mpr rfl), zero_add]
      have hrest : (∑ y ∈ Finset.univ.erase x, if x ≠ y then
            if hx : g.1 x = r then if hy : g.1 y = r then u (recolor g x hx) * u (recolor g y hy) else 0 else 0 else 0) =
          ∑ y ∈ Finset.univ.erase x,
            if hx : g.1 x = r then if hy : g.1 y = r then u (recolor g x hx) * u (recolor g y hy) else 0 else 0 :=
        Finset.sum_congr rfl fun y hy => by rw [if_pos (Finset.mem_erase.mp hy).1.symm]
      rw [hrest]
      by_cases hx : g.1 x = r <;> simp [hx] <;> ring
    have hdiag : (∑ g : Colored n m lam', ∑ x : Fin n,
        if hx : g.1 x = r then u (recolor g x hx) * u (recolor g x hx) else 0) =
        (lam s : ℤ) * ∑ f : Colored n m lam, u f * u f := by
      have h1 : (∑ g : Colored n m lam', ∑ x : Fin n,
          if hx : g.1 x = r then u (recolor g x hx) * u (recolor g x hx) else 0) =
          ∑ p ∈ Finset.univ.filter (fun p : Colored n m lam' × Fin n => p.1.1 p.2 = r),
            if hx : p.1.1 p.2 = r then u (recolor p.1 p.2 hx) * u (recolor p.1 p.2 hx) else 0 := by
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun x _ => by
          by_cases hx : g.1 x = r <;> simp [hx]
      have h2 : (lam s : ℤ) * ∑ f : Colored n m lam, u f * u f =
          ∑ p ∈ Finset.univ.filter (fun p : Colored n m lam × Fin n => p.1.1 p.2 = s),
            u p.1 * u p.1 := by
        rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        dsimp only
        rw [← Finset.sum_filter, Finset.sum_const, f.2 s, nsmul_eq_mul]
      rw [h1, h2]
      refine Finset.sum_bij (fun p hp => (recolor p.1 p.2 (Finset.mem_filter.mp hp).2, p.2)) ?_ ?_ ?_ ?_
      · intro p hp; simp [recolor]
      · intro p₁ hp₁ p₂ hp₂ heq
        have hpx : p₁.2 = p₂.2 := (Prod.mk.inj heq).2
        have hpf := (Prod.mk.inj heq).1
        apply Prod.ext _ hpx; apply Subtype.ext; funext k
        by_cases hkx : k = p₁.2
        · rw [hkx, (Finset.mem_filter.mp hp₁).2, hpx, (Finset.mem_filter.mp hp₂).2]
        · have := congrFun (congrArg Subtype.val hpf) k
          dsimp [recolor] at this
          rw [Function.update_of_ne hkx, Function.update_of_ne (hpx ▸ hkx)] at this
          exact this
      · intro q hq
        have hj : q.1.1 q.2 = s := (Finset.mem_filter.mp hq).2
        refine ⟨(unrecolor q.1 q.2 hj, q.2), by simp [unrecolor], ?_⟩
        refine Prod.ext (Subtype.ext (funext fun k => ?_)) rfl
        by_cases hkj : k = q.2 <;> simp [recolor, unrecolor, hkj, hj]
      · intro p hp; simp [(Finset.mem_filter.mp hp).2]
    have hoff : (∑ g : Colored n m lam', ∑ x : Fin n, ∑ y : Fin n,
        if x ≠ y then
          if hx : g.1 x = r then if hy : g.1 y = r then u (recolor g x hx) * u (recolor g y hy) else 0 else 0
        else 0) =
        ∑ f : Colored n m lam, ∑ i : Fin n, ∑ j : Fin n,
          if f.1 i = r ∧ f.1 j = s then u f * u (compSwap f i j) else 0 := by
      have h1 : (∑ g : Colored n m lam', ∑ x : Fin n, ∑ y : Fin n,
          if x ≠ y then
            if hx : g.1 x = r then if hy : g.1 y = r then u (recolor g x hx) * u (recolor g y hy) else 0 else 0
          else 0) =
          ∑ p ∈ Finset.univ.filter (fun p : Colored n m lam' × Fin n × Fin n =>
            p.2.1 ≠ p.2.2 ∧ p.1.1 p.2.1 = r ∧ p.1.1 p.2.2 = r),
            if hx : p.1.1 p.2.1 = r then if hy : p.1.1 p.2.2 = r then
              u (recolor p.1 p.2.1 hx) * u (recolor p.1 p.2.2 hy) else 0 else 0 := by
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
          by_cases hxy : x ≠ y <;> by_cases hx : g.1 x = r <;> by_cases hy : g.1 y = r <;> simp [hxy, hx, hy]
      have h2 : (∑ f : Colored n m lam, ∑ i : Fin n, ∑ j : Fin n,
          if f.1 i = r ∧ f.1 j = s then u f * u (compSwap f i j) else 0) =
          ∑ q ∈ Finset.univ.filter (fun q : Colored n m lam × Fin n × Fin n =>
            q.1.1 q.2.1 = r ∧ q.1.1 q.2.2 = s),
            u q.1 * u (compSwap q.1 q.2.1 q.2.2) := by
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun f _ => (Fintype.sum_prod_type (fun ij : Fin n × Fin n =>
          if f.1 ij.1 = r ∧ f.1 ij.2 = s then u f * u (compSwap f ij.1 ij.2) else 0)).symm
      rw [h1, h2]
      refine Finset.sum_bij (fun p hp =>
        (recolor p.1 p.2.1 (Finset.mem_filter.mp hp).2.2.1, p.2.2, p.2.1)) ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨hxy, hx, hy⟩ := (Finset.mem_filter.mp hp).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, recolor]
        exact ⟨by rw [Function.update_of_ne hxy.symm, hy], by simp⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        obtain ⟨_, hx₁, _⟩ := (Finset.mem_filter.mp hp₁).2
        obtain ⟨_, hx₂, _⟩ := (Finset.mem_filter.mp hp₂).2
        have hpf := (Prod.mk.inj heq).1
        have hpy : p₁.2.2 = p₂.2.2 := (Prod.mk.inj (Prod.mk.inj heq).2).1
        have hpx : p₁.2.1 = p₂.2.1 := (Prod.mk.inj (Prod.mk.inj heq).2).2
        apply Prod.ext _ (Prod.ext hpx hpy); apply Subtype.ext; funext k
        by_cases hkx : k = p₁.2.1
        · rw [hkx, hx₁, hpx, hx₂]
        · have := congrFun (congrArg Subtype.val hpf) k
          dsimp [recolor] at this
          rw [Function.update_of_ne hkx, Function.update_of_ne (hpx ▸ hkx)] at this
          exact this
      · intro q hq
        obtain ⟨hi, hj⟩ := (Finset.mem_filter.mp hq).2
        have hij : q.2.2 ≠ q.2.1 := fun h => hrs (by rw [← hi, ← h, hj])
        refine ⟨(unrecolor q.1 q.2.2 hj, q.2.2, q.2.1), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, unrecolor]
          exact ⟨hij, by simp, by rw [Function.update_of_ne hij.symm, hi]⟩
        · refine Prod.ext (Subtype.ext (funext fun k => ?_)) rfl
          by_cases hkj : k = q.2.2 <;> simp [recolor, unrecolor, hkj, hj]
      · intro p hp
        obtain ⟨hxy, hx, hy⟩ := (Finset.mem_filter.mp hp).2
        rw [dif_pos hx, dif_pos hy]
        congr 2; apply Subtype.ext; funext k
        simp only [recolor, compSwap, compPerm]
        by_cases hkx : k = p.2.1
        · rw [hkx, Function.update_of_ne hxy, Equiv.swap_apply_right, Function.update_of_ne hxy.symm, hx, hy]
        · by_cases hky : k = p.2.2
          · rw [hky, Function.update_self, Equiv.swap_apply_left, Function.update_self]
          · rw [Function.update_of_ne hky, Equiv.swap_apply_of_ne_of_ne hky hkx, Function.update_of_ne hkx]
    linarith

private lemma same_color_sum {n m : ℕ} {lam : Fin m → ℕ} (u : Colored n m lam → ℤ) (s : Fin m) :
    (∑ f : Colored n m lam, ∑ i : Fin n, ∑ j : Fin n,
        if i ≠ j ∧ f.1 i = s ∧ f.1 j = s then u f * u (compSwap f i j) else 0) =
      (lam s : ℤ) * ((lam s : ℤ) - 1) * ∑ f : Colored n m lam, u f * u f := by
  classical
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  let A := Finset.univ.filter fun i : Fin n => f.1 i = s
  have hswap : ∀ i j : Fin n, f.1 i = s → f.1 j = s → compSwap f i j = f := by
    intro i j hi hj; apply Subtype.ext; funext k
    simp only [compSwap, compPerm]
    by_cases hki : k = i
    · subst hki; simp [hi, hj]
    · by_cases hkj : k = j
      · subst hkj; simp [hi, hj]
      · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
  have h1 : (∑ i : Fin n, ∑ j : Fin n,
      if i ≠ j ∧ f.1 i = s ∧ f.1 j = s then u f * u (compSwap f i j) else 0) =
      ∑ p ∈ A.offDiag, u f * u f := by
    rw [show A.offDiag = (A ×ˢ A).filter (fun p => p.1 ≠ p.2) by ext ⟨a, b⟩; simp [Finset.mem_offDiag, and_assoc],
        Finset.sum_filter, Finset.sum_product]
    have hrew : (∑ i ∈ A, ∑ j ∈ A, if i ≠ j then u f * u f else 0) =
        ∑ i : Fin n, ∑ j : Fin n, if i ∈ A ∧ j ∈ A ∧ i ≠ j then u f * u f else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ A
      · have hfi : f.1 i = s := (Finset.mem_filter.mp hi).2
        rw [if_pos hfi, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j ∈ A
        · have hfj : f.1 j = s := (Finset.mem_filter.mp hj).2
          by_cases hij : i ≠ j <;> simp [hi, hj, hfj, hij]
        · have hfj : f.1 j ≠ s := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          simp [hj, hfj]
      · have hfi : f.1 i ≠ s := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        rw [if_neg hfi]; symm
        exact Finset.sum_eq_zero fun j _ => by simp [hi]
    rw [hrew]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : f.1 i = s <;> by_cases hj : f.1 j = s <;> by_cases hij : i ≠ j
    · rw [if_pos ⟨hij, hi, hj⟩, if_pos ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, hij⟩, hswap i j hi hj]
    · simp [hi, hj, hij]
    · simp [A, hi, hj, hij]
    · simp [A, hi, hj, hij]
    · simp [A, hi, hj, hij]
    · simp [A, hi, hj, hij]
    · simp [A, hi, hj, hij]
    · simp [A, hi, hj, hij]
  rw [h1, Finset.sum_const, Finset.offDiag_card, f.2 s, nsmul_eq_mul]
  have hcast : ((lam s * lam s - lam s : ℕ) : ℤ) = (lam s : ℤ) * ((lam s : ℤ) - 1) := by
    rw [Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]; ring
  rw [hcast]

private lemma diff_color_symm {n m : ℕ} {lam : Fin m → ℕ} (u : Colored n m lam → ℤ)
    (r s : Fin m) :
    (∑ f : Colored n m lam, ∑ i : Fin n, ∑ j : Fin n,
        if f.1 i = r ∧ f.1 j = s then u f * u (compSwap f i j) else 0) =
      ∑ f : Colored n m lam, ∑ i : Fin n, ∑ j : Fin n,
        if f.1 i = s ∧ f.1 j = r then u f * u (compSwap f i j) else 0 := by
  have h1 : (∑ f : Colored n m lam, ∑ i : Fin n, ∑ j : Fin n,
      if f.1 i = r ∧ f.1 j = s then u f * u (compSwap f i j) else 0) =
      ∑ p : Colored n m lam × Fin n × Fin n,
        if p.1.1 p.2.1 = r ∧ p.1.1 p.2.2 = s then u p.1 * u (compSwap p.1 p.2.1 p.2.2) else 0 := by
    symm; rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
  have h2 : (∑ f : Colored n m lam, ∑ i : Fin n, ∑ j : Fin n,
      if f.1 i = s ∧ f.1 j = r then u f * u (compSwap f i j) else 0) =
      ∑ p : Colored n m lam × Fin n × Fin n,
        if p.1.1 p.2.1 = s ∧ p.1.1 p.2.2 = r then u p.1 * u (compSwap p.1 p.2.1 p.2.2) else 0 := by
    symm; rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
  rw [h1, h2]
  refine Fintype.sum_equiv
    { toFun := fun p => (compSwap p.1 p.2.1 p.2.2, p.2.1, p.2.2)
      invFun := fun p => (compSwap p.1 p.2.1 p.2.2, p.2.1, p.2.2)
      left_inv := fun ⟨f, i, j⟩ => Prod.ext (Subtype.ext (funext fun k => by simp [compSwap, compPerm])) rfl
      right_inv := fun ⟨f, i, j⟩ => Prod.ext (Subtype.ext (funext fun k => by simp [compSwap, compPerm])) rfl }
    _ _ fun ⟨f, i, j⟩ => ?_
  dsimp
  have hcs : compSwap (compSwap f i j) i j = f := Subtype.ext (funext fun k => by simp [compSwap, compPerm])
  have hi : (compSwap f i j).1 i = f.1 j := by simp [compSwap, compPerm]
  have hj : (compSwap f i j).1 j = f.1 i := by simp [compSwap, compPerm]
  by_cases h1' : f.1 i = r ∧ f.1 j = s
  · have h2' : (compSwap f i j).1 i = s ∧ (compSwap f i j).1 j = r := ⟨hi.trans h1'.2, hj.trans h1'.1⟩
    simp only [h1', h2', hcs, and_self, ↓reduceIte, mul_comm]
  · have h2' : ¬ ((compSwap f i j).1 i = s ∧ (compSwap f i j).1 j = r) := by
      rintro ⟨a, b⟩; exact h1' ⟨hj.symm.trans b, hi.symm.trans a⟩
    simp only [h1', h2', ↓reduceIte]

private lemma list_sum_eq_fin_sum (lam : List ℕ) : ∑ s : Fin lam.length, lam.get s = lam.sum := by
  rw [← List.sum_ofFn (f := fun s : Fin lam.length => lam.get s)]
  congr 1; apply List.ext_getElem <;> simp

theorem tiles_partition_content_dvd {n : ℕ} (ht : Tiles (Tset n))
    (lam : List ℕ) (hsum : lam.sum = n) (hcont : 0 ≤ twoContent lam) :
    (Tset n).ncard ∣ prodFact lam := by
  classical
  let m := lam.length
  let lamF : Fin m → ℕ := fun s => lam.get s
  have hsumF : ∑ s : Fin m, lamF s = n := by rw [← hsum]; exact list_sum_eq_fin_sum lam
  obtain ⟨f₀⟩ := colored_nonempty hsumF
  obtain ⟨_, Y, _, hY⟩ := ht
  let Tfin : Finset (SymmetricGroup n) := (Tset n).toFinset
  let Yfin : Finset (SymmetricGroup n) := Y.toFinset
  have hTcard : Tfin.card = (Tset n).ncard := (Set.ncard_eq_toFinset_card' (Tset n)).symm
  let h : Colored n m lamF → ℕ := fun f =>
    (Yfin.filter fun y => ∀ i, f.1 (y i) = f₀.1 i).card
  let P : ℕ := ∏ s : Fin m, (lamF s).factorial
  have hPeq : P = prodFact lam := by
    change ∏ s : Fin lam.length, (lam.get s).factorial = (lam.map Nat.factorial).prod
    rw [← List.prod_ofFn (f := fun s : Fin lam.length => (lam.get s).factorial)]
    congr 1; apply List.ext_getElem <;> simp
  have htiling : ∀ f : Colored n m lamF, ∑ t ∈ Tfin, h (compPerm f t) = P := by
    intro f
    have hsum_eq : ∑ t ∈ Tfin, h (compPerm f t) =
        (Finset.univ.filter fun g : SymmetricGroup n => ∀ i, f.1 (g i) = f₀.1 i).card := by
      have hlhs : ∑ t ∈ Tfin, h (compPerm f t) =
          ((Tfin ×ˢ Yfin).filter fun ty => ∀ i, f.1 (ty.1 (ty.2 i)) = f₀.1 i).card := by
        rw [Finset.card_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun t _ => by simp only [h, compPerm, Finset.card_filter]
      rw [hlhs]
      refine Finset.card_bij (fun ty _ => ty.1 * ty.2) ?_ ?_ ?_
      · intro ty hty
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hty ⊢
        intro i; simpa [Equiv.Perm.mul_apply] using hty.2 i
      · intro ty₁ hty₁ ty₂ hty₂ heq
        simp only [Finset.mem_filter, Finset.mem_product, Tfin, Yfin, Set.mem_toFinset] at hty₁ hty₂
        obtain ⟨_, _, huniq⟩ := hY (ty₁.1 * ty₁.2)
        exact (huniq ty₁ ⟨hty₁.1.1, hty₁.1.2, rfl⟩).trans (huniq ty₂ ⟨hty₂.1.1, hty₂.1.2, heq.symm⟩).symm
      · intro g hg
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
        obtain ⟨ty, ⟨ht1, hy2, hmul⟩, _⟩ := hY g
        refine ⟨ty, ?_, hmul⟩
        simp only [Finset.mem_filter, Finset.mem_product, Tfin, Yfin, Set.mem_toFinset]
        refine ⟨⟨ht1, hy2⟩, fun i => ?_⟩
        have := hg i; rw [← hmul] at this; simpa [Equiv.Perm.mul_apply] using this
    rw [hsum_eq]; exact card_perms_preserving f f₀
  let u : Colored n m lamF → ℤ := fun f => (Tfin.card : ℤ) * (h f : ℤ) - (P : ℤ)
  have hzero_u : ∀ f : Colored n m lamF, ∑ t ∈ Tfin, u (compPerm f t) = 0 := by
    intro f
    simp only [u, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hs : (∑ t ∈ Tfin, (h (compPerm f t) : ℤ)) = (P : ℤ) := by exact_mod_cast htiling f
    rw [hs]; ring
  have hTeq : Tfin = insert 1 (transpositions n).toFinset := by ext x; simp [Tfin, Tset]
  have hlin : ∀ f : Colored n m lamF,
      2 * u f + ∑ i : Fin n, ∑ j : Fin n, (if i ≠ j then u (compSwap f i j) else 0) = 0 := by
    intro f
    have h0 := hzero_u f
    rw [hTeq, Finset.sum_insert (by simp [one_not_mem_transpositions])] at h0
    have h1 : compPerm f 1 = f := Subtype.ext (funext fun _ => rfl)
    rw [h1] at h0
    have h2 := sum_transpositions_eq_half (fun t => u (compPerm f t))
    have h2' : 2 * (∑ t ∈ (transpositions n).toFinset, u (compPerm f t)) =
        ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then u (compSwap f i j) else 0 := by
      have hsub : (∑ t ∈ (transpositions n).toFinset, u (compPerm f t)) =
          ∑ t ∈ (transpositions n).toFinset, u (compPerm f t) := rfl
      refine (congrArg (2 * ·) ?_).trans h2
      refine Finset.sum_congr (by ext x; simp) fun _ _ => rfl
    linarith
  set S : ℤ := ∑ f : Colored n m lamF, u f * u f
  have hQzero : 2 * S + ∑ f : Colored n m lamF, ∑ i : Fin n, ∑ j : Fin n,
      (if i ≠ j then u f * u (compSwap f i j) else 0) = 0 := by
    have hsum0 : ∑ f : Colored n m lamF,
        u f * (2 * u f + ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then u (compSwap f i j) else 0) = 0 :=
      Finset.sum_eq_zero fun f _ => by rw [hlin f, mul_zero]
    have hexp : ∑ f : Colored n m lamF,
        u f * (2 * u f + ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then u (compSwap f i j) else 0) =
        2 * S + ∑ f : Colored n m lamF, ∑ i : Fin n, ∑ j : Fin n,
          if i ≠ j then u f * u (compSwap f i j) else 0 := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      · simp only [S, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      · refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by by_cases hij : i ≠ j <;> simp [hij]
    linarith
  have hQsplit : (∑ f : Colored n m lamF, ∑ i : Fin n, ∑ j : Fin n,
      if i ≠ j then u f * u (compSwap f i j) else 0) =
      (∑ s : Fin m, ∑ f : Colored n m lamF, ∑ i : Fin n, ∑ j : Fin n,
        if i ≠ j ∧ f.1 i = s ∧ f.1 j = s then u f * u (compSwap f i j) else 0) +
      (∑ r : Fin m, ∑ s : Fin m, if r ≠ s then
        ∑ f : Colored n m lamF, ∑ i : Fin n, ∑ j : Fin n,
          if f.1 i = r ∧ f.1 j = s then u f * u (compSwap f i j) else 0 else 0) := by
    have hterm : ∀ (f : Colored n m lamF) (i j : Fin n),
        (if i ≠ j then u f * u (compSwap f i j) else 0) =
        (∑ s : Fin m, if i ≠ j ∧ f.1 i = s ∧ f.1 j = s then u f * u (compSwap f i j) else 0) +
        (∑ r : Fin m, ∑ s : Fin m, if r ≠ s ∧ f.1 i = r ∧ f.1 j = s then u f * u (compSwap f i j) else 0) := by
      intro f i j
      have hA : (∑ s : Fin m, if i ≠ j ∧ f.1 i = s ∧ f.1 j = s then u f * u (compSwap f i j) else 0) =
          if i ≠ j ∧ f.1 i = f.1 j then u f * u (compSwap f i j) else 0 := by
        by_cases h1 : i ≠ j
        · by_cases h2 : f.1 i = f.1 j
          · rw [if_pos ⟨h1, h2⟩, Finset.sum_eq_single (f.1 i)]
            · simp [h1, h2]
            · intro s _ hs; simp [Ne.symm hs]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · rw [if_neg (fun h => h2 h.2)]; refine Finset.sum_eq_zero fun s _ => ?_
            rw [if_neg]; rintro ⟨_, h1', h2'⟩; exact h2 (h1'.trans h2'.symm)
        · simp [h1]
      have hB : (∑ r : Fin m, ∑ s : Fin m, if r ≠ s ∧ f.1 i = r ∧ f.1 j = s then u f * u (compSwap f i j) else 0) =
          if f.1 i ≠ f.1 j then u f * u (compSwap f i j) else 0 := by
        rw [Finset.sum_eq_single (f.1 i)]
        · rw [Finset.sum_eq_single (f.1 j)]
          · by_cases hne : f.1 i ≠ f.1 j <;> simp [hne]
          · intro s _ hs; rw [if_neg]; rintro ⟨_, _, hjs⟩; exact hs hjs.symm
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro r _ hr; refine Finset.sum_eq_zero fun s _ => by
            rw [if_neg]; rintro ⟨_, hir, _⟩; exact hr hir.symm
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hA, hB]
      by_cases hij : i ≠ j
      · by_cases heq : f.1 i = f.1 j <;> simp [hij, heq]
      · have heq : f.1 i = f.1 j := by rw [Classical.not_not.mp hij]
        simp [hij, heq]
    simp_rw [hterm, Finset.sum_add_distrib]
    congr 1
    · let φ1 := fun (f : Colored n m lamF) (i j : Fin n) (s : Fin m) =>
        if i ≠ j ∧ f.1 i = s ∧ f.1 j = s then u f * u (compSwap f i j) else 0
      change ∑ f, ∑ i, ∑ j, ∑ s, φ1 f i j s = ∑ s, ∑ f, ∑ i, ∑ j, φ1 f i j s
      rw [show (∑ f, ∑ i, ∑ j, ∑ s, φ1 f i j s) = ∑ f, ∑ s, ∑ i, ∑ j, φ1 f i j s from
        Finset.sum_congr rfl fun f _ => by
          rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]]
      exact Finset.sum_comm
    · let φ2 := fun (f : Colored n m lamF) (i j : Fin n) (r s : Fin m) =>
        if r ≠ s ∧ f.1 i = r ∧ f.1 j = s then u f * u (compSwap f i j) else 0
      calc ∑ f, ∑ i, ∑ j, ∑ r, ∑ s, φ2 f i j r s
          = ∑ p : Colored n m lamF × Fin n × Fin n, ∑ q : Fin m × Fin m,
              φ2 p.1 p.2.1 p.2.2 q.1 q.2 := by
              rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun f _ => ?_
              rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun i _ => ?_
              refine Finset.sum_congr rfl fun j _ => (Fintype.sum_prod_type (fun q : Fin m × Fin m => φ2 f i j q.1 q.2)).symm
        _ = ∑ q : Fin m × Fin m, ∑ p : Colored n m lamF × Fin n × Fin n,
              φ2 p.1 p.2.1 p.2.2 q.1 q.2 := Finset.sum_comm
        _ = ∑ r, ∑ s, ∑ f, ∑ i, ∑ j, φ2 f i j r s := by
              rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun r _ => ?_
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun f _ => Fintype.sum_prod_type _
        _ = ∑ r : Fin m, ∑ s : Fin m, if r ≠ s then
              ∑ f : Colored n m lamF, ∑ i : Fin n, ∑ j : Fin n,
                if f.1 i = r ∧ f.1 j = s then u f * u (compSwap f i j) else 0 else 0 := by
              refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by
                by_cases hrs : r ≠ s
                · rw [if_pos hrs]; refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun i _ =>
                    Finset.sum_congr rfl fun j _ => by simp only [φ2, hrs, ne_eq, not_false_eq_true, true_and]
                · rw [if_neg hrs]; refine Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun i _ =>
                    Finset.sum_eq_zero fun j _ => by simp [φ2, hrs]
  have hsame : (∑ s : Fin m, ∑ f : Colored n m lamF, ∑ i : Fin n, ∑ j : Fin n,
      if i ≠ j ∧ f.1 i = s ∧ f.1 j = s then u f * u (compSwap f i j) else 0) =
      (∑ s : Fin m, (lamF s : ℤ) * ((lamF s : ℤ) - 1)) * S := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ => same_color_sum u s
  have hdiff : (∑ r : Fin m, ∑ s : Fin m, if r ≠ s then
      ∑ f : Colored n m lamF, ∑ i : Fin n, ∑ j : Fin n,
        if f.1 i = r ∧ f.1 j = s then u f * u (compSwap f i j) else 0 else 0) ≥
      -(2 * ∑ s : Fin m, (s.val : ℤ) * (lamF s : ℤ)) * S := by
    have hpair : ∀ r s : Fin m, r ≠ s →
        (∑ f : Colored n m lamF, ∑ i : Fin n, ∑ j : Fin n,
          if f.1 i = r ∧ f.1 j = s then u f * u (compSwap f i j) else 0) ≥
        -(if r < s then (lamF s : ℤ) else (lamF r : ℤ)) * S := by
      intro r s hrs
      by_cases hlt : r < s
      · rw [if_pos hlt]; exact diff_color_bound u hrs
      · rw [if_neg hlt, diff_color_symm u r s]; exact diff_color_bound u hrs.symm
    have hge : (∑ r : Fin m, ∑ s : Fin m, if r ≠ s then
        ∑ f : Colored n m lamF, ∑ i : Fin n, ∑ j : Fin n,
          if f.1 i = r ∧ f.1 j = s then u f * u (compSwap f i j) else 0 else 0) ≥
        ∑ r : Fin m, ∑ s : Fin m, if r ≠ s then -(if r < s then (lamF s : ℤ) else (lamF r : ℤ)) * S else 0 := by
      refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => ?_
      by_cases hrs : r ≠ s
      · rw [if_pos hrs, if_pos hrs]; exact hpair r s hrs
      · rw [if_neg hrs, if_neg hrs]
    have hcoeff : (∑ r : Fin m, ∑ s : Fin m, if r ≠ s then -(if r < s then (lamF s : ℤ) else (lamF r : ℤ)) else 0) =
        -(2 * ∑ s : Fin m, (s.val : ℤ) * (lamF s : ℤ)) := by
      have hsplit2 : ∀ r s : Fin m,
          (if r ≠ s then -(if r < s then (lamF s : ℤ) else (lamF r : ℤ)) else 0) =
          (if r < s then -(lamF s : ℤ) else 0) + (if s < r then -(lamF r : ℤ) else 0) := by
        intro r s
        rcases lt_trichotomy r s with hlt | rfl | hgt
        · rw [if_pos (ne_of_lt hlt), if_pos hlt, if_pos hlt, if_neg (not_lt.mpr (le_of_lt hlt)), add_zero]
        · simp
        · rw [if_pos (ne_of_gt hgt), if_neg (not_lt.mpr (le_of_lt hgt)), if_neg (not_lt.mpr (le_of_lt hgt)), if_pos hgt, zero_add]
      simp_rw [hsplit2, Finset.sum_add_distrib]
      have hlt_sum : (∑ r : Fin m, ∑ s : Fin m, if r < s then (lamF s : ℤ) else 0) =
          ∑ s : Fin m, (s.val : ℤ) * (lamF s : ℤ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hc : (Finset.univ.filter fun r : Fin m => r < s).card = s.val := by
          rw [show s.val = (Finset.range s.val).card from (Finset.card_range _).symm]
          refine Finset.card_bij (fun r _ => r.val) ?_ ?_ ?_
          · intro r hr; exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
          · intro _ _ _ _ h; exact Fin.ext h
          · intro k hk; exact ⟨⟨k, lt_trans (Finset.mem_range.mp hk) s.isLt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩
        rw [hc]
      have hneg1 : (∑ r : Fin m, ∑ s : Fin m, if r < s then -(lamF s : ℤ) else 0) =
          -(∑ r : Fin m, ∑ s : Fin m, if r < s then (lamF s : ℤ) else 0) := by
        simp_rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
      have hneg2 : (∑ r : Fin m, ∑ s : Fin m, if s < r then -(lamF r : ℤ) else 0) =
          -(∑ r : Fin m, ∑ s : Fin m, if r < s then (lamF s : ℤ) else 0) := by
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
      rw [hneg1, hneg2, hlt_sum]; ring
    have hfactor : (∑ r : Fin m, ∑ s : Fin m, if r ≠ s then -(if r < s then (lamF s : ℤ) else (lamF r : ℤ)) * S else 0) =
        (∑ r : Fin m, ∑ s : Fin m, if r ≠ s then -(if r < s then (lamF s : ℤ) else (lamF r : ℤ)) else 0) * S := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ => by by_cases hrs : r ≠ s <;> simp [hrs]
    rw [hfactor, hcoeff] at hge; exact hge
  have htc : twoContent lam = (∑ s : Fin m, (lamF s : ℤ) * ((lamF s : ℤ) - 1)) -
      2 * ∑ s : Fin m, (s.val : ℤ) * (lamF s : ℤ) := by
    unfold twoContent
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun _ _ => by ring
  have hSnonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hSzero : S = 0 := by nlinarith
  have huf0 : u f₀ = 0 := by
    have hle : u f₀ * u f₀ ≤ S := Finset.single_le_sum (fun f _ => mul_self_nonneg (u f)) (Finset.mem_univ f₀)
    nlinarith
  have hdvdZ : (Tfin.card : ℤ) ∣ (P : ℤ) := ⟨h f₀, by dsimp [u] at huf0; linarith⟩
  rw [← hTcard, ← hPeq]; exact Int.natCast_dvd_natCast.mp hdvdZ

private lemma twoContent_replicate_snoc (s q r : ℕ) :
    twoContent (List.replicate q s ++ [r]) =
      (q : ℤ) * (s : ℤ) * ((s : ℤ) - (q : ℤ)) + (r : ℤ) * ((r : ℤ) - 1 - 2 * (q : ℤ)) := by
  unfold twoContent
  have hlen : (List.replicate q s ++ [r]).length = q + 1 := by simp
  have hconv : (∑ i : Fin (List.replicate q s ++ [r]).length,
      (((List.replicate q s ++ [r]).get i : ℤ) * (((List.replicate q s ++ [r]).get i : ℤ) - 1) -
        2 * (i.val : ℤ) * ((List.replicate q s ++ [r]).get i : ℤ))) =
      ∑ i : Fin (q + 1),
      (((List.replicate q s ++ [r])[i.val]'(by omega) : ℤ) *
        (((List.replicate q s ++ [r])[i.val]'(by omega) : ℤ) - 1) -
        2 * (i.val : ℤ) * ((List.replicate q s ++ [r])[i.val]'(by omega) : ℤ)) :=
    Fintype.sum_equiv (finCongr hlen) _ _ fun _ => rfl
  rw [hconv]
  rw [Fin.sum_univ_castSucc]
  have hhead : (∑ i : Fin q, (((List.replicate q s ++ [r])[i.val]'(by omega) : ℤ) *
      (((List.replicate q s ++ [r])[i.val]'(by omega) : ℤ) - 1) -
      2 * (i.val : ℤ) * ((List.replicate q s ++ [r])[i.val]'(by omega) : ℤ))) =
      (q : ℤ) * (s : ℤ) * ((s : ℤ) - (q : ℤ)) := by
    have heq : ∀ i : Fin q, (List.replicate q s ++ [r])[i.val]'(by omega) = s := fun i => by
      rw [List.getElem_append_left (by simp), List.getElem_replicate]
    simp_rw [heq]
    have hsum_i : 2 * (∑ i : Fin q, (i.val : ℤ)) = (q : ℤ) * ((q : ℤ) - 1) := by
      have hnat : (∑ i ∈ Finset.range q, i) * 2 = q * (q - 1) := Finset.sum_range_id_mul_two q
      have hz : (2 : ℤ) * (∑ i ∈ Finset.range q, (i : ℤ)) = (q : ℤ) * ((q : ℤ) - 1) := by
        cases q with
        | zero => simp
        | succ q' =>
          have := congrArg (Nat.cast (R := ℤ)) hnat
          have hnatZ : ((∑ i ∈ Finset.range (q' + 1), i) * 2 : ℤ) = ((q' + 1) * q' : ℤ) := by
            exact_mod_cast (by simpa using hnat)
          push_cast at hnatZ ⊢; linarith
      rw [Fin.sum_univ_eq_sum_range (fun k => (k : ℤ)) q]; exact hz
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2 : (∑ i : Fin q, 2 * (i.val : ℤ) * (s : ℤ)) = (2 * ∑ i : Fin q, (i.val : ℤ)) * (s : ℤ) := by
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [h2, hsum_i]; ring
  have hlast : (List.replicate q s ++ [r])[q]'(by omega) = r := by
    rw [List.getElem_append_right (by simp)]; simp
  simp only [Fin.val_castSucc, Fin.val_last, hlast]
  rw [hhead]; ring

private lemma twoContent_replicate_snoc_nonneg {s q r : ℕ} (hq : q < s) (hr : r < s) :
    0 ≤ twoContent (List.replicate q s ++ [r]) := by
  rw [twoContent_replicate_snoc]
  have hs_pos : (0 : ℤ) < (s : ℤ) - 1 ∨ s = 1 := by omega
  rcases hs_pos with hs | rfl
  · have hqZ : (q : ℤ) ≤ (s : ℤ) - 1 := by omega
    have hrZ : (r : ℤ) ≤ (s : ℤ) - 1 := by omega
    have h0 : (0 : ℤ) ≤ (r : ℤ) * ((r : ℤ) - 1) := by
      by_cases hrz : r = 0
      · simp [hrz]
      · have : (1 : ℤ) ≤ (r : ℤ) := by omega
        nlinarith
    have h1 : (0 : ℤ) ≤ ((s : ℤ) - (r : ℤ)) * ((s : ℤ) - 1 - (r : ℤ)) := by nlinarith
    have h2 : (0 : ℤ) ≤ ((s : ℤ) - 1) * (s : ℤ) * (q : ℤ) * ((s : ℤ) - 1 - (q : ℤ)) := by positivity
    have hid : ((s : ℤ) - 1) * ((q : ℤ) * (s : ℤ) * ((s : ℤ) - (q : ℤ)) +
        (r : ℤ) * ((r : ℤ) - 1 - 2 * (q : ℤ))) =
        ((s : ℤ) - 1 - (q : ℤ)) * ((r : ℤ) * ((r : ℤ) - 1)) +
        (q : ℤ) * (((s : ℤ) - (r : ℤ)) * ((s : ℤ) - 1 - (r : ℤ))) +
        ((s : ℤ) - 1) * (s : ℤ) * (q : ℤ) * ((s : ℤ) - 1 - (q : ℤ)) := by ring
    nlinarith
  · interval_cases q; interval_cases r; norm_num

private lemma twoContent_square (s : ℕ) : twoContent (List.replicate s s) = 0 := by
  have h := twoContent_replicate_snoc s s 0
  unfold twoContent at h ⊢
  have hlen : (List.replicate s s ++ [0]).length = s + 1 := by simp
  have hlen2 : (List.replicate s s).length = s := by simp
  have hconv2 : (∑ i : Fin (List.replicate s s).length,
      (((List.replicate s s).get i : ℤ) * (((List.replicate s s).get i : ℤ) - 1) -
        2 * (i.val : ℤ) * ((List.replicate s s).get i : ℤ))) =
      ∑ i : Fin s, (((List.replicate s s)[i.val]'(by omega) : ℤ) *
        (((List.replicate s s)[i.val]'(by omega) : ℤ) - 1) -
        2 * (i.val : ℤ) * ((List.replicate s s)[i.val]'(by omega) : ℤ)) :=
    Fintype.sum_equiv (finCongr hlen2) _ _ fun _ => rfl
  have hconv1 : (∑ i : Fin (List.replicate s s ++ [0]).length,
      (((List.replicate s s ++ [0]).get i : ℤ) * (((List.replicate s s ++ [0]).get i : ℤ) - 1) -
        2 * (i.val : ℤ) * ((List.replicate s s ++ [0]).get i : ℤ))) =
      ∑ i : Fin (s + 1), (((List.replicate s s ++ [0])[i.val]'(by omega) : ℤ) *
        (((List.replicate s s ++ [0])[i.val]'(by omega) : ℤ) - 1) -
        2 * (i.val : ℤ) * ((List.replicate s s ++ [0])[i.val]'(by omega) : ℤ)) :=
    Fintype.sum_equiv (finCongr hlen) _ _ fun _ => rfl
  rw [hconv2]; rw [hconv1] at h
  rw [Fin.sum_univ_castSucc] at h
  have hlast : (List.replicate s s ++ [0])[s]'(by omega) = 0 := by
    rw [List.getElem_append_right (by simp)]; simp
  have hhead : (∑ i : Fin s, (((List.replicate s s ++ [0])[i.val]'(by omega) : ℤ) *
      (((List.replicate s s ++ [0])[i.val]'(by omega) : ℤ) - 1) -
      2 * (i.val : ℤ) * ((List.replicate s s ++ [0])[i.val]'(by omega) : ℤ))) =
      ∑ i : Fin s, (((List.replicate s s)[i.val]'(by omega) : ℤ) *
      (((List.replicate s s)[i.val]'(by omega) : ℤ) - 1) -
      2 * (i.val : ℤ) * ((List.replicate s s)[i.val]'(by omega) : ℤ)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (List.replicate s s ++ [0])[i.val]'(by omega) = (List.replicate s s)[i.val]'(by omega) :=
      List.getElem_append_left (by simp)
    simp [this]
  simp only [Fin.val_castSucc, Fin.val_last, hlast, Nat.cast_zero, zero_mul, sub_self, mul_zero, add_zero] at h
  rw [← hhead, h]

private lemma prime_dvd_list_prod {p : ℕ} (hp : p.Prime) : ∀ {l : List ℕ}, p ∣ l.prod → ∃ x ∈ l, p ∣ x
  | [], h => absurd (Nat.dvd_one.mp h) hp.ne_one
  | a :: t, h => by
    rw [List.prod_cons] at h
    rcases hp.dvd_mul.mp h with ha | ht
    · exact ⟨a, List.mem_cons_self, ha⟩
    · obtain ⟨x, hx, hpx⟩ := prime_dvd_list_prod hp ht
      exact ⟨x, List.mem_cons_of_mem a hx, hpx⟩

theorem tiles_prime_sq_lt {n p : ℕ} (hn : 4 ≤ n) (ht : Tiles (Tset n))
    (hp : p.Prime) (hdvd : p ∣ (Tset n).ncard) : (p - 1) ^ 2 < n := by
  by_contra hle
  push Not at hle
  by_cases hp2 : p = 2
  · subst hp2; omega
  set s := p - 1
  have hs : 2 ≤ s := by have := hp.two_le; omega
  set q := n / s
  set r := n % s
  have hdiv : q * s + r = n := by rw [mul_comm]; exact Nat.div_add_mod n s
  have hr : r < s := Nat.mod_lt n (by omega)
  have hqle : q ≤ s := Nat.le_of_mul_le_mul_right (by nlinarith : q * s ≤ s * s) (by omega)
  have hcontradict : ∀ lam : List ℕ, lam.sum = n → 0 ≤ twoContent lam → (∀ x ∈ lam, x ≤ s) → False := by
    intro lam hsum hc hbound
    have hd := dvd_trans hdvd (tiles_partition_content_dvd ht lam hsum hc)
    obtain ⟨y, hy, hpy⟩ := prime_dvd_list_prod hp hd
    obtain ⟨x, hxmem, rfl⟩ := List.mem_map.mp hy
    have h1 := hbound x hxmem
    have h2 := (Nat.Prime.dvd_factorial hp).mp hpy
    omega
  by_cases hqs : q = s
  · have hr0 : r = 0 := by nlinarith
    refine hcontradict (List.replicate s s) ?_ (twoContent_square s).ge ?_
    · simp [List.sum_replicate]; nlinarith
    · intro x hx; rw [List.mem_replicate] at hx; rw [hx.2]
  · refine hcontradict (List.replicate q s ++ [r]) ?_ (twoContent_replicate_snoc_nonneg (lt_of_le_of_ne hqle hqs) hr) ?_
    · simp [List.sum_replicate]; omega
    · intro x hx; simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hx
      rcases hx with ⟨_, rfl⟩ | rfl <;> omega

end PartitionContent

theorem main : H1 → H2 → OMA.R_arxiv_2506_00360_R3.H2 := by
  intro h1 h2 n hn hdvd ht
  have hpr : ∀ p : ℕ, p.Prime → p ∣ (Tset n).ncard → (p - 1) ^ 2 < n :=
    fun p hp hpd => tiles_prime_sq_lt hn ht hp hpd
  have hpart : ∀ lam : List ℕ, lam.sum = n → 0 ≤ twoContent lam → (Tset n).ncard ∣ prodFact lam :=
    fun lam hsum hc => tiles_partition_content_dvd ht lam hsum hc
  by_cases hpow : ∃ k : ℕ, (Tset n).ncard = 2 ^ k
  · exact h1 n hn hdvd hpr hpart hpow ht
  · have hodd : ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ (Tset n).ncard := by
      by_contra hnone
      push Not at hnone
      apply hpow
      have hne0 : (Tset n).ncard ≠ 0 := by
        intro h0; rw [h0] at hdvd; exact Nat.factorial_ne_zero n (zero_dvd_iff.mp hdvd)
      exact ⟨(Tset n).ncard.primeFactorsList.length,
        Nat.eq_prime_pow_of_unique_prime_dvd hne0 (p := 2) (fun {p} hp hpd => by
          by_contra hp2; exact hnone p hp hp2 hpd)⟩
    exact h2 n hn hdvd hpr hpart hodd ht

end OMA.R_arxiv_2506_00360_R3_H2_R2
