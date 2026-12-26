import OMAReductions.R_oeis_a222424_R1
import Mathlib

-- Reduction oeis-a222424.R1.H3.R2 of step oeis-a222424.R1.H3
-- Credit: @Genbox
-- Following the earlier five-prime sieve by @josephabickel, split k as r + 72u.
-- Each row (d, M) tests u modulo d using 2^(72d) = 1 mod M. Only the d's
-- must be pairwise coprime. The M's need neither primality nor factorization.

namespace OMA.R_oeis_a222424_R1_H3_R2

private lemma crt_count (T : List (ℕ × ℕ)) (good : (ℕ × ℕ) → ℕ → Bool)
    (hc : ∀ a ∈ T, 0 < a.1) (pair : T.Pairwise (fun a b => Nat.Coprime a.1 b.1))
    (S : Finset ℕ) (h : ∀ x ∈ S, ∀ a ∈ T, good a (x % a.1) = true)
    (spread : ∀ x ∈ S, ∀ y ∈ S, x ≤ y → y-x < (T.map Prod.fst).prod) :
    S.card ≤ (T.map (fun a => ((List.range a.1).filter (good a)).length)).prod := by
  have sep : ∀ x ∈ S, ∀ y ∈ S, x ≤ y → (T.map Prod.fst).prod ∣ y-x → x = y := by
    intro x hx y hy le dvd
    by_contra ne
    exact (spread x hx y hy le).not_ge (Nat.le_of_dvd (by omega) dvd)
  clear spread
  induction T generalizing S with
  | nil =>
    simp only [List.map_nil, List.prod_nil] at sep ⊢
    refine Finset.card_le_one.mpr fun x hx y hy => ?_
    rcases le_total x y with le | le
    · exact sep x hx y hy le (one_dvd _)
    · exact (sep y hy x hx le (one_dvd _)).symm
  | cons a T ih =>
    obtain ⟨ha, pt⟩ := List.pairwise_cons.mp pair
    have cop : Nat.Coprime a.1 (T.map Prod.fst).prod := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro m hm
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
      exact ha b hb
    let L := (List.range a.1).filter (good a)
    let B := (T.map (fun b => ((List.range b.1).filter (good b)).length)).prod
    have into : (S : Set ℕ).MapsTo (fun x => x % a.1) (L.toFinset : Set ℕ) := by
      intro x hx
      exact List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨List.mem_range.mpr (Nat.mod_lt x (hc a (by simp))), h x hx a (by simp)⟩)
    calc
      S.card = ∑ r ∈ L.toFinset, (S.filter fun x => x % a.1 = r).card :=
        Finset.card_eq_sum_card_fiberwise into
      _ ≤ ∑ _r ∈ L.toFinset, B := by
        refine Finset.sum_le_sum fun r _ => ?_
        apply ih (fun b hb => hc b (List.mem_cons_of_mem _ hb)) pt
        · intro x hx b hb
          exact h x (Finset.mem_filter.mp hx).1 b (List.mem_cons_of_mem _ hb)
        · intro x hx y hy le dvd
          obtain ⟨hxS, hxr⟩ := Finset.mem_filter.mp hx
          obtain ⟨hyS, hyr⟩ := Finset.mem_filter.mp hy
          apply sep x hxS y hyS le
          rw [List.map_cons, List.prod_cons]
          exact cop.mul_dvd_of_dvd_of_dvd ((Nat.modEq_iff_dvd' le).mp (hxr.trans hyr.symm)) dvd
      _ = L.toFinset.card * B := by simp
      _ ≤ L.length * B := Nat.mul_le_mul_right _ L.toFinset_card_le
      _ = _ := by rw [List.map_cons, List.prod_cons]


private lemma bucket_count (P : ℕ) (bound : ℕ → ℕ) (S : Finset ℕ)
    (span : ∀ x ∈ S, ∀ y ∈ S, x ≤ y → y-x < 72*P)
    (b : ∀ r < 72, ∀ U : Finset ℕ, (∀ u ∈ U, r+72*u ∈ S) →
      (∀ u ∈ U, ∀ v ∈ U, u ≤ v → v-u < P) → U.card ≤ bound r) :
    S.card ≤ ((List.range 72).map bound).sum := by
  have maps : (S : Set ℕ).MapsTo (fun x => x % 72) (List.range 72).toFinset := by
    intro x _
    exact List.mem_toFinset.mpr (List.mem_range.mpr (Nat.mod_lt x (by decide)))
  rw [Finset.card_eq_sum_card_fiberwise maps, ← List.sum_toFinset bound List.nodup_range]
  refine Finset.sum_le_sum fun r hr => ?_
  let T := S.filter fun x => x % 72 = r
  let U := T.image fun x => x / 72
  have roundtrip (x : ℕ) (hx : x ∈ T) : r + 72 * (x / 72) = x := by
    rw [← (Finset.mem_filter.mp hx).2, Nat.mod_add_div]
  have card : U.card = T.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy eq
    exact (roundtrip x hx).symm.trans ((congrArg (fun q => r + 72 * q) eq).trans (roundtrip y hy))
  have inS (u : ℕ) (hu : u ∈ U) : r + 72*u ∈ S := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    rw [roundtrip x hx]
    exact (Finset.mem_filter.mp hx).1
  change T.card ≤ bound r
  rw [← card]
  refine b r (List.mem_range.mp (List.mem_toFinset.mp hr)) U inS ?_
  intro u hu v hv le
  have h := span _ (inS u hu) _ (inS v hv) (by omega)
  omega

private lemma sieve_pass {k d M : ℕ} (hd : 0 < d) (hm : 0 < M) (big : M + 9 < 2 ^ k)
    (per : 2 ^ (72*d) % M = 1 % M) (hp : (2^k - 9).Prime) (hq : (2^k + 5).Prime) :
    let z := 2 ^ (k%72 + 72*((k/72)%d))
    Nat.gcd ((z + M - (9 % M)) * (z + 5)) M = 1 := by
  intro z
  have base : z ≡ 2^k [MOD M] := by
    let r : Fin d := ⟨(k/72)%d, Nat.mod_lt _ hd⟩
    have dec : k%72 + 72*r.val + (72*d)*(k/72/d) = k := by
      dsimp [r]
      rw [Nat.add_assoc, Nat.mul_assoc 72 d, ← Nat.mul_add, Nat.mod_add_div, Nat.mod_add_div]
    have h := (show 2^(72*d) ≡ 1 [MOD M] from per).pow (k/72/d)
    have ht := h.mul_left (2 ^ (k%72 + 72*r.val))
    rw [← pow_mul, ← pow_add, dec, one_pow, mul_one] at ht
    exact ht.symm
  have minus : z + M - 9 % M ≡ 2^k - 9 [MOD M] := by
    apply (Nat.mod_modEq 9 M).add_right_cancel
    have le : 9 % M ≤ z + M := (Nat.mod_lt 9 hm).le.trans (Nat.le_add_left _ _)
    rw [Nat.sub_add_cancel le, Nat.sub_add_cancel (by omega)]
    exact (Nat.add_modEq_left_iff.mpr (dvd_refl M)).trans base
  rw [(minus.mul (base.add_right 5)).gcd_eq, ← Nat.coprime_iff_gcd_eq_one,
    Nat.coprime_mul_iff_left, hp.coprime_iff_not_dvd, hq.coprime_iff_not_dvd]
  constructor <;> intro hdv <;> have := Nat.le_of_dvd hm hdv <;> omega


set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
theorem sieve_bound :
  let T : List (ℕ × ℕ) :=
    [(1, 629), (5, 451), (11, 23), (13, 27437411), (17, 14111), (23, 21643829),
     (29, 59), (43, 74563), (59, 1063), (61, 262823747), (67, 3217), (71, 620771603),
     (73, 128627), (79, 451091), (83, 166499), (89, 179), (97, 3881),
     (101, 21007709837038391)]
  let good := fun (r : ℕ) (a : ℕ × ℕ) (j : ℕ) =>
    let z := 2 ^ (r + 72*j)
    decide (Nat.gcd ((z + a.2 - (9 % a.2)) * (z + 5)) a.2 = 1)
  ∀ (S : Finset ℕ), (∀ k ∈ S, (k % 12 = 5 ∨ k % 12 = 9 ∨ k % 12 = 11) ∧
    (∀ a ∈ T, good (k % 72) a ((k / 72) % a.1) = true)) →
    (∀ x ∈ S, ∀ y ∈ S, x ≤ y → y-x < 179352694495375769399527421640) →
    S.card ≤ 8862288438406095978529305600 := by
  intro T good S mem span
  let bound := fun r : ℕ =>
    if (r % 12 = 5 ∨ r % 12 = 9 ∨ r % 12 = 11) then
      (T.map (fun a => ((List.range a.1).filter (good r a)).length)).prod else 0
  have total : ((List.range 72).map bound).sum = 8862288438406095978529305600 := by
    decide +kernel
  have period : 72 * (T.map Prod.fst).prod = 179352694495375769399527421640 := by
    decide +kernel
  have pair : T.Pairwise (fun a b => Nat.Coprime a.1 b.1) := by decide +kernel
  have pos : (T.all fun a => decide (0 < a.1)) = true := by decide +kernel
  rw [← total]
  refine bucket_count (T.map Prod.fst).prod bound S ?_ ?_
  · rw [period]
    exact span
  intro r hr U hU hspan
  unfold bound
  split
  · refine crt_count T (good r) (fun a ha => of_decide_eq_true (List.all_eq_true.mp pos a ha))
      pair U ?_ hspan
    intro u hu a ha
    have g := (mem _ (hU u hu)).2 a ha
    rw [show (r + 72*u) % 72 = r by omega, show (r + 72*u) / 72 = u by omega] at g
    exact g
  · have emp : U = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u hu
      have := (mem _ (hU u hu)).1
      omega
    simp [emp]

def H1 : Prop :=
  let T : List (ℕ × ℕ) :=
    [(1, 629), (5, 451), (11, 23), (13, 27437411), (17, 14111), (23, 21643829),
     (29, 59), (43, 74563), (59, 1063), (61, 262823747), (67, 3217), (71, 620771603),
     (73, 128627), (79, 451091), (83, 166499), (89, 179), (97, 3881),
     (101, 21007709837038391)]
  let good := fun (r : ℕ) (a : ℕ × ℕ) (j : ℕ) =>
    let z := 2 ^ (r + 72*j)
    decide (Nat.gcd ((z + a.2 - (9 % a.2)) * (z + 5)) a.2 = 1)
  ∀ k : ℕ, (k % 12 = 5 ∨ k % 12 = 9 ∨ k % 12 = 11) →
    (2^k - 9).Prime → (2^k + 5).Prime →
    k = 5 ∨ k = 11 ∨ ∀ a ∈ T, good (k % 72) a ((k / 72) % a.1) = true

theorem H1_holds : H1 := by
  unfold H1
  intro T good k hr hp hq
  by_cases e : k = 5
  · exact Or.inl e
  right
  by_cases f : k = 11
  · exact Or.inl f
  right
  have large : 55 ≤ k := by
    by_contra! h
    have small : ∀ i : Fin 55, let n := i.val
        (n % 12 = 5 ∨ n % 12 = 9 ∨ n % 12 = 11) → n ≠ 5 → n ≠ 11 →
        [11,23,53,17,251,41,37,57719,439].any (fun d =>
          decide (1 < d ∧ d < 2^n - 9 ∧ (d ∣ 2^n - 9 ∨ d ∣ 2^n + 5))) = true := by
      decide +kernel
    obtain ⟨d, _, hd⟩ := List.any_eq_true.mp (small ⟨k, h⟩ hr e f)
    rcases of_decide_eq_true hd with ⟨hl, hu, hdiv | hdiv⟩
    · change d < 2^k - 9 at hu
      rcases (Nat.dvd_prime hp).mp hdiv with h1 | h2 <;> omega
    · change d < 2^k - 9 at hu
      rcases (Nat.dvd_prime hq).mp hdiv with h1 | h2 <;> omega
  have periods : (T.all fun a => decide (0 < a.1 ∧ 0 < a.2 ∧ a.2 + 9 < 2^55 ∧
      2^(72*a.1) % a.2 = 1 % a.2)) = true := by decide +kernel
  intro a ha
  obtain ⟨hd, hm, big, per⟩ := of_decide_eq_true (List.all_eq_true.mp periods a ha)
  exact decide_eq_true (sieve_pass hd hm
    (big.trans_le (Nat.pow_le_pow_right (by decide) large)) per hp hq)

-- The bound holds on every translate of the period, excluding only the two exceptions.
theorem window (S : Finset ℕ)
    (h : ∀ k ∈ S, (k % 12 = 5 ∨ k % 12 = 9 ∨ k % 12 = 11) ∧
      (2^k - 9).Prime ∧ (2^k + 5).Prime ∧ k ≠ 5 ∧ k ≠ 11)
    (span : ∀ x ∈ S, ∀ y ∈ S, x ≤ y → y-x < 179352694495375769399527421640) :
    S.card ≤ 8862288438406095978529305600 := by
  refine sieve_bound S ?_ span
  intro k hk
  obtain ⟨hr, hp, hq, hn, hm⟩ := h k hk
  exact ⟨hr, ((H1_holds k hr hp hq).resolve_left hn).resolve_left hm⟩

def H2 : Prop :=
  let T : List (ℕ × ℕ) :=
    [(1, 629), (5, 451), (11, 23), (13, 27437411), (17, 14111), (23, 21643829),
     (29, 59), (43, 74563), (59, 1063), (61, 262823747), (67, 3217), (71, 620771603),
     (73, 128627), (79, 451091), (83, 166499), (89, 179), (97, 3881),
     (101, 21007709837038391)]
  let good := fun (r : ℕ) (a : ℕ × ℕ) (j : ℕ) =>
    let z := 2 ^ (r + 72*j)
    decide (Nat.gcd ((z + a.2 - (9 % a.2)) * (z + 5)) a.2 = 1)
  {k : ℕ | (k % 12 = 5 ∨ k % 12 = 9 ∨ k % 12 = 11) ∧
    (∀ a ∈ T, good (k % 72) a ((k / 72) % a.1) = true) ∧
    (2^k - 9).Prime ∧ (2^k + 5).Prime}.Finite

theorem main : H1 → H2 → OMA.R_oeis_a222424_R1.H3 := by
  intro low high
  unfold H2 at high
  apply ((Set.finite_singleton 5).union ((Set.finite_singleton 11).union high)).subset
  rintro k ⟨hr, hp, hq⟩
  rcases low k hr hp hq with e | e | pass
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr ⟨hr, pass, hp, hq⟩)

end OMA.R_oeis_a222424_R1_H3_R2
