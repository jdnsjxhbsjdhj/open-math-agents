import OMAReductions.R_Erdos821_erdos_821_variants_lichtman_R3

-- Credit: @GusEllerm

/-! Credit: @bigdegenenergy. -/

open Nat Finset
open scoped BigOperators

private theorem shifted_prod_totient (t : Finset ℕ) (ht : ∀ p ∈ t, p.Prime) :
    (∏ p ∈ t, p).totient = ∏ p ∈ t, (p - 1) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert p t hp ih =>
    have hp' := ht p (mem_insert_self _ _)
    have ht' : ∀ q ∈ t, q.Prime := fun q hq => ht q (mem_insert_of_mem hq)
    have h0 : (∏ q ∈ t, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (ht' q hq).ne_zero
    have hnd : ¬p ∣ ∏ q ∈ t, q := by
      intro hd
      have hm := (Nat.mem_primeFactors_of_ne_zero h0).2 ⟨hp', hd⟩
      rw [Nat.primeFactors_prod ht'] at hm
      exact hp hm
    rw [Finset.prod_insert hp, Finset.prod_insert hp, Nat.totient_mul_of_prime_of_not_dvd hp' hnd, ih ht']

private theorem finite_totient_fiber (n : ℕ) : {m : ℕ | m.totient = n}.Finite := by
  refine (Set.finite_Iic (a := n * (n + 1) ^ (n + 2))).subset ?_
  intro m hm
  change m.totient = n at hm
  change m ≤ n * (n + 1) ^ (n + 2)
  by_cases h0 : m = 0
  · simp [h0]
  have hn : 0 < n := hm ▸ Nat.totient_pos.mpr (Nat.pos_of_ne_zero h0)
  have hpbound : ∀ p ∈ m.primeFactors, p ≤ n + 1 := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)
    rw [Nat.totient_prime hpp, hm] at hd
    have := Nat.le_of_dvd hn hd
    omega
  have hcard : m.primeFactors.card ≤ n + 2 := by
    simpa using Finset.card_le_card (t := Finset.range (n + 2))
      (fun p hp => Finset.mem_range.mpr (by have := hpbound p hp; omega))
  calc
    m ≤ m * (∏ p ∈ m.primeFactors, (p - 1)) := by
      simpa using Nat.mul_le_mul_left m (Finset.one_le_prod' fun p hp => by
        have := (Nat.prime_of_mem_primeFactors hp).two_le
        omega)
    _ = n * (∏ p ∈ m.primeFactors, p) := hm ▸ (Nat.totient_mul_prod_primeFactors m).symm
    _ ≤ n * (n + 1) ^ (n + 2) := by
      apply Nat.mul_le_mul_left
      calc
        (∏ p ∈ m.primeFactors, p) ≤ ∏ _p ∈ m.primeFactors, (n + 1) := Finset.prod_le_prod' hpbound
        _ = (n + 1) ^ m.primeFactors.card := by rw [Finset.prod_const]
        _ ≤ (n + 1) ^ (n + 2) := Nat.pow_le_pow_right (by omega) hcard

private theorem card_of_bounded_factorizations (u : Finset ℕ) (b y : ℕ)
    (h : ∀ n ∈ u, n ≠ 0 ∧ (∀ q, n.factorization q ≤ b) ∧ ∀ q ∈ n.primeFactors, q ≤ y) :
    u.card ≤ (b + 1) ^ (y + 1) := by
  let f : u → Fin (y + 1) → Fin (b + 1) := fun n q =>
    ⟨(n : ℕ).factorization q, Nat.lt_succ_of_le ((h n n.property).2.1 q)⟩
  have hf : Function.Injective f := by
    intro a d had
    apply Subtype.ext
    have he : (a : ℕ).factorization = (d : ℕ).factorization := by
      ext q
      by_cases hq : q < y + 1
      · exact congrArg Fin.val (congrFun had ⟨q, hq⟩)
      · have hz (n : u) : (n : ℕ).factorization q = 0 := by
          apply Finsupp.notMem_support_iff.mp
          intro hmem
          have := (h n n.property).2.2 q (by simpa using hmem)
          omega
        rw [hz a, hz d]
    rw [← Nat.prod_factorization_pow_eq_self (h a a.property).1, he,
      Nat.prod_factorization_pow_eq_self (h d d.property).1]
  simpa [f, Fintype.card_pi_const] using Fintype.card_le_of_injective f hf

 theorem OMA.solution : OMA.R_Erdos821_erdos_821_variants_lichtman_R3.H2 := by
  classical
  intro s x y k hk hs
  let T := s.powersetCard k
  let P : Finset ℕ → ℕ := fun t => ∏ p ∈ t, p
  let F : Finset ℕ → ℕ := fun t => ∏ p ∈ t, (p - 1)
  have ht {t : Finset ℕ} (ht : t ∈ T) : t ⊆ s ∧ t.card = k := Finset.mem_powersetCard.mp ht
  have hne : T.Nonempty := Finset.powersetCard_nonempty.mpr hk
  have hpos {t : Finset ℕ} (ht' : t ∈ T) {p : ℕ} (hp : p ∈ t) : p - 1 ≠ 0 := by
    have := (hs p ((ht ht').1 hp)).2.1
    omega
  have hbounds {t : Finset ℕ} (ht' : t ∈ T) : 2 ^ k ≤ F t ∧ F t ≤ x ^ k := by
    have hconst (a : ℕ) : (∏ _p ∈ t, a) = a ^ k := by rw [Finset.prod_const, (ht ht').2]
    constructor
    · rw [← hconst 2]
      exact Finset.prod_le_prod' fun p hp => by have := (hs p ((ht ht').1 hp)).2.1; omega
    · rw [← hconst x]
      exact Finset.prod_le_prod' fun p hp => (Nat.sub_le _ _).trans (hs p ((ht ht').1 hp)).2.2.1
  have hcard : (T.image F).card ≤ (k * x + 1) ^ (y + 1) := by
    apply card_of_bounded_factorizations
    intro n hn
    obtain ⟨t, ht', rfl⟩ := Finset.mem_image.mp hn
    have hfact (q : ℕ) : (F t).factorization q = ∑ p ∈ t, (p - 1).factorization q :=
      Nat.factorization_prod_apply (fun _ hp => hpos ht' hp)
    refine ⟨Finset.prod_ne_zero_iff.mpr (fun _ hp => hpos ht' hp), ?_, ?_⟩
    · intro q
      rw [hfact]
      calc
        _ ≤ ∑ _p ∈ t, x := Finset.sum_le_sum fun p hp =>
          (Nat.factorization_lt q (hpos ht' hp)).le.trans ((Nat.sub_le _ _).trans (hs p ((ht ht').1 hp)).2.2.1)
        _ = k * x := by simp [Finset.sum_const, (ht ht').2, nsmul_eq_mul]
    · intro q hq
      by_contra! hh
      have hz : (F t).factorization q = 0 := by
        rw [hfact]
        apply Finset.sum_eq_zero
        intro p hp
        apply Finsupp.notMem_support_iff.mp
        intro hm
        exact (not_le_of_gt hh) ((hs p ((ht ht').1 hp)).2.2.2 q (by simpa using hm))
      exact (Finsupp.mem_support_iff.mp (show q ∈ (F t).factorization.support from hq)) hz
  have hP : Set.InjOn P (T : Set (Finset ℕ)) := by
    intro t ht' u hu' he
    change t ∈ T at ht'
    change u ∈ T at hu'
    have hprime {v : Finset ℕ} (hv : v ∈ T) : (P v).primeFactors = v :=
      Nat.primeFactors_prod fun p hp => (hs p ((ht hv).1 hp)).1
    rw [← hprime ht', he, hprime hu']
  have hfiber (n : ℕ) : (T.filter (fun t => F t = n)).card ≤ Erdos821.g n := by
    let U := T.filter (fun t => F t = n)
    have hsub : (U : Set (Finset ℕ)) ⊆ T := fun _ hu => (Finset.mem_filter.mp hu).1
    have hi := hP.mono hsub
    have hmap : (U.image P : Set ℕ) ⊆ {m : ℕ | m.totient = n} := by
      intro m hm
      obtain ⟨t, ht', rfl⟩ := Finset.mem_image.mp (show m ∈ U.image P from hm)
      obtain ⟨htT, htn⟩ := Finset.mem_filter.mp ht'
      change (P t).totient = n
      exact (shifted_prod_totient t fun p hp => (hs p ((ht htT).1 hp)).1).trans htn
    have hle := Set.ncard_le_ncard hmap (finite_totient_fiber n)
    rwa [Set.ncard_coe_finset, Finset.card_image_of_injOn hi] at hle
  obtain ⟨n, hn, hnmax⟩ := Finset.exists_max_image (T.image F) Erdos821.g (hne.image F)
  obtain ⟨t, ht', rfl⟩ := Finset.mem_image.mp hn
  refine ⟨F t, (hbounds ht').1, (hbounds ht').2, ?_⟩
  calc
    s.card.choose k = T.card := (Finset.card_powersetCard k s).symm
    _ ≤ Erdos821.g (F t) * (T.image F).card :=
      Finset.card_le_mul_card_image T _ fun a ha => (hfiber a).trans (hnmax a ha)
    _ ≤ (k * x + 1) ^ (y + 1) * Erdos821.g (F t) := by
      rw [mul_comm ((k * x + 1) ^ (y + 1))]
      exact Nat.mul_le_mul_left _ hcard
