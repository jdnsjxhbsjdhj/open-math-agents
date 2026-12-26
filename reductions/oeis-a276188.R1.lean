import OMAStatements.S_oeis_a276188

-- Reduction oeis-a276188.R1.
-- Credit: @kimihiro64

open OMA.S_oeis_a276188

namespace OMA.R_oeis_a276188_R1

private theorem square_of_odd_card (n : ℕ) : Odd n.divisors.card → ∃ u : ℕ, n = u^2 := by
  classical
  refine Nat.recOnPrimeCoprime ?_ ?_ ?_ n
  · simp
  · intro p a hp ho
    rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range] at ho
    obtain ⟨t,ht⟩ := ho
    refine ⟨p^t,?_⟩
    rw [← pow_mul, show a = t*2 by omega]
  · intro a b _ _ hc ha hb hh
    rw [hc.card_divisors_mul] at hh
    obtain ⟨h1,h2⟩ := Nat.odd_mul.mp hh
    obtain ⟨u,rfl⟩ := ha h1
    obtain ⟨v,rfl⟩ := hb h2
    exact ⟨u*v, (mul_pow u v 2).symm⟩

private theorem odd_count_eq {a u : ℕ} (hu : Odd u) :
    oddDivCount (2^a*u) = u.divisors.card := by
  have hu0 : 0 < u := by obtain ⟨w,hw⟩ := hu; omega
  have hv0 : 0 < (2:ℕ)^a := by positivity
  unfold oddDivCount
  congr 1
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd,_⟩,hdo⟩
    exact ⟨(hdo.coprime_two_right.pow_right a).dvd_of_dvd_mul_left hd, hu0.ne'⟩
  · rintro ⟨hd,_⟩
    have hdo : Odd d := by
      obtain ⟨q,hq⟩ := hd
      rw [hq] at hu
      exact (Nat.odd_mul.mp hu).1
    exact ⟨⟨dvd_mul_of_dvd_right hd _, (Nat.mul_pos hv0 hu0).ne'⟩,hdo⟩

private theorem split_odd_square {m : ℕ} (hm : 0 < m) (h : Odd (oddDivCount m)) :
    ∃ a u : ℕ, Odd u ∧ m = 2^a*u^2 ∧ oddDivCount m = (u^2).divisors.card := by
  obtain ⟨a,d,hd,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm.ne'
  have hc := odd_count_eq (a:=a) hd
  rw [hc] at h
  obtain ⟨u,rfl⟩ := square_of_odd_card d h
  have hu : Odd u := (Nat.odd_mul.mp (by simpa only [pow_two] using hd)).1
  exact ⟨a,u,hu,rfl,hc⟩

private theorem odd_square_mod_eight {u : ℕ} (hu : Odd u) : u^2 % 8 = 1 := by
  have h : ∀ v : Fin 8, v.val % 2 = 1 → v.val^2 % 8 = 1 := by decide +kernel
  rw [Nat.pow_mod]
  apply h ⟨u%8, Nat.mod_lt _ (by decide)⟩
  change (u%8)%2=1
  rw [Nat.mod_mod_of_dvd _ (by decide : (2:ℕ) ∣ 8)]
  exact Nat.odd_iff.mp hu

private theorem square_mod_three (u : ℕ) : u^2%3=0 ∨ u^2%3=1 := by
  have h : ∀ v : Fin 3, v.val^2%3=0 ∨ v.val^2%3=1 := by decide +kernel
  rw [Nat.pow_mod]
  exact h ⟨u%3,Nat.mod_lt _ (by decide)⟩

private theorem factor_le_one {a u : ℕ} (_hu : Odd u) (h : ¬4 ∣ 2^a*u^2) : a ≤ 1 := by
  by_contra! hn
  apply h
  have h4 : 4 ∣ (2:ℕ)^a := pow_dvd_pow _ (by omega : 2 ≤ a)
  exact h4.trans (dvd_mul_right _ _)

private theorem exp_at_least_four {a u : ℕ} (hu : Odd u) (h : (2^a*u^2)%16=0) :
    4 ≤ a := by
  have h8 := odd_square_mod_eight hu
  by_contra! ha
  interval_cases a <;> norm_num at h <;> omega

private theorem exp_exact_two {a u : ℕ} (hu : Odd u) (h : (2^a*u^2)%8=4) :
    a = 2 := by
  have h8 := odd_square_mod_eight hu
  have hlt : a < 3 := by
    by_contra! ha
    have hd : 8 ∣ (2:ℕ)^a := pow_dvd_pow _ ha
    have hd' := Nat.dvd_iff_mod_eq_zero.mp (hd.trans (dvd_mul_right (2^a) (u^2)))
    omega
  interval_cases a <;> norm_num at h <;> omega

private theorem gap_one_impossible {u v : ℕ} (hu : 0 < u) (h : v^2=u^2+1) : False := by
  have hlt : u < v := by
    by_contra! hh
    have := Nat.pow_le_pow_left hh 2
    omega
  have hh := Nat.pow_le_pow_left (show u+1 ≤ v by omega) 2
  nlinarith

/-- The positive Pell branch, with even two-adic exponent and excluded zero class modulo 3. -/
def H1 : Prop := {k : ℕ | k % 16 = 1 ∧ k % 3 ≠ 0 ∧
  ∃ e u v : ℕ, 2 ≤ e ∧ Odd u ∧ Odd v ∧ 1 < u ∧
    k + 1 = 2*v^2 ∧ v^2 = 2^(2*e-1)*u^2+1 ∧
    (u^2).divisors.card = (v^2).divisors.card}.Finite

/-- The negative Pell branch beyond the one trivial equality of divisor counts. -/
def H2 : Prop := {k : ℕ | 3 < k ∧ k % 48 = 3 ∧
  ∃ u v : ℕ, Odd u ∧ Odd v ∧ k = 2*u^2+1 ∧ u^2+1 = 2*v^2 ∧
    (u^2).divisors.card = (v^2).divisors.card}.Finite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a276188.main := by
  intro hp hm
  have hfin := (hp.union hm).union (Set.finite_singleton 3)
  apply hfin.subset
  intro k hk
  change 1 < k ∧ Odd (oddDivCount (k-1)) ∧ oddDivCount (k-1)=oddDivCount (k+1) at hk
  obtain ⟨hk,ho,he⟩ := hk
  obtain ⟨a,u,hu,hku,hcu⟩ := split_odd_square (by omega : 0 < k-1) ho
  obtain ⟨b,v,hv,hkv,hcv⟩ := split_odd_square (by omega : 0 < k+1) (he ▸ ho)
  have hcard : (u^2).divisors.card = (v^2).divisors.card := hcu.symm.trans (he.trans hcv)
  have hu8 := odd_square_mod_eight hu
  have hv8 := odd_square_mod_eight hv
  have hu0 : 0 < u := by obtain ⟨t,ht⟩ := hu; omega
  have hv0 : 0 < v := by obtain ⟨t,ht⟩ := hv; omega
  have ha : 0 < a := by
    by_contra! ha
    have ha' : a = 0 := by omega
    subst a
    simp only [pow_zero,one_mul] at hku
    by_cases hb : b = 0
    · subst b
      simp only [pow_zero,one_mul] at hkv
      omega
    · obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb
      rw [pow_succ', Nat.mul_assoc] at hkv
      omega
  have hb : 0 < b := by
    by_contra! hb
    have hb' : b = 0 := by omega
    subst b
    simp only [pow_zero,one_mul] at hkv
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    rw [pow_succ', Nat.mul_assoc] at hku
    omega
  by_cases h4 : 4 ∣ k-1
  · have hn4 : ¬4 ∣ k+1 := by omega
    have hb1 : b = 1 := by
      apply le_antisymm _ hb
      exact factor_le_one hv (by rwa [← hkv])
    subst b
    norm_num at hkv
    have hk16 : k%16=1 := by omega
    have hk3 : k%3≠0 := by have := square_mod_three v; omega
    have ha4 : 4 ≤ a := exp_at_least_four hu (by omega)
    have hae : Even a := by
      rcases Nat.even_or_odd a with heven|hodd
      · exact heven
      · obtain ⟨j,hj⟩ := hodd
        have hmul : 2^a*u^2 = 2*(2^j*u)^2 := by
          rw [hj, pow_succ',show 2*j = j+j by omega,pow_add,mul_pow,pow_two (2^j)]
          ring
        rw [hmul] at hku
        exact (gap_one_impossible (u:=2^j*u) (v:=v) (by positivity) (by omega)).elim
    obtain ⟨e,he'⟩ := hae
    have he2 : 2 ≤ e := by omega
    have heq : v^2 = 2^(2*e-1)*u^2+1 := by
      have hr : a = (2*e-1)+1 := by omega
      rw [hr,pow_succ', Nat.mul_assoc] at hku
      omega
    have hu1 : 1 < u := by
      by_contra! hh
      have eu : u = 1 := by omega
      subst u
      rw [one_pow, Nat.divisors_one, Finset.card_singleton] at hcard
      have hv1 : v^2 = 1 := by
        have h := (ArithmeticFunction.sigma_eq_one_iff 0 (v^2)).mp
          (by rw [ArithmeticFunction.sigma_zero_apply,hcard])
        exact h
      omega
    exact Or.inl (Or.inl ⟨hk16,hk3,e,u,v,he2,hu,hv,hu1,hkv,heq,hcard⟩)
  · have ha1 : a = 1 := by
      apply le_antisymm _ ha
      exact factor_le_one hu (by rwa [← hku])
    subst a
    norm_num at hku
    have hk16 : k%16=3 := by omega
    have hB : b = 2 := exp_exact_two hv (by omega)
    subst b
    norm_num at hkv
    have heq : u^2+1=2*v^2 := by omega
    have hk48 : k%48=3 := by
      have hU := square_mod_three u
      have hV := square_mod_three v
      omega
    by_cases hsmall : k=3
    · exact Or.inr hsmall
    · exact Or.inl (Or.inr ⟨by omega,hk48,u,v,hu,hv,by omega,heq,hcard⟩)

end OMA.R_oeis_a276188_R1

