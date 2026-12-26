import OMAReductions.R_mo_26720_R1


private lemma odd_prime_ge_three {p : ℕ} (hp : p.Prime) (ho : Odd p) : 3 ≤ p := by
  have h2 : 2 ≤ p := hp.two_le
  rcases ho with ⟨k, rfl⟩
  omega

private lemma sub_self_dvd_pow_sub {x : ℕ} {k : ℕ} (hk : 1 < k) :
    (x : ℤ) ∣ ((x : ℤ) ^ k - (x : ℤ)) := by
  refine ⟨(x : ℤ) ^ (k - 1) - 1, ?_⟩
  have hk1 : k = (k - 1) + 1 := by omega
  conv_lhs => rw [hk1, pow_succ']
  ring

theorem OMA.solution : OMA.R_mo_26720_R1.H1 := by
  intro a b c l m n ha hb hc hoa hob hoc hl hm hn he1 he2
  have he1z : (a : ℤ) + (b : ℤ) ^ m = (b : ℤ) + (c : ℤ) ^ n := by exact_mod_cast he1
  have he2z : (b : ℤ) + (c : ℤ) ^ n = (c : ℤ) + (a : ℤ) ^ l := by exact_mod_cast he2
  refine ⟨odd_prime_ge_three ha hoa, odd_prime_ge_three hb hob, odd_prime_ge_three hc hoc, ?_, ?_, ?_⟩
  · have hrew : (b : ℤ) ^ m - (c : ℤ) = (a : ℤ) ^ l - (a : ℤ) := by linarith
    rw [hrew]
    exact sub_self_dvd_pow_sub hl
  · have hrew : (c : ℤ) ^ n - (a : ℤ) = (b : ℤ) ^ m - (b : ℤ) := by linarith
    rw [hrew]
    exact sub_self_dvd_pow_sub hm
  · have hrew : (a : ℤ) ^ l - (b : ℤ) = (c : ℤ) ^ n - (c : ℤ) := by linarith
    rw [hrew]
    exact sub_self_dvd_pow_sub hn
