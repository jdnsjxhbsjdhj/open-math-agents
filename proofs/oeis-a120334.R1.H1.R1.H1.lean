import OMAReductions.R_oeis_a120334_R1_H1_R1

namespace OEISA120334H1

private def modPowTR (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc % m
  | f + 1, base, exp, acc =>
    if exp = 0 then acc % m
    else
      let acc' := if exp % 2 = 1 then acc * base % m else acc
      modPowTR m f (base * base % m) (exp / 2) acc'

private lemma modPowTR_spec (m : ℕ) :
    ∀ (f base exp acc : ℕ), exp < 2 ^ f →
      modPowTR m f base exp acc = acc * base ^ exp % m
  | 0, base, exp, acc, h => by
    have he : exp = 0 := by simpa using h
    subst he
    simp [modPowTR]
  | f + 1, base, exp, acc, h => by
    unfold modPowTR
    by_cases he : exp = 0
    · subst he
      simp
    · simp only [he, ite_false]
      have hdiv : exp / 2 < 2 ^ f := by
        have : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
        omega
      rw [modPowTR_spec m f (base * base % m) (exp / 2) _ hdiv]
      have hpow_mod : (base * base % m) ^ (exp / 2) % m = (base ^ 2) ^ (exp / 2) % m := by
        rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, sq]
      rw [Nat.mul_mod, hpow_mod, ← Nat.mul_mod, ← pow_mul]
      by_cases hodd : exp % 2 = 1
      · simp only [hodd, ite_true]
        rw [Nat.mul_mod (acc * base % m), Nat.mod_mod, ← Nat.mul_mod,
          mul_assoc, ← pow_succ', show 2 * (exp / 2) + 1 = exp by omega]
      · simp only [hodd, ite_false]
        rw [show 2 * (exp / 2) = exp by omega]

private lemma pow_mod_eq_modPowTR (m f a exp : ℕ) (h : exp < 2 ^ f) :
    a ^ exp % m = modPowTR m f a exp 1 := by
  rw [modPowTR_spec m f a exp 1 h, one_mul]

private def powSqMod (m : ℕ) : ℕ → ℕ → ℕ
  | 0, base => base % m
  | k + 1, base => powSqMod m k (base * base % m)

private lemma powSqMod_spec (m : ℕ) :
    ∀ (k base : ℕ), powSqMod m k base = base ^ (2 ^ k) % m
  | 0, base => by simp [powSqMod]
  | k + 1, base => by
    unfold powSqMod
    rw [powSqMod_spec m k (base * base % m), Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod,
      ← sq, ← pow_mul, ← pow_succ']

private def modPowChunk3 (m a b1 b2 e : ℕ) : ℕ :=
  let B := 2 ^ 42
  let e0 := e % B
  let t := e / B
  let e1 := t % B
  let e2 := t / B
  let r0 := modPowTR m 42 a e0 1
  let r1 := modPowTR m 42 b1 e1 1
  let r2 := modPowTR m 42 b2 e2 1
  r0 * r1 % m * r2 % m

private lemma modPowChunk3_spec (m a b1 b2 e : ℕ)
    (he : e < 2 ^ 126)
    (hb1 : a ^ (2 ^ 42) % m = b1)
    (hb2 : b1 ^ (2 ^ 42) % m = b2) :
    a ^ e % m = modPowChunk3 m a b1 b2 e := by
  unfold modPowChunk3
  set B := 2 ^ 42 with hB_def
  have hBpos : 0 < B := by positivity
  have he0 : e % B < B := Nat.mod_lt e hBpos
  have he1 : (e / B) % B < B := Nat.mod_lt (e / B) hBpos
  have he2 : (e / B) / B < B := by
    rw [Nat.div_div_eq_div_mul]
    have hmul : B * (B * B) = 2 ^ 126 := by rw [hB_def]; norm_num
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    rwa [hmul]
  have hsplit : e = e % B + B * ((e / B) % B + B * ((e / B) / B)) := by
    have h1 : e = e % B + B * (e / B) := (Nat.mod_add_div e B).symm
    have h2 : e / B = (e / B) % B + B * ((e / B) / B) := (Nat.mod_add_div (e / B) B).symm
    omega
  have hb2' : (a ^ B) ^ B % m = b2 := by
    rw [Nat.pow_mod (a ^ B) B m, hb1, hb2]
  have hterm0 : modPowTR m 42 a (e % B) 1 = a ^ (e % B) % m :=
    (pow_mod_eq_modPowTR m 42 a (e % B) he0).symm
  have hterm1 : modPowTR m 42 b1 ((e / B) % B) 1 = (a ^ B) ^ ((e / B) % B) % m := by
    rw [← pow_mod_eq_modPowTR m 42 b1 ((e / B) % B) he1, ← hb1, ← Nat.pow_mod]
  have hterm2 : modPowTR m 42 b2 ((e / B) / B) 1 = ((a ^ B) ^ B) ^ ((e / B) / B) % m := by
    rw [← pow_mod_eq_modPowTR m 42 b2 ((e / B) / B) he2, ← hb2', ← Nat.pow_mod]
  dsimp only
  rw [hterm0, hterm1, hterm2]
  conv_lhs => rw [hsplit]
  rw [pow_add, pow_mul, pow_add, pow_mul]
  simp only [Nat.mul_mod_mod, Nat.mod_mul_mod, mul_assoc]

private lemma prime_mem_of_prod_eq {fs : List ℕ} {n q : ℕ}
    (hprod : fs.prod = n) (hfs : ∀ r ∈ fs, r.Prime) (hq : q.Prime) (hdvd : q ∣ n) :
    q ∈ fs := by
  rw [← hprod] at hdvd
  clear hprod
  induction fs with
  | nil => exact absurd hdvd hq.not_dvd_one
  | cons r rs ih =>
    simp only [List.prod_cons] at hdvd
    rcases hq.dvd_mul.mp hdvd with hr | hrs
    · have heq : q = r := (Nat.prime_dvd_prime_iff_eq hq (hfs r (by simp))).mp hr
      simp [heq]
    · exact List.mem_cons_of_mem r (ih (fun x hx => hfs x (by simp [hx])) hrs)

private lemma zmod_pow_eq_one_of_mod_eq_one {p a e : ℕ} (h : a ^ e % p = 1) :
    (a : ZMod p) ^ e = 1 := by
  rw [← Nat.cast_pow, ← ZMod.natCast_mod, h, Nat.cast_one]

private lemma zmod_pow_ne_one_of_mod_ne_one {p a e : ℕ} (hp : 1 < p)
    (h : a ^ e % p ≠ 1) : (a : ZMod p) ^ e ≠ 1 := by
  have : Fact (1 < p) := ⟨hp⟩
  rw [← Nat.cast_pow]
  intro heq
  have hval := congr_arg ZMod.val heq
  rw [ZMod.val_natCast, ZMod.val_one] at hval
  exact h hval

private lemma prime_of_lucas_list (p f a : ℕ) (fs qs : List ℕ)
    (hp : 1 < p) (hf : p - 1 < 2 ^ f)
    (hprod : fs.prod = p - 1)
    (hfs : ∀ r ∈ fs, r.Prime)
    (hsub : ∀ r ∈ fs, r ∈ qs)
    (ha : modPowTR p f a (p - 1) 1 = 1)
    (hd : ∀ q ∈ qs, modPowTR p f a ((p - 1) / q) 1 ≠ 1) : p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · exact zmod_pow_eq_one_of_mod_eq_one (by rw [pow_mod_eq_modPowTR p f a (p - 1) hf, ha])
  · intro q hq hdvd
    have hq_mem : q ∈ qs := hsub q (prime_mem_of_prod_eq hprod hfs hq hdvd)
    have hdiv_lt : (p - 1) / q < 2 ^ f := lt_of_le_of_lt (Nat.div_le_self _ _) hf
    apply zmod_pow_ne_one_of_mod_ne_one hp
    rw [pow_mod_eq_modPowTR p f a ((p - 1) / q) hdiv_lt]
    exact hd q hq_mem

private lemma prime_of_lucas_chunk3 (p a b1 b2 : ℕ) (fs qs : List ℕ)
    (hp : 1 < p) (hf : p - 1 < 2 ^ 126)
    (hb1 : a ^ (2 ^ 42) % p = b1)
    (hb2 : b1 ^ (2 ^ 42) % p = b2)
    (hprod : fs.prod = p - 1)
    (hfs : ∀ r ∈ fs, r.Prime)
    (hsub : ∀ r ∈ fs, r ∈ qs)
    (ha : modPowChunk3 p a b1 b2 (p - 1) = 1)
    (hd : ∀ q ∈ qs, modPowChunk3 p a b1 b2 ((p - 1) / q) ≠ 1) : p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · exact zmod_pow_eq_one_of_mod_eq_one
      (by rw [modPowChunk3_spec p a b1 b2 (p - 1) hf hb1 hb2, ha])
  · intro q hq hdvd
    have hq_mem : q ∈ qs := hsub q (prime_mem_of_prod_eq hprod hfs hq hdvd)
    have hdiv_lt : (p - 1) / q < 2 ^ 126 := lt_of_le_of_lt (Nat.div_le_self _ _) hf
    apply zmod_pow_ne_one_of_mod_ne_one hp
    rw [modPowChunk3_spec p a b1 b2 ((p - 1) / q) hdiv_lt hb1 hb2]
    exact hd q hq_mem

private lemma not_mersenne_of_factor (p f d : ℕ) (hf : p < 2 ^ f)
    (hd1 : 1 < d) (hd2 : d < 2 ^ p - 1)
    (hmod : modPowTR d f 2 p 1 = 1) : ¬ (2 ^ p - 1).Prime := by
  intro hp
  have hpow : 2 ^ p % d = 1 := by rw [pow_mod_eq_modPowTR d f 2 p hf, hmod]
  have h1le : 1 ≤ 2 ^ p := Nat.one_le_pow _ _ (by norm_num)
  have hmodeq : 1 ≡ 2 ^ p [MOD d] := by
    change 1 % d = 2 ^ p % d
    rw [Nat.mod_eq_of_lt hd1, hpow]
  have hdvd : d ∣ 2 ^ p - 1 := (Nat.modEq_iff_dvd' h1le).mp hmodeq
  rcases hp.eq_one_or_self_of_dvd d hdvd with h | h <;> omega

private lemma prime_W17 : ((2 ^ 17 + 1) / 3).Prime := by norm_num

private lemma prime_W19 : ((2 ^ 19 + 1) / 3).Prime := by norm_num

private lemma prime_W31 : ((2 ^ 31 + 1) / 3).Prime := by
  have hval : (2 ^ 31 + 1) / 3 = 715827883 := by norm_num
  rw [hval]
  let fs : List ℕ := [2, 3, 7, 11, 31, 151, 331]
  let qs : List ℕ := [2, 3, 7, 11, 31, 151, 331]
  refine prime_of_lucas_list 715827883 30 5 fs qs
    (by norm_num) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · intro r hr
    simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro q hq
    simp only [qs, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma prime_W61 : ((2 ^ 61 + 1) / 3).Prime := by
  have hval : (2 ^ 61 + 1) / 3 = 768614336404564651 := by norm_num
  rw [hval]
  let fs : List ℕ := [2, 3, 5, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321]
  let qs : List ℕ := [2, 3, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321]
  refine prime_of_lucas_list 768614336404564651 60 3 fs qs
    (by norm_num) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · intro r hr
    simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num
  · intro q hq
    simp only [qs, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide

private lemma prime_77158673929 : Nat.Prime 77158673929 := by
  let fs : List ℕ := [2, 2, 2, 3, 3, 3, 7, 73, 699053]
  let qs : List ℕ := [2, 3, 7, 73, 699053]
  refine prime_of_lucas_list 77158673929 37 11 fs qs
    (by norm_num) (by norm_num) (by decide) ?_ (by decide) (by decide) ?_
  · intro r hr
    simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num
  · intro q hq
    simp only [qs, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      decide

private lemma prime_W127 : ((2 ^ 127 + 1) / 3).Prime := by
  have hval : (2 ^ 127 + 1) / 3 = 56713727820156410577229101238628035243 := by norm_num
  rw [hval]
  let p := 56713727820156410577229101238628035243
  let b1 := 51460976065895169157404081057400162056
  let b2 := 6024950580455806465507155500797199773
  have hb1 : 3 ^ (2 ^ 42) % p = b1 := by
    rw [← powSqMod_spec p 42 3]
    decide
  have hb2 : b1 ^ (2 ^ 42) % p = b2 := by
    rw [← powSqMod_spec p 42 b1]
    decide
  let fs : List ℕ := [2, 3, 3, 7, 7, 19, 43, 73, 127, 337, 5419, 92737, 649657, 77158673929]
  let qs : List ℕ := [2, 3, 7, 19, 43, 73, 127, 337, 5419, 92737, 649657, 77158673929]
  refine prime_of_lucas_chunk3 p 3 b1 b2 fs qs
    (by norm_num) (by norm_num) hb1 hb2 (by decide) ?_ (by decide) (by decide) ?_
  · intro r hr
    simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_77158673929
  · intro q hq
    simp only [qs, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide

private lemma not_mersenne_67 : ¬ (2 ^ 67 - 1).Prime :=
  not_mersenne_of_factor 67 7 193707721 (by norm_num) (by norm_num) (by norm_num) (by decide)

private lemma not_mersenne_257 : ¬ (2 ^ 257 - 1).Prime := by
  have hd2 : 535006138814359 < 2 ^ 257 - 1 := by
    calc 535006138814359 < 2 ^ 60 - 1 := by norm_num
      _ ≤ 2 ^ 257 - 1 := Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) (by norm_num)) 1
  exact not_mersenne_of_factor 257 9 535006138814359 (by norm_num) (by norm_num) hd2 (by decide)

private lemma near_power_prime_cases (p : ℕ) (hlo : 17 ≤ p) (hhi : p ≤ 317) (hp : p.Prime)
    (hnp : OMA.S_oeis_a120334.IsNearPower p) :
    p = 17 ∨ p = 19 ∨ p = 31 ∨ p = 61 ∨ p = 67 ∨ p = 127 ∨ p = 257 := by
  rcases hnp with ⟨k, hk0, h | h | h | h⟩
  · have hkle : k ≤ 8 := by
      by_contra hgt
      have h9 : 9 ≤ k := by omega
      have hpow : 2 ^ 9 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h9
      omega
    interval_cases k <;> norm_num at h hlo hhi hp <;> first | omega | (subst h; norm_num at hp)
  · have hkle : k ≤ 8 := by
      by_contra hgt
      have h9 : 9 ≤ k := by omega
      have hpow : 2 ^ 9 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h9
      omega
    interval_cases k <;> norm_num at h hlo hhi hp <;> first | omega | (subst h; norm_num at hp)
  · have hkle : k ≤ 4 := by
      by_contra hgt
      have h5 : 5 ≤ k := by omega
      have hpow : 4 ^ 5 ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) h5
      omega
    interval_cases k <;> norm_num at h hlo hhi hp <;> first | omega | (subst h; norm_num at hp)
  · have hkle : k ≤ 4 := by
      by_contra hgt
      have h5 : 5 ≤ k := by omega
      have hpow : 4 ^ 5 ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) h5
      omega
    interval_cases k <;> norm_num at h hlo hhi hp <;> first | omega | (subst h; norm_num at hp)

end OEISA120334H1

theorem OMA.solution : OMA.R_oeis_a120334_R1_H1_R1.H1 := by
  intro p hlo hhi hp hnp hm
  rcases OEISA120334H1.near_power_prime_cases p hlo hhi hp hnp with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OEISA120334H1.prime_W17
  · exact OEISA120334H1.prime_W19
  · exact OEISA120334H1.prime_W31
  · exact OEISA120334H1.prime_W61
  · exact absurd hm OEISA120334H1.not_mersenne_67
  · exact OEISA120334H1.prime_W127
  · exact absurd hm OEISA120334H1.not_mersenne_257
