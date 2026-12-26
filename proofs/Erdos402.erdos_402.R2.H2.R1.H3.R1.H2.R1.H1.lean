import OMAReductions.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1
-- Credit: @wholien. Cofactor uniqueness lemmas from @YevhenDiachenko0 (#28846).
-- Two coprime divisors s < t of α cannot both be this close when (N - α)^2 < α.
theorem e402c_close_aux (N α s t : ℕ) (hα : α < N) (hgap : (N - α) ^ 2 < α)
    (hle : s * t ≤ α) (hlt : s < t) (h1 : α * t < N * s) : False := by
  obtain ⟨δ, rfl⟩ : ∃ δ, N = α + δ := ⟨N - α, by omega⟩
  rw [Nat.add_sub_cancel_left] at hgap
  have hα0 : 0 < α := by
    rcases Nat.eq_zero_or_pos α with h | h
    · subst h; simp at hgap
    · exact h
  have ht0 : 0 < t := by omega
  have h6 : α * (s + 1) ≤ α * t := Nat.mul_le_mul_left α hlt
  have h7 : δ * (s + 1) ≤ δ * t := Nat.mul_le_mul_left δ hlt
  have hA : α + δ < δ * t := by nlinarith
  have hB : t * t < α + δ := by
    have h3 : α * t * t < (α + δ) * s * t := Nat.mul_lt_mul_of_pos_right h1 ht0
    have h4 : (α + δ) * s * t ≤ (α + δ) * α := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hle
    have h5 : α * (t * t) < α * (α + δ) := by nlinarith
    exact Nat.lt_of_mul_lt_mul_left h5
  have hC : (α + δ) * (α + δ) < (δ * t) * (δ * t) := Nat.mul_self_lt_mul_self hA
  have hD : δ * δ ≤ α := by nlinarith
  have hE : δ * δ * (t * t) ≤ α * (t * t) := Nat.mul_le_mul_right _ hD
  have hF : α * (t * t) < α * (α + δ) := Nat.mul_lt_mul_of_pos_left hB hα0
  have hG : α * (α + δ) ≤ (α + δ) * (α + δ) := Nat.mul_le_mul_right _ (by omega)
  nlinarith

theorem e402c_close (N α s t : ℕ) (hα : α < N) (hgap : (N - α) ^ 2 < α)
    (hs : s ∣ α) (ht : t ∣ α) (hco : Nat.Coprime s t)
    (h1 : α * t < N * s) (h2 : α * s < N * t) : s = 1 ∧ t = 1 := by
  have hα0 : 0 < α := by
    rcases Nat.eq_zero_or_pos α with h | h
    · subst h; simp at hgap
    · exact h
  have hle : s * t ≤ α := Nat.le_of_dvd hα0 (Nat.Coprime.mul_dvd_of_dvd_of_dvd hco hs ht)
  have hEq : s = t := by
    rcases Nat.lt_trichotomy s t with h | h | h
    · exact (e402c_close_aux N α s t hα hgap hle h h1).elim
    · exact h
    · exact (e402c_close_aux N α t s hα hgap (by rwa [Nat.mul_comm]) h h2).elim
  subst hEq
  have h1' : s = 1 := (Nat.coprime_self s).mp hco
  exact ⟨h1', h1'⟩

theorem e402c_gcd_dvd (u v x y : ℕ) (huv : Nat.Coprime u v) (hxy : Nat.Coprime x y) :
    Nat.gcd (u * x) (v * y) ∣ Nat.gcd u y * Nat.gcd x v := by
  have h := Nat.gcd_mul_right_dvd_mul_gcd (v * y) u x
  have e1 : Nat.gcd (v * y) u = Nat.gcd u y := by
    rw [Nat.gcd_comm]
    exact Nat.Coprime.gcd_mul_left_cancel_right y huv.symm
  have e2 : Nat.gcd (v * y) x = Nat.gcd x v := by
    rw [Nat.gcd_comm]
    exact Nat.Coprime.gcd_mul_right_cancel_right v hxy.symm
  rw [e1, e2] at h
  rw [Nat.gcd_comm (u * x) (v * y)]
  exact h

-- Two multipliers of the same reduced pair (u, v), written with coprime x, y.
theorem e402c_core (N u v x y : ℕ) (hx : 0 < x) (hy : 0 < y)
    (hxy : Nat.Coprime x y) (huv : Nat.Coprime u v)
    (hu : u < N) (hv : v < N) (gu : (N - u) ^ 2 < u) (gv : (N - v) ^ 2 < v)
    (hN : N < 2 * u ∨ N < 2 * v)
    (c1 : u * x < N * Nat.gcd (u * x) (v * y)) (c2 : v * y < N * Nat.gcd (u * x) (v * y))
    (c3 : v * x < N * Nat.gcd (v * x) (u * y)) (c4 : u * y < N * Nat.gcd (v * x) (u * y)) :
    x = 1 ∧ y = 1 := by
  have hu0 : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · subst h; simp at gu
    · exact h
  have hv0 : 0 < v := by
    rcases Nat.eq_zero_or_pos v with h | h
    · subst h; simp at gv
    · exact h
  have hs0 : 0 < Nat.gcd u y := Nat.gcd_pos_of_pos_left y hu0
  have hs'0 : 0 < Nat.gcd v y := Nat.gcd_pos_of_pos_left y hv0
  have ht0 : 0 < Nat.gcd x v := Nat.gcd_pos_of_pos_left v hx
  have ht'0 : 0 < Nat.gcd x u := Nat.gcd_pos_of_pos_left u hx
  have hG1 : Nat.gcd (u * x) (v * y) ≤ Nat.gcd u y * Nat.gcd x v :=
    Nat.le_of_dvd (Nat.mul_pos hs0 ht0) (e402c_gcd_dvd u v x y huv hxy)
  have hG2 : Nat.gcd (v * x) (u * y) ≤ Nat.gcd v y * Nat.gcd x u :=
    Nat.le_of_dvd (Nat.mul_pos hs'0 ht'0) (e402c_gcd_dvd v u x y huv.symm hxy)
  have hcx : Nat.Coprime (Nat.gcd x v) (Nat.gcd x u) :=
    Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right x v)
      (Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_right x u) huv.symm)
  have hxle : Nat.gcd x v * Nat.gcd x u ≤ x :=
    Nat.le_of_dvd hx
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcx (Nat.gcd_dvd_left x v) (Nat.gcd_dvd_left x u))
  have hcy : Nat.Coprime (Nat.gcd u y) (Nat.gcd v y) :=
    Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left u y)
      (Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_left v y) huv)
  have hyle : Nat.gcd u y * Nat.gcd v y ≤ y :=
    Nat.le_of_dvd hy
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcy (Nat.gcd_dvd_right u y) (Nat.gcd_dvd_right v y))
  have hco1 : Nat.Coprime (Nat.gcd u y) (Nat.gcd x u) :=
    Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right u y)
      (Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_left x u) hxy.symm)
  have hco2 : Nat.Coprime (Nat.gcd v y) (Nat.gcd x v) :=
    Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right v y)
      (Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_left x v) hxy.symm)
  have hsu : Nat.gcd u y ∣ u := Nat.gcd_dvd_left u y
  have ht'u : Nat.gcd x u ∣ u := Nat.gcd_dvd_right x u
  have hs'v : Nat.gcd v y ∣ v := Nat.gcd_dvd_left v y
  have htv : Nat.gcd x v ∣ v := Nat.gcd_dvd_right x v
  generalize Nat.gcd (u * x) (v * y) = G1 at c1 c2 hG1
  generalize Nat.gcd (v * x) (u * y) = G2 at c3 c4 hG2
  generalize Nat.gcd u y = s at hG1 hyle hco1 hsu hs0 hcy
  generalize Nat.gcd x u = t' at hG2 hxle hco1 ht'u ht'0 hcx
  generalize Nat.gcd v y = s' at hG2 hyle hco2 hs'v hs'0 hcy
  generalize Nat.gcd x v = t at hG1 hxle hco2 htv ht0 hcx
  have i : u * t' < N * s := by
    have a1 : u * (t * t') ≤ u * x := Nat.mul_le_mul_left u hxle
    have a2 : N * G1 ≤ N * (s * t) := Nat.mul_le_mul_left N hG1
    have a3 : (u * t') * t < (N * s) * t :=
      calc (u * t') * t = u * (t * t') := by ring
        _ ≤ u * x := a1
        _ < N * G1 := c1
        _ ≤ N * (s * t) := a2
        _ = (N * s) * t := by ring
    exact Nat.lt_of_mul_lt_mul_right a3
  have ii' : u * s < N * t' := by
    have a1 : u * (s * s') ≤ u * y := Nat.mul_le_mul_left u hyle
    have a2 : N * G2 ≤ N * (s' * t') := Nat.mul_le_mul_left N hG2
    have a3 : (u * s) * s' < (N * t') * s' :=
      calc (u * s) * s' = u * (s * s') := by ring
        _ ≤ u * y := a1
        _ < N * G2 := c4
        _ ≤ N * (s' * t') := a2
        _ = (N * t') * s' := by ring
    exact Nat.lt_of_mul_lt_mul_right a3
  obtain ⟨hs1, ht'1⟩ := e402c_close N u s t' hu gu hsu ht'u hco1 i ii'
  have i' : v * s' < N * t := by
    have a1 : v * (s * s') ≤ v * y := Nat.mul_le_mul_left v hyle
    have a2 : N * G1 ≤ N * (s * t) := Nat.mul_le_mul_left N hG1
    have a3 : (v * s') * s < (N * t) * s :=
      calc (v * s') * s = v * (s * s') := by ring
        _ ≤ v * y := a1
        _ < N * G1 := c2
        _ ≤ N * (s * t) := a2
        _ = (N * t) * s := by ring
    exact Nat.lt_of_mul_lt_mul_right a3
  have ii : v * t < N * s' := by
    have a1 : v * (t * t') ≤ v * x := Nat.mul_le_mul_left v hxle
    have a2 : N * G2 ≤ N * (s' * t') := Nat.mul_le_mul_left N hG2
    have a3 : (v * t) * t' < (N * s') * t' :=
      calc (v * t) * t' = v * (t * t') := by ring
        _ ≤ v * x := a1
        _ < N * G2 := c3
        _ ≤ N * (s' * t') := a2
        _ = (N * s') * t' := by ring
    exact Nat.lt_of_mul_lt_mul_right a3
  obtain ⟨hs'1, ht1⟩ := e402c_close N v s' t hv gv hs'v htv hco2 ii i'
  subst hs1 ht'1 hs'1 ht1
  have hG1' : G1 ≤ 1 := by simpa using hG1
  have hG2' : G2 ≤ 1 := by simpa using hG2
  have b1 : N * G1 ≤ N * 1 := Nat.mul_le_mul_left N hG1'
  have b2 : N * G2 ≤ N * 1 := Nat.mul_le_mul_left N hG2'
  have hx2 : x < 2 := by
    by_contra h
    have h2 : 2 ≤ x := by omega
    rcases hN with hN | hN
    · have := Nat.mul_le_mul_left u h2
      omega
    · have := Nat.mul_le_mul_left v h2
      omega
  have hy2 : y < 2 := by
    by_contra h
    have h2 : 2 ≤ y := by omega
    rcases hN with hN | hN
    · have := Nat.mul_le_mul_left u h2
      omega
    · have := Nat.mul_le_mul_left v h2
      omega
  exact ⟨by omega, by omega⟩

-- The same with arbitrary multipliers d, d'.
theorem e402c_mult (N u v d d' : ℕ) (hd : 0 < d) (hd' : 0 < d') (huv : Nat.Coprime u v)
    (hu : u < N) (hv : v < N) (gu : (N - u) ^ 2 < u) (gv : (N - v) ^ 2 < v)
    (hN : N < 2 * u ∨ N < 2 * v)
    (c1 : u * d < N * Nat.gcd (u * d) (v * d')) (c2 : v * d' < N * Nat.gcd (u * d) (v * d'))
    (c3 : v * d < N * Nat.gcd (v * d) (u * d')) (c4 : u * d' < N * Nat.gcd (v * d) (u * d')) :
    d = d' := by
  obtain ⟨x, y, hxy, hdx, hdy⟩ := Nat.exists_coprime d d'
  have hg : 0 < Nat.gcd d d' := Nat.gcd_pos_of_pos_left d' hd
  generalize Nat.gcd d d' = g at hdx hdy hg
  subst hdx hdy
  have hx : 0 < x := by
    rcases Nat.eq_zero_or_pos x with h | h
    · subst h; simp at hd
    · exact h
  have hy : 0 < y := by
    rcases Nat.eq_zero_or_pos y with h | h
    · subst h; simp at hd'
    · exact h
  have e1 : Nat.gcd (u * (x * g)) (v * (y * g)) = Nat.gcd (u * x) (v * y) * g := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.gcd_mul_right]
  have e2 : Nat.gcd (v * (x * g)) (u * (y * g)) = Nat.gcd (v * x) (u * y) * g := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.gcd_mul_right]
  rw [e1] at c1 c2
  rw [e2] at c3 c4
  have c1' : u * x < N * Nat.gcd (u * x) (v * y) := by
    have h : (u * x) * g < (N * Nat.gcd (u * x) (v * y)) * g := by
      rw [Nat.mul_assoc, Nat.mul_assoc]; exact c1
    exact Nat.lt_of_mul_lt_mul_right h
  have c2' : v * y < N * Nat.gcd (u * x) (v * y) := by
    have h : (v * y) * g < (N * Nat.gcd (u * x) (v * y)) * g := by
      rw [Nat.mul_assoc, Nat.mul_assoc]; exact c2
    exact Nat.lt_of_mul_lt_mul_right h
  have c3' : v * x < N * Nat.gcd (v * x) (u * y) := by
    have h : (v * x) * g < (N * Nat.gcd (v * x) (u * y)) * g := by
      rw [Nat.mul_assoc, Nat.mul_assoc]; exact c3
    exact Nat.lt_of_mul_lt_mul_right h
  have c4' : u * y < N * Nat.gcd (v * x) (u * y) := by
    have h : (u * y) * g < (N * Nat.gcd (v * x) (u * y)) * g := by
      rw [Nat.mul_assoc, Nat.mul_assoc]; exact c4
    exact Nat.lt_of_mul_lt_mul_right h
  obtain ⟨rfl, rfl⟩ := e402c_core N u v x y hx hy hxy huv hu hv gu gv hN c1' c2' c3' c4'
  rfl

private theorem chosen_prime : Nat.Prime 4439999999987 := by
  have hl : Nat.Prime 9758971 := by norm_num
  apply lucas_primality _ (2 : ZMod 4439999999987)
  · norm_num <;> reduce_mod_char
  intro q hq hd
  rw [show 4439999999987 - 1 = 2 * (109 * (2087 * 9758971)) by rfl,
    hq.dvd_mul, hq.dvd_mul, hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 109),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2087),
    Nat.prime_dvd_prime_iff_eq hq hl] at hd
  rcases hd with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide

open Finset

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1.H1 := by
  intro N hlo hhi A h0 _ _ hlt
  refine ⟨4439999999987, chosen_prime, by omega, by omega, ?_⟩
  have bound (a : ℕ) (ha : a ∈ A) (b : ℕ) (hb : b ∈ A) : a < N * a.gcd b :=
    (Nat.div_lt_iff_lt_mul (Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero fun h => h0 (h ▸ ha)))).mp
      (hlt a ha b hb)
  let f := fun z : ℕ × ℕ => z.1 / z.1.gcd z.2
  apply le_trans (b := (Ico (4439999999987 - N) N).card)
  · apply card_le_card_of_injOn f
    · rintro ⟨a,b⟩ hz
      obtain ⟨hab,hs⟩ := mem_filter.mp hz
      obtain ⟨ha,hb⟩ := mem_product.mp hab
      have hu := hlt a ha b hb
      have hv := hlt b hb a ha
      rw [Nat.gcd_comm b a] at hv
      change a / a.gcd b + b / a.gcd b = 4439999999987 at hs
      exact mem_Ico.mpr ⟨by change 4439999999987 - N ≤ a / a.gcd b; omega, hu⟩
    · rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
      obtain ⟨hab,hs⟩ := mem_filter.mp hab
      obtain ⟨hcd,ht⟩ := mem_filter.mp hcd
      obtain ⟨ha,hb⟩ := mem_product.mp hab
      obtain ⟨hc,hd⟩ := mem_product.mp hcd
      change a / a.gcd b = c / c.gcd d at he
      change a / a.gcd b + b / a.gcd b = 4439999999987 at hs
      change c / c.gcd d + d / c.gcd d = 4439999999987 at ht
      have he' : b / a.gcd b = d / c.gcd d := by omega
      have hg := Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero fun h => h0 (h ▸ ha))
      have hj := Nat.gcd_pos_of_pos_left d (Nat.pos_of_ne_zero fun h => h0 (h ▸ hc))
      have hu := hlt a ha b hb
      have hv := hlt b hb a ha
      rw [Nat.gcd_comm b a] at hv
      have gap (u : ℕ) (h : 2219999998987 ≤ u) : (N-u)^2 < u := by
        exact lt_of_le_of_lt (Nat.pow_le_pow_left (by omega : N-u ≤ 2013) 2) (by omega)
      have ea := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
      have eb := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
      have ec := Nat.div_mul_cancel (Nat.gcd_dvd_left c d)
      have ed := Nat.div_mul_cancel (Nat.gcd_dvd_right c d)
      rw [← he] at ec
      rw [← he'] at ed
      have eq := e402c_mult N (a / a.gcd b) (b / a.gcd b) (a.gcd b) (c.gcd d)
        hg hj (Nat.coprime_div_gcd_div_gcd hg) hu hv
        (gap _ (by omega)) (gap _ (by omega)) (Or.inl (by omega))
        (by rw [ea,ed]; exact bound a ha d hd)
        (by rw [ea,ed,Nat.gcd_comm]; exact bound d hd a ha)
        (by rw [eb,ec]; exact bound b hb c hc)
        (by rw [eb,ec,Nat.gcd_comm]; exact bound c hc b hb)
      rw [← eq] at ec ed
      exact Prod.ext (ea.symm.trans ec) (eb.symm.trans ed)
  · rw [Nat.card_Ico]; omega
