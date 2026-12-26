import OMAStatements.S_mo_200256

namespace OMA.S_mo_200256

variable {A : Type} [CommRing A] [CharP A 2] [ExpChar A 2] [PerfectRing A 2]

lemma symm_iter_zero (k : ℕ) : (frobeniusEquiv A 2).symm^[k] (0 : A) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, map_zero, ih]

lemma symm_iter_add (k : ℕ) (x y : A) : (frobeniusEquiv A 2).symm^[k] (x + y) =
    (frobeniusEquiv A 2).symm^[k] x + (frobeniusEquiv A 2).symm^[k] y := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply, map_add, ih]

lemma term_zero (f : ℕ →₀ A) (m k : ℕ) (hm : 0 < m) (hk : f.support.sup id < k) :
    f (m * 2 ^ k) = 0 := by
  by_contra h
  have h1 := Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 h)
  have h2 : k < 2 ^ k := Nat.lt_two_pow_self
  have h3 : 2 ^ k ≤ m * 2 ^ k := Nat.le_mul_of_pos_left _ hm
  simp only [id_eq] at h1
  omega

lemma red_range (f : ℕ →₀ A) (m N : ℕ) (hm : 0 < m) (hN : f.support.sup id + 1 ≤ N) :
    red f m = ∑ k ∈ Finset.range N, (frobeniusEquiv A 2).symm^[k] (f (m * 2 ^ k)) := by
  unfold red
  refine Finset.sum_subset (Finset.range_mono hN) (fun k _ hk => ?_)
  rw [Finset.mem_range] at hk
  rw [term_zero f m k hm (by omega), symm_iter_zero]

lemma red_add (f g : ℕ →₀ A) (m : ℕ) (hm : 0 < m) : red (f + g) m = red f m + red g m := by
  set N := (f + g).support.sup id + f.support.sup id + g.support.sup id + 1 with hN
  rw [red_range (f + g) m N hm (by omega), red_range f m N hm (by omega),
    red_range g m N hm (by omega), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finsupp.add_apply, symm_iter_add]

lemma le_of_red_ne (f : ℕ →₀ A) (m : ℕ) (h : red f m ≠ 0) : m ≤ f.support.sup id := by
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have : f (m * 2 ^ k) ≠ 0 := fun h0 => hk (by rw [h0, symm_iter_zero])
  have h1 := Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 this)
  have h3 : m ≤ m * 2 ^ k := Nat.le_mul_of_pos_right _ (by positivity)
  simp only [id_eq] at h1
  omega

lemma le_swan (f : ℕ →₀ A) (m : ℕ) (ho : Odd m) (h : red f m ≠ 0) : m ≤ swan f := by
  classical
  unfold swan
  refine Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, ho, h⟩)
  have := le_of_red_ne f m h
  omega

lemma swan_le (f : ℕ →₀ A) (n : ℕ) (h : ∀ m, Odd m → red f m ≠ 0 → m ≤ n) : swan f ≤ n := by
  classical
  unfold swan
  refine Finset.sup_le (fun m hm => ?_)
  rw [Finset.mem_filter] at hm
  exact h m hm.2.1 hm.2.2

lemma wp_add (g h : ℕ →₀ A) : wp (g + h) = wp g + wp h := by
  unfold wp
  have e : Finsupp.mapRange (fun a : A => a ^ 2) (by simp) (g + h) =
      Finsupp.mapRange (fun a : A => a ^ 2) (by simp) g +
      Finsupp.mapRange (fun a : A => a ^ 2) (by simp) h := by
    ext m
    simp [CharTwo.add_sq]
  rw [e, Finsupp.mapDomain_add]
  abel

lemma wp_zero : wp (0 : ℕ →₀ A) = 0 := by
  simp [wp]

lemma wp_single (m : ℕ) (b : A) :
    wp (Finsupp.single m b) = Finsupp.single (2 * m) (b ^ 2) - Finsupp.single m b := by
  unfold wp
  rw [Finsupp.mapRange_single, Finsupp.mapDomain_single]

lemma single_reduce (o : ℕ) (ho : 0 < o) (j : ℕ) (a : A) :
    ∃ g : ℕ →₀ A, g 0 = 0 ∧ Finsupp.single (2 ^ j * o) a =
      Finsupp.single o ((frobeniusEquiv A 2).symm^[j] a) + wp g := by
  induction j generalizing a with
  | zero => exact ⟨0, rfl, by simp [wp_zero]⟩
  | succ j ih =>
    set b := (frobeniusEquiv A 2).symm a with hb
    have hb2 : b ^ 2 = a := by
      rw [hb]
      exact frobeniusEquiv_symm_pow_p A 2 a
    obtain ⟨g, hg0, hg⟩ := ih b
    refine ⟨Finsupp.single (2 ^ j * o) b + g, ?_, ?_⟩
    · have : (2 ^ j * o) ≠ 0 := by positivity
      simp [Finsupp.single_eq_of_ne this.symm, hg0]
    · have e : 2 * (2 ^ j * o) = 2 ^ (j + 1) * o := by ring
      rw [wp_add, wp_single, hb2, e, Function.iterate_succ_apply, ← hb]
      have h2 : Finsupp.single (2 ^ (j + 1) * o) a =
          (Finsupp.single (2 ^ (j + 1) * o) a - Finsupp.single (2 ^ j * o) b) +
          Finsupp.single (2 ^ j * o) b := by abel
      rw [h2, hg]
      abel

lemma red_single (o j m : ℕ) (ho : Odd o) (hm : Odd m) (a : A) :
    red (Finsupp.single (2 ^ j * o) a) m =
      if m = o then (frobeniusEquiv A 2).symm^[j] a else 0 := by
  have key : ∀ k, m * 2 ^ k = 2 ^ j * o ↔ m = o ∧ k = j := by
    intro k
    constructor
    · intro h
      have hkj : k = j := by
        rcases lt_trichotomy k j with hlt | heq | hgt
        · exfalso
          obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hlt
          have : m = 2 ^ (t + 1) * o := by
            have h' : m * 2 ^ k = (2 ^ (t + 1) * o) * 2 ^ k := by rw [h]; ring
            exact Nat.eq_of_mul_eq_mul_right (by positivity) h'
          exact (Nat.not_even_iff_odd.2 hm) (this ▸ ⟨2 ^ t * o, by ring⟩)
        · exact heq
        · exfalso
          obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hgt
          have : o = 2 ^ (t + 1) * m := by
            have h' : o * 2 ^ j = (2 ^ (t + 1) * m) * 2 ^ j := by
              rw [mul_comm o, ← h]; ring
            exact Nat.eq_of_mul_eq_mul_right (by positivity) h'
          exact (Nat.not_even_iff_odd.2 ho) (this ▸ ⟨2 ^ t * m, by ring⟩)
      subst hkj
      rw [mul_comm (2 ^ k)] at h
      exact ⟨Nat.eq_of_mul_eq_mul_right (by positivity) h, rfl⟩
    · rintro ⟨rfl, rfl⟩
      ring
  have hm0 : 0 < m := hm.pos
  set N := (Finsupp.single (2 ^ j * o) a).support.sup id + j + 1 with hN
  rw [red_range _ m N hm0 (by omega)]
  split_ifs with h
  · rw [Finset.sum_eq_single j]
    · rw [(key j).2 ⟨h, rfl⟩, Finsupp.single_eq_same]
    · intro k _ hk
      have : m * 2 ^ k ≠ 2 ^ j * o := fun e => hk ((key k).1 e).2
      rw [Finsupp.single_eq_of_ne this, symm_iter_zero]
    · intro hj
      exact absurd (Finset.mem_range.2 (by omega)) hj
  · refine Finset.sum_eq_zero (fun k _ => ?_)
    have : m * 2 ^ k ≠ 2 ^ j * o := fun e => h ((key k).1 e).1
    rw [Finsupp.single_eq_of_ne this, symm_iter_zero]

/-- f is, modulo wp, a principal part supported on odd exponents with coefficients red f. -/
def NF (f : ℕ →₀ A) : Prop :=
  ∃ g r : ℕ →₀ A, g 0 = 0 ∧ f = r + wp g ∧
    (∀ m, Odd m → r m = red f m) ∧ (∀ m, Even m → r m = 0)

lemma NF_zero : NF (0 : ℕ →₀ A) := by
  refine ⟨0, 0, rfl, by simp [wp_zero], fun m _ => ?_, fun m _ => rfl⟩
  simp [red, symm_iter_zero]

lemma NF_add {f h : ℕ →₀ A} (hf : NF f) (hh : NF h) : NF (f + h) := by
  obtain ⟨g, r, g0, e, ro, re⟩ := hf
  obtain ⟨g', r', g0', e', ro', re'⟩ := hh
  refine ⟨g + g', r + r', by simp [g0, g0'], ?_, fun m hm => ?_, fun m hm => ?_⟩
  · rw [wp_add]
    conv_lhs => rw [e, e']
    abel
  · rw [Finsupp.add_apply, red_add _ _ _ hm.pos, ro m hm, ro' m hm]
  · rw [Finsupp.add_apply, re m hm, re' m hm, add_zero]

lemma NF_single (n : ℕ) (hn : n ≠ 0) (a : A) : NF (Finsupp.single n a) := by
  obtain ⟨j, o, ho, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
  obtain ⟨g, g0, e⟩ := single_reduce o ho.pos j a
  refine ⟨g, Finsupp.single o ((frobeniusEquiv A 2).symm^[j] a), g0, e, fun m hm => ?_,
    fun m hm => ?_⟩
  · rw [red_single o j m ho hm, Finsupp.single_apply]
    simp only [eq_comm]
  · have : m ≠ o := fun h => (Nat.not_even_iff_odd.2 ho) (h ▸ hm)
    exact Finsupp.single_eq_of_ne this

lemma NF_all (f : ℕ →₀ A) (hf : f 0 = 0) : NF f := by
  have h : NF (∑ n ∈ f.support, Finsupp.single n (f n)) := by
    refine Finset.sum_induction _ NF (fun _ _ => NF_add) NF_zero (fun n hn => ?_)
    refine NF_single n (fun h0 => ?_) _
    exact Finsupp.mem_support_iff.1 hn (h0 ▸ hf)
  have e : ∑ n ∈ f.support, Finsupp.single n (f n) = f := Finsupp.sum_single f
  rwa [e] at h

lemma unique [IsReduced A] (r g : ℕ →₀ A) (hr : ∀ m, Even m → r m = 0) (hg : g 0 = 0)
    (e : r = wp g) : r = 0 := by
  suffices g = 0 by rw [e, this, wp_zero]
  by_contra h
  have hne : g.support.Nonempty := Finsupp.support_nonempty_iff.2 h
  set M := g.support.max' hne with hM
  have hMm : g M ≠ 0 := Finsupp.mem_support_iff.1 (g.support.max'_mem hne)
  have hM0 : M ≠ 0 := fun h0 => hMm (h0 ▸ hg)
  have h2 : g (2 * M) = 0 := by
    by_contra h2
    have := g.support.le_max' _ (Finsupp.mem_support_iff.2 h2)
    rw [← hM] at this
    omega
  have hinj : Function.Injective (fun m : ℕ => 2 * m) := fun x y h => by
    simp only at h
    omega
  have h3 : r (2 * M) = g M ^ 2 := by
    rw [e]
    unfold wp
    rw [Finsupp.sub_apply, h2, sub_zero]
    exact (Finsupp.mapDomain_apply hinj _ M).trans (by simp)
  rw [hr _ (even_two_mul M)] at h3
  exact hMm (pow_eq_zero_iff two_ne_zero |>.1 h3.symm)

section
variable {B : Type} [CommRing B] [CharP B 2] [ExpChar B 2] [PerfectRing B 2]

lemma map_symm_iter (φ : A →+* B) (k : ℕ) (x : A) :
    (frobeniusEquiv B 2).symm^[k] (φ x) = φ ((frobeniusEquiv A 2).symm^[k] x) := by
  have h1 : ∀ y : A, (frobeniusEquiv B 2).symm (φ y) = φ ((frobeniusEquiv A 2).symm y) := by
    intro y
    apply (frobeniusEquiv B 2).injective
    rw [RingEquiv.apply_symm_apply, frobeniusEquiv_apply, frobenius_def, ← map_pow,
      frobeniusEquiv_symm_pow_p]
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h1, ih]

lemma swan_map (φ : A →+* B) (f : ℕ →₀ A) :
    swan (Finsupp.mapRange φ (map_zero φ) f) ≤ swan f := by
  refine swan_le _ _ (fun m ho h => le_swan f m ho (fun h0 => h ?_))
  have hs : (Finsupp.mapRange φ (map_zero φ) f).support.sup id ≤ f.support.sup id :=
    Finset.sup_mono Finsupp.support_mapRange
  rw [red_range _ m (f.support.sup id + 1) ho.pos (by omega)]
  have : ∑ k ∈ Finset.range (f.support.sup id + 1),
      (frobeniusEquiv B 2).symm^[k] (Finsupp.mapRange φ (map_zero φ) f (m * 2 ^ k)) =
      φ (red f m) := by
    unfold red
    rw [map_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finsupp.mapRange_apply, map_symm_iter]
  rw [this, h0, map_zero]

end

lemma red_oddsupp (f : ℕ →₀ A) (hf : ∀ n, Even n → f n = 0) (m : ℕ) (hm : 0 < m) :
    red f m = f m := by
  unfold red
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [hf _ ⟨m * 2 ^ t, by rw [pow_succ]; ring⟩, symm_iter_zero]
  · intro h
    simp at h

lemma swan_eq (f : ℕ →₀ A) (hf : ∀ n, Even n → f n = 0) (n : ℕ) (hn : Odd n) (h : f n ≠ 0)
    (hz : ∀ m, n < m → f m = 0) : swan f = n := by
  apply le_antisymm
  · refine swan_le _ _ (fun m ho hr => ?_)
    rw [red_oddsupp f hf m ho.pos] at hr
    by_contra hc
    exact hr (hz m (by omega))
  · exact le_swan f n hn (by rwa [red_oddsupp f hf n hn.pos])

lemma two_single {R : Type} [CommRing R] (x y : ℕ) (hx : Odd x) (hy : Odd y) (u v : R) :
    ∀ n, Even n → (Finsupp.single x u + Finsupp.single y v) n = 0 := by
  intro n hn
  have h1 : n ≠ x := fun h => (Nat.not_even_iff_odd.2 hx) (h ▸ hn)
  have h2 : n ≠ y := fun h => (Nat.not_even_iff_odd.2 hy) (h ▸ hn)
  simp [Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2]

end OMA.S_mo_200256

open OMA.S_mo_200256 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_200256.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A _ _ _ _ _
    exact ⟨fun f hf => NF_all f hf, fun r g hr hg e => unique r g hr hg e⟩
  · intro A B _ _ _ _ _ _ _ _ φ f1 f2
    intro s1 s2 s3 t1 t2 t3
    have h1 : t1 ≤ s1 := swan_map φ f1
    have h2 : t2 ≤ s2 := swan_map φ f2
    have h3 : t3 ≤ s3 := by
      have e : Finsupp.mapRange φ (map_zero φ) (f1 + f2) =
          Finsupp.mapRange φ (map_zero φ) f1 + Finsupp.mapRange φ (map_zero φ) f2 := by
        ext n
        simp
      have := swan_map φ (f1 + f2)
      rw [e] at this
      exact this
    omega
  · intro k _ _ _ _ ω hω0 hω1
    set ev : Polynomial k →+* k := Polynomial.evalRingHom 0 with hev
    set φ := PerfectClosure.lift (Polynomial k) 2 k ev with hφ
    set ι := PerfectClosure.of (Polynomial k) 2 with hι
    have hφι : ∀ p, φ (ι p) = p.eval 0 := by
      intro p
      have : φ.comp ι = ev := (PerfectClosure.lift (Polynomial k) 2 k).symm_apply_apply ev
      exact DFunLike.congr_fun this p
    have hιne : ∀ p : Polynomial k, p ≠ 0 → ι p ≠ 0 := by
      intro p hp h
      apply hp
      have h' : ι p = ι 0 := by rw [h, map_zero]
      rw [hι, PerfectClosure.of_apply, PerfectClosure.of_apply, PerfectClosure.mk_eq_iff] at h'
      obtain ⟨z, hz⟩ := h'
      simp only [zero_add] at hz
      rw [iterate_map_zero] at hz
      rw [iterate_frobenius] at hz
      exact pow_eq_zero_iff (by positivity) |>.1 hz
    refine ⟨φ, hφι, fun a b c d ha hb hc hd hab hcd hca hdb => ?_⟩
    set f1 : ℕ →₀ PerfectClosure (Polynomial k) 2 :=
      Finsupp.single c (ι 1) + Finsupp.single a (ι X) with hf1
    set f2 : ℕ →₀ PerfectClosure (Polynomial k) 2 :=
      Finsupp.single d (ι (C ω)) + Finsupp.single b (ι (X ^ 2)) with hf2
    have m1 : Finsupp.mapRange φ (map_zero φ) f1 =
        Finsupp.single c 1 + Finsupp.single a 0 := by
      rw [hf1, Finsupp.mapRange_add (fun x y => map_add φ x y), Finsupp.mapRange_single,
        Finsupp.mapRange_single, hφι, hφι]
      simp
    have m2 : Finsupp.mapRange φ (map_zero φ) f2 =
        Finsupp.single d ω + Finsupp.single b 0 := by
      rw [hf2, Finsupp.mapRange_add (fun x y => map_add φ x y), Finsupp.mapRange_single,
        Finsupp.mapRange_single, hφι, hφι]
      simp
    have o1 := two_single c a hc ha (ι 1) (ι X)
    have o2 := two_single d b hd hb (ι (C ω)) (ι (X ^ 2))
    rw [← hf1] at o1
    rw [← hf2] at o2
    have o3 : ∀ n, Even n → (f1 + f2) n = 0 := fun n hn => by
      rw [Finsupp.add_apply, o1 n hn, o2 n hn, add_zero]
    have v1 : ∀ n, f1 n = ι ((if c = n then 1 else 0) + (if a = n then X else 0)) := by
      intro n
      rw [hf1, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply, map_add]
      congr 1 <;> split_ifs <;> simp
    have v2 : ∀ n, f2 n = ι ((if d = n then C ω else 0) + (if b = n then X ^ 2 else 0)) := by
      intro n
      rw [hf2, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply, map_add]
      congr 1 <;> split_ifs <;> simp
    have ne_of_eval : ∀ p : Polynomial k, p.eval 0 ≠ 0 → ι p ≠ 0 := by
      intro p hp
      exact hιne p (fun h => hp (by simp [h]))
    have S1 : swan f1 = a := by
      refine swan_eq f1 o1 a ha ?_ (fun m hm => ?_)
      · rw [v1]
        by_cases h : c = a
        · rw [if_pos h, if_pos rfl]
          exact ne_of_eval _ (by simp)
        · rw [if_neg h, if_pos rfl, zero_add]
          exact hιne _ X_ne_zero
      · rw [v1, if_neg (by omega), if_neg (by omega), add_zero, map_zero]
    have S2 : swan f2 = b := by
      refine swan_eq f2 o2 b hb ?_ (fun m hm => ?_)
      · rw [v2]
        by_cases h : d = b
        · rw [if_pos h, if_pos rfl]
          exact ne_of_eval _ (by simpa using hω0)
        · rw [if_neg h, if_pos rfl, zero_add]
          exact hιne _ (pow_ne_zero _ X_ne_zero)
      · rw [v2, if_neg (by omega), if_neg (by omega), add_zero, map_zero]
    have hω2 : (1 : k) + ω ≠ 0 := by
      intro h
      apply hω1
      have := CharTwo.add_eq_zero.1 h
      exact this.symm
    have S3 : swan (f1 + f2) = b := by
      refine swan_eq _ o3 b hb ?_ (fun m hm => ?_)
      · rw [Finsupp.add_apply, v1, v2, ← map_add]
        rcases lt_or_eq_of_le hab with hlt | rfl
        · rw [if_neg (show c ≠ b by omega), if_neg (show a ≠ b by omega), add_zero, zero_add,
            if_pos rfl]
          by_cases h : d = b
          · rw [if_pos h]
            exact ne_of_eval _ (by simpa using hω0)
          · rw [if_neg h, zero_add]
            exact hιne _ (pow_ne_zero _ X_ne_zero)
        · rw [if_pos (rfl : a = a), if_pos (rfl : a = a)]
          by_cases h1 : c = a <;> by_cases h2 : d = a
          · rw [if_pos h1, if_pos h2]
            exact ne_of_eval _ (by simpa using hω2)
          · rw [if_pos h1, if_neg h2]
            exact ne_of_eval _ (by simp)
          · rw [if_neg h1, if_pos h2]
            exact ne_of_eval _ (by simpa using hω0)
          · rw [if_neg h1, if_neg h2, zero_add, zero_add]
            refine hιne _ (fun h => ?_)
            have := congrArg (fun p : Polynomial k => p.coeff 1) h
            simp [coeff_X_pow] at this
      · rw [Finsupp.add_apply, v1, v2, if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega)]
        simp
    have z1 : ∀ n, Even n → (Finsupp.single c (1 : k) + Finsupp.single a 0 : ℕ →₀ k) n = 0 :=
      two_single c a hc ha 1 0
    have z2 : ∀ n, Even n → (Finsupp.single d ω + Finsupp.single b 0 : ℕ →₀ k) n = 0 :=
      two_single d b hd hb ω 0
    refine ⟨f1, f2, S1, S2, S3, ?_, ?_, ?_⟩
    · rw [m1]
      refine swan_eq _ z1 c hc (by simp) (fun m hm => ?_)
      simp [Finsupp.single_eq_of_ne (show m ≠ c by omega)]
    · rw [m2]
      refine swan_eq _ z2 d hd (by simpa using hω0) (fun m hm => ?_)
      simp [Finsupp.single_eq_of_ne (show m ≠ d by omega)]
    · rw [m1, m2]
      refine swan_eq _ (fun n hn => by rw [Finsupp.add_apply, z1 n hn, z2 n hn, add_zero]) d hd ?_
        (fun m hm => ?_)
      · simp only [Finsupp.single_zero, add_zero, Finsupp.add_apply, Finsupp.single_apply,
          if_true]
        split_ifs
        · exact hω2
        · simpa using hω0
      · simp [Finsupp.single_eq_of_ne (show m ≠ c by omega),
          Finsupp.single_eq_of_ne (show m ≠ d by omega)]
