import OMAReductions.R_oeis_a262922_R1_H2_R1_H2_R1

-- Reduction oeis-a262922.R1.H2.R1.H2.R1.H2.R1 of step oeis-a262922.R1.H2.R1.H2.R1.H2
-- Credit: @GTXFerrari

/-!
# A necessary finite interval in the multi-reset case of A262922

Write s for the increment over one period T. At a multiple T*w of the
update modulus, project the values by subtracting w*s. The local update
then uses the offset i in place of the full modulus. Start at a positive
offset L where the reduced denominator D of s/T exceeds 4*L.

An ordinary step can only increase D by divisibility. At a reset D divides
the offset. At the FIRST offset n with D ≤ n we must therefore have D = n.
Every earlier denominator divides n. In particular, throughout the last
half, all denominators are n. For odd n this holds on the last two thirds.
Write A(i) = n*s(i)/T, C(i) for the projected value. These are integers
following the same gcd word, and each A(i) in this interval is coprime to n.

For even n, the power-of-two argument (odd R) or the separated-primes
argument (even R) rules out such a crossing. H2 is the remaining odd case.
It only involves a finite interval for each n, independent of the period and
the original sequence. H1 is a local starting estimate using the signed
projection and interval certificates of @0thomas in the sibling proof.
-/

namespace OMA.R_oeis_a262922_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a262922 OMA.R_oeis_a262922_R1_H2_R1

/-- A short starting segment suffices, even if further resets occur. -/
def H1 : Prop :=
  ∀ (R u T N : ℕ) (d : ℕ → Fin (6*T+1)), 4 ≤ R → 0 < u → 0 < T →
    (∀ i, d (i+T) = d i) →
    (∀ i, sequence R u (N+i+T) = sequence R u (N+i) + (d i).val) →
    (∃ x, 0 < (d x).val ∧ (d (x+1)).val = 0 ∧
        T * sequence R u (N+x) = (d x).val * (N+x+2)) →
    ∃ b w L y : ℕ, N+b+2 = T*w ∧ 0 < L ∧ 0 < y ∧
      let s := (d (b+L)).val
      let D := T / Nat.gcd T s
      sequence R u (N+(b+L)) = w*s+y ∧
      4*L < D ∧ 100 ≤ D ∧ R ≤ D+7 ∧
      T*y ≤ (L+R)*s+T ∧ (L+R)*s < T*y+6*s+6*T ∧
      ((L=1 ∧ y=1 ∧ 126 ≤ R ∧ (R-7)*s < T ∧ T ≤ (R+12)*s) ∨
       (L=504 ∧ R ≤ 125 ∧ 2^180 ≤ D))

/-- The odd case is a finite arithmetic walk. The two coordinates follow
the same divisions. The numerator is a unit for the final two thirds.
Each earlier reduced denominator strictly exceeds the current offset. -/
def H2 : Prop :=
  ∀ (R L n : ℕ) (C A : ℕ → ℕ), 4 ≤ R → 0 < L → 4*L < n → 100 ≤ n →
    R ≤ n+7 → Odd n →
    ((L=1 ∧ C L=1 ∧ 126 ≤ R ∧ (R-7)*A L < n ∧ n ≤ (R+12)*A L) ∨
     (L=504 ∧ R ≤ 125 ∧ 2^180 ≤ n)) →
    (∀ i, L ≤ i → i ≤ n → 0 < C i ∧ 0 < A i ∧ A i ≤ 6*n ∧
      n*C i ≤ (i+R)*A i+n ∧ (i+R)*A i < n*C i+6*A i+6*n) →
    (∀ i, L ≤ i → i < n → i * n.gcd (A i) < n) →
    (∀ i, n ≤ 3*i → i ≤ n → Nat.Coprime n (A i)) →
    (∀ i, L ≤ i → i < n →
      let g := (C i).gcd i
      (g=1 ∧ C (i+1)=C i+i+R ∧ A (i+1)=A i+n) ∨
      (1<g ∧ C (i+1)*g=C i ∧ A (i+1)*g=A i)) → False

theorem divides_scale {T : ℕ} (ht : 0 < T) (s k : ℕ) :
    T / T.gcd s ∣ k ↔ T ∣ k*s := by
  let g := T.gcd s
  have hg : 0 < g := Nat.gcd_pos_of_pos_left s ht
  have ht' : T/g*g = T := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hs' : s/g*g = s := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hc : Nat.Coprime (T/g) (s/g) := Nat.coprime_div_gcd_div_gcd hg
  have he : T ∣ k*s ↔ T/g ∣ k*(s/g) := by
    calc
      _ ↔ T/g*g ∣ k*(s/g)*g := by rw [ht',Nat.mul_assoc,hs']
      _ ↔ _ := Nat.mul_dvd_mul_iff_right hg
  rw [he]
  exact ⟨fun h => dvd_mul_of_dvd_left h _,hc.dvd_of_dvd_mul_right⟩

/-- The implication reverses the update, so the older denominator divides
the newer one even when several prime factors cancel at once. -/
theorem den_grows {T s t : ℕ} (ht : 0 < T)
    (h : t=s+T ∨ ∃ g, t*g=s) :
    T / T.gcd s ∣ T / T.gcd t := by
  let e := T / T.gcd t
  have hh : T ∣ e*t := (divides_scale ht t e).mp (dvd_refl _)
  apply (divides_scale ht s e).mpr
  rcases h with rfl|⟨g,rfl⟩
  · rw [Nat.mul_add] at hh
    exact (Nat.dvd_add_iff_left (dvd_mul_left T e)).mpr hh
  · rw [← Nat.mul_assoc]
    exact dvd_mul_of_dvd_left hh _

theorem initial_hit {D : ℕ → ℕ} {L J : ℕ} (hpos : ∀ i, 0 < D i)
    (hstart : L < D L)
    (hg : ∀ i, L ≤ i → i < J → D i ∣ D (i+1))
    (hj : L ≤ J ∧ D J ≤ J) :
    ∃ n, L < n ∧ n ≤ J ∧ D n = n ∧ (∀ i, L ≤ i → i < n → i < D i) ∧
      ∀ i, L ≤ i → i ≤ n → D i ∣ n := by
  have hend : ∃ j, L ≤ j ∧ D j ≤ j := ⟨J,hj⟩
  let n := Nat.find hend
  have hnj : n ≤ J := Nat.find_min' hend hj
  have hf : L ≤ n ∧ D n ≤ n := Nat.find_spec hend
  have hlo : L < n := by
    by_contra! h
    have he : L=n := by omega
    rw [he] at hstart
    omega
  have hmin (i : ℕ) (hi : L ≤ i) (hn : i < n) : i < D i := by
    exact Nat.lt_of_not_ge (fun he => Nat.find_min hend hn ⟨hi,he⟩)
  have hd (i : ℕ) (hi : L ≤ i) (hn : i ≤ n) : D i ∣ D n := by
    induction hn using Nat.decreasingInduction with
    | self => exact dvd_refl _
    | of_succ j hj ih => exact (hg j hi (hj.trans_le hnj)).trans (ih (by omega))
  have htop := Nat.le_of_dvd (hpos n) (hd (n-1) (by omega) (by omega))
  have he : D n = n := by have := hmin (n-1) (by omega) (by omega); omega
  exact ⟨n,hlo,hnj,he,hmin,by simpa only [he] using hd⟩

-- Adapted from @0thomas, the single-reset proof, including its credits.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a262922.R1.H2.R1.H2.R1.H1.lean (via LTS Wiki)

/-- On an ordinary lane, evaluate the constant gcd at a suitable lift to
recover the full gcd of the integer projected value and the offset. -/
theorem project_gcd {T w i v s d : ℕ} (hpos : 0 < v.gcd i)
    (h : ∀ k : ℕ, (w*s+v+k*s).gcd (T*w+i+k*T) = d) : d = v.gcd i := by
  have h0 := h 0
  have h1 := h 1
  simp only [zero_mul,add_zero,one_mul] at h0 h1
  have hd0 : d ∣ w*s+v := h0 ▸ Nat.gcd_dvd_left _ _
  have hd1 : d ∣ w*s+v+s := h1 ▸ Nat.gcd_dvd_left _ _
  have ht0 : d ∣ T*w+i := h0 ▸ Nat.gcd_dvd_right _ _
  have ht1 : d ∣ T*w+i+T := h1 ▸ Nat.gcd_dvd_right _ _
  have hds := (Nat.dvd_add_iff_right hd0).mpr hd1
  have hdt := (Nat.dvd_add_iff_right ht0).mpr ht1
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hds _)).mpr hd0)
      ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hdt _)).mpr ht0)
  · let k := w*(v.gcd i)-w
    have hc : v.gcd i ∣ w+k := by
      unfold k
      rw [Nat.add_sub_of_le (Nat.le_mul_of_pos_right w hpos)]
      exact dvd_mul_left _ _
    rw [← h k]
    apply Nat.dvd_gcd
    · rw [show w*s+v+k*s=(w+k)*s+v by ring]
      exact Nat.dvd_add (dvd_mul_of_dvd_left hc _) (Nat.gcd_dvd_left _ _)
    · rw [show T*w+i+k*T=T*(w+k)+i by ring]
      exact Nat.dvd_add (dvd_mul_of_dvd_right hc _) (Nat.gcd_dvd_right _ _)

theorem fixed_step {T R w i v s x t : ℕ} (hpos : 0 < v.gcd i)
    (fixed : ∃ d, ∀ k : ℕ, (w*s+v+k*s).gcd (T*w+i+k*T) = d)
    (law : ∀ k : ℕ, x+k*t = if (w*s+v+k*s).gcd (T*w+i+k*T) = 1 then
      w*s+v+k*s+(T*w+i+k*T)+R else (w*s+v+k*s) / (w*s+v+k*s).gcd (T*w+i+k*T)) :
    (v.gcd i=1 ∧ x=w*t+(v+i+R) ∧ t=s+T) ∨
    (1 < v.gcd i ∧ x=w*t+(v/(v.gcd i)) ∧ t*v.gcd i=s) := by
  obtain ⟨d,h⟩ := fixed
  have hd := project_gcd hpos h
  subst d
  have h0 := law 0
  have h1 := law 1
  simp only [h] at h0 h1
  simp only [zero_mul,add_zero,one_mul] at h0 h1
  by_cases hg : v.gcd i=1
  · rw [if_pos hg] at h0 h1
    have hs : t=s+T := by omega
    exact Or.inl ⟨hg,by rw [h0,hs]; ring,hs⟩
  have mul (k : ℕ) : (x+k*t)*v.gcd i=w*s+v+k*s := by
    rw [law k]
    simp only [h, if_neg hg]
    apply Nat.div_mul_cancel
    rw [← h k]
    exact Nat.gcd_dvd_left _ _
  have he := mul 0
  have he' := mul 1
  simp only [zero_mul,add_zero,one_mul,add_mul] at he he'
  have hv := hpos
  have hs : t*v.gcd i=s := by omega
  refine Or.inr ⟨by omega,?_,hs⟩
  apply Nat.eq_of_mul_eq_mul_right hv
  rw [he,Nat.add_mul,Nat.mul_assoc,hs,Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]

/-- After the initial projection, stop at the first actual reset. -/
theorem ordinary_segment {T R L w : ℕ} (hl : 0 < L)
    (X s : ℕ → ℕ) (hx : ∀ i, 0 < X i)
    (hlaw : ∀ i k : ℕ, X (i+1)+k*s (i+1) =
      if (X i+k*s i).gcd (T*w+i+k*T) = 1 then
        X i+k*s i+(T*w+i+k*T)+R else (X i+k*s i) / (X i+k*s i).gcd (T*w+i+k*T))
    (hstart : w*s L < X L)
    (hend : ∃ j, L ≤ j ∧ T * X j = s j * (T*w+j)) :
    ∃ (J : ℕ) (C : ℕ → ℕ), L ≤ J ∧ C L = X L-w*s L ∧
      T*C J=s J*J ∧ (∀ i, L ≤ i → i ≤ J → 0 < C i) ∧
      ∀ i, L ≤ i → i < J →
        let g := (C i).gcd i
        (g=1 ∧ C (i+1)=C i+i+R ∧ s (i+1)=s i+T) ∨
        (1<g ∧ C (i+1)*g=C i ∧ s (i+1)*g=s i) := by
  let J := Nat.find hend
  have hj : L ≤ J ∧ T * X J = s J * (T*w+J) := Nat.find_spec hend
  let C (i : ℕ) := X i-w*s i
  have advance (i : ℕ) (hi : L ≤ i) (hij : i < J) (h : w*s i < X i) :
      w*s (i+1) < X (i+1) ∧
      ((C i).gcd i=1 ∧ C (i+1)=C i+i+R ∧ s (i+1)=s i+T ∨
        1<(C i).gcd i ∧ C (i+1)*(C i).gcd i=C i ∧ s (i+1)*(C i).gcd i=s i) := by
    have hv : 0 < C i := Nat.sub_pos_of_lt h
    have he : X i=w*s i+C i := (Nat.add_sub_of_le h.le).symm
    have hh := hlaw i
    rw [he] at hh
    have hn : T * X i ≠ s i * (T*w+i) :=
      fun e => Nat.find_min hend hij ⟨hi,e⟩
    have hf : ∃ g, ∀ k, (w*s i+C i+k*s i).gcd (T*w+i+k*T) = g := by
      rcases affine_lane_gcd_or_reset (hx (i+1)) (by omega : 0 < T*w+i) hh with
        hf|⟨_,_,heq⟩
      · exact hf
      · exact (hn (he.symm ▸ heq)).elim
    have hp := Nat.gcd_pos_of_pos_left i hv
    rcases fixed_step hp hf hh with ⟨hg,hy,hs⟩|⟨hg,hy,hs⟩
    · refine ⟨by omega, Or.inl ⟨hg,?_,hs⟩⟩
      change X (i+1)-w*s (i+1)=_
      omega
    · have hq := Nat.div_pos (Nat.gcd_le_left i hv) hp
      refine ⟨by omega, Or.inr ⟨hg,?_,hs⟩⟩
      rw [show C (i+1)=C i/(C i).gcd i from by unfold C at *; omega]
      exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have pos (i : ℕ) (hi : L ≤ i) (hij : i ≤ J) : w*s i < X i := by
    induction i, hi using Nat.le_induction with
    | base => exact hstart
    | succ i hi ih => exact (advance i hi hij (ih (by omega))).1
  refine ⟨J,C,hj.1,rfl,?_,fun i hi hij => Nat.sub_pos_of_lt (pos i hi hij),
    fun i hi hij => (advance i hi hij (pos i hi hij.le)).2⟩
  have he : X J = w*s J + C J := (Nat.add_sub_of_le (pos J hj.1 le_rfl).le).symm
  have hh := hj.2
  rw [he] at hh
  nlinarith only [hh]

theorem grows_by_two {T s t g : ℕ} (ht : 0 < T) (hd : 2 ∣ T / T.gcd s)
    (hg : 2 ∣ g) (hs : t*g=s) :
    2*(T / T.gcd s) ∣ T / T.gcd t := by
  let m := T / T.gcd t
  have h : T ∣ m*t := (divides_scale ht t m).mp (dvd_refl _)
  have hm : 2 ∣ m := hd.trans (den_grows ht (Or.inr ⟨g,hs⟩))
  obtain ⟨k,hk⟩ := hm
  obtain ⟨l,rfl⟩ := hg
  change 2*(T / T.gcd s) ∣ m
  rw [hk]
  apply Nat.mul_dvd_mul_left
  apply (divides_scale ht s k).mpr
  rw [← hs,show k*(t*(2*l))=m*t*l by rw [hk];ring]
  exact dvd_mul_of_dvd_left h _

theorem stable_half {D : ℕ → ℕ} {L n : ℕ}
    (he : D n=n) (hm : ∀ i, L ≤ i → i < n → i < D i)
    (hd : ∀ i, L ≤ i → i ≤ n → D i ∣ n)
    {i : ℕ} (hi : L ≤ i) (hin : i ≤ n) (hh : n ≤ 2*i) : D i = n := by
  rcases hin.eq_or_lt with rfl | h
  · exact he
  have hp := hm i hi h
  obtain ⟨m,hm⟩ := hd i hi h.le
  have hlt : m < 2 := by
    by_contra! hm'
    have := Nat.mul_le_mul_left (D i) hm'
    omega
  rcases (by omega : m=0 ∨ m=1) with rfl|rfl <;> simp_all

theorem odd_power_obstruction {R T L J n : ℕ} {C s : ℕ → ℕ}
    (ht : 0 < T) (hr : Odd R) (hn : 100 ≤ n) (he : 2 ∣ n)
    (hlo : ∀ m, 4 ∣ m → n ≤ 2*m → L ≤ m) (hj : n ≤ J)
    (hstep : ∀ i, L ≤ i → i < J →
      let g := (C i).gcd i
      (g=1 ∧ C (i+1)=C i+i+R ∧ s (i+1)=s i+T) ∨
      (1<g ∧ C (i+1)*g=C i ∧ s (i+1)*g=s i))
    (hstable : ∀ i, L ≤ i → i ≤ n → n ≤ 2*i → T / T.gcd (s i)=n) :
    ¬ 4 ∣ n ∧ 2 ∣ C n := by
  let k := Nat.log 2 (n-1)
  let m := 2^k
  have hm : m < n := by
    have h : m ≤ n-1 := Nat.pow_log_le_self _ (by omega)
    omega
  have hmn : n ≤ 2*m := by
    have h : n-1 < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [pow_succ] at h
    unfold m; omega
  have hfour : 4 ∣ m := by
    have h : 2 ≤ k := Nat.le_log_of_pow_le (by decide) (by omega)
    exact pow_dvd_pow 2 h
  have hl := hlo m hfour hmn
  have ho (i : ℕ) (hi : m ≤ i) (hin : i < n) : ¬ 2 ∣ (C i).gcd i := by
    intro h
    rcases hstep i (by omega) (by omega) with ⟨ha,_⟩ | ⟨_,_,hs⟩
    · omega
    have h1 := hstable i (by omega) (by omega) (by omega)
    have h2 := hstable (i+1) (by omega) (by omega) (by omega)
    have hx := grows_by_two ht (h1.symm ▸ he : 2 ∣ T / T.gcd (s i)) h hs
    rw [h1,h2] at hx
    have := Nat.le_of_dvd (by omega : 0 < n) hx
    omega
  have hm2 : ¬ 2 ∣ C m := fun h => ho m le_rfl hm (Nat.dvd_gcd h (by omega))
  have h1 : (C m).gcd m = 1 := by
    have cop := (Nat.prime_two.coprime_iff_not_dvd.mpr hm2).pow_left k
    exact cop.symm
  have ha : C (m+1) = C m+m+R := by
    rcases hstep m hl (by omega) with ⟨_,ha,_⟩|⟨h,_⟩
    · exact ha
    · omega
  obtain ⟨a,ha'⟩ := hr
  have hp : 2 ∣ C (m+1) := by omega
  have hnext : 2 ∣ C (m+2) := by
    rcases hstep (m+1) (by omega) (by omega) with ⟨_,hb,_⟩|⟨_,hb,_⟩
    · change 2 ∣ C (m+1+1)
      rw [hb]
      omega
    · rw [← hb] at hp
      exact (Nat.prime_two.dvd_mul.mp hp).resolve_right (ho _ (by omega) (by omega))
  have htop : n=m+2 := by
    by_contra h
    exact ho (m+2) (by omega) (by omega) (Nat.dvd_gcd hnext (by omega))
  exact ⟨by omega,htop.symm ▸ hnext⟩

/-- If the final step uses an even divisor, the next crossing has a
denominator divisible by four. This eliminates the only exceptional endpoint
left by the power-of-two test. -/
theorem odd_offset_excludes_even {R T L J n : ℕ} {C s : ℕ → ℕ}
    (ht : 0 < T) (hr : Odd R) (hn : 100 ≤ n) (he : 2 ∣ n)
    (hl : 4*L < n) (hj : n ≤ J)
    (hstep : ∀ i, L ≤ i → i < J →
      let g := (C i).gcd i
      (g=1 ∧ C (i+1)=C i+i+R ∧ s (i+1)=s i+T) ∨
      (1<g ∧ C (i+1)*g=C i ∧ s (i+1)*g=s i))
    (hstable : ∀ i, L ≤ i → i ≤ n → n ≤ 2*i → T / T.gcd (s i)=n)
    (hJ : T*C J=s J*J) : False := by
  let D (i : ℕ) := T / T.gcd (s i)
  obtain ⟨h4,hc⟩ := odd_power_obstruction ht hr hn he
    (fun m _ _ => by omega) hj hstep hstable
  have hd : D n=n := hstable n (by omega) le_rfl (by omega)
  have hlt : n < J := by
    by_contra! hle
    have hh : T*C n=s n*n := by rwa [show n=J by omega]
    obtain ⟨c,hc'⟩ := hc
    obtain ⟨m,hm⟩ := he
    have ht' : T ∣ m*s n := by
      refine ⟨c,?_⟩
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      rw [hc',hm] at hh
      rw [hm]
      nlinarith only [hh]
    have hh' : D n ∣ m := (divides_scale ht (s n) m).mpr ht'
    have := Nat.le_of_dvd (by omega : 0 < m) hh'
    omega
  have hg : 2 ∣ (C n).gcd n := Nat.dvd_gcd hc he
  have hdiv : 2*n ∣ D (n+1) := by
    rcases hstep n (by omega) hlt with ⟨hg',_⟩|⟨_,_,hs⟩
    · omega
    have h := grows_by_two ht (show 2 ∣ D n by rwa [hd]) hg hs
    change 2*D n ∣ D (n+1) at h
    rwa [hd] at h
  have hp (i : ℕ) : 0 < D i :=
    Nat.div_pos (Nat.gcd_le_left _ ht) (Nat.gcd_pos_of_pos_left _ ht)
  have hstart := Nat.le_of_dvd (hp _) hdiv
  have hend : D J ∣ J := (divides_scale ht (s J) J).mpr
    ⟨C J,by rw [hJ,Nat.mul_comm J]⟩
  have hgrow (i : ℕ) (hi : n+1 ≤ i) (hij : i < J) : D i ∣ D (i+1) := by
    apply den_grows ht
    rcases hstep i (by omega) hij with ⟨_,_,h⟩|⟨_,_,h⟩
    · exact Or.inl h
    · exact Or.inr ⟨_,h⟩
  obtain ⟨m,hm,hmj,hdm,hmin,hmd⟩ := initial_hit hp (by omega) hgrow
    ⟨hlt,Nat.le_of_dvd (by omega : 0 < J) hend⟩
  have hd' : 2*n ∣ m := hdiv.trans (hmd _ le_rfl hm.le)
  have hmn := Nat.le_of_dvd (by omega : 0 < m) hd'
  have hm4 : 4 ∣ m := dvd_trans (Nat.mul_dvd_mul_left 2 he) hd'
  have hstep' (i : ℕ) (hi : n+1 ≤ i) := hstep i (by omega)
  have ha := odd_power_obstruction (L:=n+1) (n:=m) ht hr (by omega) (by omega)
    (fun a _ _ => by omega) hmj hstep'
    (fun _ hi him hh => stable_half hdm hmin hmd hi him hh)
  exact ha.1 hm4

/-- Normalize every slope on the prefix by the first crossing n. -/
theorem scale_window {L n T R : ℕ} (ht : 0 < T) (hl0 : 0 < L) (hln : L < n) (hn : 100 ≤ n)
    {C s : ℕ → ℕ} (hcap : ∀ i, s i ≤ 6*T)
    (hpos : ∀ i, L ≤ i → i ≤ n → 0 < C i)
    (hstep : ∀ i, L ≤ i → i < n →
      let g := (C i).gcd i
      (g=1 ∧ C (i+1)=C i+i+R ∧ s (i+1)=s i+T) ∨
      (1<g ∧ C (i+1)*g=C i ∧ s (i+1)*g=s i))
    (hupper : T*C L ≤ (L+R)*s L+T)
    (hlower : (L+R)*s L < T*C L+6*s L+6*T)
    (hd : ∀ i, L ≤ i → i ≤ n → T / T.gcd (s i) ∣ n)
    (hfirst : ∀ i, L ≤ i → i < n → i < T / T.gcd (s i))
    (hend : T / T.gcd (s n) = n) :
    ∃ A : ℕ → ℕ,
    (∀ i, L ≤ i → i ≤ n → 0 < C i ∧ 0 < A i ∧ A i ≤ 6*n ∧
      n*C i ≤ (i+R)*A i+n ∧ (i+R)*A i < n*C i+6*A i+6*n) ∧
    (∀ i, L ≤ i → i < n → i * n.gcd (A i) < n) ∧
    Nat.Coprime n (A n) ∧ T*A L = n*s L ∧
    (∀ i, L ≤ i → i < n →
      let g := (C i).gcd i
      (g=1 ∧ C (i+1)=C i+i+R ∧ A (i+1)=A i+n) ∨
      (1<g ∧ C (i+1)*g=C i ∧ A (i+1)*g=A i)) := by
  have hlarge := hn
  have hn : 0 < n := by omega
  let A (i : ℕ) := n*s i/T
  have scale (i : ℕ) (hi : L ≤ i) (hin : i ≤ n) : T*A i=n*s i :=
    Nat.mul_div_cancel' ((divides_scale ht _ _).mp (hd i hi hin))
  have hbound (i : ℕ) (hi : L ≤ i) (hin : i ≤ n) :
      T*C i ≤ (i+R)*s i+T ∧ (i+R)*s i < T*C i+6*s i+6*T := by
    induction i, hi using Nat.le_induction with
    | base => exact ⟨hupper,hlower⟩
    | succ i hi ih =>
      obtain ⟨hu,hl⟩ := ih (by omega)
      rcases hstep i hi hin with ⟨_,hc,hs⟩|⟨hg,hc,hs⟩
      · have cap := hcap (i+1)
        rw [hs] at cap
        rw [hc,hs]
        constructor <;> nlinarith only [cap,hu,hl,Nat.zero_le (s i),ht]
      · rw [← hc,← hs] at hu hl
        have htg := Nat.mul_le_mul_left T hg
        have cap := hcap i
        rw [← hs] at cap
        constructor
        · apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < (C i).gcd i)
          nlinarith only [htg,hu,ht,Nat.zero_le (s (i+1)*(C i).gcd i)]
        · have hh : (i+1+R)*s (i+1)*(C i).gcd i <
              (T*C (i+1)+6*s (i+1)+6*T)*(C i).gcd i := by
            nlinarith only [hl,cap,htg]
          exact Nat.lt_of_mul_lt_mul_right hh
  have size (i : ℕ) (hi : L ≤ i) (hin : i ≤ n) :
      (T / T.gcd (s i)) * n.gcd (A i) ≤ n := by
    have hp : 0 < n.gcd (A i) := Nat.gcd_pos_of_pos_left _ hn
    have hd' : T / T.gcd (s i) ∣ n / n.gcd (A i) := by
      apply (divides_scale ht _ _).mpr
      have h : n ∣ n / n.gcd (A i) * A i := (divides_scale hn _ _).mp (dvd_refl _)
      apply (Nat.mul_dvd_mul_iff_left hn).mp
      rw [Nat.mul_left_comm,← scale i hi hin, Nat.mul_comm T,
        ← Nat.mul_assoc]
      exact Nat.mul_dvd_mul_right h T
    have he := Nat.le_of_dvd (Nat.div_pos (Nat.gcd_le_left _ hn) hp) hd'
    exact (Nat.mul_le_mul_right _ he).trans (Nat.div_mul_le_self n _)
  have strict (i : ℕ) (hi : L ≤ i) (hin : i < n) : i * n.gcd (A i) < n := by
    exact (Nat.mul_lt_mul_of_pos_right (hfirst i hi hin)
      (Nat.gcd_pos_of_pos_left _ hn)).trans_le (size i hi hin.le)
  refine ⟨A,?_,strict,?_,scale L le_rfl hln.le,?_⟩
  · intro i hi hin
    have he := scale i hi hin
    have hs : 0 < A i := by
      by_contra! h
      have hzero : s i = 0 := by
        have hz : n*s i=0 := by rw [← he,show A i = 0 by omega,mul_zero]
        exact (Nat.mul_eq_zero.mp hz).resolve_left hn.ne'
      have hl := hfirst i hi
      rw [hzero,Nat.gcd_zero_right,Nat.div_self ht] at hl
      have hf := hend
      rcases hin.eq_or_lt with rfl|h'
      · rw [hzero,Nat.gcd_zero_right,Nat.div_self ht] at hf
        omega
      · omega
    obtain ⟨hu,hl⟩ := hbound i hi hin
    refine ⟨hpos i hi hin,hs,?_,?_,?_⟩
    · apply Nat.le_of_mul_le_mul_left _ ht
      nlinarith only [he,Nat.mul_le_mul_left n (hcap i)]
    · apply Nat.le_of_mul_le_mul_left _ ht
      nlinarith only [congrArg ((i+R)*·) he,Nat.mul_le_mul_left n hu]
    · have hlt : T*((i+R)*A i) < T*(n*C i+6*A i+6*n) := by
        nlinarith only [congrArg ((i+R)*·) he,he,Nat.mul_lt_mul_of_pos_left hl hn]
      exact Nat.lt_of_mul_lt_mul_left hlt
  · have hl := size n (by omega) le_rfl
    rw [hend] at hl
    change n.gcd (A n) = 1
    have hw : n.gcd (A n) ≤ 1 := Nat.le_of_mul_le_mul_left (by simpa using hl) hn
    have := Nat.gcd_pos_of_pos_left (A n) hn
    omega
  · intro i hi hin
    have he := scale i hi hin.le
    have he' := scale (i+1) (by omega) hin
    rcases hstep i hi hin with ⟨hg,hc,hs⟩|⟨hg,hc,hs⟩
    · refine Or.inl ⟨hg,hc,Nat.eq_of_mul_eq_mul_left ht ?_⟩
      rw [hs] at he'
      nlinarith only [he,he']
    · refine Or.inr ⟨hg,hc,Nat.eq_of_mul_eq_mul_left ht ?_⟩
      rw [← Nat.mul_assoc,he',he,Nat.mul_assoc,hs]

theorem unit_odd {n L : ℕ} {A : ℕ → ℕ}
    (hn : 100 ≤ n) (hl : 4*L < n) (ho : Odd n)
    (hmin : ∀ i, L ≤ i → i < n → i * n.gcd (A i) < n)
    (he : Nat.Coprime n (A n)) {i : ℕ} (hi : n ≤ 3*i) (hin : i ≤ n) :
    Nat.Coprime n (A i) := by
  rcases hin.eq_or_lt with rfl|hlt
  · exact he
  have hh := hmin i (by omega) hlt
  have hg : n.gcd (A i) < 3 := by
    by_contra! h
    have := Nat.mul_le_mul_left i h
    omega
  change n.gcd (A i) = 1
  have := Nat.gcd_pos_of_pos_left (A i) (by omega : 0 < n)
  have h2 := Nat.gcd_dvd_left n (A i)
  by_contra h
  rw [show n.gcd (A i) = 2 by omega] at h2
  obtain ⟨k,hk⟩ := ho
  omega

/-- If n and R are even, every odd interior offset in the last half
divides by at least three. The scaled numerator contracts every two steps.
At a sufficiently late prime p this forces A(p)=C(p)=p. -/
theorem prime_band {n L R k p : ℕ} {A C : ℕ → ℕ} (hn : 100 ≤ n)
    (hl : 4*L < n) (he : 2 ∣ n) (hr : 2 ∣ R) (hR : R ≤ n+7)
    (hdata : ∀ i, L ≤ i → i ≤ n → 0 < C i ∧ 0 < A i ∧ A i ≤ 6*n ∧
      n*C i ≤ (i+R)*A i+n ∧ (i+R)*A i < n*C i+6*A i+6*n)
    (hmin : ∀ i, L ≤ i → i < n → i * n.gcd (A i) < n)
    (hstep : ∀ i, L ≤ i → i < n →
      let g := (C i).gcd i
      (g=1 ∧ C (i+1)=C i+i+R ∧ A (i+1)=A i+n) ∨
      (1<g ∧ C (i+1)*g=C i ∧ A (i+1)*g=A i))
    (hk : 2*n ≤ 3^k) (hp : p.Prime) (hlo : n+4*k+2 ≤ 2*p) (hhi : p+10 ≤ n) :
    n ≤ p+R+1 ∧ p+R < n+18 := by
  have unit (i : ℕ) (hi : n ≤ 2*i) (hj : i < n) : ¬ 2 ∣ A i := by
    intro he'
    have hv := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega : 0 < n))
      (Nat.dvd_gcd he he')
    have := Nat.mul_le_mul_left i hv
    have h := hmin i (by omega) hj
    omega
  have nod (i : ℕ) (hi : n ≤ 2*i) (hj : i < n) : ¬ 2 ∣ (C i).gcd i := by
    intro h
    rcases hstep i (by omega) hj with ⟨hg,_⟩|⟨_,_,hs⟩
    · omega
    · exact unit i hi hj (hs ▸ dvd_mul_of_dvd_right h _)
  have oddval (i : ℕ) (hi : n ≤ 2*i) (hj : i < n) (he' : 2 ∣ i) :
      ¬ 2 ∣ C i := fun h => nod i hi hj (Nat.dvd_gcd h he')
  have forced (i : ℕ) (hi : n+2 ≤ 2*i) (hj : i+1 < n) (ho : ¬ 2 ∣ i) :
      3 ≤ (C i).gcd i ∧ A (i+1)*(C i).gcd i=A i := by
    have hodd := oddval (i-1) (by omega) (by omega) (by omega)
    have hodd' : ¬ 2 ∣ C i := by
      rcases hstep (i-1) (by omega) (by omega) with ⟨_,hx,_⟩|⟨_,hx,_⟩
      · rw [show i-1+1=i by omega] at hx
        omega
      · rw [show i-1+1=i by omega] at hx
        exact fun h => hodd (hx ▸ dvd_mul_of_dvd_left h _)
    have hnxt := oddval (i+1) (by omega) hj (by omega)
    rcases hstep i (by omega) (by omega) with ⟨_,hx,_⟩|⟨hg,_,hs⟩
    · omega
    · have := nod i (by omega) (by omega)
      exact ⟨by omega,hs⟩
  have contract (i : ℕ) (hi : n+2 ≤ 2*i) (hj : i+2 < n) (ho : ¬ 2 ∣ i) :
      3*A (i+2) ≤ A i+3*n := by
    obtain ⟨hg,ha⟩ := forced i hi (by omega) ho
    have hd := Nat.mul_le_mul_left (A (i+1)) hg
    rw [ha] at hd
    have hh : A (i+2) ≤ A (i+1)+n := by
      change A (i+1+1) ≤ _
      rcases hstep (i+1) (by omega) (by omega) with ⟨_,_,hs⟩|⟨hg,_,hs⟩
      · exact hs.le
      · have := Nat.le_mul_of_pos_right (A (i+1+1)) (by omega : 0 < (C (i+1)).gcd (i+1))
        omega
    omega
  have decay (a i : ℕ) (hi : n+4*a+2 ≤ 2*i) (hj : i < n) (ho : ¬ 2 ∣ i) :
      3^a*(2*A i) ≤ 3^a*(3*n)+9*n := by
    induction a generalizing i with
    | zero =>
      have := (hdata i (by omega) hj.le).2.2.1
      simp only [pow_zero,one_mul]
      omega
    | succ a ih =>
      have h := ih (i-2) (by omega) (by omega) (by omega)
      have hc := contract (i-2) (by omega) (by omega) (by omega)
      rw [show i-2+2=i by omega] at hc
      rw [pow_succ]
      nlinarith only [h,Nat.mul_le_mul_left (3^a) hc]
  have hpo : ¬ 2 ∣ p := hp.eq_two_or_odd.elim (by omega) (fun h => by omega)
  have ht : A p < 3*p := by
    by_contra! h
    have hd := decay k p hlo (by omega) hpo
    have hq : 3*n+6 ≤ 2*A p := by omega
    have hs := Nat.mul_le_mul_left (3^k) hq
    rw [Nat.mul_add] at hs
    omega
  have hf := (forced p (by omega) (by omega) hpo).1
  have hg : (C p).gcd p = p :=
    (Nat.dvd_prime hp).mp (Nat.gcd_dvd_right _ _) |>.resolve_left (by omega)
  obtain ⟨hc,ha,_,hu,hb⟩ := hdata p (by omega) (by omega)
  have hap : A p=p := by
    have hd := (forced p (by omega) (by omega) hpo).2
    rw [hg] at hd
    have ho := unit p (by omega) (by omega)
    have hh : A (p+1) < 3 := Nat.lt_of_mul_lt_mul_right (by rwa [hd])
    rcases (by omega : A (p+1)=0 ∨ A (p+1)=1 ∨ A (p+1)=2) with h|h|h <;>
      rw [h] at hd <;> omega
  rw [hap] at hu hb
  have hcp : C p=p := by
    have hlt : C p < 2*p := by
      by_contra! h
      have hpr : p+R+3 ≤ 2*n := by omega
      nlinarith only [hu,Nat.mul_le_mul_right p hpr,Nat.mul_le_mul_left n h,hlo,Nat.zero_le k]
    obtain ⟨j,hj⟩ : p ∣ C p := by
      have h := Nat.gcd_dvd_left (C p) p
      rwa [hg] at h
    have hj' : j < 2 := Nat.lt_of_mul_lt_mul_left (by rw [← hj,Nat.mul_comm p];exact hlt)
    rcases (by omega : j=0 ∨ j=1) with h|h <;> rw [h] at hj <;> omega
  rw [hcp] at hu hb
  constructor
  · by_contra! h
    nlinarith only [hu,Nat.mul_le_mul_right p (show p+R+2 ≤ n by omega),hlo,Nat.zero_le k]
  · by_contra! h
    nlinarith only [hb,Nat.mul_le_mul_right p h,hlo,Nat.zero_le k]

section Primes

/-
The following argument refines the central binomial coefficient proof in
Mathlib/NumberTheory/Bertrand.lean by allowing a set of exceptions.
Copyright (c) 2020 Patrick Stevens. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Patrick Stevens, Bolton Bailey
See also @Alewawa's one-exception variant.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a213536.R1.H2.R1.H1.lean (via LTS Wiki)
-/
open Nat

theorem binomial_exceptions {m : ℕ} (hm : 2 < m) (E : Finset ℕ)
    (small : ∀ p, p.Prime → p ≤ Nat.sqrt (2*m) → p ∈ E)
    (large : ∀ p, p.Prime → m < p → p ≤ 2*m → p ∈ E) :
    m.centralBinom ≤ (2*m)^E.card * 4^(2*m/3) := by
  let f (p : ℕ) := p ^ m.centralBinom.factorization p
  let S := {p ∈ Finset.range (2*m+1) | p.Prime}
  have hprod : ∏ p ∈ S, f p = m.centralBinom := by
    refine Eq.trans ?_ m.prod_pow_factorization_centralBinom
    refine Finset.prod_filter_of_ne fun p _ h => ?_
    contrapose h
    unfold f
    rw [factorization_eq_zero_of_not_prime _ h, pow_zero]
  rw [← hprod,← Finset.prod_filter_mul_prod_filter_not S (· ∈ E)]
  apply mul_le_mul'
  · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2*m)).trans ?_
    · exact pow_factorization_choose_le (by omega)
    rw [Finset.prod_const]
    exact pow_right_mono₀ (by omega : 1 ≤ 2*m)
      (Finset.card_le_card fun p hp => (Finset.mem_filter.mp hp).2)
  · refine le_trans ?_ (primorial_le_four_pow (2*m/3))
    let U := {p ∈ Finset.range (2*m/3+1) | p.Prime}
    let B := S.filter (· ∉ E)
    have low (p : ℕ) (h : p ∈ B) : p ≤ m := by
      simp only [B,S,Finset.mem_filter,Finset.mem_range] at h
      exact le_of_not_gt (fun hh => h.2 (large p h.1.2 hh (by omega)))
    have sub : ∏ p ∈ B, f p = ∏ p ∈ B ∩ U, f p := by
      symm
      refine Finset.prod_subset (Finset.inter_subset_left) ?_
      intro p hp hn
      have hprime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have ht : 2*m < 3*p := by
        by_contra! h
        apply hn
        exact Finset.mem_inter.mpr ⟨hp, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega),hprime⟩⟩
      unfold f
      rw [factorization_centralBinom_of_two_mul_self_lt_three_mul hm (low p hp) ht,pow_zero]
    rw [sub]
    refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
    · obtain ⟨hb,hu⟩ := Finset.mem_inter.mp hp
      have hprime := (Finset.mem_filter.mp hu).2
      have hgt : Nat.sqrt (2*m) < p :=
        lt_of_not_ge (fun h => (Finset.mem_filter.mp hb).2 (small p hprime h))
      exact (pow_right_mono₀ hprime.one_lt.le
        (Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp hgt))).trans (pow_one p).le
    exact Finset.prod_le_prod_of_subset_of_one_le' Finset.inter_subset_right
      (fun p hp _ => (Finset.mem_filter.mp hp).2.one_lt.le)

theorem cutoff_power (k : ℕ) (hk : 32 ≤ k) : 2*(16*(k+1))^2 ≤ 2^k := by
  induction k,hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ 2 k]
    nlinarith only [ih,hk,Nat.mul_le_mul_left k hk]

theorem many_primes {m : ℕ} (hm : 262144 ≤ 2*m) :
    ∃ k p q : ℕ, 2*(2*m) ≤ 3^k ∧ 2*m+4*k+2 ≤ 2*p ∧
      p.Prime ∧ p+20 ≤ q ∧ q.Prime ∧ q+10 ≤ 2*m := by
  let a := Nat.sqrt (2*m)
  let k := a/16
  have ha : 512 ≤ a := Nat.le_sqrt.mpr hm
  have hk : 32 ≤ k := by unfold k;omega
  have hpow : 2*(2*m) ≤ 2^k := by
    have hlt : 2*m ≤ (16*(k+1))^2 := by
      have hh : a < 16*(k+1) := by unfold k; omega
      exact (Nat.sqrt_lt'.mp hh).le
    exact (Nat.mul_le_mul_left 2 hlt).trans (cutoff_power k hk)
  have lo : 2*(2*m) ≤ 3^k := hpow.trans (Nat.pow_le_pow_left (by decide) k)
  by_contra! h
  have middle : ∃ r : ℕ, ∀ p : ℕ, p.Prime → m+2*k < p → p+10 ≤ 2*m →
      r ≤ p ∧ p < r+20 := by
    by_cases hex : ∃ p : ℕ, p.Prime ∧ m+2*k < p ∧ p+10 ≤ 2*m
    · let r := Nat.find hex
      obtain ⟨hp,hr,_⟩ := Nat.find_spec hex
      refine ⟨r,fun p hpr hl hu => ⟨Nat.find_min' hex ⟨hpr,hl,hu⟩,?_⟩⟩
      by_contra! hx
      have := h k r p lo (by unfold r at *; omega) hp hx hpr
      omega
    · exact ⟨0,fun p hp hl hu => (hex ⟨p,hp,hl,hu⟩).elim⟩
  obtain ⟨r,hr⟩ := middle
  let E := Finset.Icc 1 a ∪ Finset.Ioc m (m+2*k) ∪
    Finset.Icc r (r+19) ∪ Finset.Ioc (2*m-10) (2*m)
  have card : E.card ≤ a+2*k+30 := by
    refine (Finset.card_union_le _ _).trans ?_
    have h1 := Finset.card_union_le (Finset.Icc 1 a) (Finset.Ioc m (m+2*k))
    have h2 := Finset.card_union_le (Finset.Icc 1 a ∪ Finset.Ioc m (m+2*k)) (Finset.Icc r (r+19))
    simp only [Nat.card_Icc,Nat.card_Ioc] at h1 h2 ⊢
    omega
  have small (p : ℕ) (hp : p.Prime) (hs : p ≤ a) : p ∈ E := by
    simp only [E, Finset.mem_union,Finset.mem_Icc,Finset.mem_Ioc]
    exact Or.inl (Or.inl (Or.inl ⟨hp.one_lt.le,hs⟩))
  have large (p : ℕ) (hp : p.Prime) (hl : m < p) (hu : p ≤ 2*m) : p ∈ E := by
    simp only [E,Finset.mem_union,Finset.mem_Icc,Finset.mem_Ioc]
    by_cases h1 : m+2*k < p
    · by_cases h2 : p+10 ≤ 2*m
      · have := hr p hp h1 h2
        omega
      · omega
    · omega
  have hu := binomial_exceptions (by omega : 2 < m) E small large
  have hl := Nat.four_pow_lt_mul_centralBinom m (by omega)
  have scale : k*(E.card+1)+2*(2*m/3) ≤ 2*m := by
    have hka : 16*k ≤ a := by unfold k;omega
    have hh : E.card+1 ≤ 2*a := by omega
    have hq : a*a ≤ 2*m := Nat.sqrt_le _
    have hprod := Nat.mul_le_mul hka hh
    nlinarith only [hprod,hq, Nat.div_mul_le_self (2*m) 3, hm]
  apply (not_le_of_gt hl)
  calc
    m*m.centralBinom ≤ 2*m*((2*m)^E.card * 4^(2*m/3)) :=
      Nat.mul_le_mul (by omega) hu
    _ = (2*m)^(E.card+1)*4^(2*m/3) := by rw [pow_succ];ring
    _ ≤ (2^k)^(E.card+1)*4^(2*m/3) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    _ = 2^(k*(E.card+1)+2*(2*m/3)) := by rw [pow_add 2, pow_mul 2 k, pow_mul 2 2];rfl
    _ ≤ 2^(2*m) := Nat.pow_le_pow_right (by decide) scale
    _ = 4^m := by rw [pow_mul];rfl

/- Two separated primes away from the endpoints. The finite range uses
explicit prime pairs valid on whole intervals of n. -/
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem separated_primes (n : ℕ) (hn : 100 ≤ n) (he : Even n) :
    ∃ k p q : ℕ, 2*n ≤ 3^k ∧ n+4*k+2 ≤ 2*p ∧ p.Prime ∧
      p+20 ≤ q ∧ q.Prime ∧ q+10 ≤ n := by
  by_cases h100 : n ≤ 112
  · exact ⟨5,67,89,by omega,by omega,by norm_num,by decide,by norm_num,by omega⟩
  by_cases h113 : n ≤ 140
  · exact ⟨6,83,103,by omega,by omega,by norm_num,by decide,by norm_num,by omega⟩
  by_cases h141 : n ≤ 192
  · exact ⟨6,109,131,by omega,by omega,by norm_num,by decide,by norm_num,by omega⟩
  by_cases h193 : n ≤ 288
  · exact ⟨6,157,181,by omega,by omega,by norm_num,by decide,by norm_num,by omega⟩
  by_cases h289 : n ≤ 484
  · exact ⟨7,257,277,by omega,by omega,by norm_num,by decide,by norm_num,by omega⟩
  by_cases h485 : n ≤ 856
  · exact ⟨7,443,467,by omega,by omega,by norm_num,by decide,by norm_num,by omega⟩
  by_cases h857 : n ≤ 1588
  · exact ⟨8,811,839,by omega,by omega,by norm_num,by decide,by norm_num,by omega⟩
  by_cases h1589 : n ≤ 3084
  · exact ⟨8,1559,1579,by omega,by omega,by norm_num,by decide,by norm_num,by omega⟩
  by_cases h3085 : n ≤ 6044
  · exact ⟨9,3041,3067,by omega,by omega,by norm_num,by decide,by norm_num,by omega⟩
  by_cases h6045 : n ≤ 11972
  · exact ⟨10,6007,6029,by omega,by omega,by norm_num,by decide,by norm_num,by omega⟩
  by_cases h11973 : n ≤ 23836
  · exact ⟨10,11939,11959,by omega,by omega,by norm_num,by decide,by norm_num,by omega⟩
  by_cases h23837 : n ≤ 47556
  · exact ⟨11,23801,23827,by omega,by omega,by norm_num,by decide,by norm_num,by omega⟩
  by_cases h47557 : n ≤ 94992
  · exact ⟨12,47521,47543,by omega,by omega,by norm_num,by decide,by norm_num,by omega⟩
  by_cases h94993 : n ≤ 189816
  · exact ⟨12,94933,94961,by omega,by omega,by norm_num,by decide,by norm_num,by omega⟩
  by_cases h189817 : n ≤ 262143
  · exact ⟨13,189767,189799,by omega,by omega,by norm_num,by decide,by norm_num,by omega⟩
  obtain ⟨m,hm⟩ := he
  rw [show n=2*m by omega]
  exact many_primes (by omega)

end Primes

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_oeis_a262922_R1_H2_R1_H2_R1.H2 := by
  intro hstart hodd R u T N d hR hu ht hper haff _ hres _ _
  obtain ⟨x,_,_,_,hreset,_⟩ := hres
  obtain ⟨b,w,L,y,hb,hL,hy,hy0,hd0,hd1,hdR,hup,hlo,seed⟩ :=
    hstart R u T N d hR hu ht hper haff ⟨x,hreset⟩
  let X (i : ℕ) := sequence R u (N+(b+i))
  let s (i : ℕ) := (d (b+i)).val
  let D (i : ℕ) := T / T.gcd (s i)
  have hs (i : ℕ) : s i ≤ 6*T := Nat.le_of_lt_succ (d _).isLt
  have law (i k : ℕ) : X (i+1)+k*s (i+1) =
      if (X i+k*s i).gcd (T*w+i+k*T) = 1 then
        X i+k*s i+(T*w+i+k*T)+R else (X i+k*s i) / (X i+k*s i).gcd (T*w+i+k*T) := by
    dsimp only [X,s]
    rw [← affine hper haff (b+(i+1)) k, ← affine hper haff (b+i) k,
      show N+(b+(i+1))+k*T=N+(b+i)+k*T+1 by omega,
      OMA.S_oeis_a262922.sequence,show N+(b+i)+k*T+2=T*w+i+k*T by omega]
  have hit : ∃ j, L ≤ j ∧ T*X j=s j*(T*w+j) := by
    let k := b+L
    have hk : b+L ≤ k*T := Nat.le_mul_of_pos_right k ht
    let j := x+k*T-b
    have hj : b+j=x+k*T := by unfold j;omega
    have hd := d_period (d:=fun i => (d i).val) (fun i => by rw [hper]) x k
    refine ⟨j,by unfold j; omega,?_⟩
    dsimp only [X,s]
    rw [hj,← Nat.add_assoc N x,affine hper haff x k,hd,
      show T*w+j=N+x+2+k*T by omega]
    nlinarith only [hreset.2.2]
  change X L = w*s L+y at hy0
  obtain ⟨J,C,hj,hc,hend,hpos,hstep⟩ := ordinary_segment hL X s
    (fun i => positive hu _ _) law (by omega) hit
  have hcy : C L=y := by omega
  have hp (i : ℕ) : 0 < D i :=
    Nat.div_pos (Nat.gcd_le_left _ ht) (Nat.gcd_pos_of_pos_left _ ht)
  have hdj : D J ∣ J := (divides_scale ht (s J) J).mpr
    ⟨C J,by rw [hend,Nat.mul_comm J]⟩
  have hg (i : ℕ) (hi : L ≤ i) (hij : i < J) : D i ∣ D (i+1) := by
    apply den_grows ht
    rcases hstep i hi hij with ⟨_,_,h⟩|⟨_,_,h⟩
    · exact Or.inl h
    · exact Or.inr ⟨_,h⟩
  change 4*L < D L at hd0
  change 100 ≤ D L at hd1
  change R ≤ D L+7 at hdR
  obtain ⟨n,hln,hnj,hen,hmin,hdiv⟩ := initial_hit hp (by omega) hg
    ⟨hj,Nat.le_of_dvd (by omega : 0 < J) hdj⟩
  have hdn := Nat.le_of_dvd (by omega : 0 < n) (hdiv L le_rfl hln.le)
  have hn : 100 ≤ n := by omega
  have hln' : 4*L < n := by omega
  have hrn : R ≤ n+7 := by omega
  have hsub (i : ℕ) (hi : L ≤ i) (hin : i < n) := hstep i hi (hin.trans_le hnj)
  obtain ⟨A,hdata,hsmall,hunit,hscale,hwalk⟩ := scale_window ht hL hln hn hs
    (fun i hi hin => hpos i hi (hin.trans hnj)) hsub (by rw [hcy];exact hup)
    (by rw [hcy];exact hlo) hdiv hmin hen
  rcases Nat.even_or_odd n with he|ho
  · have h2 := even_iff_two_dvd.mp he
    rcases Nat.even_or_odd R with hr|hr
    · obtain ⟨k,p,q,hk,hp,hp',hpq,hq',hq⟩ := separated_primes n hn he
      have hband (z : ℕ) := prime_band (p:=z) hn hln' h2 (even_iff_two_dvd.mp hr) hrn hdata hsmall hwalk hk
      have h1 := hband p hp' hp (by omega)
      have h2' := hband q hq' (by omega) hq
      omega
    · exact odd_offset_excludes_even ht hr hn h2 hln' hnj hstep
        (fun _ hi hin hh => stable_half hen hmin hdiv hi hin hh) hend
  · apply hodd R L n C A hR hL hln' hn hrn ho _ hdata hsmall
      (fun _ hi hin => unit_odd hn hln' ho hsmall hunit hi hin) hwalk
    rcases seed with ⟨hl,hy,hr,hs,hs'⟩|⟨hl,hr,hbig⟩
    · change (R-7)*s L < T at hs
      change T ≤ (R+12)*s L at hs'
      refine Or.inl ⟨hl,hcy.trans hy,hr,?_,?_⟩
      · have hlt : T*((R-7)*A L) < T*n := by
          rw [Nat.mul_left_comm, hscale]
          nlinarith only [Nat.mul_lt_mul_of_pos_left hs (by omega : 0 < n)]
        exact Nat.lt_of_mul_lt_mul_left hlt
      · apply Nat.le_of_mul_le_mul_left _ ht
        rw [Nat.mul_left_comm T (R+12),hscale]
        nlinarith only [Nat.mul_le_mul_left n hs']
    · exact Or.inr ⟨hl,hr,hbig.trans hdn⟩

end OMA.R_oeis_a262922_R1_H2_R1_H2_R1_H2_R1
