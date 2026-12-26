import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1


open Finset
private def wt (s : Finset ℕ) := ∑ x ∈ s, x
private def hits (s : Finset ℕ) (i : ℕ) := ∃ t ⊆ s, wt t = i
private def band (s : Finset ℕ) (a : ℕ) :=
  ∀ i, a ≤ i → i + a ≤ wt s → hits s i

private lemma add_hit {s : Finset ℕ} {d i : ℕ} (hd : d ∉ s) (h : hits s i) :
    hits (insert d s) (d+i) := by
  obtain ⟨t,ht,rfl⟩ := h
  exact ⟨insert d t, insert_subset_insert d ht, sum_insert (fun h => hd (ht h))⟩

private lemma old_hit {s : Finset ℕ} {d i : ℕ} (h : hits s i) :
    hits (insert d s) i := by
  obtain ⟨t,ht,rfl⟩ := h
  exact ⟨t,ht.trans (subset_insert _ _), rfl⟩

private lemma add_band {s : Finset ℕ} {d a : ℕ} (hd : d ∉ s) (h : band s a)
    (hb : d + 2*a ≤ wt s + 1) : band (insert d s) a := by
  intro i hi hu
  rw [show wt (insert d s) = d + wt s from sum_insert hd] at hu
  by_cases lo : i+a ≤ wt s
  · exact old_hit (h _ hi lo)
  · rw [show i=d+(i-d) by omega]
    exact add_hit hd (h _ (by omega) (by omega))

private def sig (n : ℕ) := ∑ d ∈ n.divisors, d

private lemma sig_mul {a b : ℕ} (h : a.Coprime b) :
    sig (a*b) = sig a * sig b := h.sum_divisors_mul

private def testChain (B K L S : ℕ) : ℕ → ℕ → List ℕ → Bool
  | _,u,[] => decide (S ≤ u)
  | p,u,d::ds => decide (p < d ∧ d < B ∧ d ∣ B ∧ (d ≤ K ∨ d+2*L ≤ u)) &&
      testChain B K L S d (u+d) ds

private lemma chain {B K L S M v : ℕ} {z : Finset ℕ}
    (includeCoin : ∀ x, x ∣ B*M → x < B*M → x+2*L ≤ wt z → x ∈ z)
    (dvd : v ∣ M) (pos : 0 < v) (mp : 0 < M) (init : K*v+2*L ≤ wt z)
    (ds : List ℕ) (cert : testChain B K L S 0 0 ds) : S*v ≤ wt z := by
  have vM : v ≤ M := Nat.le_of_dvd mp dvd
  suffices ∀ ds p u, testChain B K L S p u ds →
      ∀ t ⊆ z, wt t = u*v → (∀ a ∈ t, a ≤ p*v) → S*v ≤ wt z by
    exact this ds 0 0 cert ∅ (empty_subset _) (by simp [wt]) (by simp)
  intro xs
  induction xs with
  | nil =>
    intro p u h t sub e _
    have le : S ≤ u := by simpa [testChain] using h
    exact (Nat.mul_le_mul_right _ le).trans (e ▸ (show wt t ≤ wt z from sum_le_sum_of_subset sub))
  | cons d ds ih =>
    intro p u h t sub e small
    simp only [testChain, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨lt,dB,div,grow⟩,rest⟩ := h
    have w : wt t ≤ wt z := sum_le_sum_of_subset sub
    have bound : d*v+2*L ≤ wt z := by
      rcases grow with a|a
      · have := Nat.mul_le_mul_right v a; omega
      · have a1 := Nat.mul_le_mul_right v a
        rw [add_mul] at a1
        have a2 := Nat.mul_le_mul_left (2*L) (show 1 ≤ v from pos)
        rw [mul_one] at a2
        omega
    have lt2 : d*v < B*M :=
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right dB pos) (Nat.mul_le_mul_left B vM)
    have mem := includeCoin _ (Nat.mul_dvd_mul div dvd) lt2 bound
    have no : d*v ∉ t := fun h => (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_right lt pos)) (small _ h)
    refine ih _ _ rest (insert (d*v) t) (insert_subset mem sub) ?_ ?_
    · rw [show wt (insert (d*v) t) = d*v+wt t from sum_insert no,e,add_mul,add_comm]
    · intro a ha
      rcases mem_insert.mp ha with rfl | hh
      · exact le_rfl
      · exact (small _ hh).trans (Nat.mul_le_mul_right _ lt.le)

private def bounded (W v : ℕ) := ∀ p : ℕ, p.Prime → p ∣ v → p ≤ W

private lemma bound_prod {W x y : ℕ} (hx : bounded W x) (hy : bounded W y) :
    bounded W (x*y) := by
  intro p hp hd
  exact (hp.dvd_mul.mp hd).elim (hx p hp) (hy p hp)
private lemma bound_pwr {W x : ℕ} (hx : x.Prime) (hl : x ≤ W) (e : ℕ) :
    bounded W (x^e) := by
  intro p hp hd
  rw [(Nat.prime_dvd_prime_iff_eq hp hx).mp (hp.dvd_of_dvd_pow hd)]
  exact hl

private lemma extendChain {B K L S M W : ℕ} {z : Finset ℕ}
    (includeCoin : ∀ x, x ∣ B*M → x < B*M → x+2*L ≤ wt z → x ∈ z)
    (init : K+2*L ≤ wt z) (step : K*W+2*L ≤ S)
    (ds : List ℕ) (cert : testChain B K L S 0 0 ds)
    (mx : bounded W M) (hp : 0 < M) : S*M ≤ wt z := by
  suffices ∀ v, v ∣ M → S*v ≤ wt z from this M (dvd_refl _)
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro hv
    have vp := Nat.pos_of_dvd_of_pos hv hp
    refine chain includeCoin hv vp hp ?_ ds cert
    by_cases one : v = 1
    · simpa [one] using init
    obtain ⟨p,pr,dv⟩ := Nat.exists_prime_and_dvd one
    have lim := mx p pr (dvd_trans dv hv)
    obtain ⟨u,rfl⟩ := dv
    have up := Nat.pos_of_mul_pos_left vp
    have ul : u < p*u := by simpa using Nat.mul_lt_mul_of_pos_right pr.one_lt up
    have sm := ih u ul (dvd_trans (dvd_mul_left _ _) hv)
    have t := Nat.mul_le_mul_right u ((Nat.add_le_add_right (Nat.mul_le_mul_left K lim) (2*L)).trans step)
    rw [add_mul,mul_assoc] at t
    have extra := Nat.mul_le_mul_left (2*L) (show 1 ≤ u from up)
    rw [mul_one] at extra
    omega

/-- sum of divisors of a prime power, peeled once. -/
private lemma sig_pow_succ {s : ℕ} (hs : s.Prime) (h : ℕ) :
    sig (s^(h+1)) = 1 + s * sig (s^h) := by
  unfold sig
  rw [Nat.sum_divisors_prime_pow hs, Nat.sum_divisors_prime_pow hs,
    Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, pow_succ]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma sig_eq (n : ℕ) : sig n = ∑ i ∈ n.properDivisors, i + n := by
  unfold sig
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]

/-- sigma (B*M) ≥ sigma B * M. -/
private lemma sig_ge (B M : ℕ) (hM : 0 < M) (hB : 0 < B) : sig B * M ≤ sig (B*M) := by
  unfold sig
  rw [Finset.sum_mul]
  have inj : Set.InjOn (fun d => d*M) (B.divisors : Set ℕ) := by
    intro x _ y _ hxy
    exact Nat.eq_of_mul_eq_mul_right hM hxy
  rw [← Finset.sum_image (f := fun x => x) (g := fun d => d*M) (fun x hx y hy h => inj hx hy h)]
  apply Finset.sum_le_sum_of_subset
  intro x hx
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
  have := Nat.mem_divisors.mp hd
  exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul this.1 (dvd_refl M), by positivity⟩

private lemma concludeTop {B K L S M W s h : ℕ}
    (sP : s.Prime) (cop : Nat.Coprime (B*M) s) (hh : 0 < h) (hs : 81 ≤ s)
    (mx : bounded W M) (mp : 0 < M) (oddm : Odd (B*M)) (hL : 1 ≤ L)
    (step : K*W+2*L ≤ S) (hS : S + B ≤ sig B)
    (cap1 : B + 6*L ≤ 3*S) (cap2 : B + 82*L ≤ 80*S)
    (big : (s+2)*L ≤ S*M)
    (ds : List ℕ) (cert : testChain B K L S 0 0 ds)
    (b : Finset ℕ) (sb : ∀ d ∈ b, d ∣ B ∧ d < B) (hb : band b L) (wi : K+2*L ≤ wt b)
    (small : ∀ E : ℕ, 0 < E → E < L → 2*(B*M*s^h)+E = sig (B*M*s^h) → hits b E)
    (hw : (B*M*s^h).Weird) (defi : ∀ d ∈ (B*M*s^h).properDivisors, d.Deficient) : False := by
  classical
  have np : 0 < B*M*s^h := hw.1.pos
  have spos : 0 < s := sP.pos
  have mpos : 0 < B*M := Nat.pos_of_mul_pos_right np
  have Bpos : 0 < B := Nat.pos_of_mul_pos_right mpos
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have mn : B*M < B*M*s^h := by
    have : B*M*1 < B*M*s^h := Nat.mul_lt_mul_of_pos_left (by omega) mpos
    simpa using this
  -- maximal band among proper divisors of m
  let m := B*M
  let family := m.properDivisors.powerset.filter (fun u => band u L)
  have bsub : b ⊆ m.properDivisors := by
    intro d hd
    obtain ⟨d1,d2⟩ := sb d hd
    refine Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left d1 M, ?_⟩
    exact lt_of_lt_of_le d2 (Nat.le_mul_of_pos_right B mp)
  have hmc : b ∈ family := mem_filter.mpr ⟨mem_powerset.mpr bsub,hb⟩
  obtain ⟨z,hz,maxz⟩ := exists_max_image family wt ⟨b,hmc⟩
  obtain ⟨hz',bz⟩ := mem_filter.mp hz
  have hsub := mem_powerset.mp hz'
  have closed (x) (hx : x ∣ B*M) (hxl : x < B*M) (bound : x + 2*L ≤ wt z) : x ∈ z := by
    by_contra hnz
    have hxi : x ∈ m.properDivisors := Nat.mem_properDivisors.mpr ⟨hx,hxl⟩
    have hh := maxz (insert x z) (mem_filter.mpr ⟨mem_powerset.mpr
      (insert_subset hxi hsub),add_band hnz bz (by omega)⟩)
    have pos := Nat.pos_of_dvd_of_pos hx mpos
    rw [show wt (insert x z) = x + wt z from sum_insert hnz] at hh
    omega
  have full := extendChain closed (wi.trans (maxz b hmc)) step ds cert mx mp
  -- every proper divisor of m is in z
  have allin : m.properDivisors ⊆ z := by
    intro x hx
    obtain ⟨xd,xl⟩ := Nat.mem_properDivisors.mp hx
    obtain ⟨k,hk⟩ := xd
    have k2 : 3 ≤ k := by
      have kpos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with h0|h0
        · rw [h0] at hk; simp at hk; omega
        · exact h0
      have k1 : k ≠ 1 := by rintro rfl; rw [mul_one] at hk; omega
      have kodd : Odd k := by
        have : Odd (x*k) := hk ▸ oddm
        exact (Nat.odd_mul.mp this).2
      rcases kodd with ⟨j,rfl⟩
      omega
    have x3 : 3*x ≤ B*M := by
      calc 3*x ≤ k*x := Nat.mul_le_mul_right x k2
        _ = B*M := by rw [mul_comm]; exact hk.symm
    have c1 := Nat.mul_le_mul_right M cap1
    have c2 := Nat.mul_le_mul_left (6*L) (show 1 ≤ M from mp)
    rw [mul_one] at c2
    apply closed x ⟨k,hk⟩ xl
    have : (B + 6*L)*M = B*M + 6*L*M := by ring
    have : 3*S*M = 3*(S*M) := by ring
    omega
  have zeq : z = m.properDivisors := Finset.Subset.antisymm hsub allin
  set P := ∑ i ∈ m.properDivisors, i with hPdef
  have wz : wt z = P := by rw [zeq]; rfl
  have bandP : band m.properDivisors L := zeq ▸ bz
  have wP : wt m.properDivisors = P := rfl
  have hsm : sig m = P + m := sig_eq m
  -- P ≥ S*M
  have PSM : S*M ≤ P := by
    have := sig_ge B M mp Bpos
    have h2 := Nat.mul_le_mul_right M hS
    rw [add_mul] at h2
    change sig (B*M) = P + B*M at hsm
    omega
  -- excess
  set n := B*M*s^h with hn
  set Q := ∑ i ∈ n.properDivisors, i with hQ
  have abund : n < Q := hw.1
  obtain ⟨E,hE⟩ := Nat.exists_eq_add_of_lt abund
  -- hE : Q = n + E + 1
  set E1 := E+1 with hE1
  have sign : sig n = 2*n + E1 := by rw [sig_eq]; omega
  -- deficiency of n' = m * s^(h-1)
  obtain ⟨h',rfl⟩ : ∃ h', h = h'+1 := ⟨h-1, by omega⟩
  set n' := B*M*s^h' with hn'
  have nn : n = n'*s := by rw [hn, hn', pow_succ]; ring
  have n'lt : n' < n := by
    rw [nn]
    have : n'*1 < n'*s := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    simpa using this
  have n'mem : n' ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨⟨s, nn⟩, n'lt⟩
  have dn' := defi n' n'mem
  unfold Nat.Deficient at dn'
  have sign' : sig n' + 1 ≤ 2*n' := by rw [sig_eq]; omega
  have copp : Nat.Coprime (B*M) (s^(h'+1)) := Nat.Coprime.pow_right _ cop
  have copp' : Nat.Coprime (B*M) (s^h') := Nat.Coprime.pow_right _ cop
  have sig_n : sig n = sig (B*M) + s * sig n' := by
    rw [hn, sig_mul copp, sig_pow_succ sP, hn', sig_mul copp']
    ring
  have Ebound : E1 + s ≤ sig (B*M) := by
    have t1 := Nat.mul_le_mul_left s sign'
    have t2 : s*(2*n') = 2*n := by rw [nn]; ring
    rw [mul_add, mul_one, t2] at t1
    omega
  change sig (B*M) = P + B*M at hsm
  -- representation of E1 by proper divisors of n
  have mdvd : B*M ∣ n := ⟨s^(h'+1), by rw [hn]⟩
  have pd_m_sub : m.properDivisors ⊆ n.properDivisors := by
    intro x hx
    obtain ⟨xd,xl⟩ := Nat.mem_properDivisors.mp hx
    exact Nat.mem_properDivisors.mpr ⟨dvd_trans xd mdvd, lt_trans xl mn⟩
  have rep : ∃ w ⊆ n.properDivisors, wt w = E1 := by
    by_cases c1 : E1 < L
    · obtain ⟨w,hw',e⟩ := small E1 (by omega) c1 sign.symm
      exact ⟨w, hw'.trans (bsub.trans pd_m_sub), e⟩
    by_cases c2 : E1 + L ≤ P
    · obtain ⟨w,hw',e⟩ := bandP E1 (by omega) (by rw [wP]; exact c2)
      exact ⟨w, hw'.trans pd_m_sub, e⟩
    -- large case: E1 = x + s*y
    push_neg at c1 c2
    have Pbig : (s+2)*L ≤ P := big.trans PSM
    set T := E1 + L - P with hT
    set y0 := (T + s - 1)/s with hy0
    have dm := Nat.div_add_mod (T + s - 1) s
    have mlt := Nat.mod_lt (T + s - 1) spos
    have up0 : s*y0 ≤ T + s - 1 := by rw [hy0]; omega
    have lo0 : T ≤ s*y0 := by rw [hy0]; omega
    set y := max L y0 with hy
    have yL : L ≤ y := le_max_left _ _
    have y0y : y0 ≤ y := le_max_right _ _
    have sy_lo : T ≤ s*y := lo0.trans (Nat.mul_le_mul_left s y0y)
    have sL : s*L + L + L ≤ P := by
      have : (s+2)*L = s*L + L + L := by ring
      omega
    have sy_up : s*y + L ≤ E1 := by
      rcases le_total L y0 with h1|h1
      · rw [show y = y0 from max_eq_right h1]
        have : s ≤ s*L := Nat.le_mul_of_pos_right s (by omega)
        omega
      · rw [show y = L from max_eq_left h1]
        omega
    have y_up : y + L ≤ P := by
      rcases le_total L y0 with h1|h1
      · rw [show y = y0 from max_eq_right h1]
        -- s*y0 ≤ P + m + L ≤ s*(P - L)
        have m_le : B*M + 82*L ≤ 80*P := by
          have c := Nat.mul_le_mul_right M cap2
          have c2 := Nat.mul_le_mul_left (82*L) (show 1 ≤ M from mp)
          rw [mul_one] at c2
          have : (B + 82*L)*M = B*M + 82*L*M := by ring
          have : 80*S*M = 80*(S*M) := by ring
          omega
        by_contra hc
        push_neg at hc
        -- P < y0 + L, so s*(P - L) < s*y0
        have hc' : P - L + 1 ≤ y0 := by omega
        have k1 := Nat.mul_le_mul_left s hc'
        have k2 : 81*(P - L + 1) ≤ s*(P - L + 1) := Nat.mul_le_mul_right _ hs
        omega
      · rw [show y = L from max_eq_left h1]
        omega
    set x := E1 - s*y with hx
    have xL : L ≤ x := by omega
    have xP : x + L ≤ P := by omega
    obtain ⟨X,hX,eX⟩ := bandP x xL (by rw [wP]; omega)
    obtain ⟨Y,hY,eY⟩ := bandP y yL (by rw [wP]; omega)
    let Ys := Y.image (fun d => s*d)
    have disj : Disjoint X Ys := by
      rw [Finset.disjoint_left]
      intro a ha hb'
      obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hb'
      obtain ⟨ad,_⟩ := Nat.mem_properDivisors.mp (hX ha)
      have : s ∣ B*M := dvd_trans (dvd_mul_right s d) ad
      have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.symm cop) this
      exact sP.one_lt.ne' this
    have wYs : wt Ys = s * wt Y := by
      unfold wt
      rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left spos h), Finset.mul_sum]
    refine ⟨X ∪ Ys, ?_, ?_⟩
    · intro a ha
      rcases Finset.mem_union.mp ha with h1|h1
      · exact pd_m_sub (hX h1)
      · obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨dd,dl⟩ := Nat.mem_properDivisors.mp (hY hd)
        refine Nat.mem_properDivisors.mpr ⟨?_, ?_⟩
        · rw [hn, pow_succ]
          exact dvd_trans (Nat.mul_dvd_mul (dvd_refl s) dd) ⟨s^h', by ring⟩
        · rw [nn]
          have : s*d < s*(B*M) := Nat.mul_lt_mul_of_pos_left dl spos
          have : s*(B*M) ≤ n'*s := by
            rw [hn', mul_comm]
            exact Nat.mul_le_mul_right s (Nat.le_mul_of_pos_right _ (by positivity))
          omega
    · show wt (X ∪ Ys) = E1
      rw [show wt (X ∪ Ys) = wt X + wt Ys from Finset.sum_union disj, wYs, eX, eY]
      omega
  obtain ⟨w,hw',e⟩ := rep
  apply hw.2
  refine ⟨np, n.properDivisors \ w, sdiff_subset, ?_⟩
  have eq := sum_sdiff (f := fun i => i) hw'
  unfold wt at e
  omega

private lemma sig_prime {p : ℕ} (h : p.Prime) : sig p = 1+p := by
  simpa [sig, Finset.sum_range_succ] using
    (Nat.sum_divisors_prime_pow (k := 1) (f := fun i => i) h)


private lemma cop_small {x i : ℕ} (X : x.Prime) (lo : 0 < i) (hi : i < x) : i.Coprime x :=
  (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd lo h; omega)).symm

private def geo (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | e+1 => geo q e * q + 1

private lemma sig_pow_geo {q : ℕ} (hq : q.Prime) : ∀ e, sig (q^e) = geo q e
  | 0 => by simp [sig, geo]
  | e+1 => by rw [sig_pow_succ hq, sig_pow_geo hq e, geo]; ring

private lemma geo_mul (q : ℕ) (hq : 1 ≤ q) : ∀ e, (q - 1) * geo q e + 1 = q^(e+1)
  | 0 => by simp [geo]; omega
  | e+1 => by
    have ih := geo_mul q hq e
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q-1, by omega⟩
    simp only [Nat.add_sub_cancel] at ih ⊢
    simp only [geo]
    rw [pow_succ, ← ih]; ring

private lemma pow_le_geo (q : ℕ) : ∀ e, q^e ≤ geo q e
  | 0 => by simp [geo]
  | e+1 => by
    have := pow_le_geo q e
    rw [geo, pow_succ]; nlinarith

private lemma mem_pd {x n : ℕ} (hd : x ∣ n) (hlt : x < n) : x ∈ n.properDivisors :=
  Nat.mem_properDivisors.mpr ⟨hd, hlt⟩

/-- near-perfect inequality: abundance of `m*s^h` forces `2m(s-1) < s*sig m`. -/
private lemma nearPerfect {m s h : ℕ} (sP : s.Prime) (cop : Nat.Coprime m s)
    (ab : 2*(m*s^h) < sig (m*s^h)) : 2*m*(s-1) < s * sig m := by
  have s2 : 2 ≤ s := sP.two_le
  have copp : Nat.Coprime m (s^h) := Nat.Coprime.pow_right _ cop
  rw [sig_mul copp, sig_pow_geo sP] at ab
  have g := geo_mul s (by omega) h
  rw [pow_succ] at g
  set A := geo s h
  set T := s^h
  set sm := sig m
  have k1 : 2*(m*T)*(s-1) < sm*A*(s-1) := Nat.mul_lt_mul_of_pos_right ab (by omega)
  have k2 : sm*A*(s-1) ≤ sm*(s*T) := by
    rw [mul_assoc]
    apply Nat.mul_le_mul_left
    rw [mul_comm A]
    have : T*s = s*T := mul_comm _ _
    omega
  have k3 : (2*m*(s-1))*T < (s*sm)*T := by
    calc (2*m*(s-1))*T = 2*(m*T)*(s-1) := by ring
      _ < sm*A*(s-1) := k1
      _ ≤ sm*(s*T) := k2
      _ = (s*sm)*T := by ring
  exact Nat.lt_of_mul_lt_mul_right k3

/-! ## leaf check for excess E (largest prime s ≥ p) -/

private def chkE (Bd m sm p E : ℕ) : Bool :=
  if 2*m ≤ sm then true else
  if 2*m ≤ p*(2*m - sm) then true else
  (decide (sm ≤ E) || ((sm - E) % (2*m - sm) != 0) || decide ((sm - E)/(2*m - sm) < p) ||
      decide (Bd ≤ m * ((sm-E)/(2*m - sm)))) &&
  (decide (sm/(2*m - sm) + 1 < p) || decide (Bd ≤ m*(sm/(2*m - sm) + 1)*(sm/(2*m - sm) + 1)) ||
      decide (sm ≤ E) || ((sm - E) % (sm/(2*m - sm) + 1) != 0) ||
      (((sm-E)/(sm/(2*m - sm) + 1) + E) % (sm/(2*m - sm) + 1) != 0))

private lemma chkE_sound {Bd m s h p E : ℕ} (sP : s.Prime) (cop : Nat.Coprime m s) (hh : 0 < h)
    (hps : p ≤ s) (top : m * s^h < Bd)
    (eqn : sig (m*s^h) = 2*(m*s^h) + E) (Epos : 0 < E)
    (defm : sig m < 2*m) (defn : sig (m*s^(h-1)) < 2*(m*s^(h-1)))
    (chk : chkE Bd m (sig m) p E = true) : False := by
  have np := nearPerfect sP cop (by omega : 2*(m*s^h) < sig (m*s^h))
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h-1, by omega⟩
  simp only [Nat.add_sub_cancel] at defn
  rw [sig_mul (Nat.Coprime.pow_right _ cop), sig_pow_succ sP] at eqn
  rw [sig_mul (Nat.Coprime.pow_right _ cop)] at defn
  set sm := sig m with hsm
  set A := sig (s^h') with hA
  set T := s^h' with hT
  have hsT : s^(h'+1) = s*T := by rw [pow_succ, mul_comm]
  rw [hsT] at eqn top
  obtain ⟨D, hD⟩ : ∃ D, 2*m = sm + D := ⟨2*m - sm, by omega⟩
  have Dpos : 0 < D := by omega
  obtain ⟨Dn, hDn⟩ : ∃ Dn, 2*(m*T) = sm*A + Dn := ⟨2*(m*T) - sm*A, by omega⟩
  have Dnpos : 0 < Dn := by omega
  obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s-1, by have := sP.one_lt; omega⟩
  have r1 : 1 ≤ r := by have := sP.one_lt; omega
  simp only [Nat.add_sub_cancel] at np
  have key : sm = E + (r+1)*Dn := by
    have e1 : sm * (1 + (r+1)*A) = sm + (r+1)*(sm*A) := by ring
    have e2 : 2*(m*((r+1)*T)) = (r+1)*(2*(m*T)) := by ring
    have e3 : (r+1)*(2*(m*T)) = (r+1)*(sm*A) + (r+1)*Dn := by rw [hDn]; ring
    omega
  have e4 : 2*m*r = sm*r + D*r := by rw [hD]; ring
  have rD : D*r < sm := by
    have : sm*r + D*r < (r+1)*sm := by rw [← e4]; exact np
    have e5 : (r+1)*sm = sm*r + sm := by ring
    omega
  unfold chkE at chk
  rw [if_neg (by omega)] at chk
  have hD' : 2*m - sm = D := by omega
  rw [hD'] at chk
  have pD : p*D < 2*m := by
    have : p*D ≤ (r+1)*D := Nat.mul_le_mul_right D (by omega)
    have e6 : (r+1)*D = D*r + D := by ring
    omega
  rw [if_neg (by omega)] at chk
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at chk
  obtain ⟨c1, c2⟩ := chk
  have s30 : sm - E = (r+1)*Dn := by omega
  have rDn : 0 < (r+1)*Dn := Nat.mul_pos (by omega) Dnpos
  rcases Nat.eq_zero_or_pos h' with h0 | hpos
  · -- h = 1
    subst h0
    have T1 : T = 1 := by rw [hT]; simp
    have A1 : A = 1 := by rw [hA, T1]; simp [sig]
    rw [T1, A1] at hDn
    have DnD : Dn = D := by omega
    rw [DnD] at s30
    rcases c1 with ((c | c) | c) | c
    · omega
    · apply c; rw [s30]; simp
    · rw [s30, Nat.mul_div_cancel _ Dpos] at c; omega
    · rw [s30, Nat.mul_div_cancel _ Dpos] at c
      rw [T1] at top; simp only [mul_one] at top; omega
  · -- h ≥ 2
    obtain ⟨h'', rfl⟩ : ∃ h'', h' = h'' + 1 := ⟨h'-1, by omega⟩
    have hA2 : A = 1 + (r+1) * sig ((r+1)^h'') := by rw [hA, sig_pow_succ sP]
    set A' := sig ((r+1)^h'') with hA'def
    set T' := (r+1)^h'' with hT'
    have hTT : T = (r+1)*T' := by rw [hT, hT', pow_succ]; ring
    have gm := geo_mul (r+1) (by omega) h''
    rw [← sig_pow_geo sP, ← hA'def, pow_succ] at gm
    simp only [Nat.add_sub_cancel] at gm
    rw [← hT'] at gm
    have A'ge : T' ≤ A' := by
      rw [hA'def, hT', sig_pow_geo sP]; exact pow_le_geo _ _
    have T'pos : 0 < T' := by rw [hT']; positivity
    have hA3 : A = A' + (r+1)*T' := by
      rw [hA2]
      have : (r+1)*A' = r*A' + A' := by ring
      have : T'*(r+1) = (r+1)*T' := by ring
      omega
    have lower : sm < (r+1)*D := by
      have e7 : 2*(m*T) = (sm + D)*((r+1)*T') := by rw [hTT, ← hD]; ring
      have e8 : (sm + D)*((r+1)*T') = sm*((r+1)*T') + D*(r+1)*T' := by ring
      have e9 : sm*A = sm*A' + sm*((r+1)*T') := by rw [hA3]; ring
      have e10 : sm*T' ≤ sm*A' := Nat.mul_le_mul_left _ A'ge
      have e11 : sm*T' < ((r+1)*D)*T' := by
        have : D*(r+1)*T' = ((r+1)*D)*T' := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_right e11
    have sdiv : sm / D = r := by
      apply Nat.div_eq_of_lt_le
      · have : r*D = D*r := by ring
        omega
      · omega
    rw [sdiv] at c2
    have s30' : (sm - E) / (r+1) = Dn := by rw [s30, Nat.mul_div_cancel_left _ (by omega)]
    rcases c2 with ((((c | c) | c) | c) | c)
    · omega
    · have : m*(r+1)*(r+1) ≤ m*((r+1)*T) := by
        rw [hTT]
        have : (r+1) ≤ (r+1)*T' := Nat.le_mul_of_pos_right _ T'pos
        calc m*(r+1)*(r+1) = m*(r+1)*(r+1) := rfl
          _ ≤ m*(r+1)*((r+1)*T') := Nat.mul_le_mul_left _ this
          _ = m*((r+1)*((r+1)*T')) := by ring
      omega
    · omega
    · apply c; rw [s30]; simp
    · apply c
      rw [s30']
      have e12 : 2*(m*T) = sm*A + Dn := hDn
      rw [hTT, hA2, key] at e12
      have e13 : Dn + E + (r+1)*(Dn + (E + (r+1)*Dn)*A') = (r+1)*(2*m*T') := by
        rw [show Dn + E + (r+1)*(Dn + (E + (r+1)*Dn)*A') = (E + (r+1)*Dn)*(1 + (r+1)*A') + Dn by ring,
          ← e12]
        ring
      have e14 : (Dn + E + (r+1)*(Dn + (E + (r+1)*Dn)*A')) % (r+1) = 0 := by
        rw [e13]; simp
      rwa [Nat.add_mul_mod_self_left] at e14

/-- generic exponent loop: `W*q^e < T` bound, continuation gets `F*q^e`, `S*geo q e`. -/
private def eLoop (T W q F S : ℕ) (k : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f+1, qk, sq => if W*qk < T then k (F*qk) (S*sq) && eLoop T W q F S k f (qk*q) (sq*q+1) else true

private lemma eLoop_sound {T W q F S : ℕ} {k : ℕ → ℕ → Bool} (hq : 1 ≤ q) :
    ∀ f e, eLoop T W q F S k f (q^e) (geo q e) = true →
      ∀ j, W*q^(e+j) < T → k (F*q^(e+j)) (S*geo q (e+j)) = true := by
  intro f
  induction f with
  | zero => intro e h; simp [eLoop] at h
  | succ f ih =>
    intro e h j hj
    simp only [eLoop] at h
    by_cases hb : W*q^e < T
    · rw [if_pos hb] at h
      simp only [Bool.and_eq_true] at h
      rcases j with _ | j
      · simpa using h.1
      · have h2 : eLoop T W q F S k f (q^(e+1)) (geo q (e+1)) = true := by
          rw [pow_succ]; exact h.2
        have := ih (e+1) h2 j (by rw [show e+1+j = e+(j+1) by omega]; exact hj)
        rwa [show e+1+j = e+(j+1) by omega] at this
    · exfalso; apply hb
      have : q^e ≤ q^(e+j) := Nat.pow_le_pow_right hq (by omega)
      exact lt_of_le_of_lt (Nat.mul_le_mul_left W this) hj

/-! ## congruence filter: 13, 19, 23, 53, 71 ∤ sigma of a unitary part -/

private def okm (x : ℕ) : Bool := x % 13 != 0 && x % 19 != 0 && x % 23 != 0 && x % 53 != 0 && x % 71 != 0

private lemma okm_true {x N E sR : ℕ} (dN : 21377603 ∣ N) (eq : x * sR = 2*N + E)
    (hE : E = 30) : okm x = true := by
  simp only [okm, Bool.and_eq_true, bne_iff_ne, ne_eq]
  obtain ⟨k, rfl⟩ := dN
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> intro hx <;> obtain ⟨t, rfl⟩ := Nat.dvd_of_mod_eq_zero hx <;>
    rw [mul_assoc] at eq <;> omega

/-! ## primes ≥ 73 are coprime to the product of the odd primes 5..71 -/

private def PL : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71]

private lemma cop_PRM {p : ℕ} (hp : p.Prime) (h : 73 ≤ p) :
    Nat.gcd p 92990138354449826827902565 = 1 := by
  have e : PL.prod = 92990138354449826827902565 := by decide
  rw [← e]
  apply Nat.coprime_list_prod_right_iff.mpr
  intro n hn
  have hb : ∀ n ∈ PL, 0 < n ∧ n < 73 := by decide
  obtain ⟨h1, h2⟩ := hb n hn
  exact (Nat.Prime.coprime_iff_not_dvd hp).mpr (fun hd => by have := Nat.le_of_dvd h1 hd; omega)

/-! ## the remaining part: j+1 prime powers with increasing primes ≥ p0 -/

private def Rest : ℕ → ℕ → ℕ → Prop
  | 0, p0, R => ∃ s h, s.Prime ∧ p0 ≤ s ∧ 0 < h ∧ R = s^h
  | j+1, p0, R => ∃ p e R', p.Prime ∧ p0 ≤ p ∧ 0 < e ∧ Rest j (p+2) R' ∧ R = p^e * R'

private lemma rest_zero {s h p0 : ℕ} (sP : s.Prime) (hs : p0 ≤ s) (hh : 0 < h) :
    Rest 0 p0 (s^h) := by
  simp only [Rest]; exact ⟨s, h, sP, hs, hh, rfl⟩

private lemma rest_succ {j p0 p e R' : ℕ} (pP : p.Prime) (hp : p0 ≤ p) (he : 0 < e)
    (hR : Rest j (p+2) R') : Rest (j+1) p0 (p^e*R') := by
  simp only [Rest]; exact ⟨p, e, R', pP, hp, he, hR, rfl⟩

private lemma rest_ndvd : ∀ j p0 R, Rest j p0 R → ∀ q, q.Prime → q < p0 → ¬ q ∣ R := by
  intro j
  induction j with
  | zero =>
    intro p0 R h q qP hq hd
    simp only [Rest] at h
    obtain ⟨s, h, sP, hs, _, rfl⟩ := h
    have := (Nat.prime_dvd_prime_iff_eq qP sP).mp (qP.dvd_of_dvd_pow hd)
    omega
  | succ j ih =>
    intro p0 R h q qP hq hd
    simp only [Rest] at h
    obtain ⟨p, e, R', pP, hp, _, hR', rfl⟩ := h
    rcases (Nat.Prime.dvd_mul qP).mp hd with h1 | h1
    · have := (Nat.prime_dvd_prime_iff_eq qP pP).mp (qP.dvd_of_dvd_pow h1); omega
    · exact ih (p+2) R' hR' q qP (by omega) h1

private lemma rest_ge : ∀ j p0 R, Rest j p0 R → p0^(j+1) ≤ R := by
  intro j
  induction j with
  | zero =>
    intro p0 R h
    simp only [Rest] at h
    obtain ⟨s, h, sP, hs, hh, rfl⟩ := h
    have : s ≤ s^h := Nat.le_self_pow (by omega) s
    simpa using hs.trans this
  | succ j ih =>
    intro p0 R h
    simp only [Rest] at h
    obtain ⟨p, e, R', pP, hp, he, hR', rfl⟩ := h
    have a1 := ih (p+2) R' hR'
    have a2 : p0^(j+1) ≤ (p+2)^(j+1) := Nat.pow_le_pow_left (by omega) _
    have a3 : p ≤ p^e := Nat.le_self_pow (by omega) p
    rw [pow_succ']
    exact Nat.mul_le_mul (hp.trans a3) (a2.trans a1)

private lemma pp_bound {p x : ℕ} (pP : p.Prime) (hx : 2 ≤ x) (hxp : x ≤ p) (e : ℕ) :
    sig (p^e) * (x-1) ≤ x * p^e := by
  rw [sig_pow_geo pP]
  have gm := geo_mul p (by omega) e
  rw [pow_succ] at gm
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x-1, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p-1, by have := pP.two_le; omega⟩
  simp only [Nat.add_sub_cancel] at gm ⊢
  set G := geo (r+1) e
  set u := (r+1)^e
  have hyr : y ≤ r := by omega
  have h1 : G*y*(r+1) ≤ (G*r)*(y+1) := by
    have := Nat.mul_le_mul_left G hyr
    nlinarith
  have e1 : (G*r)*(y+1) + (y+1) = ((y+1)*u)*(r+1) := by
    calc (G*r)*(y+1) + (y+1) = (r*G+1)*(y+1) := by ring
      _ = (u*(r+1))*(y+1) := by rw [gm]
      _ = ((y+1)*u)*(r+1) := by ring
  have h3 : G*y*(r+1) < ((y+1)*u)*(r+1) := by omega
  exact le_of_lt (Nat.lt_of_mul_lt_mul_right h3)

private lemma rest_sig : ∀ j p0 R, Rest j p0 R → ∀ x, 2 ≤ x → x ≤ p0 →
    sig R * (x-1)^(j+1) ≤ x^(j+1) * R := by
  intro j
  induction j with
  | zero =>
    intro p0 R h x hx hxp
    simp only [Rest] at h
    obtain ⟨s, k, sP, hs, _, rfl⟩ := h
    simpa using pp_bound sP hx (by omega) k
  | succ j ih =>
    intro p0 R h x hx hxp
    simp only [Rest] at h
    obtain ⟨p, e, R', pP, hp, _, hR', rfl⟩ := h
    have cop : Nat.Coprime (p^e) R' := Nat.Coprime.pow_left e
      ((Nat.Prime.coprime_iff_not_dvd pP).mpr (rest_ndvd j (p+2) R' hR' p pP (by omega)))
    rw [sig_mul cop]
    have a1 := pp_bound pP hx (by omega) e
    have a2 := ih (p+2) R' hR' x hx (by omega)
    calc sig (p^e) * sig R' * (x-1)^(j+1+1)
        = (sig (p^e) * (x-1)) * (sig R' * (x-1)^(j+1)) := by ring
      _ ≤ (x * p^e) * (x^(j+1) * R') := Nat.mul_le_mul a1 a2
      _ = x^(j+1+1) * (p^e * R') := by ring

/-! ## prime loop over one residue class mod 6, with cap -/

private def pL (Bd c sc j : ℕ) (k : ℕ → ℕ → ℕ → Bool) (cap : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f+1, p => if decide (cap ≤ p) || decide (sc*p^(j+2) ≤ 2*c*(p-1)^(j+2)) || decide (Bd ≤ c*p^(j+2))
      then true
      else (Nat.gcd p 92990138354449826827902565 != 1 ||
          eLoop Bd (c*(p+2)^(j+1)) p c sc (fun c' sc' => !okm sc' || k c' sc' (p+2)) 80 (p^1) (geo p 1)) &&
        pL Bd c sc j k cap f (p+6)

private def Concl (Bd c sc j : ℕ) (k : ℕ → ℕ → ℕ → Bool) (p : ℕ) : Prop :=
  (∃ x, 73 ≤ x ∧ x ≤ p ∧ (sc*x^(j+2) ≤ 2*c*(x-1)^(j+2) ∨ Bd ≤ c*x^(j+2))) ∨
  Nat.gcd p 92990138354449826827902565 ≠ 1 ∨
  (∀ i, c*(p+2)^(j+1)*p^(1+i) < Bd →
    (!okm (sc*geo p (1+i)) || k (c*p^(1+i)) (sc*geo p (1+i)) (p+2)) = true)

private def Cover (Bd c sc j : ℕ) (k : ℕ → ℕ → ℕ → Bool) (cap y : ℕ) : Prop :=
  ∀ p, y ≤ p → p < cap → p % 6 = y % 6 → Concl Bd c sc j k p

private lemma pL_sound {Bd c sc j cap : ℕ} {k : ℕ → ℕ → ℕ → Bool} :
    ∀ f y, pL Bd c sc j k cap f y = true → 73 ≤ y → Cover Bd c sc j k cap y := by
  intro f
  induction f with
  | zero => intro y h; simp [pL] at h
  | succ f ih =>
    intro y h hy p hp hpc hmod
    unfold Concl
    simp only [pL] at h
    split_ifs at h with hs
    · simp only [Bool.or_eq_true, decide_eq_true_eq] at hs
      rcases hs with (h1 | h1) | h1
      · omega
      · left; exact ⟨y, hy, hp, Or.inl h1⟩
      · left; exact ⟨y, hy, hp, Or.inr h1⟩
    · simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
      rcases Nat.eq_or_lt_of_le hp with rfl | hlt
      · right
        rcases h.1 with g | g
        · left; exact g
        · right
          intro i hi
          exact eLoop_sound (k := fun c' sc' => !okm sc' || k c' sc' (y+2)) (by omega) 80 1 g i hi
      · have := ih (y+6) h.2 (by omega) p (by omega) hpc (by omega)
        unfold Concl at this
        rcases this with ⟨x, h1, h2, h3⟩ | h4
        · left; exact ⟨x, h1, h2, h3⟩
        · right; exact h4

private lemma glue {Bd c sc j cap : ℕ} {k : ℕ → ℕ → ℕ → Bool} {y z : ℕ}
    (hz : z % 6 = y % 6) (h1 : Cover Bd c sc j k z y) (h2 : Cover Bd c sc j k cap z) :
    Cover Bd c sc j k cap y := by
  intro p hp hpc hmod
  by_cases hpz : p < z
  · exact h1 p hp hpz hmod
  · exact h2 p (by omega) hpc (by omega)

/-! ## the search -/

private def st (r p0 c sc : ℕ) : ℕ :=
  max p0 (sc/(2*c-sc)+1) + (r + 6 - max p0 (sc/(2*c-sc)+1) % 6) % 6

private def leafB (Bd c sc p0 : ℕ) : Bool :=
  decide (2*c ≤ sc) || chkE Bd c sc p0 30

private def step (Bd : ℕ) (g : ℕ → ℕ → ℕ → Bool) (j c sc p0 : ℕ) : Bool :=
  decide (2*c ≤ sc) ||
    (pL Bd c sc j g Bd 3000 (st 1 p0 c sc) && pL Bd c sc j g Bd 3000 (st 5 p0 c sc))

private def srch (Bd : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0 => leafB Bd
  | j+1 => step Bd (srch Bd j) j

private def Good (Bd E j : ℕ) (g : ℕ → ℕ → ℕ → Bool) : Prop :=
  ∀ c p0 R, g c (sig c) p0 = true → 73 ≤ p0 → 0 < c → 21377603 ∣ c → Nat.Coprime c R →
    Rest j p0 R → c*R < Bd → sig (c*R) = 2*(c*R) + E →
    (∀ d ∈ (c*R).properDivisors, sig d < 2*d) → False

private lemma leaf_good {Bd E : ℕ} (hE : E = 30) : Good Bd E 0 (leafB Bd) := by
  intro c p0 R hs hp0 cpos dc cop hR top eqn defi
  simp only [Rest] at hR
  obtain ⟨s, h, sP, hps, hh, rfl⟩ := hR
  have s2 := sP.two_le
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have defm : sig c < 2*c := defi c (mem_pd (dvd_mul_right c _) (by nlinarith))
  have cs : Nat.Coprime c s := Nat.Coprime.coprime_dvd_right (dvd_pow_self s (by omega)) cop
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h-1, by omega⟩
  have defn : sig (c*s^(h'+1-1)) < 2*(c*s^(h'+1-1)) := by
    simp only [Nat.add_sub_cancel]
    apply defi
    apply mem_pd
    · exact mul_dvd_mul_left c (pow_dvd_pow s (by omega))
    · have : c*s^h' * 1 < c*s^h' * s := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
      rw [pow_succ, ← mul_assoc]; simpa using this
  simp only [leafB, Bool.or_eq_true, decide_eq_true_eq] at hs
  rcases hs with hs | h30
  · omega
  · subst hE
    exact chkE_sound sP cs (by omega) hps top eqn (by norm_num) defm defn h30

private lemma step_core {Bd E j : ℕ} {g : ℕ → ℕ → ℕ → Bool} (hE : E = 30)
    (hg : Good Bd E j g) {c p0 R : ℕ}
    (cov1 : Cover Bd c (sig c) j g Bd (st 1 p0 c (sig c)))
    (cov5 : Cover Bd c (sig c) j g Bd (st 5 p0 c (sig c)))
    (hp0 : 73 ≤ p0) (cpos : 0 < c) (dc : 21377603 ∣ c) (cop : Nat.Coprime c R)
    (hR : Rest (j+1) p0 R) (top : c*R < Bd) (eqn : sig (c*R) = 2*(c*R) + E)
    (defi : ∀ d ∈ (c*R).properDivisors, sig d < 2*d) : False := by
  simp only [Rest] at hR
  obtain ⟨p, e, R', pP, hp, he, hR', rfl⟩ := hR
  have R'ge := rest_ge j (p+2) R' hR'
  have p2 := pP.two_le
  have pR'1 : p+2 ≤ (p+2)^(j+1) := Nat.le_self_pow (by omega) _
  have pe1 : p ≤ p^e := Nat.le_self_pow (by omega) p
  set sc := sig c with hsc
  have bigR : 2*p ≤ p^e*R' := by nlinarith
  have defm : sc < 2*c := defi c (mem_pd (dvd_mul_right c _) (by nlinarith))
  have copp : Nat.Coprime c p :=
    Nat.Coprime.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) R') cop
  have hjump : sc/(2*c - sc) + 1 ≤ p := by
    by_contra hlt
    push Not at hlt
    obtain ⟨D, hD⟩ : ∃ D, 2*c = sc + D := ⟨2*c - sc, by omega⟩
    rw [show 2*c - sc = D by omega] at hlt
    have hpD : p*D ≤ sc := by
      have h1 := Nat.div_mul_le_self sc D
      have h2 : p*D ≤ (sc/D)*D := Nat.mul_le_mul_right _ (by omega)
      omega
    have dcp : sig (c*p) < 2*(c*p) := by
      apply defi
      apply mem_pd (mul_dvd_mul_left c (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) R'))
      have : p < p^e*R' := by omega
      exact Nat.mul_lt_mul_of_pos_left this cpos
    rw [sig_mul copp, sig_prime pP] at dcp
    change sc * (1+p) < 2*(c*p) at dcp
    have e1 : 2*(c*p) = sc*p + p*D := by rw [show 2*(c*p) = (2*c)*p by ring, hD]; ring
    have e2 : sc*(1+p) = sc + sc*p := by ring
    omega
  have p6 : p % 6 = 1 ∨ p % 6 = 5 := by
    have h2 : ¬ 2 ∣ p := fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two pP).mp hd; omega
    have h3 : ¬ 3 ∣ p := fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pP).mp hd; omega
    omega
  have pBd : p < Bd := by
    have : p ≤ c*(p^e*R') := by nlinarith
    omega
  have hmx : max p0 (sc/(2*c - sc) + 1) ≤ p := max_le hp hjump
  have conc : Concl Bd c sc j g p := by
    rcases p6 with h | h
    · exact cov1 p (by unfold st; omega) pBd (by unfold st; omega)
    · exact cov5 p (by unfold st; omega) pBd (by unfold st; omega)
  unfold Concl at conc
  rcases conc with ⟨x, hx1, hx2, hx3 | hx3⟩ | hg' | hloop
  · -- abundancy cutoff
    have rs : sig (p^e*R') * (x-1)^(j+2) ≤ x^(j+2) * (p^e*R') :=
      rest_sig (j+1) p (p^e*R') (rest_succ pP le_rfl he hR') x (by omega) hx2
    have Ypos : 0 < (x-1)^(j+2) := pow_pos (by omega) _
    have e1 : sig (c*(p^e*R')) = sc * sig (p^e*R') := sig_mul cop
    have k1 : sc * sig (p^e*R') * (x-1)^(j+2) ≤ sc * (x^(j+2) * (p^e*R')) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left sc rs
    have k2 : sc * (x^(j+2) * (p^e*R')) ≤ 2*c*(x-1)^(j+2)*(p^e*R') := by
      have := Nat.mul_le_mul_right (p^e*R') hx3
      calc sc * (x^(j+2) * (p^e*R')) = sc*x^(j+2)*(p^e*R') := by ring
        _ ≤ 2*c*(x-1)^(j+2)*(p^e*R') := this
    have k3 : (2*(c*(p^e*R')) + E) * (x-1)^(j+2) ≤ 2*c*(x-1)^(j+2)*(p^e*R') := by
      rw [← eqn, e1]; exact k1.trans k2
    have k4 : (2*(c*(p^e*R')) + E) * (x-1)^(j+2)
        = 2*c*(x-1)^(j+2)*(p^e*R') + E*(x-1)^(j+2) := by ring
    have k5 : 0 < E*(x-1)^(j+2) := Nat.mul_pos (by omega) Ypos
    omega
  · -- size cutoff
    have a1 : x^(j+1) ≤ R' := (Nat.pow_le_pow_left (by omega : x ≤ p+2) _).trans R'ge
    have a2 : x ≤ p^e := hx2.trans pe1
    have a3 : x^(j+2) ≤ p^e*R' := by
      rw [show x^(j+2) = x * x^(j+1) by ring]; exact Nat.mul_le_mul a2 a1
    have := Nat.mul_le_mul_left c a3
    omega
  · exact hg' (cop_PRM pP (by omega))
  · obtain ⟨i, rfl⟩ : ∃ i, e = 1 + i := ⟨e - 1, by omega⟩
    have hb : c*(p+2)^(j+1)*p^(1+i) < Bd := by
      have h1 : (p+2)^(j+1)*p^(1+i) ≤ p^(1+i)*R' := by
        rw [mul_comm]; exact Nat.mul_le_mul_left _ R'ge
      have h2 := Nat.mul_le_mul_left c h1
      calc c*(p+2)^(j+1)*p^(1+i) = c*((p+2)^(j+1)*p^(1+i)) := by ring
        _ ≤ c*(p^(1+i)*R') := h2
        _ < Bd := top
    have hl := hloop i hb
    have copp' : Nat.Coprime c (p^(1+i)) := Nat.Coprime.pow_right _ copp
    have copR' : Nat.Coprime (p^(1+i)) R' := Nat.Coprime.pow_left _
      ((Nat.Prime.coprime_iff_not_dvd pP).mpr (rest_ndvd j (p+2) R' hR' p pP (by omega)))
    have cop2 : Nat.Coprime (c*p^(1+i)) R' :=
      Nat.Coprime.mul_left (Nat.Coprime.coprime_dvd_right (dvd_mul_left R' _) cop) copR'
    have hsig : sig (c*p^(1+i)) = sc * geo p (1+i) := by rw [sig_mul copp', sig_pow_geo pP]
    have hN : c*(p^(1+i)*R') = c*p^(1+i)*R' := by ring
    rw [hN] at top eqn defi
    have hok : okm (sc * geo p (1+i)) = true := by
      apply okm_true (N := c*p^(1+i)*R') (sR := sig R')
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dc _) _) _ hE
      rw [← hsig, ← sig_mul cop2]; exact eqn
    rw [hok] at hl
    simp only [Bool.not_true, Bool.false_or] at hl
    rw [← hsig] at hl
    exact hg (c*p^(1+i)) (p+2) R' hl (by omega) (Nat.mul_pos cpos (pow_pos pP.pos _))
      (dvd_mul_of_dvd_left dc _) cop2 hR' top eqn defi

private lemma step_good {Bd E j : ℕ} {g : ℕ → ℕ → ℕ → Bool} (hE : E = 30)
    (hg : Good Bd E j g) : Good Bd E (j+1) (step Bd g j) := by
  intro c p0 R hs hp0 cpos dc cop hR top eqn defi
  simp only [step, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
  have hR2 := rest_ge (j+1) p0 R hR
  have hp0p : p0 ≤ p0^(j+1+1) := Nat.le_self_pow (by omega) _
  rcases hs with hs | ⟨h1, h5⟩
  · have := defi c (mem_pd (dvd_mul_right c R) (by nlinarith))
    omega
  · have st1 : 73 ≤ st 1 p0 c (sig c) := by unfold st; have := le_max_left p0 (sig c/(2*c-sig c)+1); omega
    have st5 : 73 ≤ st 5 p0 c (sig c) := by unfold st; have := le_max_left p0 (sig c/(2*c-sig c)+1); omega
    exact step_core hE hg (pL_sound 3000 _ h1 st1) (pL_sound 3000 _ h5 st5)
      hp0 cpos dc cop hR top eqn defi

private lemma srch_good {Bd E : ℕ} (hE : E = 30) : ∀ j, Good Bd E j (srch Bd j)
  | 0 => leaf_good hE
  | j+1 => step_good hE (srch_good hE j)




/-! ## box [3, 5, 13, 19, 23, 53, 71^(≥1)] + 5 free primes ≥ 73 -/

private lemma deficient_sig {d : ℕ} (h : d.Deficient) : sig d < 2*d := by
  unfold Nat.Deficient at h
  have := sig_eq d
  omega

private def chainB : List ℕ := [1,3,5,13,15,19,23,39,53,57,65,69,71,95,115,159,195,213,247,265,285,299,345,355,437,689,741,795,897,923,1007,1065,1219,1235,1311,1349,1495,1633,2067,2185,2769,3021,3445,3657,3705,3763,4047,4485,4615,4899,5035,5681,6095,6555,6745,8165,10335,11289,13091,13845,15105,15847,17043,17537,18285,18815,20235,21229,23161,24495,28405,31027,39273,47541,48919,52611,56445,63687,65455,69483,71497,79235,85215,86549,87685,93081,106145,115805,146757,155135,196365,214491,237705,244595,259647,263055,301093,318435,347415,357485,403351,432745,465405,733785,903279,929461,1072455,1125137,1210053,1298235,1505465,1644431,2016755,2788383,3375411,4516395,4647305,4933293,5625685,6050265,8222155,13941915,16877055,21377603,24666465,64132809,106888015]

private lemma certB : testChain 320664045 53 50 306392595 0 0 chainB = true := by decide +kernel

private lemma sigB : sig 320664045 = 627056640 := by
  change sig (3*5*13*19*23*53*71) = _
  rw [sig_mul (by decide : Nat.Coprime (3*5*13*19*23*53) 71),
    sig_mul (by decide : Nat.Coprime (3*5*13*19*23) 53),
    sig_mul (by decide : Nat.Coprime (3*5*13*19) 23),
    sig_mul (by decide : Nat.Coprime (3*5*13) 19),
    sig_mul (by decide : Nat.Coprime (3*5) 13),
    sig_mul (by decide : Nat.Coprime 3 5),
    sig_prime (by norm_num : Nat.Prime 3), sig_prime (by norm_num : Nat.Prime 5),
    sig_prime (by norm_num : Nat.Prime 13), sig_prime (by norm_num : Nat.Prime 19),
    sig_prime (by norm_num : Nat.Prime 23), sig_prime (by norm_num : Nat.Prime 53),
    sig_prime (by norm_num : Nat.Prime 71)]

private lemma sigA : sig 4516395 = 8709120 := by
  change sig (3*5*13*19*23*53) = _
  rw [sig_mul (by decide : Nat.Coprime (3*5*13*19*23) 53),
    sig_mul (by decide : Nat.Coprime (3*5*13*19) 23),
    sig_mul (by decide : Nat.Coprime (3*5*13) 19),
    sig_mul (by decide : Nat.Coprime (3*5) 13),
    sig_mul (by decide : Nat.Coprime 3 5),
    sig_prime (by norm_num : Nat.Prime 3), sig_prime (by norm_num : Nat.Prime 5),
    sig_prime (by norm_num : Nat.Prime 13), sig_prime (by norm_num : Nat.Prime 19),
    sig_prime (by norm_num : Nat.Prime 23), sig_prime (by norm_num : Nat.Prime 53)]

private lemma sig285 : sig 285 = 480 := by
  change sig (3*5*19) = _
  rw [sig_mul (by decide : Nat.Coprime (3*5) 19), sig_mul (by decide : Nat.Coprime 3 5),
    sig_prime (by norm_num : Nat.Prime 3), sig_prime (by norm_num : Nat.Prime 5),
    sig_prime (by norm_num : Nat.Prime 19)]

/-! ## level-2 table: every second-prime node of the search, checked in chunks -/

private def T2_0 : List (ℕ × ℕ × ℕ) := [(4242705979395,8442690600960,133),(4357503707505,8668430991360,129),(4323513318735,8603217100800,141),(4438952374935,8828957491200,129),(4501802527755,8954368819200,141),(4113157705215,8186851491840,129),(6847139352885,13574522142720,165),(10954845769335,21671077478400,271),(258416419920555,516845164953600,103)]

set_option maxHeartbeats 0 in
private lemma ch2_0 : T2_0.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_1 : List (ℕ × ℕ × ℕ) := [(4494747918765,8939319459840,133),(4634557442385,9217732608000,151),(4651873300815,9255356006400,165),(4766029700835,9481096396800,169),(4480638700785,8916745420800,159),(4578761898555,9104862412800,133),(3966934900695,7900913664000,141),(9489411083685,18804174520320,295),(12132965470665,23976137687040,243)]

set_option maxHeartbeats 0 in
private lemma ch2_1 : T2_1.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_2 : List (ℕ × ℕ × ℕ) := [(4937264300865,9819706982400,175),(5136717336855,10218515005440,195),(5083487105385,10113169489920,193),(4074678019815,8111604695040,133),(4883392741305,9709345013760,159),(5243177799795,10429206036480,199),(5108498900895,10158317568000,181),(9983233712985,19744759480320,193),(9927438169155,19699611402240,375)]

set_option maxHeartbeats 0 in
private lemma ch2_2 : T2_2.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_3 : List (ℕ × ℕ × ℕ) := [(5296408031265,10534551552000,201),(4825673213205,9593966592000,151),(4769236341285,9481096396800,141),(4858380945795,9656672256000,141),(4764105716565,9481096396800,181),(5070019215495,10078054318080,165),(5649138480765,11236854988800,225),(6675904752855,13243436236800,193),(10241047605165,20279011737600,295)]

set_option maxHeartbeats 0 in
private lemma ch2_3 : T2_3.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_4 : List (ℕ × ℕ × ℕ) := [(4252325900745,8465264640000,151),(5084769761565,10105644810240,159),(5194436864955,10323860520960,169),(5450968100955,10835538739200,193),(5508046300965,10948408934400,195),(3950260370355,7865798492160,129),(5112346869435,10158317568000,151),(4338263864805,8638332272640,165),(10710499767045,21189497978880,265)]

set_option maxHeartbeats 0 in
private lemma ch2_4 : T2_4.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_5 : List (ℕ × ℕ × ℕ) := [(5381063339145,10692569825280,175),(5279092172835,10489403473920,165),(4604415022155,9165059850240,175),(5207904754845,10346434560000,151),(5622202700985,11174149324800,199),(6054457833645,12039487488000,241),(5408640447015,10745242583040,169),(5935170808905,11798697738240,225),(7651364777745,15169754234880,225),(13801059832755,27249373347840,225)]

set_option maxHeartbeats 0 in
private lemma ch2_5 : T2_5.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_6 : List (ℕ × ℕ × ℕ) := [(5334887716665,10594748989440,133),(5386835291955,10700094504960,159),(5567689813335,11061279129600,181),(5487523802085,10898244403200,159),(6105122752755,12139816550400,243),(5679280900995,11287019520000,201),(5592701608845,11106427207680,165),(5660682386385,11236854988800,141),(6997851454035,13870492876800,159),(11419167306495,22574039040000,241)]

set_option maxHeartbeats 0 in
private lemma ch2_6 : T2_6.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_7 : List (ℕ × ℕ × ℕ) := [(5041159451445,10032906240000,201),(5602962858285,11129001246720,175),(4444724327745,8849023303680,169),(5697238087515,11312101785600,165),(4990494532335,9932577177600,199),(5838971595405,11588006707200,141),(5729945820105,11377315676160,169),(4889164694115,9731919052800,195),(6361012660665,12641461862400,241),(9903067701735,19639413964800,349)]

set_option maxHeartbeats 0 in
private lemma ch2_7 : T2_7.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_8 : List (ℕ × ℕ × ℕ) := [(4838499775005,9631589990400,193),(6358447348305,12641461862400,253),(5837047611135,11588006707200,169),(6067925723535,12039487488000,151),(5797285269555,11512759910400,181),(3739904756835,7449432883200,111),(5940942761715,11798697738240,193),(5935812136995,11783648378880,175),(6510442105635,12942449049600,259),(5594625593115,11136525926400,241),(12032276960535,23777987788800,241)]

set_option maxHeartbeats 0 in
private lemma ch2_8 : T2_8.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_9 : List (ℕ × ℕ × ℕ) := [(6259041494355,12415721472000,151),(6414242892135,12746807377920,243),(4534510260345,9029615616000,181),(6003151586445,11921600839680,195),(4178573170395,8322295726080,159),(6046761896565,12001864089600,175),(6156428999955,12250178519040,265),(6296879851665,12528591667200,271),(6662436862965,13243436236800,265),(6015978148245,11971765370880,259),(6343696802235,12621396049920,273),(9293164688145,18468072161280,399),(9702332009565,19263179980800,385),(2972876361195,5939480494080,129)]

set_option maxHeartbeats 0 in
private lemma ch2_9 : T2_9.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_10 : List (ℕ × ℕ × ℕ) := [(5875527296535,11693352222720,253),(6393720393255,12681593487360,159),(6185930092095,12280277237760,193),(6484147653945,12899809198080,279),(6141678453885,12189981081600,181),(6364219301115,12641461862400,225),(5641442543685,11229330309120,243),(6127569235905,12167407042560,199),(6577781555085,13085417963520,283),(6680394049485,13273534955520,253),(6641273035995,13168189440000,151),(4382515503015,8728628428800,175),(7734096101355,15350346547200,273),(13658043668685,26968451973120,225)]

set_option maxHeartbeats 0 in
private lemma ch2_10 : T2_10.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_11 : List (ℕ × ℕ × ℕ) := [(6814431620295,13544423424000,271),(6256476181995,12415721472000,181),(6595097413515,13077893283840,159),(6250704229185,12408196792320,195),(6858683258505,13642244259840,295),(5220089988555,10394090864640,225),(6189778060635,12290310144000,201),(6865096539405,13644752486400,273),(6638066395545,13163172986880,165),(6840084743895,13589571502080,259),(7186401912495,14291874938880,309),(6380252503365,12664035901440,199),(6553411087665,13002646487040,193),(6820844901195,13544423424000,241),(8268963728415,16388752343040,243),(10369954551255,20602572963840,445),(10158316281555,20166141542400,403)]

set_option maxHeartbeats 0 in
private lemma ch2_11 : T2_11.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_12 : List (ℕ × ℕ × ℕ) := [(4230520745685,8427641241600,169),(7017091296735,13945739673600,279),(3965652244515,7900913664000,151),(7326852764205,14570288087040,315),(6999775438305,13905608048640,265),(6800963730405,13484225986560,169),(3738622100655,7449432883200,133),(6445026640455,12791955456000,201),(6622033193295,13138090721280,195),(6877923101205,13657293619200,243),(7118421134955,14146397798400,283),(7015167312465,13905608048640,169),(7265285267565,14397220454400,165),(7501294004685,14861242368000,159),(6745809514665,13381388697600,195),(4129190907465,8226983116800,165),(7159466132715,14221644595200,271),(6759277404555,13408979189760,199),(9735681070245,19295786926080,315)]

set_option maxHeartbeats 0 in
private lemma ch2_12 : T2_12.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_13 : List (ℕ × ℕ × ℕ) := [(7748205319335,15405527531520,333),(7045309732695,13965805486080,175),(6936283957395,13765147361280,225),(7163314101255,14221644595200,253),(7443574476585,14748372172800,169),(7212696364185,14326990110720,273),(7267209251835,14402236907520,175),(6885619038285,13657293619200,199),(7787967660915,15425593344000,165),(7422410649615,14748372172800,295),(6827899510185,13544423424000,201),(3530190471405,7035575500800,111),(8122740923895,16147962593280,349),(7289655734985,14447384985600,181),(4658286581715,9280438272000,201),(7334548701285,14560255180800,259),(6955523800095,13795246080000,201),(7222316285535,14326990110720,225),(8206113575595,16248291655680,165),(4611469631145,9187633889280,199),(7372387058595,14643026657280,279),(8169557874465,16240766976000,351),(7711008290115,15275099750400,175),(7519251191205,14898865766400,181),(8323476616065,16501622538240,259),(10056986443335,19965483417600,399),(11455081679535,22649285836800,259)]

set_option maxHeartbeats 0 in
private lemma ch2_13 : T2_13.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_14 : List (ℕ × ℕ × ℕ) := [(7979083431735,15801827328000,169),(7433954555235,14748372172800,241),(3624465700635,7223692492800,129),(7505783301315,14898865766400,265),(8263191775605,16426375741440,355),(8407490595855,16644591452160,169),(7777065083385,15450675609600,309),(7496163379965,14871275274240,243),(7778347739565,15410543984640,193),(7478847521535,14853717688320,283),(3977196150135,7925995929600,159),(8265757087965,16366178304000,175),(7978442103645,15801827328000,181),(4517835730005,9002025123840,195),(8728795968945,17276664545280,169),(8403642627315,16704788889600,361),(7740509382255,15350346547200,241),(8023335069945,15892123484160,193),(7677017901345,15237476352000,271),(7859796406995,15571070484480,195),(3465416334315,6907655946240,109),(8709556126245,17239041146880,175),(7929059840715,15751662796800,315),(4471018779435,8909220741120,193),(7807207503615,15485790781440,253),(8552430744195,16930529280000,181),(7794380941815,15450675609600,225),(7805283519345,15478266101760,243),(7798228910355,15485790781440,295),(9042405404955,17893688279040,175),(8107349049735,16057666437120,195),(8513309730705,16855282483200,193),(8731361281305,17354419568640,375),(9264304924095,18330119700480,175),(8022693741855,15892123484160,199),(9011621656635,17833490841600,181),(3699501087165,7374186086400,141),(7993833977805,15854500085760,259),(10928551317645,21603355361280,199)]

set_option maxHeartbeats 0 in
private lemma ch2_14 : T2_14.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_15 : List (ℕ × ℕ × ℕ) := [(8200341622785,16253308108800,241),(8275377009315,16388752343040,199),(8602454335215,17030858342400,195),(7905330701385,15688957132800,279),(8129154204795,16117863874560,253),(9356014840965,18510712012800,181),(8385044112705,16654624358400,333),(8965446034155,17818441482240,385),(8104142409285,16052649984000,201),(9125778056655,18059231232000,193),(8353619036295,16554295296000,241),(9585610297185,18962192793600,181),(8170840530645,16223209390080,309),(8180460451995,16223209390080,265),(9930003481515,19639413964800,181),(8359390989105,16554295296000,201),(8780743544235,17382010060800,199),(8423523798105,16692247756800,243),(9615752717415,19022390231040,193),(8019487101405,15914697523200,283),(9221335942065,18247348224000,195),(8790363465585,17457256857600,349),(8330531225055,16539245936640,315),(8367086926185,16591918694400,271),(8612074256565,17065973514240,253),(8517799027335,16885381201920,265),(10228221043365,20226338979840,193),(9716441227545,19220540129280,195),(8869888148745,17557585920000,201),(3774536473695,7524679680000,151),(3390380947785,6759670579200,111),(9412451712885,18623582208000,199),(9386798589285,18653680926720,403),(8773047607155,17382010060800,253),(8841028384695,17557585920000,351),(10595702038935,20948708229120,193),(9081526418445,17978967982080,225),(10087770191655,19950434058240,195),(8429295750915,16714821795840,273),(8361956301465,16591918694400,295),(8817940573455,17472306216960,259),(4190117076015,8352394444800,181),(10335322834395,20437030010880,195),(10963183034505,21671077478400,193),(8712121438605,17269139865600,271),(9917818247805,19616839925760,199),(9367558746585,18540810731520,225),(9508009598295,18811699200000,201),(9574066391565,19024898457600,411),(8982761892585,17795867443200,259),(8942358222915,17758244044800,355),(8809603308285,17487355576320,333),(10706651798505,21166923939840,195),(3328172123055,6636767477760,109),(8615922225105,17083531100160,279),(10296843148995,20361783214080,199),(9023806890345,17878638919680,265),(3486580161285,6952804024320,133),(11077980762615,21896817868800,195),(8776895575695,17397059420160,273),(4049666224305,8073981296640,175),(3380119698345,6742112993280,129),(3909215372595,7795568148480,169),(3521211878145,7023034368000,141),(9733115757885,19263179980800,241),(8761503701535,17382010060800,309),(10549526416455,20858412072960,199),(3815581471455,7609959383040,165),(9192476178015,18209724825600,265),(3141545648865,6268058173440,103),(10018506757935,19814989824000,201),(9939623402865,19664496230400,225),(3675130619745,7331546234880,159),(9808151144415,19488920371200,421),(11820638690835,23356605726720,195),(3318552201705,6621718118400,133),(3110761900545,6207860736000,111),(9229673207235,18284971622400,271),(9094352980245,18059231232000,361),(10039670584905,19865154355200,241),(9235445160045,18330119700480,349),(9814564425315,19423706480640,243),(8740339874565,17329337303040,283),(10401379627665,20567457792000,201),(3487862817465,6960328704000,151),(8971217986965,17780818083840,279),(11307576218835,22348298649600,199),(3217222363485,6421059993600,129),(3053683700535,6094990540800,109),(9854968094985,19581724753920,423),(9402190463445,18623582208000,271),(10656628207485,21069103104000,201),(8932738301565,17720620646400,315),(10123684564695,20030697308160,243),(9298295312865,18420415856640,273),(9288675391515,18435465216000,351),(12065626021215,23838185226240,199),(10654704223215,21069103104000,225),(12191967654945,24086499655680,199),(11039501077215,21821571072000,201),(10221807762465,20226338979840,253),(9472095225255,18761534668800,273),(10652780238945,21069103104000,241),(9100766261145,18036657192960,283),(11422373946945,22574039040000,201),(9113592822945,18066755911680,295),(9449007414015,18761534668800,375),(10089052847835,20045746667520,433),(9504161629755,18826748559360,279),(3253778064615,6496306790400,141),(9395135854455,18646156247040,355),(10543754463645,20858412072960,253),(11226768879495,22192788602880,225),(12188119686405,24078974976000,201),(10466153764755,20707918479360,259),(9446442101655,18736452403200,333),(9681809510685,19175392051200,279),(12315743976315,24329797632000,201),(10135869798405,20138551050240,435),(10741924843455,21244678963200,243),(12570992556135,24831442944000,201),(11655817371705,23035552727040,225),(9641405841015,19097637027840,283),(11941849699845,23597395476480,225),(9554826548865,18962192793600,361),(9549054596055,18927077621760,309),(10795796403015,21355040931840,259),(12370898192055,24440159600640,225),(10276320650115,20416964198400,441),(9821619034305,19451296972800,283),(12799946684265,25282923724800,225),(2882449100505,5756379955200,103),(11514725191905,22762156032000,243),(11187647866005,22122558259200,253),(9942830043315,19699611402240,309),(12492109201065,24680949350400,241),(14230108324965,28092137472000,225),(9960145901745,19752284160000,351),(11047838342385,21851669790720,265),(14087092160895,27811216097280,225),(12798664028085,25282923724800,241),(10053138474795,19910302433280,295),(10137152454585,20083370065920,315),(12596645679735,24886623928320,243),(11992514618955,23702740992000,253),(377555297871765,754360424939520,129),(3066510262335,6125089259520,133),(401712844365885,802433095188480,133),(10510405402965,20880986112000,451),(217019974367235,433662339317760,129),(237525798716895,474318183628800,141),(223855249150455,447214287421440,133),(254613985674945,508198053888000,151),(268752063418995,537412622745600,105),(2761238091495,5518098432000,111),(300974951972955,601522893619200,111),(408587240162595,815524783718400,129),(2558578415055,5116782182400,103),(2710573172385,5417769369600,109),(218137809228105,435998752358400,111),(254160566715315,507344002744320,129),(278175738373455,554907503001600,141),(214135280618415,428071502315520,109),(262165623934695,523198502830080,133),(329986710780285,658330462863360,105),(369551523308565,736865544683520,111),(317296110535365,633135327068160,103),(328866951935145,655757022412800,111),(383175255924435,763062716989440,129),(304729927939905,608065602600960,103),(322832695936335,643834167459840,109),(395243767922055,786908426895360,133),(370809809021145,738942356275200,111),(432044456382435,859860196392960,129),(364005959314335,725507040706560,109),(11036294436765,21831603978240,273),(2581666226295,5161930260480,99),(250421623950615,500759908024320,99),(282359762832615,564283253882880,105),(2901047615115,5794003353600,111),(316214190047535,631599038300160,111),(429275201689815,856301022904320,129),(2688126689235,5372621291520,103),(271500795612735,542687423201280,103),(2847817383645,5688657838080,109),(2768292700485,5530639564800,99),(268524391947045,536528472883200,99),(302771311953045,604589200588800,105),(339073047159405,676713255321600,111),(460307143980645,917465381683200,129),(291127359151005,581450810572800,103),(10074302301765,19978024550400,355),(246378050343165,492288372817920,99),(276857809148505,552568581734400,111),(322577447356515,642988895109120,129),(353057206161855,703269104025600,141),(256537969944945,512381775790080,103),(271777849347615,542521880248320,109),(332737366958295,663082298081280,133),(343594410193905,685201094000640,105),(384790761383145,766941689364480,111),(356549237611905,710662101811200,111),(415428928226715,826952263925760,129),(350007049765815,697740972687360,109),(407649618495015,812055906385920,111),(12905765819115,25493614755840,243),(13258496268615,26185885286400,241),(211074221644845,421785607864320,129),(231018242587665,461328008601600,141),(217722228625785,434966408110080,133),(247638260040015,494280009216000,151),(196047904496145,391861628928000,111),(228422787807435,455984440934400,129),(250006043348295,498732982272000,141),(192450695239335,384736872038400,109),(235617206321055,470233954713600,133),(267992089632345,534356766720000,151),(240717047292735,480030495436800,111),(280468486295205,558580940144640,129),(306969445630185,610947903283200,141),(223049741069415,445119186677760,103),(236300220736905,471302668247040,109),(289302139406865,576036594524160,133),(315165618620385,626978606284800,129),(344945047151445,685757850624000,141),(325092094797405,646571687731200,133),(378777027883215,752374327541760,133),(183298302066945,366568741969920,99),(205974380673165,411454710374400,111),(239988498582495,478783662981120,129),(262664577188715,523669631385600,141),(190856994935685,381530731438080,103),(202195034238795,403973715640320,109),(247547191451235,493745652449280,133),(281561309360565,561074605056000,151),(196548781734435,392752223539200,99),(220864094938695,440844332544000,111),(257337064745085,512982496051200,129),(281652377949345,561074605056000,141),(204653886135855,408782926540800,103),(216811542737985,432828981043200,109),(265442169146505,529013199052800,133),(250643523469755,499623576883200,111),(292034197070265,581380162191360,129),(319627979470605,635884552396800,141),(246044559736365,490539511848960,109),(301232124537045,599548292259840,133),(265533237735285,529013199052800,111),(309382763232855,615578995261440,129),(338615780231235,673289526067200,141),(319127102232315,634815838863360,133)]

set_option maxHeartbeats 0 in
private lemma ch2_15 : T2_15.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def CH : List (List (ℕ × ℕ × ℕ)) := [T2_0, T2_1, T2_2, T2_3, T2_4, T2_5, T2_6, T2_7, T2_8, T2_9, T2_10, T2_11, T2_12, T2_13, T2_14, T2_15]

private lemma CH_all : ∀ L ∈ CH, L.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  intro L hL
  simp only [CH, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [ch2_0, ch2_1, ch2_2, ch2_3, ch2_4, ch2_5, ch2_6, ch2_7, ch2_8, ch2_9, ch2_10, ch2_11, ch2_12, ch2_13, ch2_14, ch2_15]


private def g2 (c sc p0 : ℕ) : Bool :=
  CH.any (fun L => L.any (fun x => x.1 == c && x.2.1 == sc && x.2.2 == p0))

private lemma g2_sound {c sc p0 : ℕ} (h : g2 c sc p0 = true) : srch (10^21) 2 c sc p0 = true := by
  unfold g2 at h
  rw [List.any_eq_true] at h
  obtain ⟨L, hL, h⟩ := h
  rw [List.any_eq_true] at h
  obtain ⟨x, hx, h⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have := List.all_eq_true.mp (CH_all L hL) x hx
  rw [h1, h2, h3] at this
  exact this

private lemma g2_good : Good (10^21) 30 2 g2 := by
  intro c p0 R hs hp0 cpos dc cop hR top eqn defi
  exact srch_good rfl 2 c p0 R (g2_sound hs) hp0 cpos dc cop hR top eqn defi

/-- slot exponent 71^(1+z) with the excess-30 search. -/
private def tupc : Bool :=
  eLoop (10^21) (4516395*73^5) 71 4516395 8709120 (fun F3 S3 =>
    !okm S3 || step (10^21) (step (10^21) g2 2) 3 F3 S3 73) 40 (71^1) (geo 71 1)

set_option maxHeartbeats 0 in
private lemma tupc_ok : tupc = true := by decide +kernel

private lemma excl {z R : ℕ} (hR : Rest 4 73 R)
    (top : 4516395*71^(1+z) * R < 10^21)
    (eqn : sig (4516395*71^(1+z) * R) = 2*(4516395*71^(1+z) * R) + 30)
    (defi : ∀ d ∈ (4516395*71^(1+z) * R).properDivisors, sig d < 2*d) : False := by
  have cpR : ∀ q, q.Prime → q < 73 → Nat.Coprime q R := fun q hq hlt =>
    (Nat.Prime.coprime_iff_not_dvd hq).mpr (rest_ndvd 4 73 R hR q hq hlt)
  have c0 : Nat.Coprime 4516395 R := by
    rw [show (4516395:ℕ) = 3*5*13*19*23*53 by norm_num]
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (cpR 3 (by norm_num) (by norm_num)) (cpR 5 (by norm_num) (by norm_num)))
      (cpR 13 (by norm_num) (by norm_num))) (cpR 19 (by norm_num) (by norm_num)))
      (cpR 23 (by norm_num) (by norm_num))) (cpR 53 (by norm_num) (by norm_num))
  have c71 : Nat.Coprime 4516395 (71^(1+z)) := Nat.Coprime.pow_right _ (by norm_num)
  have hsig : sig (4516395*71^(1+z)) = 8709120*geo 71 (1+z) := by
    rw [sig_mul c71, sigA, sig_pow_geo (by norm_num)]
  have cop : Nat.Coprime (4516395*71^(1+z)) R :=
    Nat.Coprime.mul_left c0 (Nat.Coprime.pow_left _ (cpR 71 (by norm_num) (by norm_num)))
  have Rge : 73^(4+1) ≤ R := rest_ge 4 73 R hR
  have t0 := tupc_ok
  unfold tupc at t0
  have t3 := eLoop_sound (by norm_num) 40 1 t0 z (by
    have := Nat.mul_le_mul_left (4516395*71^(1+z)) Rge
    calc 4516395*73^5*71^(1+z) = 4516395*71^(1+z)*73^(4+1) := by ring
      _ ≤ 4516395*71^(1+z)*R := this
      _ < 10^21 := top)
  have d0 : 21377603 ∣ 4516395*71^(1+z) := by
    rw [show (21377603:ℕ) = 301093*71 by norm_num]
    exact Nat.mul_dvd_mul (by norm_num : (301093:ℕ) ∣ 4516395) (dvd_pow_self 71 (by omega))
  have hok : okm (8709120*geo 71 (1+z)) = true := by
    apply okm_true (N := 4516395*71^(1+z)*R) (sR := sig R)
      (dvd_mul_of_dvd_left d0 _) _ rfl
    rw [← hsig, ← sig_mul cop]; exact eqn
  rw [hok] at t3
  simp only [Bool.not_true, Bool.false_or] at t3
  rw [← hsig] at t3
  exact step_good rfl (step_good rfl g2_good) _ 73 R t3 le_rfl (by positivity) d0 cop hR top eqn defi

private def start : Finset ℕ := {1,3,5,13,15,19,23,39,53}
private lemma initial : band start 50 := by
  intro i lo hi
  change i+50 ≤ 171 at hi
  have u : i ≤ 121 := by omega
  interval_cases i
  · exact ⟨{3,5,19,23},by decide,by decide⟩
  · exact ⟨{13,15,23},by decide,by decide⟩
  · exact ⟨{13,39},by decide,by decide⟩
  · exact ⟨{53},by decide,by decide⟩
  · exact ⟨{1,53},by decide,by decide⟩
  · exact ⟨{1,15,39},by decide,by decide⟩
  · exact ⟨{3,53},by decide,by decide⟩
  · exact ⟨{1,3,53},by decide,by decide⟩
  · exact ⟨{5,53},by decide,by decide⟩
  · exact ⟨{1,5,53},by decide,by decide⟩
  · exact ⟨{1,5,15,39},by decide,by decide⟩
  · exact ⟨{3,5,53},by decide,by decide⟩
  · exact ⟨{23,39},by decide,by decide⟩
  · exact ⟨{1,23,39},by decide,by decide⟩
  · exact ⟨{1,5,19,39},by decide,by decide⟩
  · exact ⟨{3,23,39},by decide,by decide⟩
  · exact ⟨{13,53},by decide,by decide⟩
  · exact ⟨{1,13,53},by decide,by decide⟩
  · exact ⟨{15,53},by decide,by decide⟩
  · exact ⟨{1,15,53},by decide,by decide⟩
  · exact ⟨{1,3,13,53},by decide,by decide⟩
  · exact ⟨{3,15,53},by decide,by decide⟩
  · exact ⟨{19,53},by decide,by decide⟩
  · exact ⟨{1,19,53},by decide,by decide⟩
  · exact ⟨{1,5,15,53},by decide,by decide⟩
  · exact ⟨{3,19,53},by decide,by decide⟩
  · exact ⟨{23,53},by decide,by decide⟩
  · exact ⟨{1,23,53},by decide,by decide⟩
  · exact ⟨{1,5,19,53},by decide,by decide⟩
  · exact ⟨{3,23,53},by decide,by decide⟩
  · exact ⟨{1,3,23,53},by decide,by decide⟩
  · exact ⟨{5,23,53},by decide,by decide⟩
  · exact ⟨{1,5,23,53},by decide,by decide⟩
  · exact ⟨{1,5,15,23,39},by decide,by decide⟩
  · exact ⟨{3,5,23,53},by decide,by decide⟩
  · exact ⟨{13,19,53},by decide,by decide⟩
  · exact ⟨{1,13,19,53},by decide,by decide⟩
  · exact ⟨{15,19,53},by decide,by decide⟩
  · exact ⟨{1,15,19,53},by decide,by decide⟩
  · exact ⟨{13,23,53},by decide,by decide⟩
  · exact ⟨{1,13,23,53},by decide,by decide⟩
  · exact ⟨{15,23,53},by decide,by decide⟩
  · exact ⟨{39,53},by decide,by decide⟩
  · exact ⟨{1,39,53},by decide,by decide⟩
  · exact ⟨{3,15,23,53},by decide,by decide⟩
  · exact ⟨{3,39,53},by decide,by decide⟩
  · exact ⟨{1,3,39,53},by decide,by decide⟩
  · exact ⟨{5,39,53},by decide,by decide⟩
  · exact ⟨{1,5,39,53},by decide,by decide⟩
  · exact ⟨{1,3,19,23,53},by decide,by decide⟩
  · exact ⟨{3,5,39,53},by decide,by decide⟩
  · exact ⟨{1,3,5,39,53},by decide,by decide⟩
  · exact ⟨{1,5,15,19,23,39},by decide,by decide⟩
  · exact ⟨{3,5,19,23,53},by decide,by decide⟩
  · exact ⟨{13,15,23,53},by decide,by decide⟩
  · exact ⟨{13,39,53},by decide,by decide⟩
  · exact ⟨{1,13,39,53},by decide,by decide⟩
  · exact ⟨{15,39,53},by decide,by decide⟩
  · exact ⟨{1,15,39,53},by decide,by decide⟩
  · exact ⟨{1,3,13,39,53},by decide,by decide⟩
  · exact ⟨{3,15,39,53},by decide,by decide⟩
  · exact ⟨{19,39,53},by decide,by decide⟩
  · exact ⟨{1,19,39,53},by decide,by decide⟩
  · exact ⟨{1,5,15,39,53},by decide,by decide⟩
  · exact ⟨{3,19,39,53},by decide,by decide⟩
  · exact ⟨{23,39,53},by decide,by decide⟩
  · exact ⟨{1,23,39,53},by decide,by decide⟩
  · exact ⟨{1,5,19,39,53},by decide,by decide⟩
  · exact ⟨{3,23,39,53},by decide,by decide⟩
  · exact ⟨{1,3,23,39,53},by decide,by decide⟩
  · exact ⟨{5,23,39,53},by decide,by decide⟩
  · exact ⟨{1,5,23,39,53},by decide,by decide⟩

private lemma c285 {x : ℕ} (X : x.Prime) (hx : 73 ≤ x) : Nat.Coprime 285 x := by
  rw [show (285:ℕ) = 3*5*19 by norm_num]
  exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (cop_small X (by norm_num) (by omega))
    (cop_small X (by norm_num) (by omega))) (cop_small X (by norm_num) (by omega))

set_option maxHeartbeats 4000000 in
private lemma boxH (c e f g k h p q r t s : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (T : t.Prime) (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oT : Odd t) (oS : Odd s)
    (hp : 73 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (ht : r+2 ≤ t) (hs : t+2 ≤ s)
    (hc : 1 ≤ c)
    (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hk : 0 < k) (hh : 0 < h) :
    let n := 3*5*13*19*23*53*71^c*p^e*q^f*r^g*t^k*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  obtain ⟨c',rfl⟩ : ∃ c', c = c'+1 := ⟨c-1, by omega⟩
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have htk : t ≤ t^k := Nat.le_self_pow (by omega) t
  have h71 : 1 ≤ 71^c' := Nat.one_le_pow _ _ (by norm_num)
  set M := 71^c'*p^e*q^f*r^g*t^k with hM
  have en : n = 320664045 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqrt : p*q*r*t ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h71 hpe) hqf) hrg) htk
    simpa [hM] using this
  have top' : 320664045 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have tW : t ≤ 2719 := by
    by_contra hc
    push Not at hc
    have k1 : 73*75*77*t ≤ p*q*r*t :=
      Nat.mul_le_mul_right t (Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega))
    have k2 : 320664045*(73*75*77*t)*t ≤ 320664045 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqrt)) (by omega)
    have k3 : 320664045*(73*75*77*2720)*2720 ≤ 320664045*(73*75*77*t)*t :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M4 : 33304425 ≤ M := by
    have : 73*75*77*79 ≤ p*q*r*t :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*50 ≤ 306392595*M := by
    by_contra hc
    push Not at hc
    have k1 : 306392595*33304425 ≤ 306392595*M := Nat.mul_le_mul_left _ M4
    have k2 : 200000000000000 ≤ s := by omega
    have k3 : 320664045 * 33304425 * 200000000000000 ≤ 320664045 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M4) k2
    omega
  have mx : bounded 2720 M := by
    have hp' : p ≤ 2720 := by omega
    have hq' : q ≤ 2720 := by omega
    have hr' : r ≤ 2720 := by omega
    have ht' : t ≤ 2720 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod
      (bound_pwr (by norm_num) (by norm_num) c') (bound_pwr P hp' e))
      (bound_pwr Q hq' f)) (bound_pwr R hr' g)) (bound_pwr T ht' k)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 81) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (320664045 * M) s := by
    change Nat.Coprime (3*5*13*19*23*53*71 * (71^c'*p^e*q^f*r^g*t^k)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    have ctS : Nat.Coprime t s := (Nat.coprime_primes T Sp).mpr (by omega)
    refine Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (cps (i := 3) (by norm_num) (by norm_num)) (cps (i := 5) (by norm_num) (by norm_num)))
      (cps (i := 13) (by norm_num) (by norm_num))) (cps (i := 19) (by norm_num) (by norm_num)))
      (cps (i := 23) (by norm_num) (by norm_num))) (cps (i := 53) (by norm_num) (by norm_num)))
      (cps (i := 71) (by norm_num) (by norm_num))) ?_
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (cps (i := 71) (by norm_num) (by norm_num)))
      (Nat.Coprime.pow_left _ cpS)) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS))
      (Nat.Coprime.pow_left _ ctS)
  have oddM : Odd M := by
    rw [hM]
    exact (((((show Odd 71 by decide).pow).mul oP.pow).mul oQ.pow).mul oR.pow).mul oT.pow
  have oddm : Odd (320664045 * M) := (show Odd 320664045 by decide).mul oddM
  -- small excess: σ(3·5·19) = 480 and n odd force E ≡ 30 (mod 60); E = 30 is excluded by the search
  have small : ∀ E : ℕ, 0 < E → E < 50 → 2*(320664045*M*s^h)+E = sig (320664045*M*s^h) →
      hits start E := by
    intro E pos lo hE
    have hE0 := hE
    have cR : Nat.Coprime 285 (1125137 * M * s^h) := by
      rw [hM]
      refine Nat.Coprime.mul_right (Nat.Coprime.mul_right (by norm_num) ?_)
        (Nat.Coprime.pow_right _ (c285 Sp (by omega)))
      exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
        (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by norm_num))
        (Nat.Coprime.pow_right _ (c285 P hp)))
        (Nat.Coprime.pow_right _ (c285 Q (by omega)))) (Nat.Coprime.pow_right _ (c285 R (by omega))))
        (Nat.Coprime.pow_right _ (c285 T (by omega)))
    have e3 : 320664045*M*s^h = 285 * (1125137 * M * s^h) := by ring
    rw [e3, sig_mul cR, sig285] at hE
    have oR' : Odd (1125137 * M * s^h) := ((show Odd 1125137 by decide).mul oddM).mul oS.pow
    obtain ⟨u,hu⟩ := oR'
    rw [hu] at hE
    have h3 : E = 30 := by omega
    exfalso
    subst h3
    have eN : 320664045*M*s^h = 4516395*71^(1+c') * (p^e*(q^f*(r^g*(t^k*s^h)))) := by
      rw [hM]; ring
    rw [eN] at hE0 top hdef
    exact excl
      (rest_succ P hp he (rest_succ Q hq hf (rest_succ R hr hg (rest_succ T ht hk
        (rest_zero Sp hs hh)))))
      top hE0.symm (fun d hd => deficient_sig (hdef d hd))
  exact concludeTop (B := 320664045) (K := 53) (L := 50) (S := 306392595) (W := 2720)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB])
    (by norm_num) (by norm_num) big chainB certB start (by decide) initial (by decide)
    small hw hdef

private lemma caseH :
  let fitsBox := fun (b : List (ℕ × ℕ × Bool) × ℕ × ℕ) (xs ys : List (ℕ × ℕ)) => List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) => x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) b.1 xs ∧ (ys.foldr (fun (x : ℕ × ℕ) (rest : ℕ → Prop) p => p ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2)) (fun _ => True)) b.2.1 ∧ ys.length = b.2.2
  let closed := fun (b : List (ℕ × ℕ × Bool) × ℕ × ℕ) => ∀ (xs ys : List (ℕ × ℕ)), fitsBox b xs ys → ((∀ x ∈ xs ++ ys, Nat.Prime x.1) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) → let n := ((xs ++ ys).map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod; n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closed ([(3,1,true),(5,1,true),(13,1,true),(19,1,true),(23,1,true),(53,1,true),(71,1,false)],73,5) := by
  intro fitsBox closed xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  change List.Forall₂ _ [(3,1,true),(5,1,true),(13,1,true),(19,1,true),(23,1,true),(53,1,true),(71,1,false)] xs at hs0
  change ys.length = 5 at hl0
  obtain ⟨⟨p0,e0⟩, _, ⟨_, rfl, he0, w0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1,e1⟩, _, ⟨_, rfl, he1, w1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p2,e2⟩, _, ⟨_, rfl, he2, w2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨p3,e3⟩, _, ⟨_, rfl, he3, w3⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain ⟨⟨p4,e4⟩, _, ⟨_, rfl, he4, w4⟩, hs5, rfl⟩ := List.forall₂_cons_left_iff.mp hs4
  obtain ⟨⟨p5,e5⟩, _, ⟨_, rfl, he5, w5⟩, hs6, rfl⟩ := List.forall₂_cons_left_iff.mp hs5
  obtain ⟨⟨p6,e6⟩, _, ⟨_, rfl, he6, w6⟩, hs7, rfl⟩ := List.forall₂_cons_left_iff.mp hs6
  obtain rfl := List.forall₂_nil_left_iff.mp hs7
  obtain ⟨⟨p,a⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨q,b⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨r,c⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain ⟨⟨t,d⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain ⟨⟨s,k⟩, _, rfl, hl5⟩ := List.length_eq_succ_iff.mp hl4
  obtain rfl := List.length_eq_zero_iff.mp hl5
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp,_,P,oP,ha,hq,_,Q,oQ,hb,hr,_,R,oR,hc,ht,_,T,oT,hd,hs,_,S,oS,hk,_⟩
  have eq0 : 1 = e0 := w0 rfl
  subst e0
  have eq1 : 1 = e1 := w1 rfl
  subst e1
  have eq2 : 1 = e2 := w2 rfl
  subst e2
  have eq3 : 1 = e3 := w3 rfl
  subst e3
  have eq4 : 1 = e4 := w4 rfl
  subst e4
  have eq5 : 1 = e5 := w5 rfl
  subst e5
  intro n top hw hdd
  have en : n = 3*5*13*19*23*53*71^e6*p^a*q^b*r^c*t^d*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH e6 a b c d k p q r t s P Q R T S oP oQ oR oT oS hp hq hr ht hs he6
    ha hb hc hd hk top hw hdd


theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 := caseH
