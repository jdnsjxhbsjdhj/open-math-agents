import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1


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
    (sP : s.Prime) (cop : Nat.Coprime (B*M) s) (hh : 0 < h) (hs : 59 ≤ s)
    (mx : bounded W M) (mp : 0 < M) (oddm : Odd (B*M)) (hL : 1 ≤ L)
    (step : K*W+2*L ≤ S) (hS : S + B ≤ sig B)
    (cap1 : B + 6*L ≤ 3*S) (cap2 : B + 60*L ≤ 58*S)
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
        have m_le : B*M + 60*L ≤ 58*P := by
          have c := Nat.mul_le_mul_right M cap2
          have c2 := Nat.mul_le_mul_left (60*L) (show 1 ≤ M from mp)
          rw [mul_one] at c2
          have : (B + 60*L)*M = B*M + 60*L*M := by ring
          have : 58*S*M = 58*(S*M) := by ring
          omega
        by_contra hc
        push_neg at hc
        -- P < y0 + L, so s*(P - L) < s*y0
        have hc' : P - L + 1 ≤ y0 := by omega
        have k1 := Nat.mul_le_mul_left s hc'
        have k2 : 59*(P - L + 1) ≤ s*(P - L + 1) := Nat.mul_le_mul_right _ hs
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

/-! ## congruence filter: slot primes other than 3, 5 do not divide sigma of a unitary part -/

private def okm (x : ℕ) : Bool := x % 17 != 0 && x % 19 != 0 && x % 23 != 0 && x % 43 != 0

private lemma okm_true {x N E sR : ℕ} (dN : 319447 ∣ N) (eq : x * sR = 2*N + E)
    (hE : E = 30) : okm x = true := by
  simp only [okm, Bool.and_eq_true, bne_iff_ne, ne_eq]
  obtain ⟨k, rfl⟩ := dN
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> intro hx <;> obtain ⟨t, rfl⟩ := Nat.dvd_of_mod_eq_zero hx <;>
    rw [mul_assoc] at eq <;> omega

/-! ## primes ≥ P0 are coprime to the product of the odd primes below P0 -/

private def PL : List ℕ := [5,7,11,13,17,19,23,29,31,37,41,43,47]

private lemma cop_PRM {p : ℕ} (hp : p.Prime) (h : 49 ≤ p) :
    Nat.gcd p 102481630431415235 = 1 := by
  have e : PL.prod = 102481630431415235 := by decide
  rw [← e]
  apply Nat.coprime_list_prod_right_iff.mpr
  intro n hn
  have hb : ∀ n ∈ PL, 0 < n ∧ n < 49 := by decide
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
      else (Nat.gcd p 102481630431415235 != 1 ||
          eLoop Bd (c*(p+2)^(j+1)) p c sc (fun c' sc' => !okm sc' || k c' sc' (p+2)) 80 (p^1) (geo p 1)) &&
        pL Bd c sc j k cap f (p+6)

private def Concl (Bd c sc j : ℕ) (k : ℕ → ℕ → ℕ → Bool) (p : ℕ) : Prop :=
  (∃ x, 49 ≤ x ∧ x ≤ p ∧ (sc*x^(j+2) ≤ 2*c*(x-1)^(j+2) ∨ Bd ≤ c*x^(j+2))) ∨
  Nat.gcd p 102481630431415235 ≠ 1 ∨
  (∀ i, c*(p+2)^(j+1)*p^(1+i) < Bd →
    (!okm (sc*geo p (1+i)) || k (c*p^(1+i)) (sc*geo p (1+i)) (p+2)) = true)

private def Cover (Bd c sc j : ℕ) (k : ℕ → ℕ → ℕ → Bool) (cap y : ℕ) : Prop :=
  ∀ p, y ≤ p → p < cap → p % 6 = y % 6 → Concl Bd c sc j k p

private lemma pL_sound {Bd c sc j cap : ℕ} {k : ℕ → ℕ → ℕ → Bool} :
    ∀ f y, pL Bd c sc j k cap f y = true → 49 ≤ y → Cover Bd c sc j k cap y := by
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
  ∀ c p0 R, g c (sig c) p0 = true → 49 ≤ p0 → 0 < c → 319447 ∣ c → Nat.Coprime c R →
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
    (hp0 : 49 ≤ p0) (cpos : 0 < c) (dc : 319447 ∣ c) (cop : Nat.Coprime c R)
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
  · have st1 : 49 ≤ st 1 p0 c (sig c) := by unfold st; have := le_max_left p0 (sig c/(2*c-sig c)+1); omega
    have st5 : 49 ≤ st 5 p0 c (sig c) := by unfold st; have := le_max_left p0 (sig c/(2*c-sig c)+1); omega
    exact step_core hE hg (pL_sound 3000 _ h1 st1) (pL_sound 3000 _ h5 st5)
      hp0 cpos dc cop hR top eqn defi

private lemma srch_good {Bd E : ℕ} (hE : E = 30) : ∀ j, Good Bd E j (srch Bd j)
  | 0 => leaf_good hE
  | j+1 => step_good hE (srch_good hE j)




/-! ## box [(3, 1, True), (5, 1, True), (17, 1, True), (19, 1, True), (23, 1, True), (43, 1, True)] + 5 free primes ≥ 49 -/

private lemma deficient_sig {d : ℕ} (h : d.Deficient) : sig d < 2*d := by
  unfold Nat.Deficient at h
  have := sig_eq d
  omega

private def chainB : List ℕ := [1,3,5,15,17,19,23,43,51,57,69,85,95,115,129,215,255,285,323,345,391,437,645,731,817,969,989,1173,1311,1615,1955,2185,2193,2451,2967,3655,4085,4845,4945,5865,6555,7429,10965,12255,13889,14835,16813,18791,22287,37145,41667,50439,56373,69445,84065,93955,111435,208335,252195,281865,319447,958341,1597235]

private lemma certB : testChain 4791705 51 54 4332135 0 0 chainB = true := by decide +kernel

private lemma sigB : sig 4791705 = 9123840 := by
  rw [show (4791705 : ℕ) = 3*5*17*19*23*43 by norm_num]
  rw [sig_mul (by decide : Nat.Coprime (3*5*17*19*23) (43)),
    sig_mul (by decide : Nat.Coprime (3*5*17*19) (23)),
    sig_mul (by decide : Nat.Coprime (3*5*17) (19)),
    sig_mul (by decide : Nat.Coprime (3*5) (17)),
    sig_mul (by decide : Nat.Coprime (3) (5)),
    sig_prime (by norm_num : Nat.Prime 3),
    sig_prime (by norm_num : Nat.Prime 5),
    sig_prime (by norm_num : Nat.Prime 17),
    sig_prime (by norm_num : Nat.Prime 19),
    sig_prime (by norm_num : Nat.Prime 23),
    sig_prime (by norm_num : Nat.Prime 43)]

private lemma sigA : sig 4791705 = 9123840 := by
  rw [show (4791705 : ℕ) = 3*5*17*19*23*43 by norm_num]
  rw [sig_mul (by decide : Nat.Coprime (3*5*17*19*23) (43)),
    sig_mul (by decide : Nat.Coprime (3*5*17*19) (23)),
    sig_mul (by decide : Nat.Coprime (3*5*17) (19)),
    sig_mul (by decide : Nat.Coprime (3*5) (17)),
    sig_mul (by decide : Nat.Coprime (3) (5)),
    sig_prime (by norm_num : Nat.Prime 3),
    sig_prime (by norm_num : Nat.Prime 5),
    sig_prime (by norm_num : Nat.Prime 17),
    sig_prime (by norm_num : Nat.Prime 19),
    sig_prime (by norm_num : Nat.Prime 23),
    sig_prime (by norm_num : Nat.Prime 43)]

/-! ## level-2 table: every second-prime node of the search, bucketed by c % 67 -/

private def T2_0 : List (ℕ × ℕ × ℕ) := [(108904946440935,216534780887040,85),(266013721634415,523874469888000,151),(182382982593855,360891301478400,141),(171886120286295,340268941393920,133),(140395533363615,278401861140480,109),(126758216349285,251459745546240,85),(206000922785865,407291611668480,159),(237061310433645,466996670300160,109),(223251913709355,440054554705920,109),(214906047776295,423756237864960,105),(204839384743635,404131733913600,109),(208668158290245,411615654912000,111),(197181837650415,389163891916800,105),(227424846675885,448203713126400,111),(185695517010585,366712128921600,99),(191029988019345,377189618319360,109),(241492362965115,475644756787200,111),(194600642001015,384174611251200,111),(250870707157935,493938785894400,111),(183888680056005,363219632455680,105),(173176718110995,342264653660160,99),(185222297808195,365880582144000,111),(168014326812195,332286092328960,109),(215809466253585,425751950131200,129),(181823723536485,359228207923200,109),(226736527836045,447039547637760,129),(175026574993065,345923459481600,105),(243127120209735,478970943897600,129),(158894102184315,314324681932800,91),(151236555091095,299356839936000,91),(164830852177935,325966336819200,99),(152312053278345,301518861557760,99),(199418873879895,393820553871360,129),(222606614797005,439056698572800,133),(148139120311815,293369703137280,99),(205699783293435,406127446179840,133),(139750234451265,276905076940800,91),(124047960917415,246137846169600,81),(141040832275965,279399717273600,85),(264981243374655,521546138910720,129),(135921460904655,269421155942400,91),(157302364867185,311331113533440,105),(161733417398655,319979200020480,105),(130328870330955,258444738478080,85),(193955343088665,383176755118080,129),(200064172792245,395151028715520,133),(233877835799385,461009533501440,133),(135147102209835,268090681098240,105),(135792401122185,269421155942400,109),(120649386645705,239485471948800,81),(163411194570765,323305387130880,109),(138330576844095,274410436608000,111),(171154781518965,338439538483200,111),(130716049678365,259442594611200,105),(143019748940505,283557451161600,111),(127274455479165,252623911034880,99),(281371835748345,553477535170560,129),(166465609422555,329292523929600,111),(123101522512635,244474752614400,99),(116777593171605,232001550950400,91),(250784667302955,493938785894400,133),(111486142090335,221524061552640,75),(161174158341285,319313962598400,129),(218261602120515,430741230796800,141),(212281832199405,419099575910400,141),(292298897330805,574765132677120,129),(166637689132515,329957761351680,129),(144783565967595,287382566338560,129),(149343678281535,296363271536640,133),(112948819624995,224517629952000,91),(297762428122035,585408931430400,129),(124263060554865,246969392947200,111),(166250509785105,329292523929600,133),(158463902909415,314324681932800,141),(121983004397895,242479040348160,109),(236200911883845,465666195456000,141),(273327109307715,537844455751680,133),(117422892083955,233498335150080,105),(176403212672745,349249646592000,141),(290233940811285,570773708144640,133),(169864183694265,336776444928000,151),(248160451726065,488949505228800,141),(103656515287155,206223600844800,81),(105334292459265,209549787955200,85),(189094091282295,374196049920000,151),(301505161813665,592726543073280,133),(195504060478305,386669251584000,151),(307140772314855,603702960537600,133),(227553906458355,449035259904000,151),(266099761489395,523874469888000,141),(178984408322145,354737855324160,159),(233963875654365,461508461568000,151),(290018841173835,570441089433600,141),(110582723613045,220027277352960,99),(185824576793055,368208913121280,165),(199246794169935,394153172582400,159),(357861266825565,702490717716480,133),(253193783242395,498928066560000,151),(206861321335665,409121014579200,165),(190384689106995,377189618319360,169),(213873569516535,422758381731840,165),(307958150937165,605366054092800,141),(325897460700495,640291018752000,141),(285243629222445,561294074880000,151),(319917690779385,628649363865600,141),(100257941015445,199571226624000,81),(95783868556485,190756830781440,75),(93159652979595,185601240760320,73),(246525694481445,486122246184960,159),(239771565865515,472983807098880,159),(83222049729405,166143046164480,75),(90062218200315,179614103961600,81),(80941993572435,161652693565440,73),(94622330514255,188594809159680,85),(101462498985165,202065866956800,91),(77414359518255,154667700633600,69),(92643413849715,184603384627200,75),(90105238127805,179614103961600,73)]

set_option maxHeartbeats 0 in
private lemma ch2_0 : T2_0.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_1 : List (ℕ × ℕ × ℕ) := [(1962859661085,3902083891200,133),(1316276571795,2625038254080,75),(2190158979465,4344407654400,129),(2816195237715,5557951365120,99),(3051841706205,6048230031360,199),(2956812612645,5833418342400,109),(3413337514815,6726824755200,129),(4106793062415,8095838699520,159),(366857884631265,721679686041600,105),(248871559914885,491172072652800,91),(171041448112305,338307206307840,99),(4344365796315,8553052569600,169),(343676564598855,676821049344000,103),(205703952076785,405902123827200,141),(110384634528345,219421052928000,141),(4681462243065,9196830720000,151),(133831779187335,265603960258560,165),(148362883351905,294486132695040,159),(218602225262145,431005639680000,151),(212476701258345,420594389360640,159),(425002206032115,836805321031680,129),(294597248217465,579722224435200,141),(380894580673935,751606392176640,133),(284328327316755,559802327040000,151),(5694035760255,11158821273600,141),(345826918884885,679226823475200,141)]

set_option maxHeartbeats 0 in
private lemma ch2_1 : T2_1.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_2 : List (ℕ × ℕ × ℕ) := [(1424463687285,2837879193600,81),(2088383165265,4138573824000,91),(2989875377145,5926043566080,195),(3047663339445,6008596070400,99),(3670489155345,7242504192000,151),(3749466037155,7378485903360,109),(3687183455565,7259365048320,129),(185099649327015,365737520332800,99),(223940865054255,441870636810240,129),(135454010915085,268392424734720,109),(142311515774685,281590351257600,111),(193989364194165,383326532075520,109),(4317072244635,8513637580800,193),(240579303577365,473828601692160,133),(126837825736155,251911047168000,91),(4433290257705,8718595522560,159),(5542177045395,10898244403200,159),(195127144963005,386798007214080,99),(181427545367085,358613443584000,151),(405252523035915,797158294732800,109),(299571823847085,591153885020160,105),(4296525413595,8458456596480,175),(278787420073185,551395985817600,111),(317123312174535,626266070876160,115),(344543700285885,676736964034560,133),(362964576401715,713953691320320,133),(177363125351985,353027244810240,109),(446477813252265,881058025267200,129)]

set_option maxHeartbeats 0 in
private lemma ch2_2 : T2_2.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_3 : List (ℕ × ℕ × ℕ) := [(1464589424955,2916709171200,81),(3855084798765,7583443845120,109),(2262063304695,4480170393600,111),(2961939736995,5853125836800,111),(3918651557295,7725337804800,169),(4450300810455,8744872181760,129),(188667409118865,372388872683520,133),(194471246799195,383813307187200,133),(324478109762445,638523694448640,105),(230249058436065,454312926904320,129),(139269616856355,275847769866240,109),(4587065654565,9012894105600,141),(448084634856735,879867364147200,105),(118325975141895,235093985280000,151),(160772517628185,318094725611520,129),(308010466772355,607574826270720,105),(4558171673415,8960778731520,159),(3994417996755,7882997760000,201),(220502797549935,434895132672000,151),(542146743180915,1063406544076800,111),(6461321898495,12645642240000,141)]

set_option maxHeartbeats 0 in
private lemma ch2_3 : T2_3.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_4 : List (ℕ × ℕ × ℕ) := [(1538745851535,3062544629760,85),(160436379522435,317861301288960,105),(2187897294705,4335648768000,111),(2983444909035,5905679155200,175),(3179281892385,6279026688000,151),(3990239629995,7847962214400,129),(4805691986895,9459597312000,151),(186325386632835,367791479193600,129),(4091047519785,8070218956800,183),(4444838266755,8733923573760,133),(242346963551865,477697985740800,129),(118110549668505,234294116474880,99),(169014039393165,335341885317120,91),(196339398410955,387690209280000,151),(388939613783685,765183797452800,111),(238806487728285,470397453926400,141),(5059959021015,9932577177600,141),(255475746497955,505205560442880,129),(220205826840855,437257842278400,115),(527618523622755,1034519298785280,109),(424563324187755,835118213529600,111),(343188241942305,677044400947200,115),(437371062898845,858729434112000,111),(324665273759745,637846194585600,141),(392797281311445,771841828454400,133),(4649664488685,9144277401600,175),(93455636597445,186414174904320,75)]

set_option maxHeartbeats 0 in
private lemma ch2_4 : T2_4.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_5 : List (ℕ × ℕ × ℕ) := [(1749025033755,3476402012160,99),(2692252996185,5321023488000,109),(2463669500865,4877604864000,111),(2803976389965,5559484170240,183),(3206565860655,6319536537600,105),(5193187586835,10204832563200,165),(3253438318965,6416760176640,133),(3928915389405,7725337804800,109),(4283348224845,8430428160000,141),(4753356984885,9333469347840,129),(156928966463355,310324060569600,133),(115841083179585,229873141555200,91),(146355053539395,289977605406720,85),(386195001826965,760054995025920,109),(4018165686735,7942120243200,235),(297044870298285,586578242764800,105),(299771177941905,591569165721600,111),(359400649973865,708937696051200,111),(428058527982495,841972918026240,111),(4233265324185,8355977625600,213),(400084659610005,785875316244480,129),(86452051819215,172134452920320,75)]

set_option maxHeartbeats 0 in
private lemma ch2_5 : T2_5.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_6 : List (ℕ × ℕ × ℕ) := [(3407855804295,6720255590400,133),(1857212149245,3689242951680,105),(2249528204415,4456083456000,111),(3973535746365,7811174891520,105),(4171941083595,8198317670400,109),(241332454185855,475458776432640,105),(205582252353195,405805557104640,99),(215847320723085,425918368972800,109),(4409513817495,8691005030400,181),(143548801089555,284131486679040,99),(150903282424935,298521461145600,111),(150716434680165,298213805260800,109),(3954273092265,7804167782400,199),(333326395548165,656837650022400,105),(211700071295355,419629050593280,103),(277199516120055,548225049968640,109),(5940894818445,11676690432000,159),(5202493077945,10208482099200,141),(352855516363215,695851189862400,115),(5678922722685,11128165171200,133),(436522854446565,858315941683200,111),(344909029458495,677360815718400,133),(361731747372495,715683571384320,133),(6005745753915,11771943321600,141),(4932815920545,9687328358400,159),(87852763024815,174909925048320,109),(230339257490985,453992607129600,159),(90555313395045,180275947315200,91),(333197335765695,660519666892800,141),(4780640953155,9398285107200,175),(241671476898015,480577104691200,129),(96088189741035,191663266037760,75),(77031003951435,153594737049600,99)]

set_option maxHeartbeats 0 in
private lemma ch2_6 : T2_6.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_7 : List (ℕ × ℕ × ℕ) := [(1965399264735,3902083891200,111),(2147752390215,4256818790400,109),(2680043731845,5315111239680,175),(2523374145165,4989280665600,99),(2558046922545,5055629230080,105),(3814614058335,7515124531200,133),(4205003848095,8261819596800,111),(4414966777785,8671297536000,111),(182906572199205,361104361390080,129),(188533193461815,372182600908800,129),(255390655400565,502889090457600,111),(123386897295615,244497744691200,105),(125190523807845,248259248455680,133),(137807562243345,273362654822400,133),(381803107108755,751271364771840,109),(429345905781435,843116171673600,109),(197359983658905,390425171558400,133),(359742231456495,708937696051200,111),(336856272120285,664738494013440,111),(92412549502815,183898513244160,75),(332868260633115,658568624947200,129),(451975671818115,888620776243200,115),(440752607450985,866330943160320,129),(7095044051565,13874076057600,133),(197812013941785,393532058050560,115)]

set_option maxHeartbeats 0 in
private lemma ch2_7 : T2_7.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_8 : List (ℕ × ℕ × ℕ) := [(1665218113305,3310859059200,85),(2069733849405,4102297436160,99),(2210351224335,4375063756800,91),(3128537736435,6180270243840,129),(3296122827105,6503473152000,133),(3440592732855,6788136960000,151),(4383178606815,8608233553920,109),(3714764509545,7331187916800,181),(4184773269585,8236272844800,141),(266212088638005,523974978109440,109),(226776298987545,447214287421440,109),(158347646562705,313124495523840,109),(127818266079615,253290936729600,99),(101204983175055,201031478968320,105),(352160124966795,693228852264960,109),(4810167439365,9442079539200,133),(182905604274795,362531767910400,91),(154639585648455,306016805191680,129),(204759085351245,406092629606400,103),(4864102870845,9577842278400,181),(295069470745215,582904327864320,111),(185931125145435,367530318397440,159),(5819530514205,11407573647360,133),(420907253272755,827225726976000,111),(216511230617655,427890213273600,141),(370721618457555,730643749355520,115),(406532818694865,799399036846080,129),(4319611848285,8531374325760,235),(5320627773015,10453730918400,169),(101136921797235,201528837734400,81),(84972344564985,169267669401600,109)]

set_option maxHeartbeats 0 in
private lemma ch2_8 : T2_8.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_9 : List (ℕ × ℕ × ℕ) := [(1603251784245,3192614092800,109),(1909527984435,3791721922560,105),(2516943677055,4977967104000,111),(3497412770745,6897623040000,141),(3611062429935,7153820467200,243),(1224419586945,2443729305600,73),(3815246563395,7532204359680,183),(4240309130535,8349408460800,165),(178887730882065,353438584012800,129),(4951743155295,9716524646400,129),(256192614316185,504792141004800,129),(261396741365535,515730676285440,99),(4005304750515,7901391421440,195),(244767292081005,484011135590400,99),(217663453585365,431285413109760,103),(104273840225715,207300651909120,129),(237599658490395,470702993080320,109),(4065661066695,8020950220800,199),(268539975594285,531703272038400,111),(407885373265215,801480805171200,111),(5103918122685,10014326784000,141),(4917070377915,9656672256000,151),(329012509787355,649748207370240,129),(169918397044635,336515101655040,169),(142149996982545,282112782336000,181),(6174921690645,12098941747200,141),(4444493263995,8758886400000,201),(68984015826045,137923884933120,75)]

set_option maxHeartbeats 0 in
private lemma ch2_9 : T2_9.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_10 : List (ℕ × ℕ × ℕ) := [(1514959827915,3013932810240,75),(1983684411015,3937557381120,109),(2289960611205,4540606709760,129),(2259140364645,4480170393600,133),(3140727833955,6207860736000,151),(3470119219065,6831931392000,105),(3520844208195,6937038028800,133),(4263740567985,8403275612160,165),(4327307326515,8507068416000,141),(4899408153285,9613753712640,129),(179536556489295,354931974144000,91),(158384236022085,313489303142400,85),(121771709374215,241363158220800,111),(125362268098455,248511504384000,91),(5144043860355,10090237132800,129),(4726686354855,9295222210560,159),(230567821819485,456854208307200,103),(246119846651355,487133788078080,105),(297565259044695,585180032532480,129),(166964464246695,331541149040640,91),(93557699913945,186091300454400,81),(154032802460895,305669150392320,165),(190751915794785,377866570752000,151),(421383031245615,829379391160320,115),(463241420693385,910240992460800,111),(241074957542565,474920506368000,151),(593558412387645,1163670064128000,115),(244548656165265,482904669265920,159),(220596829968855,436566328197120,165),(73073793544005,145758270873600,91)]

set_option maxHeartbeats 0 in
private lemma ch2_10 : T2_10.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_11 : List (ℕ × ℕ × ℕ) := [(1785595326315,3547348992000,91),(2432178415605,4826365378560,159),(2990795384505,5912248320000,151),(3104445043695,6131220480000,141),(3293861142345,6516611481600,193),(3372195935685,6652374220800,141),(3698376878445,7278269644800,111),(3763869902385,7421696409600,165),(4700034891645,9223107379200,109),(243169766384235,479158165094400,109),(214520420941305,423210559242240,109),(169794464386515,335490530918400,109),(4768738357935,9365001338880,133),(225062229441765,443517599416320,133),(126717391022685,251223255613440,109),(375519610174515,738942356275200,105),(326831325671355,643201523712000,111),(217265349150555,430232120524800,99),(158993894232645,315753475276800,91),(238366944628635,472625130700800,111),(397520771599065,782832588595200,115),(204810117009495,404923683225600,141),(270141334655055,531538495488000,141),(81553530131355,162371579166720,85),(397324292527245,784942604328960,129),(254701675305435,501533835264000,151),(627428253344205,1228825339822080,111),(4495208669715,8847351152640,183),(164350196249385,327245900636160,105),(4474019750205,8828957491200,225),(4354591294785,8588088115200,213)]

set_option maxHeartbeats 0 in
private lemma ch2_11 : T2_11.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_12 : List (ℕ × ℕ × ℕ) := [(2506334842185,4966288588800,141),(2434420933545,4817387520000,111),(2644383863235,5226865459200,111),(3867562398585,7628771082240,159),(3819405763335,7534832025600,181),(4101282601665,8080072704000,165),(187945337509005,371110513213440,129),(3873983283285,7646507827200,195),(4147512971505,8166785679360,169),(288344859032085,568356255498240,109),(269164392256245,530031748055040,129),(160606494633345,318154322534400,111),(5202464327715,10202350878720,129),(236742134963595,468397873152000,99),(261343754691645,517259649392640,105),(210526946910435,417372980428800,103),(229809505753005,455519025561600,109),(315971357542305,621007381463040,129),(191168621628405,377739493908480,159),(100855025792085,200613534105600,129),(447447961013385,880157721231360,115),(5362344356745,10515043123200,141),(472401445222995,927909126144000,111),(5423984849865,10642046976000,151),(417984447390495,821604565647360,129),(5630095248735,11036196864000,141),(255986810586435,503997272064000,151),(325681661474115,640040660582400,141),(200054483964735,394957895270400,169)]

set_option maxHeartbeats 0 in
private lemma ch2_12 : T2_12.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_13 : List (ℕ × ℕ × ℕ) := [(2308245757485,4581992448000,151),(1916571790785,3801356697600,85),(2067462581235,4099158835200,105),(3227074358055,6373403688960,133),(3331092690195,6562595635200,109),(3600769847595,7095865835520,129),(3845405554665,7567677849600,129),(4249921290765,8350138368000,111),(176068943331945,347730125783040,129),(219881850082395,433805746176000,111),(181479822868635,358387719782400,141),(413295591546615,811889646796800,105),(153533564300355,303736283136000,111),(367530093758895,723446499409920,105),(159510123779115,315579830353920,133),(116402872257195,231384961843200,81),(401192865975585,789566310973440,109),(282380815486785,558377365708800,111),(308580593416665,609138944409600,109),(5299735939215,10397528064000,141),(444682160137155,874356491796480,111),(193036773240165,381487165931520,165),(89494870744905,178148997734400,111),(4908704060985,9656672256000,181),(5274052400415,10346434560000,151),(402682511225985,795203968204800,133),(419337001960845,824380256747520,133),(122708823121065,244708943339520,91),(85751494964805,170971382292480,99),(74689594803645,149106902630400,73),(106966098013605,212959184486400,75),(455442920805885,897077262090240,129)]

set_option maxHeartbeats 0 in
private lemma ch2_13 : T2_13.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_14 : List (ℕ × ℕ × ℕ) := [(1776270668385,3529831219200,105),(344686828514235,679904323338240,109),(2768297354535,5465545113600,105),(2960923895535,5853125836800,133),(3303799138515,6516611481600,129),(3452121575085,6805654732800,141),(393534350957955,773832066416640,103),(379209357192255,744944310190080,105),(166512414796995,329131579392000,141),(5147877224355,10116513792000,141),(143225792255505,283945579315200,81),(359964039480945,708837297315840,105),(100008101516745,198809203507200,81),(413184184405365,812185259212800,109),(5505520502145,10790948044800,129),(4579628928405,9012894105600,169),(334377456039915,656834730393600,129),(4503862488945,8868372480000,181),(183936127518915,365483366645760,103),(165848495319015,328502837329920,165),(360227295753645,711966081024000,129),(360275452388895,709882998865920,133),(391296030551535,772483197911040,129),(257696040510165,507377654784000,151),(473512890781155,930936051302400,115),(270898663630305,533074037760000,151),(441038624322435,868229869731840,129),(5223001575345,10263663083520,169),(395266705650015,779831465656320,133),(5327019907485,10454241853440,159),(289499324517735,575291322777600,141),(4390212829755,8691005030400,295),(78679206720285,157014534758400,91),(91900450406055,183381519974400,75)]

set_option maxHeartbeats 0 in
private lemma ch2_14 : T2_14.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_15 : List (ℕ × ℕ × ℕ) := [(1946098276995,3862668902400,99),(3620022918285,7129733529600,133),(2354466543915,4666734673920,129),(1333545876615,2660511744000,91),(2830896188655,5604811407360,159),(2810991446085,5566272307200,165),(3341356522305,6621718118400,225),(3925014941535,7725337804800,141),(194537966499615,383813307187200,111),(185056888151595,365311911444480,109),(5122509938085,10042939146240,109),(3833838378795,7567677849600,193),(265027722913155,521750001991680,109),(4591502773395,9032601600000,151),(409274181875595,804626121277440,105),(252882619503105,499624398028800,99),(4380897755235,8618744217600,165),(429709931610285,844505550028800,109),(96193128080535,191260503244800,81),(258775707480765,512458903756800,109),(244089217906455,482401142784000,111),(4362277189605,8602321305600,195),(191292851372235,380027497512960,105),(137115994627515,272082105630720,169),(433252975787745,852417707581440,115),(162261463289655,322674090393600,99),(356140076806155,704323514695680,133),(178020882697335,354468848025600,111)]

set_option maxHeartbeats 0 in
private lemma ch2_15 : T2_15.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_16 : List (ℕ × ℕ × ℕ) := [(1534835820255,3054661632000,91),(2239848960315,4434916147200,99),(2428622970495,4812570132480,133),(2392023927705,4729798656000,91),(2557682752965,5058256896000,111),(2709857720355,5358102773760,129),(2939083304145,5817652346880,165),(3258201273735,6435153838080,159),(3694179344865,7291772928000,181),(4266280171635,8407217111040,159),(4368372238365,8608233553920,169),(3845712223785,7602713395200,225),(167349688578465,330828978585600,129),(109523200970265,217331328614400,105),(155340707924055,307891279872000,111),(381104792772285,749436597043200,109),(220167244032195,436327867514880,105),(136577598653715,270619298611200,141),(288286409814495,570041246269440,109),(297836191628805,588378741350400,109),(401191888467765,789885134438400,115),(319321756011945,630166840934400,111),(204891959330895,406982751436800,111),(157812748533555,313124495523840,169),(169655428274235,337246468669440,99),(6297848090715,12332512051200,133),(496320505740615,974304582451200,111),(5915163362595,11588006707200,141)]

set_option maxHeartbeats 0 in
private lemma ch2_16 : T2_16.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_17 : List (ℕ × ℕ × ℕ) := [(2409034480455,4763958312960,99),(2569556597955,5091102720000,151),(3393356104965,6684125184000,111),(3592403530665,7081559654400,133),(4097085068085,8064306708480,133),(1243643907405,2483144294400,85),(4004624328405,7882997760000,151),(3862080688065,7618552381440,183),(4068191086935,8028833218560,195),(116199311045385,230392105574400,99),(212890129565745,421004633702400,91),(108869871160335,216331136778240,109),(4870801674435,9564703948800,141),(241330154167455,478294976839680,109),(175963621656045,347916106137600,141),(314348454975855,620419295232000,111),(4410424241445,8688815308800,193),(252004874981205,496904763801600,141),(364555278710565,720865657036800,129),(136600388002695,271898825932800,91)]

set_option maxHeartbeats 0 in
private lemma ch2_17 : T2_17.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_18 : List (ℕ × ℕ × ℕ) := [(2061338782245,4083392839680,85),(2066475490005,4099158835200,105),(2576935823655,5104241049600,141),(3073912299435,6069908275200,133),(196503705975405,387677946839040,109),(4508980029885,8851949568000,111),(281421190309845,553693879664640,109),(296467249427355,584143929262080,109),(3983109572955,7858910822400,195),(99428276461515,197478947635200,91),(4074286135695,8064306708480,265),(4788930602805,9430036070400,175),(235553600455395,466254500659200,103),(236283012957315,468172331827200,109),(124679047632735,247632331161600,159),(186693878330745,369469535846400,133),(342241094365185,673607413923840,129),(4210408891335,8336270131200,283),(353467369174665,698202038476800,115),(386262679868385,761674951065600,115),(460052128929255,904606546821120,115),(4399824989985,8671297536000,199),(5576773155495,10937659392000,151),(232341873928455,458089539747840,159),(6682449500835,13079937024000,141),(74653934935035,149106902630400,81),(106915028021715,212959184486400,81),(5233255824045,10287312076800,175)]

set_option maxHeartbeats 0 in
private lemma ch2_18 : T2_18.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_19 : List (ℕ × ℕ × ℕ) := [(2685122939145,5311169740800,111),(2934253265505,5794003353600,109),(3161552583885,6266983219200,213),(3494796499815,6881273118720,105),(3263644650615,6456175165440,183),(3729800879835,7357464576000,169),(3910227739905,7715484057600,175),(4051487203305,7982849064960,169),(171034940976915,337908421509120,133),(308840610496785,608117804236800,105),(126253764813705,250306309693440,99),(132722164060485,262983191961600,111),(4338500749395,8534074982400,159),(320507357996685,631699646054400,103),(4994715165735,9803383603200,133),(122337025146705,242930451456000,151),(348913993997955,686983547289600,111),(293166588855615,578642691686400,105),(209876156704155,414185840640000,151),(288610971160965,571256213299200,115),(255271169444685,502545486643200,141),(4129821996645,8145764352000,201),(318149609134845,630483146219520,133),(491478823257465,964942975180800,111),(592890918297735,1161195131289600,111),(347960492620005,689327753748480,139),(5809525434165,11386552320000,151)]

set_option maxHeartbeats 0 in
private lemma ch2_19 : T2_19.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_20 : List (ℕ × ℕ × ℕ) := [(1639477074045,3258305740800,81),(2044634898615,4055802347520,99),(2146726965345,4256818790400,109),(3803315217945,7486220206080,133),(4224525254265,8315467776000,151),(4511538800355,8868372480000,151),(230994120646515,455679094210560,133),(224580298919685,444101415690240,99),(101063666211195,200823528407040,85),(265686802769085,524605617930240,99),(4682976421845,9196830720000,141),(124180777396605,246872826224640,99),(451467396501945,886730827530240,109),(206569075247715,407496241152000,151),(154263906393045,305413208432640,159),(132620388246285,263305263513600,169),(5753979989805,11312101785600,165),(4602715363095,9049681428480,165),(344463352976445,681603401318400,133),(477918231023595,939399106314240,115),(516810171739965,1013351515545600,111),(332142317325615,655757022412800,141)]

set_option maxHeartbeats 0 in
private lemma ch2_20 : T2_20.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_21 : List (ℕ × ℕ × ℕ) := [(2186852703015,4335648768000,111),(2276103000345,4506447052800,99),(2389752659535,4729798656000,109),(2595863058405,5131831541760,109),(2846277561705,5617365811200,105),(3684203015055,7272065433600,165),(3480018881595,6881857044480,195),(4084224131865,8043942297600,159),(207950523799215,410043982233600,111),(3888387148515,7697747312640,253),(297814657706535,585637757337600,111),(157659586474935,312369698488320,109),(138238978611315,274303140249600,99),(5756222507745,11272686796800,111),(102825231136935,204331681382400,81),(139296498321405,275843609395200,133),(212666663611365,421558085836800,99),(275984291815005,545409834393600,105),(441679716117795,868016809820160,109),(400276567395255,787708551168000,111),(189117426885645,375635682385920,103),(4194663348705,8277147648000,201),(4705123682355,9270405365760,193),(206439047540835,409967123005440,109),(147634017104355,293093798215680,169),(5555890905105,10925834895360,169),(459906039427215,903151768780800,111),(486851282070765,956795386060800,115),(59936931783285,119845689384960,75)]

set_option maxHeartbeats 0 in
private lemma ch2_21 : T2_21.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_22 : List (ℕ × ℕ × ℕ) := [(1947027867765,3862668902400,99),(4002353060235,7868399616000,111),(2220557555985,4398712750080,109),(2742575482095,5419560960000,111),(3121407679395,6177204633600,183),(3520144619265,6952804024320,169),(3943923009465,7765628682240,133),(3588205997085,7094697984000,201),(165812500031055,327668772372480,129),(4842204778995,9506311372800,129),(4030604952915,7981535232000,271),(346120573734105,681709201367040,103),(104799969434715,208318872453120,105),(377822407763415,744014408417280,109),(88256560005165,175536842342400,85),(204050152596495,403439343943680,133),(393413599991955,774130087526400,111),(430193711730495,846305501184000,115),(344151930485085,680520912445440,129),(532199096517045,1043897766912000,111),(303724756236945,597042922291200,141),(6342765533385,12415721472000,141)]

set_option maxHeartbeats 0 in
private lemma ch2_22 : T2_22.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_23 : List (ℕ × ℕ × ℕ) := [(1688582466885,3360127795200,111),(184521990122445,364483539763200,133),(1845252053565,3665593958400,109),(2197758623595,4353458503680,105),(2739039203805,5407736463360,99),(2981748645465,5912248320000,201),(2875804047915,5675758387200,109),(3322055534565,6558654136320,129),(3424147601295,6759670579200,141),(3858199407015,7587385344000,111),(234327508563405,461836919808000,111),(135724550579385,268798545100800,105),(4042478797905,7970586624000,183),(393935934170595,773596014428160,109),(4838026412235,9514340352000,159),(107558055665895,213778797281280,133),(171876057705795,340734695178240,129),(264261673034805,520566895411200,133),(5107703569635,10020166041600,133),(169251200040435,334705880678400,141),(120013287806955,238571044208640,129),(313965099409035,620012007014400,109),(309074311533045,610474127155200,111),(326921160556695,645108406272000,111),(4391132837115,8648086487040,183),(378674775415635,746007201054720,129),(339375108520815,670052838850560,133),(4156128457095,8213645721600,243),(6369407413185,12477033676800,141),(611302143919695,1197992453898240,115),(445704959152815,878091499929600,129)]

set_option maxHeartbeats 0 in
private lemma ch2_23 : T2_23.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_24 : List (ℕ × ℕ × ℕ) := [(2171107160385,4304116776960,105),(2459404883415,4861181952000,91),(2879972831265,5702035046400,169),(3021874383135,5979253800960,165),(3531050539845,6952804024320,109),(3349981591305,6613908111360,159),(3702488161335,7331187916800,241),(3940702983705,7804167782400,265),(166649131724055,329278217748480,105),(3804580228065,7520379863040,213),(4973823331935,9755209728000,111),(4485836094735,8824578048000,151),(5063715717735,9964109168640,159),(4133329524705,8145764352000,181),(226564975213635,446492336209920,133),(238172650574295,469105153228800,133),(227830531588005,451214032896000,103),(247480365035415,489567225692160,103),(226369138230285,448448086056960,105),(238471863801315,471291298283520,105),(131862062596395,261987489054720,105),(4488404448615,8828957491200,169),(328316735054535,647671475404800,111),(174434454422805,346614426132480,99),(206881111077315,408367020441600,159),(342171720060195,675604440023040,129),(324473193473115,637694446878720,133),(232087578144105,458453799936000,151),(6271484129805,12274703400960,133),(548777811229035,1075393445068800,111),(452339333477385,888221152051200,129),(78433881007695,156562247761920,85),(112328447162055,223607143710720,85),(4963549916415,9763968614400,183)]

set_option maxHeartbeats 0 in
private lemma ch2_24 : T2_24.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_25 : List (ℕ × ℕ × ℕ) := [(1496588430945,2979773153280,85),(568790098826055,1115045215764480,111),(2891846676255,5734880870400,195),(3096030809715,6125089259520,169),(3092178278895,6109323264000,151),(3209680468905,6335594496000,141),(3361855436295,6621718118400,109),(4260779294295,8369115955200,105),(4048890099195,7981535232000,151),(220443619993185,434791668326400,99),(4323061875885,8497871585280,133),(156982806060735,310324060569600,111),(161811953443605,319844422656000,111),(194471783470155,384024396349440,99),(204182087401965,403057675468800,109),(153925822855065,304426592870400,99),(4525319743935,8915670466560,175),(114874644198135,227961843056640,99),(357422279563695,703754625024000,105),(164383517765955,326278591119360,91),(215243345474655,426267191623680,109),(378283733953995,744503154278400,111),(334010449770555,660118290923520,115),(6316104486765,12360540487680,129),(163482667642545,324307513221120,175),(6089447256855,11923034112000,133),(6499099700715,12766514872320,165),(387881030315085,766803826483200,133),(5289405023235,10379280384000,159),(171547940914215,341639269171200,109),(77623239522615,154639599206400,81)]

set_option maxHeartbeats 0 in
private lemma ch2_25 : T2_25.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_26 : List (ℕ × ℕ × ℕ) := [(1502683479705,2993568399360,99),(1604775546435,3192614092800,91),(2790070862055,5518098432000,141),(2795207569815,5525543485440,133),(3433443508995,6759670579200,99),(3382718519865,6679526768640,165),(3604881130485,7094697984000,109),(4225138592505,8324445634560,133),(3646616881035,7201118453760,175),(4429322725965,8726478520320,165),(208529984684865,411454710374400,99),(4305399651255,8476412313600,159),(172620544911645,341167384166400,133),(397738046670585,782104323686400,105),(293734482565395,578881371340800,111),(4020954459045,7946061742080,225),(195263794806195,387208908472320,99),(255677898948495,505869703004160,109),(290929840128435,574732943769600,105),(4910246989995,9652730757120,159),(237607603137285,468098246246400,141),(269154051756855,533172465745920,115),(331801339597815,654491801272320,109),(112272575881755,223309560545280,129),(214228519856115,425362617630720,111),(458345419442355,900613443502080,111),(481231378778565,945250261401600,111),(5027749180005,9883527413760,169),(5525367744255,10839121920000,151),(5735330673945,11240570880000,141),(74275706492565,148226890014720,75)]

set_option maxHeartbeats 0 in
private lemma ch2_26 : T2_26.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_27 : List (ℕ × ℕ × ℕ) := [(1362382357305,2715254784000,81),(3281584794135,6471357235200,111),(3749025200295,7390310400000,151),(3824791639755,7541401190400,165),(158842926774915,314029069516800,109),(233233370643705,459470159216640,129),(290849895322215,573034084761600,99),(220781991033465,437171348275200,99),(169782188038305,336199453286400,111),(371342748009885,730966733291520,109),(264371450996355,523003325644800,109),(334023281956545,656229783306240,129),(240401004234315,473552477798400,141),(351881688572655,692318730977280,129),(252717545265855,497535768576000,141),(323748582259605,640769472921600,129),(5977714279665,11706251673600,133),(4456606694235,8779323801600,195),(186567664821045,368627368919040,169),(5471106476835,10729635840000,151),(344288350326435,676342595174400,141),(458461311619485,902725867929600,129)]

set_option maxHeartbeats 0 in
private lemma ch2_27 : T2_27.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_28 : List (ℕ × ℕ × ℕ) := [(2397103135005,4751695872000,141),(1378750821585,2749195468800,91),(2297579422155,4552431206400,111),(2510752794195,4966288588800,109),(2990392881285,5898234101760,105),(3318500089455,6562595635200,181),(3454622845095,6842442055680,225),(3735857594955,7357464576000,141),(3760899045285,7449432883200,253),(3950315143935,7784460288000,159),(176356848135165,348275038003200,111),(3963799001805,7819933777920,193),(181621331500695,359019892408320,105),(4747146935205,9333688320000,151),(389550124917735,766310591692800,105),(152490419705265,302293256601600,109),(108031571953995,214548265451520,85),(146349485578185,289635789864960,133),(139543347796185,277102151884800,111),(266935626509595,527815968768000,105),(252363428682945,498481180876800,111),(420543735364635,827093978726400,111),(6636813302415,12982859366400,133),(422746740905205,834964166615040,133),(184055488890465,366284476293120,111)]

set_option maxHeartbeats 0 in
private lemma ch2_28 : T2_28.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_29 : List (ℕ × ℕ × ℕ) := [(1929336892905,3831136911360,109),(2712042737835,5380145971200,183),(3426687204945,6763612078080,133),(3823497879405,7530306600960,129),(4127847814185,8111604695040,109),(3431823912705,6788136960000,201),(3941000069415,7761103257600,141),(250704588328995,493745652449280,109),(4208750961405,8277147648000,141),(192705378922365,380329825075200,141),(438860267312385,862099415654400,105),(95309547261945,189433509027840,99),(123793233879615,246026389340160,133),(177289476846135,351382654402560,133),(197819613585915,391213909278720,129),(158436475189995,313458647040000,151),(289942614730695,572486289408000,111),(5022919141365,9875644416000,165),(299017251077205,592711762452480,129),(294450717878565,578950712524800,141),(4447607872245,8773776506880,213),(390601539995655,769319926087680,133),(6319295762295,12415721472000,169),(91055711148195,181439017943040,105),(4345515805515,8584584560640,243)]

set_option maxHeartbeats 0 in
private lemma ch2_29 : T2_29.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_30 : List (ℕ × ℕ × ℕ) := [(1685659526835,3348814233600,81),(2547984342045,5045118566400,129),(2989099120935,5901299712000,111),(3409024980315,6720255590400,111),(3773089142805,7449432883200,181),(3633113856345,7173527961600,183),(234079307827815,461411566387200,105),(206500965952845,407536094085120,105),(163447007773935,323064955699200,105),(4590467765115,9018149437440,133),(242290977270645,477142088417280,129),(121980292292865,241918690590720,105),(4352895031215,8572760064000,175),(237500997284445,468510205870080,133),(273170938058355,539177996206080,99),(165836218970805,328035185786880,133),(4638624400365,9114716160000,151),(346995059896605,681469390356480,129),(321283911292395,634729125888000,115),(4732369316985,9301061468160,165),(468862809414135,921532656844800,115),(354166546018035,700536829132800,133),(6706791362235,13117308272640,129),(400570279744935,790282349936640,129),(580037217552285,1136688679526400,111),(65913127092465,131652631756800,85)]

set_option maxHeartbeats 0 in
private lemma ch2_30 : T2_30.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_31 : List (ℕ × ℕ × ℕ) := [(1712943495105,3402827366400,85),(3033719477895,5987136798720,109),(3239829876765,6385228185600,109),(3268723857915,6475882659840,213),(3540969369195,7000102010880,193),(3856234807965,7602713395200,169),(226663502251845,446619121090560,129),(148341550681245,293397293629440,109),(152904873437535,302398363238400,105),(207879204061995,410043982233600,133),(357460776121665,703893891317760,105),(155139983401605,307050645749760,133),(175395948364695,346685263626240,159),(262637150872065,517257350184960,133),(5349732589185,10510663680000,151),(332398136872155,655441264558080,109),(5154537694305,10116513792000,141),(297712517722755,585637757337600,133),(284397529120365,561339511603200,129),(432499087256685,850725235261440,111),(5754248325285,11272686796800,133),(4554184974855,8966909952000,183),(537480552101685,1053677063577600,111),(169985068828005,336341128273920,175),(543386481848745,1066344931491840,115),(104035519985835,207126861004800,75)]

set_option maxHeartbeats 0 in
private lemma ch2_31 : T2_31.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_32 : List (ℕ × ℕ × ℕ) := [(3997810523895,7882997760000,181),(2583931712955,5104241049600,91),(2628235817385,5202778521600,133),(2932585752165,5792543539200,129),(3240146129295,6400556236800,159),(3581095106865,7094697984000,241),(183829454582205,362878035886080,109),(4338759501465,8539914240000,151),(4261708885065,8401304862720,175),(156934936927785,310690291507200,91),(249922189153185,492052778680320,133),(239366254706385,473774734540800,103),(230653114168485,456088353177600,105),(4342612032285,8553052569600,181),(218947199271915,433982018764800,105),(147803154707445,292561403904000,141),(142392275170755,282112782336000,151),(156742952475255,310639380480000,151),(344940367209195,680055049175040,111),(314553530366445,622034543370240,115),(224478149352495,443664967680000,151),(217356104043255,428785371463680,159),(357924038161065,702765308805120,133),(4715665433355,9270405365760,169),(5895181952745,11588006707200,169),(5010384041085,9863600947200,183),(6918028885455,13527224156160,133),(1130885505345,2260449607680,75),(69838846414635,139568475340800,81)]

set_option maxHeartbeats 0 in
private lemma ch2_32 : T2_32.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_33 : List (ℕ × ℕ × ℕ) := [(2001873723195,3969965260800,99),(2362085354865,4682500669440,133),(2328054665955,4611553689600,105),(2283108473055,4520899215360,109),(2635615043085,5213289185280,129),(3451067399985,6810910064640,129),(3327786413745,6569164800000,151),(3614799959835,7127543808000,151),(3592968951855,7094697984000,181),(4047567588615,7970586624000,141),(3689282222355,7291772928000,201),(134290077020355,265955483566080,99),(140995406912565,279136950681600,109),(192166647529215,380658356305920,91),(132835746635805,263305263513600,141),(176908699216605,350837194752000,91),(265370511905445,524536313241600,103),(388465292489145,764681475317760,109),(5053720221105,9914183516160,133),(146223291235305,289930088448000,141),(283270012183635,559301756682240,105),(5306060989815,10405557043200,133),(404495673231165,795633701068800,111),(310782218946195,614412669911040,111),(209412501744945,414087303168000,141),(4907324049945,9648205332480,165),(426121854989235,836161980825600,111),(120448575872565,239579082547200,91),(204980807125005,404466140897280,159),(306937393187835,603466908549120,133),(442219012932135,868587013324800,111),(219544657801545,433846803456000,151),(5146180960785,10116513792000,169),(289575963047505,569505530880000,151),(635042033003955,1244069086740480,115),(84103800116685,167745265459200,91),(106257778597095,211605279621120,85)]

set_option maxHeartbeats 0 in
private lemma ch2_33 : T2_33.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_34 : List (ℕ × ℕ × ℕ) := [(1672798590615,3326187110400,99),(1786448249805,3547348992000,91),(2607037314465,5150225203200,99),(3082824870735,6109323264000,201),(3154096690905,6222312898560,129),(3491193137655,6917330534400,235),(3672262086195,7226081280000,111),(4703456169015,9249384038400,133),(4512113804955,8888079974400,165),(218298680333805,430650795294720,105),(4059441433605,8001242726400,175),(152428108373445,301527291985920,105),(4325908148655,8507068416000,151),(338995260482055,667553709588480,105),(152137242296535,300920301158400,129),(229969922452995,454334167203840,91),(4682267249505,9223107379200,181),(317574547034385,626059470643200,103),(4179511977495,8236272844800,183),(238480805122845,472625130700800,111),(284622566753985,562077447782400,109),(346661796813855,683278538342400,109),(260456925097065,515237660467200,111),(324607984134765,640679073914880,109),(4930755487395,9696087244800,165),(5002027307565,9831485030400,159),(338003233795905,666612019814400,111),(299624321767065,592413850828800,115),(262733770811685,517817152512000,151),(212158388295195,418879946833920,165),(81795808319565,162998496460800,105)]

set_option maxHeartbeats 0 in
private lemma ch2_34 : T2_34.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_35 : List (ℕ × ℕ × ℕ) := [(2159175814935,4276526284800,91),(1987738193445,3941498880000,91),(2442336830205,4848043622400,165),(2707519368315,5362628198400,159),(3399048650505,6695292764160,105),(3509487867345,6913680998400,129),(218530148435535,431047791820800,111),(4787886011115,9393905664000,111),(172968192692805,341703318528000,111),(247714995662445,488031464448000,111),(4219637715165,8303424307200,159),(122794757558535,243541274296320,99),(129085940387595,255875538124800,111),(4857873654345,9538427289600,133),(175859517073215,347833334661120,99),(131137413049245,260308082073600,91),(385722280961895,759198375936000,109),(285134627517105,563003700019200,105),(265351881756405,525139034112000,111),(288237841092615,569775852011520,111),(507327416295195,994926942535680,109),(182955878843655,363606556262400,105),(309433181487315,613443061186560,133),(338427328438635,670697273917440,139),(7097478237705,13874076057600,129),(442304401115235,872158449254400,129),(176023249633065,348533498142720,175),(140981271382815,281038723891200,99)]

set_option maxHeartbeats 0 in
private lemma ch2_35 : T2_35.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_36 : List (ℕ × ℕ × ℕ) := [(1431363742485,2851017523200,85),(265184612918265,521874159206400,141),(2230763887635,4414478745600,85),(2686646701335,5321023488000,151),(2788738768065,5518098432000,141),(2958892212615,5864950333440,193),(3173991850065,6262603776000,111),(3630516752235,7145937469440,109),(4191059986545,8240360325120,129),(305576472300555,601685788999680,99),(421982617292265,829105785446400,103),(320834420613165,631506950553600,109),(3911751502095,7729279303680,213),(104166161030955,206882707046400,111),(164215558922295,325354309632000,111),(114664307515455,227802212352000,111),(255703534570245,506132250624000,109),(277757347249335,549153491927040,109),(5903509936035,11561730048000,129),(4310488441965,8496119808000,195),(142042317787785,281799323688960,175),(4614838376745,9074206310400,169),(419582490591405,827660569190400,129),(497864632676865,977953023590400,115),(615915808328715,1206281863987200,111),(160010521532265,317518281400320,183),(142825023632715,284178127749120,91),(86933790673095,173538721382400,73),(5748124526295,11266117632000,151)]

set_option maxHeartbeats 0 in
private lemma ch2_36 : T2_36.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_37 : List (ℕ × ℕ × ℕ) := [(2352434860995,4670676172800,159),(1876005216255,3724716441600,91),(3261632134515,6437781504000,141),(4079652845295,8020950220800,111),(3640464331815,7182286848000,165),(3876110800305,7636654080000,151),(3954445593645,7792781230080,165),(4709541634365,9249384038400,129),(143997793431465,284952303820800,99),(139700295301755,276470526689280,109),(336637818289335,663284628357120,103),(228266126322735,451743726551040,99),(210141895080045,416353665024000,99),(343379747224335,675361599897600,111),(250436157014895,496256387235840,111),(4734583084695,9325586350080,183),(198095031205905,391861628928000,141),(5419049393715,10622339481600,133),(334723110471795,662128455352320,129),(295947387768495,586936262246400,133),(152938233287745,303561433866240,175),(113939063796885,226719942451200,91),(177576452058585,351073684684800,169),(474186652421205,930628942848000,111),(506171005377315,992309568307200,111),(323677904610855,641716527513600,139),(438285559798095,865038788444160,129),(424809406989735,837842446172160,133),(5755503751995,11316043284480,175),(158961665224815,316689581260800,105)]

set_option maxHeartbeats 0 in
private lemma ch2_37 : T2_37.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_38 : List (ℕ × ℕ × ℕ) := [(3782040047745,7439214182400,105),(2325783397785,4604619571200,111),(2591608024365,5123948544000,105),(2629491244095,5202778521600,133),(3515573332695,6937038028800,129),(3841754275455,7567677849600,129),(4026033666345,7946061742080,193),(4575661396665,8987785297920,129),(195674673926535,386481482956800,99),(136630786579215,270601415884800,99),(223932345402765,441349775032320,133),(143630835079155,284306153472000,111),(134084263707195,266198980608000,91),(165301320941655,326930690211840,129),(4716278771595,9263252275200,141),(251293019286405,497463471267840,103),(118286961079785,235116977356800,85),(5405239699905,10598252544000,133),(4088316247935,8064306708480,199),(502903733406015,986957888716800,109),(345965111657085,682680744345600,111),(198750277697835,392648176926720,159),(85053103961055,169267669401600,91),(4106936813565,8101969920000,201),(344298892077435,681603401318400,133),(646911977546085,1267107403161600,115),(93624985035555,186383628288000,91),(249863730352185,496596341514240,129),(79642224424365,158714561617920,99),(5501552970405,10794451599360,159)]

set_option maxHeartbeats 0 in
private lemma ch2_38 : T2_38.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_39 : List (ℕ × ℕ × ℕ) := [(1649980491405,3281297817600,91),(2300416111515,4554620928000,105),(2498821448745,4941763706880,105),(2772993225435,5498390937600,181),(2868664407465,5671378944000,141),(3011208047805,5959546306560,169),(3478006365495,6865069178880,165),(4278690687585,8408530944000,129),(200176672442235,394857168076800,111),(286681399474515,563947470028800,111),(192436295936385,379936405094400,141),(5223202826955,10275487580160,159),(302008693341885,594961409433600,111),(151765770158115,300800450396160,105),(129283684469535,256734127964160,85),(194535925233285,383986842624000,151),(200764183392285,397964711485440,99),(5257233515865,10342493061120,165),(446397695944665,877295901081600,109),(119018616099645,236621316096000,81),(4134220781835,8166785679360,225),(138793656798705,275647738798080,159),(220263126049245,437178245898240,111),(303468160434195,599549277634560,129),(393482543043495,775780042752000,115),(393820281578715,775693986693120,129),(352948782109335,696717078773760,133),(5681011906065,11140208640000,151),(5828050165695,11440273489920,159),(4378856488905,8634510213120,213),(152848331318535,304569472204800,103),(75496575426105,150460150579200,81),(83105323795605,165674336256000,81),(214787395577085,423874628812800,165)]

set_option maxHeartbeats 0 in
private lemma ch2_39 : T2_39.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_40 : List (ℕ × ℕ × ℕ) := [(1630392001365,3240787968000,81),(1771009376295,3516254945280,85),(5531079456615,10861019136000,151),(2676996207465,5297374494720,129),(2937042037815,5794003353600,99),(3119395163295,6172387246080,175),(3297253669485,6503473152000,111),(3927142458555,7723877990400,111),(4115916468735,8093211033600,133),(4957052364435,9755209728000,151),(205479997368495,405265498767360,129),(192193902747255,379284962918400,133),(134477854355895,266230877552640,105),(109370268913485,217106517196800,85),(141872787264885,280956061900800,111),(249979938781845,492626047795200,133),(162587203395555,322446140375040,129),(131721368554185,261690891264000,151),(392078611812135,771954380144640,111),(316378949553015,624229775769600,109),(166943131576035,330176441548800,159),(230240212948635,457004970639360,115),(294038123327835,580050828656640,129),(263522226702615,520993234206720,133),(107562147781965,214031089704960,75),(421901052889755,833000314798080,129),(492602698498395,967609289687040,115),(517199181518685,1015566601420800,115),(278767975334295,548552632320000,151),(4708564126545,9265806950400,183)]

set_option maxHeartbeats 0 in
private lemma ch2_40 : T2_40.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_41 : List (ℕ × ℕ × ℕ) := [(2989367456415,5912248320000,151),(1798293344565,3572968734720,99),(2908464309195,5738822369280,105),(3195477855285,6306398208000,129),(3227582278785,6385228185600,181),(3635950545705,7173527961600,141),(4048171343445,7972338401280,165),(4663292097705,9155955916800,129),(4622840524095,9104862412800,169),(115903193259795,229869674496000,111),(150477731103885,298142858280960,85),(105071802859365,208749663682560,85),(233676344604135,462152568176640,99),(418303105356405,820959035719680,109),(397073734272795,781167633776640,109),(131353126024935,260937079603200,141),(434104902603105,852794522173440,109),(158917984042035,315753475276800,91),(188116315126815,372678572851200,141),(333385621021965,657971925811200,109),(4452687079545,8779688755200,199),(195262759797915,385554135859200,165),(348463142474505,686983547289600,133),(378466652500665,747564385075200,129),(5051755622055,9932577177600,169),(426578341557765,840222454579200,129),(284262642624615,559150884864000,151),(458380983476865,900805920030720,129)]

set_option maxHeartbeats 0 in
private lemma ch2_41 : T2_41.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_42 : List (ℕ × ℕ × ℕ) := [(2587094238255,5131831541760,169),(2980052381895,5885971660800,129),(3472534238385,6858208051200,175),(3700475645235,7291772928000,151),(3841093020165,7561838592000,141),(130390309572465,258451964559360,105),(186737425345785,369129253109760,105),(178491725214045,352640977920000,151),(233802510196785,460575968624640,133),(196721258965815,389429286174720,91),(4075455311715,8037154160640,193),(4458782128305,8787571752960,183),(4152505928115,8194376171520,199),(180993301893165,358273489305600,129),(204661324985835,406092629606400,103),(256305142716405,507783300710400,115),(5518228103805,10839121920000,151),(182098978238505,359850526801920,165),(538708493591805,1055840836976640,109),(293354931612345,578881371340800,133),(526866455939595,1034373390336000,115),(64863254943555,129562907443200,81)]

set_option maxHeartbeats 0 in
private lemma ch2_42 : T2_42.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_43 : List (ℕ × ℕ × ℕ) := [(1666013536335,3310859059200,85),(2082728953365,4138573824000,141),(2055119149155,4072882176000,91),(2525127909195,5009645076480,165),(5368295654355,10532560896000,151),(3424693855665,6744342528000,111),(3443956509765,6810910064640,193),(3446524863645,6805654732800,169),(4124570287965,8129341440000,151),(4507255016085,8868372480000,151),(207998575016955,410521706496000,111),(333044020372515,655757022412800,99),(285384361598295,562508968919040,105),(141880798995645,280858947747840,129),(193936195435485,383121902592000,151),(219266585576985,434161028505600,111),(239610516660465,473630212915200,109),(296165027009595,584322172600320,103),(274346860798995,542643668582400,111),(323291338601685,637726635786240,109),(371822953518165,733464767692800,115),(6434162514555,12589439385600,129),(165327943654635,327250827509760,175),(262723775315055,517206767616000,151),(181990139451135,360341681356800,175),(5037620092305,9906300518400,175),(457297770644565,901230397562880,129),(145760297531385,290406681354240,99)]

set_option maxHeartbeats 0 in
private lemma ch2_43 : T2_43.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_44 : List (ℕ × ℕ × ℕ) := [(2020762624305,4010475110400,111),(2208252457545,4375063756800,109),(2549201435115,5045118566400,129),(3496281928365,6897623040000,151),(3552143625255,7023751004160,199),(374568840068415,736982920396800,103),(148134414857505,293093798215680,109),(5240194212885,10277093376000,129),(128717017436235,255155338690560,133),(185866101708585,368379054489600,91),(5322381537045,10453730918400,141),(256669839383955,507615787008000,103),(4746428179455,9336972902400,165),(141429084965295,280429251379200,141),(273982470800565,541259764531200,105),(369875815441185,728630409830400,111),(155771415119685,308443308687360,165),(4734870586995,9313323909120,169),(5574722305755,10925834895360,133),(212346472299855,419851745280000,151),(171470478211185,339632389324800,165),(338580423413385,665045164523520,133),(372438390524955,735698283724800,129),(4656535793655,9163984896000,181),(299312860942065,594467700203520,141),(226112849096655,445738196090880,159),(233068593492165,459412897996800,159),(453168173858055,890395691581440,129),(5056556910465,9932577177600,169)]

set_option maxHeartbeats 0 in
private lemma ch2_44 : T2_44.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_45 : List (ℕ × ℕ × ℕ) := [(396268536164595,782581682995200,133),(2537318006715,5021469573120,105),(2657388550605,5250076508160,109),(3149870407095,6227568230400,159),(3626300051835,7153820467200,133),(4046225911215,7964747366400,129),(3962754410115,7804167782400,133),(3735455091735,7372792627200,183),(4207390117185,8277147648000,151),(5259773119515,10346434560000,151),(4367270146215,8583708672000,141),(4719776716245,9268653588480,133),(128178621462435,253901504102400,109),(125416356864495,248638654218240,105),(203930934976095,402271930368000,141),(223669376632365,442054865387520,91),(329707719098985,649511717437440,105),(170507661758715,337147274280960,133),(308873874512895,609138944409600,103),(289224041065485,571161763307520,103),(4265820167955,8408530944000,193),(131275414153245,260875000995840,99),(212846975470515,422252775014400,105),(265245889241805,522482171904000,141),(279615187111935,552568581734400,141),(206345829711765,407558867189760,165),(4633736861265,9123256074240,193),(91663692262005,182655955722240,99),(96359927331585,191906653593600,111)]

set_option maxHeartbeats 0 in
private lemma ch2_45 : T2_45.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_46 : List (ℕ × ℕ × ℕ) := [(2378396318685,4706441625600,105),(2951781322395,5853125836800,199),(2965907268735,5860424908800,141),(3106524643665,6125089259520,109),(3586164730755,7063165992960,129),(4483162323345,8828957491200,141),(4201927573485,8277147648000,169),(385432967397405,757763670343680,105),(361077909641835,710662101811200,103),(188674587092955,372828349808640,109),(183162257578005,361844195328000,141),(123053145458955,244508693299200,81),(330276283647465,650973028147200,105),(129443852000865,257036090572800,165),(176456927685795,348921188352000,151),(406820934333105,801639377510400,115),(236442758818605,465959070720000,151),(4887678059445,9600834355200,159),(353020341431805,694657645608960,133),(411067707473685,809811600998400,129),(158029630685265,314721787944960,103)]

set_option maxHeartbeats 0 in
private lemma ch2_46 : T2_46.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_47 : List (ℕ × ℕ × ℕ) := [(1902925014945,3783838924800,129),(2925771947655,5780865024000,133),(1961997154185,3888945561600,81),(1258910279535,2511610675200,75),(3178112716365,6272238551040,133),(3774612904995,7449432883200,169),(3967881534465,7804167782400,111),(187265519153835,369597999513600,111),(255120144486495,502425927843840,105),(178138873641255,351781840650240,105),(268760029854705,530056528404480,99),(94636552294695,188075188224000,91),(254593631941095,501164867174400,133),(244292606616885,483778076221440,109),(128905456027065,255886742200320,159),(4118130236445,8120874516480,195),(193022484375855,381785187041280,133),(350163363992835,691149492633600,115),(4744166494695,9334783180800,175),(399356330033415,787064116101120,115),(5055579402645,9924913152000,151),(369264211798395,728830440898560,129),(221144675184915,436275752140800,159),(364614207098655,715779481190400,133),(4548971599815,8960340787200,199),(7047337836585,13777728307200,133),(4353134616465,8614145802240,283),(84450460806615,168257550827520,85)]

set_option maxHeartbeats 0 in
private lemma ch2_47 : T2_47.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_48 : List (ℕ × ℕ × ℕ) := [(2861879353185,5675758387200,193),(2929940731005,5794003353600,141),(2920309403955,5765390991360,105),(3118714741185,6148738252800,105),(3270247620105,6464058163200,165),(3625322544015,7150170931200,159),(244974820824555,484808741683200,105),(4173666097395,8213645721600,133),(4623128026395,9081213419520,129),(218190100298505,430077672161280,129),(337079201403705,663082298081280,109),(161355639376455,319438776729600,91),(112667354873295,223660353945600,91),(151090571006565,299523149291520,99),(110904822023145,220337268940800,111),(224895430190715,443259139276800,141),(268650548978865,531438863155200,109),(465485979899715,913708416614400,109),(188771532868515,374718298521600,99),(146403325175565,289949248512000,151),(177949773795135,352675466035200,141),(496883463994245,974267576156160,109),(416330897078865,819216893214720,111),(296636617032285,583173663621120,133),(137385192614415,272709022924800,175),(4291168287405,8491959336960,279),(6053701137555,11879239680000,151),(405825687621195,800961841152000,129),(290761507531785,577544874762240,139),(4528741021305,8920925798400,195),(523072968508605,1026850674769920,115),(321821253091095,634430593843200,141),(4848501079365,9527916625920,169),(424825727536965,832907032657920,133),(265851043249665,528242636021760,133)]

set_option maxHeartbeats 0 in
private lemma ch2_48 : T2_48.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_49 : List (ℕ × ℕ × ℕ) := [(1585723727355,3153199104000,81),(2153329934835,4276526284800,141),(1722488571465,3421221027840,85),(2255422001565,4469659729920,109),(3548588180145,7006014259200,159),(3328351834935,6584492851200,195),(3819549514485,7515124531200,111),(3563356214955,7032509890560,169),(4086016229535,8047226880000,151),(173120942664795,341942764584960,109),(4660043321715,9163984896000,151),(316993706137695,624530497536000,99),(197615333618355,390425171558400,111),(137985861586395,273362654822400,111),(135043170128385,267484712140800,129),(217217010430515,429775563571200,99),(136982919396255,272063930941440,109),(239789630593365,475034371891200,105),(281892013659735,556497307238400,103),(247732907055735,489417886679040,109),(307711033126905,607358700748800,109),(4920089152065,9656672256000,141),(5386245381285,10594748989440,169),(197441969731455,392252494233600,109),(384427121434035,757913593282560,115),(570089570888415,1116754731417600,111),(298821318259755,587792443392000,141),(6515036911545,12746807377920,133),(6169593314685,12109160448000,159)]

set_option maxHeartbeats 0 in
private lemma ch2_49 : T2_49.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_50 : List (ℕ × ℕ × ℕ) := [(2013028812435,3991424532480,99),(2635854628335,5214603018240,109),(2835544142505,5600212992000,111),(3075043141815,6076477440000,151),(3350499095445,6621718118400,169),(201531747449415,397618407014400,129),(254617695883605,501582885027840,129),(130286894995155,258201679380480,109),(4903069015905,9625140264960,133),(155176170357765,307607710924800,105),(342511902364965,674492937338880,109),(98432243909985,195598195752960,105),(288622059166335,567891158630400,129),(150402884671785,297746080727040,129),(108352510771485,215376637132800,105),(163472595478635,324524405145600,91),(206280633773535,407074719744000,151),(5578546086345,10931090227200,129),(4167235629285,8247586406400,271),(5660091322035,11099260846080,133),(360564861787485,710896620994560,115),(4201266318195,8300796641280,235),(5749983707835,11266117632000,141),(412685751251265,810433919877120,133),(4885090538745,9601491271680,175)]

set_option maxHeartbeats 0 in
private lemma ch2_50 : T2_50.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_51 : List (ℕ × ℕ × ℕ) := [(2029397276715,4032153354240,133),(1836770735715,3645886464000,91),(2680474985295,5293287014400,99),(3086916986805,6109323264000,181),(3352099524915,6621718118400,169),(3899158901355,7680667484160,159),(119537366082945,236974737162240,109),(123214606750635,244244831846400,91),(277565611965465,547306023813120,105),(5420908575255,10622339481600,111),(195790508603205,386573451264000,141),(4636918553385,9104862412800,133),(114126486546255,226735088025600,141),(188622875012595,372767256576000,151),(288050916680565,568529681448960,103),(263478833022135,520778422517760,105),(356426917850865,702258497740800,109),(245198574281235,485753606553600,111),(188075173547685,371448496742400,159),(281622969007395,554204303769600,133),(337823046521085,666165864038400,129),(280399790472045,552116404224000,141),(5419624398315,10627448832000,141),(5221219061085,10247897088000,151),(4309453433685,8513637580800,241),(5814508807365,11417208422400,159),(270134722102155,532397961216000,151),(582667432343835,1142512426598400,115),(392905248008505,774130087526400,133),(5852392027095,11491658956800,165)]

set_option maxHeartbeats 0 in
private lemma ch2_51 : T2_51.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_52 : List (ℕ × ℕ × ℕ) := [(1967430947655,3909966888960,129),(2682075414765,5321023488000,181),(2416892876655,4782351974400,105),(3024950657745,5973560524800,133),(3363973369905,6643615334400,165),(3597051484515,7081559654400,111),(4495333254045,8828957491200,129),(273023794381215,537410233958400,129),(146789843267685,291097210060800,105),(125044875142665,248452381900800,85),(194181751149915,385127140147200,99),(469000110929205,921160696135680,109),(214591175257335,423169173504000,151),(386629791555255,761674951065600,115),(221192486817405,436151485440000,151),(4121637764505,8145764352000,241),(362033308534965,714187809054720,115),(164089632914895,324743158333440,169),(380908141199085,750671600025600,129),(5636966553705,11071232409600,159),(4996162260645,9837981204480,193),(4235287423695,8355977625600,213),(4904985697905,9645942620160,175),(79319186840085,157983158108160,85),(87313188291585,173958053068800,85),(80380559080995,160245286502400,81)]

set_option maxHeartbeats 0 in
private lemma ch2_52 : T2_52.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_53 : List (ℕ × ℕ × ℕ) := [(1633219107315,3251736576000,111),(2125700963805,4213024358400,105),(2884649535345,5702035046400,141),(3021414379455,5959546306560,109),(3267976351935,6437781504000,99),(3470876308455,6858208051200,175),(3777152508645,7449432883200,141),(4015367331015,7918471249920,165),(3953726837895,7777891123200,129),(193864875698265,382707716751360,133),(4451345402145,8758959390720,159),(142596679722645,282238472355840,105),(4247161268685,8369115955200,183),(321227618342055,633379162521600,105),(412494073467855,811498708500480,109),(300791868607365,593890708561920,105),(104031562037505,206882707046400,133),(277642010909985,546595240181760,133),(256182772154115,507783300710400,115),(5366321471895,10521174343680,133),(298940727548355,590781413376000,111),(316927551858465,626338660147200,111),(4753769071515,9341352345600,159),(436256483565615,857727089049600,111),(325923211323165,640413862133760,133),(366259209008565,721942452633600,129),(198474428824395,392084031651840,165),(217660032307995,429229374013440,159),(158242449471135,314029069516800,181),(69762658305135,139175639285760,75),(76793527051635,153248761036800,75)]

set_option maxHeartbeats 0 in
private lemma ch2_53 : T2_53.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_54 : List (ℕ × ℕ × ℕ) := [(2592173445555,5143656038400,175),(2293602307005,4537103155200,85),(2440640566635,4828336128000,99),(2762326890105,5468829696000,151),(2783515809615,5498390937600,109),(4309118014335,8469259223040,129),(4638509399445,9104862412800,111),(4428546469755,8711442432000,141),(281719588947015,554204303769600,111),(107100419088165,212629448908800,111),(139301797947135,276169148006400,81),(133289281514055,264404722728960,133),(350102011002015,689679532523520,105),(139395542863755,276846939832320,105),(307114187935515,606130850856960,105),(473608370294985,930018010521600,109),(325811804181915,643295316787200,111),(371583722854335,732568952586240,111),(380803471195065,748452682137600,129),(146848263735045,292071964631040,91),(493152259144845,967662609408000,111),(4497892024515,8868372480000,201),(314751830286165,618517522022400,141),(5181074156595,10171694776320,159),(97333611370995,193838973419520,105),(191326374140415,380837475532800,115)]

set_option maxHeartbeats 0 in
private lemma ch2_54 : T2_54.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_55 : List (ℕ × ℕ × ℕ) := [(79847932320015,159719388364800,75),(1543317138105,3074369126400,105),(1899034150485,3767416012800,91),(2870514005595,5675758387200,129),(3164590524855,6238516838400,111),(3465730017285,6842442055680,169),(4538017762185,8939319459840,169),(4413452599005,8671297536000,133),(4990690133535,9809952768000,141),(192201214889085,379732578508800,111),(113776529163285,225690225868800,109),(108365649626595,215032631869440,99),(117276553413255,232614125568000,91),(274168944792345,541456839475200,103),(5422815673845,10665695969280,165),(253510390358565,501945393438720,111),(299481998545155,592174733230080,109),(159743642730585,316484440842240,159),(144097872982095,286115374448640,165),(349274675216715,688371392839680,129),(175919777555295,349690875494400,103),(339978518348055,672807946567680,129),(313026212731335,618285192560640,133),(383197493263755,756200209121280,129),(528212532124785,1036724238950400,115),(406224069974895,799934423777280,133),(6011610800835,11797782036480,159)]

set_option maxHeartbeats 0 in
private lemma ch2_55 : T2_55.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_56 : List (ℕ × ℕ × ℕ) := [(2502271476345,4966288588800,169),(2910639743265,5760500613120,159),(3090424514865,6098009702400,111),(3638768068245,7195425177600,213),(3236178597555,6376469299200,105),(3300387444555,6503473152000,111),(3591253521465,7094697984000,181),(3897529721655,7685922816000,151),(3756270258255,7412645560320,183),(4035578742705,7939930521600,141),(219646960703295,432962265415680,129),(151114289946315,298830576844800,111),(3941833826085,7777891123200,193),(230900203228515,454889845555200,129),(196549112171985,388129613414400,105),(167432968411365,331269842534400,85),(116910879237885,231944070758400,85),(207196865269995,410479517859840,105),(260006073573615,513502853529600,99),(215023923719295,426397261086720,103),(314565615046455,618370372730880,129),(140802991206585,279575442432000,151),(4504303325805,8858153779200,165),(4500450794985,8858518732800,175),(245100631831035,483296009011200,141),(196681382396805,390583816888320,105),(332174891336205,655886763417600,115),(6079988431185,11902742691840,129),(201649862977665,399298470912000,151),(4918450388955,9684262748160,183),(366172191645765,723888056770560,133),(525828131799735,1030475320934400,111),(553543238518815,1086092059852800,115),(68147470383735,136041052815360,85),(62736590847045,125383458816000,81)]

set_option maxHeartbeats 0 in
private lemma ch2_56 : T2_56.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_57 : List (ℕ × ℕ × ℕ) := [(1453415168895,2897001676800,99),(1657599302355,3299034562560,109),(3733471325865,7392281149440,243),(4203480085905,8288315228160,199),(2703561419985,5347300147200,133),(3271809715935,6464058163200,165),(3787406757345,7449432883200,109),(3615969135855,7127543808000,141),(3631379259135,7173527961600,183),(4346023726245,8562906316800,159),(230027921250315,453439884902400,109),(181360825666665,358225753374720,133),(417876681945045,821209539870720,105),(4749255285405,9341352345600,159),(188861703173205,374718298521600,99),(282036445231845,558010806312960,109),(388228246842795,763315052544000,111),(87448966044465,173969549107200,91),(293674940839065,580597565644800,111),(320922607151985,633379162521600,109),(4862904944595,9564703948800,169),(204348877069605,403555070730240,159),(159594026533665,315966316216320,169),(4754391993165,9366972088320,195),(146968640948055,291516541747200,181),(175678342707165,347916106137600,169),(505597524539505,992512774471680,111),(273636001778835,538441592832000,151),(6025727163765,11802599424000,141)]

set_option maxHeartbeats 0 in
private lemma ch2_57 : T2_57.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_58 : List (ℕ × ℕ × ℕ) := [(1595632973295,3176848097280,105),(1465289013885,2916709171200,75),(3012080138115,5941444608000,111),(3645821458005,7173527961600,105),(3397333220115,6720255590400,199),(3699114801015,7283889930240,133),(4624364286285,9104862412800,141),(4113903952635,8111604695040,169),(4045842574815,7981535232000,181),(221428746624135,436645815091200,105),(188627015045715,372678572851200,91),(4571713031745,8995376332800,159),(131709724711035,260937079603200,91),(103143208680735,204792982732800,99),(124786726827495,247423358730240,129),(5159866070265,10136951193600,141),(292918234785465,577690710220800,99),(5404501777335,10594748989440,129),(98294798643765,195395865477120,85),(122881008248535,244244831846400,141),(284340574914735,561806798192640,109),(328242089874045,644892280750080,129),(150037497998715,297158797393920,159),(165158681467215,327206814105600,159),(323594011439715,640769472921600,129),(464824580858565,914009941278720,115),(486696682500645,955753042083840,111),(265928045949015,523381782528000,151),(236530667438535,467327099289600,159),(424014721882305,835118213529600,133),(203344966955055,401647056814080,169),(5074468303755,9965423001600,165),(82554641890185,165043367976960,75),(70677931460595,141056391168000,91)]

set_option maxHeartbeats 0 in
private lemma ch2_58 : T2_58.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_59 : List (ℕ × ℕ × ℕ) := [(1847005817595,3665593958400,91),(2418464555895,4788921139200,109),(3077889414585,6069908275200,111),(3847753490115,7587385344000,141),(3609538667745,7147908218880,235),(4204754679435,8277147648000,141),(3863805701865,7620231168000,175),(4117430647515,8101969920000,151),(4862895361185,9557696839680,133),(207778262004465,410143614566400,105),(4197049617795,8267950817280,175),(4469937217545,8798301388800,165),(145082175439785,287168849510400,105),(218887034623935,432699206860800,91),(129219379788435,256392458403840,129),(180920343392835,357580442419200,141),(266836917386595,527920418488320,105),(246564900211755,488379301724160,111),(294270789355815,580813362708480,109),(115808720004015,230287984312320,133),(285184595416845,564203667456000,115),(5008007355405,9830390169600,141),(245091307173105,482726316441600,141),(322851431332455,638043926446080,111),(352806142634895,695931844608000,111),(309781078437135,612160979189760,115),(442670276542215,868322057011200,111),(4445537855685,8750127513600,181),(5097899741205,10019290152960,165),(84568547584635,168431779676160,105)]

set_option maxHeartbeats 0 in
private lemma ch2_59 : T2_59.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_60 : List (ℕ × ℕ × ℕ) := [(2137546058565,4235797463040,105),(2798897182665,5533864427520,109),(3019775616345,5954947891200,99),(3207265449585,6343842447360,175),(3309357516315,6538946641920,159),(3913562766585,7707820032000,129),(295623343926165,582895131033600,99),(220574117287155,434895132672000,141),(144808962004095,287494899056640,109),(279741285620715,552737190297600,103),(223624037519655,443365413765120,105),(164614180861245,325659775795200,141),(236725852750005,469699553157120,115),(319040952515535,629443575889920,109),(403123079750505,793397557370880,111),(278150190392055,551773712793600,129),(4481811062535,8828957491200,193),(278676060848985,548606280499200,141),(110592067437795,220057823969280,75),(200993629394505,398019454525440,159),(5019881200395,9853747200000,151),(6167935384755,12120109056000,165),(383276125142805,757337112576000,133),(315893434835595,621130954752000,141),(433493864381505,854359297228800,129),(6194903100495,12139816550400,141),(416332765843815,821710767144960,133),(5121331178655,10055201587200,165),(101113557443655,201294318551040,109),(348380543063715,690349587333120,141),(6105652803165,11955879936000,141)]

set_option maxHeartbeats 0 in
private lemma ch2_60 : T2_60.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_61 : List (ℕ × ℕ × ℕ) := [(1879742746155,3733475328000,111),(2192439831045,4345502515200,99),(2929557394605,5780865024000,111),(3698137293195,7287393484800,129),(3811786952385,7510745088000,141),(4078253667435,8020950220800,133),(4347288736365,8553052569600,141),(3994782166335,7874238873600,175),(121367912393865,240736240926720,129),(108369473407185,215168066150400,91),(105135273783795,208763458928640,109),(133599697747365,265078938009600,129),(284893077668055,562077447782400,99),(253345986960015,500847576514560,103),(4621460513055,9091578101760,165),(166458575199615,329131579392000,151),(191333724615885,378594105753600,129),(292678400366805,578965785108480,111),(401299222659765,787921866547200,111),(484103593839435,950068743782400,109),(294851869837755,583010456371200,115),(364765672893705,719129572761600,111),(4935441774885,9696087244800,165),(377794932126945,744503154278400,133),(197773871969985,390791730954240,169)]

set_option maxHeartbeats 0 in
private lemma ch2_61 : T2_61.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_62 : List (ℕ × ℕ × ℕ) := [(2232565568715,4434186240000,151),(4246155010635,8372035584000,201),(1853733371415,3678732288000,85),(2679459143835,5294746828800,105),(2718626540505,5376204472320,133),(3559762436205,7023751004160,133),(3482711819805,6866966937600,129),(3355578302745,6635513364480,183),(3971983233945,7819933777920,129),(3832007947485,7567677849600,193),(4465107178905,8767645286400,111),(231015108314415,455496033484800,111),(271188015528435,533678218444800,111),(161307415657335,318923097292800,111),(200189082958185,394957895270400,141),(206347353473955,407074719744000,141),(138629492985405,275072279961600,91),(122296688574015,242954209935360,85),(358742557209165,706066423603200,111),(359718531683565,708585150873600,109),(112586384642205,223920930816000,81),(357692742560715,705436769157120,111),(4955020681515,9755209728000,181),(4240376214405,8395392614400,285),(212814468543795,419825614602240,165),(183956444348115,363612030566400,175),(4852928614785,9560105533440,199),(118685583018735,236815106457600,91),(94591855270455,188417441710080,109),(86560612687695,172402255872000,111),(72240755629755,144220757852160,73)]

set_option maxHeartbeats 0 in
private lemma ch2_62 : T2_62.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_63 : List (ℕ × ℕ × ℕ) := [(2851213017855,5636343398400,111),(3115753467495,6148738252800,109),(3714179921535,7317611642880,133),(1285801327995,2565915770880,85),(3684001763445,7265496268800,159),(3570352104255,7048713830400,175),(3966520690245,7804167782400,133),(3872133685155,7646507827200,195),(181614421862085,358596692213760,133),(178432873493235,352675466035200,91),(134063276039295,265631185797120,105),(161202429400785,319438776729600,109),(102254855323965,203121203281920,109),(105400446738495,209352713011200,91),(112560375267465,223660353945600,109),(147515671574265,292818878668800,111),(248939966295465,492628237516800,105),(229699785291915,455519025561600,109),(277503913971885,545867814666240,133),(98695116846285,196300475965440,99),(263525005891515,521888392396800,115),(5795188652805,11351516774400,129),(325004334805545,641099938406400,111),(103003530479985,205021991116800,111),(1183709261265,2364899328000,81),(223747625175015,442243838361600,159),(521879575211535,1024021116518400,111),(143738265105255,285247368806400,183),(78093066197865,156184849244160,73)]

set_option maxHeartbeats 0 in
private lemma ch2_63 : T2_63.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_64 : List (ℕ × ℕ × ℕ) := [(2824561554645,5579410636800,105),(2796309661965,5518098432000,91),(2707059364635,5347300147200,111),(3221372229105,6353696194560,109),(3367768400265,6651279360000,151),(3435829778085,6787261071360,165),(3506459509785,6919520256000,159),(4036824586005,7948689408000,133),(3808883179155,7507679477760,159),(3691380989145,7283670958080,175),(1223834998935,2443729305600,81),(169833698867055,335881396224000,91),(130574483545845,258603383808000,111),(166666918533015,330086735953920,109),(5253582236655,10300450406400,129),(146136781793235,289861112217600,99),(4150474245195,8218025164800,279),(236942859486045,469169750016000,105),(257378609220735,509049178767360,105),(198329585165655,393454213447680,99),(92698326789015,184313684459520,99),(373291630267485,735194647756800,111),(102040714027515,202951061913600,99),(272458056938685,539284672143360,115),(248080526086665,488489663692800,141),(548108563375095,1074687478824960,109),(290824997623035,576692525629440,129),(5855219133045,11496038400000,151),(411838127386995,812453281136640,129),(208674914594295,413134117355520,165),(148610748668145,294755614433280,183),(311269736596305,613965090816000,141),(231332290435185,456985299640320,159),(5579763179415,10973132881920,175),(257134615602135,511202550988800,133),(281228343350415,558914394931200,139)]

set_option maxHeartbeats 0 in
private lemma ch2_64 : T2_64.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_65 : List (ℕ × ℕ × ℕ) := [(303299166582255,598177417052160,133),(2761311048645,5462917447680,133),(2836435399635,5605687296000,129),(3081071106705,6082170716160,129),(3578047582485,7073019740160,195),(3590247263415,7086814986240,175),(4426246451355,8691005030400,109),(3952385160495,7804167782400,199),(211951808309235,417930045603840,133),(246819780584115,485978053017600,129),(4200231309915,8277147648000,181),(4701060316515,9258580869120,175),(488361905405655,958077796515840,105),(167708060195415,332522582261760,133),(155286858743265,307189474099200,141),(187128668059035,370215938949120,129),(151603839279345,300459912192000,151),(264993452638995,524709410734080,115),(212254231978605,421355098644480,109),(353480948866635,694089193881600,129),(346981729373295,685507455959040,115),(173323123865565,342714787430400,165),(5705286683595,11200425984000,151),(6832151948445,13360221388800,129),(590879034702795,1157931570216960,111),(1093807292055,2187531878400,75),(73374990536895,146546899107840,85)]

set_option maxHeartbeats 0 in
private lemma ch2_65 : T2_65.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_66 : List (ℕ × ℕ × ℕ) := [(2353259034255,4656661954560,99),(2166411289485,4291854336000,99),(2513139063285,4966288588800,91),(2470761224265,4887458611200,109),(2621009926245,5185260748800,129),(3141743675415,6207860736000,141),(3151375002465,6227568230400,159),(3652204009065,7218855198720,199),(188515895406765,372076946841600,111),(269981512126485,531412039065600,111),(175823090531805,347370427514880,129),(5218257787395,10228919500800,111),(115068679500405,228197895045120,105),(142925045682885,283446578257920,99),(3992510898165,7882997760000,201),(400401237975945,786908426895360,109),(212948645867205,422252775014400,105),(420393946666335,826682676019200,109),(288071070591795,569398781952000,109),(335489946189765,661675182981120,111),(160159342306155,317011178373120,165),(437741892948795,860144541696000,111),(6616726475055,12949137653760,133),(560885472256215,1100197151539200,115),(401866483864485,788201676472320,133),(1099902340815,2199356375040,73)]

set_option maxHeartbeats 0 in
private lemma ch2_66 : T2_66.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def CH : List (List (ℕ × ℕ × ℕ)) := [T2_0, T2_1, T2_2, T2_3, T2_4, T2_5, T2_6, T2_7, T2_8, T2_9, T2_10, T2_11, T2_12, T2_13, T2_14, T2_15, T2_16, T2_17, T2_18, T2_19, T2_20, T2_21, T2_22, T2_23, T2_24, T2_25, T2_26, T2_27, T2_28, T2_29, T2_30, T2_31, T2_32, T2_33, T2_34, T2_35, T2_36, T2_37, T2_38, T2_39, T2_40, T2_41, T2_42, T2_43, T2_44, T2_45, T2_46, T2_47, T2_48, T2_49, T2_50, T2_51, T2_52, T2_53, T2_54, T2_55, T2_56, T2_57, T2_58, T2_59, T2_60, T2_61, T2_62, T2_63, T2_64, T2_65, T2_66]

private lemma CH_all : ∀ L ∈ CH, L.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  intro L hL
  simp only [CH, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [ch2_0, ch2_1, ch2_2, ch2_3, ch2_4, ch2_5, ch2_6, ch2_7, ch2_8, ch2_9, ch2_10, ch2_11, ch2_12, ch2_13, ch2_14, ch2_15, ch2_16, ch2_17, ch2_18, ch2_19, ch2_20, ch2_21, ch2_22, ch2_23, ch2_24, ch2_25, ch2_26, ch2_27, ch2_28, ch2_29, ch2_30, ch2_31, ch2_32, ch2_33, ch2_34, ch2_35, ch2_36, ch2_37, ch2_38, ch2_39, ch2_40, ch2_41, ch2_42, ch2_43, ch2_44, ch2_45, ch2_46, ch2_47, ch2_48, ch2_49, ch2_50, ch2_51, ch2_52, ch2_53, ch2_54, ch2_55, ch2_56, ch2_57, ch2_58, ch2_59, ch2_60, ch2_61, ch2_62, ch2_63, ch2_64, ch2_65, ch2_66]

private def pickB : List (List (ℕ × ℕ × ℕ)) → ℕ → List (ℕ × ℕ × ℕ)
  | [], _ => []
  | L :: _, 0 => L
  | _ :: t, n+1 => pickB t n

private lemma pickB_mem : ∀ (l : List (List (ℕ × ℕ × ℕ))) (n : ℕ) (x : ℕ × ℕ × ℕ),
    x ∈ pickB l n → ∃ L ∈ l, x ∈ L
  | [], _, x, h => by simp [pickB] at h
  | L :: _, 0, x, h => ⟨L, by simp, h⟩
  | _ :: t, n+1, x, h => by
    obtain ⟨L, hL, hx⟩ := pickB_mem t n x h
    exact ⟨L, by simp [hL], hx⟩

private def g2 (c sc p0 : ℕ) : Bool :=
  (pickB CH (c % 67)).any (fun x => x.1 == c && x.2.1 == sc && x.2.2 == p0)

private lemma g2_sound {c sc p0 : ℕ} (h : g2 c sc p0 = true) : srch (10^21) 2 c sc p0 = true := by
  unfold g2 at h
  rw [List.any_eq_true] at h
  obtain ⟨x, hx, h⟩ := h
  obtain ⟨L, hL, hxL⟩ := pickB_mem CH _ x hx
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have := List.all_eq_true.mp (CH_all L hL) x hxL
  rw [h1, h2, h3] at this
  exact this

private lemma g2_good : Good (10^21) 30 2 g2 := by
  intro c p0 R hs hp0 cpos dc cop hR top eqn defi
  exact srch_good rfl 2 c p0 R (g2_sound hs) hp0 cpos dc cop hR top eqn defi

set_option maxHeartbeats 0 in
private lemma tupc_ok : step (10^21) (step (10^21) (step (10^21) g2 2) 3) 4 4791705 (sig 4791705) 49 = true := by
  rw [sigB]; decide +kernel

private lemma excl {R : ℕ} (hR : Rest 5 49 R)
    (top : 4791705 * R < 10^21)
    (eqn : sig (4791705 * R) = 2*(4791705 * R) + 30)
    (defi : ∀ d ∈ (4791705 * R).properDivisors, sig d < 2*d) : False := by
  have cpR : ∀ q, q.Prime → q < 49 → Nat.Coprime q R := fun q hq hlt =>
    (Nat.Prime.coprime_iff_not_dvd hq).mpr (rest_ndvd 5 49 R hR q hq hlt)
  have cop : Nat.Coprime 4791705 R := by
    rw [show (4791705:ℕ) = 3*5*17*19*23*43 by norm_num]
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (cpR 3 (by norm_num) (by norm_num)) (cpR 5 (by norm_num) (by norm_num))) (cpR 17 (by norm_num) (by norm_num))) (cpR 19 (by norm_num) (by norm_num))) (cpR 23 (by norm_num) (by norm_num))) (cpR 43 (by norm_num) (by norm_num))
  exact step_good rfl (step_good rfl (step_good rfl g2_good)) _ 49 R tupc_ok le_rfl (by norm_num) (by norm_num) cop hR top eqn defi

private def start : Finset ℕ := {1,3,5,15,17,19,23,43,51}
private lemma initial : band start 54 := by
  intro i lo hi
  change i+54 ≤ 177 at hi
  have u : i ≤ 123 := by omega
  interval_cases i
  · exact ⟨{3,51},by decide,by decide⟩
  · exact ⟨{1,3,51},by decide,by decide⟩
  · exact ⟨{5,51},by decide,by decide⟩
  · exact ⟨{1,5,51},by decide,by decide⟩
  · exact ⟨{15,43},by decide,by decide⟩
  · exact ⟨{1,15,43},by decide,by decide⟩
  · exact ⟨{17,43},by decide,by decide⟩
  · exact ⟨{1,17,43},by decide,by decide⟩
  · exact ⟨{19,43},by decide,by decide⟩
  · exact ⟨{1,19,43},by decide,by decide⟩
  · exact ⟨{1,3,17,43},by decide,by decide⟩
  · exact ⟨{3,19,43},by decide,by decide⟩
  · exact ⟨{15,51},by decide,by decide⟩
  · exact ⟨{1,15,51},by decide,by decide⟩
  · exact ⟨{17,51},by decide,by decide⟩
  · exact ⟨{1,17,51},by decide,by decide⟩
  · exact ⟨{19,51},by decide,by decide⟩
  · exact ⟨{1,19,51},by decide,by decide⟩
  · exact ⟨{1,3,17,51},by decide,by decide⟩
  · exact ⟨{3,19,51},by decide,by decide⟩
  · exact ⟨{23,51},by decide,by decide⟩
  · exact ⟨{1,23,51},by decide,by decide⟩
  · exact ⟨{1,5,19,51},by decide,by decide⟩
  · exact ⟨{3,23,51},by decide,by decide⟩
  · exact ⟨{1,3,23,51},by decide,by decide⟩
  · exact ⟨{5,23,51},by decide,by decide⟩
  · exact ⟨{1,5,23,51},by decide,by decide⟩
  · exact ⟨{15,23,43},by decide,by decide⟩
  · exact ⟨{1,15,23,43},by decide,by decide⟩
  · exact ⟨{15,17,51},by decide,by decide⟩
  · exact ⟨{1,15,17,51},by decide,by decide⟩
  · exact ⟨{15,19,51},by decide,by decide⟩
  · exact ⟨{1,15,19,51},by decide,by decide⟩
  · exact ⟨{17,19,51},by decide,by decide⟩
  · exact ⟨{1,17,19,51},by decide,by decide⟩
  · exact ⟨{15,23,51},by decide,by decide⟩
  · exact ⟨{1,15,23,51},by decide,by decide⟩
  · exact ⟨{17,23,51},by decide,by decide⟩
  · exact ⟨{1,17,23,51},by decide,by decide⟩
  · exact ⟨{19,23,51},by decide,by decide⟩
  · exact ⟨{43,51},by decide,by decide⟩
  · exact ⟨{1,43,51},by decide,by decide⟩
  · exact ⟨{3,19,23,51},by decide,by decide⟩
  · exact ⟨{3,43,51},by decide,by decide⟩
  · exact ⟨{1,3,43,51},by decide,by decide⟩
  · exact ⟨{5,43,51},by decide,by decide⟩
  · exact ⟨{1,5,43,51},by decide,by decide⟩
  · exact ⟨{1,15,19,23,43},by decide,by decide⟩
  · exact ⟨{3,5,43,51},by decide,by decide⟩
  · exact ⟨{1,3,5,43,51},by decide,by decide⟩
  · exact ⟨{1,3,15,19,23,43},by decide,by decide⟩
  · exact ⟨{3,15,17,19,51},by decide,by decide⟩
  · exact ⟨{15,17,23,51},by decide,by decide⟩
  · exact ⟨{1,15,17,23,51},by decide,by decide⟩
  · exact ⟨{15,19,23,51},by decide,by decide⟩
  · exact ⟨{15,43,51},by decide,by decide⟩
  · exact ⟨{1,15,43,51},by decide,by decide⟩
  · exact ⟨{17,43,51},by decide,by decide⟩
  · exact ⟨{1,17,43,51},by decide,by decide⟩
  · exact ⟨{19,43,51},by decide,by decide⟩
  · exact ⟨{1,19,43,51},by decide,by decide⟩
  · exact ⟨{1,3,17,43,51},by decide,by decide⟩
  · exact ⟨{3,19,43,51},by decide,by decide⟩
  · exact ⟨{23,43,51},by decide,by decide⟩
  · exact ⟨{1,23,43,51},by decide,by decide⟩
  · exact ⟨{1,5,19,43,51},by decide,by decide⟩
  · exact ⟨{3,23,43,51},by decide,by decide⟩
  · exact ⟨{1,3,23,43,51},by decide,by decide⟩
  · exact ⟨{5,23,43,51},by decide,by decide⟩
  · exact ⟨{1,5,23,43,51},by decide,by decide⟩

private lemma cA {x : ℕ} (X : x.Prime) (hx : 49 ≤ x) : Nat.Coprime 4791705 x := by
  rw [show (4791705:ℕ) = 3*5*17*19*23*43 by norm_num]
  exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (cop_small X (i := 3) (by norm_num) (by omega)) (cop_small X (i := 5) (by norm_num) (by omega))) (cop_small X (i := 17) (by norm_num) (by omega))) (cop_small X (i := 19) (by norm_num) (by omega))) (cop_small X (i := 23) (by norm_num) (by omega))) (cop_small X (i := 43) (by norm_num) (by omega))

private lemma smallEc0 {E y z : ℕ} (h : 60*y + 30 + E = 60*z) (pos : 0 < E) (lo : E < 54) :
    E = 30 := by
  omega

private lemma smallEc {E u X : ℕ} (h : 2*(4791705*(2*u+1)) + E = 9123840 * X) (pos : 0 < E) (lo : E < 54) :
    E = 30 := by
  have e1 : 2*(4791705*(2*u+1)) = 60*(319447*u + 159723) + 30 := by ring
  have e2 : 9123840 * X = 60*(152064*X) := by ring
  rw [e1, e2] at h
  exact smallEc0 h pos lo

set_option maxHeartbeats 4000000 in
private lemma boxH (e f g k l h p q r t v s : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (T : t.Prime) (V : v.Prime) (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oT : Odd t)
    (oV : Odd v) (oS : Odd s)
    (hp : 49 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (ht : r+2 ≤ t) (hv : t+2 ≤ v) (hs : v+2 ≤ s)
    (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hk : 0 < k) (hl : 0 < l) (hh : 0 < h) :
    let n := 3*5*17*19*23*43*p^e*q^f*r^g*t^k*v^l*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have htk : t ≤ t^k := Nat.le_self_pow (by omega) t
  have hvl : v ≤ v^l := Nat.le_self_pow (by omega) v
  set M := p^e*q^f*r^g*t^k*v^l with hM
  have en : n = 4791705 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqrt : p*q*r*t*v ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hpe hqf) hrg) htk) hvl
    simpa [hM] using this
  have top' : 4791705 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have tW : v ≤ 5352 := by
    by_contra hc
    push Not at hc
    have k1 : 49*51*53*55*v ≤ p*q*r*t*v :=
      Nat.mul_le_mul_right v (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega)) (by omega))
    have k2 : 4791705*(49*51*53*55*v)*v ≤ 4791705 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqrt)) (by omega)
    have k3 : 4791705*(49*51*53*55*5353)*5353 ≤ 4791705*(49*51*53*55*v)*v :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M4 : 415221345 ≤ M := by
    have : 49*51*53*55*57 ≤ p*q*r*t*v :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega)) (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*54 ≤ 4332135*M := by
    by_contra hc
    push Not at hc
    have k1 : 4332135*415221345 ≤ 4332135*M := Nat.mul_le_mul_left _ M4
    have k2 : 33311017063359 ≤ s := by omega
    have k3 : 4791705 * 415221345 * 33311017063359 ≤ 4791705 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M4) k2
    omega
  have mx : bounded 5353 M := by
    have hp' : p ≤ 5353 := by omega
    have hq' : q ≤ 5353 := by omega
    have hr' : r ≤ 5353 := by omega
    have ht' : t ≤ 5353 := by omega
    have hv' : v ≤ 5353 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod
      (bound_pwr P hp' e) (bound_pwr Q hq' f)) (bound_pwr R hr' g)) (bound_pwr T ht' k)) (bound_pwr V hv' l)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 59) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (4791705 * M) s := by
    change Nat.Coprime (3*5*17*19*23*43 * (p^e*q^f*r^g*t^k*v^l)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    have ctS : Nat.Coprime t s := (Nat.coprime_primes T Sp).mpr (by omega)
    have cvS : Nat.Coprime v s := (Nat.coprime_primes V Sp).mpr (by omega)
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (cps (i := 3) (by norm_num) (by norm_num)) (cps (i := 5) (by norm_num) (by norm_num))) (cps (i := 17) (by norm_num) (by norm_num))) (cps (i := 19) (by norm_num) (by norm_num))) (cps (i := 23) (by norm_num) (by norm_num))) (cps (i := 43) (by norm_num) (by norm_num))) (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ cpS) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS)) (Nat.Coprime.pow_left _ ctS)) (Nat.Coprime.pow_left _ cvS))
  have oddM : Odd M := by
    rw [hM]
    exact ((((oP.pow).mul oQ.pow).mul oR.pow).mul oT.pow).mul oV.pow
  have oddm : Odd (4791705 * M) := (show Odd 4791705 by decide).mul oddM
  -- small excess: n = A·R'' with R'' odd and coprime to A fixes E mod gcd(σA, 4A)
  have small : ∀ E : ℕ, 0 < E → E < 54 → 2*(4791705*M*s^h)+E = sig (4791705*M*s^h) →
      hits start E := by
    intro E pos lo hE
    have hE0 := hE
    have cR : Nat.Coprime 4791705 (1 * M * s^h) := by
      rw [hM]
      refine Nat.Coprime.mul_right (Nat.Coprime.mul_right (by norm_num) ?_)
        (Nat.Coprime.pow_right _ (cA Sp (by omega)))
      exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (cA P hp)) (Nat.Coprime.pow_right _ (cA Q (by omega)))) (Nat.Coprime.pow_right _ (cA R (by omega)))) (Nat.Coprime.pow_right _ (cA T (by omega)))) (Nat.Coprime.pow_right _ (cA V (by omega)))
    have e3 : 4791705*M*s^h = 4791705 * (1 * M * s^h) := by ring
    rw [e3, sig_mul cR, sigA] at hE
    have oR' : Odd (1 * M * s^h) := ((show Odd 1 by decide).mul oddM).mul oS.pow
    obtain ⟨u,hu⟩ := oR'
    rw [hu] at hE
    have h3 : E = 30 := smallEc hE pos lo
    exfalso
    subst h3
    have eN : 4791705*M*s^h = 4791705 * (p^e*(q^f*(r^g*(t^k*(v^l*s^h))))) := by
      rw [hM]; ring
    rw [eN] at hE0 top hdef
    exact excl
      (rest_succ P hp he (rest_succ Q hq hf (rest_succ R hr hg (rest_succ T ht hk (rest_succ V hv hl
        (rest_zero Sp hs hh))))))
      top hE0.symm (fun d hd => deficient_sig (hdef d hd))
  exact concludeTop (B := 4791705) (K := 51) (L := 54) (S := 4332135) (W := 5353)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB])
    (by norm_num) (by norm_num) big chainB certB start (by decide) initial (by decide)
    small hw hdef

private lemma caseH :
  let fitsBox := fun (b : List (ℕ × ℕ × Bool) × ℕ × ℕ) (xs ys : List (ℕ × ℕ)) => List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) => x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) b.1 xs ∧ (ys.foldr (fun (x : ℕ × ℕ) (rest : ℕ → Prop) p => p ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2)) (fun _ => True)) b.2.1 ∧ ys.length = b.2.2
  let closed := fun (b : List (ℕ × ℕ × Bool) × ℕ × ℕ) => ∀ (xs ys : List (ℕ × ℕ)), fitsBox b xs ys → ((∀ x ∈ xs ++ ys, Nat.Prime x.1) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) → let n := ((xs ++ ys).map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod; n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closed ([(3,1,true),(5,1,true),(17,1,true),(19,1,true),(23,1,true),(43,1,true)],49,6) := by
  intro fitsBox closed xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  change List.Forall₂ _ [(3,1,true),(5,1,true),(17,1,true),(19,1,true),(23,1,true),(43,1,true)] xs at hs0
  change ys.length = 6 at hl0
  obtain ⟨⟨p0,e0⟩, _, ⟨_, rfl, he0, w0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1,e1⟩, _, ⟨_, rfl, he1, w1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p2,e2⟩, _, ⟨_, rfl, he2, w2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨p3,e3⟩, _, ⟨_, rfl, he3, w3⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain ⟨⟨p4,e4⟩, _, ⟨_, rfl, he4, w4⟩, hs5, rfl⟩ := List.forall₂_cons_left_iff.mp hs4
  obtain ⟨⟨p5,e5⟩, _, ⟨_, rfl, he5, w5⟩, hs6, rfl⟩ := List.forall₂_cons_left_iff.mp hs5
  obtain rfl := List.forall₂_nil_left_iff.mp hs6
  obtain ⟨⟨p,a⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨q,b⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨r,c⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain ⟨⟨t,d⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain ⟨⟨v,l⟩, _, rfl, hl5⟩ := List.length_eq_succ_iff.mp hl4
  obtain ⟨⟨s,k⟩, _, rfl, hl6⟩ := List.length_eq_succ_iff.mp hl5
  obtain rfl := List.length_eq_zero_iff.mp hl6
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp,_,P,oP,ha,hq,_,Q,oQ,hb,hr,_,R,oR,hc,ht,_,T,oT,hd,hv,_,V,oV,hl,hs,_,S,oS,hk,_⟩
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
  have en : n = 3*5*17*19*23*43*p^a*q^b*r^c*t^d*v^l*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH a b c d l k p q r t v s P Q R T V S oP oQ oR oT oV oS hp hq hr ht hv hs
    ha hb hc hd hl hk top hw hdd


theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := caseH
