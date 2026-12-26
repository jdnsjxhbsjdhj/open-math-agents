import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1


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

private def okm (x : ℕ) : Bool := x % 13 != 0 && x % 19 != 0 && x % 41 != 0 && x % 43 != 0

private lemma okm_true {x N E sR : ℕ} (dN : 435461 ∣ N) (eq : x * sR = 2*N + E)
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
  ∀ c p0 R, g c (sig c) p0 = true → 49 ≤ p0 → 0 < c → 435461 ∣ c → Nat.Coprime c R →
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
    (hp0 : 49 ≤ p0) (cpos : 0 < c) (dc : 435461 ∣ c) (cop : Nat.Coprime c R)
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




/-! ## box [(3, 1, True), (5, 1, True), (13, 1, True), (19, 1, True), (41, 1, True), (43, 1, True)] + 5 free primes ≥ 49 -/

private lemma deficient_sig {d : ℕ} (h : d.Deficient) : sig d < 2*d := by
  unfold Nat.Deficient at h
  have := sig_eq d
  omega

private def chainB : List ℕ := [1,3,5,13,15,19,39,41,43,57,65,95,123,129,195,205,215,247,285,533,559,615,645,741,779,817,1235,1599,1677,1763,2337,2451,2665,2795,3705,3895,4085,5289,7995,8385,8815,10127,10621,11685,12255,22919,26445,30381,31863,33497,50635,53105,68757,100491,114595,151905,159315,167485,343785,435461,502455,1306383,2177305]

private lemma certB : testChain 6531915 41 31 5886645 0 0 chainB = true := by decide +kernel

private lemma sigB : sig 6531915 = 12418560 := by
  rw [show (6531915 : ℕ) = 3*5*13*19*41*43 by norm_num]
  rw [sig_mul (by decide : Nat.Coprime (3*5*13*19*41) (43)),
    sig_mul (by decide : Nat.Coprime (3*5*13*19) (41)),
    sig_mul (by decide : Nat.Coprime (3*5*13) (19)),
    sig_mul (by decide : Nat.Coprime (3*5) (13)),
    sig_mul (by decide : Nat.Coprime (3) (5)),
    sig_prime (by norm_num : Nat.Prime 3),
    sig_prime (by norm_num : Nat.Prime 5),
    sig_prime (by norm_num : Nat.Prime 13),
    sig_prime (by norm_num : Nat.Prime 19),
    sig_prime (by norm_num : Nat.Prime 41),
    sig_prime (by norm_num : Nat.Prime 43)]

private lemma sigA : sig 6531915 = 12418560 := by
  rw [show (6531915 : ℕ) = 3*5*13*19*41*43 by norm_num]
  rw [sig_mul (by decide : Nat.Coprime (3*5*13*19*41) (43)),
    sig_mul (by decide : Nat.Coprime (3*5*13*19) (41)),
    sig_mul (by decide : Nat.Coprime (3*5*13) (19)),
    sig_mul (by decide : Nat.Coprime (3*5) (13)),
    sig_mul (by decide : Nat.Coprime (3) (5)),
    sig_prime (by norm_num : Nat.Prime 3),
    sig_prime (by norm_num : Nat.Prime 5),
    sig_prime (by norm_num : Nat.Prime 13),
    sig_prime (by norm_num : Nat.Prime 19),
    sig_prime (by norm_num : Nat.Prime 41),
    sig_prime (by norm_num : Nat.Prime 43)]

/-! ## level-2 table: every second-prime node of the search, bucketed by c % 47 -/

private def T2_0 : List (ℕ × ℕ × ℕ) := []

set_option maxHeartbeats 0 in
private lemma ch2_0 : T2_0.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_1 : List (ℕ × ℕ × ℕ) := [(2607886659495,5168107929600,103),(3074526667095,6083703521280,109),(3367404671865,6663103856640,139),(3660282676635,7229092147200,111),(3838956679545,7564989358080,99),(3803344678965,7510745088000,141),(4195690685355,8261819596800,111),(4376820688305,8623646760960,139),(4914070697055,9656672256000,109),(5241946702395,10300450406400,129),(265274020937445,522904331980800,111),(6411616721445,12589439385600,133),(291655145367105,574126123253760,129),(193570485769635,383260803932160,85),(137767094860785,273343135887360,85),(129923244733035,257840053954560,99),(141996326929665,281590351257600,111),(222819604246005,440408930734080,103),(264703000928145,524200829644800,99),(219746534195955,434791668326400,109),(331423926014805,651932673638400,129),(5515176706845,10863756288000,181),(466902414221295,918059831377920,109),(397327003088145,783044352921600,103),(332735430036165,656601555456000,111),(212905346084535,421718948259840,139),(537002181362985,1052950130749440,109),(131355092756355,261206278502400,111),(434907487700205,856742644961280,109),(240467806533435,475367574528000,141),(266152040951745,525747685478400,139),(6471174722415,12704186880000,151),(400824347145105,789513627893760,129),(5459916705945,10754671656960,195),(8127132749385,15889398497280,129),(672251033565735,1317096329472000,111),(1414884640065,2827259043840,69),(5542192707285,10917404467200,199)]

set_option maxHeartbeats 0 in
private lemma ch2_1 : T2_1.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_2 : List (ℕ × ℕ × ℕ) := [(6818620345095,13381743513600,159),(2097574268205,4168463523840,85),(3138304285155,6201729515520,103),(1575060259695,3141398937600,69),(3352590288645,6616608768000,91),(3422586289785,6759670579200,109),(3748620295095,7403448729600,139),(4074654300405,8032324608000,111),(4440598306365,8755382845440,129),(4908466313985,9658261831680,129),(4798560312195,9463538810880,169),(5680878326565,11146899456000,111),(235993510077585,465422096240640,109),(292428092996715,576036594524160,109),(366365974200915,721465830328320,99),(264440744540895,521750001991680,109),(348141225904095,684487928678400,111),(176148157102905,348978623938560,129),(318540899422005,629040995573760,99),(296712585066495,587027367843840,103),(293413563012765,580197010821120,109),(400410432755385,787921866547200,111),(115831866120555,230392105574400,109),(237007838094105,468576609177600,139),(7233070351845,14163119308800,133),(7715674359705,15107327262720,133),(134574216425805,267699546132480,73),(289376512947015,570441089433600,141),(102034057895835,203086374543360,85),(656000830918095,1286590633574400,111)]

set_option maxHeartbeats 0 in
private lemma ch2_2 : T2_2.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_3 : List (ℕ × ℕ × ℕ) := [(2064339884685,4104085708800,91),(2259591887865,4490352599040,109),(2552469892635,5061705707520,103),(2821401897015,5583682621440,99),(3083579901285,6098009702400,111),(3668721910815,7235351101440,103),(142262646168045,282882974330880,75),(4164833918895,8208171417600,109),(4309737921255,8530060492800,213),(4382189922435,8637356851200,139),(4434993923295,8733923573760,133),(4667699927085,9200662732800,141),(4652963926845,9155955916800,129),(5561069941635,10923961466880,133),(4895493930795,9656672256000,181),(309134954885835,608708335656960,109),(355846233646605,699473007636480,109),(5350467938205,10515043123200,141),(294185282642355,579495709900800,129),(124161925873245,246604883374080,103),(194960425026315,385953197414400,111),(368031063845055,723310830950400,111),(280404052417905,552784579522560,133),(148308090266505,294389912678400,139),(372378797915865,733881161502720,99),(352683519595095,696039424819200,103),(329646239219895,651364002938880,105),(167507870579205,332444354457600,141),(5839211946165,11491439984640,169),(199567881101355,394711709736960,133),(305258158822695,600726082682880,133),(181077884800215,358387719782400,141),(355047419633595,701295704524800,111),(302159914772235,594706011863040,139),(402230250402045,793397557370880,111),(6630657959055,13004716032000,141),(634537154185545,1243658678169600,109),(6989847964905,13696380149760,139),(468085435474605,919242177638400,111),(338583009365445,666680558100480,139),(504359328065385,992342590525440,111),(5555543941545,10939459829760,193),(5914119947385,11615824281600,159),(596717209569585,1170752292864000,111),(338285219360595,665514604339200,141),(5481249940335,10815472926720,225),(101250515500095,201753266964480,75)]

set_option maxHeartbeats 0 in
private lemma ch2_3 : T2_3.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_4 : List (ℕ × ℕ × ℕ) := [(1895411498955,3769678725120,73),(2226357504345,4425974784000,111),(2335035506115,4631626137600,85),(2681945511765,5321899376640,129),(4903397547945,9638789529600,111),(3593121526605,7097654108160,109),(3431025523965,6775566336000,111),(4118705535165,8111604695040,109),(4943307548595,9728203161600,129),(5104175551215,10032209510400,111),(4934711548455,9704359526400,133),(4569381542505,9028988559360,199),(4929185548365,9701379072000,141),(260406607709235,513396980490240,109),(310019036517255,610055053977600,111),(161004918090315,318900325201920,99),(199507016717385,394691740692480,85),(139390889738295,276470526689280,109),(226220929152465,447137604587520,99),(287722240154115,568258800721920,91),(175966256333985,348275038003200,111),(190221494566155,377166817843200,111),(5341793555085,10515043123200,169),(366789477441855,723737781043200,105),(326630192787795,644663345356800,109),(285212822113245,562291931013120,139),(5953337565045,11683381248000,141),(5803521562605,11400238080000,151),(366917189443935,721432101519360,129),(200179346728335,397542396303360,91),(201481026749535,398208577536000,141),(128944907568165,256457073438720,109),(218240157022485,433528253706240,99),(6352437571545,12473201664000,151),(5545641558405,10928134103040,195),(447551968757205,881552841523200,111),(659916152215905,1293149123481600,109),(180784314412455,358387719782400,169),(422359548346905,829005046087680,129),(602820291286005,1182243434803200,111),(8296361603205,16232746844160,139),(79025478755145,157861257523200,75)]

set_option maxHeartbeats 0 in
private lemma ch2_4 : T2_4.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_5 : List (ℕ × ℕ × ℕ) := [(2062955118705,4104085708800,103),(2280311122245,4527310233600,99),(3179207136885,6282797875200,103),(3462261141495,6848190074880,139),(3584447143485,7081559654400,133),(3910481148795,7719376896000,141),(4543515159105,8937786654720,103),(4313879155365,8491314585600,111),(4729557162135,9302594273280,109),(4490097158235,8869832294400,193),(4731399162165,9334783180800,175),(4976385166155,9789004431360,139),(5389607172885,10586574028800,129),(4779905162955,9418235904000,159),(287265345763695,565687413688320,103),(5649329177115,11105173094400,139),(185284242102765,366712128921600,91),(163051301740665,322945944330240,103),(147720949490985,292683304488960,99),(244739091071085,483101853696000,91),(4894109164815,9667401891840,213),(194831328258255,385802287073280,99),(145996223462895,289412305459200,111),(176260283955795,349736503818240,103),(300963685986795,595038779596800,99),(224082902734665,444101415690240,91),(5458989174015,10729635840000,151),(168417661828065,333641901035520,139),(314303450204055,621829339084800,103),(226627932776115,448203713126400,133),(325090202379735,643295316787200,111),(480054594903585,943561493360640,109),(153122921578965,304354167828480,85),(5089361167995,10061716008960,243),(362400526987395,718996921251840,133),(6897591197445,13519341158400,141),(603435440913045,1181882799820800,111),(334114160526705,657819567820800,141)]

set_option maxHeartbeats 0 in
private lemma ch2_5 : T2_5.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_6 : List (ℕ × ℕ × ℕ) := [(2215762738215,4397958512640,85),(2298038739555,4560095232000,91),(2515394743095,4989280665600,109),(2841428748405,5624117452800,103),(3038522751615,6019325706240,133),(3526652759565,6984992931840,169),(4600538777055,9069224693760,139),(5011918783755,9849805701120,109),(1541590727235,3076723077120,75),(5732140795485,11245254451200,111),(5196118786755,10222958592000,141),(5273482788015,10364828221440,139),(316880329863045,623410619166720,109),(257003048887845,506581873459200,129),(196345987899945,388596115353600,91),(193994981861655,383275755878400,111),(205707032052405,406320877670400,111),(162949913356035,322548947804160,109),(242773598656095,479268542269440,103),(201089137977195,398559029299200,111),(214917032202405,425169867386880,109),(350119834404405,690028543733760,103),(165097685391015,327695149393920,139),(6535252808565,12818934374400,139),(178472447608845,353267895214080,139),(432908525752755,852136501708800,103),(275577777190365,546801019269120,111),(7161532818765,14020057497600,129),(395241467139285,779217449472000,111),(5186294786595,10236072591360,213),(5449700790885,10729635840000,181),(333417806132385,656007252848640,139),(446489591973945,876024694702080,129),(7244422820115,14186962944000,141),(74988885923445,149897085972480,69),(6500254807995,12768266649600,169)]

set_option maxHeartbeats 0 in
private lemma ch2_6 : T2_6.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_7 : List (ℕ × ℕ × ℕ) := [(1996486351665,3969965260800,81),(2375938357845,4712098406400,91),(2869594365885,5674785177600,85),(2937748366995,5811588034560,103),(3257642372205,6437781504000,109),(3656128378695,7242504192000,181),(3474998375745,6866966937600,129),(4372052390355,8634674442240,175),(5162884403235,10139505868800,109),(4567304393535,9012894105600,169),(4860182398305,9576199987200,141),(4416874391085,8711868211200,159),(278335172852295,548606280499200,109),(5790392413455,11369837445120,133),(220577419911615,435343797504000,111),(6146512419255,12048486912000,111),(5372258406645,10563723878400,141),(5044382401305,9924913152000,151),(5654698411245,11105173094400,139),(174729425164905,345588158361600,109),(6916468431795,13572989337600,139),(383207602560315,752833722009600,111),(263396552608995,522029568614400,103),(4960264399935,9793773158400,213),(219707995897455,434621782425600,129),(192792077459085,381695369932800,141),(408639482974515,805191364454400,111),(314620117443255,618979726632960,139),(445649561577285,878064219648000,111),(226989422016045,448536033792000,151),(6325186422165,12413592576000,151),(525157650872205,1032846369730560,111),(357520298141955,702864913766400,139),(719234458033065,1408095712235520,109),(5634436410915,11087290368000,181),(97116753900855,193415594803200,81)]

set_option maxHeartbeats 0 in
private lemma ch2_7 : T2_7.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_8 : List (ℕ × ℕ × ℕ) := [(2451381976095,4863207444480,99),(2679175979805,5311169740800,111),(2985561984795,5913221529600,129),(2809957981935,5557951365120,85),(3523425993555,6951611842560,99),(3482287992885,6873921331200,111),(3999890001315,7886282342400,109),(4333906006755,8546452992000,151),(5576642026995,10944228556800,109),(4858262015295,9562787942400,139),(4826948014785,9527916625920,193),(5948726033055,11673843793920,129),(341753313502185,672042693611520,109),(177660582829665,351772005150720,85),(5607956027505,11040795279360,169),(126443771995515,251180178923520,85),(5867678031735,11516475801600,139),(169391844694995,336152784844800,111),(119244621878265,236934103633920,99),(393063452337855,773596014428160,109),(211756003384965,419074242048000,111),(222841159565505,441713773670400,91),(193407841086135,382280234434560,129),(242946589892955,481698059673600,99),(198582019170405,392519883571200,139),(255088440090705,503905028014080,129),(5086670019015,10032209510400,199),(450223169268795,886046621644800,105),(376110298061745,738857030123520,129),(7169972052945,14082647040000,151),(7255318054335,14228689305600,141),(6115120035765,12008250777600,159),(6258796038105,12312257126400,181),(201250463213865,398933225349120,169),(6693508045185,13138439086080,159),(123605249949285,246381945384960,75),(87971759368935,175720587356160,75),(95098457485005,189433509027840,75),(8300960071365,16228574208000,133)]

set_option maxHeartbeats 0 in
private lemma ch2_8 : T2_8.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_9 : List (ℕ × ℕ × ℕ) := [(248619257602365,491213160345600,141),(1832391583035,3648076185600,81),(2696289597105,5340378193920,103),(3296781606885,6518253772800,109),(3220645605645,6375191961600,139),(4116471620235,8105345740800,99),(4012705618545,7934565703680,175),(3932271617235,7761103257600,141),(4053843619215,8005500518400,159),(4498993626465,8851949568000,111),(5859003648615,11491439984640,109),(4629775628595,9120190464000,151),(5502883642815,10819049472000,133),(250318195630035,493389637171200,111),(284450456185935,560254641408000,111),(6628959661155,13009087365120,133),(198288448782645,391666579476480,109),(207563532933705,410636575641600,91),(147726161959155,292867645593600,91),(4891339632855,9656672256000,201),(6975255666795,13654951833600,111),(273675984010455,541674190632960,99),(227195569253445,449284723937280,109),(6550981659885,12875563008000,151),(208636804951185,412145877749760,139),(298462550414145,590697747763200,105),(6417129657705,12585862840320,139),(318712884743955,626895068405760,133),(344014597156035,678488273971200,111),(526449964127295,1034519298785280,109),(563240844726495,1105474380595200,109),(275174144034855,543272608327680,139)]

set_option maxHeartbeats 0 in
private lemma ch2_9 : T2_9.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_10 : List (ℕ × ℕ × ℕ) := [(2482539210645,4924902850560,103),(2744103214905,5432772280320,99),(2856465216735,5654518087680,109),(3226707222765,6373999779840,103),(3811849232295,7510745088000,91),(3854215232985,7609100083200,139),(5515699260045,10840906137600,129),(4705833246855,9263252275200,141),(265188583489245,522412557004800,111),(416553093954465,818961212805120,99),(129005837271285,255991228416000,91),(196214278365885,388596115353600,103),(173496891995895,343849212241920,99),(170457591946395,338171297587200,85),(272721749611935,537844455751680,133),(5267029255995,10371981312000,175),(7389627290565,14458184294400,111),(362176639068855,714046535516160,99),(337358144664645,666355390525440,103),(5900677266315,11586019737600,141),(531023571818805,1043033860915200,105),(156959415726555,311705309583360,103),(349884972868665,690921487872000,103),(411689599875255,809808585062400,111),(211755232618995,418633631539200,141),(6798345280935,13326207713280,139),(5403337258215,10643798753280,193),(448833530480205,883113109401600,111),(7933017299415,15526975242240,133),(360233943037215,708549385420800,133),(5752089263895,11301883084800,159),(329306762533515,648422145423360,139),(297527964015945,586286675251200,141),(323899878445455,637133724057600,141),(403427001740685,798885468057600,133),(7691715295485,15048314265600,133),(106454230903995,212584933693440,73),(98476528774065,196300475965440,73),(697597476531735,1367002548172800,111)]

set_option maxHeartbeats 0 in
private lemma ch2_10 : T2_10.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_11 : List (ℕ × ℕ × ℕ) := [(1668296814405,3326187110400,81),(266505535127715,526299814656000,151),(2384220826065,4731769405440,99),(2481846827655,4924902850560,109),(456284956218585,901230397562880,129),(3074970837315,6080126976000,103),(3098916837705,6124039004160,99),(3653358846735,7234456965120,175),(3386882842395,6688139673600,111),(3690812847345,7299132825600,159),(4792328865285,9442079539200,129),(4873376866605,9576199987200,103),(4215168855885,8315467776000,151),(5026262869095,9880802426880,129),(4694702863695,9270405365760,193),(5160728871285,10145466777600,139),(262727593066185,518128153804800,103),(164931513473415,326388816230400,103),(228239826504495,450895063449600,85),(4922496867405,9737144524800,243),(172793169601455,342264653660160,85),(265097633104785,522412557004800,133),(188443415856345,373357052006400,99),(188975753865015,374403936614400,91),(170105691557685,336770682716160,129),(468490048417365,921228650496000,103),(293114453561085,580374049812480,103),(216735922317135,429775563571200,91),(150743201242335,299481571952640,99),(437888287918965,862099415654400,105),(678903553844295,1329868172666880,105),(7387092907545,14458184294400,133),(5429660875665,10696850841600,195),(111209582598465,221277776670720,75),(350518542496005,695803472179200,133),(5653770879315,11115902730240,169),(669969853698795,1313394605107200,111),(239094732681285,471877164380160,159),(85561574180745,170971382292480,73)]

set_option maxHeartbeats 0 in
private lemma ch2_11 : T2_11.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_12 : List (ℕ × ℕ × ℕ) := [(1716110432205,3418581196800,75),(211458513848205,419429114818560,91),(2839116450495,5633058816000,141),(2765436449295,5472114278400,91),(3027000453555,5987136798720,109),(3131994455265,6196364697600,111),(3382506459345,6688139673600,133),(3419346459945,6748940943360,103),(3913002467985,7725337804800,129),(3925896468195,7761103257600,169),(4287542474085,8441242951680,103),(4075712470635,8066003742720,195),(4375344475515,8623448064000,141),(5005922485785,9835499520000,111),(5121354487665,10076916326400,139),(235351710237345,464197427527680,129),(361278200288265,710159724933120,109),(5151440488155,10133544960000,151),(153865312910205,305004502978560,103),(191383169521245,378935866552320,109),(216189383925255,427151720540160,103),(223853946050085,442843365888000,111),(289003645111155,569940969185280,133),(111171436214865,221005760532480,85),(459496711887915,902528683499520,109),(6954144517515,13619484426240,129),(146625638792295,291320094320640,75),(348532788080685,688544873533440,109),(306775261400595,607556688076800,111),(269662030796145,532485598740480,129),(224397336058935,443259139276800,141),(6508994510265,12768266649600,141),(6252956506095,12267550310400,141),(585768269944455,1149465887539200,109),(242576034355005,480030495436800,141),(443036599619835,872608249497600,111),(475629562150665,935060939366400,111),(7140186520545,13984292044800,139),(547039605313695,1072449207244800,111),(5442476492895,10729635840000,201),(378285386565255,742986747740160,133)]

set_option maxHeartbeats 0 in
private lemma ch2_12 : T2_12.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_13 : List (ℕ × ℕ × ℕ) := [(1951194053055,3880551628800,85),(2187584056905,4345502515200,91),(2675714064855,5311169740800,133),(2843336067585,5624117452800,91),(3887750084595,7660959989760,103),(3391638076515,6703339991040,103),(3112268071965,6153446154240,109),(4075020087645,8047226880000,151),(324172259300955,638768006553600,141),(4123526088435,8130679603200,133),(4817960099745,9474864537600,111),(5148906105135,10139505868800,141),(5754924115005,11310824448000,139),(245804368024605,484874926018560,103),(5893074117255,11566547435520,133),(6134376121185,12038651412480,133),(131574578164185,261111052984320,103),(166711342736445,330687674634240,85),(172901690837265,342878925312000,91),(134538356212455,267186758952960,99),(308314481042685,608848715059200,103),(6932576134185,13600409518080,139),(373739252108235,736982920396800,103),(150755938476585,299523149291520,75),(211482381465615,417930045603840,133),(405972410633205,797118058598400,111),(5996226118935,11780246016000,151),(228614823744645,452600181411840,133),(622911508166415,1221307505510400,105),(230718387778905,455571893145600,141),(373981782112185,738598326681600,111),(138310772273895,275034096691200,91),(6429096125985,12608315596800,141),(372591686089545,732066064773120,133),(333310421449785,655390298787840,139),(489027577985895,961034854348800,111),(556355135082435,1093602038538240,111),(534470332726005,1050715684085760,111),(121714352003595,242209458247680,103),(5311616107785,10488219033600,231),(441114087205545,872158449254400,129),(7026518135715,13769699328000,141),(167273152745595,333076061767680,91),(242672967973605,482471487590400,111)]

set_option maxHeartbeats 0 in
private lemma ch2_13 : T2_13.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_14 : List (ℕ × ℕ × ℕ) := [(2222503674495,4411072512000,81),(2935357686105,5820827443200,141),(3358403692995,6638962176000,111),(3456029694585,6840142848000,151),(3522341695665,6947439206400,91),(3497167695255,6911077662720,133),(3920213702145,7725337804800,109),(4790251716315,9439397130240,139),(4399747709955,8691005030400,181),(5294959724535,10412813537280,139),(5968517735505,11704244428800,111),(5410391726415,10640222208000,141),(4867001717565,9594082713600,175),(247856891675055,488949505228800,109),(5084357721105,10014326784000,169),(201994774928115,398919664281600,111),(257186007826995,506862632263680,133),(189892220731005,375896895897600,81),(264394367944395,521546138910720,129),(273856108098495,541198857830400,91),(119207925579795,236791886284800,91),(231442215407715,457604811417600,111),(316968732800655,626435482337280,103),(5315221724865,10454241853440,159),(5278381724265,10407746764800,195),(490692667630035,964806321346560,105),(349234433326155,687078191923200,129),(190018090733055,376242578933760,139),(317174422804005,627808577679360,111),(392983776038685,775889474088960,109),(324670134926085,638504236339200,133),(7456853759745,14592304742400,129),(664185124455645,1300584761118720,109),(374109415731285,741334681866240,129),(536290150372665,1053677063577600,111),(7599301762065,14871275274240,133),(573768710983065,1125946128384000,111),(689216062863315,1350920165253120,111),(239176773533685,472457955594240,159),(5718619731435,11248234905600,181),(448500428942865,884379504476160,129),(8323207773855,16287587205120,139)]

set_option maxHeartbeats 0 in
private lemma ch2_14 : T2_14.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_15 : List (ℕ × ℕ × ℕ) := [(2902123302585,5745719992320,103),(3207895307565,6338234327040,99),(3327011309505,6571901952000,99),(3170441306955,6267398860800,111),(3657343314885,7225217556480,139),(4399055326965,8674910576640,133),(4638515330865,9120190464000,103),(4784033333235,9410288025600,129),(5245147340745,10327274496000,141),(5042527337445,9914183516160,133),(4631147330745,9147014553600,199),(284262101884995,560035578009600,99),(6249037357095,12261589401600,133),(164465787933915,325966336819200,81),(207424298633565,410636575641600,103),(5501185344915,10807127654400,141),(506889909510855,994452901263360,103),(278988455799105,552737190297600,103),(157867129826445,313447534202880,133),(170656136034735,337908421509120,133),(440720970433185,867056507412480,103),(338932048775385,669457447464960,105),(268965519635865,529901842821120,139),(5567497345995,10948699238400,159),(260764935502305,517259649392640,105),(186178670287545,368342934220800,141),(318815566447755,627485198376960,133),(221190178857765,439195289702400,99),(115120449130245,229017221959680,85),(398970811753215,788036763064320,111),(457330284703695,900613443502080,111),(108565999023495,216028153313280,99),(5138311339005,10133544960000,201),(339540522785295,667527156172800,139),(227572094961705,449406823219200,159),(399893039768235,787921866547200,133),(7777283381985,15245024256000,151),(112536123088155,224642361968640,75)]

set_option maxHeartbeats 0 in
private lemma ch2_15 : T2_15.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_16 : List (ℕ × ℕ × ℕ) := [(1925170903695,3830479994880,85),(2185506907935,4345502515200,109),(7725628998165,15132760473600,141),(2728896916785,5403563827200,99),(3077034922455,6080126976000,91),(2982478920915,5901299712000,111),(3368070927195,6652374220800,109),(3592794930855,7095865835520,129),(3780064933905,7483920998400,181),(3804624934305,7498823270400,103),(4813426950735,9463538810880,109),(4566598946715,9002263818240,159),(304330613828865,598963143905280,109),(233158802669715,460473697474560,99),(172737517685655,341942764584960,109),(268164785239845,530056528404480,91),(188568279943485,373503094272000,111),(186731191913565,370309239336960,109),(292359455633895,578037671608320,99),(336253702348785,662968600842240,99),(272325249307605,539430554234880,103),(227155724571945,449109175173120,129),(7150924988805,14025422315520,139),(5373394959855,10586574028800,193),(7066806987435,13881466368000,151),(249681542938815,492510154752000,141),(591759368510115,1160748099624960,109),(460756326376515,907333026969600,111),(137598297113355,273757717094400,75),(428806835856165,841670785105920,129),(529221625491585,1038956599296000,111),(413679103609785,816053183447040,129),(7554936995385,14833721548800,159),(6957514985655,13630611456000,141),(6242818974015,12267550310400,169),(704500822346295,1379284007270400,111),(7981667002335,15647385600000,151)]

set_option maxHeartbeats 0 in
private lemma ch2_16 : T2_16.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_17 : List (ℕ × ℕ × ℕ) := [(1794310518585,3572968734720,75),(2249898526005,4468893327360,99),(452302081855845,890836062842880,109),(2579002531365,5107306659840,85),(430578761502045,851162042142720,129),(2927754537045,5794003353600,109),(3649204548795,7210315284480,129),(3746830550385,7403448729600,139),(3942082553565,7805810073600,195),(3865332552315,7622512128000,111),(4104792556215,8111604695040,169),(3977694554145,7853497344000,151),(4202418557805,8315467776000,201),(4231890558285,8345272320000,141),(4430212561515,8755382845440,193),(4668444565395,9179799552000,111),(5513308579155,10837826334720,139),(5559358579905,10917404467200,133),(5832588584355,11444944896000,129),(157995913062585,312878168064000,111),(185108311504155,366712128921600,109),(5063860571835,9978561331200,181),(204525447820395,405899143372800,91),(226984954186185,447984649728000,141),(510927416810655,1004186171197440,105),(5335248576255,10498352578560,169),(413218525219305,814205003673600,105),(260820652737255,515308643942400,129),(519511136950455,1020066479308800,109),(141818240799105,281922671923200,75),(428510809468365,844459596288000,111),(691574201752785,1354206116229120,109),(504204116701155,991746946713600,111),(6706924598595,13143803904000,141),(113445914337015,226139146168320,75),(80741203804365,161472972165120,69),(87282145910895,174074035322880,73)]

set_option maxHeartbeats 0 in
private lemma ch2_17 : T2_17.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_18 : List (ℕ × ℕ × ℕ) := [(2039832139605,4053417984000,81),(2249206143015,4466210918400,91),(3232834159035,6384133324800,91),(3670002166155,7242504192000,109),(418685502925365,821706807398400,133),(4852566185415,9560105533440,133),(3538606164015,6984992931840,109),(3811222168455,7524157132800,111),(3997264171485,7873764433920,103),(3875692169505,7650230353920,139),(4212778174995,8300068761600,111),(4466974179135,8816184115200,175),(5145444190185,10139505868800,169),(4878354185835,9606600622080,159),(313567473213345,617182065561600,109),(6356866209915,12462273331200,129),(6059076205065,11887840419840,133),(135280904309655,268364137789440,103),(228126301821795,450294998630400,129),(151182276568635,299903504947200,111),(174284640944895,345418769203200,81),(6622114214235,12982859366400,133),(119758370056845,238071842426880,109),(359166797956005,708837297315840,105),(217439631647745,429539213537280,133),(305514863082195,602266977607680,133),(384267118364805,757454668185600,103),(109410013888305,217592544153600,91),(247388096135505,487805507481600,141),(450361763441265,886578781777920,105),(559146601213005,1095927687106560,109),(245042002097295,484195829483520,139),(262323646378755,517135662489600,141),(440101823274165,868448677662720,111),(256434772282845,507256946380800,141),(6902712218805,13562259701760,159),(549525835056315,1079902230865920,111),(556017657162045,1090904429260800,111),(7292602225155,14306181120000,151),(7224448224045,14152190976000,141),(8333946242115,16315007385600,141),(5445076195065,10729635840000,201),(7309794225435,14312142028800,141)]

set_option maxHeartbeats 0 in
private lemma ch2_18 : T2_18.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_19 : List (ℕ × ℕ × ℕ) := [(1695299751015,3379835289600,85),(2704101767445,5359453102080,109),(2709627767535,5364817920000,91),(2612615765955,5174068838400,85),(3582735781755,7081559654400,133),(3733779784215,7360530186240,99),(3690185783505,7278269644800,111),(3886665786705,7660959989760,109),(4256907792735,8390575226880,139),(4627149798765,9103301222400,111),(5271849809265,10366616494080,133),(5209835808255,10260214272000,151),(6023385821505,11845517967360,139),(236069541568185,465860223037440,99),(253993429860105,500605068902400,129),(231512433493965,457171900416000,91),(412827864446985,811798286745600,103),(126363703781445,250871403847680,99),(166052664427845,328926424780800,111),(131537881865715,261111052984320,109),(133992653905695,265955483566080,85),(233313295523295,460653816268800,111),(5047125805605,9978561331200,241),(257450863916415,510033239654400,99),(296104006545945,584972294860800,99),(5758751817195,11318275584000,151),(239808801629085,475968136089600,103),(324934991015505,643295316787200,111),(598241745466755,1173413093529600,105),(6803165834205,13352435712000,141),(7504967845635,14687679283200,129),(6186095824155,12167407042560,169),(206662011089235,408959324928000,151),(144847560082485,288018297262080,85),(478128607510515,941712866519040,111),(5390351811195,10622339481600,199),(5721297816585,11253599723520,175),(405833176333065,797118058598400,133),(5933741820045,11668478976000,175),(7705745848905,15081099264000,139),(116893981627215,232711048120320,99),(130984667856705,260875000995840,75),(88419731163465,176349512908800,81),(6480201828945,12714618470400,159)]

set_option maxHeartbeats 0 in
private lemma ch2_19 : T2_19.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_20 : List (ℕ × ℕ × ℕ) := [(1948803372165,3874392023040,75),(2763581385435,5472114278400,103),(3224081392935,6384133324800,141),(4037631406185,7966754611200,111),(4234725409395,8336927047680,109),(4645491416085,9147014553600,133),(4590845415195,9053130240000,151),(5041521422535,9906533683200,111),(4458221413035,8795917025280,169),(4638123415965,9130920099840,139),(1499355364845,2993568399360,73),(5610699431805,11015759462400,133),(5815775435145,11420505169920,139),(183060386321865,361994963742720,99),(205126932681255,405805557104640,85),(143317393674585,284150263541760,109),(174728406186165,346339232870400,103),(180923052287055,357949344614400,111),(178950884254935,355079862466560,99),(490379671327065,963396119347200,103),(290146900065945,574732943769600,105),(227601175047285,451264341749760,91),(254207023480605,501889148006400,111),(189884996433015,375453801676800,133),(421048018197885,829105785446400,103),(208708394739585,412653151088640,139),(426939348293835,841345170462720,105),(293246986116435,577911151319040,139),(421321248202335,830923117516800,111),(319239448539765,628031813713920,139),(508860457628055,1000681603891200,111),(276121297837515,543981360384000,151),(94797270884355,189467933276160,69),(5371853427915,10622339481600,265),(89850886803795,179193859891200,85),(118505653270485,236205481881600,73),(8964981486435,17510765690880,129)]

set_option maxHeartbeats 0 in
private lemma ch2_20 : T2_20.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_21 : List (ℕ × ℕ × ℕ) := [(2108978991795,4188531916800,81),(7539809080245,14783053824000,151),(3014015006535,5958524436480,99),(3794409019245,7483920998400,109),(4264733026905,8412034498560,129),(4286223027255,8436176179200,103),(4582785032085,9012894105600,109),(4888557037065,9613753712640,129),(5455893046305,10709766144000,111),(4618397032665,9110056919040,175),(5019339039195,9871264972800,139),(6058227056115,11890026086400,129),(5143367041215,10139505868800,181),(155096905483455,307189474099200,109),(151974715432605,301518861557760,75),(309080739991335,608470495395840,129),(195793440146265,386972264448000,111),(165445261651995,327668772372480,129),(5924375053935,11655066931200,159),(153046759450065,303949124075520,129),(370540912992315,730841396060160,103),(257799459156135,511281901025280,103),(420648225808395,829105785446400,109),(6259005059385,12294374400000,151),(5280903043455,10407746764800,195),(317349478126005,624768812236800,139),(281286801538665,554073924096000,141),(329294234320545,647657807892480,139),(387682565271495,764045446348800,129),(210288138382335,415701311477760,159),(626930739168045,1229289907507200,111),(596211704667735,1168826174208000,111),(6213569058645,12196615495680,159),(116925138861765,233157669212160,73),(1368494979735,2736057139200,69),(108162744719055,215297296220160,73)]

set_option maxHeartbeats 0 in
private lemma ch2_21 : T2_21.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_22 : List (ℕ × ℕ × ℕ) := [(1693222602045,3374470471680,75),(1857160604715,3695763456000,81),(2654132617695,5257521561600,99),(2943326622405,5820827443200,91),(2762810619465,5472114278400,109),(3700388634735,7296152371200,103),(3873536637555,7660959989760,169),(4036246640205,7966754611200,133),(4066946640705,8038285516800,175),(5334856661355,10491199488000,129),(4441486646805,8758959390720,159),(4778572652295,9424196812800,181),(233958374384865,461785643827200,103),(242764362528285,478703597137920,133),(167808469307505,332757302169600,99),(120308814533895,238925146521600,85),(308981193606735,607898248151040,129),(158677061158785,314940642508800,81),(236056412419035,466315338424320,109),(326297221888755,644860055347200,103),(5226178659585,10300450406400,193),(370947302615955,732784503306240,105),(410030859252495,808351242209280,105),(366066002536455,723707231385600,111),(520463059051065,1022563802050560,109),(278155323104685,549125773701120,133),(7173172691295,14045093314560,133),(7587622698045,14875447910400,141),(265185800893455,522648758016000,151),(650568433170045,1275869044961280,111),(274883317051395,543489585408000,151),(281195851154205,554073924096000,151),(421810449444345,834964166615040,133),(8609932714695,16824068997120,129),(102963928251405,205727355187200,73),(99612102196815,198393202022400,91),(455813769998145,894025049702400,129)]

set_option maxHeartbeats 0 in
private lemma ch2_22 : T2_22.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_23 : List (ℕ × ℕ × ℕ) := [(2092244225565,4157733888000,91),(271842096618885,536033531658240,129),(2766416236545,5488208732160,133),(2526956232645,5007163392000,85),(4168792259385,8208171417600,103),(4030642257135,7939930521600,109),(4299574261515,8469259223040,129),(4523684265165,8932421836800,181),(5099002274535,10032209510400,133),(5391266279295,10592932331520,129),(263573358484215,519508849305600,103),(5272150277355,10383605084160,159),(4881646270995,9656672256000,241),(5950006288395,11687851929600,139),(174238199029245,344757108326400,99),(215904853707855,426693773721600,85),(195241297371315,386481482956800,81),(135537778398945,268790789836800,91),(5569940282205,10953169920000,151),(178762765102935,354308222822400,91),(318765819383115,629143672227840,103),(325897429499265,643836467957760,103),(216632443719705,429775563571200,91),(193474205342535,382750748835840,129),(557910841277985,1095185553960960,105),(250736460275145,497463471267840,103),(5533714281615,10890580377600,175),(189199537272915,375187200030720,159),(462452259723285,911335032115200,111),(204526819522545,404466140897280,159),(551396915171895,1082945870899200,111),(250899170277795,498553870510080,111),(6043334289915,11866977239040,159),(378473636355555,743976854691840,133),(85520723584335,170660818944000,81),(349403805882105,686909796249600,141)]

set_option maxHeartbeats 0 in
private lemma ch2_23 : T2_23.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_24 : List (ℕ × ℕ × ℕ) := [(5759587902315,11330495447040,133),(2065149842145,4102297436160,75),(2342677846665,4651297136640,103),(2798265854085,5552586547200,139),(4070473874805,8025767608320,133),(2589505850685,5130951598080,99),(5098923891555,10052476600320,193),(3416563864155,6759670579200,141),(3486559865295,6884849664000,111),(4200027876915,8278510141440,129),(4355983879455,8583708672000,129),(4312389878745,8500255948800,139),(4440715880835,8748627148800,141),(5626963900155,11040795279360,109),(4537113882405,8962226380800,195),(5561265899085,10917404467200,111),(4724383885455,9313323909120,169),(240404603723895,474041023948800,111),(297894038660205,586703938867200,111),(190435440910065,376307105771520,109),(4978579889595,9825664020480,199),(201932591097315,398933225349120,109),(269383562195865,531412039065600,111),(313488410914185,618399283138560,91),(142143112123545,282159220654080,129),(197399429023485,391312501493760,109),(6162985908885,12092299591680,139),(341772321374835,674377283543040,99),(6415339912995,12585862840320,139),(237784051681215,471780746680320,99),(5428027896915,10674000691200,159),(298897928676555,590941399910400,111),(117996947730285,234658626048000,111),(399636296317245,787596997017600,105),(372178215870045,731475040665600,129),(221168597410605,436926865858560,139),(369170229821055,729068025692160,111),(387989330127555,765049859481600,109),(130569825935055,259641241896960,75),(239085731702415,473172916930560,139),(216013453326645,427830817075200,141),(7368267928515,14425399296000,133),(270037472206515,533367217152000,141),(6323239911495,12406141440000,151),(92928555322005,185394893967360,69)]

set_option maxHeartbeats 0 in
private lemma ch2_24 : T2_24.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_25 : List (ℕ × ℕ × ℕ) := [(5105599508685,10032209510400,111),(2562411467265,5081674752000,111),(3013087474605,5954947891200,91),(3741291486465,7387354275840,109),(3778131487065,7448155545600,99),(3685417485555,7278269644800,133),(3866547488505,7629963264000,129),(3936543489645,7773621166080,139),(4135479492885,8149158420480,109),(4671501501615,9186058506240,103),(4446163497945,8762535936000,141),(4554841499715,9012894105600,225),(6127909525335,12017192140800,129),(322803326682915,634955260262400,111),(190503516528195,376898576947200,91),(167644296155895,331916665006080,103),(165995706129045,328522076467200,111),(207389130803205,409585965465600,129),(148408289842605,294450713948160,109),(135584285633745,269121620275200,91),(235549627261845,465388119060480,103),(230395097177895,456437566126080,91),(6500607531405,12746807377920,133),(251182067516445,497754661662720,99),(218934172991235,433043383449600,111),(273931381886955,542803335782400,105),(330360438805995,650200036147200,129),(150473171876235,298656433152000,141),(5612763516945,11027681280000,151),(314884568553945,620229878231040,133),(6291847528005,12339081216000,139),(334247672869305,661164631142400,111),(545815498315035,1071069803274240,109),(281357712007905,555567131750400,139),(5259099511185,10366616494080,199),(589570367027655,1157931570216960,111),(7091889541035,13894878412800,141),(306571008418545,603324939571200,141),(411003200119395,806766683627520,133),(343525827020415,676342595174400,141)]

set_option maxHeartbeats 0 in
private lemma ch2_25 : T2_25.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_26 : List (ℕ × ℕ × ℕ) := [(2048415075915,4074579210240,99),(2435235082215,4828336128000,91),(2348047080795,4656661954560,85),(148456103460405,294727896207360,85),(5049033124785,9930874060800,141),(2909857089945,5759231385600,111),(3219927094995,6373403688960,133),(3512805099765,6947439206400,141),(3775597104045,7448155545600,103),(4033477108245,7982849064960,193),(4185135110715,8248705597440,133),(4390825114065,8647291699200,129),(4293813112485,8476412313600,159),(5074821125205,9994655784960,139),(4536343116435,8941363200000,151),(322589576296455,634706988410880,103),(4857465121665,9572027351040,169),(280243837606785,552346452725760,99),(213994464527805,422385526886400,111),(6323083145535,12392729395200,111),(5731801135905,11266117632000,141),(371022511085265,730618458071040,103),(432116740080285,850055399424000,99),(153968595550185,305593440768000,91),(270357209445765,535534901637120,99),(575234616411195,1128505096857600,103),(203581024358205,403383341813760,133),(227398698746115,449063723243520,139),(6336591145755,12428196802560,139),(170876313825555,338477290905600,141),(376213881169815,742363385702400,105),(292030181798745,578965785108480,111),(454380994442895,894029023641600,105),(254495747187435,502889090457600,133),(379569391224465,749319915294720,111),(5172447126795,10214613319680,225),(186209736075285,370084513075200,91),(6925417155345,13572989337600,139),(319507910246265,629642749317120,139),(243314807005335,479983553280000,151),(7899835171215,15450675609600,129),(5660577134745,11153456455680,199),(6318171145455,12408525803520,159),(79465834336785,158714561617920,73)]

set_option maxHeartbeats 0 in
private lemma ch2_26 : T2_26.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_27 : List (ℕ × ℕ × ℕ) := [(2926356707235,5794003353600,109),(3121608710415,6180270243840,129),(3653946719085,7204751769600,99),(3933930723645,7752161894400,103),(3967700724195,7840681390080,159),(4306014729705,8481777131520,109),(4057344725655,7998744821760,129),(3993488724615,7868399616000,111),(4191810727845,8270760960000,151),(4530738733365,8925268746240,139),(4698974736105,9254310912000,139),(4455830732145,8814395842560,213),(6213098760765,12215690403840,139),(252489730771785,498004125696000,111),(331482060058305,652187502489600,109),(184241787660255,365010289459200,81),(261993222926565,516248977305600,133),(131127716795205,260326796083200,81),(399297747162795,786301244467200,99),(153335483156895,304202909767680,139),(5737248753015,11266117632000,141),(197364809873985,391159604183040,129),(246724884677895,487650027110400,129),(419871045497865,826976846868480,105),(7017438773865,13769699328000,141),(236610462513165,469826611752960,103),(400329267179595,790257797683200,111),(5702864752455,11207700725760,159),(193004181802965,381995799736320,159),(5242364744955,10348137676800,225),(7741344785655,15146669260800,133),(6474048765015,12714618470400,159),(676599799679115,1324669664102400,111),(319213111858485,627950447308800,141),(6408350763945,12601957294080,175),(453756478049745,896385072844800,129)]

set_option maxHeartbeats 0 in
private lemma ch2_27 : T2_27.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_28 : List (ℕ × ℕ × ℕ) := [(2893122323715,5737672765440,139),(2674538320155,5293287014400,81),(3267662329815,6467586048000,141),(3353622331215,6620582707200,99),(3641588335905,7204950466560,159),(3604748335305,7114344652800,111),(3738600337485,7376624640000,111),(3847278339255,7600158720000,151),(4064634342795,8047226880000,201),(4503644349945,8869832294400,129),(4943268357105,9737144524800,133),(6033732374865,11829423513600,109),(5332544363445,10488219033600,139),(5184570361035,10189577502720,133),(5439380365185,10681948569600,129),(216530127803145,427428455731200,109),(319428547479015,628611363072000,111),(4897832356365,9656672256000,181),(376176270403245,739145836154880,109),(169098627030645,335020957286400,81),(453135645656655,891141410396160,103),(184086981274755,364076413747200,129),(121996844263515,242480580249600,111),(120350096236695,239219218022400,81),(366478754245305,722547089510400,99),(175463351134305,347294766551040,133),(211682597724195,418119006412800,141),(268110426643215,531627972986880,105),(385361096552835,759924670095360,105),(401141510809845,790551521464320,109),(437472505401555,862099415654400,109),(6510810382635,12768266649600,141),(470212827934785,925630483599360,111),(279191284823685,551146124390400,141),(416461425059355,823705202073600,129),(569597939553435,1116222644275200,111),(5856900371985,11512899256320,175)]

set_option maxHeartbeats 0 in
private lemma ch2_28 : T2_28.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_29 : List (ℕ × ℕ × ℕ) := [(1981253925885,3943141171200,99),(2271061930605,4506447052800,85),(350851147607805,692872493322240,105),(2762261938605,5472114278400,103),(2814451939455,5573449728000,111),(3053297943345,6036413644800,99),(3315475947615,6569219543040,159),(3390383948835,6701651066880,129),(3502745950665,6929556480000,151),(3901231957155,7725337804800,193),(3622475952615,7145937469440,109),(4542247967595,8937786654720,109),(4799513971785,9442079539200,133),(4698203970135,9263252275200,169),(312894280989615,615954863462400,103),(4877491973055,9627165757440,195),(249332999954415,491503158558720,129),(5236067978895,10292502528000,141),(156593824444005,310281397493760,99),(163005826548435,322945944330240,109),(253056910015065,500608943493120,91),(229032317623785,452278292336640,109),(314756543019945,619155623116800,129),(402985274456895,793385039462400,99),(169279678650615,336021346805760,99),(333659761327815,658792934553600,99),(536454754630665,1053271423733760,103),(240468681810045,474950807654400,111),(143588690232195,285220544716800,85),(303450960835815,597604950835200,133),(363878999819985,718416179712000,105),(7367262013605,14420630568960,129),(194694981064545,386798007214080,91),(226911561589245,447984649728000,151),(435290270983035,857727089049600,111),(6049003992135,11901848555520,175),(6111017993145,12008250777600,159),(379166372068965,751025331302400,129),(530191340528655,1041500168755200,111),(7564356016815,14806897459200,139),(8069064025035,15794023956480,139),(5300537979945,10477489397760,253),(8770866036465,17135625830400,129),(76860397145415,153594737049600,73),(109572475678185,218111639961600,81),(6979214007285,13680285696000,151)]

set_option maxHeartbeats 0 in
private lemma ch2_29 : T2_29.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_30 : List (ℕ × ℕ × ℕ) := [(1817851540245,3621252096000,91),(1752767539185,3492496465920,85),(2801479556265,5543645184000,91),(3230665563255,6384133324800,103),(4003691575845,7886282342400,99),(4167629578515,8208171417600,109),(5153099594565,10123411415040,109),(4897061590395,9638789529600,133),(5169677594835,10179742003200,139),(222760229138655,439565313116160,103),(253134809633355,499135953254400,99),(276030256006245,544034561495040,103),(5422031598945,10652740116480,139),(5838937605735,11474749440000,141),(143678869850685,284952303820800,91),(249612291575985,492763890769920,103),(266178011845785,527034347642880,99),(276960466021395,547963843553280,103),(306141430496655,604471371356160,99),(290285494238415,574732943769600,105),(492211063527105,967290083020800,103),(310572054568815,614152433664000,103),(183499840499235,363080892303360,139),(155318468040255,308591032780800,91),(6827477621835,13376279347200,133),(7033781625195,13797516902400,141),(444137318744145,875596403404800,111),(8047495641705,15736799232000,129),(619215737595585,1215113376153600,111),(267644243869665,527689451520000,151),(109336621291365,217592544153600,103),(5332387597485,10520407941120,213),(338176267018395,664888708915200,141),(418408262325105,821385514414080,133),(716793847184805,1402591409049600,111),(8098457642535,15893273088000,159),(125276061550965,249602624409600,75)]

set_option maxHeartbeats 0 in
private lemma ch2_30 : T2_30.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_31 : List (ℕ × ℕ × ℕ) := [(2161613162865,4291854336000,81),(2988671176335,5914711756800,99),(5561945218245,10944228556800,181),(3425839183455,6759670579200,91),(3710735188095,7329930854400,141),(4190269195905,8261819596800,133),(4160183195415,8232313098240,199),(4245529196805,8360174592000,111),(4647085203345,9147014553600,111),(5311433214165,10427417763840,103),(5249419213155,10310881996800,111),(4733659204755,9334783180800,175),(4615771202835,9120190464000,201),(205962338482095,407684286535680,99),(5283803213715,10394334720000,151),(216599888655345,427830817075200,91),(179756818055295,355401155450880,103),(190609268232045,376770268385280,103),(261956069394045,518118318305280,91),(6055601226285,11886648238080,139),(186330302162355,369572918077440,103),(115941955015965,230392105574400,91),(288926633833305,568849228738560,133),(141812845437315,281590351257600,133),(510601513443645,1003115641651200,103),(6683723236515,13100885360640,133),(7012213241865,13733933875200,129),(333942658566465,659878565068800,105),(366232919092365,722547089510400,103),(136668753353535,271638614016000,81),(477249032900445,938730474823680,105),(323754556400535,637694446878720,133),(380035025317155,750511202918400,111),(215976064645185,426652047360000,151),(496790811218715,977046004408320,109),(358019440958595,704044726640640,133),(272892023572155,537581579673600,141),(359225950978245,709129679892480,133),(5884909223505,11588006707200,193),(606177983000265,1190096336056320,111),(6381635231595,12517908480000,151),(198696262363755,395275760732160,99),(216691988656845,431049707827200,105),(107253240874455,213714227865600,91),(344497318738365,677201462784000,141)]

set_option maxHeartbeats 0 in
private lemma ch2_31 : T2_31.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_32 : List (ℕ × ℕ × ℕ) := [(3418392800355,6748940943360,109),(2143114779585,4256088883200,85),(2297842782105,4558108262400,81),(2630016787515,5214603018240,109),(3411024800235,6759670579200,169),(3283926798165,6484276592640,99),(3801528806595,7510745088000,141),(4207996813215,8315467776000,181),(4529118818445,8917519564800,133),(1491046768965,2977473945600,75),(299736639626385,590457821184000,111),(226030850425965,445993606840320,129),(239677000648215,472809748561920,129),(6399976848915,12540261888000,111),(5593794835785,10994896281600,141),(5031984826635,9913885470720,175),(183109179726915,362689707663360,85),(207627428126235,410400672675840,99),(6600754852185,12939146035200,129),(147771637151385,293043542077440,99),(165584391441495,328509260513280,75),(207870572130195,411454710374400,109),(166283737452885,330040916029440,109),(5256708830295,10348137676800,169),(226921150440465,448203713126400,111),(6678732853455,13085386997760,129),(246089002752645,485474295398400,139),(117848960664045,234294116474880,75),(403723681319985,795327401594880,103),(234296518560585,463777779548160,129),(384933439013955,760013636659200,111),(410766875434695,810075584102400,111),(6857406856365,13435888435200,139),(7614468868695,14916578181120,139),(183726249736965,365309229035520,91),(6586018851945,12920269824000,151),(7446232865955,14621811240960,159),(7866822872805,15423851520000,151),(748893610941645,1465569006612480,109),(8148648877395,15933509222400,133),(127396046819535,253730404730880,75),(460510700244855,906725759385600,129)]

set_option maxHeartbeats 0 in
private lemma ch2_32 : T2_32.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_33 : List (ℕ × ℕ × ℕ) := [(2434072401345,4828336128000,91),(3102718412235,6133775155200,99),(3066492411645,6065224704000,111),(3581638420035,7068147609600,103),(3537430419315,6992146022400,139),(3694000421865,7292973219840,129),(4325806432155,8512177766400,103),(4319052432045,8512177766400,141),(4949016442305,9726414888960,109),(5408902449795,10622339481600,111),(265098364679265,522699872808960,99),(6111318461235,12017192140800,141),(4842180440565,9560105533440,199),(5330310448515,10501631078400,175),(5192160446265,10218785955840,159),(146399882746065,290123392204800,103),(262003190628855,516858231859200,111),(235311382194135,464366717337600,133),(341979761931405,672305569689600,111),(177603363254265,351441174712320,109),(239726656266045,473439816622080,99),(167742523093665,332803499212800,81),(5384956449405,10595515392000,159),(265991734693815,526475065374720,99),(304899687327495,601685788999680,91),(300594933257385,594094273597440,99),(249542674425915,492763890769920,109),(377852098515645,744148429516800,111),(6557082468495,12851719372800,133),(7280988480285,14268031303680,133),(231269420128305,459029915688960,99),(388687356692115,766310591692800,105),(302240453284185,595847376875520,139),(126992570429985,252623911034880,73),(175720225223595,348290287994880,159),(6150000461865,12070840320000,151),(7120120477665,13986080317440,159),(594692342047245,1167461871206400,111),(7522290484215,14753249280000,151),(215421465870195,428371322480640,103),(108846414134445,217395834163200,75),(105006458071905,209059503206400,99)]

set_option maxHeartbeats 0 in
private lemma ch2_33 : T2_33.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_34 : List (ℕ × ℕ × ℕ) := [(1997440011255,3969965260800,75),(2504604019515,4965437030400,99),(3491916035595,6890810572800,103),(4062322044885,8011461427200,129),(4171000046655,8226054144000,139),(4191262046985,8272350535680,159),(4569486053145,9012894105600,169),(4743862055985,9366972088320,195),(5689422071385,11179684454400,133),(6282546081045,12312257126400,109),(5622496070295,11064936960000,151),(294236884770855,579722224435200,109),(5092614061665,10014326784000,141),(4678164054915,9239408640000,201),(4931746059045,9728203161600,193),(280104446540685,551611373322240,129),(6479640084255,12703888834560,129),(246123843987255,487078972047360,91),(213995065463985,423137992273920,99),(223718983622355,441584869017600,139),(222757459606695,440054554705920,109),(313868921090595,618370372730880,129),(137482682217855,273057310310400,129),(354432831751245,698934439526400,99),(471821651663115,927881968527360,103),(308579925004455,610387672688640,105),(347087549631615,682710037954560,129),(377870440132965,746195206901760,109),(199572819229095,394653143808000,151),(5896954074765,11579065344000,151),(445527101234865,875468740608000,111),(348257219650665,687640901713920,129),(6610422086385,12956035276800,139),(126288848035545,251265717964800,75),(515665550377185,1013351515545600,111),(356373071782845,700996913971200,139),(321982317222735,633823432704000,141),(8585046118545,16785919180800,133),(398046480461565,788577268469760,133),(334101449420115,657044152934400,141)]

set_option maxHeartbeats 0 in
private lemma ch2_34 : T2_34.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_35 : List (ℕ × ℕ × ℕ) := [(1879473626355,3741960499200,91),(2269977632715,4506447052800,85),(5003505677235,9857852928000,151),(3340179650145,6596937768960,103),(3464207652165,6840142848000,103),(3572885653935,7057716019200,129),(4580459670345,9028988559360,133),(5063063678205,9960082513920,133),(295984250416335,582894173030400,103),(4970963676705,9801522339840,175),(5021925677535,9889147699200,159),(257130943783545,507256946380800,91),(6302115698385,12360540487680,129),(396478246053045,779963059814400,99),(5813985690435,11413650124800,139),(305269772567565,601435033436160,129),(6036867694065,11857241088000,141),(162242768238135,322067902464000,81),(344722343210115,680044319539200,99),(321099920825385,634624181452800,103),(181696130554965,359884205936640,133),(300125680483785,593890708561920,105),(458895031069605,902804077486080,103),(5735393689155,11266117632000,151),(179558796520155,356190379776000,151),(113042947436835,224845628958720,103),(169958906363805,337055117414400,159),(194105070757065,383986842624000,151),(477685273375635,939653223505920,109),(415423216361595,820201528903680,111),(459192821074455,904782950184960,111),(398453484085215,782319208366080,129),(440249692765935,865918172528640,129),(7107683711505,13933624320000,151),(208358466989205,414552892723200,103),(122828879596215,244474752614400,73)]

set_option maxHeartbeats 0 in
private lemma ch2_35 : T2_35.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_36 : List (ℕ × ℕ × ℕ) := [(3473339269335,6866966937600,129),(2301827250255,4573507276800,111),(2503833253545,4962456576000,91),(2414189252085,4786013675520,85),(2454713252745,4864101580800,81),(3310629266685,6550442680320,133),(3994011277815,7886282342400,141),(4242681281865,8360174592000,111),(4416443284695,8691005030400,109),(5110877296005,10052476600320,129),(4758441290265,9363395543040,133),(5401913300745,10622339481600,133),(4677393288945,9254310912000,231),(245725201214805,484418916495360,109),(279231181760505,550068193382400,109),(6847269324285,13406679982080,109),(314913178341645,619980712243200,111),(213929210696955,422884007884800,91),(381473849425695,750913415239680,103),(243828555183915,480836857374720,139),(362497565116635,712426211481600,111),(161041705835595,319135731425280,133),(258549205423665,509748010168320,139),(415891619986245,818886701445120,103),(337702402712805,666152123535360,109),(300256384102935,595048168028160,111),(5522871302715,10865544560640,169),(246073953220485,488523002204160,105),(5727947306055,11266117632000,169),(252745063329135,500010418575360,139),(5375511300315,10579420938240,175),(431565198241515,850579363307520,111),(393441323620605,772962965913600,129),(6383699316735,12517908480000,141),(7120499328735,13950016819200,139),(285465123862035,563618829312000,141),(489924671191995,964942975180800,111),(186912596256945,370333977108480,169),(7204617330105,14107682856960,139),(646397661740415,1266689394432000,111),(81704308543455,163123299440640,75)]

set_option maxHeartbeats 0 in
private lemma ch2_36 : T2_36.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_37 : List (ℕ × ℕ × ℕ) := [(1833266859645,3648076185600,73),(2594012872035,5150225203200,129),(290895261567495,574086036142080,139),(3318532883835,6556999680000,111),(3765524891115,7443684864000,151),(3810346891845,7520878632960,133),(3997616894895,7884295372800,129),(4221112898535,8328879820800,139),(5355784917015,10515043123200,109),(4596880904655,9054620467200,141),(4767572907435,9388431360000,141),(5259386915445,10327274496000,111),(4709242906485,9313323909120,225),(5713132922835,11216045998080,129),(5947066926645,11673843793920,129),(283537699447665,558765656064000,111),(6303800932455,12392729395200,141),(192200899960095,379936405094400,109),(5815670924505,11443156623360,159),(177995395728735,351987939072000,111),(298380535689405,588951698227200,91),(5412272917935,10640222208000,151),(253883340964695,500462851553280,139),(325301366127855,642264079564800,99),(283217191442445,560896780308480,105),(205024904168955,405265498767360,129),(155573957363565,308611647590400,141),(345353992454445,681709201367040,103),(221634218439465,438885024399360,129),(433041789882585,852648295403520,103),(361214840712765,709882244628480,129),(6144160929855,12070840320000,151),(345578102458095,683203452180480,111),(183169573813005,362654240256000,151),(585272040361905,1147574789222400,109),(615427422853035,1206939181916160,109),(407611751468415,806746565560320,129),(7501714951965,14683506647040,139),(6010922927685,11829423513600,181),(5718044922915,11266117632000,201)]

set_option maxHeartbeats 0 in
private lemma ch2_37 : T2_37.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_38 : List (ℕ × ℕ × ℕ) := [(2040106480035,4055802347520,85),(2528236487985,5016104755200,111),(2651650489995,5249176289280,85),(3146534498055,6236600832000,151),(3010226495835,5954947891200,109),(3260738499915,6437781504000,91),(3988328511765,7868399616000,133),(4220420515545,8336927047680,169),(5055460529145,9930874060800,103),(5613586538235,11025296916480,129),(5489558536215,10807425699840,159),(206161339804485,407457921024000,91),(257195792635665,507460809461760,109),(181423279401585,358828827033600,103),(249331680507585,493446017433600,91),(356328550250205,701966753832960,99),(213921071930865,422385526886400,133),(6705278556015,13161686630400,139),(161245397072955,320020330291200,85),(6320914549755,12392729395200,133),(370919032487835,730618458071040,109),(5799628541265,11400238080000,151),(288583473146865,571161763307520,103),(552453047444415,1083820634265600,103),(5206504531605,10255743590400,181),(326874355770495,646574561740800,105),(580917473908005,1139887005143040,105),(361720084338015,714772574208000,111),(145813120821615,289861112217600,75),(340765491996735,670518787276800,133),(340607079994155,675922798172160,129),(6067946545635,11921916948480,159),(573273173783505,1125766804377600,111),(217757957993355,430770488924160,159),(205297441790415,406172749086720,169),(6066104545605,11917048872960,169),(7674784571805,15021490176000,141),(128986450547565,256698490245120,85),(161788787081805,322331672678400,91),(89740797908385,178909425192960,75),(8186860580145,16022922854400,141)]

set_option maxHeartbeats 0 in
private lemma ch2_38 : T2_38.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_39 : List (ℕ × ℕ × ℕ) := [(4295864133795,8476412313600,159),(1941788095455,3862668902400,81),(2846824110195,5633058816000,91),(2523860104935,4999215513600,81),(2857262110365,5654518087680,103),(3764140125135,7435637637120,133),(4540850137785,8932421836800,109),(4252270133085,8401304862720,175),(4621898139105,9120190464000,181),(341019609617895,670706406881280,103),(243234582025305,480030495436800,91),(196293667260795,387851746867200,99),(433730541127845,852388201082880,103),(219955385646165,434791668326400,91),(180651403006035,357883873966080,103),(6016292161815,11802599424000,133),(552921451069065,1085606671564800,105),(328988893421955,650292380559360,103),(153474534563415,304781266944000,81),(273992912526255,539714839910400,139),(341387395623885,675460082626560,111),(6144004163895,12058918502400,141),(396587224522905,782275395686400,105),(7694354189145,15048314265600,111),(269035476445515,531412039065600,133),(7338848183355,14395594752000,141),(5526934153845,10873293742080,175),(5773762157865,11349570355200,169),(545645550950565,1072158861312000,111),(122770236063345,244474752614400,81),(92896679576805,185166988554240,85),(96346131632985,191993421312000,91)]

set_option maxHeartbeats 0 in
private lemma ch2_39 : T2_39.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_40 : List (ℕ × ℕ × ℕ) := [(1669093708035,3326187110400,73),(2754645725715,5458702233600,111),(2787187726245,5520397639680,99),(3177691732605,6292931420160,139),(3589071739305,7093481472000,141),(4023783746385,7966754611200,199),(3959313745335,7802829619200,111),(4454811753405,8762535936000,99),(4494721754055,8851949568000,111),(4946625761415,9728203161600,129),(5414493769035,10643798753280,129),(4837333759635,9535963852800,159),(4927591761105,9701379072000,151),(5110563764085,10059033600000,151),(277737620204265,547515434188800,103),(6116295780465,11998117232640,129),(159868038284565,316613670912000,91),(133996533863205,265946442854400,111),(199209474925305,394533180518400,99),(253367345807355,501404824166400,91),(210266387105385,415607079444480,103),(404135662262865,795084792606720,109),(296169900504465,585593719603200,99),(384032073935445,754333635686400,111),(511897576017945,1005782651596800,105),(322993718941335,638592159744000,105),(5488173770235,10815472926720,193),(6757311790905,13277924352000,151),(108125643441855,215032631869440,85),(166766328396915,330655336704000,151),(394261928102055,777414622279680,103),(5152315764765,10157189898240,195),(440598052856715,867056507412480,109),(6301723783485,12392729395200,169),(306652722675195,604482846105600,141),(192181630810845,382524929740800,99),(100022685309885,199466612674560,85),(105529037399565,210519925862400,69)]

set_option maxHeartbeats 0 in
private lemma ch2_40 : T2_40.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_41 : List (ℕ × ℕ × ℕ) := [(413448736031565,814185928765440,133),(5312491384395,10471329792000,201),(3439791353895,6790965350400,99),(2268279334815,4499293962240,75),(3111915348555,6156128563200,103),(3209541350145,6351944417280,129),(4154487365535,8178366873600,99),(4105981364745,8086966272000,111),(4613145373005,9079656284160,129),(4511221371345,8900232929280,159),(5236969383165,10300450406400,129),(4736559375015,9322861363200,139),(4766031375495,9388431360000,151),(5407047385935,10622339481600,133),(453996068691945,892558169395200,99),(149090417726055,295506092851200,85),(140601867587805,278746004275200,99),(214455630790635,424324461496320,103),(156124401840615,309464951685120,129),(4983387379035,9829538611200,195),(286459411963335,566703599616000,99),(5189077382385,10214613319680,169),(123442409308335,245375594956800,91),(300841134197565,592067564605440,133),(161298579924885,319989035520000,151),(381335307508545,752336731238400,103),(496929405391185,977046004408320,105),(249400213359765,494908923801600,105),(5898861393945,11579065344000,141),(341862474865665,672305569689600,133),(145743503671545,289861112217600,81),(490390305284685,964942975180800,111),(8383105434405,16385942200320,133),(110337807094905,220027277352960,73),(447450214585335,877770048798720,129)]

set_option maxHeartbeats 0 in
private lemma ch2_41 : T2_41.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_42 : List (ℕ × ℕ × ℕ) := [(1646832941715,3283268567040,73),(2981054963445,5901299712000,111),(2588708957055,5127871795200,91),(3126572965815,6175501516800,85),(295141907721765,582406123622400,141),(4386500986335,8638847078400,111),(4282734984645,8449588224000,141),(4747532992215,9346704998400,129),(5102424997995,10032209510400,133),(5585029005855,10976417464320,133),(5519331004785,10863756288000,151),(4835948993655,9562787942400,231),(337677986414535,664265048832000,111),(6619005022695,12970937548800,129),(6308935017645,12373058396160,133),(286984303588905,568091001139200,103),(437352292037895,859551127142400,109),(277239509430195,546158582323200,139),(105813776638245,210481676697600,81),(506203797159255,994926942535680,109),(468933382552245,922765670830080,105),(257589667110165,507715936358400,141),(462762682451745,911335032115200,111),(247316832942855,488112742656000,151),(405632437521285,796495044280320,129),(506532287164605,997107741020160,111),(5922115011345,11641654886400,169),(572186694233895,1123979872942080,111),(6595059022305,12950074368000,159),(5725635008145,11266117632000,181),(6528133021215,12835326873600,175),(6891621027135,13508909568000,151),(130161947034795,259064076902400,73),(7611229038855,14896311091200,141),(7725433040715,15115374489600,139)]

set_option maxHeartbeats 0 in
private lemma ch2_42 : T2_42.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_43 : List (ℕ × ℕ × ℕ) := [(7854294659835,15382721249280,139),(2374344570585,4712098406400,103),(2557316573565,5069752934400,91),(3533576589465,7001087385600,175),(3553838589795,7010028748800,99),(1613598558195,3218890752000,81),(3699356592165,7296152371200,109),(3858996594765,7628771082240,159),(3946184596185,7782562529280,129),(3984866596815,7862736752640,139),(4151874599535,8208171417600,181),(4076966598315,8047226880000,151),(5015772613605,9873450639360,159),(233149932329145,459930907054080,133),(153812535037005,304629561815040,103),(247225882558395,487585053204480,133),(224692696191405,443676402892800,99),(6592524639285,12956035276800,141),(202865609835915,401549319198720,103),(182779827508785,362326390272000,91),(127535176609035,253290936729600,81),(176235815402205,349443674173440,85),(388358082856965,765049859481600,99),(361745480423535,713952204134400,103),(356256320334135,704047856117760,105),(6808652642805,13343494348800,133),(7143282648255,13988265984000,129),(436906449647655,859813407129600,103),(408367729182855,804626121277440,105),(241675936468005,478270835159040,133),(5445572620605,10717714022400,175),(6889086644115,13494305341440,133),(277992809059485,547536794112000,141),(506076620774205,995139448934400,111),(257767648730085,509322401280000,151),(624803346707865,1225834964766720,111),(137866954777305,274303140249600,81),(441324793719615,872158449254400,129),(243986418505635,482837636413440,159)]

set_option maxHeartbeats 0 in
private lemma ch2_43 : T2_43.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_44 : List (ℕ × ℕ × ℕ) := [(1884908179635,3749411635200,75),(2234888185335,4434916147200,81),(3324738203085,6566537134080,109),(4704396225555,9270405365760,129),(4281350218665,8449588224000,151),(4332312219495,8537213583360,133),(4493180222115,8851949568000,133),(4312050219165,8512177766400,169),(5695392241695,11172233318400,103),(4476602221845,8846584750080,195),(4805706227205,9457975296000,141),(6018356246955,11802599424000,111),(5874066244605,11527602831360,129),(266738110493205,526044240691200,99),(4894122228645,9645942620160,175),(204388251477735,403682430412800,103),(6419912253495,12589439385600,129),(339254581674255,668539765555200,91),(201939005437845,399308762603520,99),(161047832771865,319512361512960,75),(146620060536885,290976696299520,133),(296186164972815,584016463134720,129),(141301592450265,280693234483200,81),(257327946339945,510033239654400,99),(342555445728015,677103058114560,103),(210800253582165,416522873733120,129),(378647594315835,746631992494080,103),(392662758544095,773832066416640,103),(412941336874365,814205003673600,105),(1450196172555,2897001676800,73),(392917568548245,775528243015680,111),(407507436785865,804119145984000,111),(5387778236685,10622339481600,199),(486613970074245,957054209126400,111),(405901212759705,796806601113600,129),(383900364401385,754333635686400,133),(6842958260385,13412044800000,151),(224037479797755,445418031421440,105),(91689163642245,183356064460800,69),(463448977696965,915766371717120,129)]

set_option maxHeartbeats 0 in
private lemma ch2_44 : T2_44.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_45 : List (ℕ × ℕ × ℕ) := [(2132885800695,4240888565760,103),(2953189814055,5841690624000,99),(3206771818185,6357309235200,159),(3279223819365,6485468774400,129),(3662359825605,7242504192000,151),(3705953826315,7317611642880,133),(4680371842185,9200662732800,99),(4043039831805,7976689459200,141),(4625725841295,9097837056000,111),(4760191843485,9373529088000,151),(5336123852865,10488219033600,139),(291800284518405,574891205898240,103),(4941935846445,9732177100800,159),(252322539875445,497809402675200,99),(5840831861085,11475345530880,139),(167962622501505,332444354457600,91),(158399572345755,313589254809600,99),(290205726492435,573034084761600,91),(311165844833805,614873405583360,99),(322720097021985,637541549568000,99),(280179106329135,552670030725120,129),(164192048440095,326093751244800,91),(339347831292795,670521767731200,105),(6597893873415,12935470141440,139),(5029123847865,9924913152000,201),(336110209240065,664738494013440,111),(234310235582085,463143836897280,133),(541279540581585,1063255945973760,109),(5126749849455,10139505868800,253),(231553989537195,458390161152000,151),(396444306222705,784942604328960,129),(289464628480365,571464875520000,151),(7968955895745,15605659238400,141)]

set_option maxHeartbeats 0 in
private lemma ch2_45 : T2_45.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def T2_46 : List (ℕ × ℕ × ℕ) := [(2652865426185,5257521561600,99),(2517785423985,4989280665600,91),(2945743430955,5836921896960,129),(3043369432545,6035420160000,151),(3079595433135,6098009702400,133),(3040913432505,6008596070400,85),(3903583446555,7696427397120,103),(3768503444355,7431266304000,111),(4690117459365,9239408640000,151),(300502428277155,591799770777600,99),(192262822514295,380294059622400,85),(5414023471155,10640222208000,141),(6136087482915,12038651412480,133),(6780173493405,13277924352000,111),(5035799464995,9924913152000,181),(5223683468055,10300450406400,193),(159187869975615,315779888793600,91),(241156871310615,477528403968000,91),(5926099479495,11641654886400,141),(140086329664515,278092340951040,103),(289901104104495,573787394611200,99),(515209021774005,1011565925314560,103),(279121719928935,552737190297600,103),(487227813318285,957888239616000,105),(304837882347765,603469590958080,105),(199499426632155,394226491760640,133),(279302849931885,553948745011200,111),(5809439477595,11435109396480,175),(263122721668365,519652060139520,133),(5868997478565,11537338982400,159),(102914769059115,204792982732800,81),(240541029300585,474920506368000,151),(6694213492005,13122940723200,141),(329439634748445,654118836940800,129),(556510346446665,1093602038538240,111),(260027547617955,514318387968000,151),(6977267496615,13680285696000,151),(387956291701485,761946312314880,133),(6702809492145,13143803904000,151),(95202314933505,189968202547200,81)]

set_option maxHeartbeats 0 in
private lemma ch2_46 : T2_46.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  decide +kernel

private def CH : List (List (ℕ × ℕ × ℕ)) := [T2_0, T2_1, T2_2, T2_3, T2_4, T2_5, T2_6, T2_7, T2_8, T2_9, T2_10, T2_11, T2_12, T2_13, T2_14, T2_15, T2_16, T2_17, T2_18, T2_19, T2_20, T2_21, T2_22, T2_23, T2_24, T2_25, T2_26, T2_27, T2_28, T2_29, T2_30, T2_31, T2_32, T2_33, T2_34, T2_35, T2_36, T2_37, T2_38, T2_39, T2_40, T2_41, T2_42, T2_43, T2_44, T2_45, T2_46]

private lemma CH_all : ∀ L ∈ CH, L.all (fun x => srch (10^21) 2 x.1 x.2.1 x.2.2) = true := by
  intro L hL
  simp only [CH, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [ch2_0, ch2_1, ch2_2, ch2_3, ch2_4, ch2_5, ch2_6, ch2_7, ch2_8, ch2_9, ch2_10, ch2_11, ch2_12, ch2_13, ch2_14, ch2_15, ch2_16, ch2_17, ch2_18, ch2_19, ch2_20, ch2_21, ch2_22, ch2_23, ch2_24, ch2_25, ch2_26, ch2_27, ch2_28, ch2_29, ch2_30, ch2_31, ch2_32, ch2_33, ch2_34, ch2_35, ch2_36, ch2_37, ch2_38, ch2_39, ch2_40, ch2_41, ch2_42, ch2_43, ch2_44, ch2_45, ch2_46]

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
  (pickB CH (c % 47)).any (fun x => x.1 == c && x.2.1 == sc && x.2.2 == p0)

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
private lemma tupc_ok : step (10^21) (step (10^21) (step (10^21) g2 2) 3) 4 6531915 (sig 6531915) 49 = true := by
  rw [sigB]; decide +kernel

private lemma excl {R : ℕ} (hR : Rest 5 49 R)
    (top : 6531915 * R < 10^21)
    (eqn : sig (6531915 * R) = 2*(6531915 * R) + 30)
    (defi : ∀ d ∈ (6531915 * R).properDivisors, sig d < 2*d) : False := by
  have cpR : ∀ q, q.Prime → q < 49 → Nat.Coprime q R := fun q hq hlt =>
    (Nat.Prime.coprime_iff_not_dvd hq).mpr (rest_ndvd 5 49 R hR q hq hlt)
  have cop : Nat.Coprime 6531915 R := by
    rw [show (6531915:ℕ) = 3*5*13*19*41*43 by norm_num]
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (cpR 3 (by norm_num) (by norm_num)) (cpR 5 (by norm_num) (by norm_num))) (cpR 13 (by norm_num) (by norm_num))) (cpR 19 (by norm_num) (by norm_num))) (cpR 41 (by norm_num) (by norm_num))) (cpR 43 (by norm_num) (by norm_num))
  exact step_good rfl (step_good rfl (step_good rfl g2_good)) _ 49 R tupc_ok le_rfl (by norm_num) (by norm_num) cop hR top eqn defi

private def start : Finset ℕ := {1,3,5,13,15,19,39,41}
private lemma initial : band start 31 := by
  intro i lo hi
  change i+31 ≤ 136 at hi
  have u : i ≤ 105 := by omega
  interval_cases i
  · exact ⟨{3,13,15},by decide,by decide⟩
  · exact ⟨{13,19},by decide,by decide⟩
  · exact ⟨{1,13,19},by decide,by decide⟩
  · exact ⟨{15,19},by decide,by decide⟩
  · exact ⟨{1,15,19},by decide,by decide⟩
  · exact ⟨{1,3,13,19},by decide,by decide⟩
  · exact ⟨{3,15,19},by decide,by decide⟩
  · exact ⟨{1,3,15,19},by decide,by decide⟩
  · exact ⟨{39},by decide,by decide⟩
  · exact ⟨{1,39},by decide,by decide⟩
  · exact ⟨{41},by decide,by decide⟩
  · exact ⟨{1,41},by decide,by decide⟩
  · exact ⟨{1,3,39},by decide,by decide⟩
  · exact ⟨{3,41},by decide,by decide⟩
  · exact ⟨{1,3,41},by decide,by decide⟩
  · exact ⟨{5,41},by decide,by decide⟩
  · exact ⟨{1,5,41},by decide,by decide⟩
  · exact ⟨{1,3,5,39},by decide,by decide⟩
  · exact ⟨{3,5,41},by decide,by decide⟩
  · exact ⟨{1,3,5,41},by decide,by decide⟩
  · exact ⟨{1,3,13,15,19},by decide,by decide⟩
  · exact ⟨{13,39},by decide,by decide⟩
  · exact ⟨{1,13,39},by decide,by decide⟩
  · exact ⟨{13,41},by decide,by decide⟩
  · exact ⟨{1,13,41},by decide,by decide⟩
  · exact ⟨{15,41},by decide,by decide⟩
  · exact ⟨{1,15,41},by decide,by decide⟩
  · exact ⟨{19,39},by decide,by decide⟩
  · exact ⟨{1,19,39},by decide,by decide⟩
  · exact ⟨{19,41},by decide,by decide⟩
  · exact ⟨{1,19,41},by decide,by decide⟩
  · exact ⟨{1,3,19,39},by decide,by decide⟩
  · exact ⟨{3,19,41},by decide,by decide⟩
  · exact ⟨{1,3,19,41},by decide,by decide⟩
  · exact ⟨{5,19,41},by decide,by decide⟩
  · exact ⟨{1,5,19,41},by decide,by decide⟩
  · exact ⟨{13,15,39},by decide,by decide⟩
  · exact ⟨{1,13,15,39},by decide,by decide⟩
  · exact ⟨{13,15,41},by decide,by decide⟩
  · exact ⟨{1,13,15,41},by decide,by decide⟩
  · exact ⟨{13,19,39},by decide,by decide⟩
  · exact ⟨{1,13,19,39},by decide,by decide⟩
  · exact ⟨{13,19,41},by decide,by decide⟩
  · exact ⟨{1,13,19,41},by decide,by decide⟩
  · exact ⟨{15,19,41},by decide,by decide⟩
  · exact ⟨{1,15,19,41},by decide,by decide⟩
  · exact ⟨{1,3,13,19,41},by decide,by decide⟩
  · exact ⟨{3,15,19,41},by decide,by decide⟩
  · exact ⟨{1,3,15,19,41},by decide,by decide⟩
  · exact ⟨{39,41},by decide,by decide⟩
  · exact ⟨{1,39,41},by decide,by decide⟩
  · exact ⟨{1,3,5,13,19,41},by decide,by decide⟩
  · exact ⟨{3,39,41},by decide,by decide⟩
  · exact ⟨{1,3,39,41},by decide,by decide⟩
  · exact ⟨{5,39,41},by decide,by decide⟩
  · exact ⟨{1,5,39,41},by decide,by decide⟩
  · exact ⟨{1,13,15,19,39},by decide,by decide⟩
  · exact ⟨{3,5,39,41},by decide,by decide⟩
  · exact ⟨{1,3,5,39,41},by decide,by decide⟩
  · exact ⟨{1,3,13,15,19,39},by decide,by decide⟩
  · exact ⟨{3,13,15,19,41},by decide,by decide⟩
  · exact ⟨{1,3,13,15,19,41},by decide,by decide⟩
  · exact ⟨{13,39,41},by decide,by decide⟩
  · exact ⟨{1,13,39,41},by decide,by decide⟩
  · exact ⟨{15,39,41},by decide,by decide⟩
  · exact ⟨{1,15,39,41},by decide,by decide⟩
  · exact ⟨{1,3,13,39,41},by decide,by decide⟩
  · exact ⟨{3,15,39,41},by decide,by decide⟩
  · exact ⟨{19,39,41},by decide,by decide⟩
  · exact ⟨{1,19,39,41},by decide,by decide⟩
  · exact ⟨{1,5,15,39,41},by decide,by decide⟩
  · exact ⟨{3,19,39,41},by decide,by decide⟩
  · exact ⟨{1,3,19,39,41},by decide,by decide⟩
  · exact ⟨{5,19,39,41},by decide,by decide⟩
  · exact ⟨{1,5,19,39,41},by decide,by decide⟩

private lemma cA {x : ℕ} (X : x.Prime) (hx : 49 ≤ x) : Nat.Coprime 6531915 x := by
  rw [show (6531915:ℕ) = 3*5*13*19*41*43 by norm_num]
  exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (cop_small X (i := 3) (by norm_num) (by omega)) (cop_small X (i := 5) (by norm_num) (by omega))) (cop_small X (i := 13) (by norm_num) (by omega))) (cop_small X (i := 19) (by norm_num) (by omega))) (cop_small X (i := 41) (by norm_num) (by omega))) (cop_small X (i := 43) (by norm_num) (by omega))

private lemma smallEc0 {E y z : ℕ} (h : 60*y + 30 + E = 60*z) (pos : 0 < E) (lo : E < 31) :
    E = 30 := by
  omega

private lemma smallEc {E u X : ℕ} (h : 2*(6531915*(2*u+1)) + E = 12418560 * X) (pos : 0 < E) (lo : E < 31) :
    E = 30 := by
  have e1 : 2*(6531915*(2*u+1)) = 60*(435461*u + 217730) + 30 := by ring
  have e2 : 12418560 * X = 60*(206976*X) := by ring
  rw [e1, e2] at h
  exact smallEc0 h pos lo

set_option maxHeartbeats 4000000 in
private lemma boxH (e f g k l h p q r t v s : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (T : t.Prime) (V : v.Prime) (Sp : s.Prime) (oP : Odd p) (oQ : Odd q) (oR : Odd r) (oT : Odd t)
    (oV : Odd v) (oS : Odd s)
    (hp : 49 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (ht : r+2 ≤ t) (hv : t+2 ≤ v) (hs : v+2 ≤ s)
    (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hk : 0 < k) (hl : 0 < l) (hh : 0 < h) :
    let n := 3*5*13*19*41*43*p^e*q^f*r^g*t^k*v^l*s^h
    n < 10^21 → n.Weird → (∀ x ∈ n.properDivisors, x.Deficient) → False := by
  intro n top hw hdef
  have shbig : s ≤ s^h := Nat.le_self_pow (by omega) s
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have hqf : q ≤ q^f := Nat.le_self_pow (by omega) q
  have hrg : r ≤ r^g := Nat.le_self_pow (by omega) r
  have htk : t ≤ t^k := Nat.le_self_pow (by omega) t
  have hvl : v ≤ v^l := Nat.le_self_pow (by omega) v
  set M := p^e*q^f*r^g*t^k*v^l with hM
  have en : n = 6531915 * M * s^h := by simp only [n, hM]; ring
  rw [en] at top hw hdef
  have Mpqrt : p*q*r*t*v ≤ M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hpe hqf) hrg) htk) hvl
    simpa [hM] using this
  have top' : 6531915 * M * s < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ shbig) top
  have tW : v ≤ 4584 := by
    by_contra hc
    push Not at hc
    have k1 : 49*51*53*55*v ≤ p*q*r*t*v :=
      Nat.mul_le_mul_right v (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega)) (by omega))
    have k2 : 6531915*(49*51*53*55*v)*v ≤ 6531915 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (k1.trans Mpqrt)) (by omega)
    have k3 : 6531915*(49*51*53*55*4585)*4585 ≤ 6531915*(49*51*53*55*v)*v :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)) hc
    omega
  have M4 : 415221345 ≤ M := by
    have : 49*51*53*55*57 ≤ p*q*r*t*v :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp (by omega)) (by omega)) (by omega)) (by omega)
    omega
  have Mpos : 0 < M := by omega
  have big : (s+2)*31 ≤ 5886645*M := by
    by_contra hc
    push Not at hc
    have k1 : 5886645*415221345 ≤ 5886645*M := Nat.mul_le_mul_left _ M4
    have k2 : 78847117885078 ≤ s := by omega
    have k3 : 6531915 * 415221345 * 78847117885078 ≤ 6531915 * M * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ M4) k2
    omega
  have mx : bounded 4585 M := by
    have hp' : p ≤ 4585 := by omega
    have hq' : q ≤ 4585 := by omega
    have hr' : r ≤ 4585 := by omega
    have ht' : t ≤ 4585 := by omega
    have hv' : v ≤ 4585 := by omega
    exact bound_prod (bound_prod (bound_prod (bound_prod
      (bound_pwr P hp' e) (bound_pwr Q hq' f)) (bound_pwr R hr' g)) (bound_pwr T ht' k)) (bound_pwr V hv' l)
  have cps {i : ℕ} (lo : 0 < i) (hi : i < 59) : i.Coprime s := cop_small Sp lo (by omega)
  have cop : Nat.Coprime (6531915 * M) s := by
    change Nat.Coprime (3*5*13*19*41*43 * (p^e*q^f*r^g*t^k*v^l)) s
    have cpS : Nat.Coprime p s := (Nat.coprime_primes P Sp).mpr (by omega)
    have cqS : Nat.Coprime q s := (Nat.coprime_primes Q Sp).mpr (by omega)
    have crS : Nat.Coprime r s := (Nat.coprime_primes R Sp).mpr (by omega)
    have ctS : Nat.Coprime t s := (Nat.coprime_primes T Sp).mpr (by omega)
    have cvS : Nat.Coprime v s := (Nat.coprime_primes V Sp).mpr (by omega)
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (cps (i := 3) (by norm_num) (by norm_num)) (cps (i := 5) (by norm_num) (by norm_num))) (cps (i := 13) (by norm_num) (by norm_num))) (cps (i := 19) (by norm_num) (by norm_num))) (cps (i := 41) (by norm_num) (by norm_num))) (cps (i := 43) (by norm_num) (by norm_num))) (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ cpS) (Nat.Coprime.pow_left _ cqS)) (Nat.Coprime.pow_left _ crS)) (Nat.Coprime.pow_left _ ctS)) (Nat.Coprime.pow_left _ cvS))
  have oddM : Odd M := by
    rw [hM]
    exact ((((oP.pow).mul oQ.pow).mul oR.pow).mul oT.pow).mul oV.pow
  have oddm : Odd (6531915 * M) := (show Odd 6531915 by decide).mul oddM
  -- small excess: n = A·R'' with R'' odd and coprime to A fixes E mod gcd(σA, 4A)
  have small : ∀ E : ℕ, 0 < E → E < 31 → 2*(6531915*M*s^h)+E = sig (6531915*M*s^h) →
      hits start E := by
    intro E pos lo hE
    have hE0 := hE
    have cR : Nat.Coprime 6531915 (1 * M * s^h) := by
      rw [hM]
      refine Nat.Coprime.mul_right (Nat.Coprime.mul_right (by norm_num) ?_)
        (Nat.Coprime.pow_right _ (cA Sp (by omega)))
      exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (cA P hp)) (Nat.Coprime.pow_right _ (cA Q (by omega)))) (Nat.Coprime.pow_right _ (cA R (by omega)))) (Nat.Coprime.pow_right _ (cA T (by omega)))) (Nat.Coprime.pow_right _ (cA V (by omega)))
    have e3 : 6531915*M*s^h = 6531915 * (1 * M * s^h) := by ring
    rw [e3, sig_mul cR, sigA] at hE
    have oR' : Odd (1 * M * s^h) := ((show Odd 1 by decide).mul oddM).mul oS.pow
    obtain ⟨u,hu⟩ := oR'
    rw [hu] at hE
    have h3 : E = 30 := smallEc hE pos lo
    exfalso
    subst h3
    have eN : 6531915*M*s^h = 6531915 * (p^e*(q^f*(r^g*(t^k*(v^l*s^h))))) := by
      rw [hM]; ring
    rw [eN] at hE0 top hdef
    exact excl
      (rest_succ P hp he (rest_succ Q hq hf (rest_succ R hr hg (rest_succ T ht hk (rest_succ V hv hl
        (rest_zero Sp hs hh))))))
      top hE0.symm (fun d hd => deficient_sig (hdef d hd))
  exact concludeTop (B := 6531915) (K := 41) (L := 31) (S := 5886645) (W := 4585)
    Sp cop hh (by omega) mx Mpos oddm (by norm_num) (by norm_num) (by rw [sigB])
    (by norm_num) (by norm_num) big chainB certB start (by decide) initial (by decide)
    small hw hdef

private lemma caseH :
  let fitsBox := fun (b : List (ℕ × ℕ × Bool) × ℕ × ℕ) (xs ys : List (ℕ × ℕ)) => List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) => x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) b.1 xs ∧ (ys.foldr (fun (x : ℕ × ℕ) (rest : ℕ → Prop) p => p ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2)) (fun _ => True)) b.2.1 ∧ ys.length = b.2.2
  let closed := fun (b : List (ℕ × ℕ × Bool) × ℕ × ℕ) => ∀ (xs ys : List (ℕ × ℕ)), fitsBox b xs ys → ((∀ x ∈ xs ++ ys, Nat.Prime x.1) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) → let n := ((xs ++ ys).map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod; n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closed ([(3,1,true),(5,1,true),(13,1,true),(19,1,true),(41,1,true),(43,1,true)],49,6) := by
  intro fitsBox closed xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  change List.Forall₂ _ [(3,1,true),(5,1,true),(13,1,true),(19,1,true),(41,1,true),(43,1,true)] xs at hs0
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
  have en : n = 3*5*13*19*41*43*p^a*q^b*r^c*t^d*v^l*s^k := by simp [n]; ring
  rw [en] at top hw hdd
  exact boxH a b c d l k p q r t v s P Q R T V S oP oQ oR oT oV oS hp hq hr ht hv hs
    ha hb hc hd hl hk top hw hdd


theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := caseH
