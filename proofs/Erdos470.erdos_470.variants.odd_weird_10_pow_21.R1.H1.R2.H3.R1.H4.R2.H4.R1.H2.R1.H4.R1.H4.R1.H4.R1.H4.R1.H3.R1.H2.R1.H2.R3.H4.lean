import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Credit: @para1lel
/- A second factor of 61 would bound the first three large primes tightly enough
   to make their prefix abundant. At 3³·7·11·17²·61, size forces four first powers.
   Their excess is a positive multiple of six, and reduction modulo nine excludes six.
   Subset sums from seven onwards therefore give a complementary divisor sum. -/
namespace Tail61
open Finset ArithmeticFunction

private def Covers (n u : ℕ) : Prop :=
  ∀ t, 7 ≤ t → t ≤ u → ∃ s ⊆ n.properDivisors, ∑ i ∈ s, i = t

private def reachable : List ℕ → ℕ → Bool
  | [], t => t == 0
  | d :: ds, t => reachable ds t || (decide (d ≤ t) && reachable ds (t-d))

private lemma reachable_sound {ds : List ℕ} {t : ℕ} (nd : ds.Nodup)
    (h : reachable ds t = true) : ∃ s : Finset ℕ, (∀ i ∈ s, i ∈ ds) ∧ ∑ i ∈ s, i = t := by
  induction ds generalizing t with
  | nil => simp [reachable] at h; exact ⟨∅, by simp, by simp [h]⟩
  | cons d ds ih =>
    obtain ⟨hd, hn⟩ := List.nodup_cons.mp nd
    simp only [reachable, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨hle,h⟩
    · obtain ⟨s,hs,he⟩ := ih hn h
      exact ⟨s,fun i hi => List.mem_cons_of_mem _ (hs i hi),he⟩
    · obtain ⟨s,hs,he⟩ := ih hn h
      refine ⟨insert d s, ?_, ?_⟩
      · intro i hi
        rcases mem_insert.mp hi with rfl|hi
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hs i hi)
      · rw [sum_insert (fun hm => hd (hs d hm)), he, Nat.add_sub_of_le hle]

private def initial : List ℕ := [1,3,7,9,11,17,21]

private def Window (b u : ℕ) : Prop := ∀ t, 7 ≤ t → t ≤ u →
  ∃ s : Finset ℕ, (∀ i ∈ s, i ∣ 36650691 ∧ i ≤ b) ∧ ∑ i ∈ s, i = t

set_option maxHeartbeats 2000000 in
private lemma start : Window 21 62 := by
  have cert : ∀ t : Fin 63, 7 ≤ t.val → reachable initial t.val = true := by decide +kernel
  have sound : ∀ i ∈ initial, i ∣ 36650691 ∧ i ≤ 21 := by decide
  intro t ht hu
  obtain ⟨s,hs,he⟩ := reachable_sound (ds := initial) (by decide) (cert ⟨t,by omega⟩ ht)
  exact ⟨s,fun i hi => sound i (hs i hi),he⟩

/-- The next weight must make the original and translated intervals touch or overlap. -/
private def certificate : List ℕ → ℕ → ℕ → Bool
  | [], b, u => decide (b < 36650691 ∧ 36439862 ≤ u)
  | d :: ds, b, u => decide (b < d ∧ d ∣ 36650691 ∧ d + 6 ≤ u) && certificate ds d (u+d)

private lemma extend {ds : List ℕ} {b u : ℕ} (w : Window b u)
    (h : certificate ds b u = true) : Covers 36650691 36439862 := by
  induction ds generalizing b u with
  | nil =>
    simp only [certificate, decide_eq_true_eq] at h
    intro t lo hi
    obtain ⟨s,hs,he⟩ := w t lo (hi.trans h.2)
    refine ⟨s,?_,he⟩
    intro i hi
    exact Nat.mem_properDivisors.mpr ⟨(hs i hi).1,lt_of_le_of_lt (hs i hi).2 h.1⟩
  | cons d ds ih =>
    simp only [certificate, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hbd,hd,hdu⟩,hc⟩ := h
    apply ih _ hc
    intro t lo hi
    by_cases ht : t ≤ u
    · obtain ⟨s,hs,he⟩ := w t lo ht
      exact ⟨s,fun i hi => ⟨(hs i hi).1,(hs i hi).2.trans hbd.le⟩,he⟩
    obtain ⟨s,hs,he⟩ := w (t-d) (by omega) (by omega)
    refine ⟨insert d s,?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact ⟨hd,le_rfl⟩
      · exact ⟨(hs i hi).1,(hs i hi).2.trans hbd.le⟩
    · rw [sum_insert (fun hm => hbd.not_ge (hs d hm).2),he]
      omega

private lemma regular : Covers 36650691 36439862 := by
  exact extend (ds := [27,33,51,61,63,77,99,119,153,183,187,189,231,289,
    297,357,427,459,549,561,671,693,867,1037,1071,1281,1309,1647,
    1683,2013,2023,2079,2601,3111,3179,3213,3843,3927,4697,5049,6039,6069,
    7259,7803,9333,9537,11407,11529,11781,14091,17629,18117,18207,21777,22253,27999,
    28611,34221,35343,42273,52887,54621,65331,66759,79849,85833,102663,123403,126819,158661,
    193919,195993,200277,239547,307989,370209,475983,581757,600831,718641,1110627,1357433,1745271,2155923,
    3331881,4072299,5235813,12216897])
    start (by decide +kernel)

/-- A subset and a scaled subset are disjoint because the scale does not divide the base. -/
private lemma attach {n p a b : ℕ} (hp : 0 < p) (fresh : ¬ p ∣ n)
    (ha : ∃ s ⊆ n.properDivisors, ∑ i ∈ s, i = a)
    (hb : ∃ s ⊆ n.properDivisors, ∑ i ∈ s, i = b) :
    ∃ s ⊆ (n*p).properDivisors, ∑ i ∈ s, i = a + b*p := by
  obtain ⟨s,hs,he⟩ := ha
  obtain ⟨t,ht,hf⟩ := hb
  have dis : Disjoint s (t.image (· * p)) := by
    refine disjoint_left.mpr ?_
    intro i hi him
    obtain ⟨j,_,rfl⟩ := mem_image.mp him
    exact fresh ((Nat.dvd_mul_left p j).trans (Nat.mem_properDivisors.mp (hs hi)).1)
  refine ⟨s ∪ t.image (· * p), ?_, ?_⟩
  · intro i hi
    apply Nat.mem_properDivisors.mpr
    rcases mem_union.mp hi with hi|hi
    · obtain ⟨hd,hl⟩ := Nat.mem_properDivisors.mp (hs hi)
      exact ⟨hd.trans (Nat.dvd_mul_right _ _),lt_of_lt_of_le hl (Nat.le_mul_of_pos_right n hp)⟩
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      obtain ⟨hd,hl⟩ := Nat.mem_properDivisors.mp (ht hj)
      exact ⟨mul_dvd_mul_right hd p, Nat.mul_lt_mul_of_pos_right hl hp⟩
  · rw [sum_union dis, sum_image (fun _ _ _ _ h => Nat.mul_right_cancel hp h),
        ← sum_mul, he, hf]

private lemma lift {n p u : ℕ} (h : Covers n u) (hp : 0 < p) (fresh : ¬ p ∣ n)
    (wide : 7*p + 7 ≤ u) : Covers (n*p) (u*(p+1)) := by
  have step : ∀ k : ℕ, 7 ≤ k → k ≤ u → Covers (n*p) (u+k*p) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro h7 t lo hi
      by_cases ht : t ≤ u
      · simpa using attach (b := 0) hp fresh (h t lo ht) ⟨∅,by simp,by simp⟩
      · have ht' := attach hp fresh (h (t-7*p) (by omega) (by omega)) (h 7 le_rfl h7)
        rwa [Nat.sub_add_cancel (by omega : 7*p ≤ t)] at ht'
    | succ k hk ih =>
      intro hku t lo hi
      by_cases ht : t ≤ u+k*p
      · exact ih (by omega) t lo ht
      · rw [Nat.succ_mul] at hi
        have ht' := attach hp fresh (h (t-(k+1)*p) (by rw [Nat.succ_mul]; omega)
          (by rw [Nat.succ_mul]; omega)) (h (k+1) (by omega) hku)
        rwa [Nat.sub_add_cancel (by rw [Nat.succ_mul]; omega : (k+1)*p ≤ t)] at ht'
  rw [mul_add,mul_one,add_comm]
  exact step u (by omega) le_rfl

private lemma append_prime {n p : ℕ} (hp : p.Prime) (hc : ¬ p ∣ n) :
    sigma 1 (n*p) = sigma 1 n * (p+1) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (hp.coprime_iff_not_dvd.mpr hc).symm.gcd_eq_one,
      sigma_one_apply p, hp.divisors]
  simp [Ne.symm hp.ne_one,add_comm]

private lemma sigma_mul {n p s t F S : ℕ} (hn : sigma 1 n = s) (hp : sigma 1 p = t)
    (cop : Nat.Coprime n p) (factor : F = n*p) (value : S = s*t) : sigma 1 F = S := by
  rw [factor,isMultiplicative_sigma.map_mul_of_coprime cop.gcd_eq_one,hn,hp,value]

private lemma sumBase : sigma 1 (3^3*7*11*17^2) = 1178880 := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^3*7*11) (17^2)),
    append_prime (p := 11) (by decide) (by decide), append_prime (p := 7) (by decide) (by decide),
    sigma_one_apply_prime_pow Nat.prime_three, sigma_one_apply_prime_pow (by decide : Nat.Prime 17)]
  decide

private lemma sum36650691 : sigma 1 36650691 = 73090560 := by
  have hs : sigma 1 61 = 62 := by
    rw [sigma_one_apply 61,(by decide : Nat.Prime 61).divisors]
    decide
  exact sigma_mul sumBase hs (by decide) (by decide) (by decide)

private lemma sum2235692151 : sigma 1 2235692151 = 4459703040 := by
  have hs : sigma 1 (61^2) = 3783 := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 61)]
    decide
  exact sigma_mul sumBase hs (by decide) (by decide) (by decide)

private lemma no_six {a b c d : ℕ}
    (pa : a.Prime) (pb : b.Prime) (pc : c.Prime) (pd : d.Prime)
    (ha : 501 ≤ a) (ab : a < b) (bc : b < c) (cd : c < d)
    (he : 73090560*(a+1)*(b+1)*(c+1)*(d+1) = 2*(36650691*a*b*c*d)+6) : False := by
  have eq : 24363520*(a+1)*(b+1)*(c+1)*(d+1) = 2*(12216897*a*b*c*d)+2 := by
    apply Nat.mul_left_cancel (by decide : 0 < 3)
    convert he using 1 <;> ring
  let M := 24363520*(a+1)*(b+1)*(c+1)*(d+1)
  have mt : 3 ∣ 2*(12216897*a*b*c*d) := by
    apply dvd_mul_of_dvd_right
    repeat apply dvd_mul_of_dvd_left
    decide
  have mod3 {p : ℕ} (pp : p.Prime) (ph : 501 ≤ p) (div : p+1 ∣ M) :
      p = 6*(p/6)+1 := by
    have odd := pp.eq_two_or_odd
    have nd : ¬3 ∣ p := by rw [Nat.dvd_prime pp]; omega
    have ne : ¬3 ∣ p+1 := by
      intro h
      have h' := h.trans div
      unfold M at h'
      omega
    have cases : p = 6*(p/6)+1 ∨ p = 6*(p/6)+3 ∨ p = 6*(p/6)+5 := by omega
    rcases cases with h|h|h <;> omega
  have ha' : a+1 ∣ M := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (Nat.dvd_mul_left _ _) _) _) _
  have hb' : b+1 ∣ M := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_mul_left _ _) _) _
  have hc' : c+1 ∣ M := dvd_mul_of_dvd_left (Nat.dvd_mul_left _ _) _
  have hd' : d+1 ∣ M := Nat.dvd_mul_left _ _
  have ra := mod3 pa ha ha'
  have rb := mod3 pb (by omega) hb'
  have rc := mod3 pc (by omega) hc'
  have rd := mod3 pd (by omega) hd'
  have aux {x y p : ℕ} (h : x % 3 = y % 3) (res : p = 6*(p/6)+1) :
      x*(p+1) % 3 = y*2 % 3 := by
    rw [Nat.mul_mod x,Nat.mul_mod y,h,show (p+1)%3 = 2%3 by omega]
  have h := aux (aux (aux (aux (show 24363520 % 3 = 1 % 3 by decide) ra) rb) rc) rd
  rw [eq] at h
  omega

private lemma fresh {p : ℕ} (hp : p.Prime) (h : 501 ≤ p) : ¬ p ∣ 36650691 := by
  change ¬ p ∣ 27*7*11*289*61
  simp only [hp.dvd_mul]
  intro he
  rcases he with (((a|a)|a)|a)|a <;> exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) a

private lemma sigma_three {F a b c : ℕ} (pa : a.Prime) (pb : b.Prime) (pc : c.Prime)
    (ab : a < b) (bc : b < c) (fa : ¬ a ∣ F) (fb : ¬ b ∣ F) (fc : ¬ c ∣ F) :
    sigma 1 (F*a*b*c) = sigma 1 F*(a+1)*(b+1)*(c+1) := by
  have h₁ : ¬ b ∣ F*a := by
    rw [pb.dvd_mul]
    exact not_or_intro fb (Nat.not_dvd_of_pos_of_lt pa.pos ab)
  have h₂ : ¬ c ∣ F*a*b := by
    rw [pc.dvd_mul,pc.dvd_mul]
    exact not_or_intro (not_or_intro fc (Nat.not_dvd_of_pos_of_lt pa.pos (ab.trans bc)))
      (Nat.not_dvd_of_pos_of_lt pb.pos bc)
  rw [append_prime pc h₂,append_prime pb h₁,append_prime pa fa]

private lemma excess_power {n F a b c d : ℕ} (pa : a.Prime) (pb : b.Prime) (pc : c.Prime)
    (ha : 501 ≤ a) (ab : a < b) (bc : b < c) (cd : c < d)
    (which : F = 2235692151) (dv : F*a*b*c*d ∣ n)
    (pos : 0 < n) (bound : n < 10^21) (primitive : ∀ k ∈ n.properDivisors, k.Deficient) :
    False := by
  have Fmin : 2235692151 ≤ F := by omega
  have fit := Nat.le_of_dvd pos dv
  have lim := lt_of_le_of_lt (Nat.mul_le_mul_right d (Nat.mul_le_mul_right c
    (Nat.mul_le_mul_right b (Nat.mul_le_mul_right a Fmin)))) (fit.trans_lt bound)
  have amax : a ≤ 820 := by
    by_contra! high
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 2235692151 high.le) (by omega : 820 ≤ b))
      (by omega : 820 ≤ c)) (by omega : 820 ≤ d)) lim
    norm_num at h
  have bmax : b ≤ 970 := by
    by_contra! high
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 2235692151 ha) high.le) (by omega : 970 ≤ c))
      (by omega : 970 ≤ d)) lim
    norm_num at h
  have cmax : c ≤ 1340 := by
    by_contra! high
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 2235692151 ha) (ha.trans ab.le)) high.le) (by omega : 1340 ≤ d)) lim
    norm_num at h
  have free {p : ℕ} (hp : p.Prime) (h : 501 ≤ p) : ¬ p ∣ F := by
    rw [which]
    change ¬ p ∣ 36650691*61
    rw [hp.dvd_mul]
    exact not_or_intro (fresh hp h) (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have sg := sigma_three pa pb pc ab bc (free pa ha) (free pb (by omega)) (free pc (by omega))
  have fp := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (show 0 < F by omega) pa.pos) pb.pos) pc.pos
  have sub : F*a*b*c < n := by
    apply lt_of_lt_of_le _ fit
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < d by omega) fp
  have de := primitive _ (Nat.mem_properDivisors.mpr ⟨(Nat.dvd_mul_right _ d).trans dv,sub⟩)
  unfold Nat.Deficient at de
  have low : sigma 1 F*(a+1)*(b+1)*(c+1) < 2*(F*a*b*c) := by
    rw [← sg,sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have est := Nat.mul_le_mul (Nat.mul_le_mul (show 821*a ≤ 820*(a+1) by omega)
    (show 971*b ≤ 970*(b+1) by omega)) (show 1341*c ≤ 1340*(c+1) by omega)
  rw [which,sum2235692151] at low
  nlinarith only [est,low,Nat.zero_le (a*b*c)]

private lemma exponents {a b c d i j k l : ℕ} (ha : 501 ≤ a) (ab : a < b)
    (bc : b < c) (cd : c < d) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (bound : 36650691*a^i*b^j*c^k*d^l < 10^21) : i = 1 ∧ j = 1 ∧ k = 1 ∧ l = 1 := by
  have hb := ha.trans ab.le
  have hc := hb.trans bc.le
  have hd := hc.trans cd.le
  have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul_left 36650691 (Nat.pow_le_pow_left ha i)) (Nat.pow_le_pow_left hb j))
    (Nat.pow_le_pow_left hc k)) (Nat.pow_le_pow_left hd l)) bound
  rw [mul_assoc 36650691,mul_assoc 36650691,mul_assoc 36650691,← pow_add,← pow_add,← pow_add] at h
  have upper : i+j+k+l < 5 := by
    by_contra! h₀
    have h' := lt_of_le_of_lt (Nat.mul_le_mul_left 36650691
      (Nat.pow_le_pow_right (by decide : 0 < 501) h₀)) h
    norm_num at h'
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private lemma impossible {a b c d : ℕ} (pa : a.Prime) (pb : b.Prime) (pc : c.Prime) (pd : d.Prime)
    (ha : 501 ≤ a) (ab : a < b) (bc : b < c) (cd : c < d)
    (bound : 36650691*a*b*c*d < 10^21) (hw : Nat.Weird (36650691*a*b*c*d)) : False := by
  have fa := fresh pa ha
  have fb : ¬ b ∣ 36650691*a := by
    rw [pb.dvd_mul]
    exact not_or_intro (fresh pb (by omega)) (Nat.not_dvd_of_pos_of_lt pa.pos ab)
  have fc : ¬ c ∣ 36650691*a*b := by
    rw [pc.dvd_mul,pc.dvd_mul]
    exact not_or_intro (not_or_intro (fresh pc (by omega))
      (Nat.not_dvd_of_pos_of_lt pa.pos (ab.trans bc))) (Nat.not_dvd_of_pos_of_lt pb.pos bc)
  have fd : ¬ d ∣ 36650691*a*b*c := by
    rw [pd.dvd_mul,pd.dvd_mul,pd.dvd_mul]
    exact not_or_intro (not_or_intro (not_or_intro (fresh pd (by omega))
      (Nat.not_dvd_of_pos_of_lt pa.pos (by omega))) (Nat.not_dvd_of_pos_of_lt pb.pos (by omega)))
      (Nat.not_dvd_of_pos_of_lt pc.pos cd)
  have dh : d ≤ 217000 := by
    have h := lt_of_le_of_lt (Nat.mul_le_mul_right d (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 36650691 ha) (ha.trans ab.le)) (ha.trans (ab.trans bc).le))) bound
    omega
  have va := lift regular pa.pos fa (by omega)
  have vb := lift va pb.pos fb (by omega)
  have xa := Nat.le_mul_of_pos_right 36439862 (by omega : 0 < a+1)
  have xb := Nat.le_mul_of_pos_right (36439862*(a+1)) (by omega : 0 < b+1)
  have xc := Nat.le_mul_of_pos_right (36439862*(a+1)*(b+1)) (by omega : 0 < c+1)
  have vc := lift vb pc.pos fc (by omega)
  have vd := lift vc pd.pos fd (by omega)
  have total : (∑ i ∈ (36650691*a*b*c*d).properDivisors, i) + 36650691*a*b*c*d =
      73090560*(a+1)*(b+1)*(c+1)*(d+1) := by
    rw [← Nat.sum_divisors_eq_sum_properDivisors_add_self, ← sigma_one_apply,
      append_prime pd fd,append_prime pc fc,append_prime pb fb,append_prime pa fa,sum36650691]
  have h := hw.1
  unfold Nat.Abundant at h
  obtain ⟨t,he⟩ := Nat.exists_eq_add_of_le h.le
  have eq : 73090560*(a+1)*(b+1)*(c+1)*(d+1) = 2*(36650691*a*b*c*d)+t := by omega
  have pos : 0 < 36650691*a*b*c*d :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) pa.pos) pb.pos) pc.pos) pd.pos
  have cover : ∃ s ⊆ (36650691*a*b*c*d).properDivisors, ∑ i ∈ s, i = t := by
    by_cases big : 7 ≤ t
    · apply vd t big
      have aux (x : ℕ) (hx : 501 ≤ x) : 6*(x+1) ≤ 7*x := by omega
      have est := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (aux a ha)
        (aux b (ha.trans ab.le))) (aux c (ha.trans (ab.trans bc).le)))
        (aux d (ha.trans (ab.trans (bc.trans cd)).le))
      nlinarith only [est,eq,Nat.zero_le (a*b*c*d)]
    have gap : 6 ∣ t := by
      have h₁ : 6 ∣ 2*(36650691*a*b*c*d) := by
        refine Nat.mul_dvd_mul (dvd_refl 2) (show 3 ∣ 36650691*a*b*c*d from ?_)
        repeat apply dvd_mul_of_dvd_left
        decide
      apply (Nat.dvd_add_right h₁).mp
      rw [← eq]
      repeat apply dvd_mul_of_dvd_left
      decide
    have heq : t = 6 := by omega
    rw [heq] at eq
    exact (no_six pa pb pc pd ha ab bc cd eq).elim
  obtain ⟨s,hs,hsum⟩ := cover
  have hd := sum_sdiff hs (f := fun i => i)
  exact hw.2 ⟨pos,(36650691*a*b*c*d).properDivisors \ s,sdiff_subset,by omega⟩


end Tail61

open Tail61 in
set_option maxHeartbeats 1800000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3.H4 := by
  intro xs ys h _
  obtain ⟨hxs,hys,hlen⟩ := h
  obtain ⟨⟨a,i⟩,⟨b,j⟩,⟨c,k⟩,⟨d,l⟩,rfl⟩ := List.length_eq_four.mp hlen
  simp only [List.foldr,and_true] at hys
  obtain ⟨ha,_,pa,_,hi,hb,_,pb,_,hj,hc,_,pc,_,hk,hd,_,pd,_,hl⟩ := hys
  simp only [List.forall₂_cons_left_iff, List.forall₂_nil_left_iff] at hxs
  obtain ⟨⟨w,ew⟩,_,⟨_,rfl,_,hw⟩,⟨⟨x,ex⟩,_,⟨_,rfl,_,hx⟩,
    ⟨⟨y,ey⟩,_,⟨_,rfl,_,hy⟩,⟨⟨z,ez⟩,_,⟨_,rfl,_,hz⟩,
    ⟨⟨v,ev⟩,_,⟨_,rfl,hv,_⟩,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := hxs
  obtain rfl : 3 = ew := hw trivial
  obtain rfl : 1 = ex := hx trivial
  obtain rfl : 1 = ey := hy trivial
  obtain rfl : 2 = ez := hz trivial
  change 1 ≤ ev at hv
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,pow_one,← mul_assoc]
  intro bound hw primitive
  obtain rfl | h := hv.eq_or_lt
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := exponents (b := b) (c := c) (d := d)
      ha (by omega) (by omega) (by omega) hi hj hk hl bound
    simp only [pow_one] at bound hw
    exact impossible pa pb pc pd ha (by omega) (by omega) (by omega) bound hw
  · have one {p e : ℕ} (h : 0 < e) : p ∣ p^e := by
      simpa using Nat.pow_dvd_pow p (show 1 ≤ e from h)
    have dv : 2235692151*a*b*c*d ∣ 3^3*7*11*17^2*61^ev*a^i*b^j*c^k*d^l :=
      Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
        (Nat.mul_dvd_mul (dvd_refl (3^3*7*11*17^2)) (Nat.pow_dvd_pow 61 (show 2 ≤ ev from h)))
        (one hi)) (one hj)) (one hk)) (one hl)
    have pos : 0 < 3^3*7*11*17^2*61^ev*a^i*b^j*c^k*d^l :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos
        (by decide) _)) (pow_pos pa.pos _)) (pow_pos pb.pos _)) (pow_pos pc.pos _)) (pow_pos pd.pos _)
    exact excess_power pa pb pc ha (by omega) (by omega) (d := d) (by omega)
      rfl dv pos bound primitive
