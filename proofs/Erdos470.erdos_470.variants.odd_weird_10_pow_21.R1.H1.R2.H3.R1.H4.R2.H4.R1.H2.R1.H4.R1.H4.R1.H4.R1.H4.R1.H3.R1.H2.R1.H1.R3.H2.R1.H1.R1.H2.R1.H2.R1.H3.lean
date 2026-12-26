import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R3_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Credit: @para1lel
/- Deficiency at the third large prime and AM–GM give a lower bound on the product
   of the four primes after 43. Applying the same argument with an additional 19
   or 43 leaves only first powers. Proper divisor sums cover an interval from 19.
   The only remaining excesses are 6 and 18, handled by a factored congruence. -/
namespace Tail43
open Finset ArithmeticFunction

private def Covers (n u : ℕ) : Prop :=
  ∀ t, 19 ≤ t → t ≤ u → ∃ s ⊆ n.properDivisors, ∑ i ∈ s, i = t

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

private def initial : List ℕ := [1,3,7,9,13,19,21,27]

private def Window (b u : ℕ) : Prop := ∀ t, 19 ≤ t → t ≤ u →
  ∃ s : Finset ℕ, (∀ i ∈ s, i ∣ 78287391 ∧ i ≤ b) ∧ ∑ i ∈ s, i = t

set_option maxHeartbeats 2000000 in
private lemma start : Window 27 81 := by
  have cert : ∀ t : Fin 82, 19 ≤ t.val → reachable initial t.val = true := by decide +kernel
  have sound : ∀ i ∈ initial, i ∣ 78287391 ∧ i ≤ 27 := by decide
  intro t ht hu
  obtain ⟨s,hs,he⟩ := reachable_sound (ds := initial) (by decide) (cert ⟨t,by omega⟩ ht)
  exact ⟨s,fun i hi => sound i (hs i hi),he⟩

/-- The next weight must make the original and translated intervals touch or overlap. -/
private def certificate : List ℕ → ℕ → ℕ → Bool
  | [], b, u => decide (b < 78287391 ∧ 77599310 ≤ u)
  | d :: ds, b, u => decide (b < d ∧ d ∣ 78287391 ∧ d + 18 ≤ u) && certificate ds d (u+d)

private lemma extend {ds : List ℕ} {b u : ℕ} (w : Window b u)
    (h : certificate ds b u = true) : Covers 78287391 77599310 := by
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

private lemma regular : Covers 78287391 77599310 := by
  exact extend (ds := [39,43,57,63,81,91,117,129,133,169,171,189,247,273,
    301,351,387,399,507,513,559,567,741,817,819,903,1053,1161,
    1183,1197,1521,1539,1677,1729,2223,2451,2457,2709,3211,3483,3549,3591,
    3913,4563,5031,5187,5719,6669,7267,7353,7371,8127,9633,10621,10647,10773,
    11739,13689,15093,15561,17157,20007,21801,22059,22477,24381,28899,31863,31941,35217,
    45279,46683,50869,51471,65403,66177,67431,74347,86697,95589,95823,105651,138073,140049,
    152607,154413,196209,202293,223041,260091,286767,316953,414219,457821,463239,588627,606879,669123,
    860301,966511,1242657,1373463,1820637,2007369,2899533,3727971,4120389,6022107,8698599,11183913,26095797])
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
    (wide : 19*p + 19 ≤ u) : Covers (n*p) (u*(p+1)) := by
  have step : ∀ k : ℕ, 19 ≤ k → k ≤ u → Covers (n*p) (u+k*p) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro h7 t lo hi
      by_cases ht : t ≤ u
      · simpa using attach (b := 0) hp fresh (h t lo ht) ⟨∅,by simp,by simp⟩
      · have ht' := attach hp fresh (h (t-19*p) (by omega) (by omega)) (h 19 le_rfl h7)
        rwa [Nat.sub_add_cancel (by omega : 19*p ≤ t)] at ht'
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

private lemma sig13 : sigma 1 (3^4*7*13^2) = 177144 := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^4*7) (13^2)),
    append_prime (p := 7) (by decide) (by decide), sigma_one_apply_prime_pow (by decide : Nat.Prime 13),
    sigma_one_apply_prime_pow Nat.prime_three]
  decide

private lemma sig19 : sigma 1 1820637 = 3542880 := by
  have s : sigma 1 19 = 20 := by
    rw [sigma_one_apply 19,(by decide : Nat.Prime 19).divisors]
    decide
  exact sigma_mul sig13 s (by decide) (by decide) (by decide)

private lemma sig43 : sigma 1 43 = 44 := by
  rw [sigma_one_apply 43,(by decide : Nat.Prime 43).divisors]
  decide

private lemma sum78287391 : sigma 1 78287391 = 155886720 :=
  sigma_mul sig19 sig43 (by decide) (by decide) (by decide)

private lemma square19 : sigma 1 1487460429 = 2969642016 := by
  have s : sigma 1 (19^2) = 381 := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 19)]
    decide
  have h : sigma 1 34592103 = 67491864 := sigma_mul sig13 s (by decide) (by decide) (by decide)
  exact sigma_mul h sig43 (by decide) (by decide) (by decide)

private lemma square43 : sigma 1 3366357813 = 6706671840 := by
  have s : sigma 1 (43^2) = 1893 := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 43)]
    decide
  exact sigma_mul sig19 s (by decide) (by decide) (by decide)

private lemma fresh {p : ℕ} (hp : p.Prime) (h : 283 ≤ p) : ¬ p ∣ 78287391 := by
  change ¬ p ∣ 3^4*7*13^2*19*43
  simp only [hp.dvd_mul]
  intro he
  rcases he with (((a|a)|a)|a)|a
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 3 < p) (hp.dvd_of_dvd_pow a)
  all_goals exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) a

private lemma proper_bound {n f g : ℕ} (pos : 0 < n) (primitive : ∀ k ∈ n.properDivisors, k.Deficient)
    (hf : 0 < f) (hg : 1 < g) (dv : f*g ∣ n) : sigma 1 f < 2*f := by
  have sub : f < n := by
    apply lt_of_lt_of_le _ (Nat.le_of_dvd pos dv)
    simpa using Nat.mul_lt_mul_of_pos_left hg hf
  have de := primitive _ (Nat.mem_properDivisors.mpr ⟨(Nat.dvd_mul_right _ g).trans dv,sub⟩)
  unfold Nat.Deficient at de
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private lemma lower {n a b c d : ℕ} (pa : a.Prime) (pb : b.Prime)
    (ha : 283 ≤ a) (ab : a < b) (bc : b < c)
    (dv : 78287391*a*b*c*d ∣ n) (pos : 0 < n) (primitive : ∀ k ∈ n.properDivisors, k.Deficient) :
    454 ≤ b := by
  have fb : ¬ b ∣ 78287391*a := by
    rw [pb.dvd_mul]
    exact not_or_intro (fresh pb (by omega)) (Nat.not_dvd_of_pos_of_lt pa.pos ab)
  have k := proper_bound pos primitive
    (Nat.mul_pos (Nat.mul_pos (show 0 < 78287391 by decide) pa.pos) pb.pos)
    (show 1 < c by omega) ((Nat.dvd_mul_right _ d).trans dv)
  rw [append_prime pb fb,append_prime pa (fresh pa ha),sum78287391] at k
  by_contra! small
  have r := Nat.mul_le_mul (show 454*a ≤ 453*(a+1) by omega) (show 454*b ≤ 453*(b+1) by omega)
  nlinarith only [r,k,Nat.zero_le (a*b)]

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

private lemma amgm2 (a b : ℕ) : 4*a*b ≤ (a+b)^2 := by
  have aux (x y : ℕ) (h : y ≤ x) : 4*x*y ≤ (x+y)^2 := by
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show (y+z+y)^2 = 4*(y+z)*y+z^2 by ring]
    omega
  rcases le_total a b with h | h
  · simpa only [mul_assoc,mul_comm,mul_left_comm,add_comm] using aux b a h
  exact aux a b h

private lemma amgm4 (a b c d : ℕ) : 4^4*(a*b*c*d) ≤ (a+b+c+d)^4 := by
  calc
    _ = 4^2*((4*a*b)*(4*c*d)) := by ring
    _ ≤ 4^2*((a+b)^2*(c+d)^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (amgm2 _ _) (amgm2 _ _))
    _ = (4*(a+b)*(c+d))^2 := by ring
    _ ≤ ((a+b+(c+d))^2)^2 := Nat.pow_le_pow_left (amgm2 _ _) _
    _ = _ := by ring

private lemma amgm3 (a b c : ℕ) (pos : 0 < a+b+c) : 3^3*(a*b*c) ≤ (a+b+c)^3 := by
  apply le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 4^4) pos)
  calc
    _ = 4^4*(3*a*(3*b)*(3*c)*(a+b+c)) := by ring
    _ ≤ _ := (amgm4 (3*a) (3*b) (3*c) (a+b+c)).trans (le_of_eq (by ring))

private lemma cube {q r s L : ℕ} (qp : 0 < q) (rp : 0 < r) (sp : 0 < s)
    (hd : L*(q*r+q*s+r*s) < 3*(q*r*s)) :
    L^3 ≤ q*r*s := by
  let A := q*r+q*s+r*s
  let V := q*r*s
  have pos : 0 < V := Nat.mul_pos (Nat.mul_pos qp rp) sp
  have h : L*A < 3*V := hd
  have apos : 0 < A := Nat.add_pos_left (Nat.add_pos_left (Nat.mul_pos qp rp) _) _
  have ha : 3^3*V^2 ≤ A^3 := by
    have v := amgm3 (q*r) (q*s) (r*s) apos
    simpa only [V,A,sq,mul_assoc,mul_left_comm,mul_comm] using v
  apply le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 3^3) (pow_pos pos 2))
  calc
    _ = L^3*(3^3*V^2) := by unfold V; ring
    _ ≤ L^3*A^3 := Nat.mul_le_mul_left _ ha
    _ = (L*A)^3 := by ring
    _ ≤ (3*V)^3 := Nat.pow_le_pow_left h.le _
    _ = _ := by unfold V; ring

private lemma volume {n F a b c d S L : ℕ} (pa : a.Prime) (pb : b.Prime) (pc : c.Prime)
    (ha : 283 ≤ a) (ab : a < b) (bc : b < c) (cd : c < d)
    (pos : 0 < n) (primitive : ∀ k ∈ n.properDivisors, k.Deficient)
    (factor : ∃ e : ℕ, 0 < e ∧ e < 283 ∧ F = 78287391*e) (dv : F*a*b*c*d ∣ n)
    (sm : sigma 1 F = S) (lp : 0 < L) (coeff : L*(2*F) ≤ (L+3)*S) : L^4 ≤ a*b*c*d := by
  obtain ⟨e,ep,eh,eq⟩ := factor
  have free {p : ℕ} (pp : p.Prime) (h : 283 ≤ p) : ¬ p ∣ F := by
    rw [eq,pp.dvd_mul]
    exact not_or_intro (fresh pp h) (Nat.not_dvd_of_pos_of_lt ep (by omega))
  have fp : 0 < F := eq.symm ▸ Nat.mul_pos (by decide) ep
  have sub := proper_bound pos primitive
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos fp pa.pos) pb.pos) pc.pos) (show 1 < d by omega) dv
  rw [sigma_three pa pb pc ab bc (free pa ha) (free pb (by omega)) (free pc (by omega)),sm] at sub
  have prod : L*(a*b+a*c+b*c) < 3*(a*b*c) := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le S)
    have lo : S*(a*b*c+(a*b+a*c+b*c)) < 2*F*(a*b*c) := by
      nlinarith only [sub,Nat.zero_le S,Nat.zero_le (S*a),Nat.zero_le (S*b),Nat.zero_le (S*c)]
    nlinarith only [Nat.mul_lt_mul_of_pos_left lo lp,Nat.mul_le_mul_right (a*b*c) coeff]
  have cub := cube pa.pos pb.pos pc.pos prod
  have dd : L ≤ d := by
    have up := Nat.mul_le_mul (Nat.mul_le_mul (ab.trans (bc.trans cd)).le (bc.trans cd).le) cd.le
    by_contra! h
    have hl := Nat.pow_lt_pow_left h (by decide : 3 ≠ 0)
    rw [show d^3 = d*d*d by ring] at hl
    exact hl.not_ge (cub.trans up)
  rw [pow_succ]
  exact Nat.mul_le_mul cub dd

private lemma powers {a b c d i j k l : ℕ} (ha : 283 ≤ a) (ab : a < b) (bc : b < c) (cd : c < d)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (vol : 679^4 ≤ a*b*c*d) (bound : 78287391*a^i*b^j*c^k*d^l < 10^21) :
    i = 1 ∧ j = 1 ∧ k = 1 ∧ l = 1 := by
  have base {p e : ℕ} (hp : 283 ≤ p) (he : 0 < e) : p*283^(e-1) ≤ p^e := by
    have h := Nat.mul_le_mul_left p (Nat.pow_le_pow_left hp (e-1))
    rwa [← pow_succ',Nat.sub_add_cancel he] at h
  have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul_left 78287391 (base ha hi)) (base (by omega : 283 ≤ b) hj))
    (base (by omega : 283 ≤ c) hk)) (base (by omega : 283 ≤ d) hl)) bound
  have eq : 78287391*(a*283^(i-1))*(b*283^(j-1))*(c*283^(k-1))*(d*283^(l-1)) =
      78287391*(a*b*c*d)*283^((i-1)+(j-1)+(k-1)+(l-1)) := by
    simp only [pow_add]
    ring
  rw [eq] at h
  have sum : (i-1)+(j-1)+(k-1)+(l-1) < 1 := by
    by_contra! hlower
    have h' := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left 78287391 vol)
      (Nat.pow_le_pow_right (by decide : 0 < 283) hlower)) h
    norm_num at h'
  omega

private def allowed (a : ℕ) : Bool :=
  Nat.gcd a (Nat.factorial 100) == 1 && Nat.gcd (a+1) 74347 == 1 && (a+1)%9 != 0

private def candidates : List ℕ :=
  [283,313,317,331,347,353,367,373,383,397,401,409,421,439,
    443,457,463,479,487,491,499,509,523,541,547,563,577,599,
    613,617,619,631,641,653,659,661,673,677,691,709,733,739,
    743,751,757,761,787,821,823,829,877,887,907,919,929,941,
    947,967,977,983,991,997,1009,1019,1033,1051,1069,1087,1093,1103,
    1109,1123,1129,1153,1163,1171,1181,1193,1201,1213,1229,1237,1249,1279,
    1283,1297,1303,1307,1319,1321,1327,1361,1373,1381,1409,1423,1433,1447,
    1451,1453,1459,1471,1487,1489,1499,1523,1531,1543,1549,1571,1579,1597,
    1607,1613,1621,1627,1657,1667,1669,1697,1699,1723,1733,1753,1759,1783,
    1787,1789,1801,1811,1831,1867,1873,1877,1879,1901,1913,1933,1951,1993,
    1999,2003,2011,2017,2039,2081,2083,2111,2129,2137,2143,2153,2161,2179,
    2207,2221,2237,2243,2251,2269,2273,2293,2297,2311,2333,2341,2347,2371,
    2377,2381,2383,2389,2399,2423,2437,2441,2459,2467,2473,2503,2531,2539,
    2543,2549,2551,2557,2593,2633,2647,2657,2671,2683,2689,2693,2707,2711,
    2713,2719,2731,2741,2749,2767,2777,2791,2797,2801,2803,2819,2851,2857,
    2903,2909,2917,2927,2957,2971,2999,3011,3019,3049,3061,3083,3089,3109,
    3137,3169,3187,3209,3217,3251,3253,3259,3271,3299,3307,3313,3319,3323,
    3361,3371,3389,3391,3407,3413,3433,3449,3461,3463,3467,3469,3511,3517,
    3529,3539,3547,3557,3559,3593,3607,3623,3631,3637,3643,3659,3673,3677,
    3701,3719,3727,3733,3739,3767,3803,3823,3853,3881,3889,3907,3911,3917,
    3929,3931,3943,3967,4001,4007,4019,4021,4051,4057,4079,4091,4093,4099,
    4111,4153,4177,4201,4219,4231,4243,4253,4259,4261,4271,4273,4327,4349,
    4357,4363,4397,4421,4441,4447,4457,4513,4519,4547,4561,4567,4583,4603,
    4621,4637,4639,4649,4651,4657,4663,4691,4721,4723,4789,4793,4799,4813,
    4817,4831,4889,4903,4909,4919,4933,4937,4943,4951,4957,4973,4993,4999,
    5009,5023,5051,5059,5077,5087,5099,5101,5107,5113,5119,5153,5171,5189,
    5197,5209,5227,5231,5233,5261,5279,5297,5323,5351,5387,5393,5413,5419,
    5437,5441,5443,5449,5477,5479,5483,5519,5521,5527,5531,5569,5573,5581,
    5591,5639,5647,5653,5657,5659,5689,5701,5717,5743,5749,5779,5783,5791,
    5801,5807,5821,5827,5839,5843,5857,5861,5869,5881,5897,5923,5981,5987,
    6007,6037,6043,6053,6067,6073,6091,6113,6121,6133,6143,6151,6163,6197,
    6199,6203,6211,6217,6221,6247,6287,6301,6311,6323,6329,6337,6359,6361,
    6367,6373,6379,6427,6451,6469,6491,6521,6529,6547,6553,6563,6571,6581,
    6599,6619,6637,6653,6661,6673,6679,6689,6701,6703,6709,6737,6779,6781,
    6791,6823,6827,6829,6833,6841,6869,6871,6883,6899,6907,6917,6949,6959,
    6961,6977,6997,7039,7043,7057,7079,7103,7121,7129,7151,7159,7177,7187,
    7193,7207,7211,7213,7229,7243,7247,7283,7297,7351,7369,7393,7411,7417,
    7457,7459,7477,7499,7507,7529,7537,7547,7549,7583,7589,7603,7607,7621,
    7639,7673,7681,7687,7691,7717,7723,7753,7759,7817,7823,7841,7873,7879,
    7907,7927,7933,7949,7963,8011,8039,8053,8069,8087,8089,8101,8123,8167,
    8179,8191,8209,8219,8221,8233,8237,8263,8269,8291,8311,8317,8353,8363,
    8377,8389,8419,8429,8431,8443,8447,8461,8467,8521,8537,8543,8563,8573,
    8597,8627,8629,8641,8647,8669,8677,8681,8689,8699,8713,8719,8731,8737,
    8741,8753,8779,8803,8807,8821,8831,8849,8863,8867,8887,8893,8923,8933,
    8941,8951,8971,9007,9011,9013,9041,9049,9059,9067,9091,9103,9109,9133,
    9137,9173,9181,9187,9199,9209,9221,9227,9241,9257,9277,9283,9293,9311,
    9319,9343,9349,9371,9391,9397,9403,9419,9433,9439,9473,9479,9497,9511,
    9551,9587,9601,9623,9643,9649,9661,9677,9679,9721,9733,9739,9767,9769,
    9781,9787,9811,9817,9829,9833,9839,9851,9857,9859,9871,9887,9901,9907,
    9923,9929,9941,9949,9973]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 14000 in
private lemma candidates_eq :
    candidates = (List.range' 283 4860 2).filter allowed := by decide +kernel

/- Both possible excesses are checked in one pass by multiplying the two
   constants from the factorization in the last two primes. -/
private def testThird (V A T C : ℕ) : List ℕ → Bool
  | [] => true
  | c::cs => decide (2*T ≤ A*c ∨ 10^21 ≤ V*c^2) || (C % (A*c-T) != 0 && testThird V A T C cs)

private def testSecond (a : ℕ) : List ℕ → Bool
  | [] => true
  | b::bs =>
    let T := 155886720*(a+1)*(b+1)
    let A := 156574782*a*b-T
    decide (10^21 ≤ 78287391*a*b^3) ||
      ((decide (b ≤ a) || testThird (78287391*a*b) A T ((T*T+A*(T-6))*(T*T+A*(T-18))) bs) && testSecond a bs)

private def first : ℕ → ℕ → Bool
  | 0,z => !allowed (2*z+1) || testSecond (2*z+1) candidates
  | k+1,z => first k z && first k (z+2^k)

private lemma sorted : candidates.Pairwise (· < ·) := by
  rw [candidates_eq]
  exact List.Pairwise.filter _ (List.pairwise_lt_range' 2)

private lemma candidate {a : ℕ} (ha : 283 ≤ a) (hu : a < 10001)
    (res : a = 2*(a/2)+1) (ok : allowed a = true) : a ∈ candidates := by
  rw [candidates_eq,List.mem_filter,List.mem_range']
  exact ⟨⟨a/2-141,by omega,by omega⟩,ok⟩

private lemma third_sound {V A T C c : ℕ} {cs : List ℕ} (sorted : cs.Pairwise (· < ·))
    (ok : testThird V A T C cs = true) (mem : c ∈ cs) (hi : A*c < 2*T)
    (size : V*c^2 < 10^21) : ¬ (A*c-T) ∣ C := by
  induction cs with
  | nil => simp at mem
  | cons x xs ih =>
    obtain ⟨hx,hs⟩ := List.pairwise_cons.mp sorted
    have le : x ≤ c := by
      rcases List.mem_cons.mp mem with rfl | h
      · omega
      · exact (hx c h).le
    have hy := Nat.mul_le_mul_left A le
    have hv := Nat.mul_le_mul_left V (Nat.pow_le_pow_left le 2)
    simp only [testThird,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at ok
    rcases ok with h|⟨h,ht⟩
    · omega
    rcases List.mem_cons.mp mem with rfl | hm
    · simpa [Nat.dvd_iff_mod_eq_zero] using h
    · exact ih hs ht hm

private lemma second_sound {a b c A T : ℕ} {bs : List ℕ} (sorted : bs.Pairwise (· < ·))
    (ok : testSecond a bs = true) (mb : b ∈ bs) (mc : c ∈ bs) (ab : a < b) (bc : b < c)
    (bound : 78287391*a*b^3 < 10^21) (tdef : T = 155886720*(a+1)*(b+1))
    (adef : A = 156574782*a*b-T) (hi : A*c < 2*T)
    (size : 78287391*a*b*c^2 < 10^21) : ¬ (A*c-T) ∣ (T*T+A*(T-6))*(T*T+A*(T-18)) := by
  induction bs with
  | nil => simp at mb
  | cons x xs ih =>
    obtain ⟨hx,hs⟩ := List.pairwise_cons.mp sorted
    have le : x ≤ b := by
      rcases List.mem_cons.mp mb with rfl | h
      · omega
      · exact (hx b h).le
    have hy := Nat.mul_le_mul_left (78287391*a) (Nat.pow_le_pow_left le 3)
    have mc' : c ∈ xs := (List.mem_cons.mp mc).resolve_left (by omega)
    simp only [testSecond,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at ok
    rcases ok with h|⟨h,ht⟩
    · omega
    rcases List.mem_cons.mp mb with rfl | hm
    · apply third_sound hs _ mc' hi size
      rw [adef,tdef]
      exact h.resolve_left (by omega)
    · exact ih hs ht hm mc'

private lemma first_sound {k z w : ℕ} (ok : first k z = true) (lo : z ≤ w) (hi : w < z+2^k)
    (good : allowed (2*w+1) = true) : testSecond (2*w+1) candidates = true := by
  induction k generalizing z with
  | zero =>
    have : w = z := by simp at hi; omega
    subst w
    simpa only [first,good,Bool.not_true,Bool.false_or] using ok
  | succ k ih =>
    rw [first,Bool.and_eq_true] at ok
    rw [pow_succ] at hi
    rcases lt_or_ge w (z+2^k) with h|h
    · exact ih ok.1 lo h
    · exact ih ok.2 h (by omega)

set_option maxHeartbeats 2500000 in
private lemma exception_test {a b c d x : ℕ}
    (pa : a.Prime) (pb : b.Prime) (pc : c.Prime) (pd : d.Prime)
    (ha : 283 ≤ a) (ab : a < b) (bc : b < c) (cd : c < d)
    (bound : 78287391*a*b*c*d < 10^21) (hb : 454 ≤ b) (hx : x = 6 ∨ x = 18)
    (h₀ : 155886720*(a+1)*(b+1)*(c+1)*(d+1) = 2*(78287391*a*b*c*d)+x)
    (cert : first 10 141 = true) : False := by
  obtain ⟨y,hy,xy⟩ : ∃ y : ℕ, (y = 2 ∨ y = 6) ∧ x = 3*y := by
    rcases hx with rfl | rfl
    · exact ⟨2,Or.inl rfl,rfl⟩
    · exact ⟨6,Or.inr rfl,rfl⟩
  let M := 51962240*(a+1)*(b+1)*(c+1)*(d+1)
  have eq : M = 2*(26095797*a*b*c*d)+y := by
    apply Nat.mul_left_cancel (by decide : 0 < 3)
    unfold M
    rw [xy] at h₀
    convert h₀ using 1 <;> ring
  have mt : 9 ∣ 2*(26095797*a*b*c*d) := by
    apply dvd_mul_of_dvd_right
    repeat apply dvd_mul_of_dvd_left
    decide
  have good {p : ℕ} (pp : p.Prime) (ph : 283 ≤ p) (div : p+1 ∣ M) :
      p = 2*(p/2)+1 ∧ allowed p = true := by
    have odd := pp.eq_two_or_odd
    have hp : Nat.gcd p (Nat.factorial 100) = 1 :=
      pp.coprime_iff_not_dvd.mpr (by rw [pp.dvd_factorial]; omega)
    have hd := Nat.gcd_dvd_right (p+1) 74347
    have h₁ := (Nat.gcd_dvd_left (p+1) 74347).trans div
    have h₂ : 74347 ∣ 2*(26095797*a*b*c*d) := by
      apply dvd_mul_of_dvd_right
      repeat apply dvd_mul_of_dvd_left
      decide
    rw [eq,Nat.dvd_add_right (hd.trans h₂)] at h₁
    have h₃ : Nat.gcd (p+1) 74347 ∣ 1 := by
      have hm := Nat.dvd_gcd hd h₁
      rcases hy with rfl | rfl <;> exact hm
    have h₄ : (p+1)%9 ≠ 0 := by
      intro h
      have ho := (Nat.dvd_of_mod_eq_zero h).trans div
      omega
    exact ⟨by omega,by simp [allowed,hp,Nat.eq_one_of_dvd_one h₃,h₄]⟩
  have ha' : a+1 ∣ M := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (Nat.dvd_mul_left _ _) _) _) _
  have hb' : b+1 ∣ M := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_mul_left _ _) _) _
  have hc' : c+1 ∣ M := dvd_mul_of_dvd_left (Nat.dvd_mul_left _ _) _
  obtain ⟨ra,ga⟩ := good pa ha ha'
  obtain ⟨rb,gb⟩ := good pb (by omega) hb'
  obtain ⟨rc,gc⟩ := good pc (by omega) hc'
  have ah : a < 1900 := by
    by_contra! low
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 78287391 low) (low.trans ab.le)) (by omega : 1900 ≤ c))
      (by omega : 1900 ≤ d)) bound
    norm_num at h
  have ch : c < 10001 := by
    by_contra! low
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 78287391 ha) hb) low) (low.trans cd.le)) bound
    norm_num at h
  have bh : 78287391*a*b^3 < 10^21 := by
    rw [pow_succ,pow_two,← mul_assoc,← mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ bc.le) (bc.trans cd).le) bound
  have mb := candidate (by omega : 283 ≤ b) (by omega) rb gb
  have mc := candidate (by omega : 283 ≤ c) ch rc gc
  have ok := first_sound (w := a/2) cert (by omega) (by norm_num; omega) (by rwa [← ra])
  rw [← ra] at ok
  let T := 155886720*(a+1)*(b+1)
  let A := 156574782*a*b-T
  have hT : x < T := by
    unfold T
    nlinarith only [show x ≤ 18 by omega,Nat.zero_le a,Nat.zero_le b,Nat.zero_le (a*b)]
  have hA : A+T = 156574782*a*b := by
    apply Nat.sub_add_cancel
    change T*(c+1)*(d+1) = _ at h₀
    by_contra! big
    nlinarith only [h₀,hT,Nat.mul_le_mul_right d (Nat.mul_le_mul_right c big.le),
      Nat.zero_le (T*c),Nat.zero_le (T*d)]
  have exc : A*c*d + x = T*(c+d+1) := by
    change T*(c+1)*(d+1) = _ at h₀
    nlinarith only [h₀,congrArg (fun x => x*c*d) hA]
  have hi : A*c < 2*T := by
    by_contra! hn
    nlinarith only [exc,show 0 < x by omega,Nat.mul_le_mul_right d hn,Nat.mul_le_mul_left T cd]
  have lt : T < A*c := by
    by_contra! hn
    nlinarith only [exc,hT,Nat.mul_le_mul_right d hn,Nat.zero_le (T*c)]
  have lt' := lt.trans_le (Nat.mul_le_mul_left A cd.le)
  have size : 78287391*a*b*c^2 < 10^21 := by
    rw [pow_two,← mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ cd.le) bound
  have div : A*c-T ∣ T*T+A*(T-x) := by
    refine ⟨A*d-T,?_⟩
    have h₁ := congrArg (fun x => x * (A*d-T)) (Nat.sub_add_cancel lt.le)
    have h₂ := congrArg (fun x => x * (A*c)) (Nat.sub_add_cancel lt'.le)
    have h₃ := congrArg (fun x => x * T) (Nat.sub_add_cancel lt'.le)
    have h₄ := congrArg (fun x => x * A) (Nat.sub_add_cancel hT.le)
    nlinarith only [h₁,h₂,h₃,h₄,congrArg (fun x => x*A) exc]
  apply second_sound (T := T) (A := A) sorted ok mb mc ab bc bh rfl rfl hi size
  rcases hx with rfl | rfl
  · exact dvd_mul_of_dvd_left div _
  · exact dvd_mul_of_dvd_right div _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private lemma impossible {a b c d : ℕ} (pa : a.Prime) (pb : b.Prime) (pc : c.Prime) (pd : d.Prime)
    (ha : 283 ≤ a) (ab : a < b) (bc : b < c) (cd : c < d)
    (bound : 78287391*a*b*c*d < 10^21) (hw : Nat.Weird (78287391*a*b*c*d))
    (hb : 454 ≤ b) (cert : first 10 141 = true) : False := by
  have fa := fresh pa (by omega)
  have fb : ¬ b ∣ 78287391*a := by
    rw [pb.dvd_mul]
    exact not_or_intro (fresh pb (by omega)) (Nat.not_dvd_of_pos_of_lt pa.pos ab)
  have fc : ¬ c ∣ 78287391*a*b := by
    rw [pc.dvd_mul,pc.dvd_mul]
    exact not_or_intro (not_or_intro (fresh pc (by omega))
      (Nat.not_dvd_of_pos_of_lt pa.pos (ab.trans bc))) (Nat.not_dvd_of_pos_of_lt pb.pos bc)
  have fd : ¬ d ∣ 78287391*a*b*c := by
    rw [pd.dvd_mul,pd.dvd_mul,pd.dvd_mul]
    exact not_or_intro (not_or_intro (not_or_intro (fresh pd (by omega))
      (Nat.not_dvd_of_pos_of_lt pa.pos (by omega))) (Nat.not_dvd_of_pos_of_lt pb.pos (by omega)))
      (Nat.not_dvd_of_pos_of_lt pc.pos cd)
  have dh : d ≤ 220000 := by
    have h := lt_of_le_of_lt (Nat.mul_le_mul_right d (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 78287391 ha) hb) (hb.trans bc.le))) bound
    omega
  have va := lift regular pa.pos fa (by omega)
  have vb := lift va pb.pos fb (by omega)
  have xa := Nat.le_mul_of_pos_right 77599310 (by omega : 0 < a+1)
  have xb := Nat.le_mul_of_pos_right (77599310*(a+1)) (by omega : 0 < b+1)
  have xc := Nat.le_mul_of_pos_right (77599310*(a+1)*(b+1)) (by omega : 0 < c+1)
  have vc := lift vb pc.pos fc (by omega)
  have vd := lift vc pd.pos fd (by omega)
  have total : (∑ i ∈ (78287391*a*b*c*d).properDivisors, i) + 78287391*a*b*c*d =
      155886720*(a+1)*(b+1)*(c+1)*(d+1) := by
    rw [← Nat.sum_divisors_eq_sum_properDivisors_add_self, ← sigma_one_apply,
      append_prime pd fd,append_prime pc fc,append_prime pb fb,append_prime pa fa,sum78287391]
  have h := hw.1
  unfold Nat.Abundant at h
  obtain ⟨t,he⟩ := Nat.exists_eq_add_of_le h.le
  have eq : 155886720*(a+1)*(b+1)*(c+1)*(d+1) = 2*(78287391*a*b*c*d)+t := by omega
  have pos : 0 < 78287391*a*b*c*d :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) pa.pos) pb.pos) pc.pos) pd.pos
  have cover : ∃ s ⊆ (78287391*a*b*c*d).properDivisors, ∑ i ∈ s, i = t := by
    by_cases big : 19 ≤ t
    · apply vd t big
      have aux (x : ℕ) (hx : 283 ≤ x) : 6*(x+1) ≤ 7*x := by omega
      have est := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (aux a ha)
        (aux b (ha.trans ab.le))) (aux c (ha.trans (ab.trans bc).le)))
        (aux d (ha.trans (ab.trans (bc.trans cd)).le))
      nlinarith only [est,eq,Nat.zero_le (a*b*c*d)]
    have gap : 6 ∣ t := by
      have h₁ : 6 ∣ 2*(78287391*a*b*c*d) := by
        apply Nat.mul_dvd_mul (dvd_refl 2) (show 3 ∣ 78287391*a*b*c*d from ?_)
        repeat apply dvd_mul_of_dvd_left
        decide
      apply (Nat.dvd_add_right h₁).mp
      rw [← eq]
      repeat apply dvd_mul_of_dvd_left
      decide
    by_cases heq : t = 12
    · refine ⟨{3,9},?_,?_⟩
      · have hdv : 9 ∣ 78287391*a*b*c*d := by
          repeat apply dvd_mul_of_dvd_left
          decide
        have q := Nat.le_mul_of_pos_right 78287391 pa.pos
        have r := Nat.le_mul_of_pos_right (78287391*a) pb.pos
        have s := Nat.le_mul_of_pos_right (78287391*a*b) pc.pos
        have u := Nat.le_mul_of_pos_right (78287391*a*b*c) pd.pos
        intro k hk
        rcases mem_insert.mp hk with rfl|hk
        · exact Nat.mem_properDivisors.mpr ⟨(by decide : 3 ∣ 9).trans hdv,by omega⟩
        · obtain rfl := mem_singleton.mp hk
          exact Nat.mem_properDivisors.mpr ⟨hdv,by omega⟩
      · simp [heq]
    exact (exception_test pa pb pc pd ha ab bc cd bound hb (by omega) eq cert).elim
  obtain ⟨s,hs,hsum⟩ := cover
  have hd := sum_sdiff hs (f := fun i => i)
  exact hw.2 ⟨pos,(78287391*a*b*c*d).properDivisors \ s,sdiff_subset,by omega⟩


private lemma combine {k z : ℕ} (left : first k z = true) (right : first k (z+2^k) = true) :
    first (k+1) z = true := by
  rw [first,left,right]; rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows141 : first 0 141 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows142 : first 0 142 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows143 : first 1 143 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows145 : first 2 145 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows149 : first 2 149 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows153 : first 1 153 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows155 : first 0 155 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows156 : first 0 156 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows157 : first 0 157 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows158 : first 0 158 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows159 : first 1 159 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows161 : first 2 161 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows165 : first 0 165 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows166 : first 0 166 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows167 : first 1 167 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows169 : first 2 169 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows173 : first 0 173 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows174 : first 0 174 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows175 : first 0 175 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows176 : first 0 176 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows177 : first 2 177 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows181 : first 1 181 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows183 : first 0 183 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows184 : first 0 184 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows185 : first 0 185 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows186 : first 0 186 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows187 : first 1 187 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows189 : first 1 189 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows191 : first 0 191 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows192 : first 0 192 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows193 : first 2 193 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows197 : first 0 197 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows198 : first 0 198 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows199 : first 0 199 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows200 : first 0 200 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows201 : first 1 201 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows203 : first 0 203 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows204 : first 0 204 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows205 : first 2 205 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows209 : first 0 209 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows210 : first 0 210 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows211 : first 1 211 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows213 : first 2 213 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows217 : first 1 217 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows219 : first 0 219 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows220 : first 0 220 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows221 : first 0 221 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows222 : first 0 222 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows223 : first 1 223 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows225 : first 1 225 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows227 : first 0 227 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows228 : first 0 228 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows229 : first 3 229 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows237 : first 2 237 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows241 : first 2 241 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows245 : first 2 245 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows249 : first 2 249 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows253 : first 4 253 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows269 : first 4 269 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows285 : first 4 285 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows301 : first 4 301 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows317 : first 4 317 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows333 : first 6 333 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows397 : first 8 397 = true := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
private lemma rows653 : first 9 653 = true := by decide +kernel

private lemma all_rows : first 10 141 = true :=
  (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine rows141 rows142) rows143) rows145)
    (combine rows149
    (combine rows153
    (combine rows155 rows156))))
    (combine (combine (combine (combine rows157 rows158) rows159) rows161)
    (combine (combine (combine rows165 rows166) rows167) rows169)))
    (combine (combine (combine (combine (combine rows173 rows174)
    (combine rows175 rows176)) rows177)
    (combine (combine rows181
    (combine rows183 rows184))
    (combine (combine rows185 rows186) rows187)))
    (combine (combine (combine rows189
    (combine rows191 rows192)) rows193)
    (combine (combine (combine rows197 rows198)
    (combine rows199 rows200))
    (combine rows201
    (combine rows203 rows204))))))
    (combine (combine (combine (combine rows205
    (combine (combine rows209 rows210) rows211))
    (combine rows213
    (combine rows217
    (combine rows219 rows220))))
    (combine (combine (combine (combine rows221 rows222) rows223)
    (combine rows225
    (combine rows227 rows228))) rows229))
    (combine (combine (combine rows237 rows241)
    (combine rows245 rows249)) rows253)))
    (combine (combine (combine rows269 rows285)
    (combine rows301 rows317)) rows333)) rows397) rows653)

end Tail43

open Tail43 in
set_option maxHeartbeats 2500000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R3_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro xs ys h _
  obtain ⟨hxs,hys,hlen⟩ := h
  obtain ⟨⟨a,i⟩,⟨b,j⟩,⟨c,k⟩,⟨d,l⟩,rfl⟩ := List.length_eq_four.mp hlen
  simp only [List.foldr,and_true] at hys
  obtain ⟨ha,_,pa,_,hi,hb,_,pb,_,hj,hc,_,pc,_,hk,hd,_,pd,_,hl⟩ := hys
  simp only [List.forall₂_cons_left_iff, List.forall₂_nil_left_iff] at hxs
  obtain ⟨⟨w,ew⟩,_,⟨_,rfl,_,hw⟩,⟨⟨x,ex⟩,_,⟨_,rfl,_,hx⟩,
    ⟨⟨y,ey⟩,_,⟨_,rfl,_,hy⟩,⟨⟨z,ez⟩,_,⟨_,rfl,hz,_⟩,
    ⟨⟨v,ev⟩,_,⟨_,rfl,hv,_⟩,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := hxs
  obtain rfl : 4 = ew := hw trivial
  obtain rfl : 1 = ex := hx trivial
  obtain rfl : 2 = ey := hy trivial
  change 1 ≤ ez at hz
  change 1 ≤ ev at hv
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,pow_one,← mul_assoc]
  intro bound hw primitive
  have div {v w : ℕ} (g : v ≤ ez) (h : w ≤ ev) :
      3^4*7*13^2*19^v*43^w*a*b*c*d ∣ 3^4*7*13^2*19^ez*43^ev*a^i*b^j*c^k*d^l := by
    have one {p e : ℕ} (h : 0 < e) : p ∣ p^e := by
      simpa using Nat.pow_dvd_pow p (show 1 ≤ e from h)
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl _) (Nat.pow_dvd_pow 19 g))
        (Nat.pow_dvd_pow 43 h)) (one hi)) (one hj)) (one hk)) (one hl)
  have pos : 0 < 3^4*7*13^2*19^ez*43^ev*a^i*b^j*c^k*d^l :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) _)) (pow_pos
      (by decide) _)) (pow_pos pa.pos _)) (pow_pos pb.pos _)) (pow_pos pc.pos _)) (pow_pos pd.pos _)
  have ab : a < b := by omega
  have bc : b < c := by omega
  have cd : c < d := by omega
  obtain rfl | g := hz.eq_or_lt
  · obtain rfl | h := hv.eq_or_lt
    · have bl := lower pa pb ha ab bc (d := d) (div le_rfl le_rfl) pos primitive
      have vol := volume (L := 679) pa pb pc ha ab bc cd pos primitive
        ⟨1,by decide,by decide,by decide⟩ (div le_rfl le_rfl) sum78287391 (by decide) (by decide)
      obtain ⟨rfl,rfl,rfl,rfl⟩ := powers ha ab bc cd hi hj hk hl vol bound
      simp only [pow_one] at bound hw
      exact impossible pa pb pc pd ha ab bc cd bound hw bl all_rows
    · have vol := volume (L := 772) pa pb pc ha ab bc cd pos primitive
        ⟨43,by decide,by decide,by decide⟩ (div le_rfl h) square43 (by decide) (by decide)
      have fit : 3366357813*a*b*c*d < 10^21 := lt_of_le_of_lt (Nat.le_of_dvd pos (div le_rfl h)) bound
      simp only [mul_assoc] at vol fit
      omega
  · have vol := volume (L := 1687) pa pb pc ha ab bc cd pos primitive
      ⟨19,by decide,by decide,by decide⟩ (div g hv) square19 (by decide) (by decide)
    have fit : 1487460429*a*b*c*d < 10^21 := lt_of_le_of_lt (Nat.le_of_dvd pos (div g hv)) bound
    simp only [mul_assoc] at vol fit
    omega
