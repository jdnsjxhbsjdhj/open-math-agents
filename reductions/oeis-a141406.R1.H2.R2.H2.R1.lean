import OMAReductions.R_oeis_a141406_R1_H2_R2

-- For every root k at least 10^7 four explicitly factored integers and their
-- square multiples supply an earlier t with S1(t) >= 1216 k. A complementary
-- divisor estimate then handles every root with at most eight prime factors,
-- counted with multiplicity, as well as further roots with larger factors.

namespace OMA.R_oeis_a141406_R1_H2_R2_H2_R1
open OMA.S_oeis_a141406
theorem square_upper (k : ℕ) (hk : 0<k) :
    2*S2 (k*k) ≤ k*((k*k).divisors.card+1) := by
  let ds := (k*k).divisors
  let low := ds.filter (· ≤ k)
  let strict := low.erase k
  let mate (d : ℕ) := k*k/d
  have kn : k*k≠0 := by positivity
  have center : k∈low := Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨by simp,kn⟩,le_rfl⟩
  have data {d : ℕ} (hd : d∈strict) : d∣k*k ∧ d<k := by
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hd
    obtain ⟨div,le⟩ := Finset.mem_filter.mp mem
    exact ⟨Nat.dvd_of_mem_divisors div,lt_of_le_of_ne le ne⟩
  have high {d : ℕ} (hd : d ∈ strict) : k < mate d := by
    obtain ⟨div,lt⟩ := data hd
    have eq : mate d*d=k*k := Nat.div_mul_cancel div
    by_contra! le
    exact (Nat.mul_lt_mul_of_pos_left lt hk).not_ge (eq ▸ Nat.mul_le_mul_right d le)
  have inj : Set.InjOn mate ↑strict := by
    intro d hd e he eq
    exact (Nat.div_div_self (data hd).1 kn).symm.trans ((congrArg (fun v => k*k/v) eq).trans (Nat.div_div_self (data he).1 kn))
  have sep : Disjoint low (strict.image mate) := by
    apply Finset.disjoint_left.mpr
    rintro d hlo him
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp him
    exact (high he).not_ge (Finset.mem_filter.mp hlo).2
  have sub : low ∪ strict.image mate ⊆ ds := by
    intro d hd
    rcases Finset.mem_union.mp hd with h | h
    · exact (Finset.mem_filter.mp h).1
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (data he).1,kn⟩
  have count := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint sep,Finset.card_image_of_injOn inj] at count
  have er : strict.card=low.card-1 := Finset.card_erase_of_mem center
  have card : 2*low.card≤ds.card+1 := by omega
  have total : S2 (k*k)≤low.card*k := by
    simp only [S2,Nat.mul_self_le_mul_self_iff]
    exact Finset.sum_le_card_nsmul low id k (fun _ h => (Finset.mem_filter.mp h).2)
  change 2*S2 (k*k) ≤ k*(ds.card+1)
  nlinarith [Nat.mul_le_mul_left k card]

theorem scale_lower (q B : ℕ) (hq : 0<q) (hB : 0<B) : q*S1 B≤S1 (q*q*B) := by
  let ds := B.divisors.filter (fun d => d*d<B)
  let m (d : ℕ) := q*d
  have inj : Set.InjOn m ↑ds := fun _ _ _ _ he => Nat.mul_left_cancel hq he
  have sub : ds.image m ⊆ (q*q*B).divisors.filter (fun x => x*x<q*q*B) := by
    rintro x hx
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨dv,lt⟩ := Finset.mem_filter.mp hd
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (by simp) (Nat.dvd_of_mem_divisors dv),by positivity⟩,?_⟩
    have hi := Nat.mul_lt_mul_of_pos_left lt (Nat.mul_pos hq hq)
    dsimp [m]; nlinarith
  have lower := Finset.sum_le_sum_of_subset_of_nonneg (f:=id) sub (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_image inj] at lower
  change q*(∑ d∈ds,d)≤_
  simpa only [Finset.mul_sum,m,id_eq,S1] using lower

theorem product_certificate (A B : ℕ) (pos : 0<A*B) (cop : A.Coprime B) (xs ys : List ℕ)
    (hx : xs.Nodup) (hy : ys.Nodup) (dx : ∀ a∈xs,a∣A) (dy : ∀ b∈ys,b∣B) :
    (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<A*B then a*b else 0)).sum)).sum ≤ S1 (A*B) := by
  let s := xs.toFinset ×ˢ ys.toFinset
  let val (z : ℕ×ℕ) := z.1*z.2
  let f (n : ℕ) := if n*n<A*B then n else 0
  have factors {z : ℕ×ℕ} (h : z∈s) : z.1∣A ∧ z.2∣B := by
    obtain ⟨a,b⟩ := Finset.mem_product.mp h
    exact ⟨dx _ (List.mem_toFinset.mp a),dy _ (List.mem_toFinset.mp b)⟩
  have fst {z : ℕ×ℕ} (h : z∈s) : (val z).gcd A=z.1 := by
    have eq := (cop.symm.coprime_dvd_left (factors h).2).gcd_mul_right_cancel z.1
    exact eq.trans (Nat.gcd_eq_left (factors h).1)
  have inj : Set.InjOn val ↑s := by
    intro z hz w hw eq
    have same := (fst hz).symm.trans ((congrArg (fun v => v.gcd A) eq).trans (fst hw))
    apply Prod.ext same
    have nz := Nat.pos_of_dvd_of_pos (factors hw).1 (by by_contra! h; simp [show A=0 by omega] at pos)
    change z.1*z.2=w.1*w.2 at eq
    rw [same] at eq
    exact Nat.mul_left_cancel nz eq
  have sub : s.image val ⊆ (A*B).divisors := by
    rintro n hn
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hn
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (factors hz).1 (factors hz).2,pos.ne'⟩
  have lower := Finset.sum_le_sum_of_subset_of_nonneg (f:=f) sub (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_image inj,Finset.sum_product] at lower
  simp only [List.sum_toFinset _ hx,List.sum_toFinset _ hy] at lower
  simpa only [S1,Finset.sum_filter,f,val] using lower

theorem centered_sum (k : ℕ) (hk : 0<k) :
    2*S2 (k*k) = (∑ d∈(k*k).divisors, min d (k*k/d))+k := by
  let f (d : ℕ) := if d≤k then d else 0
  let ds := (k*k).divisors
  have center : k∈ds := Nat.mem_divisors.mpr ⟨by simp,by positivity⟩
  have cut : S2 (k*k)=∑ d∈ds, f d := by simp only [S2,Nat.mul_self_le_mul_self_iff,Finset.sum_filter,ds,f]
  have symm : (∑ d∈ds, f (k*k/d))=∑ d∈ds,f d := Nat.sum_div_divisors _ _
  have pt {d e : ℕ} (eq : e*d=k*k) :
      f d+f e=min d e+(if d=k then k else 0) := by
    rcases lt_trichotomy d k with small | rfl | big
    · have high : k<e := by
        by_contra! h
        exact (Nat.mul_lt_mul_of_pos_left small hk).not_ge (eq ▸ Nat.mul_le_mul_right d h)
      simp [f,small.le,high.not_ge,small.ne,(small.trans high).le]
    · have he : e=d := Nat.eq_of_mul_eq_mul_right hk eq
      simp [he,f]
    · have short : e<k := by
        by_contra! h
        exact (Nat.mul_lt_mul_of_pos_left big hk).not_ge (eq ▸ Nat.mul_le_mul_right d h)
      simp [f,big.not_ge,short.le,big.ne',min_eq_right (short.trans big).le]
  calc 2*S2 (k*k) = (∑ d∈ds,f d)+(∑ d∈ds,f (k*k/d)) := by rw [cut,symm]; omega
       _ = ∑ d∈ds, (f d+f (k*k/d)) := Finset.sum_add_distrib.symm
       _ = ∑ d∈ds, (min d (k*k/d)+(if d=k then k else 0)) := by
            apply Finset.sum_congr rfl
            intro d h
            exact pt (Nat.div_mul_cancel (Nat.dvd_of_mem_divisors h))
       _ = _ := by rw [Finset.sum_add_distrib]; simp [ds,Finset.sum_ite_eq',center]

private theorem triple_ordered (p m d e : ℕ) (_hp : 0<p) (hd : 0<d) (dm : d ≤ m)
    (eq : d*e=m*m) : (p+1)*d+min (p^2*d) e ≤ (p+2)*m := by
  by_cases small : p*d ≤ m
  · have h := Nat.mul_le_mul_left p small
    nlinarith [min_le_left (p^2*d) e]
  · have above : m≤(p+1)*d := by nlinarith
    have other : (p+1)*d+e ≤ (p+2)*m := by
      apply Nat.le_of_mul_le_mul_right (c:=d) _ hd
      zify at dm above eq ⊢
      nlinarith [mul_nonneg (sub_nonneg.mpr dm) (sub_nonneg.mpr above)]
    exact (Nat.add_le_add_left (min_le_right _ _) _).trans other

private theorem triple_sum (p m d e : ℕ) (hp : 0<p) (hm : 0 < m) (eq : d*e=m*m) :
    min d (p^2*e) + p*min d e + min (p^2*d) e ≤ (p+2)*m := by
  have pos : 0<d*e := eq ▸ Nat.mul_pos hm hm
  have pd : d≤p^2*d := Nat.le_mul_of_pos_left _ (by positivity)
  have pe : e≤p^2*e := Nat.le_mul_of_pos_left _ (by positivity)
  rcases le_total d e with h|h
  · have dm := Nat.mul_self_le_mul_self_iff.mp ((Nat.mul_le_mul_left d h).trans_eq eq)
    rw [min_eq_left h,min_eq_left (h.trans pe)]
    simpa [Nat.add_mul,add_comm,add_left_comm,add_assoc] using triple_ordered p m d e hp (Nat.pos_of_mul_pos_right pos) dm eq
  · have em := Nat.mul_self_le_mul_self_iff.mp ((Nat.mul_le_mul_right e h).trans_eq eq)
    rw [min_eq_right h,min_eq_right (h.trans pd),min_comm d (p^2*e)]
    simpa [Nat.add_mul,add_comm,add_left_comm,add_assoc] using triple_ordered p m e d hp (Nat.pos_of_mul_pos_left pos) em ((Nat.mul_comm e d).trans eq)

theorem prime_upper (p m : ℕ) (hp : p.Prime) (hm : 0 < m) :
    2*S2 ((p*m)*(p*m)) ≤ p*m+(p+2)*m*(m*m).divisors.card := by
  let k := p*m
  let weight (x : ℕ) := min x (k*k/x)
  have kk : k*k=(m*m)*p^2 := by dsimp [k]; ring
  have all : (∑ x∈(k*k).divisors,weight x) ≤ ∑ d∈(m*m).divisors,∑ j∈(p^2).divisors, weight (d*j) := by
    rw [kk,Nat.divisors_mul,Finset.mul_def,← Finset.sum_product (m*m).divisors (p^2).divisors (fun z => weight (z.1*z.2))]
    apply Finset.sum_image_le_of_nonneg
    intros; exact Nat.zero_le _
  have row {d : ℕ} (hd : d∈(m*m).divisors) :
      (∑ j∈(p^2).divisors,weight (d*j)) ≤ (p+2)*m := by
    let e := m*m/d
    have de : d*e=m*m := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    have dpos := Nat.pos_of_mem_divisors hd
    have val₁ : k*k/d=p^2*e := Nat.div_eq_of_eq_mul_right dpos (by rw [kk,←de]; ring)
    have val₂ : k*k/(d*p)=p*e := Nat.div_eq_of_eq_mul_right (Nat.mul_pos dpos hp.pos) (by rw [kk,←de]; ring)
    have val₃ : k*k/(d*p^2)=e := Nat.div_eq_of_eq_mul_right (Nat.mul_pos dpos (pow_pos hp.pos 2)) (by rw [kk,←de]; ring)
    have big : p<p^2 := by nlinarith [hp.two_le]
    have e₁ : p^2 ∉ ({p,1} : Finset ℕ) := by simp [big.ne',hp.ne_one]
    have e₂ : p ∉ ({1} : Finset ℕ) := by simp [hp.ne_one]
    rw [hp.divisors_sq,Finset.sum_insert e₁,Finset.sum_insert e₂,Finset.sum_singleton]
    simp only [weight,mul_one,val₁,val₂,val₃]
    rw [Nat.mul_comm d p,Nat.mul_comm d (p^2),Nat.mul_min_mul_left]
    simpa only [add_comm,add_left_comm,add_assoc] using triple_sum p m d e hp.pos hm de
  have lower := Finset.sum_le_card_nsmul (m*m).divisors (fun d => ∑ j∈(p^2).divisors,weight (d*j)) ((p+2)*m) (fun _ hd => row hd)
  have both := all.trans lower
  rw [centered_sum (p*m) (Nat.mul_pos hp.pos hm)]
  change (∑ x∈(k*k).divisors, weight x)+p*m ≤ _
  change (∑ x∈(k*k).divisors,weight x) ≤ (m*m).divisors.card*((p+2)*m) at both
  rw [Nat.mul_comm (m*m).divisors.card ((p+2)*m)] at both
  omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem base_97821761637600 : 14092897181 ≤ S1 97821761637600 := by
  let xs : List ℕ := [
    1, 3, 5, 9, 11, 15, 19, 23, 25, 27, 33, 45,
    55, 57, 69, 75, 81, 95, 99, 115, 135, 165, 171, 207,
    209, 225, 253, 275, 285, 297, 345, 405, 437, 475, 495, 513,
    575, 621, 627, 675, 759, 825, 855, 891, 1035, 1045, 1265, 1311,
    1425, 1485, 1539, 1725, 1863, 1881, 2025, 2185, 2277, 2475, 2565, 3105,
    3135, 3795, 3933, 4275, 4455, 4807, 5175, 5225, 5643, 6325, 6555, 6831,
    7425, 7695, 9315, 9405, 10925, 11385, 11799, 12825, 14421, 15525, 15675, 16929,
    18975, 19665, 20493, 22275, 24035, 28215, 32775, 34155, 35397, 38475, 43263, 46575,
    47025, 56925, 58995, 72105, 84645, 98325, 102465, 120175, 129789, 141075, 170775, 176985,
    216315, 294975, 360525, 389367, 423225, 512325, 648945, 884925, 1081575, 1946835, 3244725, 9734175]
  let ys : List ℕ := [
    1, 2, 4, 7, 8, 13, 14, 16, 17, 26, 28, 29,
    32, 34, 49, 52, 56, 58, 68, 91, 98, 104, 112, 116,
    119, 136, 182, 196, 203, 208, 221, 224, 232, 238, 272, 364,
    377, 392, 406, 416, 442, 464, 476, 493, 544, 637, 728, 754,
    784, 812, 833, 884, 928, 952, 986, 1274, 1421, 1456, 1508, 1547,
    1568, 1624, 1666, 1768, 1904, 1972, 2548, 2639, 2842, 2912, 3016, 3094,
    3248, 3332, 3451, 3536, 3808, 3944, 5096, 5278, 5684, 6032, 6188, 6409,
    6496, 6664, 6902, 7072, 7888, 10192, 10556, 10829, 11368, 12064, 12376, 12818,
    13328, 13804, 15776, 18473, 20384, 21112, 21658, 22736, 24157, 24752, 25636, 26656,
    27608, 36946, 42224, 43316, 44863, 45472, 48314, 49504, 51272, 55216, 73892, 84448,
    86632, 89726, 96628, 102544, 110432, 147784, 173264, 179452, 193256, 205088, 295568, 314041,
    346528, 358904, 386512, 591136, 628082, 717808, 773024, 1256164, 1435616, 2512328, 5024656, 10049312]
  have proof := product_certificate 9734175 10049312 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have check : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<9734175*10049312 then a*b else 0)).sum)).sum = 14092897181 := by
    dsimp only [xs,ys]; decide +kernel
  rw [check] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem base_130429015516800 : 17276343426 ≤ S1 130429015516800 := by
  let xs : List ℕ := [
    1, 3, 5, 7, 9, 15, 17, 19, 21, 25, 27, 35,
    45, 49, 51, 57, 63, 75, 85, 95, 105, 119, 133, 135,
    147, 153, 171, 175, 189, 225, 245, 255, 285, 315, 323, 357,
    399, 425, 441, 459, 475, 513, 525, 595, 665, 675, 735, 765,
    833, 855, 931, 945, 969, 1071, 1197, 1225, 1275, 1323, 1425, 1575,
    1615, 1785, 1995, 2205, 2261, 2295, 2499, 2565, 2793, 2907, 2975, 3213,
    3325, 3591, 3675, 3825, 4165, 4275, 4655, 4725, 4845, 5355, 5985, 6615,
    6783, 7497, 8075, 8379, 8721, 8925, 9975, 11025, 11305, 11475, 12495, 12825,
    13965, 14535, 15827, 16065, 17955, 20349, 20825, 22491, 23275, 24225, 25137, 26775,
    29925, 33075, 33915, 37485, 41895, 43605, 47481, 56525, 61047, 62475, 69825, 72675,
    79135, 80325, 89775, 101745, 112455, 125685, 142443, 169575, 187425, 209475, 218025, 237405,
    305235, 395675, 427329, 508725, 562275, 628425, 712215, 1187025, 1526175, 2136645, 3561075, 10683225]
  let ys : List ℕ := [
    1, 2, 4, 8, 11, 13, 16, 22, 23, 26, 29, 32,
    44, 46, 52, 58, 64, 88, 92, 104, 116, 128, 143, 176,
    184, 208, 232, 253, 286, 299, 319, 352, 368, 377, 416, 464,
    506, 572, 598, 638, 667, 704, 736, 754, 832, 928, 1012, 1144,
    1196, 1276, 1334, 1408, 1472, 1508, 1664, 1856, 2024, 2288, 2392, 2552,
    2668, 2944, 3016, 3289, 3712, 4048, 4147, 4576, 4784, 5104, 5336, 6032,
    6578, 7337, 8096, 8294, 8671, 9152, 9568, 10208, 10672, 12064, 13156, 14674,
    16192, 16588, 17342, 18304, 19136, 20416, 21344, 24128, 26312, 29348, 32384, 33176,
    34684, 38272, 40832, 42688, 48256, 52624, 58696, 66352, 69368, 85376, 95381, 105248,
    117392, 132704, 138736, 190762, 210496, 234784, 265408, 277472, 381524, 420992, 469568, 530816,
    554944, 763048, 939136, 1109888, 1526096, 3052192, 6104384, 12208768]
  have proof := product_certificate 10683225 12208768 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have check : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<10683225*12208768 then a*b else 0)).sum)).sum = 17276343426 := by
    dsimp only [xs,ys]; decide +kernel
  rw [check] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem base_195643523275200 : 22995019350 ≤ S1 195643523275200 := by
  let xs : List ℕ := [
    1, 5, 7, 11, 13, 17, 19, 25, 35, 49, 55, 65,
    77, 85, 91, 95, 119, 133, 143, 175, 187, 209, 221, 245,
    247, 275, 323, 325, 385, 425, 455, 475, 539, 595, 637, 665,
    715, 833, 931, 935, 1001, 1045, 1105, 1225, 1235, 1309, 1463, 1547,
    1615, 1729, 1925, 2261, 2275, 2431, 2695, 2717, 2975, 3185, 3325, 3553,
    3575, 4165, 4199, 4655, 4675, 5005, 5225, 5525, 6175, 6545, 7007, 7315,
    7735, 8075, 8645, 9163, 10241, 10829, 11305, 12103, 12155, 13475, 13585, 15827,
    15925, 17017, 17765, 19019, 20825, 20995, 23275, 24871, 25025, 29393, 32725, 35035,
    36575, 38675, 43225, 45815, 46189, 51205, 54145, 56525, 60515, 60775, 67925, 79135,
    85085, 88825, 95095, 104975, 119119, 124355, 133133, 146965, 174097, 175175, 205751, 229075,
    230945, 256025, 270725, 302575, 323323, 395675, 425425, 475475, 595595, 621775, 665665, 734825,
    870485, 1028755, 1154725, 1616615, 2263261, 2977975, 3328325, 4352425, 5143775, 8083075, 11316305, 56581525]
  let ys : List ℕ := [
    1, 2, 3, 4, 6, 8, 9, 12, 16, 18, 23, 24,
    27, 29, 32, 36, 46, 48, 54, 58, 64, 69, 72, 81,
    87, 92, 96, 108, 116, 138, 144, 162, 174, 184, 192, 207,
    216, 232, 261, 276, 288, 324, 348, 368, 414, 432, 464, 522,
    552, 576, 621, 648, 667, 696, 736, 783, 828, 864, 928, 1044,
    1104, 1242, 1296, 1334, 1392, 1472, 1566, 1656, 1728, 1856, 1863, 2001,
    2088, 2208, 2349, 2484, 2592, 2668, 2784, 3132, 3312, 3726, 4002, 4176,
    4416, 4698, 4968, 5184, 5336, 5568, 6003, 6264, 6624, 7452, 8004, 8352,
    9396, 9936, 10672, 12006, 12528, 13248, 14904, 16008, 16704, 18009, 18792, 19872,
    21344, 24012, 25056, 29808, 32016, 36018, 37584, 39744, 42688, 48024, 50112, 54027,
    59616, 64032, 72036, 75168, 96048, 108054, 119232, 128064, 144072, 150336, 192096, 216108,
    288144, 384192, 432216, 576288, 864432, 1152576, 1728864, 3457728]
  have proof := product_certificate 56581525 3457728 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have check : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<56581525*3457728 then a*b else 0)).sum)).sum = 22995019350 := by
    dsimp only [xs,ys]; decide +kernel
  rw [check] at proof
  exact proof

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem base_326072538792000 : 31241472185 ≤ S1 326072538792000 := by
  let xs : List ℕ := [
    1, 2, 4, 7, 8, 13, 14, 16, 19, 23, 26, 28,
    32, 38, 46, 49, 52, 56, 64, 76, 91, 92, 98, 104,
    112, 133, 152, 161, 182, 184, 196, 208, 224, 247, 266, 299,
    304, 322, 364, 368, 392, 416, 437, 448, 494, 532, 598, 608,
    637, 644, 728, 736, 784, 832, 874, 931, 988, 1064, 1127, 1196,
    1216, 1274, 1288, 1456, 1472, 1568, 1729, 1748, 1862, 1976, 2093, 2128,
    2254, 2392, 2548, 2576, 2912, 3059, 3136, 3458, 3496, 3724, 3952, 4186,
    4256, 4508, 4784, 5096, 5152, 5681, 5824, 6118, 6916, 6992, 7448, 7904,
    8372, 8512, 9016, 9568, 10192, 10304, 11362, 12103, 12236, 13832, 13984, 14651,
    14896, 15808, 16744, 18032, 19136, 20384, 21413, 22724, 24206, 24472, 27664, 27968,
    29302, 29792, 33488, 36064, 39767, 40768, 42826, 45448, 48412, 48944, 55328, 58604,
    59584, 66976, 72128, 79534, 85652, 90896, 96824, 97888, 110656, 117208, 133952, 159068,
    171304, 181792, 193648, 195776, 234416, 278369, 318136, 342608, 363584, 387296, 468832, 556738,
    636272, 685216, 774592, 937664, 1113476, 1272544, 1370432, 2226952, 2545088, 4453904, 8907808, 17815616]
  let ys : List ℕ := [
    1, 3, 5, 9, 11, 15, 17, 25, 27, 29, 33, 45,
    51, 55, 75, 85, 87, 99, 125, 135, 145, 153, 165, 187,
    225, 255, 261, 275, 297, 319, 375, 425, 435, 459, 493, 495,
    561, 675, 725, 765, 783, 825, 935, 957, 1125, 1275, 1305, 1375,
    1479, 1485, 1595, 1683, 2125, 2175, 2295, 2465, 2475, 2805, 2871, 3375,
    3625, 3825, 3915, 4125, 4437, 4675, 4785, 5049, 5423, 6375, 6525, 7395,
    7425, 7975, 8415, 8613, 10875, 11475, 12325, 12375, 13311, 14025, 14355, 16269,
    19125, 19575, 22185, 23375, 23925, 25245, 27115, 32625, 36975, 37125, 39875, 42075,
    43065, 48807, 57375, 61625, 66555, 70125, 71775, 81345, 97875, 110925, 119625, 126225,
    135575, 146421, 184875, 210375, 215325, 244035, 332775, 358875, 406725, 554625, 631125, 677875,
    732105, 1076625, 1220175, 1663875, 2033625, 3660525, 6100875, 18302625]
  have proof := product_certificate 17815616 18302625 (by decide) (by decide) xs ys
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [xs]; decide +kernel)))
    (List.Pairwise.imp (fun h : _ < _ => Nat.ne_of_lt h) (List.isChain_iff_pairwise.mp (by dsimp [ys]; decide +kernel)))
    (by dsimp [xs]; decide +kernel) (by dsimp [ys]; decide +kernel)
  have check : (xs.map (fun a => (ys.map (fun b => if (a*b)*(a*b)<17815616*18302625 then a*b else 0)).sum)).sum = 31241472185 := by
    dsimp only [xs,ys]; decide +kernel
  rw [check] at proof
  exact proof

private theorem bank_window (q k B lo hi cost : ℕ) (hq : 0<q)
    (hb : 0<B ∧ B<lo*lo ∧ 1216*hi≤cost) (range : q*lo≤k ∧ k≤q*hi)
    (value : cost≤S1 B) : ∃ t : ℕ, 1≤t ∧ t<k*k ∧ 1216*k≤S1 t := by
  refine ⟨q*q*B,Nat.mul_pos (Nat.mul_pos hq hq) hb.1,?_,?_⟩
  · calc q*q*B < q*q*(lo*lo) := Nat.mul_lt_mul_of_pos_left hb.2.1 (Nat.mul_pos hq hq)
         _ = (q*lo)*(q*lo) := by ring
         _ ≤ k*k := Nat.mul_self_le_mul_self range.1
  · have h₁ := Nat.mul_le_mul_left 1216 range.2
    have h₂ := Nat.mul_le_mul_left q (hb.2.2.trans value)
    have h₃ := scale_lower q B hq hb.1
    nlinarith

set_option maxRecDepth 4000 in
theorem uniform_witness (k : ℕ) (hk : 10000000≤k) :
    ∃ t : ℕ, 1≤t ∧ t<k*k ∧ 1216*k≤S1 t := by
  let q := 2^(Nat.log 2 (k/10000000))
  have pos : 0<q := by dsimp [q]; positivity
  have plo := Nat.pow_log_le_self 2 (by omega : k/10000000≠0)
  have phi := Nat.lt_pow_succ_log_self (by decide : 1<2) (k/10000000)
  rw [pow_succ] at phi
  change q ≤ k/10000000 at plo
  change k/10000000 < q*2 at phi
  have lo : q*10000000≤k := by omega
  have hi : k≤q*20000000 := by omega
  by_cases h0 : k ≤ q*11589553
  · exact bank_window q k 97821761637600 10000000 11589553 14092897181 pos (by decide) ⟨lo,h0⟩ base_97821761637600
  by_cases h1 : k ≤ q*14207519
  · exact bank_window q k 130429015516800 11589553 14207519 17276343426 pos (by decide) ⟨(lt_of_not_ge h0).le,h1⟩ base_130429015516800
  by_cases h2 : k ≤ q*18910377
  · exact bank_window q k 195643523275200 14207519 18910377 22995019350 pos (by decide) ⟨(lt_of_not_ge h1).le,h2⟩ base_195643523275200
  exact bank_window q k 326072538792000 18910377 25692000 31241472185 pos (by decide) ⟨(lt_of_not_ge h2).le,hi.trans (Nat.mul_le_mul_left q (by decide))⟩ base_326072538792000

private theorem card_prod (a b : ℕ) :
    (a*b).divisors.card ≤ a.divisors.card*b.divisors.card := by
  rw [Nat.divisors_mul,Finset.mul_def,← Finset.card_product]
  exact Finset.card_image_le

private theorem prime_power_card {p : ℕ} (h : p.Prime) (n : ℕ) :
    (p^n).divisors.card=n+1 := by simp [Nat.divisors_prime_pow h]

private theorem product_upper (ps : List ℕ) (primes : ∀ p∈ps, p.Prime) :
    (ps.prod*ps.prod).divisors.card ≤ 3^ps.length := by
  induction ps with
  | nil => simp
  | cons p xs ih =>
    have hp := primes p (by simp)
    have tail := ih (fun x h => primes x (by simp [h]))
    simp only [List.prod_cons,List.length_cons,pow_succ]
    rw [show p*xs.prod*(p*xs.prod)=p^2*(xs.prod*xs.prod) by ring]
    exact (card_prod _ _).trans (by rw [prime_power_card hp]; nlinarith)

theorem clipped_root (p m : ℕ) (hp : p.Prime) (hm : 0 < m)
    (bound : p+(p+2)*(m*m).divisors.card ≤ 2432*p) :
    S2 ((p*m)*(p*m)) ≤ 1216*(p*m) := by
  have h₁ := prime_upper p m hp hm
  have h₂ := Nat.mul_le_mul_right m bound
  nlinarith

theorem small_count (k : ℕ) (hk : 0<k) (bound : (k*k).divisors.card≤2431) :
    S2 (k*k)≤1216*k := by
  have upper := square_upper k hk
  have mult := Nat.mul_le_mul_left k (show (k*k).divisors.card+1≤2432 by omega)
  nlinarith

theorem eight_factors (ps : List ℕ) (hp : ∀ p∈ps,p.Prime) (pos : 0<ps.prod)
    (len : ps.length≤8) : S2 (ps.prod*ps.prod)≤1216*ps.prod := by
  by_cases few : ps.length≤7
  · apply small_count _ pos
    exact (product_upper ps hp).trans ((Nat.pow_le_pow_right (by decide) few).trans (by decide))
  by_cases unique : ps.Nodup
  · have large : ∃ p∈ps,19≤p := by
      by_contra! small
      let primesBelow := (Finset.range 19).filter Nat.Prime
      have cnt : primesBelow.card=7 := by decide
      have sub : ps.toFinset⊆primesBelow := by
        intro p h
        have hmem := List.mem_toFinset.mp h
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (small p hmem),hp _ hmem⟩
      have hh := Finset.card_le_card sub
      rw [List.toFinset_card_of_nodup unique,cnt] at hh
      omega
    obtain ⟨p,mem,big⟩ := large
    let xs := ps.erase p
    have eq : ps.prod=p*xs.prod := (List.perm_cons_erase mem).prod_eq
    have xl : xs.length≤7 := by dsimp [xs]; rw [List.length_erase_of_mem mem]; omega
    have bound := (product_upper xs (fun q h => hp q (List.mem_of_mem_erase h))).trans (Nat.pow_le_pow_right (by decide) xl)
    rw [eq] at pos ⊢
    apply clipped_root p xs.prod (hp p mem) (Nat.pos_of_mul_pos_left pos)
    have b : (xs.prod*xs.prod).divisors.card≤2187 := bound
    nlinarith [Nat.mul_le_mul_left (p+2) b]
  · have twice : ∃ p, 2≤ps.count p := by
      by_contra! h
      exact unique (List.nodup_iff_count_le_one.mpr (fun p => by have := h p; omega))
    obtain ⟨p,two⟩ := twice
    have mem : p∈ps := List.count_pos_iff.mp (by omega)
    have mem' : p∈ps.erase p := List.count_pos_iff.mp (by rw [List.count_erase_self]; omega)
    have perm := (List.perm_cons_erase mem).trans ((List.perm_cons_erase mem').cons p)
    cases hh : (ps.erase p).erase p with
    | nil => simp [hh] at perm; have := perm.length_eq; simp at this; omega
    | cons q ys =>
      rw [hh] at perm
      have len' := perm.length_eq
      simp only [List.length_cons] at len'
      have yslen : ys.length≤5 := by omega
      have qprime : q.Prime := hp q (perm.mem_iff.mpr (by simp))
      have pprime : p.Prime := hp p mem
      have tail := (product_upper ys (fun a ha => hp a (perm.mem_iff.mpr (by simp [ha])))).trans (Nat.pow_le_pow_right (by decide) yslen)
      let m := p*p*ys.prod
      have eq : ps.prod=q*m := by simpa [m,mul_assoc,mul_comm,mul_left_comm] using perm.prod_eq
      have arith : m*m=p^4*(ys.prod*ys.prod) := by dsimp [m]; ring
      have small : (m*m).divisors.card≤1215 := by
        rw [arith]
        apply (card_prod _ _).trans
        rw [prime_power_card pprime]
        change (ys.prod*ys.prod).divisors.card≤243 at tail
        omega
      rw [eq] at pos ⊢
      apply clipped_root q m qprime (Nat.pos_of_mul_pos_left pos)
      nlinarith [Nat.mul_le_mul_left (q+2) small,qprime.two_le]

/-- The surviving squarefree roots have at least nine distinct prime factors
and exceed the uniform bound supplied by the four explicit competitors. -/
def H1 : Prop := ∀ k : ℕ, 10000000<k → Squarefree k → 9≤k.primeFactors.card →
    1216*k < S2 (k*k) → ∃ t : ℕ, 1≤t ∧ t<k*k ∧ S2 (k*k)≤S1 t

/-- For roots with a repeated factor, remove every root covered by the total
divisor count or by the complementary-pair bound at any prime factor. -/
def H2 : Prop := ∀ k : ℕ, 10000000<k → ¬ IsPrimePow k → ¬ Squarefree k →
    9≤k.primeFactorsList.length → 2431<(k*k).divisors.card →
    (∀ p∈k.primeFactors, 2432*p < p+(p+2)*((k/p)*(k/p)).divisors.card) →
    ∃ t : ℕ, 1≤t ∧ t<k*k ∧ S2 (k*k)≤S1 t

theorem main : H1 → H2 → OMA.R_oeis_a141406_R1_H2_R2.H2 := by
  intro hfree hrepeated k hk hpow
  have pos : 0<k := by omega
  by_cases below : S2 (k*k)≤1216*k
  · obtain ⟨t,ht,small,big⟩ := uniform_witness k hk.le
    exact ⟨t,ht,small,below.trans big⟩
  have many : 9≤k.primeFactorsList.length := by
    by_contra! few
    let xs := k.primeFactorsList
    have eq : xs.prod=k := Nat.prod_primeFactorsList pos.ne'
    have upper := eight_factors xs (fun _ h => Nat.prime_of_mem_primeFactorsList h) (eq ▸ pos) (by dsimp [xs]; omega)
    rw [eq] at upper
    exact below upper
  by_cases sq : Squarefree k
  · apply hfree k hk sq _ (lt_of_not_ge below)
    simpa only [←Nat.toFinset_factors,List.toFinset_card_of_nodup sq.nodup_primeFactorsList] using many
  apply hrepeated k hk hpow sq many
  · by_contra! low
    exact below (small_count k pos low)
  · intro p hp
    by_contra! small
    have prime := Nat.prime_of_mem_primeFactors hp
    have eq : p*(k/p)=k := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)
    have mpos : 0 < k/p := Nat.pos_of_mul_pos_left (eq ▸ pos)
    have upper := clipped_root p (k/p) prime mpos small
    rw [eq] at upper
    exact below upper

end OMA.R_oeis_a141406_R1_H2_R2_H2_R1
