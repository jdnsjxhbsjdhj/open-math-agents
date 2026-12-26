-- Credit: @GusEllerm
import OMAReductions.R_oeis_a365339_R2_H2_R1

namespace A365339Proof

open OMA.S_oeis_a365339

def smallPrimesSq : List (ℕ × ℕ) :=
  [(2, 4), (3, 9), (5, 25), (7, 49), (11, 121), (13, 169), (17, 289), (19, 361), (23, 529), (29, 841), (31, 961), (37, 1369), (41, 1681), (43, 1849), (47, 2209), (53, 2809), (59, 3481), (61, 3721), (67, 4489), (71, 5041), (73, 5329), (79, 6241), (83, 6889), (89, 7921), (97, 9409), (101, 10201), (103, 10609), (107, 11449), (109, 11881), (113, 12769), (127, 16129), (131, 17161), (137, 18769), (139, 19321), (149, 22201), (151, 22801), (157, 24649), (163, 26569), (167, 27889), (173, 29929), (179, 32041), (181, 32761), (191, 36481)]

def extraPrimes : List ℕ :=
  [31963, 31973, 31981, 31991, 32003, 32009, 32027, 32029, 32051, 32057, 32059, 32063, 32069, 32077, 32083, 32089, 32099, 32117, 32119, 32141, 32143, 32159, 32173, 32183, 32189, 32191, 32203, 32213, 32233, 32237, 32251, 32257, 32261, 32297, 32299, 32303, 32309, 32321, 32323, 32327, 32341, 32353, 32359, 32363, 32369, 32371, 32377, 32381, 32401, 32411, 32413, 32423, 32429, 32441, 32443, 32467, 32479, 32491, 32497, 32503, 32507, 32531, 32533, 32537, 32561, 32563, 32569, 32573, 32579, 32587, 32603, 32609, 32611, 32621, 32633, 32647, 32653, 32687, 32693, 32707, 32713, 32717, 32719, 32749, 32771, 32779, 32783, 32789, 32797, 32801, 32803, 32831, 32833, 32839, 32843, 32869, 32887, 32909, 32911, 32917, 32933, 32939, 32941, 32957]

def firstDiv : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (p, p2) :: ps, k =>
    if Nat.blt k p2 then 0
    else if Nat.beq (k % p) 0 then p
    else firstDiv ps k

def firstDivU (k : ℕ) : ℕ :=
  if Nat.blt k 4 then 0 else if Nat.beq (k % 2) 0 then 2
  else if Nat.blt k 9 then 0 else if Nat.beq (k % 3) 0 then 3
  else if Nat.blt k 25 then 0 else if Nat.beq (k % 5) 0 then 5
  else if Nat.blt k 49 then 0 else if Nat.beq (k % 7) 0 then 7
  else if Nat.blt k 121 then 0 else if Nat.beq (k % 11) 0 then 11
  else if Nat.blt k 169 then 0 else if Nat.beq (k % 13) 0 then 13
  else if Nat.blt k 289 then 0 else if Nat.beq (k % 17) 0 then 17
  else if Nat.blt k 361 then 0 else if Nat.beq (k % 19) 0 then 19
  else if Nat.blt k 529 then 0 else if Nat.beq (k % 23) 0 then 23
  else if Nat.blt k 841 then 0 else if Nat.beq (k % 29) 0 then 29
  else if Nat.blt k 961 then 0 else if Nat.beq (k % 31) 0 then 31
  else if Nat.blt k 1369 then 0 else if Nat.beq (k % 37) 0 then 37
  else if Nat.blt k 1681 then 0 else if Nat.beq (k % 41) 0 then 41
  else if Nat.blt k 1849 then 0 else if Nat.beq (k % 43) 0 then 43
  else if Nat.blt k 2209 then 0 else if Nat.beq (k % 47) 0 then 47
  else if Nat.blt k 2809 then 0 else if Nat.beq (k % 53) 0 then 53
  else if Nat.blt k 3481 then 0 else if Nat.beq (k % 59) 0 then 59
  else if Nat.blt k 3721 then 0 else if Nat.beq (k % 61) 0 then 61
  else if Nat.blt k 4489 then 0 else if Nat.beq (k % 67) 0 then 67
  else if Nat.blt k 5041 then 0 else if Nat.beq (k % 71) 0 then 71
  else if Nat.blt k 5329 then 0 else if Nat.beq (k % 73) 0 then 73
  else if Nat.blt k 6241 then 0 else if Nat.beq (k % 79) 0 then 79
  else if Nat.blt k 6889 then 0 else if Nat.beq (k % 83) 0 then 83
  else if Nat.blt k 7921 then 0 else if Nat.beq (k % 89) 0 then 89
  else if Nat.blt k 9409 then 0 else if Nat.beq (k % 97) 0 then 97
  else if Nat.blt k 10201 then 0 else if Nat.beq (k % 101) 0 then 101
  else if Nat.blt k 10609 then 0 else if Nat.beq (k % 103) 0 then 103
  else if Nat.blt k 11449 then 0 else if Nat.beq (k % 107) 0 then 107
  else if Nat.blt k 11881 then 0 else if Nat.beq (k % 109) 0 then 109
  else if Nat.blt k 12769 then 0 else if Nat.beq (k % 113) 0 then 113
  else if Nat.blt k 16129 then 0 else if Nat.beq (k % 127) 0 then 127
  else if Nat.blt k 17161 then 0 else if Nat.beq (k % 131) 0 then 131
  else if Nat.blt k 18769 then 0 else if Nat.beq (k % 137) 0 then 137
  else if Nat.blt k 19321 then 0 else if Nat.beq (k % 139) 0 then 139
  else if Nat.blt k 22201 then 0 else if Nat.beq (k % 149) 0 then 149
  else if Nat.blt k 22801 then 0 else if Nat.beq (k % 151) 0 then 151
  else if Nat.blt k 24649 then 0 else if Nat.beq (k % 157) 0 then 157
  else if Nat.blt k 26569 then 0 else if Nat.beq (k % 163) 0 then 163
  else if Nat.blt k 27889 then 0 else if Nat.beq (k % 167) 0 then 167
  else if Nat.blt k 29929 then 0 else if Nat.beq (k % 173) 0 then 173
  else if Nat.blt k 32041 then 0 else if Nat.beq (k % 179) 0 then 179
  else if Nat.blt k 32761 then 0 else if Nat.beq (k % 181) 0 then 181
  else if Nat.blt k 36481 then 0 else if Nat.beq (k % 191) 0 then 191
  else 0

lemma firstDivU_eq (k : ℕ) : firstDivU k = firstDiv smallPrimesSq k := rfl

def isPrimeFast (k : ℕ) : Bool :=
  Nat.ble 2 k && Nat.beq (firstDivU k) 0

def phiFastAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, k =>
    if Nat.ble k 1 then k
    else
      let p := firstDivU k
      if Nat.beq p 0 then k - 1
      else
        let m := k / p
        if Nat.beq (m % p) 0 then p * phiFastAux fuel m
        else (p - 1) * phiFastAux fuel m

def phiFast (k : ℕ) : ℕ :=
  phiFastAux 16 k

def piOddAux : ℕ → ℕ → ℕ
  | 0, acc => acc
  | m + 1, acc => piOddAux m (if isPrimeFast (2 * m + 3) then acc + 1 else acc)

lemma smallPrimesSq_spec : ∀ x ∈ smallPrimesSq, Nat.Prime x.1 ∧ x.2 = x.1 * x.1 := by
  decide +kernel

lemma smallPrimesSq_sorted : smallPrimesSq.Pairwise (fun a b => a.1 ≤ b.1) := by
  decide +kernel

lemma mem_smallPrimesSq_of_prime {p : ℕ} (hp : p.Prime) (hle : p ≤ 191) :
    (p, p * p) ∈ smallPrimesSq := by
  have h : ∀ n ≤ 191, Nat.Prime n → (n, n * n) ∈ smallPrimesSq := by decide +kernel
  exact h p hle hp

lemma firstDiv_ne_zero_spec : ∀ (ps : List (ℕ × ℕ)) (k : ℕ),
    (∀ x ∈ ps, x.2 = x.1 * x.1) →
    firstDiv ps k ≠ 0 →
    ∃ x ∈ ps, x.1 = firstDiv ps k ∧ x.1 * x.1 ≤ k ∧ x.1 ∣ k
  | [], _, _, h => absurd rfl h
  | (p, p2) :: ps, k, hsq, h => by
    unfold firstDiv at h ⊢
    have hp2 : p2 = p * p := hsq (p, p2) List.mem_cons_self
    by_cases h1 : Nat.blt k p2 = true
    · rw [if_pos h1] at h
      exact absurd rfl h
    · rw [if_neg h1] at h ⊢
      by_cases h2 : Nat.beq (k % p) 0 = true
      · rw [if_pos h2] at h ⊢
        have hlt : ¬ k < p * p := by
          rw [← hp2]
          intro hc; exact h1 (Nat.blt_eq.mpr hc)
        exact ⟨(p, p2), List.mem_cons_self, rfl, Nat.not_lt.mp hlt,
          Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h2)⟩
      · rw [if_neg h2] at h ⊢
        obtain ⟨x, hx, heq, hle, hd⟩ :=
          firstDiv_ne_zero_spec ps k (fun y hy => hsq y (List.mem_cons_of_mem _ hy)) h
        exact ⟨x, List.mem_cons_of_mem _ hx, heq, hle, hd⟩

lemma firstDiv_ne_zero_of_dvd : ∀ (ps : List (ℕ × ℕ)),
    ps.Pairwise (fun a b => a.1 ≤ b.1) →
    (∀ x ∈ ps, 0 < x.1 ∧ x.2 = x.1 * x.1) →
    ∀ (p k : ℕ), (p, p * p) ∈ ps → p * p ≤ k → p ∣ k → firstDiv ps k ≠ 0
  | [], _, _, _, _, hp, _, _ => absurd hp List.not_mem_nil
  | (q, q2) :: ps, hsort, hspec, p, k, hp, hsq, hdvd => by
    unfold firstDiv
    rw [List.pairwise_cons] at hsort
    have hqspec : 0 < q ∧ q2 = q * q := hspec (q, q2) List.mem_cons_self
    rcases List.mem_cons.mp hp with hpair | hmem
    · injection hpair with hpq hpq2
      subst hpq; subst hpq2
      have h1 : ¬ Nat.blt k (p * p) = true := by
        intro hc; have := Nat.blt_eq.mp hc; omega
      have h2 : Nat.beq (k % p) 0 = true := Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd hdvd)
      rw [if_neg h1, if_pos h2]
      exact Nat.ne_of_gt hqspec.1
    · have hqp : q ≤ p := hsort.1 (p, p * p) hmem
      have hqsq : q2 ≤ k := by
        rw [hqspec.2]
        exact le_trans (Nat.mul_le_mul hqp hqp) hsq
      have h1 : ¬ Nat.blt k q2 = true := by
        intro hc; have := Nat.blt_eq.mp hc; omega
      rw [if_neg h1]
      by_cases h2 : Nat.beq (k % q) 0 = true
      · rw [if_pos h2]
        exact Nat.ne_of_gt hqspec.1
      · rw [if_neg h2]
        exact firstDiv_ne_zero_of_dvd ps hsort.2
          (fun y hy => hspec y (List.mem_cons_of_mem _ hy)) p k hmem hsq hdvd

lemma isPrimeFast_iff {k : ℕ} (hk : k ≤ 32957) : isPrimeFast k = true ↔ k.Prime := by
  unfold isPrimeFast
  rw [firstDivU_eq, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
  constructor
  · rintro ⟨hk2, hfd⟩
    by_contra hnp
    have hp := Nat.minFac_prime (by omega : k ≠ 1)
    have hd := Nat.minFac_dvd k
    have hsq : k.minFac * k.minFac ≤ k := by
      have h := Nat.minFac_sq_le_self (by omega : 0 < k) hnp
      rwa [sq] at h
    have hple : k.minFac ≤ 191 := by
      by_contra hgt
      have : 192 * 192 ≤ k.minFac * k.minFac := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hmem := mem_smallPrimesSq_of_prime hp hple
    exact firstDiv_ne_zero_of_dvd smallPrimesSq smallPrimesSq_sorted
      (fun x hx => ⟨(smallPrimesSq_spec x hx).1.pos, (smallPrimesSq_spec x hx).2⟩)
      k.minFac k hmem hsq hd hfd
  · intro hkp
    refine ⟨hkp.two_le, ?_⟩
    by_contra hne
    obtain ⟨x, hx, heq, hsq, hdvd⟩ :=
      firstDiv_ne_zero_spec smallPrimesSq k (fun y hy => (smallPrimesSq_spec y hy).2) hne
    have hqp := (smallPrimesSq_spec x hx).1
    have hq2 := hqp.two_le
    rcases hkp.eq_one_or_self_of_dvd x.1 hdvd with h1 | hself
    · omega
    · rw [hself] at hsq
      nlinarith

lemma phiFastAux_eq : ∀ fuel k, k ≤ 32957 → k < 2 ^ fuel → phiFastAux fuel k = Nat.totient k
  | 0, k, _, hlt => by
    have hk0 : k = 0 := by omega
    subst hk0
    rfl
  | fuel + 1, k, hle, hlt => by
    unfold phiFastAux
    by_cases hk1 : Nat.ble k 1 = true
    · rw [if_pos hk1]
      have hk1' : k ≤ 1 := Nat.ble_eq.mp hk1
      interval_cases k <;> rfl
    · rw [if_neg hk1]
      have hk2 : 2 ≤ k := by
        have : ¬ k ≤ 1 := fun h => hk1 (Nat.ble_eq.mpr h)
        omega
      dsimp only
      by_cases hp0 : Nat.beq (firstDivU k) 0 = true
      · rw [if_pos hp0]
        have hkp : k.Prime := (isPrimeFast_iff hle).mp (by
          unfold isPrimeFast
          rw [Bool.and_eq_true, Nat.ble_eq]
          exact ⟨hk2, hp0⟩)
        exact (Nat.totient_prime hkp).symm
      · rw [if_neg hp0]
        have hne : firstDiv smallPrimesSq k ≠ 0 := by
          rw [← firstDivU_eq]
          intro h0; exact hp0 (Nat.beq_eq.mpr h0)
        obtain ⟨x, hx, heq, _, hdvd⟩ :=
          firstDiv_ne_zero_spec smallPrimesSq k (fun y hy => (smallPrimesSq_spec y hy).2) hne
        have hp : (firstDivU k).Prime := by
          rw [firstDivU_eq, ← heq]
          exact (smallPrimesSq_spec x hx).1
        have hdvd' : firstDivU k ∣ k := by
          rw [firstDivU_eq, ← heq]; exact hdvd
        have hp2 : 2 ≤ firstDivU k := hp.two_le
        set p := firstDivU k
        set m := k / p
        have hkm : p * m = k := Nat.mul_div_cancel' hdvd'
        have hmle : m ≤ 32957 := by nlinarith
        have hmlt : m < 2 ^ fuel := by
          have : 2 * m ≤ k := by nlinarith
          have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
          omega
        by_cases hmp : Nat.beq (m % p) 0 = true
        · rw [if_pos hmp, phiFastAux_eq fuel m hmle hmlt, ← hkm]
          exact (Nat.totient_mul_of_prime_of_dvd hp
            (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hmp))).symm
        · rw [if_neg hmp, phiFastAux_eq fuel m hmle hmlt, ← hkm]
          have hnd : ¬ p ∣ m := fun hd => hmp (Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd hd))
          exact (Nat.totient_mul_of_prime_of_not_dvd hp hnd).symm

lemma phiFast_eq {k : ℕ} (hk : k ≤ 32957) : phiFast k = Nat.totient k :=
  phiFastAux_eq 16 k hk (by omega)

lemma piOddAux_eq : ∀ m acc, 2 * m + 1 ≤ 32957 →
    piOddAux m acc + 1 = acc + Nat.primeCounting (2 * m + 2)
  | 0, acc, _ => by
    unfold piOddAux
    have h2 : Nat.primeCounting 2 = 1 := by decide
    rw [h2]
  | m + 1, acc, hle => by
    unfold piOddAux
    have hstep : Nat.primeCounting (2 * (m + 1) + 2) =
        Nat.primeCounting (2 * m + 2) + (if (2 * m + 3).Prime then 1 else 0) := by
      have h2m4 : ¬ (2 * m + 4).Prime := by
        intro hp
        have hd : 2 ∣ 2 * m + 4 := ⟨m + 2, by omega⟩
        rcases hp.eq_one_or_self_of_dvd 2 hd with h | h <;> omega
      have h1 : Nat.primeCounting (2 * (m + 1) + 2) = Nat.primeCounting (2 * m + 3) := by
        rw [show 2 * (m + 1) + 2 = (2 * m + 3) + 1 by omega]
        simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]
        rw [show 2 * m + 3 + 1 = 2 * m + 4 by omega, if_neg h2m4, add_zero]
      rw [h1]
      rw [show 2 * m + 3 = (2 * m + 2) + 1 by omega]
      simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]
    have hrec := piOddAux_eq m (if isPrimeFast (2 * m + 3) then acc + 1 else acc) (by omega)
    rw [hrec, hstep]
    by_cases hp : (2 * m + 3).Prime
    · have ht : isPrimeFast (2 * m + 3) = true := (isPrimeFast_iff (by omega)).mpr hp
      rw [if_pos ht, if_pos hp]
      omega
    · have hf : isPrimeFast (2 * m + 3) = false := by
        cases h : isPrimeFast (2 * m + 3)
        · rfl
        · exact absurd ((isPrimeFast_iff (by omega)).mp h) hp
      rw [hf, if_neg (by decide), if_neg hp]
      omega

lemma piOddAux_31957 : piOddAux 15978 1 = 3428 := by
  decide +kernel

lemma primeCounting_succ_eq (m : ℕ) :
    Nat.primeCounting (m + 1) = Nat.primeCounting m + if (m + 1).Prime then 1 else 0 :=
  Nat.count_succ Nat.Prime (m + 1)

lemma primeCounting_succ_of_not_prime {m : ℕ} (h : ¬ (m + 1).Prime) :
    Nat.primeCounting (m + 1) = Nat.primeCounting m := by
  have hs := primeCounting_succ_eq m
  rw [if_neg h, add_zero] at hs
  exact hs

lemma primeCounting_31957 : Nat.primeCounting 31957 = 3428 := by
  have h := piOddAux_eq 15978 1 (by omega)
  have h1 : 2 * 15978 + 2 = 31958 := by omega
  rw [h1, piOddAux_31957] at h
  have h31958 : ¬ Nat.Prime (31957 + 1) := by
    intro hp
    have hd : 2 ∣ 31957 + 1 := ⟨15979, by omega⟩
    rcases hp.eq_one_or_self_of_dvd 2 hd with h' | h' <;> omega
  have hstep : Nat.primeCounting 31958 = Nat.primeCounting 31957 :=
    primeCounting_succ_of_not_prime h31958
  omega

-- 100% tail-recursive unpackers
def unpack15WordRev : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | fuel + 1, w, acc =>
    let v := w % 32768
    if Nat.beq v 0 then acc
    else unpack15WordRev fuel (w / 32768) (v :: acc)

def unpackList15Rev : List ℕ → List ℕ → List ℕ
  | [], acc => acc
  | w :: ws, acc => unpackList15Rev ws (unpack15WordRev 8 w acc)

def unpack16WordRev : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | fuel + 1, w, acc =>
    let v := w % 65536
    if Nat.beq v 0 then acc
    else unpack16WordRev fuel (w / 65536) (v :: acc)

def unpackList16Rev : List ℕ → List ℕ → List ℕ
  | [], acc => acc
  | w :: ws, acc => unpackList16Rev ws (unpack16WordRev 8 w acc)

def splitTokensAux : List ℕ → List ℕ → List (List ℕ) → List (List ℕ)
  | [], [], acc => acc.reverse
  | [], cur, acc => (cur.reverse :: acc).reverse
  | x :: xs, cur, acc =>
    if Nat.beq x 65535 then splitTokensAux xs [] (cur.reverse :: acc)
    else splitTokensAux xs (x :: cur) acc

def splitTokens (ts : List ℕ) : List (List ℕ) :=
  splitTokensAux ts [] []

-- Lower bound witness A0
def a0Chunk0 : List ℕ :=
[
  263760508769654711801223530888698280, 261083151471694492291376487003199832, 258649188040436020818725428666439970, 255403920797466783927058844986382560,
  251996362090169476795325801056770188, 248832217057370147963688244126947380, 245992583150664561092397247522740204, 243315215948503994996478269520287656,
  240637858650241523277873839432406892, 238203895219134181368154881784944422, 235526535444840499210577744097122024, 233011442375318529866012971009906348,
  230658608582852459005232539201508964, 227007663436040320036908765908571690, 224086904842755834571147376777958874, 220841632647724195248349818203739522,
  218164262969759103833287956654265662, 215527463062685912730744692837913854, 212322753211661553539423969496798384, 210375573800061997396585071359825004,
  208022746197673914587389720438510654, 205751049471111561169903616196940796, 200964274531365552207718007677981624, 199260477845309601235476577650348888,
  196826514414580039420663311044121384, 194149157116090898722848648570409710, 191634078902227201651184353840075434, 188713315357333688606974718323397226,
  185549160420787364983517833582678542, 183196329103974680655365037250646488, 180194443348457921592916975641039256, 177354806965721151953121236459458900,
  174596312601328275365338552190832908, 172162356597710025769699966701080766, 169322727642840167738854785377308802, 166807642001033987358611557580869704,
  164373666190224000386965766256857088, 161777441006256213921591754781429700, 158532176239167078659960259442053010, 156422723933851212667335353407704894,
  152690656576869172556722652877229816, 150743483355952074292523672813244078, 147822714858920607870915824156348024, 144171784567842271367976428776918572,
  142224598967146990931274750770286044, 139384979916175236502664296652410278, 136626490503693655842636489370176868, 134192524596328416066864581612145948,
  131352898117414187553469426567875804, 129324597734340366638147339861953700, 126484986111159970566940143947877488, 123969880662010934777183751191465000,
  121049117116815176443293878075526116, 119101951323916123962945067142810530, 116667982941048604158554966284503924, 114315156575996088501630911859198776,
  110907615200463808110579671891380980, 107418926854751919661846137740004012, 105552885747827254442823868937210452, 103767981707486378169104988422146594,
  100928362656590188522101340391082490, 99224583302828190089491692890950060, 96790624823707665077343166668867970, 93545330345906462015409360233171280,
  90624589083404734920851084727945470, 88515141729924600074937215653251252, 85351006601250066883456236970051710, 83079295019180552308694682005145650,
  80969864997389890951352360841709562, 78454764500076565555086592686622666, 75777402249978394972980661727397768, 73911363619311623007551257684543304,
  71477397712324177162235696787228440, 69530226967438287031799757430163164, 66771740030685678438874914176632496, 64581165515048809412271025048127082,
  61984940331005467388802989345211956, 59550984327840581116843198969677298, 57279287601429345732370446874510778, 54601915447357502155792515759474042,
  52167959444268164523623627128964408, 50220786223351077789061929221588226, 48354747592684315047426793826288850, 45920784161576959302579412152288418,
  43892476350711786947594214001738854, 41296253642472972548760214454142004, 39105692744252105054632168360707064, 37077378743384481759060000415548350,
  35130212950409873721391245064143756, 32777386585584040879087334913213278, 31073607231822035529370890490741538, 28883037667794214834576427660804860,
  26935866923059454267002209510949570, 24501910919894556465334770382733968, 22473598156740308088111241366078036, 20769823755116269951343660534530596,
  19147186419395963093034003857080828, 17200013198705559173409126752780754, 15252844929624178220581666274541980, 13305671708707098403760115125780842,
  11520761478817134513414506989551932, 10060389609815129799045509863244054, 8356615208077759478797300250575092, 6733972920823973681935862785474762,
  5516991205194727569035309662470309, 4218871185495046524807516088303744, 2596232611985813802902334395514974, 1379253372463331381366230636888126,
  567926038607322021656506095501344, 40567295200723319094449036132364
]

def a0Chunk1 : List ℕ :=
[
  595671993610391129108694371378018744, 592021063319388373528544266795825482, 587883303203434022608436645504366840, 585205943428913685306003604615018648,
  581392776144531314710119156202027094, 578390850774102145873053193600448500, 575713500903328789527874040809732014, 572549333587230948099157222878558036,
  569466318192997350900180070829668124, 566545567027428670540274623068780240, 563787087518542952803783623493891724, 560947446184121574662679922548028998,
  557296498562109391732116504167790078, 554051218938455234492219069161223588, 550968193640474635583330613853828438, 548534230209820631631680277256746248,
  544558766508896672636653949483889844, 541638002964154282237002940609803358, 539690827267205989674802701218362402, 536770076101939554605492312648594412,
  532956864250506832387229012932047774, 528819128893731093386633487394091856, 525817240661729744420069917210718948, 522166302943162297155532004744835736,
  518353098519672060550775845043319364, 516081381985464583374469968864096744, 513485159277301319921551389611864494, 510807799503083237134070609335234924,
  508130444680700837068627328365244702, 504479494582657448310495737245282530, 501234217436016774490946837720346770, 497664411831366223160798635951403066,
  494743640858530240643419932011474922, 492228552740088379996023205833289624, 489145537345930333743031829939105632, 485251190904851748135243333867613964,
  481762497606699649489020002044489384, 478922878555879008482088742545731160, 475758726095137212482562191485840914, 473324760188149759719717598652149186,
  470890796756891279023342651149462918, 467158754159541170345255512295222610, 463832310235226885048975742486457592, 461803997471997064972194169423539368,
  458964375944918565298892985939143794, 456205911291464434714276363427327018, 452554941385171461593712534422170576, 448741732011054433497692125649775498,
  446307766102858027244553817352842032, 443630408804822249869995688135502580, 440628528000612286931373707775584944, 438032305293053507141482838288640612,
  435354945518684299402544880255314476, 431460596600970045057521642935626196, 428702102236803848978375347648932228, 425294590572361453376653573788477762,
  422860594953906342646539875723127018, 420183227751670202544938368411904178, 417343603748862735416853540843235440, 413936062373103779128570416688801816,
  411907747133918338758484942599694298, 407526642669392746238643955852060556, 405092654478728998477478784044050234, 401441711807948030748515052381087478,
  399088882967544350789791289034352292, 396086999687454306975128718943725164, 393166241094245400126454389688378906, 389515288519717439910740253176964548,
  387649254841037503289906818508006782, 384890760476493524810293315123422536, 380834164661652706775280224189359354, 378319056736850252170249633444668582,
  374911502981993141401018683469079650, 372071888881950386859723861178983444, 368826594403242475597458051855950798, 365662454322656632642390056800494452,
  362985089596527258538418226974237488, 359902071726262457818067774448018152, 356737929169796557044896700589089428, 352843585203918024622790231581794894,
  349192625202656550730677080758100472, 346515265427305040033137505456759170, 344081304472682234992159662721540428, 341079426144654591302714665944293646,
  338158667551143434552251891820404946, 335319041072078115675889100679749764, 332560554135703287178010685956235336, 330451109258027643062257526018744320,
  327286954322463599337775863397228496, 324771861252034914875561166014652278, 321851115039359787283955723074936642, 318686947722506362606223359705751288,
  315522810117725047276070890814381726, 312602058952231927085593637692186200, 309437901539956638312985013996953110, 306517130567422896474304240292666824,
  303920905383303998892742182509682034, 301486944427925596767479634968911164, 298241654901808979147931104065363194, 295077517296423214743240484249345202,
  292237888341855574332311267237960798, 289317132224300058627809847955430418, 286558630432115835212331556383562702, 284449197934293979556284262680828818,
  280960519492102377720758311462509398, 278526556061372825128894843475532554, 275119007257671403979621278452161224, 272279383254561689255028026620123770,
  269602023480419138965944528152762928, 267086937838688537202647616300784110
]

def a0Chunk2 : List ℕ :=
[
  947460839043970763220574371325500268, 943809893897385300148708387377929018, 940889142731967723986687850556447456, 937157070422998846225917650709797522,
  932857063409540107708208425482345018, 930666491369556636743447194273798610, 927177812927138365928007286720584086, 923770271551757215099395566232033598,
  920687241301563116478809101401479408, 917685353069939568359949415710218400, 915007988343810201173928828138313812, 912168369292914011526362222637439000,
  907219317744120394524386559850797006, 905109875342475967765416597246007122, 901702326538925673873091394800342810, 897970244325983118505389105151760082,
  894643852396510550107546365954578028, 891398555441846979351589929154270732, 888315532619822003042340973886395856, 884583457835048618410086787941356924,
  882230616614413360672675721546257700, 879796655659186076580778384905098470, 876145740224521620964450350759498924, 873630617442776396568402132084741212,
  869979677248102176389127722661663752, 866815517359871253487805283903558574, 862921175870326160653661799684133718, 859757025885691096063767933446542094,
  856592865997233499571056666960810692, 851968362714094899979401151441425008, 848885320083895901782780038727815686, 846451356653544138510249855570104764,
  843043807849464918819045063704400250, 839149493594902917106203776122376468, 836958904223758896145907590094737612, 834687195117418358250005418543173778,
  830630599302653079631903797331054658, 827709835757684001806298469476093936, 825032478459043740768994109764685740, 822598512552585220722698862889946982,
  818866445194847560469019523843641130, 815053258103273457109024981370818262, 811889073455183910736481123103624820, 807183450437226565081245833833106988,
  804343804150667228949580110445759924, 801828693749077994491830456095231336, 799232473517172612763782253120539940, 796473969249712792134305904132574448,
  792579647566981647357540069163289766, 790145669279762653709848157979167822, 786332464856725764288151210314845200, 782438123367331768734293270715124658,
  779517374677189815150825371932248900, 776758872885156709768853020158806788, 773351316653966170940029687205612232, 770430560536183981644420897991379560,
  767347545141799245658787756087134744, 764345666813998277866785721811093968, 761181511877603076888520814624065942, 758260748332709556926711776279218498,
  755664525624546302697446700268472574, 752743764555155069681995997488105662, 749336215751604757341800804245981306, 745441881689926580729138314798975008,
  742439993458151942248085079262578620, 739032461986139980751762044029585272, 734164527696587271922570190008239902, 731324908645313265284780102861932204,
  728890920455178436405317353734358634, 725970166813200767816672824808523288, 721589069776315422538469292487755226, 718181498689164366147346692784473466,
  715666398191851033832918563257468194, 712502230876282118203785043663537382, 708851300584674846677960671099372694, 705768282714863400057002135911941174,
  703334311855662440664086104606524404, 699602232118599977702695007689786286, 695545628876118907813865862692160328, 693030523426818719402325066791666424,
  690921090929147974862184305764418230, 686458822162979990528872055582638722, 683862596978936630057885838443037204, 680455048175688567620253197795738062,
  675992816548552879901464218397917554, 673153175213980381420941167483437330, 670638064812617822860141909457977546, 667798438333703612793842669696729232,
  664553151283089277508825724883910716, 661713529755859636743307004422275060, 658062587085078657484494918730792880, 655628631081838217960495191656480600,
  652221074850421005540564478034460432, 649219189094753109997655273061891788, 645081471069969066718148106210852472, 642241824783409730586623126755098138,
  639077669846636714924822206426725830, 635913519862228351596714807145479554, 632505983438985144922692202158964020, 629341816122131711021728549087231202,
  626664456347762489446958463479004308, 623662573068125806649427931715746890, 620336153902990121744430419108510722, 616928602623333066466443049760865206,
  613439953892835791576411226495204180, 611492748484722079419726436298537742, 608409747946675652622131809435073244, 606624821622507347176318662202374800,
  603460681542148210095145364996373080, 599809724016237893586528819940440594
]

def a0Chunk3 : List ℕ :=
[
  1123928703658097877, 1294260061919433699628517066511678659, 1290568558143681131959337313777515680, 1288134589760662487204123332384226364,
  1283753467964447465007290967836621828, 1280913829105755012814530054044679058, 1278155339692895626694760482941533008, 1275964772604823430905026306161933066,
  1271827032296060835807810712640977624, 1269230802160106225526985372606954094, 1265011949544996316531867537347082802, 1261685522951691456279876644391320004,
  1258034570377163479922628107506317674, 1253653436201699159846294768262150418, 1249921368843810397700643864020482220, 1247568535051117620965968755837991000,
  1244404390018696097594213698070476828, 1240672307805980195064820597786769352, 1238806259271641990783194887735441266, 1234587409132034354898462545526093630,
  1231423241815860944076945487511189212, 1228259096783061608327567803150530186, 1225176086340890390501150779189720642, 1222985496969066341849651614154388980,
  1219740232201977199670772566150903234, 1215196823893874259784443819327059312, 1213006249377557344618555824095720700, 1210004363622040594779761276465411270,
  1206353425903095353585118869450028152, 1202945869671678113494790596057003046, 1199376054163356132153937230150595532, 1195968512787974974407796449808511862,
  1192804360327459838164671080741040932, 1189153412704767592955048404554773206, 1186719441845793314070135413468066426, 1182257200315212881461737825872015930,
  1179904351666332932020681606072332748, 1175766606406187982936125112473448850, 1172521331734747369219224317699060018, 1170168492990067766363958597842333922,
  1167410002339948391709004815888773292, 1163515667039952386492262128362352742, 1160351502199885720914591381225697272, 1156051502613764986654471280101453744,
  1152643971141828587633771270967029574, 1148668477730268146372073555047575292, 1145260956162154297701146162610400920, 1141691128274054097293105667659034180,
  1138202442404373396225407347359051240, 1135525075202061693648393892264439188, 1131143968262184946050406749229182292, 1128791119613229434133797876370599132,
  1125870356068109265945787901028560038, 1122381687529891339410858427714464872, 1119542066003190629055659024494980110, 1116134502343679796847990069096901580,
  1113213746226275401481852417079143278, 1110049601193778304105118551803652900, 1107372236467497811967992608720906978, 1102747710900834028494415668915038880,
  1099989216535761114991846808863271460, 1096338283768802704530043994788424168, 1092525059537969577927425853068962166, 1088874144102549518308721130080397614,
  1086196769472597586937236534650824916, 1082789213241482617502128237602760844, 1080355239906401563396846878790871094, 1076947691103757984622523425033644034,
  1073296763287804136523166672642664358, 1069889214484178264014176616343365464, 1066968443511342269966879170303190782, 1063317498365210151771877502507968182,
  1059423161828029699742493953210869342, 1056015630354959886647567275552630258, 1053013719839357851276714509270607272, 1049930704445577564365760257927439712,
  1046766551984986881788053636828062996, 1042872232778815866332736988324717766, 1039464671595336230728103045876049002, 1036543898146393493742872671210202130,
  1033136356770785646264230879526544312, 1030134471014966653441317619943760744, 1027457106288837267807497409245635362, 1025023140381849831185624248578040548,
  1022102384264294324704987462392242864, 1018451434166704266988099171451888218, 1016260867078329842048952496428048904, 1013096722045303828096851813928690122,
  1010175970879735175407625433128067464, 1007092955485577119931050916293468468, 1004172184513421153575871281590853874, 1000277845499529451885830336452518058,
  996383508960988930638419791691604044, 993949538102467987407280563469246442, 990704285714477018156515661821796272, 986891068911284113431684089939386198,
  984457098052385385492827269521891074, 981211798621917303253982296730066606, 977560868331670126311091376185958008, 973909908328595210654041169778531864,
  970258963182160844862390305870601656, 965958968548706999003116325696789858, 962794823515454306847448166439673086, 959630656199280902943741619632757936,
  956466508691130407504531739083037799, 952734451237366424857573375015607310, 949894809902793919459028723840736180
]

def a0List : List ℕ :=
  unpackList15Rev a0Chunk0 (unpackList15Rev a0Chunk1 (unpackList15Rev a0Chunk2 (unpackList15Rev a0Chunk3 ([]))))

def checkA0Aux (prevK prevPhi : ℕ) : List ℕ → Bool
  | [] => true
  | k :: ks =>
    let ph := phiFast k
    if Nat.blt prevK k && Nat.ble k 31957 && Nat.ble prevPhi ph && Nat.ble ph 31956 then
      checkA0Aux k ph ks
    else false

def checkA0 : Bool :=
  Nat.beq a0List.length 3492 && checkA0Aux 0 0 a0List

lemma checkA0_true : checkA0 = true := by
  decide +kernel

lemma checkA0Aux_spec : ∀ (xs : List ℕ) (pk pp : ℕ), checkA0Aux pk pp xs = true →
    (∀ x ∈ xs, pk < x ∧ x ≤ 31957 ∧ pp ≤ phiFast x ∧ phiFast x ≤ 31956) ∧
    xs.Pairwise (fun a b => a < b ∧ phiFast a ≤ phiFast b)
  | [], _, _, _ => ⟨fun _ h => absurd h List.not_mem_nil, List.Pairwise.nil⟩
  | k :: ks, pk, pp, h => by
    unfold checkA0Aux at h
    dsimp only at h
    split_ifs at h with hc
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hc
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
    obtain ⟨ih_mem, ih_pw⟩ := checkA0Aux_spec ks k (phiFast k) h
    constructor
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hxm
      · exact ⟨h1, h2, h3, h4⟩
      · obtain ⟨ha, hb, hc', hd⟩ := ih_mem x hxm
        exact ⟨lt_trans h1 ha, hb, le_trans h3 hc', hd⟩
    · rw [List.pairwise_cons]
      exact ⟨fun b hb => ⟨(ih_mem b hb).1, (ih_mem b hb).2.2.1⟩, ih_pw⟩

lemma a0_spec :
    a0List.toFinset.card = 3492 ∧
    (∀ a ∈ a0List.toFinset, 1 ≤ a ∧ a ≤ 31957 ∧ Nat.totient a ≤ 31956) ∧
    MonotoneOn Nat.totient (a0List.toFinset : Set ℕ) := by
  have hc := checkA0_true
  unfold checkA0 at hc
  rw [Bool.and_eq_true, Nat.beq_eq] at hc
  obtain ⟨hlen, haux⟩ := hc
  obtain ⟨hmem, hpw⟩ := checkA0Aux_spec a0List 0 0 haux
  have hnodup : a0List.Nodup := hpw.imp (fun {a b} h => Nat.ne_of_lt h.1)
  have hcard : a0List.toFinset.card = 3492 := by
    rw [List.toFinset_card_of_nodup hnodup, hlen]
  have hbounds : ∀ a ∈ a0List.toFinset, 1 ≤ a ∧ a ≤ 31957 ∧ Nat.totient a ≤ 31956 := by
    intro a ha
    rw [List.mem_toFinset] at ha
    obtain ⟨h1, h2, _, h4⟩ := hmem a ha
    rw [phiFast_eq (by omega)] at h4
    exact ⟨by omega, h2, h4⟩
  have hmono : MonotoneOn Nat.totient (a0List.toFinset : Set ℕ) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, List.mem_toFinset] at ha hb
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have hle_a : a ≤ 32957 := by have := (hmem a ha).2.1; omega
      have hle_b : b ≤ 32957 := by have := (hmem b hb).2.1; omega
      rw [← phiFast_eq hle_a, ← phiFast_eq hle_b]
      have aux : ∀ l : List ℕ, l.Pairwise (fun x y => x < y ∧ phiFast x ≤ phiFast y) →
          ∀ x ∈ l, ∀ y ∈ l, x < y → phiFast x ≤ phiFast y := by
        intro l hl
        induction hl with
        | nil => intro x hx; exact absurd hx List.not_mem_nil
        | @cons u us hu hus ih =>
          intro x hx y hy hxy
          rcases List.mem_cons.mp hx with rfl | hxu
          · rcases List.mem_cons.mp hy with rfl | hyu
            · omega
            · exact (hu y hyu).2
          · rcases List.mem_cons.mp hy with rfl | hyu
            · exfalso; have := (hu x hxu).1; omega
            · exact ih x hxu y hyu hxy
      exact aux a0List hpw a ha b hb hlt
  exact ⟨hcard, hbounds, hmono⟩

lemma primeCounting_eq_card_filter (n : ℕ) :
    Nat.primeCounting n = ((Finset.range (n + 1)).filter Nat.Prime).card := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

lemma primeCounting_split {n : ℕ} (hn : 31957 ≤ n) :
    Nat.primeCounting n = 3428 + ((Finset.Ioc 31957 n).filter Nat.Prime).card := by
  rw [← primeCounting_31957, primeCounting_eq_card_filter n, primeCounting_eq_card_filter 31957]
  have hunion : (Finset.range (n + 1)).filter Nat.Prime =
      (Finset.range 31958).filter Nat.Prime ∪ (Finset.Ioc 31957 n).filter Nat.Prime := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]
    constructor
    · rintro ⟨hx, hp⟩
      by_cases h : x < 31958
      · exact Or.inl ⟨h, hp⟩
      · exact Or.inr ⟨⟨by omega, by omega⟩, hp⟩
    · rintro (⟨hx, hp⟩ | ⟨⟨_, hx⟩, hp⟩)
      · exact ⟨by omega, hp⟩
      · exact ⟨by omega, hp⟩
  have hdisj : Disjoint ((Finset.range 31958).filter Nat.Prime) ((Finset.Ioc 31957 n).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hx1 hx2
    omega
  rw [hunion, Finset.card_union_of_disjoint hdisj]

lemma lower_bound_witness {n : ℕ} (hn : 31957 ≤ n) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 n ∧ MonotoneOn Nat.totient (A : Set ℕ) ∧
      A.card = Nat.primeCounting n + 64 := by
  obtain ⟨hcard, hbounds, hmono⟩ := a0_spec
  let A0 := a0List.toFinset
  let P := (Finset.Ioc 31957 n).filter Nat.Prime
  refine ⟨A0 ∪ P, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_union, Finset.mem_Icc] at hx ⊢
    rcases hx with hx0 | hxp
    · have := hbounds x hx0
      omega
    · simp only [P, Finset.mem_filter, Finset.mem_Ioc] at hxp
      omega
  · intro a ha b hb hab
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at ha hb
    rcases ha with ha0 | hap
    · rcases hb with hb0 | hbp
      · exact hmono ha0 hb0 hab
      · have hta := (hbounds a ha0).2.2
        simp only [P, Finset.mem_filter, Finset.mem_Ioc] at hbp
        rw [Nat.totient_prime hbp.2]
        omega
    · rcases hb with hb0 | hbp
      · exfalso
        have hba := (hbounds b hb0).2.1
        simp only [P, Finset.mem_filter, Finset.mem_Ioc] at hap
        omega
      · simp only [P, Finset.mem_filter, Finset.mem_Ioc] at hap hbp
        rw [Nat.totient_prime hap.2, Nat.totient_prime hbp.2]
        omega
  · have hdisj : Disjoint A0 P := by
      rw [Finset.disjoint_left]
      intro x hx0 hxp
      have := (hbounds x hx0).2.1
      simp only [P, Finset.mem_filter, Finset.mem_Ioc] at hxp
      omega
    rw [Finset.card_union_of_disjoint hdisj, hcard, primeCounting_split hn]
    dsimp only [P]
    omega

-- Upper bound via Mirsky chains + balanced-or BitTree (zero deep thunks!)
inductive BitTree
  | leaf (mask : ℕ)
  | node (l r : BitTree)

def isFullTree : ℕ → BitTree → Prop
  | 0, .leaf _ => True
  | d + 1, .node l r => isFullTree d l ∧ isFullTree d r
  | _, _ => False

def emptyTree : ℕ → BitTree
  | 0 => .leaf 0
  | d + 1 => .node (emptyTree d) (emptyTree d)

def setBit : ℕ → ℕ → ℕ → BitTree → BitTree
  | 0, _, bit, .leaf m => .leaf (m ||| (1 <<< bit))
  | d + 1, idx, bit, .node l r =>
    if Nat.beq (idx % 2) 0 then .node (setBit d (idx / 2) bit l) r
    else .node l (setBit d (idx / 2) bit r)
  | _, _, _, t => t

def orTree : BitTree → BitTree → BitTree
  | .leaf a, .leaf b => .leaf (a ||| b)
  | .node l1 r1, .node l2 r2 => .node (orTree l1 l2) (orTree r1 r2)
  | t, _ => t

def getLeaf : ℕ → ℕ → BitTree → ℕ
  | 0, _, .leaf m => m
  | d + 1, idx, .node l r =>
    if Nat.beq (idx % 2) 0 then getLeaf d (idx / 2) l
    else getLeaf d (idx / 2) r
  | _, _, _ => 0

def getBit (d idx bit : ℕ) (t : BitTree) : Bool :=
  Nat.beq ((getLeaf d idx t >>> bit) % 2) 1

lemma isFullTree_emptyTree : ∀ d, isFullTree d (emptyTree d)
  | 0 => trivial
  | d + 1 => ⟨isFullTree_emptyTree d, isFullTree_emptyTree d⟩

lemma isFullTree_setBit : ∀ d idx bit t, isFullTree d t → isFullTree d (setBit d idx bit t)
  | 0, _, _, .leaf _, _ => trivial
  | d + 1, idx, bit, .node l r, ⟨hl, hr⟩ => by
    unfold setBit
    split_ifs
    · exact ⟨isFullTree_setBit d _ _ l hl, hr⟩
    · exact ⟨hl, isFullTree_setBit d _ _ r hr⟩

lemma isFullTree_orTree : ∀ d t1 t2, isFullTree d t1 → isFullTree d t2 → isFullTree d (orTree t1 t2)
  | 0, .leaf _, .leaf _, _, _ => trivial
  | d + 1, .node l1 r1, .node l2 r2, ⟨hl1, hr1⟩, ⟨hl2, hr2⟩ =>
    ⟨isFullTree_orTree d l1 l2 hl1 hl2, isFullTree_orTree d r1 r2 hr1 hr2⟩

lemma mod_two_eq_one_iff_testBit (m b : ℕ) : (m >>> b) % 2 = 1 ↔ m.testBit b = true := by
  rw [Nat.testBit, Nat.and_comm 1, Nat.and_one_is_mod]
  have hlt : (m >>> b) % 2 < 2 := Nat.mod_lt _ (by decide)
  constructor
  · intro h; rw [h]; decide
  · intro h
    cases heq : (m >>> b) % 2 with
    | zero => rw [heq] at h; exact absurd h (by decide)
    | succ k => omega

lemma getLeaf_emptyTree : ∀ d idx, getLeaf d idx (emptyTree d) = 0
  | 0, _ => rfl
  | d + 1, idx => by
    unfold emptyTree getLeaf
    split_ifs <;> exact getLeaf_emptyTree d (idx / 2)

lemma getBit_emptyTree (d idx bit : ℕ) : getBit d idx bit (emptyTree d) = false := by
  unfold getBit
  rw [getLeaf_emptyTree]
  simp only [Nat.zero_shiftRight, Nat.zero_mod]
  decide

lemma getBit_orTree : ∀ d idx bit t1 t2,
    isFullTree d t1 → isFullTree d t2 →
    getBit d idx bit (orTree t1 t2) = true →
    getBit d idx bit t1 = true ∨ getBit d idx bit t2 = true
  | 0, _, bit, .leaf a, .leaf b, _, _, h => by
    unfold getBit orTree getLeaf at h
    unfold getBit getLeaf
    rw [Nat.beq_eq, mod_two_eq_one_iff_testBit, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with ha | hb
    · left; rw [Nat.beq_eq, mod_two_eq_one_iff_testBit]; exact ha
    · right; rw [Nat.beq_eq, mod_two_eq_one_iff_testBit]; exact hb
  | d + 1, idx, bit, .node l1 r1, .node l2 r2, ⟨hl1, hr1⟩, ⟨hl2, hr2⟩, h => by
    unfold getBit orTree getLeaf at h
    unfold getBit getLeaf
    by_cases hp : Nat.beq (idx % 2) 0 = true
    · simp only [if_pos hp] at h ⊢
      exact getBit_orTree d (idx / 2) bit l1 l2 hl1 hl2 h
    · simp only [if_neg hp] at h ⊢
      exact getBit_orTree d (idx / 2) bit r1 r2 hr1 hr2 h

lemma getBit_setBit : ∀ d idx bit idx' bit' t,
    idx < 2 ^ d → idx' < 2 ^ d →
    getBit d idx bit (setBit d idx' bit' t) = true →
    (idx = idx' ∧ bit = bit') ∨ getBit d idx bit t = true
  | 0, idx, bit, idx', bit', t, hi, hi', h => by
    have h0 : idx = 0 := by omega
    have h0' : idx' = 0 := by omega
    subst h0; subst h0'
    cases t with
    | leaf m =>
      unfold getBit setBit getLeaf at h
      unfold getBit getLeaf
      rw [Nat.beq_eq, mod_two_eq_one_iff_testBit, Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with hm | hb
      · right
        rw [Nat.beq_eq, mod_two_eq_one_iff_testBit]
        exact hm
      · left
        refine ⟨rfl, ?_⟩
        rw [Nat.testBit_shiftLeft] at hb
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
        have h1 : bit - bit' = 0 := by
          by_contra hne
          have := hb.2
          rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at this
          exact hne this
        omega
    | node l r =>
      unfold setBit at h
      exact Or.inr h
  | d + 1, idx, bit, idx', bit', t, hi, hi', h => by
    cases t with
    | leaf m =>
      unfold setBit at h
      exact Or.inr h
    | node l r =>
      unfold setBit at h
      have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      have hdi : idx / 2 < 2 ^ d := by omega
      have hdi' : idx' / 2 < 2 ^ d := by omega
      by_cases hp' : Nat.beq (idx' % 2) 0 = true
      · rw [if_pos hp'] at h
        unfold getBit getLeaf at h ⊢
        by_cases hp : Nat.beq (idx % 2) 0 = true
        · rw [if_pos hp] at h ⊢
          rcases getBit_setBit d (idx / 2) bit (idx' / 2) bit' l hdi hdi' h with ⟨heq, hbeq⟩ | hold
          · left
            have hm1 : idx % 2 = 0 := Nat.eq_of_beq_eq_true hp
            have hm2 : idx' % 2 = 0 := Nat.eq_of_beq_eq_true hp'
            exact ⟨by omega, hbeq⟩
          · exact Or.inr hold
        · rw [if_neg hp] at h ⊢
          exact Or.inr h
      · rw [if_neg hp'] at h
        unfold getBit getLeaf at h ⊢
        by_cases hp : Nat.beq (idx % 2) 0 = true
        · rw [if_pos hp] at h ⊢
          exact Or.inr h
        · rw [if_neg hp] at h ⊢
          rcases getBit_setBit d (idx / 2) bit (idx' / 2) bit' r hdi hdi' h with ⟨heq, hbeq⟩ | hold
          · left
            have hm1 : idx % 2 ≠ 0 := fun hz => hp (Nat.beq_eq.mpr hz)
            have hm2 : idx' % 2 ≠ 0 := fun hz => hp' (Nat.beq_eq.mpr hz)
            exact ⟨by omega, hbeq⟩
          · exact Or.inr hold

def addChainBits : List ℕ → BitTree → BitTree
  | [], t => t
  | k :: ks, t => addChainBits ks (setBit 10 (k / 64) (k % 64) t)

def buildTreeSeq : List (List ℕ) → BitTree → BitTree
  | [], t => t
  | ch :: cs, t => buildTreeSeq cs (addChainBits ch t)

def buildTreeBal : ℕ → List (List ℕ) → BitTree
  | 0, cs => buildTreeSeq cs (emptyTree 10)
  | n + 1, cs =>
    if Nat.ble cs.length 8 then buildTreeSeq cs (emptyTree 10)
    else
      let mid := cs.length / 2
      orTree (buildTreeBal n (cs.take mid)) (buildTreeBal n (cs.drop mid))

lemma isFullTree_addChainBits : ∀ ch t, isFullTree 10 t → isFullTree 10 (addChainBits ch t)
  | [], _, ht => ht
  | _ :: ks, t, ht => isFullTree_addChainBits ks _ (isFullTree_setBit 10 _ _ t ht)

lemma isFullTree_buildTreeSeq : ∀ cs t, isFullTree 10 t → isFullTree 10 (buildTreeSeq cs t)
  | [], _, ht => ht
  | ch :: cs, t, ht => isFullTree_buildTreeSeq cs _ (isFullTree_addChainBits ch t ht)

lemma isFullTree_buildTreeBal : ∀ fuel cs, isFullTree 10 (buildTreeBal fuel cs)
  | 0, cs => isFullTree_buildTreeSeq cs _ (isFullTree_emptyTree 10)
  | n + 1, cs => by
    unfold buildTreeBal
    split_ifs
    · exact isFullTree_buildTreeSeq cs _ (isFullTree_emptyTree 10)
    · exact isFullTree_orTree 10 _ _ (isFullTree_buildTreeBal n _) (isFullTree_buildTreeBal n _)

def checkLeavesAux : ℕ → BitTree → Bool
  | 0, t => Nat.beq ((getLeaf 10 0 t) ||| 1) 18446744073709551615
  | i + 1, t =>
    if Nat.beq (getLeaf 10 (i + 1) t) 18446744073709551615 then checkLeavesAux i t
    else false

def checkLeaves (t : BitTree) : Bool :=
  Nat.beq ((getLeaf 10 514 t) % 4611686018427387904) 4611686018427387903 &&
    checkLeavesAux 513 t

lemma full64_bits : ∀ b < 64, Nat.testBit 18446744073709551615 b = true := by
  decide +kernel

lemma full62_bits : ∀ b < 62, Nat.testBit 4611686018427387903 b = true := by
  decide +kernel

lemma checkLeavesAux_spec : ∀ n t, checkLeavesAux n t = true →
    (getLeaf 10 0 t ||| 1 = 18446744073709551615) ∧
    (∀ i, 1 ≤ i → i ≤ n → getLeaf 10 i t = 18446744073709551615)
  | 0, t, h => by
    unfold checkLeavesAux at h
    exact ⟨Nat.eq_of_beq_eq_true h, fun i h1 h2 => by omega⟩
  | n + 1, t, h => by
    unfold checkLeavesAux at h
    split_ifs at h with hcur
    obtain ⟨h0, hrest⟩ := checkLeavesAux_spec n t h
    refine ⟨h0, ?_⟩
    intro i hi1 hi2
    rcases eq_or_lt_of_le hi2 with rfl | hlt
    · exact Nat.eq_of_beq_eq_true hcur
    · exact hrest i hi1 (by omega)

lemma checkLeaves_spec (t : BitTree) (h : checkLeaves t = true) :
    ∀ k, 1 ≤ k → k ≤ 32957 → getBit 10 (k / 64) (k % 64) t = true := by
  unfold checkLeaves at h
  rw [Bool.and_eq_true] at h
  have h514 : getLeaf 10 514 t % 4611686018427387904 = 4611686018427387903 :=
    Nat.eq_of_beq_eq_true h.1
  obtain ⟨h0, hmid⟩ := checkLeavesAux_spec 513 t h.2
  intro k hk1 hk2
  unfold getBit
  rw [Nat.beq_eq, mod_two_eq_one_iff_testBit]
  set idx := k / 64
  set b := k % 64
  have hb64 : b < 64 := Nat.mod_lt k (by decide)
  by_cases hidx0 : idx = 0
  · rw [hidx0]
    have hbpos : 1 ≤ b := by omega
    have hor : (getLeaf 10 0 t ||| 1).testBit b = true := by
      rw [h0]; exact full64_bits b hb64
    rw [Nat.testBit_or, Bool.or_eq_true] at hor
    rcases hor with hm | h1
    · exact hm
    · rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h1
      omega
  · by_cases hidx514 : idx = 514
    · rw [hidx514]
      have hb62 : b < 62 := by omega
      have hpow : (4611686018427387904 : ℕ) = 2 ^ 62 := by decide
      have hmod_tb : (getLeaf 10 514 t % 2 ^ 62).testBit b = true := by
        rw [← hpow, h514]; exact full62_bits b hb62
      rw [Nat.testBit_mod_two_pow, decide_eq_true hb62, Bool.true_and] at hmod_tb
      exact hmod_tb
    · have h1 : 1 ≤ idx := by omega
      have h2 : idx ≤ 513 := by omega
      rw [hmid idx h1 h2]
      exact full64_bits b hb64

lemma addChainBits_spec : ∀ (ch : List ℕ) (t : BitTree),
    (∀ x ∈ ch, x < 65536) →
    ∀ k, k < 65536 → getBit 10 (k / 64) (k % 64) (addChainBits ch t) = true →
    k ∈ ch ∨ getBit 10 (k / 64) (k % 64) t = true
  | [], t, _, _, _, h => Or.inr h
  | x :: xs, t, hlt, k, hk, h => by
    unfold addChainBits at h
    have hx : x < 65536 := hlt x List.mem_cons_self
    rcases addChainBits_spec xs _ (fun y hy => hlt y (List.mem_cons_of_mem x hy)) k hk h with hxs | hst
    · exact Or.inl (List.mem_cons_of_mem x hxs)
    · rcases getBit_setBit 10 (k / 64) (k % 64) (x / 64) (x % 64) t (by omega) (by omega) hst with ⟨hq, hr⟩ | hold
      · left
        have hkx : k = x := by omega
        subst hkx
        exact List.mem_cons_self
      · exact Or.inr hold

lemma buildTreeSeq_spec : ∀ (cs : List (List ℕ)) (t : BitTree),
    (∀ ch ∈ cs, ∀ x ∈ ch, x < 65536) →
    ∀ k, k < 65536 → getBit 10 (k / 64) (k % 64) (buildTreeSeq cs t) = true →
    (∃ i, ∃ hi : i < cs.length, k ∈ cs[i]) ∨ getBit 10 (k / 64) (k % 64) t = true
  | [], t, _, _, _, h => Or.inr h
  | ch :: cs, t, hlt, k, hk, h => by
    unfold buildTreeSeq at h
    rcases buildTreeSeq_spec cs _ (fun c hc => hlt c (List.mem_cons_of_mem ch hc)) k hk h with ⟨⟨i, hi, hmem⟩⟩ | hadd
    · left
      exact ⟨i + 1, Nat.succ_lt_succ hi, hmem⟩
    · rcases addChainBits_spec ch t (hlt ch List.mem_cons_self) k hk hadd with hch | hold
      · left
        exact ⟨0, Nat.zero_lt_succ _, hch⟩
      · exact Or.inr hold

lemma buildTreeBal_spec : ∀ fuel (cs : List (List ℕ)),
    (∀ ch ∈ cs, ∀ x ∈ ch, x < 65536) →
    ∀ k, k < 65536 → getBit 10 (k / 64) (k % 64) (buildTreeBal fuel cs) = true →
    ∃ i, ∃ hi : i < cs.length, k ∈ cs[i]
  | 0, cs, hlt, k, hk, h => by
    unfold buildTreeBal at h
    rcases buildTreeSeq_spec cs (emptyTree 10) hlt k hk h with hex | hemp
    · exact hex
    · rw [getBit_emptyTree] at hemp; exact absurd hemp (by decide)
  | n + 1, cs, hlt, k, hk, h => by
    unfold buildTreeBal at h
    split_ifs at h with hle
    · rcases buildTreeSeq_spec cs (emptyTree 10) hlt k hk h with hex | hemp
      · exact hex
      · rw [getBit_emptyTree] at hemp; exact absurd hemp (by decide)
    · dsimp only at h
      set mid := cs.length / 2
      have htake : ∀ ch ∈ cs.take mid, ∀ x ∈ ch, x < 65536 :=
        fun ch hch => hlt ch (List.mem_of_mem_take hch)
      have hdrop : ∀ ch ∈ cs.drop mid, ∀ x ∈ ch, x < 65536 :=
        fun ch hch => hlt ch (List.mem_of_mem_drop hch)
      rcases getBit_orTree 10 (k / 64) (k % 64) _ _
          (isFullTree_buildTreeBal n _) (isFullTree_buildTreeBal n _) h with hl | hr
      · obtain ⟨i, hi, hmem⟩ := buildTreeBal_spec n (cs.take mid) htake k hk hl
        have hi' : i < cs.length := lt_of_lt_of_le hi (by rw [List.length_take]; exact Nat.min_le_right _ _)
        refine ⟨i, hi', ?_⟩
        rwa [List.getElem_take] at hmem
      · obtain ⟨i, hi, hmem⟩ := buildTreeBal_spec n (cs.drop mid) hdrop k hk hr
        rw [List.length_drop] at hi
        refine ⟨mid + i, by omega, ?_⟩
        rwa [List.getElem_drop] at hmem

-- Verify extraPrimes
def checkExtraPrimesAux (prev : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps => Nat.blt prev p && Nat.ble p 32957 && isPrimeFast p && checkExtraPrimesAux p ps

lemma checkExtraPrimes_true : checkExtraPrimesAux 31957 extraPrimes = true := by
  decide +kernel

lemma checkExtraPrimesAux_spec : ∀ (ps : List ℕ) (prev : ℕ), checkExtraPrimesAux prev ps = true →
    (∀ p ∈ ps, prev < p ∧ p ≤ 32957 ∧ p.Prime) ∧ ps.Pairwise (· < ·)
  | [], _, _ => ⟨fun _ h => absurd h List.not_mem_nil, List.Pairwise.nil⟩
  | p :: ps, prev, h => by
    unfold checkExtraPrimesAux at h
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have hp : p.Prime := (isPrimeFast_iff h2).mp h3
    obtain ⟨ih_mem, ih_pw⟩ := checkExtraPrimesAux_spec ps p h4
    constructor
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hqm
      · exact ⟨h1, h2, hp⟩
      · obtain ⟨ha, hb, hc⟩ := ih_mem q hqm
        exact ⟨lt_trans h1 ha, hb, hc⟩
    · rw [List.pairwise_cons]
      exact ⟨fun q hq => (ih_mem q hq).1, ih_pw⟩

lemma extraPrimes_count_le_of (ep : List ℕ) (hep : checkExtraPrimesAux 31957 ep = true)
    {j n : ℕ} (hj : j < ep.length) (hle : ep[j] ≤ n) (hn : 31957 ≤ n) :
    3428 + j + 1 ≤ Nat.primeCounting n := by
  obtain ⟨hmem, hpw⟩ := checkExtraPrimesAux_spec ep 31957 hep
  rw [primeCounting_split hn]
  have hsub : (ep.take (j + 1)).toFinset ⊆ (Finset.Ioc 31957 n).filter Nat.Prime := by
    intro p hp
    rw [List.mem_toFinset] at hp
    have hidx : ∃ i, ∃ hi : i < j + 1, ∃ hi' : i < ep.length, ep[i] = p := by
      rw [List.mem_iff_getElem] at hp
      obtain ⟨i, hi, heq⟩ := hp
      rw [List.length_take] at hi
      have hi1 : i < j + 1 := lt_of_lt_of_le hi (Nat.min_le_left _ _)
      have hi2 : i < ep.length := lt_of_lt_of_le hi (Nat.min_le_right _ _)
      refine ⟨i, hi1, hi2, ?_⟩
      rw [← heq, List.getElem_take]
    obtain ⟨i, hi1, hi2, rfl⟩ := hidx
    have hpmem : ep[i] ∈ ep := List.getElem_mem hi2
    obtain ⟨hgt, _, hprime⟩ := hmem _ hpmem
    have hpi_le : ep[i] ≤ ep[j] := by
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi1) with rfl | hlt
      · exact le_rfl
      · exact le_of_lt (List.pairwise_iff_getElem.mp hpw i j hi2 hj hlt)
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨hgt, le_trans hpi_le hle⟩, hprime⟩
  have hnodup : (ep.take (j + 1)).Nodup :=
    (hpw.take).imp (fun {a b} h => Nat.ne_of_lt h)
  have hcard : (ep.take (j + 1)).toFinset.card = j + 1 := by
    rw [List.toFinset_card_of_nodup hnodup, List.length_take, Nat.min_eq_left (by omega)]
  have hle_card := Finset.card_le_card hsub
  rw [hcard] at hle_card
  omega

-- Chains data (36 small flat lists, 100% tail-recursive unpack)
def chChunk0 : List ℕ :=
[
  3899476501982488768077304746321707787, 4937874234136704593312684867493756927, 7165486209403925316751709598359225260, 5732398015379060213013809505742226276,
  340277232223859575835422794985772549170, 340277231590029439907348890112739771586, 3795627395640559803089791142993462424, 3811209753175780878457157602653438661,
  3759293439891487052100511177068839641, 5202771298438922704427941851003159251, 5327385472270726267973306368595460878, 340277228262407928091711410313073263588,
  3671010211068441196133383451506115700, 4216222060093845611114908488317338303, 4953537799422656916213492395448271554, 4922383067533497742374518330532430608,
  340277226360898177309902790282391454576, 3536008987423535486303167054724596720, 3504854889478154919805263673481429671, 3452930811674352595385546473127740061,
  3411391565136704955122520281589940865, 3655439579737701407031219182270743183, 3852754702868119774260018290122687128, 4553644266452800260521485973955805840,
  3266004797262836409099498352746824356, 3120619771880267994973596075666899551, 3795568925084954319276045784536383487, 3541200808921544132212625522014225006,
  5296226064503128575504865060016161382, 5145566108284666431320938742707127238, 2996001319651502464614969627944813504, 2964847063116811137400563945984688127,
  2954462310950672295993519900144238591, 340277219547154098671529464609076740095, 340277219230218477695667434466667660122, 2892153639424962214915391471483224856,
  2840230037004642288802549737080422399, 3837107299887949802328108180146028543, 2814275921148678368379998658695004830, 2777921365489816063510135838473126427,
  2757152098950825649818119118429159957, 340277214951839672748196854060133450255, 3172493301944716354253239862417162856, 2658501469588089304115448968978235994,
  2622150082852627552557178557502783999, 2487149572240633119482123746214347239, 340277211624227832376046093265238556671, 3556723269427936012569144838659244734,
  2502739852786728012979457631938151078, 2481964643786182343702612151265460705, 2450815457949383381578942741219049949, 2414454960318570060062324444783509975,
  2362531357832966811743142128588882379, 2357339536285378298304230867483034051, 2627343251339425523503607438361559493, 2513110818947942353300307895543333316,
  2258683677639056417251356439054188990, 2222345047043958334521168728989041069, 2201573482729874380353329981200204193, 2102912870286218664084246809806569894,
  2071758455274661157894544876444123539, 1988680992424192745965098539933434245, 340277204652026218787080668791326703615, 340277204176640318629337885636307976852,
  1926372320911782546024577443600794230, 1895217589018997517079163052975128943, 1952336736773408989058918861170999655, 2388495060407804124530760245794505079,
  1910799312623737855067199349176467818, 2108107385523632484542113019884536166, 1796565770988423967295648018483577188, 1786181811138958381324463745764098393,
  1729061316550523719245651077692850515, 1687522387034331009198653888274170185, 1666753120367193222872682061991706947, 340277198789043059393905517885631168831,
  1552520608743931681190699188564394348, 1536960355716150246281535530134994943, 1510981520972100277128402969873678631, 340277196570625496582640129087599345951,
  2061341773937788098099371140456120770, 1671946526474398658606832181277229440, 1386364494763215831891593631609454866, 1344825565227680161133729069557416201,
  340277193718372957528267679797870526715, 340277193559909378926374009782031483300, 340277193084537985878453090605128352134, 1651177100903637791507644591829680488,
  1220208459952632120607195745489846516, 1500573713155579537778993433268912351, 1459035338282464992109391388708307210, 1105976185996932606948820699674247386,
  1168266714182753758794032265734062289, 1043667672906993712638988524159041742, 1562881275421729030664207712349257921, 1370787841484030383342265639676150054,
  1277325071923478118589049654022111490, 924244369805020128988391715229860024, 887896390295197366171818944348750001, 340277187538471103393578859014507659433,
  825588194156594745431556619057299672, 340277186587717436854698884951263084699, 752894691206364184518838727480967372, 711355840966692202046520593010589839,
  680201425976884421625065160966340607, 340277184686212521849949225700306518015, 643857249278626745498207774197285032, 565969785879127033736592189176742011,
  680190809369257089180424302966407167, 340277182626252490797805123872488358004, 514045628884636534304933995411538070, 462121630284820292243001420644548703,
  340277181200122595563120609696286965759, 534806497296431439221312724440711288, 389428285847728942305867294286348370, 340277179932450234338091684959424020551,
  316735099822235593741465563787690068, 295965516255744716920320603927937023, 347883810350491354275034212025172021, 238849616966010903639579689768648756,
  340277177555569090582162069947165507629, 160963817185046898284197209956548648, 340277176763275375351213435045248565247, 109039977079029821064663168378863646,
  98653561104550931169231623770013715, 340277175495605432309865695809105756175, 25962038888602941303142793741926410, 10384514492533900005949108541259775
]

def chChunk1 : List ℕ :=
[
  11594398807764852023986142421505214020, 8063761649120399055112070528169019248, 8126068894512584762845305487481044991, 8105299231702216738038523524556981773,
  8084530915771823222340867801099470343, 8032606124914557236637869226751362579, 7980682364034283456803402683758085619, 7783374608033731329622810003221972455,
  340277292913579874085487830467970138111, 9232047296676055398051919612570502970, 9014046095371981151879738568989935096, 13868624831711226871699999270554961506,
  15270544983513212442867701098138568364, 340277291170521612499710738511346403626, 7669140907968688891955194500564912690, 7741832826442727100692289345269204403,
  8338996562622941778863504993774536131, 12217474430658465284823434179151529534, 340277289268999772312128359883355588654, 7471830616630667943315863471733999830,
  340277288159795825687446492921524191231, 10566324029617793361977577523609667600, 10545554842181236126035561109495088944, 8120912565320054092077773021371041524,
  8982828855475213954071595341418268060, 12622473585573406033072594901341308352, 340277285465975435045227313272164714168, 7253750028642471413891508636886370650,
  7279721733630460925394771259300971877, 10935179295115737275960836741082973561, 7097978270638725650459444497582655022, 7139517754712163179492221861792382975,
  7830141012209490482741271245324617043, 340277279761492122692612837392798713252, 6859131030553858594967719142253791428, 6973361719895531887453932493178208255,
  8671269968610649400624095933635691815, 13089780302718228573384115009228047684, 6765668260971545444096007424619448498, 6931822156693074626825398021660147711,
  9875899794987444536977004387472573745, 340277277384594053495586797877225850532, 6703358955625373331937724033078397100, 6807205605862834460030481057918681087,
  6781251093851567608263363220556285203, 6770866658825359810353489550330758425, 7238187003767822442758945538960196877, 7778185084556211969032124087121937678,
  9626671999129500102196560296229078304, 7155131011600661789072961917566453196, 6583939535295741745089079019174167803, 6552778782058977747777571123998033135,
  6521666516475772905492983927101916393, 6464508784660652627217595955891078371, 6433354369674471698052937401367069915, 6402200112651370761539009130301031635,
  6360660866152409909326526613314012359, 6329506609624971786537165842271896769, 6287967759385299305943651236710384829, 6277583086580304302507413168968500407,
  7123946648167191750732832178195465397, 6241248972438974942522176977268573368, 6220474476321419046878447061786494127, 9003583939716141332049359831334323373,
  340277266767855860237690597781030045310, 6101042220214625755613265548444043148, 6090657230394228346160835976834778241, 8380498333978582842814141832918140049,
  340277264074062066498492016352069682336, 340277263598690673413691683047196985276, 9662864375855542927893762142856284062, 9600556813543453516003841682486986306,
  5727193201844195315294571479930898190, 5872577434825474539667472676874027007, 5898559360305651515393812901472568423, 7975490621988046487674356126303192166,
  8915173628195095087768600329817687332, 8229790442863662026843088883982665204, 340277259320314286170256264626452432354, 340277258844923550309236992961750107652,
  5602574274231947386597543977953265104, 5540266553467163376204016891036238897, 5618163920808894179112139856004711451, 6210088456604987744905489478514312245,
  6615099573272738551659387288739054644, 6054318758511707185699422094353826864, 6490474149006775686633437866596172828, 5649317304234382570482112244489782296,
  6251623105999122424380646121601172498, 5317000561630148765011093799521289220, 5493537387161280341123667296861619199, 5960894652886835644225577124957193210,
  5223541278772424971896718775526032376, 5535102066364601107251945548271911917, 7383574561686769607189333316886529004, 7352418879059660188392457725922378782,
  7882029831047386933611724252187591648, 7134335755835545897741670236059338102, 7700176163123857300720636493009126351, 340277249178935396480705614031824618924,
  4865256869751672585140698624383780220, 4854871959130418212871691638647881727, 340277248228168431536452043553216200703, 4808148814513027567949484101424383282,
  4787389609700452008658142351519843229, 4756233451631831844419024915048760217, 4719870260140717335476312780531893139, 340277244425185198319283568531568788339,
  4667946261488912081477355666240833168, 4647176757136080077052229347169993581, 5026221638038565660515295477863744381, 4995090833244259496329509408199082876,
  7419792132654171661675861444610294646, 340277242206753125944725872418065876216, 6448937834070718894653568836953179456, 340277240305255464790051377095328007356,
  340277240146794303984456140870387107040, 4387558111205551322980601237466645704, 4377173121559235615906395024858743607, 4325249439693144996942744606815355721,
  4314865004427561678516921954549564209, 4252556412236407921919383190731686703, 4190248374471927026378099468918129453, 4169478157051119934089052646245597981,
  4159093325729352430503376869322326815, 4127939069303467839689555579708441369, 4096785129628233667431307505626579735, 4055245883119598899951149871686812433
]

def chChunk2 : List ℕ :=
[
  12186510956704530284114723935619057967, 14034778332221616089998203252566196223, 17856308820100830893339258579041651236, 12113815789981016771051605192789330456,
  12290354675451617219517690281489006591, 13064089386171682911412962637389039933, 340277357564715551677303833134023051710, 12176122243064980672933610413310087302,
  12191705710814824248994685557921089809, 21340669598504871751857125399151577383, 11874966331468913284096759495294717228, 12009966842080906518291648777553117183,
  11968427041083952379849904282725714153, 17352924213874530046470243257675352319, 18510538224191592817610367669650721560, 11854195084073533848110553855197580552,
  11859408219182816104855681380074064103, 17384192633626541909773299038394976485, 340277352335577035414251418556885765338, 11708808395152208612446422420200230956,
  11698423722344809555621085652348504265, 11693232535166537996453987855242168517, 14382919477277167454786823391612569799, 18635153348728727764866383469217188040,
  22903221366437102483706149625192254620, 11521882855987583528182478350281478128, 15005993040491294315140622753031981217, 22280145743379072802607481957049305264,
  11220727578239782209928162032617524974, 11397265829880255861550981547553259519, 13157530287459850417977227886842546281, 20255149968506968365925749950526851218,
  11345341910535190993937830930259119782, 13967515445443771164392231053628868733, 340277343937287839732194629055997806900, 11329765416257564640898903103734681200,
  16013294985906005527973640379087390847, 11054571068040880728911795637742864912, 11189570627910093954734861179268431871, 11236321741573955501719249404387330113,
  15826393765832846268265423547083982963, 10992260336561186715172960774491605336, 11075338591863752848628782648281466931, 15629052183485777342845348338840963151,
  16610157573747818012142264050751768806, 10919567388250402339366977326718520254, 10914374695861578565171479421657483311, 11641314320522395503660385494924855345,
  14123280865102628679533547740637890610, 15234434845179818468119435617978026032, 15332852546519235642441681262638008842, 340277337281986786813022593713715546986,
  340277336172790093724785772839800408944, 10535332508495376832736982137154833228, 10618409416693094714424305305364398079, 340277334429753593135948943810499643371,
  13598625395705738518481487377238723312, 10400331680959852858852015627562650062, 10504177459675434766036747568498147327, 10483407796860229562308234914013579237,
  10348406810872007521823129701918246879, 10338021900235034143842177744395370495, 10275712753362112298337106608676341699, 20722456685569581736858720088412979199,
  10327636435190729611078691780335898068, 15795242762056965758224768948376111033, 340277329200595733783033398429835397940, 10161480479411248672371152577057394102,
  10171865152558387650363025923831170973, 10140710579096538990219700862574200739, 10769045685336335841374872684652332953, 340277326189884454209710342896577349532,
  9964169871160577721975574885863001286, 10042056781138037627166779388214839157, 10010937701907504477081263834494076803, 14268678087609789091641289104814835589,
  15764056255284993665087889363015829822, 340277323337627081555023442211600861878, 9787629084183853343063791364729605072, 12254035931653610025788041566111205211,
  12098266550653055882666948252326561798, 10415960942286550260333923756563630046, 9803268962176208434734395216123529090, 9678619927822361833424784929776535372,
  13837471051000073213149028597601732423, 340277319693073576684744241722103302754, 9465702717469195939073902992194931300, 13588240801746879899215080394708025343,
  12046334625793998968485444831444601074, 13136716490717337463526516854952036574, 9278777653683216424625548321697695956, 9258008307802423436840252375836852223,
  9393008739171747581724929011130761215, 9330700701826770530456338407337953035, 9299545969862657033466305387796956931, 9263212726873288932071973413514184437,
  10052448663613942641301811047034717939, 13334043261469638536980497184171296494, 10260181178875191410772726442551543755, 9990179840755479847276471721302296343,
  9855179571683206884899460637201073890, 12721328863591405653685671312708011740, 18541692004653703994122445293209913051, 9008772670983403087971645165511773142,
  8993227709849338645066834338696332961, 15047523567127959791480409926379046595, 340277306857956504434003224049710139816, 8884155644879701793062945106798971892,
  8863386853789483187792418115854206595, 9585172052924251260013763869129770665, 12524046377645129134136544107449091762, 8499923617373581368882460076716460390,
  8448000014958097146268757458500386815, 8697230581079217972667707865339461631, 10104396985102489152393304429976422025, 14491700454899822939432620615577503498,
  8375306274351180536234572613007313296, 8562228327421044626689013700367810559, 10696305833353704415223467896979654251, 340277301945711295156643849423425963638,
  8468766191674915353291466543953873452, 8458381677188429642714974298558105153, 8733601775088644827139553010659427929, 11900928370588377909795732180225427044,
  11869784173010458508641322448630188194, 8157226003282887581925828485536942112, 8323379027385820452748176066134343679, 9045134040626939859892916542515381815
]

def chChunk3 : List ℕ :=
[
  25453051900035111592168131575931866474, 16454642674834811345812629224442827264, 16610411263679420042887457058952511487, 16626004239235518247602070764776262781,
  17560709736882130557496785165522373755, 17436087798626302255759909036347427962, 23583799361037917917438120829903768692, 16195025296568183217608405419006234948,
  16491026545295848025836469080237080575, 20146468819011099747895477614568606819, 16039254489312059161074174023320866388, 16361177211457501193267938160260087807,
  17934495055611622931028696323752397891, 15987329777678120908576329447311608908, 16314446460802341084275597918890819583, 17062171436204087971451984234803432517,
  18360310142635741996034754934868610110, 340277416194498788760885675977161378862, 16080789061175343531295258630524637516, 16122327832431068651432426650579438561,
  19679149340211968288485674042227362843, 15696556716752951179580278433531432162, 15675787053966761874085043124827389951, 15883478769844576285094931553068449791,
  15873094651489227976170500668600028099, 15899055739915536086694975507671092207, 15867918122239066842693020305186032619, 15805603746266315651625154803759254502,
  15717322815415414370978954000303852505, 15722553299915895852062816950264466385, 19056022694251128311069374760270498765, 340277408588462203669754488442269338874,
  15566792867062722671502850839902162498, 15504473578992252407476466229254753205, 15457703772161810425741722727783664553, 17524001821836447266269222454209481565,
  15405780249334746508516722582291811230, 15301933757189725877062506668999773071, 16376757508961375052819230672950332223, 22368838024182869960680602030836878226,
  340277400982495737014044786272826821784, 15229239224290298203744129627161106378, 22306457182250787070937134494143679345, 26948434346031085885275839764410928228,
  15135776613180030009618009073484960604, 16179532626848295754080000435371182943, 25956291920012381125658876832234212362, 14637314054795815983040189564388774040,
  14554237146598097990756568950618259455, 14980005330534375199040775318678470655, 14959235667730051766789298416997305073, 20302207934194642979491517617993091821,
  19107979023197607023580030212228648454, 340277395594891224168336204602411847164, 340277394644148438330778904577760694352, 14824234047897186503702005232761704480,
  14813849375269923887248657518676609785, 14870977952172962227780077325775211297, 18432974325714850065604413830922701606, 18121436038833785174732042933096024960,
  29445515408824473419559307310133414688, 14606154093741543901603021547023504346, 17155622954405661593708570161006447273, 25520138983757636364297081756258536500,
  14086921080264131526636442953067662704, 14471152632377097979850532840638447615, 22960721836537830696387067544654777057, 14055765239158936266983032951952248068,
  14414046954000274233970307588534108159, 24211680175382680104909409395315641047, 13983072132389408808085669976010657974, 14211534461824004135726612687934914559,
  14995594581998121619573257541605591717, 23090144053924649747688219319230597818, 14024608130371707969906121643487923670, 13899992371954874069169539266878835323,
  14066147297522824293576513978591674367, 17186827760912520747440198157435603599, 27420519633913680884751860813199051456, 13879222709108241737696056550297178012,
  13977880073448706066485296463763147369, 20343729988998284562467938221567969917, 24923426686978122428648008533001898788, 23303406298666501855457113416068894536,
  17955297202303411485110051053516623664, 23334555326127959707110808952451108088, 13609218201788276366285630256599142486, 13697502698173671050702359905998012415,
  19969878909805860251953078057100970567, 19907587584276688811356872341052197651, 340277381333512481868494707631125696220, 13526139867460666773518604212845941890,
  19658336345589395036746144425787722283, 26174368387778278266705885624714792264, 340277379590473563538649574761255408170, 13391138406091376626029967537729573448,
  13276907716746083805801703572207763455, 14154424346703937482972623847208058879, 19284507608934626915884359365164337686, 340277376579776791130502405635175681112,
  14476361012842766728106125194089861404, 21247224892965377461810859286058437132, 13297675319589159678559273350535450212, 14445191227518114998005236458737043947,
  21371833362404561905321860146321623556, 13214597302187494950889387670325825290, 13261339937549415738196134828707482085, 13842876236079585337675074148000270829,
  20219119215992099810771539678038395368, 13048441267369658035121958369495486094, 18661401561753152490207288845138594253, 18599106433584080496271522493642443232,
  18567950275587995954994570201091606992, 18474483227706667809287222688942852552, 340277368023026434605956329181364489644, 340277367706108948771833829387667115584,
  18448230662075352893432314492000276024, 12549976807484159526374723926959590844, 18136692850548755978308903913665921023, 14684090833800064930669519876384885708,
  12752497223175385664336151102923344502, 13936396525084157822287281224523516311, 13635227536704375974055015016951974502, 13630024464815739169580831799872653710,
  15473285571274827133646262766313474434, 15374390921759869835477249356478548462, 12529204133958885796466275912894253958, 12487664808340572966536394299015498087
]

def chChunk4 : List ℕ :=
[
  29082054630197111455538276318457302980, 21418646906789391321694415833060741468, 25909978935732266143150421785053630392, 27192058573668673054377447960552542128,
  27000511809533356899800293890043286084, 340277485124051957719732080817712271606, 20618926395830737767207823160306047942, 20670849761297987168846834974299459405,
  20696842144902869140106838052528656253, 34461274175590834554620622548347064199, 20193155359637088088683606435092370174, 20442384975016624126778244781549223935,
  20551475896824516939316497524392398633, 22503778407546719193636337290265431907, 31377049841567953690694311563120742620, 20006229820474879841546798270567683670,
  20276228940198787192521010361197723647, 20265844267680338193302218016486526781, 20260678116110596705533715120256388923, 29253961446278131221746572412598030137,
  340277477518039551329461752524807475350, 20120457657574900407296754312847171372, 29098088432089676912578452278512389869, 340277475933459375787547424056412868660,
  20068533738217749712989433920927178120, 35110850909613484194228033448144342803, 340277475141126975207073407807404840408, 20052959781146621972770003644449037164,
  35520502734577194266458735302960287509, 19923147524687156095128719098830920226, 28713839924616793978547789347763457787, 340277473081151227916387434208278548216,
  19808915092287221216762393631927966122, 23043788372508720365132550325716848349, 33962813676968388391697479239735840496, 19383143263804693043526277639579374968,
  19611606385528177731312281856829882367, 19668767684546166321138582174116548285, 28319255787823959835435524894628712135, 340277468485883951354438928596927124808,
  19507757120728710606202983824754612296, 19497372448102659608769414770332733045, 19476602864196434345157068466832739953, 24248400292769498807167284380797963941,
  340277465950531975497037623930946522788, 19279294632824497286332464516666758838, 19429879402544325616291814991932100185, 29378466829974432250849467159777840791,
  19331216650657376881273677750425752772, 20541098751132587748532834769657335427, 28604363318844387813930182727587991184, 340277462781366788488572113593653400742,
  19123521290220012952429917686814348640, 19180649945962030894823105806349569583, 24788442107669111426291504059374308961, 18946980661697195658091945405127987674,
  19019674641027086883484662708857409057, 19024910671952231186058899632040775231, 27171289385845252841443137861081173582, 38168574132205092723413651587028881832,
  18749670687288749986247432145864365132, 18921032250265321390704828320885706239, 33335056932668830027391559635121540657, 18708132470862288970356118795252405308,
  19274189409365578027871019149864275473, 18479668715290544871589557091588640370, 18645823403211500431696898214298583039, 18651081301996847660500174816661540345,
  26886168140829513386407924080836283905, 18510821387226933189223078303633904042, 20115283979895517898090068485453712875, 28760132224474701701170555852774378998,
  18344665669337456149498706311995069474, 18396588954834252013575832301372375039, 20104898435179369098347761684046613961, 21262859230141204499603716303402110428,
  21226510848332366046673524409991958227, 20520358000202654292926323929973001916, 26236675951178417555464048835179777476, 25810907608768890172686040752031928109,
  25447446828644855686186565678786940680, 340277449312327700656168216043678076628, 340277448995412632710579837109312033402, 17970814590998531825861980123645415794,
  340277448520033986200043915614686347263, 340277447886189342848478339078878138572, 19762215473374755924136850833680109692, 17887735702068955698690314023663504764,
  18869120690703343084505005417525349747, 20426999811816618754144573919350295922, 340277443132456069962124141287485148524, 340277441864786126810099878327503820578,
  17659271708806668895951171715235452622, 17716405117818954011631815757351816491, 26356588491947242513802602564211379533, 31937817901680406684564881646321144740,
  17545039117955244692531382639580550028, 17555423949527289928241598849655704851, 25826918593182755612576620284335820081, 31003204467110287235069134518367489328,
  17420421933391586740278553243285591122, 20208810608061080755489583390558326041, 29222812488141376628654627492854172956, 17404870158766124816525637666673399076,
  26076141237657746537262489400012115217, 34430120393721512104161762204553450284, 17264651126124583162857617709157192828, 18059134899896418703785951729912843509,
  30686959318674483420592719649822018814, 340277436001783624068831675953748251634, 17150419090762511115711220947447716206, 24985714686925356088156143531734142175,
  16921955888911405358133856655842217724, 17093307627685307492975646487426826239, 29658875579522009756190360484533439701, 16973877906746714075981463221743129982,
  16999841056186034159171923814935104693, 27540396522113357429413703928493706441, 16932338898044675405834087846958208094, 24549575060893099904874036745876606127,
  16724645280655898593852262989714166386, 16838875733271789100635817634538782719, 16833744125584685314146729510731451537, 21735322115673390514347750955638262953,
  28510901974858825033456450752448171936, 16735028448244281995669945279554524458, 16750635525643226235378992320348097655, 19481863378362249146165170750149037209
]

def chChunk5 : List ℕ :=
[
  25053215733373538488773120465243275263, 25022060684542714964398239375012336309, 24980522151225364648362331682702824115, 24959752013031514280550062915430847151,
  340277551042889011162738731474078339735, 33547429929487293298971256615805262470, 32664739463531536751266685688925788134, 340277548824466610341743598411723315016,
  24513211789396471626039951241807271980, 24762441721686239592636781768705376255, 26439625943619487503370544195452211861, 30328205877144924251829320603123258020,
  30245129127393859789256429723859686796, 340277544863012544930862395533968676208, 24637824854038864137902798837265868430, 28205245832000615681958374225202319999,
  46268557232805741003247918139298288288, 24471669928444311347260053446348906824, 43771732798185016384832921979226231399, 24430129652072326721095214450248194810,
  35796274027217887773655423373112054363, 340277542486116893659266221966044304432, 24378206287659283564220232965866004658, 35578169987998236934869088783083442773,
  24201666530323464810943681787479593896, 24321116060551301196737442058684273181, 42062796777363515519004608883899830859, 24191281144321147533751777521163181784,
  24341873046804899064631328937383629335, 40100108564801082162955123928129802822, 24035510812437620986802380043619539934, 24154940218649314256314451198280536593,
  24258944770586871771677173960714162715, 24097981667207238715935990500475736590, 34799354050646032102971968186447630858, 37670113634956007468752995091942150664,
  340277535038539051374514554021565176432, 23879738024681755745295832068249361434, 34518954333108973217747463134994043377, 36704346419222589832184814358316061924,
  340277532661672414912891134525116914138, 23703197158215734105244403256360704810, 29544628656360605250967712054710178255, 29492766218232740757947926806938194392,
  34533966332335688480042103988955518492, 23557810786216720629667280623267617182, 23604563880805904099464793198629425549, 33864682145725826053205751328457560513,
  33838198553260589285141915706719343600, 33775890990936410356802841251763589996, 340277527749446548706904231966882404318, 23111269770283127630889243891694967132,
  23350115663463848357105918078689148927, 28869626102375797840736080145022521743, 29590899722930742292975744658707321280, 22965883081363008738252573390614304164,
  23183959390973627305651596211588497407, 23225498321338480536285778306855276869, 28215580510560858141662139372792385901, 22830880193875916469698842072835560263,
  22799726254273218381715198839066525695, 23038573098530396754309195199647776767, 26315156125724076303268217521817325907, 38822803537311368385067650735578288480,
  22623185942648543979138495525099147964, 22810108946478119145230594246703644671, 22882801815832754574160304860930314531, 24186091622600225943761341772879434033,
  340277518241914719980690191912728400358, 22716645543062046387856609373157071538, 22695876276641564518123610157946966289, 22664722178502751541024856189960786191,
  22633567763511734687218558460179321097, 23132186879003228452545471933025554691, 340277513171254289964339852663769272642, 22436258026605191662422533177083043538,
  22508950422592884611379855761663266991, 340277512220487324909403004620929044713, 22472734595774171933250476788408132212, 40033229215043039860072422398620405987,
  22083179304887354691757102551310670052, 26096907888145453252750315353546751999, 32649768345768287023983981254320787666, 340277510635899895812573524688879229060,
  340277509843608599115794212460597878212, 22207792844893887544982008093816790156, 22202634379067656216170390888519110827, 35297793089406142349715979466959556787,
  35235608715723619482719056483759429716, 340277508259006662540188276977228847158, 22103945085720893366563300436125950340, 42837114678704478840217644128147542171,
  21875482201407445249544559791141427668, 21979328851683623142533626655238197329, 33075527586426696699998181594029428867, 21833942717321929032697715882990639308,
  27156132486789962111843557905912500285, 21563940745344268444009246597234692402, 21828803108417344015132072856883757055, 31683984967535654256661782352655224933,
  340277502079132614105187407832860071002, 21709324740466969790039269363460087008, 21657401296498140942040675288539402273, 21678170404899993236203072655693123615,
  31341231981527078739067616614208966729, 37389729604036594746991705579764715616, 21532785062677263938720394984204016654, 25224609146724276452795815553463685117,
  35645117859559221072774908490085896258, 21579569531503939018270342593020041876, 31060832739019153747357717994480275515, 21397782016737473418676867896121889950,
  21454973896973901250825987678706143253, 31029666597868393480953162485558874147, 21034320127416745844032894968201221946, 21325089940206079904645475205753405439,
  24497723398147268835310072243933351945, 340277493680831328980463372076879712692, 340277493205459935895662759049464518734, 21190086973205511396881736662099171344,
  21169317389920701970394038801430155187, 21164144109644259163866267714100465643, 30250789340122417486159137547202269159, 30411282626049727838434548449834047154,
  30037437252232802323752177781077448362, 20992776681873529432584149694583018426, 21013546423918122346943898509657837505, 25961937556990746502476623057825238985
]

def chChunk6 : List ℕ :=
[
  29175963139457590914228168180158046212, 30417082687175743647511590200822928879, 28854038040424965957431836029643396822, 29113654151032534568326234127456075775,
  29108460508385702586959209291973596571, 29087763894794702323945351542489683429, 41996159865746521632682426653336344033, 28999421084793997776250435083072969510,
  33657015713396460747304945764642264523, 28594419394493230454263151329176852472, 28926728057824471014860753839802089471, 31756714293852209900227553809750889907,
  28791725882819003504879735369343440594, 40708401249251337408438308625864398247, 340277609038788918825285582052332279758, 28449032864027018830829032732877269012,
  35931266297231780694192997225011281919, 51035085749932046659046486170547394150, 28646339748610876640127097134258725780, 42650227101735121493883530117623649675,
  28293260947571783705216383050319010528, 28584030444248786323192016496951099391, 44426062098590677834686091736653305211, 340277605711143228087425473777242873692,
  28459414209895980187977820549173093736, 33002753508631186841000262010025088353, 28345181222343994875778787377549022864, 28365950965418620793823664309765346615,
  28360758351596660692984128973025514831, 31299662391872597379199179751944557901, 41154849476795174064422829563023791442, 28075179250360297239892861337129850768,
  28168640435363651799545101031627227135, 29793862709187021616735250745835066671, 29362999997517408411067369470194160946, 43745100960440343278755238930519889198,
  27940176362865951305740975791951977080, 28023253825787767647368666331310391295, 27997389161215972809909815663122650383, 41030161076065193615171499358861989130,
  41502028717509775712737529837031791058, 27763635892794623299759456038788669090, 27898636800207517913601779293982883839, 30614401693184738957616722044353582321,
  27639018391313479457809977527271560870, 27799996786829813966045018845598515199, 40469650734630908106341249506520667359, 340277594777453698629725565516620502508,
  27576709719792607515021340200308975936, 27555940770073182010979978987668706481, 27524786672131463898759066635762472121, 36502462054559464505778820642021119155,
  50380856345510033341620232473479484609, 27462477525085646549292560711968236838, 40220179404975300423112354950945117349, 27317090756940968326094586262337231438,
  27436583544667180871157979840232751103, 46014938213130587279941941668192392349, 27171705335690792548595163948728459436, 29305781891047524992639006585255165951,
  49228166442864525911992960590514951320, 27343056124012036894190034780839092414, 39846327376532947806505480561310110847, 41528734306234609994121119274123269668,
  340277586379149995579575325856887610904, 27036702765118768170376280169642205896, 27078241932267468801082388182114178117, 27088626130058952238625586316717003859,
  27338035595995609129890465752883991643, 39223215217935445675577519853867963484, 59976220939937321929875818174230829952, 39129981100851909319447345011503799712,
  39534958864213746506591324371568433808, 340277579723933568685276906993427160408, 26901700592156443533166202034953791148, 31330826313662834523979431473291924533,
  48293553008171095069652037055439901752, 26704390695490347985991698735008326650, 38527430731427003737610897203319739413, 26413621120669611653661325724189333982,
  26771928823281558424718258170205765631, 38350892164145519483165446899519132703, 340277576871661688736280147747985168550, 26647283274641605844349442215394026280,
  35100510527054575430912932801658819591, 42498949713985780222880557002773763930, 340277573860947991385109064833376984258, 26465541870816848571215791386579967926,
  32504359720339180773382362717625586663, 26320155498817836737479957223589550186, 30458483679365705203417669878337573831, 340277571642511083067466641574539957614,
  26351310468760217654067604121931885014, 37790140742570990430781703096337109961, 26195539106540639649365173717144049085, 26366899719069437907674090861870388133,
  48605090819559871637393183914286846917, 26185153086694883648317918001181498448, 26153999226698781425465726387045340055, 26179983689380590246008794529664799637,
  37416399473401457798026927981523309479, 340277568314841213591847396999982486464, 25883995115166590760105412373391745712, 25993034857010484467360740455186109299,
  36346746864454123688173002855611306893, 25759377930571500219202834494461712460, 32140846014419581433794153402744116055, 42961748818068331814433543967050371952,
  42743666645582167916321928972452108854, 32784807995084112459990545521159182692, 42093950558874989507294055063278721020, 25541298610260500654964153933079124024,
  25629585008825403679698525897558654975, 39659380444038097246985751566005375814, 40255877470919810161116436474328127384, 25510143878344744725829691698736405788,
  25525743825352941087505102683932398361, 29368198155721145997286937138565944111, 38849358435265530571938584006828299056, 25240142540198436628155116785025031146,
  25364757823258398869409676621342244863, 25401138049179247770894127697489761043, 340277556272013020186242803457909134103, 25260909984597287817491068001453350016,
  27270501192753740741733402302785458933, 36891269106465929948465938460093387530, 24918215856600143737354024743955733368, 24887061441599456122698636702670454783
]

def chChunk7 : List ℕ :=
[
  53055794416856662691477541070160337223, 33516787964359816788897674467782698326, 41227582922606230502123222519651440857, 55828460976501122370041977487742344556,
  33454479292841362623604652327900423384, 37618933754617372251007006117624617255, 66830052794641939109871883977023953968, 32904094716625470438758803831909263998,
  35661248799016208084901474990308392959, 32862554440257112645227803480858696338, 35126440321089451420321659517450911743, 340277675591489958616812226901764938012,
  33319477435379627526837556431937876220, 48164483444582830761914583511090272523, 340277674640739919002975744329782272978, 33226014983094437892469882463467745082,
  48039915383864917376049751129800644851, 32706782682243695272362920078495981826, 33101398115254828179789006651968258047, 49441807012608621162250784236191422689,
  33039089918873206067712890087577232384, 47728337164995207593138299311447414995, 32956011188402359170677799224978580450, 38236663217943276827751021506958661829,
  48226932733902456580800526897241462992, 32779471669085906611217934333972194256, 32888560847983046065112382254656460919, 47230004540686091891738331066993547453,
  32436776273415196106316751226468571944, 32696394127056853117397052516834017279, 47074198556004919288810785486564300951, 32582161219296396539974323335885890304,
  35370626588241670116393458778516559987, 340277667193125808537798824691284580762, 32628892921314550744587975646605093424, 40292937639024221193834160500633835655,
  32208311884003644322468385320929730098, 32478313460075042986350356827368914943, 39929474481936836733549764673273796707, 46513403873771887186733583340410706018,
  52561621027182711449673250705155956160, 32000617474324782432864090425782969080, 32260233030315878267633185658812694527, 46160225958169722615534331574305495103,
  31896769794107913866401480549606235040, 32172000747324234791335570131526549503, 46201807115926602522921547355428296749, 31990229711440108065072302975752871570,
  39513990270238353480625568864177952755, 340277659587106148481932595925035915716, 32042152918134283838544308063965291940, 39306387449208589438667814754014926863,
  49415089130823561808901834672438646848, 31875996962129941073723119399048061562, 45734482334318258367694747005981497337, 340277657051744500996612039418107272276,
  31824073439229152770281211726817010958, 47884094184301034749215163732061263853, 340277655784081811325715673072605340222, 31668302710906195286964969311155921806,
  31663140759016653998801170730061076431, 33200063959288714649830108527874873293, 45267145736540918728120970536588941280, 45204832469810799695757632675005339868,
  45115867331879351914943919435359590578, 31460606875087766608378646989342384618, 31439837370738559297349692388875900813, 31445107709086534535549956528544880545,
  31393183632553153500432637994888402851, 31356759591738317641098623473491842963, 32473141606107245158616339227255314321, 41855104904617929104089602019698612118,
  340277645167389557617904777007557122166, 30775217985246424310287325229198352222, 30754447847062245496619445443883499519, 340277642315146692405099434569128148991,
  30993293027173783316067832222615608942, 38579355917815761914068942528671455051, 30988213156879045075517431771837568852, 38428188977895481362466360179731011407,
  38313958446995625859548491862778322092, 37748576606361612806246175936039754914, 30827136914704113175254723306185955128, 30795982657841934234753443963742263087,
  34041242827339442786126343002549983017, 32753549949671051619839444038162126630, 35442618284194433150419196021820823332, 30318288097221792393795482478490557090,
  340277636293699954410013442943783600127, 30494825715030912004915625726685354528, 340277635184476664658592691427104200381, 340277634709098018018873823191047739696,
  30448137819391281447462124209187068195, 33261853603546940296991515933505165027, 32940615405727154901295258274233194546, 44799990596930680178956144480602494668,
  340277630113821069902791913294432311418, 30162513328483803295788006792488037152, 30193667030813094055173138919435736687, 30178113040131070676613946566773642923,
  31507536651199474880954255891197400755, 47136393997217329438256489117560673966, 29653665067185823924987156459850703248, 30084644486842123637480355583689687039,
  55147384862162434209978554812909295259, 29934048463711733004073704135596188042, 29980780960939554280521098192639432253, 48662991481953422470344284332697392771,
  340277624884682553602852203058161918238, 29861355279429557617000963472618302510, 37281357447341302002746187231300753011, 53589695804551210446690773810583968306,
  29373277233803023743999126533487337776, 29726353261728281325058453846294724607, 29710795943705278238942761221379921499, 47634893408751202260369091446722467417,
  50598932814020642106306242787129696398, 29622505898428919769907053562924770622, 31600880417322891990800664201997653571, 40552495436455355078605065648270153292,
  29445965269897613597082758782014987156, 42889028546091349237178870675422516727, 29404426736570592022098228946819619922, 29523879435052091509457582441470301655,
  45770096735503461942599550753363400245, 29227885632702978472226196426143703074, 30453296768748019508030748224813078011, 43371255586845864173228425174344078888
]

def chChunk8 : List ℕ :=
[
  37842126143651000146250378297369369699, 59945067161276538337854228895908961398, 59135068851342687339270191134348683668, 37421458268552852342004013196326218126,
  37675917497979651089156458097279696895, 46939201214868806279801791816370560083, 54862689545216908481189472529431141884, 37546071650116351894306870326181634836,
  38402819726546418307440705622705249335, 340277741827198558066580135266303548482, 37494148127158729578045176956286020360, 37457817740086196745734663963833736229,
  83964632428757099702826068875748908073, 37255298747659596581160034033582483872, 37312418216218252546570310434717899779, 54426488535378831606685779380784143377,
  41009586951108061051202714976466705424, 69571585536867124928713400167675272190, 37078758119131943454917715280767363296, 37156783046720429333861252457123748775,
  67137423355592689750858488185294232563, 37037218793503953739319244934941255832, 43107151284758002567198732035244891025, 340277732636639826758331659083657649860,
  36995680181682619277572376770081993196, 46212262860029823458134295195545312207, 36486831998863242992874434403900465790, 36938565234435290539123338656060211199,
  53678784474219696313039652597903072201, 36787985850490816590572650721193895576, 42722980739431518073566788937020545893, 61284679750522228271791633077223431096,
  36331061508514933124381573810148747332, 38870154808575066876935907899403468799, 58948146164169466322498968654132419504, 36673752467342056540155782990896965670,
  40209837754467356225575105613397433237, 39171373629056130425212216149412092824, 53149204802781481557875849318724737938, 36507596432542348309553526507701412160,
  36595959366145754432333381628728384311, 52868773802910536467984712100881701767, 52744161596957406850513336046117986400, 36081826188630323847459383286641598448,
  36382980040259106463508179865154551807, 36341441190014615435688269070144314203, 36408993895182075586303611572784536403, 52468159684621285642503899879591058269,
  35863746234477099096954591033263529457, 36112975849854217283309793818472415231, 36253186959564683148623969726664481577, 36159739404288241924647800667399199551,
  44810207223920905045088309673964804897, 44758311260978297695408542442904493222, 44602537759988826928540019726677842991, 44783560333924457835667171753579518986,
  44658945209300279085680503575845806458, 35479511196275419876122215195539022192, 35770279186518398591965594145879818239, 35801433759950036742863691960008252077,
  35817029269583888123011191399565171431, 41362477414009444168558648415006431985, 35645662635775204958084749655878803206, 35687201723966555831755446084508523211,
  40926313940546903697194420192567171789, 40853999544406284085862588155551750872, 65268176996392167982808657909738314450, 35396429217388257223505512638002634128,
  35386043356013333434781852316458752635, 35354888941015063505663921193398245995, 35334119436681582135767611997452966505, 35380887266999384609519755140344650383,
  37343796689019648991131983787707931281, 34887578737659420602188286669171202752, 35188733223123181896869717065667903487, 36840140565818028030924265759368616567,
  52837639578325157020895297303935916670, 340277705540156101650420049513204164382, 34991422773322784501371182726989230242, 35027789692245368564624680379509578315,
  35007000380850739924358040157505919577, 63710470825548614731556545299799939669, 34648728803775923809066830676106421980, 34586420766099695181799792166835781631,
  34882515030813067810891819503577399295, 46368057592620881433236374586686773809, 340277701737124510791705856740704395552, 34809819705115813058316303516291840154,
  73060809025239160882362439186308733478, 34716314627397320985148202027384713678, 55517012533703528859984237884305512985, 34306033408105213138416864572150130714,
  40272234527238283205425370478368718847, 62464315301179478854679144439218707636, 34171032422124246921958854741293803324, 34565647697079232323973185988684742655,
  50687976323513184924773176811013478911, 340277695240342647892245912741404744680, 34357953999809417658772832837055557254, 42941018384979507767334376773861841365,
  58449685665232694207525268261497084622, 34233336498342781166921557487700551172, 38953261505904247149151565072293632409, 55895075610819051498616637544925960676,
  34181412103614239434563133035043366386, 34352786344242896639688796122485037459, 53491870408607467349065207425230641622, 34087951077081737895821851958755337684,
  35339367749768413252712258790483368349, 340277688901990513505701851101142784454, 34186615255370590673151040111910070178, 52312390778345394705204041492166285741,
  33932177892935994947926837655300875672, 42110288600458714472252067265923455365, 50096344996875281595027710930410805696, 33838715123351263797777207301803222382,
  46835275413750844655456123847664671027, 64805057019941503615343103145824099734, 33797176114643177436466824459741834766, 36585597116136627203732484412371835233,
  60443527658738398373744434414552291692, 33781625607486977200123010203148233618, 45381427065985187306817244466962176357, 33174098431657758179822901833666797456,
  33688257438567244710143982726936461311, 54146181986425309082449237467315771731, 33091019938884700330429927612946982140, 33625945914448083584915515266711617535
]

def chChunk9 : List ℕ :=
[
  66487361204087037922330020967318757328, 41959593067887702920913610158839049940, 42053054728252775488309144721160732671, 43315020632934968357057859204145291155,
  65801978018726590199007396971021803436, 42011515798775268219696427686819671512, 53221968834037152590140833726007549839, 340277811549026098465570394249371983808,
  41803820359114574601930387536609292546, 41824590420451031806338805537032838993, 51923889230676065820826462627836927855, 53575038364352428860870880502075170678,
  61793524843857913354015349155438536444, 41346895541764880124667780498492108110, 41731126697744298260965764413280813055, 51456578868993230003117975740161531743,
  340277804418418935710252418389411242614, 41211893921950148915264138026758843696, 41492277793847450986794001664199294975, 41471509240237403233783450453619449597,
  41544201159138202033986472751266733815, 41518315103352812529894413163788574517, 45464606178564318843955839993222340399, 41315736848397476433253018275226591724,
  41305353046972912456143700768826793693, 41243043424700792305710522446672502475, 41326121759030829435449162074039983875, 43138432057252296209652032024346959633,
  54005079555910598599223908728565604108, 53849310650147299920297897258890698734, 40775732429058688187360167549244679802, 40993809530952122487245269121129054207,
  40988727918084048714166606935367950033, 40978297292793496367080157465201680085, 44820678176973428081497839997393903311, 86145397110173480777787067110357016270,
  40754960389361131464153140002129983522, 40801721249203634599204456181824167537, 74306960272680223455954889622931840689, 40661497461316448636982184932061619634,
  40697875152921366220539997442642222671, 47032552593216119507711276120156479123, 73372346838100432599904195910984867482, 40505726812511813850550475120390976682,
  40583635747691174391426823635278437949, 46342301057823322029554658637770727046, 40100725280677042889836473595081793902, 40401878815379877227697421229056393215,
  40391494063207704974025877831372709413, 59691611125837034338378288552294162017, 60003158984330389481109077349674131756, 40246108008116499450147964559985487062,
  41975194523215844935967206646706019907, 59380071001712857719079379943235329618, 39882644534227685665486934361927196776, 40163029119738250628296430786933227519,
  41513313746599478022151703540686986805, 41300429100481286074795217432435957300, 39716488499419520211660002260880793134, 39944950195017935129661272993950138367,
  39903411503235800865561371567168888283, 39991689031557792001666647055716523519, 58476540042981533656304175178728676879, 39498408862183781258386195921423441440,
  340277777005053993151620238352289955839, 39415331637061323747902803866887400422, 39633407629743557738801897891278684159, 39623022402193934303830301357325098405,
  39643791986103764172326302319881690571, 39711443015201464840450209237749538253, 49171815564407523523764722433836260812, 48860263333369856048581395827483155912,
  48657013791240117605216177376694903468, 39197248830660398118201498788326285954, 39290711283317971640401552622968963071, 39389394476255820315018432598140460411,
  40884839836621499627411819581666041245, 72126195591790941306475063491622804888, 39093400675067300579187028387471962886, 40510951042414536139269276195924279295,
  58819290045553322005343948191278112132, 340277770191267600523004729802075941820, 39114169150157683292755904985876938118, 41830026742006192721995242453305859417,
  71343293621239152832544756882433580392, 38885705790004956383484243864554187782, 39020706380113559815219221737520168959, 66950554798386329082288742842818698575,
  38844166464381802187083544517744406648, 49898767482387240799013571259744714751, 57448453793229926804199695987054419272, 79603103067986795586334996591623808224,
  38833781159077730551724924944004823884, 57292808484966910787380787617198972211, 340277764962148427220650519689725355130, 38776713589655039595080085610708875748,
  70408688743344434182456292966148939051, 38740318388022922177383288725545430830, 56950058420323870190728838534206659863, 38636470787032997016392518920071422482,
  44851926875904397756706348240781647119, 69474015887686278773192778885062991232, 38615701045010191036120606509415410938, 70443891409422555182126300143309626631,
  38589766025274004054296421458342720550, 68383605025255459061263078939390582011, 38459930158504139409935672675125963420, 56451692583273172566421802610988883181,
  38376852141094007681539118197241162354, 38392498357758959976224345354198654151, 44561148746021928649648551295037545693, 67453128418848464921934765496716762699,
  37951080629538636583027876676141722166, 38299001839387614428001128800766197759, 340277753553135862411924649784344124619, 38138002999507857398701596643008721460,
  49576932705029091057031200994192465065, 340277751651628529666225233152760619976, 41923328992700572830987900807231451280, 61342766820142615926030663626423737522,
  38054924823649864469260537574368750182, 55797342846201419104272845022200142997, 37982231796531630349891072024473905646, 55703919121442490540563632640709958799,
  37784922217827566524051668838989310434, 44124841153651102530361949351254629445, 61565063781158747555542648157132299694, 37764151921184644664252323675721837986
]

def chChunk10 : List ℕ :=
[
  50355760911478992224662111642038379239, 57650071951745709793043518244690797300, 46227724944467055566931122452978084560, 46206955281656687524092210886125494887,
  46196570371035435383948196530681225827, 50947636483240872796541882136743977659, 56289690174761227368173176475777114832, 45490415779838994545714529105901397552,
  46051183682114102215547411682470199295, 46092722929138969226853991258364256817, 46066783867335072717365450381486269083, 51518772566264919147531477042354135713,
  51798353392077825920976999838326596510, 50707971051778258379599904121318024778, 340277865425078480920282808472540554682, 45698102900430189360298053274902743928,
  45812334303675382180781689715656434269, 93154997870271458990132529567020032625, 45168485451684778711635767050271204560, 45687717672872108130228241359640264703,
  48834828340072347364339160458943734349, 45116561373880976276528829922311677028, 45500793164084633147931543977822584831, 47842848643647640421773068230393143859,
  80257332473634678759074343091545056146, 45355405444787358158096665153826994876, 45402168996699769204216140246739132953, 340277860988182903325089118769716339229,
  44898480627448544216566674256634198506, 45220403904558707636484744094803886079, 45526772637679558478742243642454385149, 66607884184320229632695775247621628426,
  340277858135920695225377050704343605994, 45043862879511772136414700530547701092, 66389768260636834657962834385292698073, 44763476789184815468073276804788789891,
  44908862685807594806872370077346242977, 44940016389413539546481462067705881001, 340277855759003282920088708984057569733, 44680398296425056079633382601578000960,
  47053333660719792799677077037243244955, 44586933783780854639171687058146140612, 44555779527253417125280543610337820671, 44623281209250926862021003955370917887,
  64697132665821832799087398431968665997, 99229985194583118123612211610709533338, 44493470855728957033259098395579398676, 66452061500363659069147512770317328753,
  340277851163702156324502089823165755770, 44441547333436253473319347655743260300, 56846265249087686212629867289038627177, 87080010545568099811296574716592400844,
  44384594170519900021417635536936910784, 66171869520533898949999434929709064547, 340277849103740916143655707709662048556, 44285776129137410738322015650049048026,
  65237126309723398944385040057989800269, 340277848152973951420766445516074919664, 44192313757340118855471769015142726776, 63606629578602848760926989152683106615,
  79135796351971126991070473218500863328, 44088465520898839708610878345494674234, 55818181437941177577924250366974828841, 340277844983813600336937225590597624872,
  44155987643973790097408980952423872792, 74801373311771842318236206150220325153, 43953463901051452042879121644204208308, 44041768998180862447091027513075245307,
  50958184923128891546667116324855685391, 73278885495464051473425828732359025326, 43828847191854351158352823234172040476, 43886026872295676646465667137934401767,
  55755863893485053005221889309360333053, 340277841180786845365976250520004995322, 43787307945847462038486998820113494952, 50740100849021734499744606277788311771,
  340277839120842530552436508316341773314, 43724999115778361432646216173098513050, 66892360359403348056425509531447271641, 43579612664265874300333441957281411036,
  45620221697907665111366858771595862205, 63648184337937456659110566120429265106, 43371918888412312856750695247928111044, 43506920270816999490605801882217545727,
  63274322167752495418622435360261349551, 64306596523780467684144146984786207436, 43153839885013963072864823927319900046, 43278455326541120565679393324204359679,
  43288840316441385331451014202933190797, 43226531486430338304630360611024740491, 43221502245692743544192814798124163203, 50449315594458266007585721488317816959,
  62838557550441642377703001515231355006, 89416544131596864770918335539452715838, 43133068558783347065196390110349246580, 78352959922516784775459377005027205217,
  42987681790237304344533636563811183532, 42982647873530641143758829340782960691, 55714533732686879411750941565008420949, 42748835025535919410983987586063411540,
  42894219259223238965786489191025541119, 62651210353576760167251935657218482215, 82095405561004728600573760259713017850, 42863064845678097724702889158937164830,
  71623709915285521634303690290415345723, 42821526072340613853708794161207062282, 76172230953268248854287453800323031093, 42707294590712470325899578589441045854,
  50013152667787074406964384641276911631, 42582676455402374707205940355185386842, 45371046989448485513190615408552386559, 76768108984097219462460627077054734846,
  42634600137622701971446039012375803932, 72402495498335514960439588526959829005, 42520368100788108395529460224162673186, 46721033635256631908742308143462031335,
  71094084288264397084094148569028304896, 42364597610443425045717752005631356556, 42484042068405407147056442351848202195, 69256001217594590605303096945781841903,
  42312673849565582491763536015901602506, 44903677444124159033555469930900430773, 65704415974293608529215890893901209566, 42063441065022057635030888040554573398,
  42323057572280669597803161269557067775, 64146619895764848916466938692862681035, 42156901933097037855731237827801263636, 43480964490775568515062188600331280281
]

def chChunk11 : List ℕ :=
[
  55631133097453052821397343165185205633, 90195388661970479487803043831161366036, 50495857771821845267477689967109620380, 77387303468164071869467525994292651505,
  50443933852475566862200141254953875478, 85487283239859309596283356486572910061, 50225855324451028346703184941850180122, 55060251561880667487143675289256797639,
  49498931862768162435438642484059121136, 50184316157312019544969259569870602239, 50324567203027408774063930556170708411, 83746555963578343845797001702423209419,
  50111622099773105083198363667031932186, 74053741924868125536860353608572020143, 74271842697140924221995612116447274936, 340277925639480579430269792494965307300,
  50018158934478013295074608063657950318, 73586356295610249852947835117716448667, 340277924688708778819633222010543941056, 49135466170432768926574637429630843640,
  49862387973535984313612935035603582975, 49857443027213600146324420516736476537, 73150199080933176822374768961773708671, 49000464709074362800896343393377728258,
  49800079458077724135846111044536696831, 49774301627223893848054535366015264109, 75362150246047823451629105968405226865, 49685847102098789936679717638327383792,
  49763808012046890864676645495669466317, 72464805498864981653746257401512666470, 48875847207578711627749428049023871852, 49540460571636198172878461769027223551,
  49509306632037140606044654626746082491, 49556088094212154482010940104368137529, 71904574129716091379966040388669220161, 103591514556736456325841644659662399276,
  49452211253297290432552896988603108636, 99382109277597630848145236879168709935, 49322380617495062569740160960220902924, 71779673726659036276214462911538472213,
  97672296137965648908720805261122613430, 49228917847921223558482816023030023910, 49514643524431684781571754150265300093, 92531922248008915706406080157824001304,
  49104301772556664979604276073452683638, 57282418029881828959494718956977726699, 48387759893890469869594473399831898890, 63170480287917092206968353109478539263,
  48948530648364920887609145197680668124, 82652326708957292576850183048694539359, 49057612538077671103144567256372755210, 87699236878681695851801110452684006630,
  49026457331102437808316115814269992452, 76359253409099752472379620482945590485, 48896606491687181036183262538256496056, 75175397840918184878861933678698636483,
  48782373821261839135980815404192773512, 60647112592095815292184459135378334893, 48720064991293097616544755366635122050, 60387335330942627242785051548785910947,
  86363473579953481834114956007456908766, 48678526378739126936276965221492605164, 70844998491871091552235901881138226329, 84899245865829735333817145933863466310,
  48564294025566141126494354154749703482, 51726475307419309474345568859009786885, 77792282240563268363845179378303313038, 48470832048281169726025652277429024034,
  53668656583686944247697423326178780275, 48356599457426118505089393304003684298, 52515697382435231452742551701278368751, 84120401337001152976144188861783286900,
  48335829477709159054580362400381418928, 73804437993474563787112320978359100505, 48096982554538137182728877455670654152, 48299482529048027433800336344805745621,
  80195024911917390442896272562754364497, 48180058670443357447724763130520157238, 51550187581253801932228455558653748283, 48034672298434671680263524839448127074,
  50397207067400601325927724488599741375, 69598708911769063348574931480172373054, 340277898226064861230819593973746247168, 47390824160364512700649888489542662460,
  47961978320370591496813945736625848319, 73617534381715664686746068975189304339, 47266208084987876503569777493833823246, 47899669966641287717144964925863952383,
  63295152614689485103143265460012000253, 47079283971951936234021054094414193942, 47743898999823846527798431175430832127, 49992283810594300514045049799344071655,
  68726361268099400647521415974044902378, 73310039277357554063616638903789038024, 47505050888220687976133441996693059186, 59089244477821762275667733450431996855,
  47411586692526613846562553280819898204, 52204198946891955185743919488656417605, 46798894554013139433346110327802963162, 47499918568816058379805809641605365759,
  68165548998062955603146581598517011381, 47318123447551146798559832958373868354, 47307739567778585081986375933239436079, 50117034100465712463930499852833465235,
  69062740447022870888549344914349040546, 46580814758299314565422601113237336862, 48798105130529216124813267611846770687, 47100043651861500483922665972687053712,
  47209105736279315776440347985730020105, 58985524893596646682116296686229595007, 340277883806307166298620059895895174170, 46425043000288315247184603625124278998,
  46933887933962375668695445914990477311, 46928741353528330502584338068917265229, 46907927322584315939542046254723179339, 67245436546443801528085430700150432585,
  65791593426017781796148086935346751192, 46674269763415314241514628246287429994, 46715809010212889401026778017531110071, 49608089179513256982679433376260236067,
  340277876834136985315988874834630943536, 46653499229659735956917659418926132740, 46648329118637941058685122596346602255, 59712329764721841783040522392519385875,
  59560837195710705762193385941828119368, 340277874774168491654012631906517003030, 45853880838334580535477755933345066116, 46404266048378190594362870365737517055
]

def chChunk12 : List ℕ :=
[
  340277998530480560540229023386247640032, 54842081286949998556155042390456420148, 93123844091156113239308643638621579575, 54701682403031971540278194160701815916,
  69931079137101983876131409945097611541, 53777451026872885678054922983223604162, 59265908702111256741103128882672631807, 80097696689838224864260785603809847602,
  54504372270135768454514822430569149168, 67345310071020429841854770036451649791, 340277993301363804978836108340883500056, 54431678688025073546916309789245457028,
  57085078898702024039231641317201881329, 79692688560711690410628513992318855412, 340277991716776375845104134269048467292, 53497063827316612781158463112205844554,
  54244753307291382580962401962247913471, 54317446335873721497128763824134760649, 58456089767530006721962399507732179149, 340277988547591846134204123261812746456,
  54120136598089446177544864381864656274, 57713586563469634853394345421833971889, 79634256852532722008219334467969951940, 53964365632364907668040200269870938992,
  54005904641071789881600247665220593683, 53943596683095287387676843294067599507, 53902056327027200712654411837548734609, 53886483324151599781013214803636988043,
  73108739624453194630522723780933396617, 105304972521061209330574568441722188428, 52925902774568015763982220194561145622, 53813921892097755578585401457543544831,
  76691726845747815922895370769057130615, 53683976848241739353558739586922591040, 58185895109601291716786770927331387479, 97516527233208192191686448201461016688,
  53658045551908815110283408007914211646, 70045478900368510638620228032054634585, 340277979515443499787885401506148397568, 53465898003300929427449613391226094422,
  53538589922835223877414067345976928167, 66306654689420579547759918123970930747, 53393203470401501494504328265146706944, 57905499194834735682020465287109093415,
  65528063275003745068310201916858116150, 340277975712421580261944806228641196288, 53258202009032218357510576819214894438, 79256606929941023706269579155607726091,
  340277974761666704834143489637401377534, 53123199913834032770114953112870469322, 56368524181208536498304536939164674037, 62080291107350220787888043064957151224,
  340277973177081693515162037443055856094, 54530391750808304174281976631449770556, 96889958903572953850004303119282284530, 52988198294007180850409492578044754542,
  58030291951673458625779436329109497683, 340277971750938499930407007120168594296, 52873966653910647257499785793555419656, 52951912672678011987842455303941465911,
  95487934170594030971069502011300849621, 52738965192541345838031560402195986952, 56036338880010642787654796552641128217, 51960118603797463679500877511272835610,
  52816889659571741426611462969588776959, 80409211207660377241560128058118186929, 52593577869781419370746402424536185310, 76857551329326722994549629466274899851,
  52583192959158953324028453755129049414, 65164320698199059766845331774958806921, 95024224740835836116819386849345284354, 52510500248964286506704447241465513762,
  64852956713340855673160699511007422333, 52375499024841812780627869258520341986, 60916967358905478014938167212610496357, 340277960817323924869666811723873397562,
  52323574788591356816050301466280216174, 90067007494297513145735771384350058331, 52178187465833848606183213458388957572, 52157418436883853362175930328214873773,
  55787200696167176504371473412663617339, 340277957648132141345586537438938605400, 52032801093831215529399649357801078768, 55257583562496834449087956773950662435,
  340277955746624808599885994907447994662, 51939338958087506340925161319459733224, 53388353365232169869535004074550175501, 75798397939047123780321909990955755298,
  340277954162034961503837419073313712000, 51845875396217517680092745488979737642, 52006915115883976809529136831756052217, 54852577277135222210396029947568006926,
  51627796234353171571795544676221069454, 51851096770347258974393205272669529689, 75521957740021859867046593150211925739, 50900873248027191746185999822340110526,
  51544718930168179863720023857978998783, 51601883953676310765914848558877320901, 69266382580396811188594039880715019969, 50786640815634510644290821797298450514,
  50724332777955863722433846053463457791, 340277948457510544824792036166545113087, 50620485890032709666809205413282461660, 50589331158133878994179593920701071359,
  50568561653789507423364796824652152831, 51295483847803653164828186997743484927, 51269562850995250312331773279270676115, 53606142867067890994781451633786955409,
  111224190939196111915867593549657351820, 51227993496513028398026955576882647140, 63502797592015498468488973633770169989, 51098173398008083817595500586259589592,
  63191253283329813055021268276675683939, 101095595763052634782409082490444065162, 50994326668541254699113629248797033974, 51072256838841158321606507155341387213,
  340277940059202005960682298670338221671, 50911248175770614922641431506791451062, 51010079057813177341683270389368694337, 92372431984170629787872716735025981018,
  50797015743370680118172985493910995234, 81904569885874919806869906996851451443, 49997399808729080065892367767280824042, 50734707786812200387504242803817381887,
  60200731938237932582661928631122994717, 90974233190789389774827001953477864510, 340277936256194593839728928517375671458, 50599705135113971419741591641387320384
]

def chChunk13 : List ℕ :=
[
  102279513074969893859796530672625855562, 58840151769763654469948715963172144774, 87138456458235168065396629405249121335, 340278060170917047724765181091975675140,
  64655471800772762815486728635314490274, 91001669416469264202571773703034580018, 58699811753974679218645849155261317488, 95273454991532507852091096402384464933,
  58595964944324629418146693614463501190, 72797322076452808836136677946403924995, 340278058744761764955599854872189349532, 58580426163210887495580943791713705768,
  123218396684140353116715534071492979723, 58554425222686385659999579127672357682, 86173222189853493742625492459882097659, 58367500079559806224858475639211310060,
  107793798892530191484030930895911594969, 58429809067970363467291333602439741640, 107014975807233893904990647340254702557, 58211729272297642667526024969578889404,
  106391790795361866264781824362077694919, 58128650621035613184549170339039428674, 67750300833466010470243895903425735607, 107174199391192781421388352780583055214,
  57547111788287447616765216930135428950, 58092389558798744532477666379724816383, 91624791095502556105841838605820046259, 57972879813775873898478256333316178114,
  85892290478265579074809019070535117713, 57422493652966496495016233896458466842, 57957329071683132136281986410468671487, 101192673410124390890551445987775425429,
  57900186152740479196533219901662317138, 69796159755563857127175134068150053759, 57754800018082589313802563522133897892, 62505892280046286636843800935437380445,
  340278046384958056243497543118766943106, 57770420564697192090556946890505610050, 93961717391398116626262142783758216049, 57515951034970893297461945073822221790,
  62236168398886441349171623033667791595, 340278044483465230570741702718273105430, 56975950735547331563230611060662490718, 57464026244571907819045653021279453183,
  59183093092965817767324106876398283577, 110351885068449261547466820993015950134, 57318640109778557535299955619584819520, 57339409541218755416266934200808975035,
  105554202771148573339926503958100126491, 57334240533315098363029067559281380966, 84365728582361555640744386180680330007, 57194022925226988896409811078591299442,
  57188834833695593738628280702069582487, 97263675878241565297817637848854244101, 102466683007764034367799736134944440112, 57100560472541619471282882106718701742,
  74978046352915913591765938009748482799, 118856867322630176178968152393574397346, 57090175166278859606784446626633762600, 90316214715532565891368041911655934701,
  56913634774919449270986745591900159436, 81416492078376573313130726666419513963, 109510732977250560932730139381517661542, 56929286221455537647830937613007340758,
  83555821544507281411641143887303224015, 56768249353672917519153762683781791422, 83368867953842981759150302396966054579, 56840941589638672361228729267231932058,
  82963864049308359700440346753944726209, 56633247416927385393745473220190549484, 70304773022798748175458763985527974447, 56581322546846793482379847732372712402,
  82839174287319908468205139509995579941, 55979015635885360687820978223135339688, 56680067698765885978388891493610749951, 85580993679528289088423189010262993561,
  101878056595083470556218931420316319284, 56519013796091752378664276608264981638, 66556119453584246347511381422622976637, 340278024993090627505103656047355769256,
  55709013822345898453326231267328936944, 55677859248905810772024635818366664703, 56342473405253401966649707131177074687, 64878986018026262153652961666594712161,
  95522685240183647954268850044400840340, 340278021665449772728779801776428694118, 340278021348532286894655327582117185416, 56207471468507869306395610836486080266,
  56223099620747985004056540356278954561, 92344999562704722230707607506061175371, 55335163694769103555132051498504697550, 58019632909814557175581014876829712383,
  89786569271873486421572970191009294910, 55241700608278975847563322540340294896, 56010161177168646700573364005559271423, 56004986075776100800584628777679268377,
  87917317683614243582096671346916010529, 340278015485566052665857141451611517860, 55802466767488568561102432452864524776, 55911641989957032687424357568145730037,
  340278014534791833945325518951306308106, 55844004906670755838600518725134074116, 65969383253302555735688335755333937655, 55542847170811629442529258427469017246,
  61457005051376634865846383259642964317, 340278011841000458131551454204204362220, 55449384718149219719162617607675068448, 55568840268206235139257704511648508223,
  82998865217182451745474056776754866637, 55439000441333926890756228785500077380, 57251169016029548491448050174713473459, 81281460094077088368868718151631579580,
  55293613277038780923009777059950767225, 55309237789756973091868027312054544787, 81063378343266474365561862659528534423, 116676102641586150343968018281292770264,
  55168996250929029962960806690515341742, 57402074901689517922060803501309372797, 100160965635392834919299327166053820804, 340278003284264608753732835271321074886,
  55054764293911374183655647888669559756, 55070360759803276685008566304653650137, 99541523008380114585128386895542430055, 54836685607426878143677392315688107182,
  74822206772019367856207049580343142593, 340278000907344779076424831144052926816, 54878223348459024336079190593571146286, 73004921256579522115869563260469717317
]

def chChunk14 : List ℕ :=
[
  63570260524406612947398292953223155854, 107298814517037993806897443438054813639, 63341797005615044921792404368964603962, 72511834170590135949709059611117301663,
  340278133854176892943672244896750777786, 63357454789488925758857517991192186896, 91230061492190245059543019754389843881, 62812180032213221196540764715961562135,
  63253525662305116162124163568191733759, 91998635043021546010760117736765730703, 62677179363141276138147213854737711770, 66400113181126118789470987330283438079,
  91780571409287097728421247312522981264, 63019869688132213536602430038948069242, 65403179664961128191006513489357254411, 100071137289870469982148080134057045886,
  62967945134969107662415932678532647062, 65195676511735329950135010103836749573, 93369402419382769276044732473132134258, 62344868244272567103378104721239459000,
  62916021931048267691288877718430089215, 91188512185142014811633407666818592591, 62718711082752023759813802220888012520, 62770634843617810187629166322457194189,
  62760250172036324188249607803198713645, 68150282942173223313156329923055660853, 62095633082841864911397063471656350486, 62635633779575370486140214360916295679,
  65029710628435002924271072437370564375, 340278120702110902160304378511696212188, 62427937863372946853929151090916214556, 62479862337699681535434199141686914801,
  93684612153742065427955864132220432123, 62303320837251106395858063475695830044, 62391826703367978817967171582477414101, 90409687678105446904330663523493555950,
  340278118166722657938011789017442301588, 62116395298084062667089147086703052080, 67366042340111064306502815953137118895, 340278117215970200398744878707384004924,
  62012549994747134575298363045405017056, 62074856686004039884791909531960422041, 90101927321273243858196810461782027949, 61867161404340228699162186321936401322,
  61846391741525024897627467561220124247, 61815237484989136654268471303588490875, 61794468218996650052502704021818650229, 61732159864257836249764007830699322995,
  61701005132458161433635930678229544557, 61675043968001296912039854478201794151, 76899165922440204700849430819900698213, 83165018718198177490481656427993575012,
  61524464424065163471931546522295090796, 61550520589548208858331925125758135833, 80014529044020837054472067390118374989, 61462156069471448862161319092966276106,
  63108149274018114058988409041109593633, 61254461184421194090576015440881266248, 61244078571774509506238358421759798787, 61389462567210319300822147699329412609,
  76120255535639381843315118688944860713, 77495030548629787359155366565020708814, 61088304991171210939420372758533912890, 61140229940685489783370914813834112497,
  61104101426552736993933335951664164339, 75445230164910923692383529037256666605, 75341377731030900748774055729969966578, 71021382880057408486695901090164059630,
  64790606270670401310669701353554326130, 60927341810379005607031409169984204250, 60896337928850827338403406942890175951, 71150043787396258937736811673201225162,
  70952736506767099747680143203037230390, 66940160442739458923947048509518918882, 60740491854305969887404954509175106998, 64323205430345198402309103218101792177,
  67063706159651977456173000094585400742, 340278093447166016246792466355692908318, 66715822270101129564028087971599626848, 62194337573052288740185828703421607944,
  65885054772718632034407895658280332678, 65075056462753348816938799001304182824, 60397784637521859398935288979008007830, 60330218162357895922990362619546250602,
  60304294232006318305167761322429590879, 89693444965023210921597048920036945245, 340278085524248213723327490183048081165, 60226370402091009765342661609879000100,
  62163545175872868961095263429983939889, 59655214578486992105025281216404926114, 60008290606420706817239969363275874303, 61763736413823525314078466017823108387,
  93061536530159353898236239697021578558, 59914827995272958048486444552415888310, 60055038873549134969268166741886840075, 74718510953443104016565727455132069165,
  340278081245854901075685475943925034405, 59769441623279996175171080871092175612, 59707133985171988158940575444811721965, 59774856795247490272031487557994753255,
  74199614501241155585423676317787565285, 110756884223959002690434947678974522468, 59530592164777564076405506518700675862, 59618919604829193819047513317638745285,
  69277071258583684438866095268107332819, 59032130081761119843888941621795893786, 59457899613307577939619796036828332031, 59421591887838488658469887538057784497,
  88665141002649633210029523322429713583, 59359689183115729382389089303697960454, 88509330739169803709409898320372247719, 340278071262992783554209376073456826302,
  340278070787616554987491799482207454926, 59239819262300264348412785202061663110, 91718149761106469238859778609830767757, 340278068886116475649134705738762699366,
  59203476436047194901633404162280806882, 109195685820386389655001470637478718597, 59042508970961026688802684360664826644, 59063278719676559198314641548153662473,
  88042054924134642389041049589598071907, 58450584276835519811833615422095244568, 58990585610769648344366481313719451647, 76431946040937087697797393409301490769,
  58855583114891003976973155725736556388, 77937708326184235164846057320147004485, 340278065083092138234661114041768228768, 58902534282256031485629047602426040990
]

def chChunk15 : List ℕ :=
[
  69401752933865802370531589946009268953, 97772462018017079263295289356878820056, 66737620633056432293803507137759294517, 67423003659936376121794455908656807935,
  67402234076564616677077992928558265009, 84064680578326834803386909719529599659, 97412681299246033243159595039111197360, 67142615668099668966753731847990297362,
  67277617370978558547167050856524624405, 85155048666080076620992740982046274199, 88374901045409692530507285857033535194, 67090691907227859660074378689711062816,
  67210218289931518950233467132076044913, 340278187254792598880457705605456278154, 66955689812017556850203196866612845866, 122592001812421868354377832117000286807,
  66934921020725452428900296269861110120, 79619945322111015076147538442739593803, 66789533777199719896716134594218572406, 73451374800945649219179756689818071603,
  66145687540622386386882493092820432548, 66716842177270449396131446482960449535, 114055736527203825870929260350907298349, 66644147722126662096719212779915463226,
  71322568740492838708653260451766415889, 340278181074920968186413630965228778788, 68778244402181363112070087708430193148, 106516430217768039279059710463692452394,
  66477991211925342837829199326062070276, 66628657435262514885960935905069969917, 104335649850007233371115957081927135756, 65730297612055880224362929933433981384,
  66405298185272650547192898788848369663, 98198232738001673158302641869111898607, 65667989891285047674045905644123867556, 66207988289198858940304534991507488767,
  66275543140019918374769720676568740193, 97637444720443702751522974397367529943, 137704904921229670899476681300609741944, 65491448945839908989882051488683280708,
  66182026092209362596951390401716748287, 121190148216372235405168984772338069951, 65989908493501959125889759051373955230, 95591654876076235449281303281399312803,
  137393367109681312803085181613918925510, 340278171567396393494739099699948837496, 65896445090099181693323387371020509118, 65937984494963880117758035193004765473,
  119632379818669123908600517773436465551, 65179906855934506887455351515682325126, 65818806011904766823134691656526528511, 97138974232877462066239957005186052481,
  119074943792712411863085841798735347758, 68363025132955611697017157448412191112, 109320298991888361696085479856899961212, 65740673807441496821380102489052826890,
  81520537197621349401636641177598898531, 340278166338257876862759402390280092982, 65678365294386605080505398312600361142, 78706308498678366313356122292295250255,
  65595287276983691857878957213892622728, 77221309220060369719026049611472515401, 340278164753668030098752782837248309598, 65590130397537734567949314968917136636,
  96235538506499816133749072119488917837, 64837208132642284345827655536365680892, 65397977383359404901601309744038346751, 71956315450525201321890345718728962353,
  340278162852148607504555216998266975596, 65314899285157887541977309210103927472, 95830636166760163482761039677123539223, 64650283068836961501751848485296289228,
  65169512596245009659154491495658881023, 65465556153431720535781829811898364053, 101157897102636495737987349717132325130, 143935661151232093162705781635207022538,
  340278158098412916858962731510582627480, 66784354955776797127184442088854547108, 340278157781485759341408736004974129402, 64982588007823167093341652391933797816,
  67148234774264096575896128351005389021, 64338740662026163136990332907248562766, 64909893950301181283520075611853619199, 65813810677994261373538044654227501261,
  128511343877659525174746407531046318286, 64743737915482128873310239087960541372, 75528575440949637477988745541419216981, 126801081517977699965246718358079353020,
  64722968491220669516290677926713776250, 94958514742309160131080858132879454379, 64619120572459727930111365224529413934, 86401261547358509437591832752458510491,
  63985658771138303398936141257314548926, 84791514194266763615507847658077749247, 63871427606408311894156263948273990786, 64562005389879303765446674739343851519,
  94304079978228786032469629081328103559, 64401040935223989050489416401985879120, 71052536028470476257989055690596888569, 63746808678808153389677206181766312054,
  74946775468563128834042907989306310655, 340278146689356830185596116664268501852, 64349116937145254425924485225775258442, 74438202450233400999741769848518684765,
  340278145421696558218763901229323138772, 92320469502581338191311088887626881296, 64120652626474631543320582758500546368, 82361520848832613483378339306914394075,
  63559881871973583714547464718659367988, 69121071952864399399056108261286674431, 115274182491899815985023460621153874558, 65621292894591976651407472699905821278,
  63487188765184713368751542626747101240, 79079891780731081495315240076330467327, 63404111857008756317895683453716935492, 64001234793566198031241195483905720319,
  114180361634557128975756788936687431713, 63840264159281038690098277287902856730, 78612793916416508639742354055637970943, 63154879230898597912002587214319336222,
  63726032758333036819989963544007081983, 76909481272928127459431949973007183855, 92808832587523621274799576834814784686, 63082184856463963078144708799084643764,
  74074442028079192517170768439788240895, 63051029173807839181419003732191228182, 63596381100404361553306225846079913983, 108171120389279098846133490125292384205
]

def chChunk16 : List ℕ :=
[
  71878062977182851816812090562231992319, 71919601272940296503315866960711857533, 89516637439171292040192489866388780569, 71068061814998882161182103771545813838,
  71945741974136449183491536916676280319, 93362689750626142021255910873348257290, 71659983181500459426032282551694410524, 71732676210036829627414720436420687215,
  91856923661636534419524026993084282353, 71566520253461821338974262521879085762, 74126381633638106288482739792334501329, 340278254758265439319512437138380961264,
  71514596809499042358624804219874460666, 74760034691955076709312761701198280133, 89312698200894021815787716217994229216, 340278253173670756704657628577801191970,
  70600748442463544973541127328548274690, 71275747192526979686799876334399062015, 71213439313305887508968995055451190677, 71171899987691175575020863267698324745,
  71203053373273447761001330885456770441, 73389186080928118016637877399534646661, 340278247152238525819408422089390044772, 70933049895358607621665475649597882066,
  70164589484924060140676745645776647379, 70881126292931034085320337109794488319, 70849971877953354025150265341291214151, 78020658924345802004355173837965702475,
  153749102215139562710673800858021737814, 70652662695825286753907908038395575072, 72724450862561776877142723620501271843, 340278241289274709405355137073238914384,
  70673432279573121779572345733775517862, 76681831833603489273374577620871230751, 131785686503505809401735932198810695982, 129916459634421182160375041673548554714,
  149387572853902607103395620306862356528, 70465736047444623960360953737303974242, 74500670688888736677770040304837014633, 340278237169361900708474282325672736506,
  70403427692840042652062718528491907178, 104429324586348132728998288660929918189, 70309965081724921228115960566003551858, 114460835460421031061601496686875587669,
  69479196158223408925290785100625628762, 70387886383553059500702681851468644351, 128044017194894455356132145927873180899, 70268426469572317278486450524036292662,
  340278231464851991545099108391549220055, 70143809918759003936372295797734924450, 105675323712439262809840609677580645569, 69998422674902033383795960070316641810,
  71520279458005089609510709135097935007, 106890550830219133044252182343506670772, 340278229404864155070006216612512812538, 69832267432388791627389566703199608556,
  69952202953483694870006989191244493957, 103557004025458606549640381859538220186, 119729173197794508639413229787833191882, 69697264544885982878632776113072265704,
  69676495199004042800287584399199777747, 69702967953594489068271524866848535655, 340278224334196470871537631911509046378, 69510339005731028186990958186308458690,
  101043668936283497751499263360198718393, 114121492590501940514327523206180520312, 69468799997021748912227032847450264984, 93566621067624069879851621766482048061,
  112065343034507641220866583725133411424, 69385722296533927302735992350665363394, 90295606833604505006892593387143377965, 68451107277407811324860148201467822656,
  86349219888430838079249383655350009855, 108042993065577842420425750175149865106, 340278218154339347398011086096526757100, 69229951013895539273732258619374064274,
  71789926481374642793335789298760233835, 102435261539613389141799720979858011160, 107143045612536834823936170975787764918, 69167641946526430487209679996547256372,
  101594079499834904797413365006147990535, 340278214668251839184184880206787066115, 69094948918692501511077801925796982252, 101469443941769998806089600912520197109,
  136147215864261606334605778550913644612, 68980716486301008322412755492784065844, 101344798867831684924971714813008622559, 68908023221067902390753994589693559150,
  101282488451828409487008587579378054085, 68783407462628094896312676983179591846, 94812860256548461952273510771508327205, 340278209597576901762847601543435402566,
  68824945203665060669824882701414195464, 90918659168176723870128537053527225269, 67724174783581435176390177937670422954, 75621915563324698607648566745178767359,
  340278207537601154324585141517063893956, 68710713168987240008680609835605712200, 123685703403686140003607886865201050533, 68617251031668248511605457753736370244,
  84947283263752505873563982434264232853, 340278205160724846456405648222568987772, 68523787789308925123856006051659012080, 112404619402018011878153068778213553031,
  68295323634993511318352572465685875672, 79453811633518033387323068124079141717, 68222631162068627044945473346681846032, 100503633935164124922136479430985855821,
  68274553655264448183257113338607845202, 100347863604455291923933536054053647193, 68181091361063207898717305466745011898, 78031062556165161047720761750600889155,
  108544965764118792095849838021300335892, 68087629621824190591952801615095941990, 78799824985680189521698263180945339191, 67973395842167092456341176500432025512,
  78654438295497950720919513121194324767, 67848779291431152488057644991242582046, 68030575204692421863145296401872663181, 105398433867793492820760185466569175847,
  67859163251333802490727112428817107760, 71177092205765324864647622053665911553, 67069930959658023554021848105818534688, 67776085472349252395110321957587189759,
  99413290154780484994785830777562411767, 67018007040298456778568664207824926140, 67620314268188263764096219703178887167, 67646304678117882778456237721920942807
]

def chChunk17 : List ℕ :=
[
  76094272123140668832534264762578450633, 143309599562201836431277057314754214201, 75928116484215751659902184047932369026, 80855856499053052148510425572907104531,
  142066434284676576773747067396845025586, 75995644153333398859595323404856486522, 136923017857295962451785699109190842651, 75834652922343351365258944983510050274,
  131502197141151142193292616978904332549, 75751575697232982744038221436118522380, 130193735955796629466518367448547539193, 75668496887526722877290698244498676878,
  111937244178619561508059396879080831209, 340278319250954463418568615449021137424, 75626958275540972806558655096606058080, 340278318458624480505260195181550581983,
  75632150890194669481275578166928107086, 340278317983231326571235417074539772121, 75538741045642778595968723078877963824, 74889646495773010708819911740789700819,
  75414181545493249131971701767621378047, 112716346837721985088555796825506920623, 75242722206772314459307276629168837596, 81541528861130558544676270569594763339,
  340278316081714322086930934563084253342, 75221952783075512041733901959272620992, 111096185738801043319157187373842249873, 340278314655600143238362526394702642442,
  75128490012128209927020519088621642016, 110878003263309555965509558721759099009, 74983103243927928825298207691738987505, 79121781935519773346473604951782275165,
  340278311327956870610400001301346400712, 74972718808663569689530569041008156414, 96370715853897089263957310014898387033, 74391177440586385475314086479956163172,
  77584628496826854632812275409782636543, 340278309426437447979304443642386266204, 77065323224653889175843557850977819964, 123124935344521496916671868119782078554,
  76566843394429970797493810549430967108, 119601208448865868763278001685945858134, 74214637604337940488188721972021973788, 74811789852895310817879596942635368447,
  118264945484884540891532337725174659127, 74526174306641247319893050015822010472, 77096645926625943747369346495217874959, 117579562299519257649398695983636167054,
  73955019750695082963101501964641522328, 74411942666550743100461933924053090303, 74417250086131761635501782405290473465, 92538786511149309827399707031650514933,
  73716171401413522856260249981335912766, 74318479343324049858624963188111507455, 109413831692315268370439535984780064737, 74173092574224219683423437626881626698,
  77865101898114561848292616100896389053, 73518861268531826899260328322984196578, 74230234698521800123154124778941644799, 73487707011997135590492102716801759191,
  75840095825075562205926228350361206783, 108853017480673578490451693157832275916, 340278295165213450619378749521773219600, 73975782997730123410418998593185674994,
  81235033287662577779079969814552983455, 152658719875584705169587887700163049814, 73871934919572308486914516239240679968, 92112840538715829669260171177095280523,
  147362577079871927064630834426678099002, 73851165495569584323546219885694702016, 92424531735986939021844684569317554055, 73685009855774239511002839791066694908,
  91645685781027220856348691459523688169, 340278287876123365987877620691355776904, 73763079151890524133769975986024376492, 340278286450011604954052983261760665469,
  73669432253831672710579486448757138932, 133496002103178199758259012313806354277, 72750391350584793855067299952927985926, 75403757885906483881658867032389124095,
  132720299938716668943614123920080058190, 73607186489575872414687816940946350974, 131474148692656220943886816298622465868, 73300774342186660114147575348598431234,
  75694530713390554687298456123345811231, 131162610881105445254112756228279842612, 73259235175029502611191047948051045722, 107575815597638741811127803892302821139,
  73155387019441241199466948102471436836, 94968577665493062985006377726063359597, 72335002848132466467328319148215518360, 94355878713347931493218140819859505151,
  122564167283316159633942442951875576964, 73191918733178811753061729705036633250, 119261866481278337744954599136697857798, 73041155301532244192429819884974265146,
  91448365667762438987080874075280586481, 116177642147296560469577338826939450410, 73046531092200589938677701763801699598, 107108468841952577864571321221006571239,
  72885384096699062849696169997486674008, 89932210230821994735020999301734807251, 340278274248693235969773888068778736206, 72890576315983275899973850568456820360,
  106360664586756469363676972081569806019, 340278273773319425273143408046429196286, 72729613210587146644889413039777797342, 84916442431318961478206481363922794165,
  71867687891004864553364687303172306946, 72667303432241494146816540952116133887, 105737638454944070553762705940840265381, 111130729600711245917553394013698670364,
  71691148530149572817672363479011315578, 72459609574408249950804796858516176895, 72449224586218680614477634869135357415, 79921442871328118440538414827196724863,
  340278266484239011955962668965092408228, 72366145854083119841119448132324446176, 72355761340189016010871300156737664451, 72350605013373332984862668845131708007,
  76556826424774757988062112830724585065, 72288323285961587117995541137496815208, 76162208115341321157621371076666013271, 340278261888945138915299642364517038326,
  340278261730483978035916867191169306234, 71192680901069873025390928274798038440, 71182296148894060379280431527027474431, 71119988269671738706736888815025192959
]

def chChunk18 : List ℕ :=
[
  130006828482886464407776504135119092839, 340278385962140842937917074621223033296, 80237787767021107454124785565060984330, 123339751032182235440587170678282468441,
  79323941696269956382476599227628607898, 85093177330463690483939839716175183871, 340278384535990395650665613700258741336, 80082016879160935445803033991327672240,
  118760119534517531963952224417174993977, 124586053969760714302361009531036909118, 340278383585225848779415301390791236930, 79905476092170902329292115511410581732,
  82008390476141187369839790886123158409, 127174926895281220708030672382931844134, 79791244293610774914751065721888200964, 79869142699527513367180637260973030383,
  117950143614267325843485897262113307663, 78918935093762665649336422904145787968, 79625088575726186909028435920061136895, 79682404055328288537760386126652062553,
  101116584520022685698732752666804173803, 79500470757316629989488526787400583886, 99018615960126376419931084330884873029, 78721624327038744616747758557375774622,
  79589036359490220755603510240968900607, 118888021108958084863437047072847379411, 340278374077706109717235924243189225528, 79313546010443300256417284595242129632,
  79401938736541463450896604610703735699, 117018794239863785588316707419186084777, 79157774727830290519320930287463323644, 81509930762109089894758940398296447761,
  92102742963467650433408629076644543412, 79074695918103479116284486089704751528, 79209697300288151267154894936881445629, 149696302486196366716996334227891895185,
  79002002494439435580058126801158303092, 86474253350889438976939357398108814187, 154060640028585963084323828025323831396, 78960463565481789566421539254222744888,
  127826172186167715928552320528124033889, 78846231211781695034774710556628375458, 116330028577629064016805120948356987725, 78731998937850174572458576285376860090,
  116298841043177006041780871270143834829, 169014454981110655218229023888531279532, 98084041349024210871006567123673053484, 164652925619924474938104397050097057126,
  78778765028972242309451863463187607080, 163562543279627325100789763174689094467, 80824781620009729433218185736871505058, 162783698750810833071241848331991595838,
  78617767377382009185139853721186364398, 97305408677503960620667990259673938709, 340278359657989518742526780558275525750, 77631228200824982794675870823142945796,
  78493149403284679098000019979375935487, 128854078684302054767870060294765624075, 340278358231858414637329680591346489040, 78389301957595706944972824933487243092,
  78394534267597161074899827275266472529, 120068533184149635271459436813949680375, 78326993444532323317393569143042496148, 86687151618507741936350857863296531145,
  142533741002413782668810263235259941002, 78233530833406335195345260656009439938, 115239992309555619907691671178964974291, 78108914441138809716310586706100901488,
  78212761409802622040743167506469829309, 78186867586297870609675021618198690491, 140197207416044095573564857062892714705, 78025836423728682415792963768896345652,
  81458500603867635960817144709063064241, 132159531879003167889775925864593374410, 131723378942871735222249937581332780566, 76987373882840813679792822768556990110,
  77870065537232311938165914306562686975, 119663524042896401348234379463725496979, 126458389928295659010120490947363034580, 125430315150286420215875465289943635424,
  124059548779616300686680144271524257174, 340278345555197667397719670151500159242, 77750932372077739087267375171387940158, 113494957006972435912199481627063827069,
  77672754374368781318974946260251856196, 96785952872704713284649759555300833897, 119573404293813194805658167339680680114, 77579291287881071776941836971436300668,
  77620830538569085258358738275973282389, 93629223045352818868277382604767312473, 117828792549323731541200452901668406280, 77444289668046997698185094017755403528,
  85217348136557605634565987284587329937, 113280340501235133132833135558910163552, 77402750897517872930316551310467683616, 83566165019583328753923173707425462841,
  340278340642928279510684070271810027184, 77309288048221394733992855434725053636, 82164620171527534712110229265722718757, 112345727066660177574229715975104117504,
  77101593004703925783795420559512518014, 80710700833601922924314354146967370229, 76883515268975519650008007176531098176, 78892986686849864084241303227654289873,
  76104666778721887171055746115916741136, 76997745562738597692506866321942052863, 95747439308074614607525528495909190121, 76011204167610406343018340540750381906,
  76935436890670059331557577755285848063, 89267579964265145392771990614967007695, 340278333670692815242500780772545542624, 76623894880007283373895628232558661302,
  76748511352913882158028773793915419023, 81385323722860847145968349751466867085, 76385045263031601063271282028446169528, 76660292219688811640365487844566710529,
  160288666513488294977376047199101204907, 76405815955833484177050258129148212108, 144555949945690408784434942078891407733, 75606198357379904772684080679679445560,
  76260428791926461781687969101341851647, 96754748233224299398046730699881134425, 75554274438044516827068923017969026870, 88903950371307708228927697439140282367,
  139259688349901460640224695005655284068, 76156580556704981610689108388687398862, 138948105333528842873481519834824390985, 76052732876492948747754069358638286666
]

def chChunk19 : List ℕ :=
[
  96069371699552545552043375192492949417, 136396446117071514418876164763182120892, 84630538332169279027274407554022661706, 125053353556494237447244268585824763805,
  84599383679498598786011953383684857286, 135271788545032052204955650124549799841, 84568229740488275142658347209322421684, 134059912530706662768655363059891650457,
  84443612793019139137773830164595891696, 124367928023235745188399618393653067643, 83394766133778331680001487714259328382, 84293065737444857872587978852339744767,
  89683246190268618174231597726830247785, 89184783316215833391059585588147601256, 155618329087270729467093325434709032804, 84230770851203551433908021428702835566,
  153123173728145711693554704692610285405, 84142454821447325177580036262526082328, 84194437693516091489645471738454031991, 123495920247442383359272197751229333324,
  83965914509843193327346465819058524930, 84095764957403374765492473310293737059, 121397758488281250814764036422892601151, 83924375659586596604839865107506286312,
  84002293630693511010971780727630282525, 340278436193632466414021265404952133421, 83913990432038187962695996232566730808, 114346954329451083102582807975559118609,
  83768603584660529193225871878864784928, 83826024281618812598926881485113343739, 340278434925935926377448202173969678090, 83784484321969571084666027320055462848,
  142188362447843667732687593223541440253, 83498601771135574382379301723839814846, 83639097631787368723045500373230894609, 162004854223123495429458847369244524267,
  83628454594950606548118807616444196916, 134679853826580395690782825826246803167, 83363600309763939617764988030186840886, 83514475380301283722978401961186901509,
  132032082428167267584835004433870044853, 83311674488951372693106657725532757032, 101988962649914801556650647776698252967, 83238981540606738283379374008876157662,
  97190936025619858527584112057526468041, 129633203250006169451230162883439773040, 82055136906108339842341163756192160742, 88623594704909570925140662437036097535,
  128698577887286271042528343800545754780, 83145518929479540921794909754954243028, 96246273767320265410909089617871322543, 83062440753620342221122251678547067060,
  83410399516776994502881745794790014379, 150166417385526269232740948227209772684, 82989747805313193846842984948787862952, 122810394882383259795949309605605621355,
  82875515214470223176792384920230583162, 121563919432727478764067464790256598603, 82833975888839815536155301039088092660, 121439298603491840565367737314182905413,
  82854745710111344348232739154185569538, 82911983708933677636055109938697551423, 139792208262130160973246176022162783828, 340278421139996278041345361803883600720,
  82605512133281386150080724874035881540, 82693809148919451529238207483903950369, 86463975553827449509577575674050199083, 132284147004623517121311481161605135902,
  82366663467054518183714834051429326836, 84885513978478422000598787663377415661, 131349533570072740927661277669768379928, 82397816455903558349649714506139066044,
  82392659424480016931202738290615860711, 82761858385471203328244461080053104123, 340278414484736329042761798665708584442, 82221275510469291676310832939538735168,
  84438594568785052088511221756169371093, 126229928867523550225094347001939049950, 81213965483083240935865182425617554058, 82044735040390710041994518205214162943,
  102445851021181344126950510060079496631, 120037404485103226320181797440808697886, 340278411157068877603253164731999343692, 81909732945188886259465087216051706944,
  81894379087700975201313931555343777165, 102082117061501094755022440131283598747, 80902425294663410600781730917690524528, 81764347128299657134841263493157814271,
  90015256714127896210275750570453056897, 118804944359717195287220312304827909026, 81618960201187230538346932158394159334, 84666897645148342966482784398834875739,
  80694729617317023226324961566515084662, 81608575528233546071477964509153656831, 95010191307875739718466930594433809759, 100825709622681326726792539538236653338,
  80466267446325454577278133796317579116, 81442419097274886419935057011689848831, 81426904086943163423881173327034006845, 81395700708894570280097062763068210497,
  93229311920626363020966399545867058485, 107693429082334187882291544086392290612, 80227417512463719039210905232631090930, 340278398163490644528637932255414648831,
  81130876532001717935662109369229135104, 81177635330844550632967505795412344071, 100835951605705869156691785692764781829, 80995875070631222441107775331495198790,
  80985490318456628369513962428864347189, 100368639184010033163462877418019699947, 80757025612140879987842000337525816874, 80892027548869473630849617381667322911,
  80918189563867940706252604612093361367, 79843179146611513524821505632439188698, 80663562684097405958294309259439046655, 80772726022413986926829924605675912365,
  149228900695133220093927695080126889143, 159979858447656589417454143645286680448, 80528561064263331640138035852137361416, 89215466644969932020304827002209516687,
  156864480332501842622233101427258834936, 80435098770065723113404652566931993010, 88301551726129238308909764358042107007, 148608728327416959214093725662667095848,
  80352020594199257520929253010017905358, 87845102272979330490421490004009106385, 147424884643656511220482015511197662914, 80300096755582662917738266008087324634
]

def chChunk20 : List ℕ :=
[
  88935135532432935034214230303104516817, 163871441190613660973171724909172310758, 340278517007497056536610190058252429638, 88769193888062944160878329783957486708,
  131439830632762238113838685925790139079, 88639052988949179353663732252828784008, 110182238020502058374528065518992048675, 134929382173753820760622387595130127038,
  340278515264446048561178539558262694578, 88587129386527665444419259693379383982, 107004852145289162991226683169393689251, 130879222343479474433295139219059131580,
  141349897321083312503564048171019423596, 88317125988423729222180682000758759698, 88499073868803361518587348969982214759, 137922981394438236235764952897950663315,
  88223663060370583564013978128966903542, 97782850578105379779794117147970453991, 131097158577690285875881641968197517964, 88140584250733233483955102910221279838,
  113547142381472757614913896046970487373, 88047121639556470458348843849639675828, 91671444916986862399139795422752489917, 162316392035767155703241075215982084724,
  88182123576304402984415326307003163176, 92196090803314714644232181214241440313, 162160623129967589360408778154594550352, 87932891347048334876722158076324243556,
  90113920817238528062040097219675898405, 161690698337235168465079748580859789862, 87818657250140082362559134542899470912, 129788633649063049589157396002141585933,
  86925580447433173717403684275000200514, 101916381255222001613952591108102881279, 160132944193891847975705343559252329149, 87704424659291076195619556190381042958,
  142904828067104349789430158063204254185, 87538270525978154303076676122625073560, 116413271233154385719436624916322926907, 87507116110994391520238632963388887600,
  108936117672972860540942913419975016757, 87475961062173239199525899555778479922, 91427622941049268844924688308193149235, 129165993983377943448012536150853894628,
  87320188828822279292007073112667214264, 90461747657439690255042357388264816917, 340278494347891983730374283639796679494, 87470809252831617338900692496299619962,
  157176018145609738158502582883476521421, 87403266846196147193349731279420811628, 149820909529528654865585006179021832635, 87278650612389782169737177552590499980,
  86364802245342194050531188757187215779, 87315080911263790190440587826404851711, 146206961061462238748384043679564120477, 86987878343752273911348633327214944454,
  91240443396746208527278941365791047915, 147861037581345063955867731811841556888, 87060570737513080730286293798875590418, 128480195597475991313866784217546703225,
  86915183652395317539828861051701973472, 128324384065618665118175567582443553117, 86832106268811699150058110645302088040, 128075149538008427742874057060165435729,
  85990952276226559718121200151985869130, 86847683242345147700521927543246880767, 135583381499345260718993864650289398101, 340278485632658705477211979878187950110,
  86614025839287081388753351201511204862, 91977891689422304313738103893766783271, 137299905770978837574652267732194378050, 86562102236884907949027152971239941002,
  127452126204650272536038230307391357211, 85606717871850180814348112461048861598, 86468639388067174081188795512141971455, 127202943967613510324116699566903083269,
  86260946008353207888932062139620281534, 86375176304829193132927438599141408861, 86370197771742845794370904483499688179, 133717220938507598300838633562457587957,
  86177867357111735734765527760300958254, 93286741567910725585985198704977461311, 130318279346974872920551858078015701232, 86146711832919190365747664439391182704,
  86162339676600428377073926887604175053, 130103382324931089943378261960016085195, 129947613419170209300564550024013700892, 128608000829660970106800463186998222614,
  85056326640376757703900021814716555150, 85959786219515747632638096001140850687, 85944534485676105294223285267420102821, 94470184198394115258397141642822631591,
  340278470896031882260191524283650032138, 340278469945277006906182250588343197366, 84838246686225950712690936615542349476, 85731322379720450124329936987545468927,
  85752091175085580633834367466060726395, 85715966148710577527369616453348704381, 117659315885980159851684369887604457591, 340278463923871372942377865840285993750,
  85461318823145696520767882271329376088, 106599498516398813314721634723892772747, 340278462339300868917699229954740994606, 85497961774023764146000768616418409606,
  156705919841443635649460327538856378445, 85388625557921083415387274183974605910, 90368354767819749724419192501014315063, 84267085791934905948652551139711729724,
  85373120848986519694887998093791133695, 109923296622818300343578537166920171567, 85222469681574057885250440894523789992, 105820682678066311907464912262371557391,
  85108236615345186725659153446193089204, 87055428357083216481966557470214012737, 105353324937717103623595177628086124578, 84049006946985627841297764455383320272,
  85066697529059151423150774675705102335, 105509698353207070612350573890690826233, 84900542681030464310724220394258976548, 88239239320959359399615366172552150797,
  125302710729220258242387932673792098292, 340278452356407318992866689793585336010, 84879772384386343173380125433052818546, 125364912238367035206635227808925433817,
  84744770447640818241889569332485447218, 98426685089951926800338511428911054773, 139480670451053291804934452508101590992, 84651308311891058742333116626544517966
]

def chChunk21 : List ℕ :=
[
  144026128401808534020762563086486816369, 93592579142970779219892060147353807716, 108967260522262466398409207093422409319, 340278587997033226636207298970982697252,
  93519886036206078646170494991051680648, 136237565222071809524381185477283104343, 92564501671195532886685469776812592560, 93436808335714653244150837444851990527,
  97689403182396465599126909594150848063, 135894944980782027835778279598595720786, 93281037053078656521460511812873505444, 135801477932900699874532743229516891691,
  92336036806415006275503806341738285648, 92221806117056407947948294979735977983, 93156419472358480183795249722177945599, 93135649968292301395794208283414185301,
  93109701724675050829504024470344254991, 135458740657708461380051454984809039371, 340278579281831380638835927292751927158, 92938340072820516478113081820987680496,
  115997974477161597053930606770715444713, 340278577538756193888755051877081761272, 92855262055418851491441739005881116076, 92922996202011331058895517167535867339,
  134804468517432645058580440504300029415, 340278574528042496574475483443520752580, 92647566694987532191583450741460854092, 119144479118747533855455956241647224231,
  91681796943957749986306025477037511148, 92512566659744568351670287256257495039, 126901739725738187310395656669550953879, 92481411452458574065658663425172723394,
  98333360652910596873585388966958679433, 101895539068423203861771625296111618020, 91380640873893267738917809058128610720, 92284100844200649265428887501567492095,
  92294485834661891963848034888737834347, 94387344815345099201041787889389618537, 340278567397396647159897534339974776174, 92169868887183069229429903770871552880,
  115063120660820400891464843348343735627, 91224867689758417741207325687720072838, 92081598337363646420681164168326086655, 118334251253516024119227683453561292095,
  91069097040965872415689741696925849142, 92019318503554418020615423776512212991, 115530393361255138442839081550468695347, 340278561851367241836594048127106307598,
  91889479707218841478208519020929243176, 107368047980161674846973386390557508891, 340278560425211959104322210076219426620, 91775247670667146874193716006464673468,
  100867287558903681557877619600668181759, 113259571317128008185858940819288769920, 91588321973042560667531459355067176222, 91609092745060510839400687961592775749,
  91640246130520675600280478607011169507, 112574188131782067572364373937793090789, 90601781766918366815964370569028849028, 91339088871573098711737596872144125951,
  91515629422490185069470988980210320563, 106568405582251548472928224683618288833, 340278554720680288685889155224630216856, 91193701865783851165571716315754287862,
  93348624937601837735753403074065286297, 105623356901119711015587352556506268870, 91037930741561883559363010099191892852, 91204086065392349261825783135263998961,
  96567942003655491329856417595533116555, 105169972811414687648280104928483756106, 340278551868401155181973305966097483672, 90882159617378602151468617853226733114,
  90871774389828978808918203158551806945, 90861389637649547465011507611412939727, 90788696530877600752829090122695132247, 90799081045378621699225291776852051015,
  90773119246045569684255639082890773577, 98146301030481168648313041670014583875, 340278546956168035273492793895129531458, 96744366538379349922291069991546931616,
  340278545213141206257183474659739322244, 90518692737613319191206441196828655158, 96189350080505861190500037799378240533, 157238325708685880088646516521253226560,
  90383691037570623594561918415919541602, 90482422410883477927725741036537856873, 95291075591994036826876334563114435591, 340278539825582633293609471732552320410,
  90331766881644980337776677395806715980, 134026093137410662712720572885617689587, 90196765339942418709374380854318163078, 90274651140613305469812486260335264567,
  94003379796750518409993589155316712413, 160509472729441927916518760513114621558, 89251765093269097056858506447336666488, 90030609463596634463181280530967756799,
  90108535996699447749095554705333895967, 133215917555271680872293039374111032261, 89095993176792100952976681249536230826, 89989070534513235610000662065550786559,
  133122337369574282025060644702140318619, 89635989673217922378677947718555288553, 89750221471769587794300722587602207459, 142969893941221817684413627566367785857,
  89532141517632078837308086392303019802, 89677527889612950772219983739960115923, 104606038092293882203601683911412106101, 88753295087339685801322867900228453670,
  89438678431132279630948192352506937343, 104533026164414896915329409831223116469, 88545602579143977919669271832715610666, 89490602748338505312890766224052125695,
  136673737218974978841001275414135391041, 340278524771987549025996250216320230312, 94511689925037492143694097635497508898, 88441752046686661992034350468462625602,
  89298600427266434391230817100828966911, 103879102268969124651137125034199696161, 89127136024299720232495600054330869620, 91147018185360422403033219067830813315,
  163718312187810930238423470452411679524, 89085596936420302806496417462648730790, 131658231825294055305092764678043288323, 340278520968955957982814323033706353540,
  88940210485135093838668500246298391298, 97897147815283350739844800586677175001, 340278520018193828852520803110439043832, 88836363914123411556656942405133692108
]

def chChunk22 : List ℕ :=
[
  148200844139620763379467383671435381167, 97881482425419950774403145472840199354, 108811977287035831555247650504533166481, 96666482266721753906757648449134219486,
  97839943575171846655835068842310172671, 143994989878063134856996618365368224147, 96510712093298183629941344578804535430, 97808788447976022436604658107238383615,
  100919050335141795829631601106266704253, 340278644566905999161252950634989701514, 143748738471723580641137273720671857712, 97507630713255726557327244084002311180,
  96178402242099417839600825632307497067, 97466092021471181708824502843872444415, 97492093050746182685979529793877264719, 99621464323614457741762334509305645389,
  96074553294205352104846353561836865888, 97268781888597937644075609390270447615, 97227242562978417531755947395055962407, 97144165337864415529129054242973239585,
  97175318643638272779703984828041873437, 128739774792400283740778690865854892307, 340278636485510110538670279681377329186, 97092240943144358616693289803650203388,
  122540084865925757529033478649152227591, 96957239006406074695611066729910917942, 120774670974334561816321041110247884807, 165307155028229618678848034795969005828,
  95679933028458885393389534348837022696, 102227771541833035699317893898850992127, 156612573578970917106579574416433432826, 96936469581719092671300628798705005746,
  119871548681859309301971082658277312737, 95524162379642161089056514091766142232, 112892666574537149903019891887735242751, 154309870281787571103266644846649823300,
  96817169877071244221109380825659241032, 146954727912420230703839011141931714767, 96708005271095599431436077538689969002, 112165709367259332421448138676765935807,
  95295697039497495206250000073217036312, 100119402858941182483055182540774899711, 340278627770271996508450127695079098558, 96598965058458616767974484787802304478,
  147269115741553897404282413156468607147, 96365308132384758294791437291006618384, 96438001556068173534402397339228522377, 104512719835931760866334646290156570763,
  96230306987934166375314988414830923394, 96313385402125864493611055657770764163, 103816945876699725885935272797340256359, 340278623650322919483574008304308997316,
  96282230748799946493179143771044997928, 101864640831087364168747762362147358819, 94859536814259052392335551227043138470, 96012227033825680199805262771694927871,
  96001841964698532977292112406717089617, 95949918203800127304767043056115206199, 95970687312557525169341952454756878155, 98214445205898003226795125354652715051,
  163780619751573754725662656931226798130, 95794146921178645345408540513927852226, 96656467916209710249783132210821285893, 168952147422659935343543341706570188840,
  95752607753999726919281249317939605446, 140599239574601791365911726190765885437, 95576066808564259623227829865524779500, 95627990492455458324762680021590427415,
  124980709524655373573981464963533981679, 340278615093536294557236683369572223532, 95622866018151204887948279641430065294, 148824212906846236397014826439040911334,
  95451449782442419478994600280753334630, 139976191045084350783030503090912446181, 95420295684379776023084333446029140222, 139944928403545658856370921572094920645,
  95337217666969641878157548108878600564, 118646115755319263327408312070383683511, 169323391396962233461745180758284912572, 95285294064550587713568059067548723552,
  125686867925488422422380349996187207595, 95139907692546688819774242416690485530, 110711848495703975612157596584594327241, 340278610181300756760222890899934103464,
  95129523181651999694893752190151065352, 139384144660072383176519233193822078849, 94984136568370661206938482550881540444, 139197566615570515556108393934544783211,
  93862598386977987645324950523247089826, 100430994785507967686794768305979850751, 160070596659145983589929507093646362494, 94869903660601751113722691213919021210,
  102736468639956845198451247510724757131, 340278604635244754847524139172206692194, 94854417171563501392961962796899793064, 153185561110377119554875671128654038869,
  94724517922440143742447059823030855792, 138605504538682683836327718284898289471, 94516823354303738471717067138495696261, 94750515140377528650914936271939782265,
  154556308508330172189449613635746481975, 94631055707911952960936390197702455952, 149353556658627716743720753834323167013, 94392205377448783767116699558471298786,
  138356188721722842599803340028485519101, 93364128381017144170902564832656640476, 94480522837849180958003775128220794879, 340278598930700995023318170569167161107,
  94438937872079836128819251270193672536, 139851468487541470016838756030747330311, 94184510017034389650217240707325913020, 103546886542142679341655907922771789529,
  340278597346079715560810583219920652008, 94101432712651137374450050699675988072, 137670823168848036898779045535569233599, 93935276440169355595273391537233356660,
  93956045553915963793003870771300222473, 127992214925271680530091642052900243117, 147933729738953104419711133705833303560, 93810660206332776982822923185475577686,
  120743548092287588252414485737347433975, 146801809023778004776177897292115367988, 92959121778492928254915319157206574904, 93815854647700063264948145521053990911,
  143839242680823605986735310582009251465, 93727581317409262640751331931769562858, 136704883823810950751005070977956136563, 93665272725126195989019718460348851920
]

def chChunk23 : List ℕ :=
[
  129467022136188745396757923157114178859, 154476023782716252750391746209187913732, 102481927244255841284900866650740257022, 150070061298796619910883666839676996887,
  340278725222292503221619048584372445128, 102398849146525831484053630820977373504, 102388464474042454061491199343570406503, 110836482158216733181749824195137588483,
  149667956891664644448132946753820708128, 101464233018199381879226797824831411660, 102211923607367236233845772369620303871, 102149615252761432384545727042272840779,
  102118460679321344389138872524519459891, 102066537235364603138624485973827734573, 102139230105780691450382593581933219011, 145752965060256847834008391969979976907,
  101931535140159135993931548573627994456, 102014613870625155177005550758690507797, 101957532444814679584986030228040797369, 103858448327522817814313745303382609069,
  138379903521113213421011000600163732658, 101723840255108881204000273601551296508, 101765379976900742162368542205154512005, 101854029167137086087510904935035260035,
  100944993507894166778186073678229621910, 101505761093234863744498521126408093695, 101588838476810019304362830412208098281, 106527028045505744225902578210913340517,
  130339049802059667689675250255312604272, 101349989652143767872141371722166065752, 101448900708744273284995763851023567839, 117908600753631155788188637454764559429,
  101308450009607963840044814767758923114, 101396766831722027943495775996000291801, 111262456812561005960482732078473235515, 164154465126793053117745371338673245970,
  101183833458867187965717828463500091066, 101230651366377790427253274553255676859, 105810254184923378339961346421899742243, 104948608787641065855198110779755547678,
  161194855917406440077531056321689242652, 100384216256560480464539974383646957030, 101074793403060549341675106113211006975, 149478269276714714738947602686439672831,
  340278704464165748535569105018540546972, 100809982063645866707210149600792311678, 116963486581407472800889435151188184019, 100726904204672691958707336082963189918,
  100856956682732005575763105407718869849, 149291313789348179190314247279088061385, 100529593596438946209641621342597443634, 100700999846461466888043369410464795459,
  154777177000119573703636377595804732349, 100477669994011372636399322380982317082, 103665912201532994770468973340257241995, 99885746725997626479841526948852747186,
  100446515579019182404239243274510073855, 102985696197664871710558625249814465411, 340278697333471541534798892261320772506, 100301129840845440929753050864256577700,
  108272037835871770470429377989283236723, 340278696699631734089483946411503144924, 100145358082832023999667724693434691496, 104854861744009734599486155157165525843,
  105592756290999209516002205508893494114, 340278694322755426110618359072116199012, 134329911971093363889777910701041544334, 99937663039318190035946703503911969102,
  99979201731095501161142908785784736469, 102264182587726632347597580153356110635, 101739757436904358309458414830366182196, 127071080962810899353469307741197388590,
  340278686875257374073676560605389020468, 99075738908539200439093713201545371460, 340278686241410312999657814764681494527, 122927628069642077913149139904931060954,
  340278685449109344748746768795595593642, 340278684022987912271471726215455726546, 99532657387539178159532373925042084036, 99522272952277257055680815039585798865,
  102258707919620025506784570137809472221, 340278681012257289442310727063542778596, 99428810182694925605303277538688005820, 147920419544440681803728263105266404041,
  99262655098635576764094077508856075495, 108863368080807942105682730635973184155, 340278678318458660073617848598536080072, 99200345793299076206429773165272398586,
  107462025743598455805205764253423323807, 159572145709555722251174138012238039720, 340278675783126027029336578558453511454, 99117267539730295810003232104458516846,
  147110464450918298221189244417300712069, 98224189547040055435293657230187458214, 98992650195805881344811794044491202559, 146830018145916041432293760645534272115,
  340278672930878325965668118007363030392, 98888802752635181730579145778400490188, 101584330959439241847886160635733690969, 169668684389925972074409298045394045538,
  98753801132821649651561503791452156314, 131523110843611715620986055515590838847, 168360225581538927405386965967109507735, 98712262207238181012198779364609912456,
  115073561507258302542008980511552391733, 97601107110299602166549520783615937084, 98587645256454102746274451121328816127, 143205773074928216858794956512542411305,
  98452643319713413702991405934589660866, 142478850086892181857811127559694272867, 340278661997275840347591509639867943552, 98437067308676233162456183740406462752,
  160654857043374110069933371517051554317, 98375007729712474621634611925215508318, 340278660095775761046126501522587732481, 98172256120182510245637150291743503928,
  98302214793874458474488989778874157367, 126341183841260399713824877076580747759, 155524867747095760527706402433757502482, 98099561587274625659913933819330325810,
  123796955529633844141412563833358731721, 98037253391139653837976560806694640568, 118053916932950723849016035423767447821, 340278655500486723782529472730747655700,
  98026868561637378852810092385742254784, 114564660326614400077839702723122383291, 151537183759682983657988295353861166570, 97964560205844406343218199137024766398
]

def chChunk24 : List ℕ :=
[
  153022180663445983036373756705153110988, 106480067368352307548742218299785897600, 107134296614078624265499184721511120895, 107144680732411091011839770619310723075,
  117773582972000767534595847451987366031, 340278797004088537245697969499877692720, 106147757517155959646939456762744171422, 107030448458481931566730297792717586431,
  132613301924782267465691194132004163707, 138431826490868820079453839569619014324, 106853907671487041644440726353041843110, 106973366710627348078543785788325187515,
  340278791458056713996967151820951998579, 106739675556019099968487117893913962142, 106781215279326954088549125227718594479, 106838595803166246361587271783999426635,
  340278790031913520412210432631024209999, 106604674253103754316312104692771480376, 106625443521158741379250014946109509679, 111542688250460114093466117779013586993,
  130705688765279534397316115745951404086, 106448902336635187137956596718856721698, 106438517901368408158162485828231712779, 106412595005274696452738335943252594703,
  115156708503697936810625449868749393933, 126198775092042289242666749525655703584, 105545438721779136241722863408333476982, 106178899255437871029014418498495971327,
  106116590900844156400689926872800120675, 106189283454524136192204647896451075913, 111303947858716429963293312696659955671, 105929665837053340979120046162944348642,
  106033512566511717984668050207304273709, 106038705259968087353984635542339538883, 105966262251365525661375775033972576191, 120857753637554583123456013582577389493,
  118116174230860473197003017757270036404, 117221293823497752958586437657636788114, 104891202186955480915679089901903566716, 104797740685069707856850723378319523839,
  105690815824416825103170890081120223231, 105659661411181315267691571056601026431, 105654611813842365426420039526325768057, 113942149127783630927943220493158666103,
  113672144939699285379025453539887501176, 171008296980972988449130613641015612210, 105535044067353610659170446418649185462, 168889839862685942999619106741721845601,
  105431197257235690923728112881891965054, 110889071444865737744111669406471507781, 340278768956912801922530234358306853326, 104455042595573771265162630103268621260,
  110109533589804255017820258828226854911, 105181962888098703372094210162778394452, 107471825869419149935995191372269178513, 155646735533306182664588795252591906638,
  159606013079574895429923286571183395352, 104309655114359937251969518075346449670, 105078115207907235698242404573785948159, 108806904468485326626967822838111096579,
  149177059014642698190767474169520410392, 104901574896266831901968541804432092122, 105000277270706099841834847380940213843, 340278762935463645891338700742028644089,
  104776957870174006124795639122456769666, 104906808320575200630083121081130766027, 138584764348088697694691209095791464167, 103956572589632270511330962479516111094,
  104787342226242947767317758795529912319, 154434485408365401685181245494461681341, 104548493797684776265678348713444926092, 104720226154182637111478183921589243523,
  154244724586027535754980255143452561091, 103800797979392912997821163032371814864, 104423876613111446907568084531843497983, 123288247822707295887123261603408072329,
  104247335192285243565094861935978371966, 121179680119275763635323652210423713285, 103655412716596644618568725282115966580, 113131513973196936916926482231423729663,
  160319897779782541954194364295490391706, 104153872422690841156024474594506208164, 109154178459513001766244079016323403353, 157111015538000260334293855630101794420,
  104081178999034065009883630881165439920, 107092814422738413594898236354966539849, 162191776914905211068310040614695292522, 103395793278344597497968075164482827112,
  104034488338116949529785125064154087423, 153372474331963767845358893637724753465, 103780021819742652896323174450848756548, 103941000854672028399963297616989474225,
  120888984384875183222271908361018625557, 103125789880222542128175585083056344753, 103852714609595904499272967941081071615, 167581381053984571308612543108551757321,
  103613865151130948159167693073026937608, 113889677265581637655759637582442614237, 166553306275980167774920177522907893264, 103458094977666274201555377521771573940,
  152406735596420558651432137427389730257, 102876554560345186314225882351449952904, 103567193822372612430517240033631469567, 157425248398627583549809606529303924191,
  103354247931285593847835835928560956996, 103317946945406374951864815059694210491, 106402865635428203928128576125621980597, 152253720727480955681708491099862224580,
  340278740117365979544095950336713716284, 102565012311995548681268122679295767124, 103001165406561545564993277096529690623, 102990781288211033126647020867190476071,
  120234788573092588349670559476920700279, 102430010692149385013024258059742106268, 103047900437823598189429189271166189567, 151316445954783594121706586438953160057,
  340278736155880481434707024241966604452, 102835008737907527981530168303633333316, 102829914454586679681846098614723759447, 134950101881684164669516985593163500891,
  102222315490174390686473207897470422368, 102731161459728723038779938434976776191, 133600083145408548645795901013462306115, 340278732352882740830991878757000962152,
  102674173432305653072702674958878931028, 150506218515304002205143711049317698871, 340278727757622718451161060977788348572, 102632543784538966157952090715637315368
]

def chChunk25 : List ℕ :=
[
  164746386971192717353616339750323640378, 340278875441137266639647067513343072232, 164621771846529852645356669329430838244, 111880127883058412672170680313265542825,
  111911282773406314744769305879498412971, 111983975484581641526221601578640430117, 114316064540481580601228690816869422137, 111101281928127741240642183350686733770,
  111776280361290615413398599207521943551, 111734742857933333746022029534517220239, 111693202185424163104586004065532990475, 111662047928889598377299051137938445317,
  146996169153561322288505392822971094013, 111371275343344157574976278160686082294, 115572269201389064126395504382328132451, 111340121086821555376827994456759948280,
  111402430233707873120443031709391213405, 111459828746157851027079937299162289087, 138273037224400647622403244150703870937, 140737206297129407318201405892870755288,
  111225888495962877655386268261100185696, 111355746073192049256862064560924742465, 137805663400878862889852578551825388475, 129612211384221684457151636586103133102,
  137289521183004252632525305425462645674, 110322424722669844912675665520338559376, 111049348342810252397377305413669945343, 137099915763894805055840510199945712507,
  110187423419743584893300605219798539127, 110987039434586565876298253531672936447, 132167232363085398876828686207151199097, 110862422328283905154897116250079781670,
  129248647455291673249838873183019160415, 110758574648051311790350052120412446952, 110774208349311721395811064625705734855, 128086082237572864856316660436448662357,
  163936388660896183185725778307960821136, 110623572869775419886000677963755322190, 125874160448573359103833685546585248565, 122514736340524000520005020153802085186,
  110498956002114740399431525158578707290, 115042354325868501069310933700408857367, 121886466043796410690757589124698297132, 109782415232639193582980015660663200174,
  110384723728178384197345960836683595775, 110400309414952840661940171521395872505, 170945989419848081237150775718715675405, 110260106385155983382737799716298062490,
  116694164390266668065437858451885871841, 168297918021971140371949572265581237390, 110177028684660923825083001318520421750, 110151162286351854973872396076496278237,
  115126083608658237814813130511646675671, 163188697913124512436177077968341587054, 109346256591997851825866677401480100374, 109875872297694672295619856030610030591,
  109990103067058785225829657493721010727, 161908677869789507501912148270137954995, 109138562023865082648698379815502894292, 109699329926125683190092356778711384063,
  109740869568657956647300007105136644633, 109735676406585807426140590893114413705, 159561747805507388052795225700804022915, 109045097828154083096689485844428515034,
  108951636009314556078528626581942894591, 109481250447346269321013983431930216447, 109491635916735641934957278614861075035, 161319471043933497398365157799048335961,
  109429327401112856159191177195513870136, 161257163481626243468387983786074788429, 109335863758449151637877161946392197426, 147152150192011256323548946938738201151,
  109294324432811458712651702501895464636, 120058364567177349237428621396761334287, 108982782976759162608218951147275310258, 109268383944615422174717952012641587649,
  169855607079313977917740103975143952937, 109174914836627717263426230671034448130, 169824453298141008102746728059297157655, 109013936520495513394584637889726151802,
  140246389189855510620733399223076082175, 108930858423577925447731115953285130116, 160537884403104730805235094730838725101, 108785472526938219765120610408915822904,
  108837395737428509257555601197746835863, 114170284873781765788497909423145046485, 134701009488788180046445615400971358682, 108702393485597119607614600820797559252,
  108687186590534411325741060298858648005, 128054479548629457499946335607732523459, 159478640156787446484458930078922658238, 159450244174650603740000790341179827402,
  340278820455958310306898331145689522016, 108546622751517131478906889520405839672, 112352735680270388191192726084088189339, 340278819346735020371009575349478183340,
  108583004087616287734784744790632333460, 170008785515775306045260394364184777130, 108318158045201353988720615895489214392, 108375403969654327878789486051990786405,
  167890290843344064500833334877530575239, 108224694958691883449592433811850690054, 115229875829736794754239737819869565279, 340278817128266679613122012085837517954,
  108006617222990073923859542224626547960, 108250707071085014522504338321243590895, 111179175265453785919302009069116412249, 107881999087644944101544691582464381284,
  108084542003801929976952774950427513059, 340278814117552982114365995535535395147, 107383536529276449911024665904163355428, 107809306614704350085544523641108496383,
  107871613780958005879563443434849521945, 108028150103243042786997905595829670177, 107752957894197636519074694100696387860, 157858620201698845307304646108846051593,
  340278807620775955065757899757191718198, 107487378346524666212580173575698544304, 107591225392883767383490475102186721399, 125468711746690205503276484673054396641,
  340278803817804811088334322705499902188, 107414684288978503012109731892337735272, 107409595705932586970461139245513789511, 107503223116629580895899210335782260939,
  146217453248479549462528717168082112716, 106615068195892666967647565203564550342, 107310836690097048632575008645987893247, 133859568054761121878063992832831344825
]

def chChunk26 : List ℕ :=
[
  122290878389626424000560318181695117347, 123911047566667050295026833971272833054, 340278946747619937161983027001408903424, 116823271978691930019458477689502721582,
  117062118981132218971388698336895653709, 340278944846107768491638593391767279627, 116916732529847006480610403076595146904, 116942742740234574031662290226050979801,
  123758395570912540868375389080828598253, 116605190281502204735403887843121191492, 116574036658797649520892397739348809491, 116781730672849506270189623726632032167,
  120767632580367465270576463354997331919, 116397495079529628039138456584469240095, 116563651272812253146808116103809554181, 145283050603693056808059297368675145637,
  340278939141571262259244926559560816938, 340278938190828476311010536906438113240, 116272877894958716237627316583344272978, 116252108630565651187161767111394023283,
  135282312059473339663379355765607978865, 115234415512525963751011425952637867888, 340278932644803907023028039633751572479, 116054798099259398626361870750927847486,
  116034028992597288615499642225500837531, 116028897862752736778907209742212618057, 127442156972315857837334990251177891653, 158629861272651101913633820265415072230,
  151669405399141486798512021225193173622, 340278928207983283972366874452410526922, 115857487807914123975454123024267768276, 115847103452395361347231299688619529841,
  115852341231611079618744919186627974949, 144140363415072072987268506899485251361, 115587484568279826092375800969709381272, 115722486267367516739554038939033491037,
  115665642127108630614062159809614534409, 115390174910757433666829909250824165117, 115535561205049147344029030609028339275, 115504406632286103714451012358765237987,
  340278923454150877877513895889432434399, 115307096101069307945634687613566871812, 115296712299644764703459356116562171575, 115286328181289411339674153028179416747,
  126683597071527833807482596059840468659, 340278920760354666065311778630779689480, 115078631553213520760392328406203785016, 115068246801034088992615569715376379413,
  114985168783631207517652718316858332807, 114964399120819631267953198486349895179, 114933245261615355185489942450456581755, 114891706014027133369834976160537073139,
  114881321817415797146186958299143165545, 170631866367858234139542340120180381283, 114590549310154276541442607531940408762, 114746319325120323804313844021997819353,
  114824247593769044941250937574530831917, 170354067578968863296044213230683903585, 340278912678944270369789177250258640214, 114486700679192204341121168114035359772,
  114668481063682835577905223908724790697, 170198298673174132398229765067131278903, 114538624598514300835752578735363751916, 114512693935732393611238189192943588889,
  169572618793958123850721796535441905165, 169544069268950386789098210484103837226, 113520929818927042333008120621871038342, 340278906499082310934722729273384566783,
  113458620830500773888079817340882288494, 114144003698912303320126917021844045823, 114191527061211420286381436854531741147, 154577256909867989344199375033156326883,
  113988232733190182550260594738582416196, 118147333274208433294988660966436984253, 168827532302407297180126462128199259606, 113894770755901583929359288615547202262,
  113915539549826809214824402972787561771, 132519834725097936980548617557508838829, 340278900794555476367144045333936101802, 113822076778143364062601457558237511528,
  168451066034600471095166177236630459805, 113593612150506887098077193020990381572, 113738998522510763965793188775695701255, 116652024030909825881670654238277850503,
  340278897942266671825612916173338269076, 112877072807181787550765076591709290272, 113531303954369497332442274939459928063, 116496536870562779404487683575764309335,
  167861765086611014146539457183443146102, 113313224950988073266317940424912567868, 113567683230603074277406466329441948881, 340278893980800516566233564058240243039,
  113250916120998786852198842857343450636, 119767690226293175765709185396570805541, 163199082507581455982619619316102944072, 112472068739973279366764493818488451850,
  113136683530148611863301317161711108095, 113173212710950854161514398133408322841, 123049200446831598490831294996449547555, 141492406065527783007798971974120985878,
  340278887008673857282047327835609983462, 113043219889878637539981544601979878858, 131865714174523111262231824967439308035, 167020612995376045757213773682239231248,
  112150143324024411297500213771257146240, 112928987779270575297665400547394650111, 139779175170117802217049882010472895729, 112087834018674578907114720101165589820,
  117150496415277347472807119642259161087, 139623404362820575051587297166026167526, 166740228964976478774951975863820509842, 340278883047193194912833459619411033396,
  112731677719910855556893364928221445398, 112705866058595348377206108277563675851, 131429949977622214015548349206028047561, 340278880353411490542512318381193583689,
  111755523375167591292330659112024177858, 112555136616005726014708938630231818239, 112544751785526641938507685291859334161, 125282264753060291034410672604756268199,
  111651673159622925606225308659256809292, 112482443589157086835871096799223152639, 170133404760244606411577373249852888217, 112253979912118361744338785308682255464,
  112446130312941454092407600719958332405, 165055283765165410000901463178074477697, 112295519554655374942166211791583214630, 118188874031185303793609295104569594997
]

def chChunk27 : List ℕ :=
[
  340279036276766163216157133466511563733, 122597192128477644216239144836591157040, 122607576645310694381862795329293736881, 122602474193157141552726086820045216821,
  166781767342115154544260789369335536695, 340279031047654243671633087437856726940, 340279029938455132694866363362510142752, 121496420440705973375599146464161856488,
  122285649404754195609454614695317798911, 124949346268998422353343607088314407927, 161797162357827422589438448330975435782, 122119493686863516284797040468664678500,
  122202571315132618373662876093195967293, 121963722879585631065384606462072019945, 121974106997950650911759450718336932651, 151980850470340625689528466653390003131,
  156137558781973684778248394518468255230, 121870259951556664477011954963175338492, 121942952505314060256138294238891301803, 142042777645445361256401949502514748333,
  340279020430935393374427488825225012452, 120946028575385489043477251645712659608, 121714488035072414984648622611050987519, 121704103522369193991976733533563476731,
  121698914716472555544985918452077124493, 121792679186846951128537674007653473163, 150267371634152058249263199685563734922, 121558716752440061899805693105220248738,
  121548332396938298740018506638493965167, 121506792991555051200708126432607951725, 121475639135868723037681845146942135137, 121486023412656208129439156813006461789,
  141461133640834696137085503855698598751, 340279011874199544217974582657590782516, 142294895356933657825873382580960259100, 120291792357484155254828523812681443780,
  121257559256254147341560870777447841791, 121273196760814532463753526514117991223, 140155669051181040145979373921236245307, 340279007278895999881435103478603734262,
  120032172443887312155340360835369298258, 121008325362505478057471355732316651519, 121055157369374556867885041684529502983, 137528366840694716487013344377729014539,
  120842169010774991066245423555197428722, 120894092535220830674366616066121620191, 128023314876029657094666741136371440363, 133426452322423188108754789389614735370,
  340279001574378836683520703313328889132, 119720629720144520440787248169984484140, 119699860057334152379087541014173384703, 340279000148245314689789467776731512831,
  131084726439194965964523864537616376537, 340278999197490439372671993365892194870, 119564856536009670553755240383971090920, 120354085816965707307244789076196392959,
  120395624905647885679316225761945148011, 126479159125647975940437334988627204749, 126032621595806727025004213265934801554, 120011389312088632104910403583804332680,
  120198314217415868573456139229251721691, 120125621110651177149847279866381163079, 120084082260399416222697185618782149187, 120052928400986758300599980110947375701,
  340278993809818225611140888122822711877, 119128694567741981203937577089175936380, 119097540469675704218789070807748575231, 119741385438597601317491624560223911935,
  119658307738143654159090503091956963851, 119679076846436770349078463257066953211, 119585614155947220168253832677316057603, 119492151861748389175915663268543683051,
  119450612060763450461303982114385385953, 119455850871366975774053702640451017175, 148553979747123094797059287064541223385, 119393610811362959034818663102163016148,
  119331189313495399160327815060485396935, 121927640082586510976663946413520148933, 340278981608528871436837361699665304002, 119159839316742425824172366659410094308,
  119149455515315454879837948011486337283, 119180609219586273642260302419585882529, 130305881910097997979655386124676454813, 118225221762281258748384499982266358180,
  118983298212838544278513647894453092351, 118962530372347262214361504892139297137, 121117415334282178994402397250420169071, 118069450955017880989356661113999677840,
  118007142917344070268164965052605595647, 117975987234700035666531428047696625663, 117955217571894503308108212004559716351, 117913678721654831731521706402895036415,
  117861755119224840288081668322799583231, 118505600088124976574456643588336320511, 118515984840303207035306416948272650409, 118453676327248331804545929837587683619,
  118432907219048408087901834543552223505, 118329059459597323596926452356908669193, 117570982692132224154330191673484597371, 118256365718997660558806924040214478847,
  118313585062693247210805498589118945523, 118214826790339386236514178592825235701, 118209634182578980526947730319201622253, 120702386893951504714969433738523269353,
  340278966237965525528325406291818404068, 117207514939864605495959106929678380754, 117799437732468272351183791788457394175, 117944823629093475609792233339887769643,
  147100236412807144316368862402503071923, 157121447034789586617674020030499675082, 117051744449492116428256174171742693198, 117695589101519501544732890427168194559,
  117685204903933693734721887256762472583, 117680458193263233613169538895190251653, 146373085880171273455715860784120551555, 146321189418254493826179008102471129218,
  165639462032072070377414326003974694636, 117487894057977858561864197756411080228, 117477509305803322135623917624241379281, 117352892596621870472277965941703137221,
  117384046853134800858033074656115644341, 117404815805649331646434798590363654213, 128968252008882227016509699469405542475, 129871979184715881162605294620567361612,
  340278950075275299195717058381075603346, 117228275095121383558398671231821114970, 117186736324867897124028672535846410109, 117160859616106705763741002777723623461
]

def chChunk28 : List ℕ :=
[
  127986882786112845843012252369584547498, 128267267133391212683352927293300236211, 128246497470582096934537343319593279613, 127052267925445472709981639799786266743,
  128111495692295280867228770709768044543, 131294488470528854158039502572588195931, 127799952968579086479951655652027162736, 128049186862316896756178219096996798327,
  159408705804173211765346177357642686543, 127883031144446747366114342018350610382, 128002488120250430362526571918673534989, 126761491219981305275246531265165221963,
  127841492611107636385323986681805078527, 159094508709371604268296290445038149675, 127613028538613570712248594605690288018, 127748028970108731002142303283146874695,
  158159783561885832291512303324671991829, 164133695945381875803867188491405910048, 340279105523319026090124719790790048514, 127488410403285365796280646269695326878,
  127535251761775970825733868633129443111, 132208527623415206703012322730271924203, 157435632997818754947373762371299663850, 340279101244954728363144931311698733448,
  340279098392738460108669742107330377288, 156075251220788333452044158691506812434, 340279095698968844959652952428713501640, 130713241561400776409744839649033876828,
  148221653214652864406699631847220535226, 125774946893912870507908743916267397676, 127104174731239043537537870516861337599, 127124944161211584491071961764102758291,
  127130446874190451347496535058310717339, 147349267523827246286768057742775508893, 147715653278460216798440585077854003106, 126854940679019541801889905416374873804,
  126969172556871949847010089336069250923, 126964141889809848095882386918209052525, 340279086983733148817968627443470655347, 125307631936792522407123972376465140986,
  126574553637944963482728071034495500287, 126657630070767704095613409421172891193, 137431827567322619908638219861975064385, 340279084765284151131448189430192627530,
  126501860055802843679018669132346451760, 134347567468572927562186085896862916387, 340279084289900668972918024644961788134, 125120704179212748747645008382686946848,
  126211086044126415946811316707951181823, 126179932104521299785700853458214542875, 126169547035430419268143612322524388883, 126148777689532701263476767071747923469,
  126247501765061482885541503612504596197, 169429838740710209705820766008256978677, 125982621496253703578728080834069684936, 125993005931539851809325298767354748609,
  126133265061405103952190109095527538371, 128428260113163886156830395994801004229, 160966394861252500936758808679544610526, 124715698210508997316289139171650074124,
  125764541700559221726988270198344450047, 125743771879293747396191540710198959559, 125702232870586860385123595034361290177, 125681463366237653092124791178824474041,
  125650309109716260891224581028149288575, 125629540001524876623234453519105482369, 125598385591299432759353123369939852921, 125593498164360167234573169083372363383,
  145192197004910053692648408767213297265, 124186075849561899310070825685319638648, 125276459140596999170984402488600363007, 125234919339612123554594151718010707303,
  340279068127091966360442091494512221541, 125079148532343910276762607395411879667, 125255689319324271394998397411582631439, 132798184403536643930731956146796453423,
  124923376774347418012945150745213297062, 124902609329938907260271536529418968391, 125037608969020569908847471174771236341, 125006454871957239380439612770646973957,
  124912992894614239300568410025208798719, 124757220897970203014487246313252412897, 124684527315815971288765353795641630169, 124642988782492582967553008069803990475,
  124783495419909279108480608433745911231, 340279061313307991233037345841146846670, 124487217024492457615817833960756377274, 124476833381507366202900498389388582305,
  138055000644184300561986614045760642463, 123438370048342635382756559078834986416, 124352215404652382757730303613490364415, 154421336678321577836332929984737402251,
  340279057193371003982871273342768801116, 340279056559543285980223575594914444302, 124113366579995758792046640296968614294, 124196444043734857023838616448424697177,
  124191288037040912568994380870766910825, 340279055608740052855545596455652515171, 123157979679622366638675387295119600086, 123002209347744889074290867319817830399,
  123853748250964583700358100452561584127, 123884901556733542983189004301440605481, 123791439343284448404422230952338873639, 123697976017588236461605521095845698833,
  123666821364900662187322142154819722509, 128127575810315614284462156497553415431, 127805549616193560731807007087060540676, 154164485976095551521717991259277974782,
  122680281713369959795777629959908122542, 340279046259700817338289708701479534591, 122586818943792482458866813454580744204, 123344894126679824394132482408917303295,
  153850105112632879564587504633455926469, 122534891855284654300507196962600152122, 123292970682712246125306786831639314431, 340279043882771315959269000134329195707,
  123085276431495710542520260008869264600, 130027565188393969466593471628272557203, 340279041822817329554702648334596594864, 122347967108418578139778905051172992834,
  123012582929336126839568364561028546559, 135754984586012923272457411436744498303, 340279041030497018121740373259639872656, 122784117826110684933174807597778236140,
  122223348814626794843690021388071951357, 122212964062458235770536925700149936127, 122721808996131070165557652586501832703, 122649116364741398586888088915533585387
]

def chChunk29 : List ℕ :=
[
  134004936676895896786950881019322393777, 138834182252719732563282443348547560646, 340279209155203910053101332627953247428, 133708876798164950472174551457950365104,
  146658808466669079439110892289754358857, 133272721485154791752783095864499529518, 133791954736970761159692917636052615167, 133220797407353407279996978276930118817,
  133521951417442141867762935018116153343, 133631024757162507270311683418868638831, 139965928942319029772573231937955128433, 166158691721733725809270059313497072748,
  133345410630443656584207655428398806252, 133324641284547194305961629559199589397, 133283101958938539692832140489717802059, 141274247517953710654234536076688319551,
  340279202975262160702273154716102911048, 133085792776803217648921891570800951458, 133158484854176065741474628805716829173, 133142924608449072831788188634247554075,
  165327924224302870140047126405572682793, 132961174958394916363143208855408442434, 132909251831356870703469336081811334121, 132919635949702557826488387902264402935,
  132914479865213636448649621185535239163, 158897143156538190290753107444580443129, 132680787125029041586357831022821667998, 132831567593057808573924875676496389069,
  154255109496657356520092764210542109665, 340279192517016560579539965737501878212, 132473091606141397055181393071608460206, 132545786297489937635535718139116872615,
  132540592182472942765147706421576295349, 132421168402421231954677084249552675761, 132452322024274702285535957170534441885, 132384986326991473071862756200359748505,
  140703017893125770091551293232341410711, 132333022046836325336589925616966656916, 132426441511302628246522545225263965069, 340279186337123168999377958070435013510,
  340279184910989647190119229962181175668, 139304132369070018250265071280435259632, 132104519627959959478810980121909093220, 135687188773172812570577470975171584861,
  135199095279818460496131068202713572188, 131569621494486558150429584061182862162, 131476159517202795361934210687480692735, 131413851162596991327844122566102155263,
  340279179681851130927074696731612872703, 131931070829873190547794995520219538304, 131673465696214757768517800459717272348, 131559233573125123074947517441989108489,
  131616682317494665741568647305294602995, 163975250365917103722233046547830760195, 132603376901017172263996729755921442524, 131512936248797247852770703360549937912,
  131450538683302213569365189664774120166, 130790769676598194210926083049123832543, 131278845105913279647462528735398658047, 131258075601561654595790349724159009375,
  131247690690937992425257863916784149177, 131273689652610615924100593823310242487, 131206151763099913112847032072778506939, 131201029985159630039793023234477875889,
  135531821988448207181325789558695486121, 164081772977708070065758898822616933040, 130936148917948854354609858083467983516, 130988072044994163717310845970626339361,
  152946772182921040454924777126428631689, 340279164152933011123960460016651498186, 130884224206319751934637596379086354922, 143387699157235124026937254655577645685,
  340279162251430513860174632285942014580, 130188452465819601714435333957061474006, 130624606511135638027530343457162592255, 130666144410633761655033181398059934177,
  130671338059289020899072843231343764031, 151710854563098827595989925398905971273, 151420072628689574815488887824580436546, 151277568924423365413617611940000723418,
  144792390148084351338334940609444473000, 144480852336560172311744811194286892648, 130292293649213503165688111479691830938, 130281909213956387364252338047120531857,
  130250754482052718903756352765181256075, 129565370504431198109221184060761530759, 129513446268178324587296597709111754751, 130126137614405337785650129232547217407,
  130094984150167999738387052809311707483, 130146907200419439363975622393100591579, 130089888322895159619118851703744848355, 340279147990158158914056672587560739293,
  134547988446074241853010804210743010939, 134511642368049990839086243445970986140, 340279144187191850898165971136041542084, 129840615290477728972715222964497179912,
  129778301231465984797709072065886642605, 129710747607267863327828530928262144411, 129606899847158384233564114501070315917, 129596515094977735847249717226666680553,
  128734592548795847013791545570654904693, 128672283718818649837813039537718624255, 340279136898118691154355014196078772223, 340279136581201205357122339427864176388,
  129295357757250564279336433292243788878, 161433701579378984893396879763050553517, 340279132302829653964542146923404812626, 340279131352089285831049276174593585684,
  129155222597771627062515856866087822604, 129108431901167358318328279545225240873, 129087662396815643549704987929085305119, 129056508537168884704727957249658806553,
  128999395657511813333207109336417788177, 161482926957585471331417068673339449611, 128859198165866436131255585072334532902, 128869582601123576210581011367413637355,
  142105072057171188150696309871691915503, 132416082433725177551143430008974696690, 136539085629199299795596580913576108268, 170364452175838861701656404549030732002,
  128630732984163588185814593731843358612, 160080956374968567197530395384512864449, 128474962176905046185183344372486926532, 128687921063261657227137423194107895765,
  159720243615813449884253933153176477902, 128360730061434686325545730775045796516, 128495731522794339138456512493929848773, 141990827104139311021445199352399487129
]

def chChunk30 : List ℕ :=
[
  139846265650961069754699651824776735037, 139856650086215779824245473330447083805, 142736240594341105273219766337544087857, 139809956619158083231747633688247232820,
  140238745805364092297780916526489495853, 139685304891142165409596170613701699874, 340279298050532089787885238127562418453, 139430876990059174989323111283567061256,
  139399722733531036537185158970344040675, 139378951486144107627159606951388604551, 139295873627191514096504404077635004629, 138787025841270978822154143940195870827,
  138755871584745959030623299875963338751, 139046641476467255829768414756169908223, 138703947190039178055698383358077659229, 138693562437848858225966923248607363071,
  138641638043129988140421201297049190399, 138890868926181885089755897045279244287, 138859714035804968336458132915692202059, 138818175185570132444588204490005375045,
  138548174481253960293560654826204784703, 138537788461405786311741050423305633791, 161963315861290051013608498297054101503, 138719697716342963222445195563430210090,
  138517018006303628877603577377682057289, 138454709176319670916348702645688035375, 138423554444416004540788950780056922115, 138413169692249863338078189843243821029,
  138382015277251593371782191640368605151, 137914706183126493959275431449312847821, 138319706922659127847526662353239212031, 152043165323224953929575703473810925573,
  157653709468548981991359571364775488106, 340279275232521467427845084462882779658, 137603166470087728263127402809746026909, 138080857939548600615533267836768157695,
  138018549109559314552660189021525338075, 138028935446323774112538317124553107321, 138091243088994391244119383706402645971, 142208830885173097659445539389452543953,
  142767394375020826712879485592623867874, 137842008481031661517533958018529389386, 142520612204147208907729337051486578609, 162897929295538592358105720287363164088,
  137198161452148523850599180106475862180, 137696621633647963672633998633052864511, 137644698189686386460573785534565934897, 137660513524972861946973523472315541387,
  151246415144947752500421061506964088719, 151017954083164966456064433367032227720, 145999305676368713159329584318785941510, 144267968167043093802001629294720280434,
  136855463204215604895766320894427490156, 137229308102670808842885180099854794751, 137177384341789328129653120838339094251, 137187769965502746475045618688381380397,
  137218923350476873729839169119586445099, 137224150911612815794594779270998222633, 137063152471640961851907950150311700271, 340279258118936128243192378749648594715,
  136917765537381924489691777814004924368, 137000843635826463887593858234961979121, 136943844207636317569729892510852802309, 136902250689942750504329264924457789183,
  136840332613250984921681506988192130809, 170050332130372587571517230983493412577, 136699685583239628901321194178512846610, 136678916002300171683729561983553332873,
  136658146655239412068832795528133568125, 136652955312890758214943927653246658251, 168066833373311450196663787990332696265, 340279250671401807915144862957064976296,
  135983144655284738377750890665529343348, 136450451531014033577936855408318808063, 136429681868204904436809133315271386695, 136434949196713248321563013736071784097,
  340279248136035324505183793067370702495, 136263525833393082173798396318471977414, 140215201339300231473767980632995096183, 135796217056154036154990257845480220320,
  136159678628558497022658366097848598527, 156062085805323267385101502809854928485, 135619677219920098000938305067778732114, 135993522435290369765124639196124872703,
  136003907821283053212396717736447796803, 143444596544115045446884210347423393353, 340279243065331372347653699258793027164, 135744288383061196493187381984866563510,
  135972752693702815116792767280894404121, 148844744568249303932756091871690188315, 135640440702837074925206588281855174400, 135785828025595793371030684229666039237,
  135915828053769453706690776070712026645, 148162190810530755510417642248229578254, 340279236251641695094411485629389236686, 135360052869476035040029981650350141223,
  135328898612948597359966710761229608353, 135297743881052184557424761360323929491, 135245822021659927218894015798178702787, 135339282889742158633135558118120318349,
  135344511236991081047077191662026843581, 140363360928938907608789658467167200717, 135121203252507606450761454795678706068, 135048509828830264988822446434766775647,
  134685047622613812299813465411704284503, 134934277713355069517895488778515972095, 134944664050102603212796021548641117517, 135032932701267736084653738111258027393,
  138099519498557275254267070003443361169, 134550045052012773240663738917256390034, 137216829032587011522939870837731885055, 136692407049858068638937788917765072236,
  134721390500045638706293540617946096998, 134672603571861423659313858213801452885, 340279222624160789712261837145323955534, 134570811197390602740453198813543753028,
  137006510396429603963699125929482478879, 163853311916769125938902978751244231986, 139436503741660652270691505632446866736, 142824509639678895194915153122200872228,
  167975995622414346488130622911713797918, 340279216444291577017437699769743993530, 133771190381870584552778654002842070836, 134140185217890670676515106668566216703,
  134051573778408106392138045162294306025, 134020419521875148101470418359580189909, 133989265265345261653012175206060745935, 133875034259076491320954971603661972669
]

def chChunk31 : List ℕ :=
[
  146134599489629902433419568326046739951, 146092775850957265723374644496682544622, 145931730664411068536949558230909677015, 145910961001452606786994323820249836989,
  145848652408584371707945227204737330619, 145817498075701861439287808040408935861, 145755189561911959328411194947936153005, 145724034988438021742125797889827237279,
  145687691330451663868565761008898370971, 145721811289355066848157703866023898517, 160156396556072215879975618518185766292, 340279388847391781190597666850602577296,
  340279388530464623986810326853233308092, 145381338526807157246534546215119515660, 145287876668244230282320270528066186587, 145350183908815219839820811243738197323,
  145173643517174680351763206621217254721, 145194413496891671476166266572664433909, 145199670053322724722600908924558470453, 145069795995398476146639968592218647855,
  157007105742930723200625195459909741855, 144488254310411016460148311099742973214, 144799792914202313593332854223740665855, 144914024712766067601014744939554106543,
  149145824103853217656523148250871983359, 340279377913745773542027960849618529540, 168432917748395389590538229774469460088, 147661101450526169231681760300344569802,
  169814068712753564260166325881869528282, 167778688344205493904356728713322856006, 167633304032152011399557066725994228944, 144540173560543128253966725371304045764,
  144535280310988978656090705816729513147, 144446710947586185740599915308525251767, 144420855470335584151552873481065688229, 144052093292898202114568862803048098975,
  144249400415056529036411288974121041919, 340279372209202014049869305917657279579, 144145553210203799741574084586773312651, 143989783512158876012768034129263815789,
  152887180953850235205466022827212734463, 143834011912621126831510653725923242018, 143813242249788997773017618893233520639, 143896318682608069586778001595896889343,
  143979397016930856241932670332379556923, 143974261686122847387994506833386368063, 143823625655813309491803601495819643974, 143766558051479737703811944183566265389,
  143735394208351889057532190550011243559, 144888404985004803450951061270208801819, 144322430841724229462292961146069543956, 143891339475997689974707291070264994830,
  157757555407015665506476667922622802954, 143543417715414174078049701861993442312, 143512083090923371839664505479054453755, 143055156608627041292539961160351050737,
  143283619254999674451554886462662574079, 143382310058805651070604413469726436291, 152354917884829406791195433284417317843, 164569848885314226331077057356646673358,
  143034385044309340337568292102190692080, 143200540603752175063488319095075466119, 143195383881490743680355521051848436637, 151139690975173614857355675253513612213,
  340279351926485338554470859039707262676, 340279351768002416825867579705295663504, 142774766398375186798288996666409251032, 142753996577103658004781598330998188865,
  142712458519158925065788744021910842211, 142660533649081944916159385824882682705, 142618994323446701572196843758901750605, 142587840066925308669953162990491757383,
  142307454927344764799862323352602372881, 142255531008006959131887430820274569215, 142380145657245237650343205715429621759, 142338606173177848108035967998918355687,
  142400914527754637553844682306766203617, 142328221896357741741289839587595348759, 141746682429778202089159583297989339913, 142213988830126432871096193299352715263,
  141653220135569699413134208214174231187, 141632449997387938377313502234487357439, 141601295265493943463305116781677576191, 340279334337603561346067352595611975679,
  340279333862224914448091536698074426084, 141445523032116386892601229956628703970, 141435137963003745525469389753392496639, 141757060526696483311203053115710439423,
  141788214941681505546307173950778206873, 141835161990948876519617391101818137245, 340279328949999048205213117597168265907, 141123593971634532357342029688113233100,
  140936670967812211207422651999676989439, 141476671584116990521603402007927128063, 141642828331982272010672533758123797083, 145448857559183423109766768937952701053,
  143943075624575820207731355333756611814, 141196283433823958208985626002484259448, 141393593725153521971311514263645809119, 167412595887863501730783611659544259143,
  141154745217416840024611827358757190608, 141175515276918104946774387911133456837, 163632541144235228072231710056163666477, 340279319125590837491683137794507500090,
  140978203638131893784452560832584514624, 140998973459397413496923594013462718901, 140957434609150456802921070054830467597, 140926280352618181519434369047820724745,
  140983474454209326799756911948224096771, 143797867674426600126313995858213562879, 156475058082232197924220030934926846462, 140157814554602089213693626221547713628,
  340279312787207271107622827571753320447, 140625121747241616489910145232194270124, 140770508201167151942258486507727317439, 140744718166801370524385926512597625295,
  340279310093420730333032049621160520149, 139939733649691570704135757016157024808, 140323964409531369902042080380813639679, 140261655896483748041953915692208318859,
  140427811377532588310460032282281339263, 140209734751661631531277910715081255297, 140272040887783901342070010148662634871, 146414621764200721522064337754035284341,
  145514119413720103488392516498145372534, 340279304388913238873718774552907180392, 140028067313782753002906871031874350388, 139908574005558423113982718439110699339
]

def chChunk32 : List ℕ :=
[
  152700258268775742431721812545595470543, 340279490577982106414332153613286732500, 165109847760647383948305350223638786760, 152287199232958342273806966257052317484,
  151653737431644171389916865558281679385, 340279488201096126844442771436373344255, 340279487408804830110770534074783923708, 340279486458054790533826132249581090190,
  340279485982654383118671768592295031880, 152048349105213916795986099274022220400, 152022599477027805542426628902568817249, 157508325159662933797205335451205595741,
  151290268094764944491124567554081124952, 151819884909685055099463631924128317439, 151861424315381437503569013306664120851, 151892577779322608344043056819738604063,
  161361009428666760571082679396877300269, 340279480278103369665769017364746761234, 150978726480259950154345986992742101632, 151414879257930222274533126846126686207,
  151518727096570804184759103483757949415, 151321416805236380535532686575378067941, 151362956764692087884397114977188540777, 150698340073005836430089696294442594773,
  340279473939787503459642890013908860927, 340279473622865181700876776704251294630, 340279472989018120737538194168168739296, 163894850295457669401758964191455834562,
  340279469186051812574075791926787142074, 168380994781195492439961390520195775282, 150791794919643749969768985683980613654, 150822948542348305165995877712611209477,
  150895642916781744079786559638830281071, 150957950083857309433255197726460309877, 150739871634156656531677297360282939757, 150636022844715264798886453861008372055,
  150604868588202334211022171811334811973, 150584099797625933696461606493033165131, 150521790887704856958427598665608556871, 150417944158230832724151125702876688699,
  150438712553377243389931390452338749735, 150464900554460463935613191265701425443, 150454514496123041860614624002486006065, 340279457460109672636131031491541299500,
  149576787788775371511426152283380415152, 150158324561542954196438423649125728255, 150127169988102866422422344141010595961, 150147939731141208221834825094783135979,
  150142799884256567261959066041832665327, 150054476962451728127359989439298236649, 149981783457645142082382285314289397981, 149919475419968912790126368986789408979,
  340279450329488002180673712465593200697, 155171791572795162770930211039178683592, 149815627422820045044709758977825140926, 149753319226686263673311871262044811441,
  148860242740887169418691018060275347471, 340279445575747475813189923542492577791, 148818702939897458062130777613899559685, 340279445100351903806166676159652888575,
  340279444466504842916611692214355391086, 148725239219560269557246977305029275792, 340279443040366485182711887769272778751, 148642159300675450710923974170192935964,
  149223697024193072751520015044097933311, 149369083396177588802281052222006325309, 149395103749367584461371620038684536921, 158536399937000000132606934568422699091,
  149067925583082634102941404627012973910, 149088696988935559705318001919056113595, 149218553453783090272888186811918807073, 150207955775890793139239516290634969141,
  148990049097528673285957969209317617700, 164040234607005813018631648543393935377, 148704459732305422896749794425282000462, 148735613671917792466002837772938735515,
  148714844009108647718559905642932301789, 148740805575487421090620614742049648601, 148590228490290692911926130625028911061, 148683689358283466361361253279012581319,
  148559073201840438424819763410925875127, 151887401212930627545335878668438826931, 152544489362137167439656515110245855166, 340279432582012079928402063132632838706,
  148268299824006226729291620707218125340, 148278684814451119770018251687489138569, 148185222995580160754329588417093398407, 148122912783670713338261137732846579573,
  148029450365498432696873276957855281001, 147998296074502626747158788835751849817, 147935987995690963463127910520535084879, 147967141457548516029860923637675552571,
  152427511756168153005994627927605866297, 160114858181755215549384014671485693766, 157477171377612269522277094788190662468, 147582905863494782639349717765998146626,
  147655599287183015604625431258674065157, 147489443886217073068128881314145201939, 147458288678945631981202264773904789229, 147385595572180940604938003783733833447,
  147375212404556288764562250469147897557, 147437520407877261595788890298674933467, 147312903814398018453919033609478958809, 147281748604995249827390606956116012743,
  340279415943819894714671001360695652033, 159439859589993360980078950172753820124, 340279415151526180166254711759705896922, 340279414993060183694275359791221473426,
  146575590448494547296145389041317413008, 146918281882696685169821505846530605055, 146939051943172351182601441101022457475, 162669468235914979888506727249420054141,
  146648278167661979724088067226900656920, 146752127274013580114224498373648412201, 146871605168597614181365831536754650723, 149343296495968227548003027485208964729,
  146232891725185399627024086122239979124, 146461353103875999988277660503733960703, 146419813778272189379755742528934997495, 146388659204817594053179041726165118427,
  146378274769579828185408260946135051803, 146440583678746512956929373875934948893, 146284811605044547103509445397005430297, 146253657665139014583865588741078347275,
  146383519481355168853852656486911405567, 340279399464108213562377622902949637638, 146045962699918757632683073585511301224, 146160194973851530482644775363429101013
]

def chChunk33 : List ℕ :=
[
  158943825536112944139756496659751597973, 158912671438047884824564566393054394249, 158860747043335050476250345729523021703, 158829592311431383934310174894430582623,
  158788053302723298052584315722122753915, 158756899167683232859404205307593717593, 158455743768449271835437551239336916843, 340279591833019697171526948570880999423,
  158661015063889739442137924266990466920, 163019929383457228309320059993914308431, 164455618358007353151720322242729834330, 162230698359484033724714086760757819214,
  168245995064708762768829247583527991114, 163861022528786958960807958314135942974, 158164968172184215175192547964352558902, 158113044728244399218313225927338718943,
  158237661437410067312153962126704867047, 158081890630163614994198059696493262583, 158154583736915654736769656027521316587, 158128737888907260518026961048339838703,
  157936504416604655836623049969223825123, 157905349526251290567888844120716572353, 157676886721451343611811498620450731711, 157573039991951856515145129321703735295,
  157541885735424418798187800911947956223, 157708039076449683223345834180001726463, 157713231453416497276416133986329917091, 157661423842102659615390984072622601889,
  157619858887117289534390162495892715163, 157567931164842190291559633826538681999, 157557541975891694550714323525043189379, 162150238552551921945993067723912214141,
  161766008585017926812948530657007990396, 157370599798856461619859057078562420338, 161371394023749936768017667081354442335, 159894044663248985461216056678974453338,
  340279569173414624033238689194709972564, 159959089278177688215228420620401277164, 157131721739045390181803651189337454146, 157033030148443384013562836990599067189,
  156981106424131910368178048055391778335, 156648797999071502477595867363454842389, 169969837621372388817274909186544173055, 156493027191800871098375167970141173264,
  156791788194381981744348424353360576511, 156679949086413853289790423845783041517, 156659179423602852117881221883502228957, 156586486158368518370668390296452167127,
  340279559665906974192358015727375971741, 156560738791330662741492276255250806218, 156534562004624275610216679673676658113, 156399560302305749417388514318905603501,
  156368406045771058071277988317830804855, 156326867195525373391349930307716085141, 156373668779301652122871799013368362383, 155921863128330132179140725133179057555,
  156191866051075958816350035552296304639, 162022920402645802154727885735760328063, 162918698487300750925693074521291781536, 155963401978572221625926378392177506708,
  155683016046708844002247212234906236197, 155901092197859492298184443887308308479, 159159475561658670805237457594058241351, 155703782223431703444286147382033414046,
  155672628600739237783093374510610478331, 155755706459697875592486599705460438297, 155693397867952255844174775856433689895, 155589549632591815539439915562586830101,
  155527241594898005772237566435127555339, 155464932764924435623710232264649962751, 155452175604553581596239478215814378673, 155413009126306457238743875255484249329,
  340279538590930434551117567259422979299, 155215698871163676805115919435875121220, 154831468269799545817784171987407434889, 155226083745641676852312832698102382591,
  155028774916594961441609804293638812865, 154935310879343894888335709728239744065, 154488771923381213680088793717103621183, 340279530984920446529005001115350007807,
  340279529558811103236136876688952949772, 154769155161436290196477903404484427832, 154821078763862655489754497843617297429, 169658299809282425017612195891623851127,
  154816110408948824804384204700518741598, 154753778206687864899734855319451432045, 340279524805027054838161403144579019879, 154405688676843450098259658940510009376,
  154551074573455347166842966491363505097, 154540690375880341704330250385421988911, 161701019429732854171416546329840022587, 164009080827109488349210868045909423166,
  153689148382715117518172826478147304130, 154208377593192371419160954910834753535, 154384918301520053946811900527874634749, 169180608498173908302332859816182510623,
  153554146287519321798816010450937871778, 340279517357492734104286362262845063167, 153522990446399619355538839941554666400, 153896835503296641036879621842490163199,
  153834528891741844719958585493344449377, 153948759105718194469941003517320065975, 153927989839679697519533465184788116419, 153792988773833456562237247890352206795,
  153730680736159640934209656020414329773, 153824141684023724068886726392829670309, 153735903500024538978350984607762838433, 153637216461252560641876756267386631067,
  153491830643810797851355379940469601167, 152775291775831040435396448719409083253, 152712984055069879402323124623193210879, 152661060294190816466938813816806768639,
  152650674274354732222939146153065644031, 152598750355014508518855620827365179391, 153190672038423900100590915962665500671, 153209103361081407810438343664636752587,
  168469263828291087362249593898134893371, 153003746499259273909530771487502794346, 152972592242743925506806199790541435555, 152941438778498112932487039640080708371,
  152920668640311516303908602786296590997, 152977892846714825569223249364479603465, 152837591019114770060801873735384003327, 152832528541545203952501851386748302073,
  152790939259828036336133591179197510387, 152733742705652868027875443826055017197, 152619511144124405022385047029129900769, 152640279935976909583124511766958142149
]

def chChunk34 : List ℕ :=
[
  166005456857218839768474811421742562497, 166062572242438255328781003022778858721, 340279700694173663120090817219714841833, 165496605426725456478694930175764561124,
  165423912795327322178384876309941911551, 165787376586143293222175168143249768447, 165730298043951306491218556535228300461, 165826384730299876071215334368684113063,
  165205833475013904651828471406304263336, 340279694038928221674072368936338391039, 170219067872555057586603402140294806672, 340279691820520328055723645898730930026,
  168972916626477684551612261581378584356, 165314909858491417674332588835050454118, 165226599930164468059780242516049230931, 165143521792782971091481358080749304899,
  340279688017510498156917177088124877807, 165070828647563547434050311026147425338, 164987750510156067276424679141899992107, 164925441838628528293271425496675482633,
  164904672334288992406813776118788881411, 164883903227075560725586612997569870861, 164821594633791531313326925370451393537, 164780055308178047453575928423697447909,
  167685227005408719842520185955279666147, 164219282176772871197799851895725194232, 164437359595593463162277503076925112319, 164478897812012670199012326386731809655,
  164572361136177028487777514871073897403, 164473772186934350095516419828368243657, 164323127441817077642490701291383913393, 164317980305011175834849630978730720157,
  164208894096960455712952569350475447193, 164094662615320815685752550325810199423, 163720815498457718239870886388312669037, 164102542172867362465327022683937243135,
  164048027929895897275044321782225009507, 163897352007064726142336415479761566557, 163855813156817174596414466684895722311, 163814273355828672396384099910784482115,
  163398888497922596332888020434569624309, 163731195300282977191816980771959799807, 163596194827794462271524127951021898531, 162973117144811461004708322562629663501,
  167217920287821425545319788567928307711, 163513115939515905473172087513704659732, 163450807346587301358678115666729073407, 163315806835966239198452335086900706023,
  162630420798381039350558575677103110751, 163386005206150185988782592232889581567, 169336377406016591304353617909614213865, 163097725772605419121464188991310887654,
  163201573769742191539889098902153951789, 163289843847690662893363853087638387383, 166291074582086446165240996905873013453, 162900415639723723201358881320155052744,
  162910799916554739592001746685736745499, 162869261066288471149266018541612923529, 162246183858674444848294666658169059971, 171018681588097249209752540835706372095,
  165442154762023590671109820759510973054, 164515302797442695677725017446198114936, 166044461197599123012776030995472677486, 162638314458368843943360253974586751592,
  162547334344797604545899487593591962197, 161903487353785279991550805952799275587, 162482545552593455747981427278335639551, 340279643332166756652930203019210226231,
  167726765379684616732147387889859722984, 161747713694266948139270182110556749134, 162090404970041775074512495608050024447, 162173482828967771831635456550205356523,
  162142329523191594727955221493714483693, 162199446294524873779677868801822915061, 162074827368056270469557535698504088047, 167744949631425687903070955506365200873,
  167529458098973248630971090093999618530, 340279636993773518308898268407814388176, 340279636201472549504586890339496000810, 161498473937564133460697869208210013268,
  161664630606187927345545952768309033339, 161706169456419145157871728375285512601, 161680245013240014929752039672006801825, 161838700741961048262191921861346949525,
  161488089582258750149309812307130546574, 164424464577487213425181774312439511409, 340279629387785290435021921569723611518, 340279628912406643647726007168818379930,
  340279628437023161230939736471728191840, 340279626693991496437566108311822565402, 340279626060142017622587170565943687484, 340279625743217277938394288766072092980,
  340279625267841049334784626535722549232, 160792312057247389328566905716006486126, 160823465046104883782816975525483870399, 160781926829695348060751425731560306927,
  160802696414366816662741768939500042481, 164486772139617961455333741757635197171, 340279620355605511685345349683024591092, 160480768224307904562669046223186590390,
  160449614918523252978420582460610803851, 160439229215597400681582648513028651141, 160356151039729739445010929131861276803, 160324997892413501981463488808058058873,
  160426395996192950369260262289785714807, 160169225975946177450155900249842219174, 159971916318455217833803262810866546785, 340279615126433144835258123986887049215,
  169097531749888083073423620241782569094, 159992685310142504660626053795341236330, 159878452598116846515009330542132820059, 159857683093761568112061060842187094053,
  340279607995852578780017290030968961031, 159442298235857910002001311976661482597, 340279607203551610344637692571323793407, 163881781258103650963300862393348291584,
  159712296484783519102275296624932124718, 159670757237666168630203893962606344227, 159649987654669713808489716865150318611, 159644803322096569485796817530864891929,
  159494216888906907494430079651859232783, 159078831275874334005867926158421751803, 159047676068594438823431074473987473407, 159037290682581236731224443507436093439,
  159193058954497474040980688065469022207, 159161904381059804339966877352157214647, 159151519945797850584907764273256298417, 159058057176216746581085991628583827371
]

def chChunk35 : List ℕ :=
[
  65535, 340279783924383572127370416085190803645, 340279780279888095917808564442033520789, 340279776001567318856262248938933813349,
  170315139626910179960926615525639815231, 170979752674045344913090944911382020095, 170221676223497130219149024084830290075, 170997912402527302401125630133851717631,
  170045136387258356094294802704647684253, 340279766930080529577157727303349501951, 170800605121828024775654231654609027206, 170740903334237063080536946816601915513,
  170605902546467948623373791964644081775, 170655220809752781495419915984967794613, 170553977834835822034807214588621455451, 170561759466250796901224921269077901389,
  170460515184011730171097145324547440714, 170489067310199876468348322139140489265, 170426759747885369204818329936847405111, 169318203893407801069760728536566431781,
  170013971513992724796666316565742944255, 169203971777939859061762623222042296155, 340279755837963689495071561717481537535, 169993201177752643265382616291657482234,
  169847815479186373284921588877826293725, 169837430410084007289242093255707033533, 169733582412954488933214415699001966529, 168923582676901622986163596127245401881,
  168913196973966099319656603727574007807, 169473964083932985165060619952961945599, 169422040323051504820763441289133784827, 169390885432693931323306720522147954423,
  169349348800876660105852176577141505897, 169235114783884460851851466571862736725, 169224729714791162334727651744167198431, 169100113322557486797484851132938551109,
  169017034512835510563043337163723734715, 169006649760642773287499629157626642105, 168985880414783741001323868888740232987, 169120882629012787174424193270683762463,
  168993685814690384597041529710884781859, 168928767011421698216687868698285145879, 168785993940334484013124986223716957969, 168744455565442026654340142973682810611,
  168591259673626595652524892138224844513, 171117335229777935512484707038116675281, 168528950764411565055535636773920931534, 168477027082756427924706176549152718535,
  340279736981291074043887277841695473333, 170966758620829649815164523354240024252, 168399179827882724053644092276519042738, 168227793347456231951160734122849697439,
  168196638774009488481229126607541599797, 167708561918559592885054127455278694019, 168103176123738480696443318876577660927, 168061637312640813532705169098663755373,
  167885096208742365410874331723046551129, 167968175018439565057659837104424582729, 167874713199604873816560175590504365649, 167843558864508138267709788657209802297,
  167262016307327291087204496332295470655, 167210092704909389031204649635103703039, 340279725096868430007612048348109340671, 167589131604208904485153597274493189761,
  167106243440107509108864564519005027855, 167054320154616764404227699194280869887, 167384073788237515635059702991763210239, 167241242049215201817546047854219197919,
  167259458663584322296464587388977380749, 167189318129872560556967539257719619027, 167075086014397959421961349648227728835, 167023162570436382302433786923285314987,
  166555854427041979506005045386221157715, 169803684124205940584216781520194043903, 166940083721861946767314967594077486492, 166836236397439202313033338602556980617,
  166711620480545487632658358674681462145, 166680465748644239025203248356525047091, 166296233721158675634383577833703046493, 340279710677117988999272402057875357695,
  171029066182740369435377774041917914482, 166503924130579368720127082295811079528, 166400076964518652960736395225675169089, 166389692053881679499824604947262307617,
  166384499678701085175130510467244981543, 169720607374333980514378681434138574123, 170738297558599553543585037578141662500, 166088534399239440060021981063734132226,
  165860072703643443399583607229422337241, 165839302090070946299798623889522622463
]

def chainsList : List (List ℕ) :=
  splitTokens (unpackList16Rev chChunk0 (unpackList16Rev chChunk1 (unpackList16Rev chChunk2 (unpackList16Rev chChunk3 (unpackList16Rev chChunk4 (unpackList16Rev chChunk5 (unpackList16Rev chChunk6 (unpackList16Rev chChunk7 (unpackList16Rev chChunk8 (unpackList16Rev chChunk9 (unpackList16Rev chChunk10 (unpackList16Rev chChunk11 (unpackList16Rev chChunk12 (unpackList16Rev chChunk13 (unpackList16Rev chChunk14 (unpackList16Rev chChunk15 (unpackList16Rev chChunk16 (unpackList16Rev chChunk17 (unpackList16Rev chChunk18 (unpackList16Rev chChunk19 (unpackList16Rev chChunk20 (unpackList16Rev chChunk21 (unpackList16Rev chChunk22 (unpackList16Rev chChunk23 (unpackList16Rev chChunk24 (unpackList16Rev chChunk25 (unpackList16Rev chChunk26 (unpackList16Rev chChunk27 (unpackList16Rev chChunk28 (unpackList16Rev chChunk29 (unpackList16Rev chChunk30 (unpackList16Rev chChunk31 (unpackList16Rev chChunk32 (unpackList16Rev chChunk33 (unpackList16Rev chChunk34 (unpackList16Rev chChunk35 ([])))))))))))))))))))))))))))))))))))))

def checkChainAux (prevK prevPhi minK : ℕ) : List ℕ → Bool
  | [] => true
  | k :: ks =>
    let ph := phiFast k
    if Nat.ble minK k && Nat.blt prevK k && Nat.ble k 32957 && Nat.blt ph prevPhi then
      checkChainAux k ph minK ks
    else false

def checkAllChainsAux (idx : ℕ) : List (List ℕ) → List ℕ → Bool
  | [], _ => true
  | ch :: cs, ep =>
    if Nat.blt idx 3492 then
      if checkChainAux 0 65536 1 ch then checkAllChainsAux (idx + 1) cs ep else false
    else
      match ep with
      | [] => false
      | p :: ep' =>
        if checkChainAux 0 65536 p ch then checkAllChainsAux (idx + 1) cs ep' else false

lemma checkAllChains_true : checkAllChainsAux 0 chainsList extraPrimes = true := by
  decide +kernel

lemma checkLeaves_true : checkLeaves (buildTreeBal 10 chainsList) = true := by
  decide +kernel

lemma checkChainAux_spec : ∀ (ch : List ℕ) (pk pp minK : ℕ), checkChainAux pk pp minK ch = true →
    (∀ x ∈ ch, minK ≤ x ∧ pk < x ∧ x ≤ 32957 ∧ phiFast x < pp) ∧
    ch.Pairwise (fun a b => a < b ∧ phiFast b < phiFast a)
  | [], _, _, _, _ => ⟨fun _ h => absurd h List.not_mem_nil, List.Pairwise.nil⟩
  | k :: ks, pk, pp, minK, h => by
    unfold checkChainAux at h
    dsimp only at h
    split_ifs at h with hc
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hc
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
    obtain ⟨ih_mem, ih_pw⟩ := checkChainAux_spec ks k (phiFast k) minK h
    constructor
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hxm
      · exact ⟨h1, h2, h3, h4⟩
      · obtain ⟨ha, hb, hc', hd⟩ := ih_mem x hxm
        exact ⟨ha, lt_trans h2 hb, hc', lt_trans hd h4⟩
    · rw [List.pairwise_cons]
      exact ⟨fun b hb => ⟨(ih_mem b hb).2.1, (ih_mem b hb).2.2.2⟩, ih_pw⟩

lemma checkAllChainsAux_spec : ∀ (cs : List (List ℕ)) (idx : ℕ) (ep : List ℕ),
    checkAllChainsAux idx cs ep = true →
    ∀ j (hj : j < cs.length),
      (∀ x ∈ cs[j], 1 ≤ x ∧ x ≤ 32957) ∧
      cs[j].Pairwise (fun a b => a < b ∧ phiFast b < phiFast a) ∧
      (3492 ≤ idx + j →
        ∃ (k : ℕ) (hk : k < ep.length),
          (if idx < 3492 then k = idx + j - 3492 else k = j) ∧
          ∀ x ∈ cs[j], ep[k] ≤ x)
  | [], _, _, _, j, hj => by simp at hj
  | ch :: cs, idx, ep, h, j, hj => by
    unfold checkAllChainsAux at h
    by_cases hlt : Nat.blt idx 3492 = true
    · rw [if_pos hlt] at h
      have hlt' : idx < 3492 := Nat.blt_eq.mp hlt
      split_ifs at h with hch
      cases j with
      | zero =>
        obtain ⟨hm, hpw⟩ := checkChainAux_spec ch 0 65536 1 hch
        refine ⟨fun x hx => ⟨(hm x hx).1, (hm x hx).2.2.1⟩, hpw, ?_⟩
        intro hge; omega
      | succ j' =>
        have ih := checkAllChainsAux_spec cs (idx + 1) ep h j' (Nat.lt_of_succ_lt_succ hj)
        refine ⟨ih.1, ih.2.1, ?_⟩
        intro hge
        obtain ⟨k, hk, hkeq, hbd⟩ := ih.2.2 (by omega)
        refine ⟨k, hk, ?_, hbd⟩
        rw [if_pos hlt']
        by_cases hlt1 : idx + 1 < 3492
        · rw [if_pos hlt1] at hkeq
          rw [hkeq, Nat.add_right_comm, Nat.add_assoc]
        · rw [if_neg hlt1] at hkeq
          have heq1 : idx + 1 = 3492 := by omega
          rw [hkeq]
          have : idx + (j' + 1) = 3492 + j' := by omega
          rw [this, Nat.add_sub_cancel_left]
    · rw [if_neg hlt] at h
      have hge_idx : ¬ idx < 3492 := fun hc => hlt (Nat.blt_eq.mpr hc)
      cases ep with
      | nil =>
        dsimp only at h
        exact absurd h (by decide)
      | cons p ep' =>
        dsimp only at h
        split_ifs at h with hch
        cases j with
        | zero =>
          obtain ⟨hm, hpw⟩ := checkChainAux_spec ch 0 65536 p hch
          refine ⟨fun x hx => ⟨?_, (hm x hx).2.2.1⟩, hpw, ?_⟩
          · have h2 := (hm x hx).2.1; omega
          · intro _
            refine ⟨0, Nat.zero_lt_succ _, ?_, fun x hx => (hm x hx).1⟩
            rw [if_neg hge_idx]
        | succ j' =>
          have ih := checkAllChainsAux_spec cs (idx + 1) ep' h j' (Nat.lt_of_succ_lt_succ hj)
          refine ⟨ih.1, ih.2.1, ?_⟩
          intro _
          obtain ⟨k, hk, hkeq, hbd⟩ := ih.2.2 (by omega)
          rw [if_neg (by omega : ¬ idx + 1 < 3492)] at hkeq
          refine ⟨k + 1, Nat.succ_lt_succ hk, ?_, hbd⟩
          rw [if_neg hge_idx]; omega

lemma chains_spec_of (cs : List (List ℕ)) (ep : List ℕ)
    (hc1 : checkAllChainsAux 0 cs ep = true)
    (hc2 : checkLeaves (buildTreeBal 10 cs) = true) :
    (∀ i (hi : i < cs.length),
      (∀ x ∈ cs[i]'hi, 1 ≤ x ∧ x ≤ 32957) ∧
      (cs[i]'hi).Pairwise (fun a b => a < b ∧ phiFast b < phiFast a) ∧
      (3492 ≤ i → ∃ (k : ℕ) (hk : k < ep.length), k + 3492 = i ∧ ∀ x ∈ cs[i]'hi, ep[k]'hk ≤ x)) ∧
    (∀ k, 1 ≤ k → k ≤ 32957 → ∃ i, ∃ hi : i < cs.length, k ∈ cs[i]'hi) := by
  have h1 := checkAllChainsAux_spec cs 0 ep hc1
  have hchains : ∀ i (hi : i < cs.length),
      (∀ x ∈ cs[i]'hi, 1 ≤ x ∧ x ≤ 32957) ∧
      (cs[i]'hi).Pairwise (fun a b => a < b ∧ phiFast b < phiFast a) ∧
      (3492 ≤ i → ∃ (k : ℕ) (hk : k < ep.length), k + 3492 = i ∧ ∀ x ∈ cs[i]'hi, ep[k]'hk ≤ x) := by
    intro i hi
    obtain ⟨ha, hb, hc⟩ := h1 i hi
    refine ⟨ha, hb, ?_⟩
    intro hge
    obtain ⟨k, hk, hkeq, hbd⟩ := hc (by rw [Nat.zero_add]; exact hge)
    rw [if_pos (by decide : 0 < 3492), Nat.zero_add] at hkeq
    refine ⟨k, hk, ?_, hbd⟩
    rw [hkeq]
    exact Nat.sub_add_cancel hge
  have hall_lt : ∀ ch ∈ cs, ∀ x ∈ ch, x < 65536 := by
    intro ch hch x hx
    rw [List.mem_iff_getElem] at hch
    obtain ⟨i, hi, rfl⟩ := hch
    have := (hchains i hi).1 x hx
    omega
  have hcov : ∀ k, 1 ≤ k → k ≤ 32957 → ∃ i, ∃ hi : i < cs.length, k ∈ cs[i]'hi := by
    intro k hk1 hk2
    have hbit := checkLeaves_spec _ hc2 k hk1 hk2
    exact buildTreeBal_spec 10 cs hall_lt k (by omega) hbit
  exact ⟨hchains, hcov⟩

lemma upper_bound_of (cs : List (List ℕ)) (ep : List ℕ)
    (hep : checkExtraPrimesAux 31957 ep = true)
    (hc1 : checkAllChainsAux 0 cs ep = true)
    (hc2 : checkLeaves (buildTreeBal 10 cs) = true)
    {n : ℕ} (hn1 : 31957 ≤ n) (hn2 : n ≤ 32957)
    (A : Finset ℕ) (hAsub : A ⊆ Finset.Icc 1 n) (hAmono : MonotoneOn Nat.totient (A : Set ℕ)) :
    A.card ≤ Nat.primeCounting n + 64 := by
  obtain ⟨hchains, hcov⟩ := chains_spec_of cs ep hc1 hc2
  classical
  let col : ℕ → ℕ := fun k =>
    if h : 1 ≤ k ∧ k ≤ 32957 then (hcov k h.1 h.2).choose else 0
  have hcol_spec : ∀ k, 1 ≤ k → k ≤ 32957 →
      ∃ hi : col k < cs.length, k ∈ cs[col k]'hi := by
    intro k hk1 hk2
    have hdef : col k = (hcov k hk1 hk2).choose := dif_pos ⟨hk1, hk2⟩
    rw [hdef]
    exact (hcov k hk1 hk2).choose_spec
  have hmaps : Set.MapsTo col (A : Set ℕ) (Finset.range (Nat.primeCounting n + 64) : Set ℕ) := by
    intro k hk
    have hkIcc := hAsub (Finset.mem_coe.mp hk)
    simp only [Finset.mem_Icc] at hkIcc
    obtain ⟨hi, hmem⟩ := hcol_spec k hkIcc.1 (by omega)
    simp only [Finset.mem_coe, Finset.mem_range]
    by_cases hlt : col k < 3492
    · have hpi : 3428 ≤ Nat.primeCounting n := by
        rw [primeCounting_split hn1]
        omega
      omega
    · obtain ⟨j, hj, hjeq, hbd⟩ := (hchains (col k) hi).2.2 (by omega)
      have hp_le : ep[j]'hj ≤ n := le_trans (hbd k hmem) hkIcc.2
      have hpi := extraPrimes_count_le_of ep hep hj hp_le hn1
      omega
  have hinj : Set.InjOn col (A : Set ℕ) := by
    intro a ha b hb heq
    by_contra hne
    have haIcc := hAsub (Finset.mem_coe.mp ha)
    have hbIcc := hAsub (Finset.mem_coe.mp hb)
    simp only [Finset.mem_Icc] at haIcc hbIcc
    have aux : ∀ l : List ℕ, l.Pairwise (fun x y => x < y ∧ phiFast y < phiFast x) →
        ∀ x ∈ l, ∀ y ∈ l, x < y → phiFast y < phiFast x := by
      intro l hl
      induction hl with
      | nil => intro x hx; exact absurd hx List.not_mem_nil
      | @cons u us hu hus ih =>
        intro x hx y hy hxy
        rcases List.mem_cons.mp hx with rfl | hxu
        · rcases List.mem_cons.mp hy with rfl | hyu
          · omega
          · exact (hu y hyu).2
        · rcases List.mem_cons.mp hy with rfl | hyu
          · exfalso; have := (hu x hxu).1; omega
          · exact ih x hxu y hyu hxy
    rcases lt_or_gt_of_ne hne with hab | hba
    · obtain ⟨hi, hma⟩ := hcol_spec a haIcc.1 (by omega)
      obtain ⟨_, hmb⟩ := hcol_spec b hbIcc.1 (by omega)
      have hmb' : b ∈ cs[col a] := by simp only [heq]; exact hmb
      have hgt : phiFast b < phiFast a := aux _ (hchains (col a) hi).2.1 a hma b hmb' hab
      rw [phiFast_eq (by omega), phiFast_eq (by omega)] at hgt
      have hle := hAmono ha hb (le_of_lt hab)
      omega
    · obtain ⟨hi, hmb⟩ := hcol_spec b hbIcc.1 (by omega)
      obtain ⟨_, hma⟩ := hcol_spec a haIcc.1 (by omega)
      have hma' : a ∈ cs[col b] := by simp only [← heq]; exact hma
      have hgt : phiFast a < phiFast b := aux _ (hchains (col b) hi).2.1 b hmb a hma' hba
      rw [phiFast_eq (by omega), phiFast_eq (by omega)] at hgt
      have hle := hAmono hb ha (le_of_lt hba)
      omega
  have hle := Finset.card_le_card_of_injOn col hmaps hinj
  simpa only [Finset.card_range] using hle

theorem main_proof : OMA.R_oeis_a365339_R2_H2_R1.H1 := by
  intro n hn1 hn2 _
  unfold g
  let S : Set ℕ := {k | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 n ∧
    MonotoneOn Nat.totient (A : Set ℕ) ∧ A.card = k}
  have hmem : Nat.primeCounting n + 64 ∈ S := lower_bound_witness hn1
  have hne : S.Nonempty := ⟨Nat.primeCounting n + 64, hmem⟩
  have hub : ∀ k ∈ S, k ≤ Nat.primeCounting n + 64 := by
    rintro k ⟨A, hsub, hmono, rfl⟩
    exact upper_bound_of chainsList extraPrimes checkExtraPrimes_true checkAllChains_true checkLeaves_true hn1 hn2 A hsub hmono
  have hbdd : BddAbove S := ⟨Nat.primeCounting n + 64, hub⟩
  exact le_antisymm (csSup_le hne hub) (le_csSup hbdd hmem)

end A365339Proof

theorem OMA.solution : OMA.R_oeis_a365339_R2_H2_R1.H1 :=
  A365339Proof.main_proof
