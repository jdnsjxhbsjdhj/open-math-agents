import OMAReductions.R_OeisA80326_conjecture_R1

open Finset OeisA80326 ArithmeticFunction

/- Dividing by the primes through the square root of the witness suffices both for
   the primorial and for the Möbius function. -/
private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

private def smallFactor (n : ℕ) :=
  ((smallPrimes.find? fun p => decide (p ∣ n))).getD n

private theorem smallFactor_spec {n : ℕ} (hn : 2 ≤ n) (hb : n ≤ 1461) :
    (smallFactor n).Prime ∧ smallFactor n ∣ n := by
  unfold smallFactor
  cases he : smallPrimes.find? (fun p => decide (p ∣ n)) with
  | some p =>
    change p.Prime ∧ p ∣ n
    have hp := List.mem_of_find?_eq_some he
    have primes : ∀ p ∈ smallPrimes, p.Prime := by decide +kernel
    exact ⟨primes p hp, of_decide_eq_true (List.find?_some (p := fun q => decide (q ∣ n)) he)⟩
  | none =>
    change n.Prime ∧ n ∣ n
    refine ⟨Nat.prime_def_le_sqrt.mpr ⟨hn, ?_⟩, dvd_refl n⟩
    intro m hm hms hmn
    have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hpm : m.minFac ≤ m := Nat.minFac_le (by omega)
    have hs : m.minFac < 39 := by
      have h := Nat.sqrt_le_sqrt hb
      have h' : Nat.sqrt 1461 = 38 := by decide +kernel
      omega
    have table : ∀ p : Fin 39, p.val.Prime → p.val ∈ smallPrimes := by decide +kernel
    have hmem := table ⟨m.minFac, hs⟩ hp
    exact (List.find?_eq_none.mp he m.minFac hmem)
      (decide_eq_true (dvd_trans (Nat.minFac_dvd m) hmn))

private def quickMu : ℕ → ℕ → ℤ
  | 0, _ => 1
  | f + 1, n =>
    if n ≤ 1 then 1 else
    let p := smallFactor n
    let m := n / p
    if p ∣ m then 0 else -quickMu f m

private theorem quickMu_eq (f n : ℕ) (hn : 0 < n) (hf : n ≤ f) (hb : n ≤ 1461) :
    quickMu f n = moebius n := by
  induction f generalizing n with
  | zero => omega
  | succ f ih =>
    by_cases hone : n ≤ 1
    · have : n = 1 := by omega
      subst n
      simp [quickMu]
    · obtain ⟨hp, hd⟩ := smallFactor_spec (n := n) (by omega) hb
      let p := smallFactor n
      let m := n / p
      have hm : p * m = n := Nat.mul_div_cancel' hd
      have hml : m < n := Nat.div_lt_self hn hp.one_lt
      have hmp : 0 < m := Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos
      rw [quickMu, if_neg hone]
      change (if p ∣ m then 0 else -quickMu f m) = moebius n
      by_cases hpm : p ∣ m
      · rw [if_pos hpm, moebius_eq_zero_of_not_squarefree]
        intro hs
        apply Nat.squarefree_iff_prime_squarefree.mp hs p hp
        rw [← hm]
        exact Nat.mul_dvd_mul_left p hpm
      · rw [if_neg hpm, ih m hmp (by omega) (by omega)]
        calc
          -moebius m = moebius p * moebius m := by rw [moebius_apply_prime hp, neg_one_mul]
          _ = moebius n := by
            rw [← isMultiplicative_moebius.map_mul_of_coprime (hp.coprime_iff_not_dvd.mpr hpm), hm]

private def quickPrime (n : ℕ) : Bool := decide (2 ≤ n ∧ smallFactor n = n)

private theorem quickPrime_iff {n : ℕ} (hb : n ≤ 1461) : quickPrime n = true ↔ n.Prime := by
  simp only [quickPrime, decide_eq_true_eq]
  constructor
  · rintro ⟨hn, h⟩
    simpa only [h] using (smallFactor_spec hn hb).1
  · intro h
    obtain ⟨hp, hd⟩ := smallFactor_spec h.two_le hb
    exact ⟨h.two_le, (Nat.dvd_prime h).mp hd |>.resolve_left hp.ne_one⟩

private def denominator : ℕ := 6247052404820557308552043242111844057539526244534918999676976159853115165713984237894722456479000970184519257082813718940294817657719615199969722893021890108286581381110988804895805821995135811514873262152921548077788624296183730131498767951245405724956018580081815108850919230423125042343655997473983202832897259135663702678764926836751623744007534907931411266453947576686496806584355825352298645439630920392782942135343723222299889462344203134086197753099208421297865843903751456216317430549585428384668335217409358575621698706026446615929559357024456564300556834293949044406184247456171269290605703154698529410
private def numerator : ℕ := 2059114279834473190405049570952365143158501319602528208242358751808975763346457710639424106292717070147226523314648440033209890078007830180134184351797194651780228073343321127982819902249207630152119150018194133958246464870797302740143906168683914580127630550689066812114317627098463691324623212518598079881499728568976981099860943158317501125226499800701378095267411732936907860836648655382117130325378238892285568802764630919087821836338787490611678540844844831214909612628506871630952762079261470916179005494655742263618578464563627901408088968673202306775515867325890262448495082685302370754291854218449385258913153

private def scaled (k : ℕ) : ℕ :=
  let mu := quickMu k k
  if mu = 1 then k * denominator else if mu = 0 then denominator else denominator / k

private theorem scaled_eq {k : ℕ} (hk : 0 < k) (hb : k ≤ 1461)
    (hD : denominator = primorial 1461) :
    (scaled k : ℚ) = term k * denominator := by
  unfold scaled term
  rw [quickMu_eq k k hk le_rfl hb]
  dsimp only
  split_ifs with h1 h0
  · exact Nat.cast_mul _ _
  · simp
  · have hd : k ∣ denominator := by
      rw [hD]
      exact (moebius_ne_zero_iff_squarefree.mp h0).dvd_primorial.trans (primorial_dvd_primorial hb)
    have he : (denominator / k : ℕ) * k = denominator := Nat.div_mul_cancel hd
    have he' : ((denominator / k : ℕ) : ℚ) * (k : ℚ) = denominator := by exact_mod_cast he
    have hn : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
    calc
      ((denominator / k : ℕ) : ℚ) = (denominator : ℚ) / k := (eq_div_iff hn).mpr he'
      _ = _ := by ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem scaledValue : (∑ k ∈ Ico 1 1462, scaled k) = numerator := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem primorialValue : primorial 1461 = denominator := by
  unfold primorial
  rw [Finset.prod_filter, ← Nat.Ico_zero_eq_range]
  have h : (∏ k ∈ Ico 0 1462, if k.Prime then k else 1) = ∏ k ∈ Ico 0 1462, if quickPrime k then k else 1 := by
    apply Finset.prod_congr rfl
    intro k hk
    simp only [quickPrime_iff (n := k) (by have := (Finset.mem_Ico.mp hk).2; omega)]
  rw [h]
  decide +kernel

private theorem reducedWitness : numerator.Coprime denominator :=
  Nat.isCoprime_iff_coprime.mp ⟨(-2196810172614900238551500504170665946895376916559426122585464838383733208729602310931490103145048646046874087516275308556645353540008096716000982593994445046322753287149641776850494133157512518791732876433061726443494682677826134996460971348207167730392095671144967474606045250655521579450054022245349139086494223657014390217960323180519449030301376330107592621047313762253298009757058535997545890752910707355260411285216298622473319489956933173634927735162958733817585133578340684918423389559304453800613837935068222815109764897585876245075532903306708778216374282043396545684757474502458162707035116480426737913 : ℤ), (724098807467408988656360110108068121112644496328973519496730361554457320369370863126586755051978505984798246703712136225839889247367724662355519808963377633968834218660909579129330182225780116425091226321758669117610527399288334769116005443569308429896413531596793869980884521814904722435216163336907789582491691086781414289744665969510044814917064391819443528481503426808800145480044898342761729406949275743593864900454772589933628274247405789659158403945161616774201379728478508861903645911012401974161008912773531522973151952203969792890713728091605150042332115566891764966907184500938261553798754310079551528800509 : ℤ), by decide +kernel⟩

private theorem witnessDen {N D : ℕ} (hD : 0 < D) (hc : N.Coprime D) :
    ((N : ℚ) / D).den = D := by
  have h := Rat.den_div_eq_of_coprime (a := (N : ℤ)) (b := (D : ℤ)) (by exact_mod_cast hD)
    (by simpa using hc)
  exact Int.ofNat_inj.mp (by simpa only [Int.cast_natCast] using h)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_OeisA80326_conjecture_R1.H1 := by
  intro M hM
  refine ⟨1461, by omega, by decide, ?_⟩
  have hd : 0 < denominator := by rw [← primorialValue]; exact primorial_pos _
  have hdq : (denominator : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have hs : (∑ k ∈ Ico 1 1462, term k) * (denominator : ℚ) = (numerator : ℚ) := by
    calc
      _ = ∑ k ∈ Ico 1 1462, (scaled k : ℚ) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k hk
        obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hk
        exact (scaled_eq hl (by omega) primorialValue.symm).symm
      _ = _ := by exact_mod_cast scaledValue
  unfold a
  rw [show Icc 1 1461 = Ico 1 1462 by rfl, (eq_div_iff hdq).mpr hs, witnessDen hd reducedWitness, primorialValue]
