import OMAReductions.R_mo_513120_R3_H4_R1

-- Step mo-513120.R3.H4.R1.H1: an even n ≤ 300 with at least three odd prime factors is 210 = 2·3·5·7
-- (checked case by case from the factor lists); losing 210 = false is computed through a chain of
-- 124 game positions, each unfolded once with the primeFactorsList simproc.

private theorem L0 : OMA.S_mo_513120.losing 0 = true := by
  rw [OMA.S_mo_513120.losing]
  simp

private theorem L2 : OMA.S_mo_513120.losing 2 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L0]

private theorem L4 : OMA.S_mo_513120.losing 4 = true := by
  rw [OMA.S_mo_513120.losing]
  simp [L2]

private theorem L6 : OMA.S_mo_513120.losing 6 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L4]

private theorem L8 : OMA.S_mo_513120.losing 8 = true := by
  rw [OMA.S_mo_513120.losing]
  simp [L6]

private theorem L9 : OMA.S_mo_513120.losing 9 = true := by
  rw [OMA.S_mo_513120.losing]
  simp [L6]

private theorem L10 : OMA.S_mo_513120.losing 10 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L8]

private theorem L11 : OMA.S_mo_513120.losing 11 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L0]

private theorem L12 : OMA.S_mo_513120.losing 12 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L9]

private theorem L13 : OMA.S_mo_513120.losing 13 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L0]

private theorem L15 : OMA.S_mo_513120.losing 15 = true := by
  rw [OMA.S_mo_513120.losing]
  simp [L10, L12]

private theorem L20 : OMA.S_mo_513120.losing 20 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L15]

private theorem L22 : OMA.S_mo_513120.losing 22 = true := by
  rw [OMA.S_mo_513120.losing]
  simp [L11, L20]

private theorem L24 : OMA.S_mo_513120.losing 24 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L22]

private theorem L26 : OMA.S_mo_513120.losing 26 = true := by
  rw [OMA.S_mo_513120.losing]
  simp [L13, L24]

private theorem L27 : OMA.S_mo_513120.losing 27 = true := by
  rw [OMA.S_mo_513120.losing]
  simp [L24]

private theorem L28 : OMA.S_mo_513120.losing 28 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L26]

private theorem L29 : OMA.S_mo_513120.losing 29 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L0]

private theorem L30 : OMA.S_mo_513120.losing 30 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L27]

private theorem L32 : OMA.S_mo_513120.losing 32 = true := by
  rw [OMA.S_mo_513120.losing]
  simp [L30]

private theorem L33 : OMA.S_mo_513120.losing 33 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L22]

private theorem L34 : OMA.S_mo_513120.losing 34 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L32]

private theorem L35 : OMA.S_mo_513120.losing 35 = true := by
  rw [OMA.S_mo_513120.losing]
  simp [L28, L30]

private theorem L37 : OMA.S_mo_513120.losing 37 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L0]

private theorem L40 : OMA.S_mo_513120.losing 40 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L35]

private theorem L41 : OMA.S_mo_513120.losing 41 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L0]

private theorem L42 : OMA.S_mo_513120.losing 42 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L35]

private theorem L43 : OMA.S_mo_513120.losing 43 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L0]

private theorem L44 : OMA.S_mo_513120.losing 44 = true := by
  rw [OMA.S_mo_513120.losing]
  simp [L33, L42]

private theorem L45 : OMA.S_mo_513120.losing 45 = true := by
  rw [OMA.S_mo_513120.losing]
  simp [L40, L42]

private theorem L46 : OMA.S_mo_513120.losing 46 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L44]

private theorem L47 : OMA.S_mo_513120.losing 47 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L0]

private theorem L48 : OMA.S_mo_513120.losing 48 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L45]

private theorem L49 : OMA.S_mo_513120.losing 49 = true := by
  rw [OMA.S_mo_513120.losing]
  simp [L42]

private theorem L51 : OMA.S_mo_513120.losing 51 = true := by
  rw [OMA.S_mo_513120.losing]
  simp [L34, L48]

private theorem L53 : OMA.S_mo_513120.losing 53 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L0]

private theorem L56 : OMA.S_mo_513120.losing 56 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L49]

private theorem L58 : OMA.S_mo_513120.losing 58 = true := by
  rw [OMA.S_mo_513120.losing]
  simp [L29, L56]

private theorem L60 : OMA.S_mo_513120.losing 60 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L58]

private theorem L61 : OMA.S_mo_513120.losing 61 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L0]

private theorem L63 : OMA.S_mo_513120.losing 63 = true := by
  rw [OMA.S_mo_513120.losing]
  simp [L56, L60]

private theorem L66 : OMA.S_mo_513120.losing 66 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L63]

private theorem L67 : OMA.S_mo_513120.losing 67 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L0]

private theorem L68 : OMA.S_mo_513120.losing 68 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L51]

private theorem L69 : OMA.S_mo_513120.losing 69 = true := by
  rw [OMA.S_mo_513120.losing]
  simp [L46, L66]

private theorem L70 : OMA.S_mo_513120.losing 70 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L63]

private theorem L71 : OMA.S_mo_513120.losing 71 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L0]

private theorem L72 : OMA.S_mo_513120.losing 72 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L69]

private theorem L74 : OMA.S_mo_513120.losing 74 = true := by
  rw [OMA.S_mo_513120.losing]
  simp [L37, L72]

private theorem L75 : OMA.S_mo_513120.losing 75 = true := by
  rw [OMA.S_mo_513120.losing]
  simp [L70, L72]

private theorem L76 : OMA.S_mo_513120.losing 76 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L74]

private theorem L78 : OMA.S_mo_513120.losing 78 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L75]

private theorem L79 : OMA.S_mo_513120.losing 79 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L0]

private theorem L80 : OMA.S_mo_513120.losing 80 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L75]

private theorem L82 : OMA.S_mo_513120.losing 82 = true := by
  rw [OMA.S_mo_513120.losing]
  simp [L41, L80]

private theorem L83 : OMA.S_mo_513120.losing 83 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L0]

private theorem L84 : OMA.S_mo_513120.losing 84 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L82]

private theorem L85 : OMA.S_mo_513120.losing 85 = true := by
  rw [OMA.S_mo_513120.losing]
  simp [L68, L80]

private theorem L86 : OMA.S_mo_513120.losing 86 = true := by
  rw [OMA.S_mo_513120.losing]
  simp [L43, L84]

private theorem L88 : OMA.S_mo_513120.losing 88 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L86]

private theorem L90 : OMA.S_mo_513120.losing 90 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L85]

private theorem L91 : OMA.S_mo_513120.losing 91 = true := by
  rw [OMA.S_mo_513120.losing]
  simp [L78, L84]

private theorem L92 : OMA.S_mo_513120.losing 92 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L69]

private theorem L94 : OMA.S_mo_513120.losing 94 = true := by
  rw [OMA.S_mo_513120.losing]
  simp [L47, L92]

private theorem L95 : OMA.S_mo_513120.losing 95 = true := by
  rw [OMA.S_mo_513120.losing]
  simp [L76, L90]

private theorem L96 : OMA.S_mo_513120.losing 96 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L94]

private theorem L98 : OMA.S_mo_513120.losing 98 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L91]

private theorem L99 : OMA.S_mo_513120.losing 99 = true := by
  rw [OMA.S_mo_513120.losing]
  simp [L88, L96]

private theorem L100 : OMA.S_mo_513120.losing 100 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L95]

private theorem L101 : OMA.S_mo_513120.losing 101 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L0]

private theorem L102 : OMA.S_mo_513120.losing 102 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L99]

private theorem L104 : OMA.S_mo_513120.losing 104 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L91]

private theorem L105 : OMA.S_mo_513120.losing 105 = true := by
  rw [OMA.S_mo_513120.losing]
  simp [L98, L100, L102]

private theorem L106 : OMA.S_mo_513120.losing 106 = true := by
  rw [OMA.S_mo_513120.losing]
  simp [L53, L104]

private theorem L110 : OMA.S_mo_513120.losing 110 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L105]

private theorem L112 : OMA.S_mo_513120.losing 112 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L105]

private theorem L114 : OMA.S_mo_513120.losing 114 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L95]

private theorem L117 : OMA.S_mo_513120.losing 117 = true := by
  rw [OMA.S_mo_513120.losing]
  simp [L104, L114]

private theorem L119 : OMA.S_mo_513120.losing 119 = true := by
  rw [OMA.S_mo_513120.losing]
  simp [L102, L112]

private theorem L120 : OMA.S_mo_513120.losing 120 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L117]

private theorem L121 : OMA.S_mo_513120.losing 121 = true := by
  rw [OMA.S_mo_513120.losing]
  simp [L110]

private theorem L122 : OMA.S_mo_513120.losing 122 = true := by
  rw [OMA.S_mo_513120.losing]
  simp [L61, L120]

private theorem L124 : OMA.S_mo_513120.losing 124 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L122]

private theorem L126 : OMA.S_mo_513120.losing 126 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L119]

private theorem L128 : OMA.S_mo_513120.losing 128 = true := by
  rw [OMA.S_mo_513120.losing]
  simp [L126]

private theorem L130 : OMA.S_mo_513120.losing 130 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L128]

private theorem L132 : OMA.S_mo_513120.losing 132 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L121]

private theorem L134 : OMA.S_mo_513120.losing 134 = true := by
  rw [OMA.S_mo_513120.losing]
  simp [L67, L132]

private theorem L135 : OMA.S_mo_513120.losing 135 = true := by
  rw [OMA.S_mo_513120.losing]
  simp [L130, L132]

private theorem L136 : OMA.S_mo_513120.losing 136 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L134]

private theorem L138 : OMA.S_mo_513120.losing 138 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L135]

private theorem L140 : OMA.S_mo_513120.losing 140 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L135]

private theorem L141 : OMA.S_mo_513120.losing 141 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L94]

private theorem L142 : OMA.S_mo_513120.losing 142 = true := by
  rw [OMA.S_mo_513120.losing]
  simp [L71, L140]

private theorem L144 : OMA.S_mo_513120.losing 144 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L142]

private theorem L147 : OMA.S_mo_513120.losing 147 = true := by
  rw [OMA.S_mo_513120.losing]
  simp [L140, L144]

private theorem L150 : OMA.S_mo_513120.losing 150 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L147]

private theorem L153 : OMA.S_mo_513120.losing 153 = true := by
  rw [OMA.S_mo_513120.losing]
  simp [L136, L150]

private theorem L154 : OMA.S_mo_513120.losing 154 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L147]

private theorem L155 : OMA.S_mo_513120.losing 155 = true := by
  rw [OMA.S_mo_513120.losing]
  simp [L124, L150]

private theorem L156 : OMA.S_mo_513120.losing 156 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L153]

private theorem L158 : OMA.S_mo_513120.losing 158 = true := by
  rw [OMA.S_mo_513120.losing]
  simp [L79, L156]

private theorem L159 : OMA.S_mo_513120.losing 159 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L106]

private theorem L160 : OMA.S_mo_513120.losing 160 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L158]

private theorem L161 : OMA.S_mo_513120.losing 161 = true := by
  rw [OMA.S_mo_513120.losing]
  simp [L138, L154]

private theorem L162 : OMA.S_mo_513120.losing 162 = true := by
  rw [OMA.S_mo_513120.losing]
  simp [L159, L160]

private theorem L164 : OMA.S_mo_513120.losing 164 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L162]

private theorem L166 : OMA.S_mo_513120.losing 166 = true := by
  rw [OMA.S_mo_513120.losing]
  simp [L83, L164]

private theorem L168 : OMA.S_mo_513120.losing 168 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L166]

private theorem L170 : OMA.S_mo_513120.losing 170 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L153]

private theorem L175 : OMA.S_mo_513120.losing 175 = true := by
  rw [OMA.S_mo_513120.losing]
  simp [L168, L170]

private theorem L182 : OMA.S_mo_513120.losing 182 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L175]

private theorem L184 : OMA.S_mo_513120.losing 184 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L161]

private theorem L186 : OMA.S_mo_513120.losing 186 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L155]

private theorem L188 : OMA.S_mo_513120.losing 188 = true := by
  rw [OMA.S_mo_513120.losing]
  simp [L141, L186]

private theorem L189 : OMA.S_mo_513120.losing 189 = true := by
  rw [OMA.S_mo_513120.losing]
  simp [L182, L186]

private theorem L190 : OMA.S_mo_513120.losing 190 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L188]

private theorem L192 : OMA.S_mo_513120.losing 192 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L189]

private theorem L195 : OMA.S_mo_513120.losing 195 = true := by
  rw [OMA.S_mo_513120.losing]
  simp [L182, L190, L192]

private theorem L200 : OMA.S_mo_513120.losing 200 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L195]

private theorem L202 : OMA.S_mo_513120.losing 202 = true := by
  rw [OMA.S_mo_513120.losing]
  simp [L101, L200]

private theorem L204 : OMA.S_mo_513120.losing 204 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L202]

private theorem L207 : OMA.S_mo_513120.losing 207 = true := by
  rw [OMA.S_mo_513120.losing]
  simp [L184, L204]

private theorem L210 : OMA.S_mo_513120.losing 210 = false := by
  rw [OMA.S_mo_513120.losing]
  simp [L207]

theorem OMA.solution : OMA.R_mo_513120_R3_H4_R1.H1 := by
  intro n h1 h2 h3 _
  interval_cases n
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · exact L210
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
  · exact absurd h2 (by decide)
  · simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat] at h3; revert h3; decide
