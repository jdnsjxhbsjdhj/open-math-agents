import OMAReductions.R_oeis_a095189_R1_H1_R1

-- Reduction oeis-a095189.R1.H1.R1.H1.R1 of step oeis-a095189.R1.H1.R1.H1
-- Credit: @MonMothma1ABY

/-!
Prime decimal prefixes of n^(1/n) for the 151 even indices from 10 through 310.

The candidates are from Robert G. Wilson v's table, dated October 11, 2014.
https://oeis.org/A095189/a095189.txt
The length k includes the initial fractional zero for every even n from
40 to 310. The kernel checks both power inequalities for every entry.
Only existence of a prime prefix is needed, with no minimality assertion.

The theorem certified proves 146 cases without hypotheses. Primality of
the 5 remaining specific integers is left open. Fixing these prefixes
gives sufficient conditions. A different prime prefix could also work.
-/

namespace OMA.R_oeis_a095189_R1_H1_R1_H1_R1

/-- The 3932-place prefix at 24. The lemma prefix24_iff below identifies
this condition with primality of one explicit decimal integer. -/
def H1 : Prop :=
  ∀ p : ℕ, (10^3932+p)^24 ≤ 24*(10^3932)^24 →
    24*(10^3932)^24 < (10^3932+p+1)^24 → p.Prime

/-- Primality for n = 96 (k = 265). -/
def H2 : Prop :=
  Nat.Prime 486936992226303560672557526663294579270473325217243964423148649103235711242436501116154023330536210503882777013633765692021879519959200818382810066325797391867301877988477732009595695168300809349968135860463477987812892610656145779513280838906174476263139212569221

/-- Primality for n = 38 (k = 166), n = 42 (k = 137), n = 46 (k = 163). -/
def H3 : Prop :=
  Nat.Prime 1004574440337318317673675132851455787957032573343494624345483072879620594542724339240122315436588750116404933578781547109425854888195460912926882764086636918781939509 ∧
  Nat.Prime 9307205793482361868278473185562578624290042873693656213591397426929043728915604427539022042542567717448259981276435243975443781837407573 ∧
  Nat.Prime 867931924541745247514770795616144399666527067895314817650720379447802701010678396763396908034017947781756789744421009430978669145913428797989831708161932188512499

-- Lucas certificates adapted from our harmonic-number reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mse-2931716.R1.H1.R1.lean
-- Original smaller-case certificate method by @chaselario.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mse-2931716.R1.lean (via LTS Wiki)
-- Credit: @chaselario
-- Here each certificate has its own bit count and uses a local recursion.
lemma prime_member (q : ℕ) (hq : q.Prime) (fs : List ℕ) (hp : ∀ x ∈ fs, Nat.Prime x)
    (hd : q ∣ fs.prod) : q ∈ fs := by
  induction fs with
  | nil => exact (hq.ne_one (Nat.eq_one_of_dvd_one hd)).elim
  | cons x xs ih =>
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq
        (hp x List.mem_cons_self)).mp h))
    · exact List.mem_cons_of_mem _ (ih (fun y hy => hp y (List.mem_cons_of_mem _ hy)) h)

private lemma cert (p a b : ℕ) (fs : List ℕ)
    (hp : 1 < p) (hb : p-1 < 2^b) (hf : p-1 = fs.prod) (hpfs : ∀ q ∈ fs, Nat.Prime q) :
    let f := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
      (fun _ g e => (g (e/2)^2 * a^(e%2)) % p)
    f b (p-1) = 1 →
    (∀ q ∈ fs, f b ((p-1)/q) % p ≠ 1) →
    p.Prime := by
  intro f hfull hsub
  have hpow : ∀ k e : ℕ, e < 2^k → (f k e : ZMod p) = (a : ZMod p)^e := by
    intro k
    induction k with
    | zero =>
      intro e he
      have he0 : e = 0 := by omega
      subst e
      change ((1 : ℕ) : ZMod p) = (a : ZMod p)^0
      simp
    | succ k ih =>
      intro e he
      change (((f k (e/2)^2 * a^(e%2)) % p : ℕ) : ZMod p) = _
      rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
        ih (e/2) (by rw [pow_succ] at he; omega), ← pow_mul, ← pow_add,
        show e/2 * 2 + e%2 = e by omega]
  apply lucas_primality p (a : ZMod p)
  · rw [← hpow b _ hb, hfull, Nat.cast_one]
  · intro q hq hdiv he
    rw [hf] at hdiv
    have : NeZero p := ⟨by omega⟩
    apply hsub q (prime_member q hq fs hpfs hdiv)
    rw [← ZMod.val_natCast, hpow b _ ((Nat.div_le_self _ _).trans_lt hb), he]
    rw [← Nat.cast_one (R := ZMod p), ZMod.val_natCast, Nat.mod_eq_of_lt hp]

set_option maxRecDepth 4096 in
private lemma prime1 : Nat.Prime 12637 := by
  apply cert 12637 2 14 [2, 2, 3, 3, 3, 3, 3, 13]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime2 : Nat.Prime 6883 := by
  apply cert 6883 2 13 [2, 3, 31, 37]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime3 : Nat.Prime 6553 := by
  apply cert 6553 10 13 [2, 2, 2, 3, 3, 7, 13]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime4 : Nat.Prime 6257 := by
  apply cert 6257 3 13 [2, 2, 2, 2, 17, 23]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime5 : Nat.Prime 1877 := by
  apply cert 1877 2 11 [2, 2, 7, 67]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime6 : Nat.Prime 1867 := by
  apply cert 1867 2 11 [2, 3, 311]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime7 : Nat.Prime 120049 := by
  apply cert 120049 7 17 [2, 2, 2, 2, 3, 41, 61]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime8 : Nat.Prime 6343 := by
  apply cert 6343 3 13 [2, 3, 7, 151]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime9 : Nat.Prime 456697 := by
  apply cert 456697 5 19 [2, 2, 2, 3, 3, 6343]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime8]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime10 : Nat.Prime 44089 := by
  apply cert 44089 13 16 [2, 2, 2, 3, 11, 167]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime11 : Nat.Prime 64017229 := by
  apply cert 64017229 2 26 [2, 2, 3, 11, 11, 44089]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime10]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime12 : Nat.Prime 2797 := by
  apply cert 2797 2 12 [2, 2, 3, 233]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime13 : Nat.Prime 10501 := by
  apply cert 10501 2 14 [2, 2, 3, 5, 5, 5, 7]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime14 : Nat.Prime 49520006743 := by
  apply cert 49520006743 3 36 [2, 3, 281, 2797, 10501]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime12, prime13]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime15 : Nat.Prime 154543 := by
  apply cert 154543 3 18 [2, 3, 43, 599]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime16 : Nat.Prime 927259 := by
  apply cert 927259 2 20 [2, 3, 154543]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime15]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime17 : Nat.Prime 5752714837 := by
  apply cert 5752714837 2 33 [2, 2, 3, 11, 47, 927259]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime16]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime18 : Nat.Prime 1898395896211 := by
  apply cert 1898395896211 2 41 [2, 3, 5, 11, 5752714837]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime17]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime19 : Nat.Prime 455659 := by
  apply cert 455659 2 19 [2, 3, 7, 19, 571]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime20 : Nat.Prime 246055861 := by
  apply cert 246055861 2 28 [2, 2, 3, 3, 3, 5, 455659]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime19]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime21 : Nat.Prime 1476335167 := by
  apply cert 1476335167 3 31 [2, 3, 246055861]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime20]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime22 : Nat.Prime 189207115002721 := by
  apply cert 189207115002721 22 48 [2, 2, 2, 2, 2, 3, 3, 5, 89, 1476335167]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime21]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime23 : Nat.Prime 8101 := by
  apply cert 8101 6 13 [2, 2, 3, 3, 3, 3, 5, 5]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime24 : Nat.Prime 24061 := by
  apply cert 24061 10 15 [2, 2, 3, 5, 401]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime25 : Nat.Prime 43661 := by
  apply cert 43661 2 16 [2, 2, 5, 37, 59]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime26 : Nat.Prime 87323 := by
  apply cert 87323 2 17 [2, 43661]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime25]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime27 : Nat.Prime 1205057401 := by
  apply cert 1205057401 19 31 [2, 2, 2, 3, 5, 5, 23, 87323]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime26]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime28 : Nat.Prime 424206955939261367167 := by
  apply cert 424206955939261367167 5 69 [2, 3, 7, 43, 8101, 24061, 1205057401]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime23, prime24, prime27]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime29 : Nat.Prime 2801 := by
  apply cert 2801 3 12 [2, 2, 2, 2, 5, 5, 7]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime30 : Nat.Prime 2106353 := by
  apply cert 2106353 3 22 [2, 2, 2, 2, 47, 2801]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime29]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime31 : Nat.Prime 4212707 := by
  apply cert 4212707 2 23 [2, 2106353]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime30]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime32 : Nat.Prime 77929 := by
  apply cert 77929 14 17 [2, 2, 2, 3, 17, 191]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime33 : Nat.Prime 2337871 := by
  apply cert 2337871 3 22 [2, 3, 5, 77929]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime32]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime34 : Nat.Prime 378735103 := by
  apply cert 378735103 3 29 [2, 3, 3, 3, 3, 2337871]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime33]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime35 : Nat.Prime 156796332643 := by
  apply cert 156796332643 3 38 [2, 3, 3, 23, 378735103]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime34]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime36 : Nat.Prime 4070229043909085731363 := by
  apply cert 4070229043909085731363 3 72 [2, 3, 13, 79, 4212707, 156796332643]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime31, prime35]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime37 : Nat.Prime 2027 := by
  apply cert 2027 2 11 [2, 1013]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime38 : Nat.Prime 1709 := by
  apply cert 1709 3 11 [2, 2, 7, 61]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime39 : Nat.Prime 35141 := by
  apply cert 35141 2 16 [2, 2, 5, 7, 251]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime40 : Nat.Prime 20733191 := by
  apply cert 20733191 13 25 [2, 5, 59, 35141]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime39]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime41 : Nat.Prime 1225628280063211 := by
  apply cert 1225628280063211 10 51 [2, 3, 5, 1153, 1709, 20733191]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime38, prime40]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime42 : Nat.Prime 188805519103250404714607 := by
  apply cert 188805519103250404714607 5 78 [2, 13, 37, 79, 2027, 1225628280063211]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime37, prime41]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime43 : Nat.Prime 350881 := by
  apply cert 350881 13 19 [2, 2, 2, 2, 2, 3, 5, 17, 43]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime44 : Nat.Prime 452807 := by
  apply cert 452807 5 19 [2, 29, 37, 211]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime45 : Nat.Prime 17206667 := by
  apply cert 17206667 2 25 [2, 19, 452807]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime44]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime46 : Nat.Prime 186298579582373 := by
  apply cert 186298579582373 2 48 [2, 2, 41, 107, 617, 17206667]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime45]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime47 : Nat.Prime 223759 := by
  apply cert 223759 3 18 [2, 3, 3, 31, 401]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime48 : Nat.Prime 26315863043186081 := by
  apply cert 26315863043186081 15 55 [2, 2, 2, 2, 2, 5, 7, 13, 83, 307, 317, 223759]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime47]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime49 : Nat.Prime 52631726086372163 := by
  apply cert 52631726086372163 2 56 [2, 26315863043186081]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime48]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime50 : Nat.Prime 16101371187393564705001865326271356900921 := by
  apply cert 16101371187393564705001865326271356900921 7 134 [2, 2, 2, 3, 3, 5, 13, 350881, 186298579582373, 52631726086372163]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime43, prime46, prime49]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime51 : Nat.Prime 96608227124361388230011191957628141405527 := by
  apply cert 96608227124361388230011191957628141405527 3 137 [2, 3, 16101371187393564705001865326271356900921]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime50]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime52 : Nat.Prime 5521 := by
  apply cert 5521 11 13 [2, 2, 2, 2, 3, 5, 23]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime53 : Nat.Prime 55802569 := by
  apply cert 55802569 23 26 [2, 2, 2, 3, 17, 233, 587]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime54 : Nat.Prime 9221 := by
  apply cert 9221 2 14 [2, 2, 5, 461]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime55 : Nat.Prime 18443 := by
  apply cert 18443 2 15 [2, 9221]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime54]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime56 : Nat.Prime 221317 := by
  apply cert 221317 5 18 [2, 2, 3, 18443]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime55]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime57 : Nat.Prime 99592651 := by
  apply cert 99592651 3 27 [2, 3, 3, 5, 5, 221317]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime56]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime58 : Nat.Prime 2239 := by
  apply cert 2239 3 12 [2, 3, 373]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime59 : Nat.Prime 2267 := by
  apply cert 2267 2 12 [2, 11, 103]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime60 : Nat.Prime 154157 := by
  apply cert 154157 2 18 [2, 2, 17, 2267]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime59]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime61 : Nat.Prime 11045040737 := by
  apply cert 11045040737 3 34 [2, 2, 2, 2, 2, 2239, 154157]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime58, prime60]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime62 : Nat.Prime 1281224725493 := by
  apply cert 1281224725493 2 41 [2, 2, 29, 11045040737]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime61]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime63 : Nat.Prime 161873 := by
  apply cert 161873 3 18 [2, 2, 2, 2, 67, 151]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime64 : Nat.Prime 472331 := by
  apply cert 472331 2 19 [2, 5, 149, 317]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime65 : Nat.Prime 4893288701633 := by
  apply cert 4893288701633 3 43 [2, 2, 2, 2, 2, 2, 161873, 472331]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime63, prime64]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime66 : Nat.Prime 205518125468587 := by
  apply cert 205518125468587 5 48 [2, 3, 7, 4893288701633]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime65]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime67 : Nat.Prime 16158634964154228180872122424567684345543663819 := by
  apply cert 16158634964154228180872122424567684345543663819 2 154 [2, 5521, 55802569, 99592651, 1281224725493, 205518125468587]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime52, prime53, prime57, prime62, prime66]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime68 : Nat.Prime 3541 := by
  apply cert 3541 7 12 [2, 2, 3, 5, 59]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime69 : Nat.Prime 1931 := by
  apply cert 1931 2 11 [2, 5, 193]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime70 : Nat.Prime 319819 := by
  apply cert 319819 3 19 [2, 3, 151, 353]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime71 : Nat.Prime 1235140979 := by
  apply cert 1235140979 2 31 [2, 1931, 319819]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime69, prime70]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime72 : Nat.Prime 20681 := by
  apply cert 20681 3 15 [2, 2, 2, 5, 11, 47]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime73 : Nat.Prime 14249 := by
  apply cert 14249 3 14 [2, 2, 2, 13, 137]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime74 : Nat.Prime 28499 := by
  apply cert 28499 2 15 [2, 14249]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime73]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime75 : Nat.Prime 56999 := by
  apply cert 56999 13 16 [2, 28499]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime74]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime76 : Nat.Prime 1779301 := by
  apply cert 1779301 2 21 [2, 2, 3, 3, 3, 5, 5, 659]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime77 : Nat.Prime 54273756421 := by
  apply cert 54273756421 2 36 [2, 2, 3, 3, 5, 13, 23, 53, 53, 359]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime78 : Nat.Prime 452154976254885104780590496029 := by
  apply cert 452154976254885104780590496029 2 99 [2, 2, 3, 331, 20681, 56999, 1779301, 54273756421]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime72, prime75, prime76, prime77]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime79 : Nat.Prime 913353052034867911656792801978581 := by
  apply cert 913353052034867911656792801978581 2 110 [2, 2, 5, 101, 452154976254885104780590496029]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime78]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime80 : Nat.Prime 813826568002933026451784941535888567278761417037553 := by
  apply cert 813826568002933026451784941535888567278761417037553 3 170 [2, 2, 2, 2, 7, 17, 107, 3541, 1235140979, 913353052034867911656792801978581]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime68, prime71, prime79]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime81 : Nat.Prime 16273 := by
  apply cert 16273 7 14 [2, 2, 2, 2, 3, 3, 113]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime82 : Nat.Prime 116113 := by
  apply cert 116113 11 17 [2, 2, 2, 2, 3, 41, 59]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime83 : Nat.Prime 134047 := by
  apply cert 134047 6 18 [2, 3, 3, 11, 677]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime84 : Nat.Prime 2063 := by
  apply cert 2063 5 12 [2, 1031]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime85 : Nat.Prime 53639 := by
  apply cert 53639 11 16 [2, 13, 2063]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime84]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime86 : Nat.Prime 9507083639 := by
  apply cert 9507083639 7 34 [2, 13, 17, 401, 53639]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime85]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime87 : Nat.Prime 4091 := by
  apply cert 4091 2 12 [2, 5, 409]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime88 : Nat.Prime 7669 := by
  apply cert 7669 2 13 [2, 2, 3, 3, 3, 71]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime89 : Nat.Prime 30677 := by
  apply cert 30677 2 15 [2, 2, 7669]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime88]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime90 : Nat.Prime 501998429 := by
  apply cert 501998429 2 29 [2, 2, 4091, 30677]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime87, prime89]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime91 : Nat.Prime 340175219424419 := by
  apply cert 340175219424419 2 49 [2, 7, 97, 499, 501998429]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime90]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime92 : Nat.Prime 1951 := by
  apply cert 1951 3 11 [2, 3, 5, 5, 13]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime93 : Nat.Prime 45137 := by
  apply cert 45137 3 16 [2, 2, 2, 2, 7, 13, 31]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime94 : Nat.Prime 2753 := by
  apply cert 2753 3 12 [2, 2, 2, 2, 2, 2, 43]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime95 : Nat.Prime 77863 := by
  apply cert 77863 5 17 [2, 3, 19, 683]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime96 : Nat.Prime 428713679 := by
  apply cert 428713679 7 29 [2, 2753, 77863]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime94, prime95]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime97 : Nat.Prime 857427359 := by
  apply cert 857427359 23 30 [2, 428713679]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime96]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime98 : Nat.Prime 200638002007 := by
  apply cert 200638002007 3 38 [2, 3, 3, 13, 857427359]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime97]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime99 : Nat.Prime 1203828012043 := by
  apply cert 1203828012043 3 41 [2, 3, 200638002007]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime98]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime100 : Nat.Prime 204178819046097655628767 := by
  apply cert 204178819046097655628767 5 78 [2, 3, 3, 107, 1951, 45137, 1203828012043]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime92, prime93, prime99]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime101 : Nat.Prime 10466507859749529427097279178037071620105358595838865313505336739781 := by
  apply cert 10466507859749529427097279178037071620105358595838865313505336739781 6 223 [2, 2, 3, 5, 7, 149, 16273, 116113, 134047, 9507083639, 340175219424419, 204178819046097655628767]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime81, prime82, prime83, prime86, prime91, prime100]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime102 : Nat.Prime 503431 := by
  apply cert 503431 3 19 [2, 3, 5, 97, 173]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime103 : Nat.Prime 35240171 := by
  apply cert 35240171 2 26 [2, 5, 7, 503431]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime102]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime104 : Nat.Prime 157523564371 := by
  apply cert 157523564371 2 38 [2, 3, 5, 149, 35240171]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime103]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime105 : Nat.Prime 19847969110747 := by
  apply cert 19847969110747 2 45 [2, 3, 3, 7, 157523564371]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime104]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime106 : Nat.Prime 2909 := by
  apply cert 2909 2 12 [2, 2, 727]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime107 : Nat.Prime 12413 := by
  apply cert 12413 2 14 [2, 2, 29, 107]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime108 : Nat.Prime 361094171 := by
  apply cert 361094171 2 29 [2, 5, 2909, 12413]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime106, prime107]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime109 : Nat.Prime 324883647532121 := by
  apply cert 324883647532121 3 49 [2, 2, 2, 5, 83, 271, 361094171]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime108]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime110 : Nat.Prime 12853 := by
  apply cert 12853 5 14 [2, 2, 3, 3, 3, 7, 17]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime111 : Nat.Prime 139403639 := by
  apply cert 139403639 7 28 [2, 11, 17, 29, 12853]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime110]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime112 : Nat.Prime 19516509461 := by
  apply cert 19516509461 2 35 [2, 2, 5, 7, 139403639]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime111]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime113 : Nat.Prime 1559 := by
  apply cert 1559 19 11 [2, 19, 41]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime114 : Nat.Prime 208907 := by
  apply cert 208907 2 18 [2, 67, 1559]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime113]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime115 : Nat.Prime 3760327 := by
  apply cert 3760327 3 22 [2, 3, 3, 208907]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime114]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime116 : Nat.Prime 2011 := by
  apply cert 2011 3 11 [2, 3, 5, 67]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime117 : Nat.Prime 4729 := by
  apply cert 4729 17 13 [2, 2, 2, 3, 197]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime118 : Nat.Prime 20199280357 := by
  apply cert 20199280357 6 35 [2, 2, 3, 3, 59, 2011, 4729]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime116, prime117]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime119 : Nat.Prime 1623289 := by
  apply cert 1623289 7 21 [2, 2, 2, 3, 239, 283]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime120 : Nat.Prime 1583 := by
  apply cert 1583 5 11 [2, 7, 113]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime121 : Nat.Prime 1798289 := by
  apply cert 1798289 3 21 [2, 2, 2, 2, 71, 1583]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime120]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime122 : Nat.Prime 268561133231933 := by
  apply cert 268561133231933 2 48 [2, 2, 23, 1623289, 1798289]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime119, prime121]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime123 : Nat.Prime 336333980635017538666485023 := by
  apply cert 336333980635017538666485023 5 89 [2, 31, 20199280357, 268561133231933]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime118, prime122]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime124 : Nat.Prime 366770467035806742875127011853931091 := by
  apply cert 366770467035806742875127011853931091 2 119 [2, 5, 29, 3760327, 336333980635017538666485023]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime115, prime123]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime125 : Nat.Prime 558330184613737452001020832137064612428397052179 := by
  apply cert 558330184613737452001020832137064612428397052179 3 159 [2, 3, 13, 19516509461, 366770467035806742875127011853931091]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime112, prime124]
  norm_num

set_option maxRecDepth 4096 in
private lemma prime126 : Nat.Prime 15085130035827878542455979623747888891433345604817588712723282399687865427853871 := by
  apply cert 15085130035827878542455979623747888891433345604817588712723282399687865427853871 13 264 [2, 5, 419, 19847969110747, 324883647532121, 558330184613737452001020832137064612428397052179]
    (by decide) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons, prime105, prime109, prime125]
  norm_num

private lemma witness (n k p : ℕ)
    (hp : Nat.Prime p)
    (h : 1 ≤ k ∧ (10 ^ k + p) ^ n ≤ n * (10 ^ k) ^ n ∧
      n * (10 ^ k) ^ n < (10 ^ k + p + 1) ^ n) :
    ∃ k p : ℕ, 1 ≤ k ∧ p.Prime ∧
      (10 ^ k + p) ^ n ≤ n * (10 ^ k) ^ n ∧
      n * (10 ^ k) ^ n < (10 ^ k + p + 1) ^ n :=
  ⟨k, p, h.1, hp, h.2⟩

/-- The 3932-place bracket has exactly the specified integer in it.
In particular, the first hypothesis has no hidden existence condition. -/
theorem prefix24_iff : H1 ↔ Nat.Prime 14158644063216342446082936519727767616085168320554146911683103870580376165995325891248434465096772772875835130631280635726324811236199700409195444677144989596998575136414266116109083044138013249662840398561531539833905778464329482498081706859303843273665130002243667303624830525345323946020898589977124680045616377861352390963834570905004825941073897114341513672386559106623082862289657360708528870818198887282951537671992535296874484230657498268197456952644872982855037697469042819973956166824689653903296928784690923290094879268297053726119431614399435667096506983540238852752829095772545044641416914132019203114989448270804704687147875249196460782993765520159258684120968803465722462020965997530829204744104788705696542209294228884024229842390782162857590230670414463405102226599211081193600327611756067042524635517313761586976381191695987079211443943702973169067091724305860523105567141541244684698959043389519576052537023749668851232793835343718642119982866992933129962185800244250793114932276181341819852072458776332659756147999298580048775701071792084878184687786101704359094643789037637428919973355396307517315638913885871791511882984402212619531180742202217454862438600929323319077046840489628632691111545190649413295189538606171937049646312699313342590454849407126501776188499217459274725646393091995477395371339467866389798967299606323252361832790697470491709979759482617009750774123011276165932209890519934415996005884763855915193955957042655995030757952460207271104443401827486793239484891622580136361442003030084816106648796242095288044938546597331708706407097721176706579642267557143873631588412174046655925026517984087685645930398506900549649509605012805302543567522333762696906976598374947473673433249983148791166738539391924018972256203980467763237923712222130800034371543446698336878267031969235322928097860197123436244131118747333183977538678048502233413431054866529630887413884194397281480936374206507163124915980272398243585880424691260737432789848363679696869878175913695044521806175234104217156978586371394318403240159744592131791925952006881291101763423439493174016572732511046514143597128768772986284706805677634430239516659691744370706243354013374533599831108436287455627034245504547967336125591653310320522868847428917719674440345326289664387921758897229560520290434031465555314732486109262958515727355615849007386898320676797718896280124587572765099337497260586510565141415148854854862209206044133284786397550984472430373019582507297440941441495117004578199399032445332118474660004844162217015182828711866429471754200567147195060874099788087657519286696994814690014847172254133591244923976211071934563411798765622800765483003866459690940481170400069854237341815254751040465915464710916549042050188620457697882007614752659966442045869481285771466898238887427117862214251394139811880360784979427536228015406040401418474080117891292860570455188106487186570697967537149751037657086333680411784510141696642158946830710246631600904673878117408939688868082210213405487998029688227423884325195073400457685387851188760592421397450951281734334989605588279557201735719093877570949780968169498323861508012813958252005759546348082924739915305987941431607476319383958513764010610291427896602226244845453747934894509120691866151565099791966195245378515285098725255267215055626370700918481123115340479135881344882254102426237303616993316112567183488333707896373431788950497716235253742451750970410619257545131435604084479607695257611476990359564207895172904210876887526705777069721240096627130679530251484238121106846312731214919278775369449776955843507000315641528084235613811298489351367532124035512164206986639319801602558558177840438349899990931027409788256215824307752029676098920046531399417420929535382704181613750094354703270410470506564713698643702969487953674573694461830088566901410156103735140291638066179705174390913735023877216854020324438620361031244353376678800331313130907085628579397843625237597146601 := by
  let a : ℕ := 14158644063216342446082936519727767616085168320554146911683103870580376165995325891248434465096772772875835130631280635726324811236199700409195444677144989596998575136414266116109083044138013249662840398561531539833905778464329482498081706859303843273665130002243667303624830525345323946020898589977124680045616377861352390963834570905004825941073897114341513672386559106623082862289657360708528870818198887282951537671992535296874484230657498268197456952644872982855037697469042819973956166824689653903296928784690923290094879268297053726119431614399435667096506983540238852752829095772545044641416914132019203114989448270804704687147875249196460782993765520159258684120968803465722462020965997530829204744104788705696542209294228884024229842390782162857590230670414463405102226599211081193600327611756067042524635517313761586976381191695987079211443943702973169067091724305860523105567141541244684698959043389519576052537023749668851232793835343718642119982866992933129962185800244250793114932276181341819852072458776332659756147999298580048775701071792084878184687786101704359094643789037637428919973355396307517315638913885871791511882984402212619531180742202217454862438600929323319077046840489628632691111545190649413295189538606171937049646312699313342590454849407126501776188499217459274725646393091995477395371339467866389798967299606323252361832790697470491709979759482617009750774123011276165932209890519934415996005884763855915193955957042655995030757952460207271104443401827486793239484891622580136361442003030084816106648796242095288044938546597331708706407097721176706579642267557143873631588412174046655925026517984087685645930398506900549649509605012805302543567522333762696906976598374947473673433249983148791166738539391924018972256203980467763237923712222130800034371543446698336878267031969235322928097860197123436244131118747333183977538678048502233413431054866529630887413884194397281480936374206507163124915980272398243585880424691260737432789848363679696869878175913695044521806175234104217156978586371394318403240159744592131791925952006881291101763423439493174016572732511046514143597128768772986284706805677634430239516659691744370706243354013374533599831108436287455627034245504547967336125591653310320522868847428917719674440345326289664387921758897229560520290434031465555314732486109262958515727355615849007386898320676797718896280124587572765099337497260586510565141415148854854862209206044133284786397550984472430373019582507297440941441495117004578199399032445332118474660004844162217015182828711866429471754200567147195060874099788087657519286696994814690014847172254133591244923976211071934563411798765622800765483003866459690940481170400069854237341815254751040465915464710916549042050188620457697882007614752659966442045869481285771466898238887427117862214251394139811880360784979427536228015406040401418474080117891292860570455188106487186570697967537149751037657086333680411784510141696642158946830710246631600904673878117408939688868082210213405487998029688227423884325195073400457685387851188760592421397450951281734334989605588279557201735719093877570949780968169498323861508012813958252005759546348082924739915305987941431607476319383958513764010610291427896602226244845453747934894509120691866151565099791966195245378515285098725255267215055626370700918481123115340479135881344882254102426237303616993316112567183488333707896373431788950497716235253742451750970410619257545131435604084479607695257611476990359564207895172904210876887526705777069721240096627130679530251484238121106846312731214919278775369449776955843507000315641528084235613811298489351367532124035512164206986639319801602558558177840438349899990931027409788256215824307752029676098920046531399417420929535382704181613750094354703270410470506564713698643702969487953674573694461830088566901410156103735140291638066179705174390913735023877216854020324438620361031244353376678800331313130907085628579397843625237597146601
  have h : (10^3932+a)^24 ≤ 24*(10^3932)^24 ∧
      24*(10^3932)^24 < (10^3932+a+1)^24 := by
    unfold a
    decide +kernel
  constructor
  · exact fun H => H a h.1 h.2
  · intro ha p hp hq
    have heq : p = a := by
      rcases lt_trichotomy p a with hl | he | hg
      · have hle := Nat.pow_le_pow_left (show 10^3932+p+1 ≤ 10^3932+a by omega) 24
        exact (hq.not_ge (hle.trans h.1)).elim
      · exact he
      · have hle := Nat.pow_le_pow_left (show 10^3932+a+1 ≤ 10^3932+p by omega) 24
        exact (h.2.not_ge (hle.trans hp)).elim
    rw [heq]
    exact ha

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private lemma cases1 : ∀ n ∈ ([10, 12, 14, 16, 18, 20, 22, 26, 28, 30, 32, 34, 36, 40, 44, 48, 50, 52, 54, 56] : List ℕ),
    ∃ k p : ℕ, 1 ≤ k ∧ p.Prime ∧
      (10 ^ k + p) ^ n ≤ n * (10 ^ k) ^ n ∧
      n * (10 ^ k) ^ n < (10 ^ k + p + 1) ^ n := by
  simp only [List.forall_mem_cons]
  exact ⟨witness 10 1 2 (by norm_num) (by decide +kernel),
    witness 12 1 2 (by norm_num) (by decide +kernel),
    witness 14 1 2 (by norm_num) (by decide +kernel),
    witness 16 15 189207115002721 prime22 (by decide +kernel),
    witness 18 2 17 (by norm_num) (by decide +kernel),
    witness 20 47 16158634964154228180872122424567684345543663819 prime67 (by decide +kernel),
    witness 22 80 15085130035827878542455979623747888891433345604817588712723282399687865427853871 prime126 (by decide +kernel),
    witness 26 2 13 (by norm_num) (by decide +kernel),
    witness 28 5 12637 prime1 (by decide +kernel),
    witness 30 6 120049 prime7 (by decide +kernel),
    witness 32 2 11 (by norm_num) (by decide +kernel),
    witness 34 3 109 (by norm_num) (by decide +kernel),
    witness 36 68 10466507859749529427097279178037071620105358595838865313505336739781 prime101 (by decide +kernel),
    witness 40 42 96608227124361388230011191957628141405527 prime51 (by decide +kernel),
    witness 44 3 89 (by norm_num) (by decide +kernel),
    witness 48 3 83 (by norm_num) (by decide +kernel),
    witness 50 52 813826568002933026451784941535888567278761417037553 prime80 (by decide +kernel),
    witness 52 2 7 (by norm_num) (by decide +kernel),
    witness 54 2 7 (by norm_num) (by decide +kernel),
    witness 56 2 7 (by norm_num) (by decide +kernel),
    by simp⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private lemma cases2 : ∀ n ∈ ([58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 98] : List ℕ),
    ∃ k p : ℕ, 1 ≤ k ∧ p.Prime ∧
      (10 ^ k + p) ^ n ≤ n * (10 ^ k) ^ n ∧
      n * (10 ^ k) ^ n < (10 ^ k + p + 1) ^ n := by
  simp only [List.forall_mem_cons]
  exact ⟨witness 58 2 7 (by norm_num) (by decide +kernel),
    witness 60 2 7 (by norm_num) (by decide +kernel),
    witness 62 5 6883 prime2 (by decide +kernel),
    witness 64 3 67 (by norm_num) (by decide +kernel),
    witness 66 5 6553 prime3 (by decide +kernel),
    witness 68 9 64017229 prime11 (by decide +kernel),
    witness 70 5 6257 prime4 (by decide +kernel),
    witness 72 3 61 (by norm_num) (by decide +kernel),
    witness 74 2 5 (by norm_num) (by decide +kernel),
    witness 76 2 5 (by norm_num) (by decide +kernel),
    witness 78 2 5 (by norm_num) (by decide +kernel),
    witness 80 2 5 (by norm_num) (by decide +kernel),
    witness 82 2 5 (by norm_num) (by decide +kernel),
    witness 84 2 5 (by norm_num) (by decide +kernel),
    witness 86 2 5 (by norm_num) (by decide +kernel),
    witness 88 2 5 (by norm_num) (by decide +kernel),
    witness 90 2 5 (by norm_num) (by decide +kernel),
    witness 92 2 5 (by norm_num) (by decide +kernel),
    witness 94 12 49520006743 prime14 (by decide +kernel),
    witness 98 3 47 (by norm_num) (by decide +kernel),
    by simp⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private lemma cases3 : ∀ n ∈ ([100, 102, 104, 106, 108, 110, 112, 114, 116, 118, 120, 122, 124, 126, 128, 130, 132, 134, 136, 138] : List ℕ),
    ∃ k p : ℕ, 1 ≤ k ∧ p.Prime ∧
      (10 ^ k + p) ^ n ≤ n * (10 ^ k) ^ n ∧
      n * (10 ^ k) ^ n < (10 ^ k + p + 1) ^ n := by
  simp only [List.forall_mem_cons]
  exact ⟨witness 100 3 47 (by norm_num) (by decide +kernel),
    witness 102 4 463 (by norm_num) (by decide +kernel),
    witness 104 7 456697 prime9 (by decide +kernel),
    witness 106 4 449 (by norm_num) (by decide +kernel),
    witness 108 4 443 (by norm_num) (by decide +kernel),
    witness 110 3 43 (by norm_num) (by decide +kernel),
    witness 112 3 43 (by norm_num) (by decide +kernel),
    witness 114 22 424206955939261367167 prime28 (by decide +kernel),
    witness 116 3 41 (by norm_num) (by decide +kernel),
    witness 118 3 41 (by norm_num) (by decide +kernel),
    witness 120 23 4070229043909085731363 prime36 (by decide +kernel),
    witness 122 4 401 (by norm_num) (by decide +kernel),
    witness 124 2 3 (by norm_num) (by decide +kernel),
    witness 126 2 3 (by norm_num) (by decide +kernel),
    witness 128 2 3 (by norm_num) (by decide +kernel),
    witness 130 2 3 (by norm_num) (by decide +kernel),
    witness 132 2 3 (by norm_num) (by decide +kernel),
    witness 134 2 3 (by norm_num) (by decide +kernel),
    witness 136 2 3 (by norm_num) (by decide +kernel),
    witness 138 2 3 (by norm_num) (by decide +kernel),
    by simp⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private lemma cases4 : ∀ n ∈ ([140, 142, 144, 146, 148, 150, 152, 154, 156, 158, 160, 162, 164, 166, 168, 170, 172, 174, 176, 178] : List ℕ),
    ∃ k p : ℕ, 1 ≤ k ∧ p.Prime ∧
      (10 ^ k + p) ^ n ≤ n * (10 ^ k) ^ n ∧
      n * (10 ^ k) ^ n < (10 ^ k + p + 1) ^ n := by
  simp only [List.forall_mem_cons]
  exact ⟨witness 140 2 3 (by norm_num) (by decide +kernel),
    witness 142 2 3 (by norm_num) (by decide +kernel),
    witness 144 2 3 (by norm_num) (by decide +kernel),
    witness 146 2 3 (by norm_num) (by decide +kernel),
    witness 148 2 3 (by norm_num) (by decide +kernel),
    witness 150 2 3 (by norm_num) (by decide +kernel),
    witness 152 2 3 (by norm_num) (by decide +kernel),
    witness 154 2 3 (by norm_num) (by decide +kernel),
    witness 156 2 3 (by norm_num) (by decide +kernel),
    witness 158 2 3 (by norm_num) (by decide +kernel),
    witness 160 2 3 (by norm_num) (by decide +kernel),
    witness 162 2 3 (by norm_num) (by decide +kernel),
    witness 164 2 3 (by norm_num) (by decide +kernel),
    witness 166 2 3 (by norm_num) (by decide +kernel),
    witness 168 2 3 (by norm_num) (by decide +kernel),
    witness 170 2 3 (by norm_num) (by decide +kernel),
    witness 172 2 3 (by norm_num) (by decide +kernel),
    witness 174 2 3 (by norm_num) (by decide +kernel),
    witness 176 2 2 (by norm_num) (by decide +kernel),
    witness 178 2 2 (by norm_num) (by decide +kernel),
    by simp⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private lemma cases5 : ∀ n ∈ ([180, 182, 184, 186, 188, 190, 192, 194, 196, 198, 200, 202, 204, 206, 208, 210, 212, 214, 216, 218] : List ℕ),
    ∃ k p : ℕ, 1 ≤ k ∧ p.Prime ∧
      (10 ^ k + p) ^ n ≤ n * (10 ^ k) ^ n ∧
      n * (10 ^ k) ^ n < (10 ^ k + p + 1) ^ n := by
  simp only [List.forall_mem_cons]
  exact ⟨witness 180 2 2 (by norm_num) (by decide +kernel),
    witness 182 2 2 (by norm_num) (by decide +kernel),
    witness 184 2 2 (by norm_num) (by decide +kernel),
    witness 186 2 2 (by norm_num) (by decide +kernel),
    witness 188 2 2 (by norm_num) (by decide +kernel),
    witness 190 2 2 (by norm_num) (by decide +kernel),
    witness 192 2 2 (by norm_num) (by decide +kernel),
    witness 194 2 2 (by norm_num) (by decide +kernel),
    witness 196 2 2 (by norm_num) (by decide +kernel),
    witness 198 2 2 (by norm_num) (by decide +kernel),
    witness 200 2 2 (by norm_num) (by decide +kernel),
    witness 202 2 2 (by norm_num) (by decide +kernel),
    witness 204 2 2 (by norm_num) (by decide +kernel),
    witness 206 2 2 (by norm_num) (by decide +kernel),
    witness 208 2 2 (by norm_num) (by decide +kernel),
    witness 210 2 2 (by norm_num) (by decide +kernel),
    witness 212 2 2 (by norm_num) (by decide +kernel),
    witness 214 2 2 (by norm_num) (by decide +kernel),
    witness 216 2 2 (by norm_num) (by decide +kernel),
    witness 218 2 2 (by norm_num) (by decide +kernel),
    by simp⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private lemma cases6 : ∀ n ∈ ([220, 222, 224, 226, 228, 230, 232, 234, 236, 238, 240, 242, 244, 246, 248, 250, 252, 254, 256, 258] : List ℕ),
    ∃ k p : ℕ, 1 ≤ k ∧ p.Prime ∧
      (10 ^ k + p) ^ n ≤ n * (10 ^ k) ^ n ∧
      n * (10 ^ k) ^ n < (10 ^ k + p + 1) ^ n := by
  simp only [List.forall_mem_cons]
  exact ⟨witness 220 2 2 (by norm_num) (by decide +kernel),
    witness 222 2 2 (by norm_num) (by decide +kernel),
    witness 224 2 2 (by norm_num) (by decide +kernel),
    witness 226 2 2 (by norm_num) (by decide +kernel),
    witness 228 2 2 (by norm_num) (by decide +kernel),
    witness 230 2 2 (by norm_num) (by decide +kernel),
    witness 232 2 2 (by norm_num) (by decide +kernel),
    witness 234 2 2 (by norm_num) (by decide +kernel),
    witness 236 2 2 (by norm_num) (by decide +kernel),
    witness 238 2 2 (by norm_num) (by decide +kernel),
    witness 240 2 2 (by norm_num) (by decide +kernel),
    witness 242 2 2 (by norm_num) (by decide +kernel),
    witness 244 2 2 (by norm_num) (by decide +kernel),
    witness 246 2 2 (by norm_num) (by decide +kernel),
    witness 248 2 2 (by norm_num) (by decide +kernel),
    witness 250 2 2 (by norm_num) (by decide +kernel),
    witness 252 2 2 (by norm_num) (by decide +kernel),
    witness 254 2 2 (by norm_num) (by decide +kernel),
    witness 256 2 2 (by norm_num) (by decide +kernel),
    witness 258 2 2 (by norm_num) (by decide +kernel),
    by simp⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private lemma cases7 : ∀ n ∈ ([260, 262, 264, 266, 268, 270, 272, 274, 276, 278, 280, 282, 284, 286, 288, 290, 292, 294, 296, 298] : List ℕ),
    ∃ k p : ℕ, 1 ≤ k ∧ p.Prime ∧
      (10 ^ k + p) ^ n ≤ n * (10 ^ k) ^ n ∧
      n * (10 ^ k) ^ n < (10 ^ k + p + 1) ^ n := by
  simp only [List.forall_mem_cons]
  exact ⟨witness 260 2 2 (by norm_num) (by decide +kernel),
    witness 262 2 2 (by norm_num) (by decide +kernel),
    witness 264 2 2 (by norm_num) (by decide +kernel),
    witness 266 2 2 (by norm_num) (by decide +kernel),
    witness 268 2 2 (by norm_num) (by decide +kernel),
    witness 270 2 2 (by norm_num) (by decide +kernel),
    witness 272 2 2 (by norm_num) (by decide +kernel),
    witness 274 2 2 (by norm_num) (by decide +kernel),
    witness 276 2 2 (by norm_num) (by decide +kernel),
    witness 278 2 2 (by norm_num) (by decide +kernel),
    witness 280 2 2 (by norm_num) (by decide +kernel),
    witness 282 2 2 (by norm_num) (by decide +kernel),
    witness 284 2 2 (by norm_num) (by decide +kernel),
    witness 286 3 19 (by norm_num) (by decide +kernel),
    witness 288 3 19 (by norm_num) (by decide +kernel),
    witness 290 3 19 (by norm_num) (by decide +kernel),
    witness 292 3 19 (by norm_num) (by decide +kernel),
    witness 294 3 19 (by norm_num) (by decide +kernel),
    witness 296 3 19 (by norm_num) (by decide +kernel),
    witness 298 3 19 (by norm_num) (by decide +kernel),
    by simp⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private lemma cases8 : ∀ n ∈ ([300, 302, 304, 306, 308, 310] : List ℕ),
    ∃ k p : ℕ, 1 ≤ k ∧ p.Prime ∧
      (10 ^ k + p) ^ n ≤ n * (10 ^ k) ^ n ∧
      n * (10 ^ k) ^ n < (10 ^ k + p + 1) ^ n := by
  simp only [List.forall_mem_cons]
  exact ⟨witness 300 3 19 (by norm_num) (by decide +kernel),
    witness 302 3 19 (by norm_num) (by decide +kernel),
    witness 304 14 1898395896211 prime18 (by decide +kernel),
    witness 306 25 188805519103250404714607 prime42 (by decide +kernel),
    witness 308 5 1877 prime5 (by decide +kernel),
    witness 310 5 1867 prime6 (by decide +kernel),
    by simp⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- Every even index in this block apart from the listed exceptions
has a prime prefix, without any unproved primality hypotheses. -/
theorem certified (n : ℕ) (lo : 10 ≤ n) (hi : n ≤ 310) (he : Even n)
    (h : n ∉ ([24, 38, 42, 46, 96] : List ℕ)) :
    ∃ k p : ℕ, 1 ≤ k ∧ p.Prime ∧
      (10 ^ k + p) ^ n ≤ n * (10 ^ k) ^ n ∧
      n * (10 ^ k) ^ n < (10 ^ k + p + 1) ^ n := by
  obtain ⟨i,rfl⟩ := he
  have cover : ∀ j : Fin 156, 5 ≤ j.val →
      j.val + j.val ∈ ([10, 12, 14, 16, 18, 20, 22, 26, 28, 30, 32, 34, 36, 40, 44, 48, 50, 52, 54, 56] : List ℕ) ∨
      j.val + j.val ∈ ([58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 98] : List ℕ) ∨
      j.val + j.val ∈ ([100, 102, 104, 106, 108, 110, 112, 114, 116, 118, 120, 122, 124, 126, 128, 130, 132, 134, 136, 138] : List ℕ) ∨
      j.val + j.val ∈ ([140, 142, 144, 146, 148, 150, 152, 154, 156, 158, 160, 162, 164, 166, 168, 170, 172, 174, 176, 178] : List ℕ) ∨
      j.val + j.val ∈ ([180, 182, 184, 186, 188, 190, 192, 194, 196, 198, 200, 202, 204, 206, 208, 210, 212, 214, 216, 218] : List ℕ) ∨
      j.val + j.val ∈ ([220, 222, 224, 226, 228, 230, 232, 234, 236, 238, 240, 242, 244, 246, 248, 250, 252, 254, 256, 258] : List ℕ) ∨
      j.val + j.val ∈ ([260, 262, 264, 266, 268, 270, 272, 274, 276, 278, 280, 282, 284, 286, 288, 290, 292, 294, 296, 298] : List ℕ) ∨
      j.val + j.val ∈ ([300, 302, 304, 306, 308, 310] : List ℕ) ∨
      j.val + j.val ∈ ([24, 38, 42, 46, 96] : List ℕ) := by decide +kernel
  rcases cover ⟨i, by omega⟩ (by change 5 ≤ i; omega) with hmem | hmem | hmem | hmem | hmem | hmem | hmem | hmem | hmem
  · exact cases1 _ hmem
  · exact cases2 _ hmem
  · exact cases3 _ hmem
  · exact cases4 _ hmem
  · exact cases5 _ hmem
  · exact cases6 _ hmem
  · exact cases7 _ hmem
  · exact cases8 _ hmem
  · exact (h hmem).elim

theorem main : H1 → H2 → H3 → OMA.R_oeis_a095189_R1_H1_R1.H1 := by
  intro h1 h2 h3 n lo hi he
  by_cases hx : n ∈ ([24, 38, 42, 46, 96] : List ℕ)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact witness 24 3932 14158644063216342446082936519727767616085168320554146911683103870580376165995325891248434465096772772875835130631280635726324811236199700409195444677144989596998575136414266116109083044138013249662840398561531539833905778464329482498081706859303843273665130002243667303624830525345323946020898589977124680045616377861352390963834570905004825941073897114341513672386559106623082862289657360708528870818198887282951537671992535296874484230657498268197456952644872982855037697469042819973956166824689653903296928784690923290094879268297053726119431614399435667096506983540238852752829095772545044641416914132019203114989448270804704687147875249196460782993765520159258684120968803465722462020965997530829204744104788705696542209294228884024229842390782162857590230670414463405102226599211081193600327611756067042524635517313761586976381191695987079211443943702973169067091724305860523105567141541244684698959043389519576052537023749668851232793835343718642119982866992933129962185800244250793114932276181341819852072458776332659756147999298580048775701071792084878184687786101704359094643789037637428919973355396307517315638913885871791511882984402212619531180742202217454862438600929323319077046840489628632691111545190649413295189538606171937049646312699313342590454849407126501776188499217459274725646393091995477395371339467866389798967299606323252361832790697470491709979759482617009750774123011276165932209890519934415996005884763855915193955957042655995030757952460207271104443401827486793239484891622580136361442003030084816106648796242095288044938546597331708706407097721176706579642267557143873631588412174046655925026517984087685645930398506900549649509605012805302543567522333762696906976598374947473673433249983148791166738539391924018972256203980467763237923712222130800034371543446698336878267031969235322928097860197123436244131118747333183977538678048502233413431054866529630887413884194397281480936374206507163124915980272398243585880424691260737432789848363679696869878175913695044521806175234104217156978586371394318403240159744592131791925952006881291101763423439493174016572732511046514143597128768772986284706805677634430239516659691744370706243354013374533599831108436287455627034245504547967336125591653310320522868847428917719674440345326289664387921758897229560520290434031465555314732486109262958515727355615849007386898320676797718896280124587572765099337497260586510565141415148854854862209206044133284786397550984472430373019582507297440941441495117004578199399032445332118474660004844162217015182828711866429471754200567147195060874099788087657519286696994814690014847172254133591244923976211071934563411798765622800765483003866459690940481170400069854237341815254751040465915464710916549042050188620457697882007614752659966442045869481285771466898238887427117862214251394139811880360784979427536228015406040401418474080117891292860570455188106487186570697967537149751037657086333680411784510141696642158946830710246631600904673878117408939688868082210213405487998029688227423884325195073400457685387851188760592421397450951281734334989605588279557201735719093877570949780968169498323861508012813958252005759546348082924739915305987941431607476319383958513764010610291427896602226244845453747934894509120691866151565099791966195245378515285098725255267215055626370700918481123115340479135881344882254102426237303616993316112567183488333707896373431788950497716235253742451750970410619257545131435604084479607695257611476990359564207895172904210876887526705777069721240096627130679530251484238121106846312731214919278775369449776955843507000315641528084235613811298489351367532124035512164206986639319801602558558177840438349899990931027409788256215824307752029676098920046531399417420929535382704181613750094354703270410470506564713698643702969487953674573694461830088566901410156103735140291638066179705174390913735023877216854020324438620361031244353376678800331313130907085628579397843625237597146601 (prefix24_iff.mp h1) (by decide +kernel)
    · exact witness 38 166 1004574440337318317673675132851455787957032573343494624345483072879620594542724339240122315436588750116404933578781547109425854888195460912926882764086636918781939509 h3.1 (by decide +kernel)
    · exact witness 42 137 9307205793482361868278473185562578624290042873693656213591397426929043728915604427539022042542567717448259981276435243975443781837407573 h3.2.1 (by decide +kernel)
    · exact witness 46 163 867931924541745247514770795616144399666527067895314817650720379447802701010678396763396908034017947781756789744421009430978669145913428797989831708161932188512499 h3.2.2 (by decide +kernel)
    · exact witness 96 265 486936992226303560672557526663294579270473325217243964423148649103235711242436501116154023330536210503882777013633765692021879519959200818382810066325797391867301877988477732009595695168300809349968135860463477987812892610656145779513280838906174476263139212569221 h2 (by decide +kernel)
  · exact certified n lo hi he hx

end OMA.R_oeis_a095189_R1_H1_R1_H1_R1
