import OMAReductions.R_oeis_a377903_R1_H2_R1

-- Step oeis-a377903.R1.H2.R1.H2
-- Credit: @lania980

/-!
# A377903. Source words between consecutive decimal powers
@lania980 with OpenAI Codex (GPT-6).

We use the queue formulation of @ddanila and the record reduction in
PR 363801. The original statement is by @coulterj. The buffer and
two-marker ideas appeared in @natejohn86nh's proof and @wzwzwz9394's
board note 2433954.

The certificate first handles the short scales through 87. For longer
prefixes we compare the emitted and the consumed streams twice. Guards
inside and between words bound the number of source words that have
been read. Counting unused candidates and competing extensions then
excludes excess zeros in every word with digit sum greater than one.
The last argument applies these estimates to consecutive powers.
-/
namespace OMA.R_oeis_a377903_R1_H2_R1
open OMA.S_oeis_a377903
abbrev Start (a : ℕ → List ℕ) : Prop := ∀ n ≤ 11, a n = firstTerms n
abbrev Steps (a : ℕ → List ℕ) : Prop := ∀ n : ℕ, 11 ≤ n → ∃ p x,
      (a n).flatMap decimal = (a n).flatMap (fun y => decimal (decimal y).sum) ++ p ∧
      IsLeast {y : ℕ | 0 < y ∧ y ∉ a n ∧
        (∃ r, p = decimal (decimal y).sum ++ r ∧ r.head? ≠ some 0) ∧
        ∀ z : ℕ, 0 < z → z < y → (decimal z).sum = (decimal y).sum → z ∈ a n} x ∧
      a (n+1) = a n ++ [x]

/-! The first words and the direct reading clock -/
lemma f_ds_div (y:ℕ):(decimal y).sum=(decimal (y/10)).sum + y%10:=by
  by_cases he:y=0
  · simp [he]
  unfold decimal
  rw [List.sum_reverse,List.sum_reverse,Nat.digits_def' (by decide:1<10)
    (show 0 < y by omega),List.sum_cons,Nat.add_comm]
def f_gap:ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | k+1, a, b, l, h =>
    if b < a then true else
    let u:=a / 10
    let v:=b / 10
    let d:=(decimal u).sum
    let e:=(decimal v).sum
    if u=v then decide (h < d + a%10 ∨ d + b%10 < l)
    else decide (h < d + a%10 ∨ d+9 < l) &&
         decide (h < e ∨ e + b%10 < l) &&
         (decide (v ≤ u+1) || f_gap k (u+1) (v-1) (l-9) h)
lemma f_gap_sound {k a b l h y:ℕ}
    (hc:f_gap k a b l h=true) (ha:a ≤ y) (hb:y ≤ b)
    (hl:l≤(decimal y).sum) (hh:(decimal y).sum ≤ h):False:=by
  induction k generalizing a b l y with
  | zero => simp [f_gap] at hc
  | succ k ih =>
    rw [f_gap,if_neg (show ¬ b < a by omega)] at hc
    rw [f_ds_div y] at hl hh
    by_cases he:a/10=b/10
    · rw [if_pos he,decide_eq_true_eq] at hc
      rw [show y/10=a/10 by omega] at hl hh
      omega
    · rw [if_neg he,Bool.and_eq_true,Bool.and_eq_true,Bool.or_eq_true,
        decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq] at hc
      by_cases hua:y/10=a/10
      · rw [hua] at hl hh
        omega
      by_cases hub:y/10=b/10
      · rw [hub] at hl hh
        omega
      rcases hc.2 with hclose | hgap
      · omega
      · exact ih (y:=y / 10) hgap (by omega) (by omega) (by omega) (by omega)
lemma f_threshold (r k y:ℕ) (hr:r<9)
    (hy:y<(r+1)*10^k):(decimal y).sum ≤ r+9*k ∧
      ((decimal y).sum=r+9*k → y+1=(r+1)*10^k):=by
  induction k generalizing y with
  | zero =>
    simp only [pow_zero,Nat.mul_one] at hy
    rw [f_ds_div,show y/10=0 by omega,show y%10=y by omega]
    have hz:(decimal 0).sum=0:=by decide
    rw [hz]
    omega
  | succ k ih =>
    rw [pow_succ,← Nat.mul_assoc] at hy ⊢
    have hh:=ih (y/10) (by omega)
    rw [f_ds_div]
    omega
def f_exclude (d z x:ℕ):Bool :=
  decide (x+1≤(d%9+1)*10^(d/9)) || f_gap 14 (z+1) (x-1) d d
lemma f_exclude_sound {d z x y:ℕ} (hc:f_exclude d z x=true)
    (hz:z < y) (hx:y < x) (he:(decimal y).sum=d):False:=by
  rw [f_exclude,Bool.or_eq_true,decide_eq_true_eq] at hc
  rcases hc with h|h
  · have hs:=f_threshold (d%9) (d/9) y (by omega) (by omega)
    have hm:=hs.2 (he.trans (Nat.mod_add_div d 9).symm)
    omega
  · exact f_gap_sound h hz (by omega) he.ge he.le
lemma pairs_padded (q n s:ℕ) (hw:2*q ≤ n) (hs:q ≤ s) (hu:s+q≤9*n) :
    ∃ f:ℕ → List ℕ, (∀ i<2^q, (f i).length=n ∧
      (f i).sum=s∧∀ d ∈ f i, d<10) ∧ Set.InjOn f ↑(Finset.range (2^q)):=by
  induction q generalizing n s with
  | zero =>
    obtain ⟨z, hz, ht, hd⟩ := supply_prefix n s (by omega)
    refine ⟨fun _ => z, fun _ _ => ⟨hz,ht,hd⟩, ?_⟩
    intro i hi j hj _
    simp only [Finset.mem_coe, Finset.mem_range, pow_zero] at hi hj
    omega
  | succ q ih =>
    let t:=min 17 (s-q)
    let a:=t-9
    let b:=t-a
    have ht:1 ≤ t ∧ t≤17 ∧ t ≤ s ∧ s-t+q≤9*(n-2) ∧ q ≤ s-t:=by
      unfold t
      omega
    have ha:a≤8∧1 ≤ b ∧ b≤9 ∧ a+b=t:=by
      unfold a b
      unfold a
      omega
    obtain ⟨f,hf,inj⟩ := ih (n-2) (s-t) (by omega) ht.2.2.2.2 ht.2.2.2.1
    refine ⟨fun i => (a+i%2)::(b-i%2)::f (i/2), ?_, ?_⟩
    · intro i hi
      rw [pow_succ] at hi
      obtain ⟨hl,hs',hd⟩ := hf (i/2) (by omega)
      simp only [List.length_cons,List.sum_cons]
      refine ⟨by omega, by omega, ?_⟩
      intro d hd'
      simp only [List.mem_cons] at hd'
      rcases hd' with e | e | e
      · omega
      · omega
      · exact hd d e
    · intro i hi j hj he
      simp only [Finset.mem_coe, Finset.mem_range, pow_succ] at hi hj
      simp only [List.cons.injEq] at he
      have heq:=inj (x₁:=i/2) (x₂:=j/2)
        (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) he.2.2
      omega
lemma pairs_fresh (q n s:ℕ) (hw:2*q ≤ n) (hs:q ≤ s) (hu:s+q≤9*n)
    (hp:0 < s) (xs:List ℕ) (hx:xs.length<2^q) :
    ∃ y:ℕ, 0 < y ∧ y ∉ xs∧(decimal y).sum=s ∧ y<10^n:=by
  obtain ⟨f,hf,inj⟩ := pairs_padded q n s hw hs hu
  let u:=Finset.range (2^q)
  have hu':xs.length < u.card:=by simpa [u] using hx
  have hinj:Set.InjOn (fun i => Nat.ofDigits 10 (f i)) ↑u:=by
    intro i hi j hj he
    obtain ⟨hl,_,hd⟩ := hf i (Finset.mem_range.mp hi)
    obtain ⟨hl',_,hd'⟩ := hf j (Finset.mem_range.mp hj)
    exact inj hi hj (Nat.ofDigits_inj_of_len_eq (by decide:1<10) (hl.trans hl'.symm) hd hd' he)
  obtain ⟨i,hi,hnew⟩ := supply_missing u (fun i => Nat.ofDigits 10 (f i)) xs hu' hinj
  obtain ⟨hl,ht,hd⟩ := hf i (Finset.mem_range.mp hi)
  have hsum:(Nat.digits 10 (Nat.ofDigits 10 (f i))).sum=s:=by
    rw [Nat.sum_digits_ofDigits_eq_sum (by decide:1<10) (l:=n) (L:=f i) ⟨hl,hd⟩,ht]
  refine ⟨Nat.ofDigits 10 (f i), ?_, hnew, by simpa [decimal] using hsum, ?_⟩
  · have h:=Nat.digit_sum_le 10 (Nat.ofDigits 10 (f i))
    omega
  · simpa only [hl] using (Nat.ofDigits_lt_base_pow_length (by decide:1<10) hd)
def mids (w:List ℕ):ℕ:=(w.filter (fun d => d != 0 && d != 9)).length
def nonzeros (w:List ℕ):ℕ:=(w.filter (· != 0)).length
lemma write_word_stats (w:List ℕ) (hd:∀ d ∈ w, d<10) :
    w.count 1 ≤ mids w ∧ mids w ≤ nonzeros w ∧ nonzeros w ≤ w.sum ∧
    w.length=w.count 0 + nonzeros w ∧ w.sum + mids w≤9 * nonzeros w:=by
  unfold mids nonzeros
  induction w with
  | nil => simp
  | cons d w ih =>
    have ha:d<10:=hd _ (by simp)
    have hb:=ih (fun z hz => hd z (List.mem_cons_of_mem _ hz))
    simp only [List.count_cons,List.filter_cons,List.length_cons,List.sum_cons]
    by_cases h:d=0
    · subst d
      simp
      omega
    by_cases e:d=9
    · subst d
      simp
      omega
    by_cases u:d=1
    · subst d
      simp
      omega
    · simp [h,e,u]
      omega
lemma sum_or_slack {x q:ℕ} {xs:List ℕ} (hc:xs.length<2^q) (hp:0 < x)
    (hg:∀ y:ℕ, 0 < y → y < x→(decimal y).sum=(decimal x).sum → y ∈ xs) :
    (decimal x).length≤2*q∨(decimal x).sum < q ∨
      9*((decimal x).length-1)<(decimal x).sum+q:=by
  by_contra! h
  obtain ⟨y,hy,hm,hs,hlt⟩ := pairs_fresh q ((decimal x).length-1) (decimal x).sum
    (by omega) h.2.1 h.2.2 (ds_pos hp) xs hc
  have hl:y < x:=by
    by_contra! he
    have:=decimal_len (he.trans_lt hlt)
    omega
  exact hm (hg y hy hl hs)
lemma few_intermediate {x q:ℕ} {xs:List ℕ} (hq:8 ≤ q)
    (hc:xs.length<2^q) (hp:0 < x)
    (hg:∀ y:ℕ, 0 < y → y < x→(decimal y).sum=(decimal x).sum → y ∈ xs) :
    mids (decimal x)≤2*q ∧
    min ((decimal x).count 0) (nonzeros (decimal x)) ≤ q:=by
  have h:=write_word_stats (decimal x)
    (fun _ hd => Nat.digits_lt_base (by decide:1<10) (List.mem_reverse.mp hd))
  have e:=sum_or_slack hc hp hg
  omega
lemma ones_read {a:ℕ → List ℕ} (ini:Start a) (st:Steps a)
    {q j:ℕ} (hq:8 ≤ q) (hj:j≤2^q) :
    ((a j).flatMap decimal).count 1≤2*q*j:=by
  have seq:=first_follows ini st
  have len:=natural_length seq (show a 0=[] by rw [ini _ (by decide),firstTerms])
  rcases lt_or_ge j 19 with h|h
  · have bp:=count_one_pre ((prior seq h.le).flatMap decimal)
    rw [initial_nineteen ini st] at bp
    have:([1,2,3,4,5,6,7,8,9,109,18,10,17,19,89,100,27,26,36].flatMap decimal).count 1≤16 :=
      by decide +kernel
    by_cases z:j=0
    · rw [z,ini _ (by decide),firstTerms]
      simp
    · have:=Nat.mul_le_mul (show 16≤2*q by omega) (show 1 ≤ j by omega)
      omega
  induction j,h using Nat.le_induction with
  | base =>
    rw [initial_nineteen ini st]
    have:([1,2,3,4,5,6,7,8,9,109,18,10,17,19,89,100,27,26,36].flatMap decimal).count 1≤16 :=
      by decide +kernel
    omega
  | succ j h ih =>
    obtain ⟨p,x,_,g,e⟩ := st j (by omega)
    have hx:=(few_intermediate hq (show (a j).length<2^q by rw [len];omega)
      (chosen_token g).1 g.1.2.2.2).1
    have hs:=(write_word_stats (decimal x)
      (fun _ hd => Nat.digits_lt_base (by decide:1<10) (List.mem_reverse.mp hd))).1
    have:=ih (by omega)
    rw [source_step e,List.count_append,Nat.mul_succ]
    omega
lemma decimal_dom (m:ℕ) (hm:6 ≤ m) :
    200*(2*m+1)<10^(m-2):=by
  induction m,hm using Nat.le_induction with
  | base => decide
  | succ m h ih =>
    rw [show m+1-2=(m-2)+1 by omega,pow_succ]
    omega
lemma prefix_positions {k j:ℕ} (hk:12 ≤ k) (hj:j≤10^(k/2)) :
    j≤2^(2*k)∧4*k*j<10^(k-2)∧108*j<10^(k-2):=by
  have c:=decimal_dom (k/2) (by omega)
  have w:200*k*j<10^(k-2):=by
    have u:=Nat.mul_lt_mul_of_pos_right (show 200*k<10^(k/2-2) by omega)
      (Nat.pow_pos (n:=k/2) (by decide:0<10))
    rw [← pow_add] at u
    exact (Nat.mul_le_mul_left (200*k) hj).trans_lt (u.trans_le
      (Nat.pow_le_pow_right (by decide) (by omega)))
  refine ⟨hj.trans ?_, (Nat.mul_le_mul_right j (show 4*k≤200*k by omega)).trans_lt w,
    (Nat.mul_le_mul_right j (show 108≤200*k by omega)).trans_lt w⟩
  have h:=Nat.pow_le_pow_left (by decide:10≤2^4) (k/2)
  rw [← pow_mul] at h
  exact h.trans (Nat.pow_le_pow_right (by decide) (by omega))
lemma decimal_ineq {k j:ℕ} (hk:12 ≤ k) (hj:108*j<10^(k-2)) :
    let B:=(10^k-1)/9
    10^(k-2) ≤ B ∧ j*(B+1)<((B-10^(k-1))/2)^2:=by
  intro B
  let X:=10^(k-2)
  have p:10 ≤ X :=
    (show 10≤10^1 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have f:10^(k-1)=X*10:=by
    rw [show k-1=k-2+1 by omega,pow_succ]
  have g:10^k=X*100:=by
    calc
      _=10^((k-2)+2):=by rw [Nat.sub_add_cancel (by omega:2 ≤ k)]
      _=_:=by rw [pow_add];rfl
  have h:X ≤ B ∧ B+1≤12*X ∧ X≤3*((B-10^(k-1))/2):=by
    unfold B
    omega
  refine ⟨h.1,?_⟩
  have hw:=Nat.mul_lt_mul_of_pos_right hj (show 0 < X by omega)
  have hv:=Nat.mul_le_mul_left j h.2.1
  have hu:=Nat.mul_le_mul h.2.2 h.2.2
  change 108 * j * X < X * X at hw
  nlinarith only [hw,hv,hu]
lemma numeric_half {a:ℕ → List ℕ} (ini:Start a) (st:Steps a)
    {k j:ℕ} (hk:12 ≤ k) (hj:j≤10^(k/2)) :
    let B:=(10^k-1)/9
    ((a j).flatMap decimal).count 1 < B ∧ j*(B+1)<((B-10^(k-1))/2)^2:=by
  obtain ⟨hd,hp,hb⟩ := prefix_positions hk hj
  obtain ⟨hx,hy⟩ := decimal_ineq hk hb
  have hc:=ones_read ini st (by omega:8≤2*k) hd
  rw [← mul_assoc,show 2*2=4 by decide] at hc
  exact ⟨(hc.trans_lt hp).trans_le hx,hy⟩
def W (a:ℕ → List ℕ) (n:ℕ):=(a n).flatMap decimal
def D (a:ℕ → List ℕ) (n:ℕ):=(a n).flatMap (fun y => decimal (decimal y).sum)
def H (a:ℕ → List ℕ) (n:ℕ):=((a n).map (fun y => (decimal y).sum)).count 1
def J (a:ℕ → List ℕ) (n:ℕ) :=
  Nat.findGreatest (fun i => (W a i).length≤(D a n).length) n
lemma J_le (a:ℕ → List ℕ) (t:ℕ):J a t ≤ t:=Nat.findGreatest_le _
section
variable {a:ℕ → List ℕ} (ini:Start a) (st:Steps a)
include ini st
lemma W_mono {i j:ℕ} (h:i ≤ j):W a i <+: W a j :=
  (prior (first_follows ini st) h).flatMap _
lemma D_mono {i j:ℕ} (h:i ≤ j):D a i <+: D a j :=
  (prior (first_follows ini st) h).flatMap _
lemma H_mono {i j:ℕ} (h:i ≤ j):H a i ≤ H a j :=
  count_one_pre ((prior (first_follows ini st) h).map _)
lemma D_read (t:ℕ):D a t <+: W a t:=by
  rcases lt_or_ge t 11 with h|h
  · unfold D W
    have hh:=List.prefix_iff_eq_take.mp (prior (first_follows ini st) (by omega:t≤19))
    rw [initial_nineteen ini st,natural_length (first_follows ini st)
      (show a 0=[] by rw [ini 0 (by decide),firstTerms])] at hh
    rw [hh]
    interval_cases t <;> decide +kernel
  · obtain ⟨p,_,e,_⟩ := st t h
    exact ⟨p,e.symm⟩
lemma J_read (t:ℕ):W a (J a t) <+: D a t:=by
  apply segment_order (W_mono ini st (J_le a t)) (D_read ini st t)
  exact Nat.findGreatest_spec (P:=fun i => (W a i).length≤(D a t).length)
    (Nat.zero_le t) (by simp [W,ini 0 (by decide),firstTerms])
lemma J_mono {i j:ℕ} (h:i ≤ j):J a i ≤ J a j :=
  Nat.le_findGreatest ((J_le a i).trans h)
    ((J_read ini st i).length_le.trans (D_mono ini st h).length_le)
lemma J_rest (t:ℕ):D a t <+: W a (J a t+1):=by
  rcases lt_or_ge (J a t) t with h|h
  · apply segment_order (D_read ini st t) (W_mono ini st h)
    exact le_of_not_ge (Nat.findGreatest_is_greatest
      (P:=fun i => (W a i).length≤(D a t).length) (show J a t < J a t+1 from Nat.lt_succ_self _) h)
  · exact (D_read ini st t).trans (W_mono ini st (by omega))
end

/-! Bounded-digit coefficients, pure sums and guard counts -/
section
open Finset
def cfValues (b L s:ℕ):Finset ℕ :=
  (range (b^L)).filter fun x => (Nat.digits b x).sum=s
def cfIn (b L s:ℕ):ℕ:=(cfValues b L s).card
def cf (L s:ℕ):ℕ:=cfIn 10 L s
def cfWords (b L s:ℕ):Finset (List ℕ) :=
  (cfValues b L s).image (Nat.digitsAppend b L)
lemma cf_card (L s:ℕ) :
    cf L s=((range (10^L)).filter fun x => (decimal x).sum=s).card:=by
  simp only [cf,cfIn,cfValues,decimal,List.sum_reverse]
lemma cf_mem_values {b L s x:ℕ} :
    x ∈ cfValues b L s ↔ x < b^L∧(Nat.digits b x).sum=s:=by
  simp [cfValues]
lemma cf_pad_inj (b L:ℕ):Function.Injective (Nat.digitsAppend b L):=by
  intro x y e
  have h:=congrArg (Nat.ofDigits b) e
  simpa only [Nat.digitsAppend,Nat.ofDigits_append_replicate_zero,Nat.ofDigits_digits] using h
lemma cf_words_card (b L s:ℕ) :
    (cfWords b L s).card=cfIn b L s :=
  Finset.card_image_of_injective _ (cf_pad_inj b L)
lemma cf_mem_word {b L s:ℕ} {w:List ℕ} (hb:1 < b) :
    w ∈ cfWords b L s ↔ w.length=L ∧ w.sum=s∧∀ d ∈ w, d < b:=by
  rw [cfWords,Finset.mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨hl,hs⟩ := cf_mem_values.mp hx
    refine ⟨Nat.length_digitsAppend hb L hl,?_,fun d hd => Nat.lt_of_mem_digitsAppend hb L d hd⟩
    simp [Nat.digitsAppend,List.sum_replicate,hs]
  · rintro ⟨hl,hs,hd⟩
    refine ⟨Nat.ofDigits b w,cf_mem_values.mpr ⟨?_,?_⟩,?_⟩
    · simpa only [hl] using Nat.ofDigits_lt_base_pow_length hb hd
    · rw [Nat.sum_digits_ofDigits_eq_sum hb (l:=L) (L:=w) ⟨hl,hd⟩,hs]
    · exact (Nat.setInvOn_digitsAppend_ofDigits hb L).1 ⟨hl,hd⟩
lemma cf_sum_cap {b:ℕ} {w:List ℕ} (hd:∀ d ∈ w, d < b) :
    w.sum≤(b-1)*w.length:=by
  induction w with
  | nil => simp
  | cons d w ih =>
    have h:=ih (fun e he => hd e (List.mem_cons_of_mem _ he))
    have h':=hd d (by simp)
    rw [List.sum_cons,List.length_cons,Nat.mul_succ]
    omega
lemma cfIn_outside {b L s:ℕ} (hb:1 < b) (hs:(b-1)*L < s) :
    cfIn b L s=0:=by
  rw [←cf_words_card,Finset.card_eq_zero]
  apply Finset.eq_empty_of_forall_notMem
  intro w hw
  obtain ⟨hl,he,hd⟩ := (cf_mem_word hb).mp hw
  exact Nat.not_lt_of_ge (by simpa only [hl,he] using cf_sum_cap hd) hs
lemma cf_outside {L s:ℕ} (hs:9*L < s):cf L s=0 :=
  cfIn_outside (by decide:1<10) hs
lemma cfIn_mono {b L M s:ℕ} (hb:1 < b) (h:L ≤ M) :
    cfIn b L s ≤ cfIn b M s:=by
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hl,hs⟩ := cf_mem_values.mp hx
  exact cf_mem_values.mpr ⟨hl.trans_le (Nat.pow_le_pow_right (by omega) h),hs⟩
lemma cf_mono {L M:ℕ} (s:ℕ) (h:L ≤ M):cf L s ≤ cf M s :=
  cfIn_mono (by decide:1<10) h
lemma cfIn_mono_base {b c L s:ℕ} (hb:1 < b) (hc:b ≤ c) :
    cfIn b L s ≤ cfIn c L s:=by
  rw [←cf_words_card,←cf_words_card]
  apply Finset.card_le_card
  intro w hw
  obtain ⟨hl,hs,hd⟩ := (cf_mem_word hb).mp hw
  exact (cf_mem_word (hb.trans_le hc)).mpr ⟨hl,hs,fun d h => (hd d h).trans_le hc⟩
lemma cfIn_zero_width (b s:ℕ) :
    cfIn b 0 s=if s=0 then 1 else 0:=by
  by_cases h:s=0 <;> simp [cfIn,cfValues,range_one,Finset.filter_singleton,h,eq_comm]
lemma cfIn_bound (b L s:ℕ):cfIn b L s ≤ b^L:=by
  unfold cfIn cfValues
  simpa only [card_range] using (card_filter_le (range (b^L)) (fun x => (Nat.digits b x).sum=s))
lemma cf_bound (L s:ℕ):cf L s≤10^L:=cfIn_bound 10 L s
end
section
open Finset
def cfFlip (b:ℕ) (w:List ℕ):List ℕ:=w.map (fun d => b-1-d)
lemma cf_flip {b:ℕ} {w:List ℕ} (hb:1 < b) (hd:∀ d ∈ w, d < b) :
    (cfFlip b w).length=w.length ∧
    (cfFlip b w).sum + w.sum=(b-1)*w.length ∧
    (∀ d ∈ cfFlip b w, d < b) ∧ cfFlip b (cfFlip b w)=w:=by
  induction w with
  | nil => simp [cfFlip]
  | cons d w ih =>
    obtain ⟨hl,hs,hd',hi⟩ := ih (fun e he => hd e (List.mem_cons_of_mem _ he))
    have h:=hd d (by simp)
    have hh (x:ℕ) (xs:List ℕ):cfFlip b (x::xs)=(b-1-x)::cfFlip b xs:=rfl
    rw [hh,hh,hi,List.length_cons,List.length_cons,List.sum_cons,List.sum_cons,
      Nat.mul_succ,hl]
    refine ⟨rfl,by omega,?_,by rw [show b-1-(b-1-d)=d by omega]⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · omega
    · exact hd' e he
lemma cfIn_symm_le {b L s:ℕ} (hb:1 < b) :
    cfIn b L s ≤ cfIn b L ((b-1)*L-s):=by
  rw [←cf_words_card,←cf_words_card]
  apply Finset.card_le_card_of_injOn (cfFlip b)
  · intro w hw
    obtain ⟨hl,hs,hd⟩ := (cf_mem_word hb).mp hw
    obtain ⟨hl',hs',hd',_⟩ := cf_flip hb hd
    rw [hl,hs] at hs'
    exact (cf_mem_word hb).mpr ⟨hl'.trans hl,by omega,hd'⟩
  · intro v hv w hw e
    have h₁:=(cf_flip hb ((cf_mem_word hb).mp hv).2.2).2.2.2
    have h₂:=(cf_flip hb ((cf_mem_word hb).mp hw).2.2).2.2.2
    exact h₁.symm.trans ((congrArg (cfFlip b) e).trans h₂)
lemma cfIn_symm {b L s:ℕ} (hb:1 < b) (hs:s≤(b-1)*L) :
    cfIn b L s=cfIn b L ((b-1)*L-s):=by
  refine Nat.le_antisymm (cfIn_symm_le hb) ?_
  exact (cfIn_symm_le hb).trans_eq (by rw [Nat.sub_sub_self hs])
lemma cf_symm {L s:ℕ} (hs:s≤9*L):cf L s=cf L (9*L-s) :=
  cfIn_symm (by decide:1<10) hs
lemma cfIn_succ {b:ℕ} (hb:1 < b) (L s:ℕ) :
    cfIn b (L+1) s = ∑ d ∈ range b, if d ≤ s then cfIn b L (s-d) else 0:=by
  let part:=fun d:ℕ =>
    if d ≤ s then (cfWords b L (s-d)).image (List.cons d) else ∅
  have mem (d:ℕ) (w:List ℕ) :
      w ∈ part d ↔ d ≤ s∧∃ v ∈ cfWords b L (s-d), d::v=w:=by
    unfold part
    by_cases h:d ≤ s <;> simp [h]
  have join:cfWords b (L+1) s=(range b).biUnion part:=by
    ext w
    rw [Finset.mem_biUnion,cf_mem_word hb]
    constructor
    · rintro ⟨hl,hs,hd⟩
      cases w with
      | nil => simp at hl
      | cons d v =>
        rw [List.length_cons] at hl
        rw [List.sum_cons] at hs
        refine ⟨d,Finset.mem_range.mpr (hd d (by simp)),(mem d _).mpr ⟨by omega,v,?_,rfl⟩⟩
        exact (cf_mem_word hb).mpr ⟨by omega,by omega,fun e he => hd e (List.mem_cons_of_mem _ he)⟩
    · rintro ⟨d,hd,h⟩
      obtain ⟨he,v,hv,rfl⟩ := (mem d _).mp h
      obtain ⟨hl,hs,hv'⟩ := (cf_mem_word hb).mp hv
      rw [List.length_cons,List.sum_cons,hl,hs]
      refine ⟨rfl,by omega,?_⟩
      intro e h'
      rcases List.mem_cons.mp h' with rfl | h'
      · exact Finset.mem_range.mp hd
      · exact hv' e h'
  have hdis:((range b:Finset ℕ):Set ℕ).PairwiseDisjoint part:=by
    intro d _ e _ hne
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    obtain ⟨_,v,_,rfl⟩ := (mem d _).mp hw
    obtain ⟨_,u,_,h⟩ := (mem e _).mp hw'
    exact hne (List.cons.inj h).1.symm
  rw [←cf_words_card,join,Finset.card_biUnion hdis]
  apply Finset.sum_congr rfl
  intro d _
  unfold part
  split
  · rw [Finset.card_image_of_injective _ (by intro v w h;exact (List.cons.inj h).2),
      cf_words_card]
  · rfl
lemma cf_succ (L s:ℕ) :
    cf (L+1) s = ∑ d ∈ range 10, if d ≤ s then cf L (s-d) else 0 :=
  cfIn_succ (by decide:1<10) L s
lemma cfIn_slide {b:ℕ} (hb:1 < b) (L s:ℕ) :
    cfIn b (L+1) (s+1)+(if b-1 ≤ s then cfIn b L (s-(b-1)) else 0) =
      cfIn b (L+1) s + cfIn b L (s+1):=by
  let F (n d:ℕ):=if d ≤ n then cfIn b L (n-d) else 0
  have e (d):F (s+1) (d+1)=F s d:=by simp [F]
  have a:=Finset.sum_range_succ' (F (s+1)) (b-1)
  have c:=Finset.sum_range_succ (F s) (b-1)
  rw [Nat.sub_add_cancel (by omega:1 ≤ b)] at a c
  simp only [e] at a
  rw [cfIn_succ hb,cfIn_succ hb]
  change (∑ d ∈ range b, F (s+1) d) + F s (b-1) =
    (∑ d ∈ range b, F s d) + cfIn b L (s+1)
  rw [a,c,show F (s+1) 0=cfIn b L (s+1) by simp [F]]
  omega
lemma cfIn_mono_sum {b:ℕ} (hb:1 < b) (L:ℕ) {s t:ℕ}
    (hst:s ≤ t) (hu:s+t≤(b-1)*L):cfIn b L s ≤ cfIn b L t:=by
  induction L generalizing s t with
  | zero =>
    simp only [Nat.mul_zero] at hu
    rw [show s=t by omega]
  | succ L ih =>
    have step (a:ℕ) (ha:2*a+1≤(b-1)*(L+1)) :
        cfIn b (L+1) a ≤ cfIn b (L+1) (a+1):=by
      rw [Nat.mul_succ] at ha
      have e:=cfIn_slide hb L a
      split at e
      · have h:=ih (s:=a-(b-1)) (t:=a+1) (by omega) (by omega)
        omega
      · omega
    have rising (v:ℕ) (hv:s ≤ v) (hw:2*v≤(b-1)*(L+1)) :
        cfIn b (L+1) s ≤ cfIn b (L+1) v:=by
      induction v,hv using Nat.le_induction with
      | base => exact le_rfl
      | succ v hv iv => exact (iv (by omega)).trans (step v (by omega))
    by_cases h:2*t≤(b-1)*(L+1)
    · exact rising t hst h
    rw [cfIn_symm hb (show t≤(b-1)*(L+1) by omega)]
    exact rising _ (by omega) (by omega)
lemma cf_mono_sum (L:ℕ) {s t:ℕ} (hst:s ≤ t) (hu:s+t≤9*L) :
    cf L s ≤ cf L t:=cfIn_mono_sum (by decide:1<10) L hst hu
end
section
open Finset
lemma cfIn_sum (b L:ℕ) (hb:1 < b) :
    ∑ s ∈ range ((b-1)*L+1), cfIn b L s=b^L:=by
  have hm:Set.MapsTo (fun x => (Nat.digits b x).sum) (↑(range (b^L)):Set ℕ)
      (↑(range ((b-1)*L+1)):Set ℕ):=by
    intro x hx
    have h:=Nat.length_digitsAppend hb L (Finset.mem_range.mp hx)
    have hh:=cf_sum_cap (w:=Nat.digitsAppend b L x)
      (fun d hd => Nat.lt_of_mem_digitsAppend hb L d hd)
    rw [h] at hh
    apply Finset.mem_range.mpr
    simp [Nat.digitsAppend,List.sum_replicate] at hh
    exact Nat.lt_succ_of_le hh
  simpa only [cfIn,cfValues,Finset.card_range] using
    (Finset.card_eq_sum_card_fiberwise hm).symm
lemma cf_ternary (m:ℕ):3^m≤(2*m+1)*cfIn 3 m m:=by
  have bound (s:ℕ) (hs:s ∈ range (2*m+1)):cfIn 3 m s ≤ cfIn 3 m m:=by
    have h:=Finset.mem_range.mp hs
    by_cases e:s ≤ m
    · exact cfIn_mono_sum (by decide) m e (by omega)
    rw [cfIn_symm (by decide:1<3) (show s≤2*m by omega)]
    apply cfIn_mono_sum (by decide) m <;> omega
  have h:=Finset.sum_le_sum bound
  rw [Finset.sum_const,Finset.card_range] at h
  exact (cfIn_sum 3 m (by decide)).symm.trans_le h
lemma cf_lower {m L s:ℕ} (hm:m ≤ L) (hs:m ≤ s) (hu:s+m≤9*L) :
    3^m≤(2*m+1)*cf L s:=by
  refine (cf_ternary m).trans (Nat.mul_le_mul_left _ ?_)
  refine (cfIn_mono_base (by decide:1<3) (show 3≤10 by decide)).trans ?_
  exact (cf_mono _ hm).trans (cf_mono_sum L hs (by omega))
def cfPureValues (L:ℕ):Finset ℕ :=
  (range (9*L+1)).biUnion (fun e => cfValues 10 L (10^(e+1)-1))
def cfPure (L:ℕ):ℕ:=(cfPureValues L).card
lemma cf_pure_mem {x L:ℕ} :
    x ∈ cfPureValues L ↔ x<10^L∧∃ e:ℕ, (decimal x).sum=10^(e+1)-1:=by
  simp only [cfPureValues,Finset.mem_biUnion,Finset.mem_range,cf_mem_values,decimal,List.sum_reverse]
  constructor
  · rintro ⟨e,_,hx,hs⟩
    exact ⟨hx,e,hs⟩
  · rintro ⟨hx,e,he⟩
    have hcap:10^(e+1)-1≤9*L:=by
      by_contra! h
      have hz:=cf_outside h
      rw [cf,cfIn,Finset.card_eq_zero] at hz
      have hm:=cf_mem_values.mpr (And.intro hx he)
      rw [hz] at hm
      simp at hm
    have:=Nat.lt_pow_self (by decide:1<10) (n:=e+1)
    exact ⟨e,by omega,hx,he⟩
lemma cf_pure_sum {L D:ℕ} (hD:9*L<10^D) :
    cfPure L = ∑ e ∈ range D, cf L (10^(e+1)-1):=by
  let row:=fun e:ℕ => cfValues 10 L (10^(e+1)-1)
  have he:cfPureValues L=(range D).biUnion row:=by
    ext x
    rw [cf_pure_mem,Finset.mem_biUnion]
    constructor
    · rintro ⟨hx,e,hs⟩
      rw [decimal,List.sum_reverse] at hs
      have hm:=cf_mem_values.mpr (And.intro hx hs)
      refine ⟨e,Finset.mem_range.mpr ?_,hm⟩
      by_contra! h
      have hp:=Nat.pow_le_pow_right (by decide:0<10) (Nat.succ_le_succ h)
      rw [pow_succ _ D] at hp
      have hz:=cf_outside (L:=L) (s:=10^(e+1)-1) (by omega)
      rw [cf,cfIn,Finset.card_eq_zero] at hz
      rw [hz] at hm
      simp at hm
    · rintro ⟨e,_,hm⟩
      obtain ⟨hx,hs⟩ := cf_mem_values.mp hm
      exact ⟨hx,e,by simpa only [decimal,List.sum_reverse] using hs⟩
  have hd:((range D:Finset ℕ):Set ℕ).PairwiseDisjoint row:=by
    intro e _ d _ hne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have h1:=(cf_mem_values.mp hx).2
    have h2:=(cf_mem_values.mp hy).2
    have h3:0<10^(e+1):=Nat.pow_pos (by decide)
    have h4:0<10^(d+1):=Nat.pow_pos (by decide)
    exact hne (Nat.succ.inj (Nat.pow_right_injective (by decide:2≤10)
      (show 10^(e+1)=10^(d+1) by omega)))
  rw [cfPure,he,Finset.card_biUnion hd]
  rfl
lemma cf_pure_le (L:ℕ):cfPure L≤10^L:=by
  rw [cfPure,←Finset.card_range (10^L)]
  apply Finset.card_le_card
  intro x hx
  exact Finset.mem_range.mpr (cf_pure_mem.mp hx).1
lemma cf_le_pure (L e:ℕ):cf L (10^(e+1)-1) ≤ cfPure L:=by
  unfold cf cfIn cfPure
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hl,hs⟩ := cf_mem_values.mp hx
  exact cf_pure_mem.mpr ⟨hl,e,by simpa only [decimal,List.sum_reverse] using hs⟩
lemma cf_good_sum {L:ℕ} (hL:100 ≤ L) :
    ∃ e:ℕ, 3*L/4+3≤10^(e+1)-1∧10^(e+1)-1+3*L/4≤9*L:=by
  let d:=Nat.log 10 (8*L+1)
  have h1:10^d≤8*L+1:=Nat.pow_log_le_self _ (by omega)
  have h2:8*L+1<10^(d+1):=Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ] at h2
  have hd:0 < d:=by
    by_contra! h
    rw [show d=0 by omega] at h2
    simp at h2
    omega
  refine ⟨d-1,?_⟩
  rw [Nat.sub_add_cancel hd]
  omega
end
section
open Finset
lemma cf_shift (L R d:ℕ) (hd:d<10) :
    (∑ i ∈ range (9*(L+1)+1), (if d ≤ i then cf L (i-d) else 0) * R^i) =
      (∑ j ∈ range (9*L+1), cf L j * R^j) * R^d:=by
  let m:=9*(L+1)+1-d
  rw [show 9*(L+1)+1=d+m by unfold m; omega, Finset.sum_range_add]
  have hz:(∑ i ∈ range d, (if d ≤ i then cf L (i-d) else 0) * R^i)=0:=by
    apply Finset.sum_eq_zero
    intro i hi
    rw [if_neg (Nat.not_le_of_lt (Finset.mem_range.mp hi)),zero_mul]
  rw [hz,zero_add,Finset.sum_mul]
  calc
    _ = ∑ i ∈ range m, cf L i * R^i * R^d:=by
      apply Finset.sum_congr rfl
      intro i _
      rw [if_pos (Nat.le_add_right d i), Nat.add_sub_cancel_left,Nat.add_comm d i,pow_add,mul_assoc]
    _=_:=by
      symm
      apply Finset.sum_subset
      · exact Finset.range_mono (by unfold m; omega)
      · intro i _ hi
        rw [Finset.mem_range] at hi
        rw [cf_outside (by omega:9*L < i),zero_mul,zero_mul]
lemma cf_poly (L R:ℕ) :
    (∑ i ∈ range (9*L+1), cf L i * R^i)=(∑ d ∈ range 10, R^d)^L:=by
  induction L with
  | zero =>
    simp [cf,cfIn_zero_width]
  | succ L ih =>
    simp_rw [cf_succ,Finset.sum_mul]
    rw [Finset.sum_comm,pow_succ,←ih,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun d hd => cf_shift L R d (Finset.mem_range.mp hd))
lemma cf_extract (f:ℕ → ℕ) {R:ℕ} (h:∀ i, f i < R) (n i:ℕ) (hi:i < n) :
    ((∑ k ∈ range n, f k * R^k) / R^i) % R=f i:=by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    have hr:=Nat.zero_lt_of_lt (h 0)
    rw [Finset.sum_range_succ']
    simp_rw [pow_succ,←mul_assoc]
    rw [←Finset.sum_mul,pow_zero,mul_one,mul_comm _ R]
    cases i with
    | zero =>
      rw [pow_zero,Nat.div_one,Nat.mul_add_mod,Nat.mod_eq_of_lt (h 0)]
    | succ i =>
      rw [pow_succ',←Nat.div_div_eq_div_mul,Nat.mul_add_div hr,Nat.div_eq_of_lt (h 0),add_zero]
      exact ih (fun k => f (k+1)) (fun k => h (k+1)) i (by omega)
def cfPacked (L s:ℕ):ℕ :=
  if s≤9*L then
    let R:=10^L+1
    (((∑ d ∈ range 10, R^d)^L) / R^s) % R
  else 0
lemma cf_eval (L s:ℕ):cf L s=cfPacked L s:=by
  unfold cfPacked
  split
  · rename_i h
    dsimp only
    rw [←cf_poly]
    exact (cf_extract (cf L) (fun i => Nat.lt_succ_of_le (cf_bound L i))
      _ s (by omega)).symm
  · exact cf_outside (by omega)
lemma cfPure_eval {L D:ℕ} (hD:9*L<10^D) :
    cfPure L = ∑ e ∈ range D, cfPacked L (10^(e+1)-1):=by
  rw [cf_pure_sum hD]
  exact Finset.sum_congr rfl (fun e _ => cf_eval _ _)
end
section
open Finset
def cfInsert (w:List ℕ) (i:ℕ) (v:List ℕ):List ℕ :=
  v.take i++(w.reverse++v.drop i)
lemma cf_insert_len (w:List ℕ) (i:ℕ) (v:List ℕ) :
    (cfInsert w i v).length=w.length+v.length:=by
  simp only [cfInsert,List.length_append,List.length_take,List.length_reverse,List.length_drop]
  omega
lemma cf_insert_sum (w:List ℕ) (i:ℕ) (v:List ℕ) :
    (cfInsert w i v).sum=w.sum+v.sum:=by
  have h:=congrArg List.sum (List.take_append_drop i v)
  rw [List.sum_append] at h
  simp only [cfInsert,List.sum_append,List.sum_reverse]
  omega
lemma cf_insert_valid {w v:List ℕ} (hw:∀ d ∈ w, d<10)
    (hv:∀ d ∈ v, d<10) (i:ℕ):∀ d ∈ cfInsert w i v, d<10:=by
  intro d hd
  simp only [cfInsert,List.mem_append,List.mem_reverse] at hd
  rcases hd with he|he|he
  · exact hv d (List.mem_of_mem_take he)
  · exact hw d he
  · exact hv d (List.mem_of_mem_drop he)
lemma cf_insert_inj {w v v':List ℕ} {i:ℕ} (hl:v.length=v'.length)
    (he:cfInsert w i v=cfInsert w i v'):v=v':=by
  unfold cfInsert at he
  obtain ⟨h₁,h₂⟩ := List.append_inj he (by simp [hl])
  have h₃:=List.append_inj_right h₂ rfl
  exact (List.take_append_drop i v).symm.trans ((congrArg₂ List.append h₁ h₃).trans
    (List.take_append_drop i v'))
def cfSources (L s:ℕ) (w:List ℕ):Finset (ℕ × List ℕ) :=
  range (L-w.length+1) ×ˢ cfWords 10 (L-w.length) (s-w.sum)
def cfMark (k:ℕ) (w:List ℕ) (p:ℕ × List ℕ):ℕ × ℕ :=
  (Nat.ofDigits 10 (cfInsert w p.1 p.2), p.1+k)
def cfPositions (L s k:ℕ) (w:List ℕ):Finset (ℕ × ℕ) :=
  if w.length ≤ L ∧ w.sum ≤ s then (cfSources L s w).image (cfMark k w) else ∅
lemma cf_mark_inj {L s k:ℕ} {w:List ℕ} (hw:∀ d ∈ w, d<10) :
    Set.InjOn (cfMark k w) (↑(cfSources L s w)):=by
  rintro ⟨i,v⟩ hv ⟨j,z⟩ hz h
  obtain ⟨hv₁,_,hv₂⟩ := (cf_mem_word (by decide:1<10)).mp (Finset.mem_product.mp hv).2
  obtain ⟨hz₁,_,hz₂⟩ := (cf_mem_word (by decide:1<10)).mp (Finset.mem_product.mp hz).2
  simp only [cfMark,Prod.mk.injEq] at h
  have he:i=j:=Nat.add_right_cancel h.2
  subst j
  have hlen:=hv₁.trans hz₁.symm
  have hw':=Nat.ofDigits_inj_of_len_eq (by decide:1<10)
    (by rw [cf_insert_len,cf_insert_len,hlen])
    (cf_insert_valid hw hv₂ i) (cf_insert_valid hw hz₂ i) h.1
  exact Prod.ext rfl (cf_insert_inj hlen hw')
lemma cf_positions_card (L s k:ℕ) {w:List ℕ} (hw:∀ d ∈ w, d<10) :
    (cfPositions L s k w).card =
      if w.length ≤ L ∧ w.sum ≤ s then (L-w.length+1)*cf (L-w.length) (s-w.sum) else 0:=by
  unfold cfPositions
  split
  · rw [Finset.card_image_of_injOn (cf_mark_inj hw),cfSources,Finset.card_product,
      Finset.card_range,cf_words_card]
    rfl
  · rfl
lemma cf_trim {x a:ℕ} {w u v:List ℕ} (ha:a≠0) (t:ℕ)
    (he:List.replicate t 0++decimal x=u++((a::w)++v)) :
    ∃ z:List ℕ, decimal x=z++((a::w)++v):=by
  induction t generalizing u with
  | zero => exact ⟨u,by simpa using he⟩
  | succ t ih =>
    cases u with
    | nil =>
      simp only [List.replicate_succ,List.cons_append,List.nil_append,List.cons.injEq] at he
      exact (ha he.1.symm).elim
    | cons b u =>
      simp only [List.replicate_succ,List.cons_append,List.cons.injEq] at he
      exact ih he.2
lemma cf_positions_mem {L s k a x i:ℕ} {w:List ℕ} (ha:a≠0)
    (hw:∀ d ∈ a::w, d<10) (hm:(x,i) ∈ cfPositions L s k (a::w)) :
    x<10^L∧(decimal x).sum=s ∧
      ∃ u v:List ℕ, decimal x=u++((a::w)++v) ∧ i=v.length+k:=by
  unfold cfPositions at hm
  split at hm
  · rename_i h
    obtain ⟨⟨j,y⟩,hy,e⟩ := Finset.mem_image.mp hm
    obtain ⟨hj,hy'⟩ := Finset.mem_product.mp hy
    obtain ⟨hl,hs,hd⟩ := (cf_mem_word (by decide:1<10)).mp hy'
    have hj':=Finset.mem_range.mp hj
    change j < L-(a::w).length+1 at hj'
    change y.length=_ at hl
    change y.sum=_ at hs
    simp only [cfMark,Prod.mk.injEq] at e
    rcases e with ⟨rfl,rfl⟩
    have hl':(cfInsert (a::w) j y).length=L:=by
      rw [cf_insert_len,hl,Nat.add_sub_cancel' h.1]
    have hd':=cf_insert_valid hw hd j
    refine ⟨?_,?_,?_⟩
    · simpa only [hl'] using Nat.ofDigits_lt_base_pow_length (by decide:1<10) hd'
    · rw [decimal,List.sum_reverse,Nat.sum_digits_ofDigits_eq_sum (by decide:1<10)
        (l:=L) (L:=cfInsert (a::w) j y) ⟨hl',hd'⟩,cf_insert_sum,hs,Nat.add_sub_cancel' h.2]
    · have he:=(Nat.setInvOn_digitsAppend_ofDigits (by decide:1<10) L).1
        (show cfInsert (a::w) j y∈{u:List ℕ | u.length=L∧∀ d ∈ u, d<10}
          from ⟨hl',hd'⟩)
      unfold Nat.digitsAppend at he
      have hr:=congrArg List.reverse he
      rw [List.reverse_append,List.reverse_replicate] at hr
      conv_rhs at hr =>
        rw [cfInsert,List.reverse_append,List.reverse_append,List.reverse_reverse,List.append_assoc]
      obtain ⟨z,hz⟩ := cf_trim ha _ hr
      refine ⟨z,(y.take j).reverse,hz,?_⟩
      rw [List.length_reverse,List.length_take,min_eq_left (by omega)]
  · simp at hm
end
section
open Finset
def cfGuardOK (p:ℕ × ℕ × ℕ):Prop :=
  1 ≤ p.1 ∧ p.1<10∧1 ≤ p.2.2 ∧ p.2.2<10
def cfBlock (p:ℕ × ℕ × ℕ) (R:ℕ → ℕ):List ℕ :=
  p.1 :: (List.replicate p.2.1 0++(1 :: p.2.2 :: List.replicate (R p.2.2) 0))
def cfHit (p:ℕ × ℕ × ℕ) (R:ℕ → ℕ) (x i:ℕ):Prop :=
  ∃ u v:List ℕ,
    decimal x=(u++(p.1 :: List.replicate p.2.1 0)) ++
      (1 :: p.2.2 :: (List.replicate (R p.2.2) 0++v)) ∧
    i=v.length + R p.2.2+1
def cfForGuard (L s:ℕ) (p:ℕ × ℕ × ℕ) (R:ℕ → ℕ):Finset (ℕ × ℕ) :=
  cfPositions L s (R p.2.2+1) (cfBlock p R)
def cfGuardTerm (L s:ℕ) (p:ℕ × ℕ × ℕ) (R:ℕ → ℕ):ℕ :=
  let w:=p.2.1 + R p.2.2+3
  let t:=p.1+1 + p.2.2
  if w ≤ L ∧ t ≤ s then (L-w+1)*cf (L-w) (s-t) else 0
def cfGuards (L:ℕ) (S:Finset ℕ) (P:Finset (ℕ × ℕ × ℕ)) (R:ℕ → ℕ) :
    Finset (ℕ × ℕ) :=
  (S ×ˢ P).biUnion (fun q => cfForGuard L q.1 q.2 R)
lemma cf_block_digits {p:ℕ × ℕ × ℕ} (hp:cfGuardOK p) (R:ℕ → ℕ) :
    ∀ d ∈ cfBlock p R, d<10:=by
  intro d hd
  simp only [cfBlock,List.mem_cons,List.mem_append,List.mem_replicate] at hd
  unfold cfGuardOK at hp
  omega
lemma cf_guard_at {L s x i:ℕ} {p:ℕ × ℕ × ℕ} {R:ℕ → ℕ}
    (hp:cfGuardOK p) (hx:(x,i) ∈ cfForGuard L s p R) :
    x<10^L∧(decimal x).sum=s ∧ cfHit p R x i:=by
  obtain ⟨hl,hs,u,v,he,hi⟩ := cf_positions_mem (Nat.ne_of_gt hp.1)
    (cf_block_digits hp R) hx
  refine ⟨hl,hs,u,v,?_,by omega⟩
  simpa only [List.append_assoc,List.cons_append] using he
lemma cf_for_guard_card (L s:ℕ) {p:ℕ × ℕ × ℕ} (hp:cfGuardOK p) (R:ℕ → ℕ) :
    (cfForGuard L s p R).card=cfGuardTerm L s p R:=by
  have hl:(cfBlock p R).length=p.2.1 + R p.2.2+3:=by
    simp only [cfBlock,List.length_cons,List.length_append,List.length_replicate]
    omega
  have hs:(cfBlock p R).sum=p.1+1 + p.2.2:=by
    simp [cfBlock,List.sum_replicate,add_assoc]
  rw [cfForGuard,cf_positions_card _ _ _ (cf_block_digits hp R),hl,hs]
  rfl
lemma cf_gap_unique {a b g h:ℕ} {u v:List ℕ} (ha:1 ≤ a) (hb:1 ≤ b)
    (he:List.replicate g 0++a::u=List.replicate h 0++b::v) :
    a=b ∧ g=h:=by
  induction g generalizing h with
  | zero =>
    cases h <;> simp [List.replicate_succ] at he ⊢ <;> omega
  | succ g ih =>
    cases h with
    | zero =>
      simp only [List.replicate_succ,List.replicate_zero,List.nil_append,List.cons_append,
        List.cons.injEq] at he
      omega
    | succ h =>
      rw [List.replicate_succ,List.replicate_succ,List.cons_append,List.cons_append] at he
      obtain ⟨he₁,he₂⟩ := ih (List.cons.inj he).2
      exact ⟨he₁,congrArg Nat.succ he₂⟩
lemma cf_hit_unique {p q:ℕ × ℕ × ℕ} {R:ℕ → ℕ} {x i:ℕ}
    (hp:cfGuardOK p) (hq:cfGuardOK q)
    (hx:cfHit p R x i) (hy:cfHit q R x i):p=q:=by
  obtain ⟨u,v,he,hi⟩ := hx
  obtain ⟨u',v',he',hi'⟩ := hy
  have hlen:(1 :: p.2.2 :: (List.replicate (R p.2.2) 0++v)).length =
      (1 :: q.2.2 :: (List.replicate (R q.2.2) 0++v')).length:=by
    simp only [List.length_cons,List.length_append,List.length_replicate]
    omega
  have h:=he.symm.trans he'
  have hd:=(List.cons.inj (List.cons.inj (List.append_inj_right' h hlen)).2).1
  have ha:=congrArg List.reverse (List.append_inj_left' h hlen)
  simp only [List.reverse_append,List.reverse_cons,List.reverse_replicate,List.append_assoc,
    List.singleton_append] at ha
  obtain ⟨h₁,h₂⟩ := cf_gap_unique hp.1 hq.1 ha
  exact Prod.ext h₁ (Prod.ext h₂ hd)
lemma cf_guards_mem {L x i:ℕ} {S:Finset ℕ} {P:Finset (ℕ × ℕ × ℕ)}
    {R:ℕ → ℕ} (hp:∀ p ∈ P, cfGuardOK p) (hx:(x,i) ∈ cfGuards L S P R) :
    x<10^L∧(decimal x).sum ∈ S∧∃ p ∈ P, cfHit p R x i:=by
  obtain ⟨⟨s,p⟩,hm,he⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨hs,hp'⟩ := Finset.mem_product.mp hm
  obtain ⟨hl,hds,hi⟩ := cf_guard_at (hp p hp') he
  exact ⟨hl,hds.symm ▸ hs,p,hp',hi⟩
lemma cf_guards_card (L:ℕ) (S:Finset ℕ) {P:Finset (ℕ × ℕ × ℕ)}
    (R:ℕ → ℕ) (hp:∀ p ∈ P, cfGuardOK p) :
    (cfGuards L S P R).card = ∑ s ∈ S, ∑ p ∈ P, cfGuardTerm L s p R:=by
  let row:=fun q:ℕ × (ℕ × ℕ × ℕ) => cfForGuard L q.1 q.2 R
  have hd:(↑(S ×ˢ P):Set (ℕ × ℕ × ℕ × ℕ)).PairwiseDisjoint row:=by
    rintro ⟨s,p⟩ h₁ ⟨t,q⟩ h₂ hne
    have hp':=hp p (Finset.mem_product.mp h₁).2
    have hq':=hp q (Finset.mem_product.mp h₂).2
    apply Finset.disjoint_left.mpr
    rintro ⟨x,i⟩ hx hy
    obtain ⟨_,hs,hx'⟩ := cf_guard_at hp' hx
    obtain ⟨_,ht,hy'⟩ := cf_guard_at hq' hy
    exact hne (Prod.ext (hs.symm.trans ht) (cf_hit_unique hp' hq' hx' hy'))
  change ((S ×ˢ P).biUnion row).card=_
  rw [Finset.card_biUnion hd,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro s _
  exact Finset.sum_congr rfl (fun p h => cf_for_guard_card L s (hp p h) R)
end
section
open Finset
def cfGuardWitness (L s t K:ℕ):Prop :=
  ∃ G:Finset (ℕ × ℕ), K < G.card∧∀ x i, (x,i) ∈ G →
    x<10^L∧(decimal x).sum=s ∧
    ∃ a g d r:ℕ, ∃ u v:List ℕ,
      1 ≤ a ∧ a<10∧1 ≤ g∧1 ≤ d ∧ d<10 ∧ t ≤ a*10^g ∧
      9*(K+1)<(10+d)*10^r ∧
      decimal x=(u++(a :: List.replicate g 0)) ++
        (1 :: d :: (List.replicate r 0++v)) ∧ i=v.length + r+1
def cfGate (t K r:ℕ) (p:ℕ × ℕ × ℕ):Prop :=
  1 ≤ p.1 ∧ p.1<10∧1 ≤ p.2.1∧1 ≤ p.2.2 ∧ p.2.2<10 ∧
  t ≤ p.1*10^p.2.1∧9*(K+1)<(10+p.2.2)*10^r
instance cfGateDec (t K r:ℕ) (p:ℕ × ℕ × ℕ):Decidable (cfGate t K r p):=by
  unfold cfGate
  infer_instance
def cfGateCount (L s r:ℕ) (p:ℕ × ℕ × ℕ):ℕ :=
  let w:=p.2.1+r+3
  let t:=p.1+1+p.2.2
  if w ≤ L ∧ t ≤ s then (L-w+1)*cfPacked (L-w) (s-t) else 0
lemma cf_guard_witness {L s t K:ℕ} (P:Finset (ℕ × ℕ × ℕ)) (r:ℕ)
    (hp:∀ p ∈ P, cfGate t K r p)
    (hc:K < ∑ p ∈ P, cfGuardTerm L s p (fun _ => r)) :
    cfGuardWitness L s t K:=by
  have ok (p) (h:p ∈ P):cfGuardOK p:=by
    obtain ⟨a,b,_,d,e,_⟩ := hp p h
    exact ⟨a,b,d,e⟩
  refine ⟨cfGuards L {s} P (fun _ => r),?_,?_⟩
  · rw [cf_guards_card L {s} _ ok,Finset.sum_singleton]
    exact hc
  · intro x i hx
    obtain ⟨hl,hs,p,hm,u,v,he,hi⟩ := cf_guards_mem ok hx
    obtain ⟨a,b,c,d,e,f,g⟩ := hp p hm
    exact ⟨hl,Finset.mem_singleton.mp hs,p.1,p.2.1,p.2.2,r,u,v,a,b,c,d,e,f,g,he,hi⟩
lemma cf_guard_packed {L s t K:ℕ} (P:Finset (ℕ × ℕ × ℕ)) (r:ℕ)
    (hp:∀ p ∈ P, cfGate t K r p)
    (hc:K < ∑ p ∈ P, cfGateCount L s r p) :
    cfGuardWitness L s t K:=by
  apply cf_guard_witness P r hp
  have h (p:ℕ × ℕ × ℕ):cfGuardTerm L s p (fun _ => r)=cfGateCount L s r p:=by
    simp only [cfGuardTerm,cfGateCount,cf_eval]
  simp_rw [h]
  exact hc
def cfGate11:Finset (ℕ × ℕ × ℕ) :=
  (Icc 2 5 ×ˢ (Icc 1 3 ×ˢ Icc 1 5)).filter (fun p => p.2.1≠1∨3 ≤ p.1)
def cfGate21:Finset (ℕ × ℕ × ℕ):=Icc 5 9 ×ˢ ({1} ×ˢ Icc 4 9)
lemma cf_guard_11:cfGuardWitness 11 9 30 1200:=by
  apply cf_guard_packed cfGate11 3
  · decide +kernel
  · decide +kernel
lemma cf_guard_19:cfGuardWitness 19 99 40 200000:=by
  apply cf_guard_packed {(9,1,9)} 5
  · decide +kernel
  · decide +kernel
lemma cf_guard_21:cfGuardWitness 21 99 40 3800000:=by
  apply cf_guard_packed cfGate21 7
  · decide +kernel
  · decide +kernel
lemma cf_guard_105:cfGuardWitness 105 99 1000 (10^40):=by
  apply cf_guard_packed {(1,3,1)} 41
  · decide +kernel
  · decide +kernel
end
section
open Finset
lemma cf_ternary_growth {q:ℕ} (hq:40 ≤ q) :
    (18*q+1)*10^(4*q)<3^(9*q):=by
  induction q,hq using Nat.le_induction with
  | base => decide +kernel
  | succ q hq ih =>
    rw [Nat.mul_succ 4 q,Nat.mul_succ 9 q,pow_add,pow_add]
    have hh:=Nat.mul_le_mul_right (10^(4*q))
      (show (18*(q+1)+1)*10^4≤(18*q+1)*3^9 by omega)
    calc
      _=((18*(q+1)+1)*10^4)*10^(4*q):=by ring
      _≤((18*q+1)*3^9)*10^(4*q):=hh
      _=((18*q+1)*10^(4*q))*3^9:=by ring
      _<_:=Nat.mul_lt_mul_of_pos_right ih (by decide)
lemma cf_pure_pow {q L:ℕ} (hq:40 ≤ q) (hl:12*q ≤ L) :
    10^(4*q) < cfPure L:=by
  obtain ⟨e,h1,h2⟩ := cf_good_sum (by omega:100 ≤ L)
  have h:=cf_lower (by omega:9*q ≤ L)
    (by omega:9*q≤10^(e+1)-1) (by omega:10^(e+1)-1+9*q≤9*L)
  rw [show 2*(9*q)+1=18*q+1 by omega] at h
  refine lt_of_lt_of_le ?_ (cf_le_pure L e)
  by_contra! hn
  exact (cf_ternary_growth hq).not_ge (h.trans (Nat.mul_le_mul_left _ hn))
lemma cf_pure_50 {p:ℕ} (hp:40 ≤ p):10^(9*p) < cfPure (50*p):=by
  exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide:0<10) (by omega:9*p≤4*(3*p)))
    (cf_pure_pow (by omega:40≤3*p) (by omega))
lemma cf_pure_fifth {k:ℕ} (hk:2500 ≤ k):10^110 < cfPure (k/5):=by
  exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide:0<10) (by decide:110≤4*40))
    (cf_pure_pow le_rfl (by omega))
lemma cf_pure_fifth' {k:ℕ} (hk:200000 ≤ k):10^12025 < cfPure (k/5):=by
  exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide:0<10) (by decide:12025≤4*3300))
    (cf_pure_pow (by decide) (by omega))
lemma cf_pure_third {k:ℕ} (hk:2500 ≤ k) :
    10^((k+9)/10) < cfPure (k/3):=by
  exact lt_of_le_of_lt
    (Nat.pow_le_pow_right (by decide:0<10) (by omega:(k+9)/10≤4*(k/40+1)))
    (cf_pure_pow (by omega) (by omega))
end
section
open Finset
lemma cf_row11 {v:ℕ} (hv:v≤2371) :
    8≤12 ∧ v+1≤2^12∧9*11<10^3 ∧
    cfPure 11+((3+1)*((v+1)*(3*12+1))+12)<10^6:=by
  have h:cfPure 11=92379:=by
    rw [cfPure_eval (D:=3) (by decide)]
    decide +kernel
  omega
lemma cf_row19 {v:ℕ} (hv:v≤134000) :
    8≤18 ∧ v+1≤2^18∧9*19<10^3 ∧
    cfPure 19+((3+1)*((v+1)*(3*18+1))+12)<10^18:=by
  have h:cfPure 19=179423028090165170:=by
    rw [cfPure_eval (D:=3) (by decide)]
    decide +kernel
  omega
lemma cf_row21 {v:ℕ} (hv:v≤130000000) :
    8≤27 ∧ v+1≤2^27∧9*21<10^3 ∧
    cfPure 21+((3+1)*((v+1)*(3*27+1))+12)<3*10^19:=by
  have h:cfPure 21=28426639840842030690:=by
    rw [cfPure_eval (D:=3) (by decide)]
    decide +kernel
  omega
lemma cf_row105_bound:cfPure 105<10^61:=by
  rw [cfPure_eval (D:=3) (by decide)]
  decide +kernel
lemma cf_row105_lower {v:ℕ} (hv:v≤127601) :
    8≤17 ∧ v+1≤2^17∧9*105<10^3 ∧
    cfPure 105+((3+1)*((v+1)*(3*17+1))+12)<10^61:=by
  have h:cfPure 105≤10^61 - 10^9:=by
    rw [cfPure_eval (D:=3) (by decide)]
    decide +kernel
  omega
lemma cf_row105_upper {v:ℕ} (hv:v≤10^61) :
    8≤203 ∧ v+1≤2^203∧9*105<10^3 ∧
    cfPure 105+((3+1)*((v+1)*(3*203+1))+12)<10^70:=by
  have h:=cf_row105_bound
  omega
lemma cf_row6_factor {p:ℕ} (hp:40 ≤ p) :
    (p+1)*(3*(31*p)+1)+12≤10^p:=by
  induction p,hp using Nat.le_induction with
  | base => decide +kernel
  | succ p hp ih =>
    rw [pow_succ]
    exact le_trans (by nlinarith) (Nat.mul_le_mul_right 10 ih)
lemma cf_two_power {p:ℕ} (hp:40 ≤ p):10^(9*p)<2^(31*p):=by
  rw [pow_mul,pow_mul]
  exact Nat.pow_lt_pow_left (by decide) (by omega)
lemma cf_30:(10^6+1)*(3*20+1) < cf 33 30:=by
  rw [cf_eval]
  decide +kernel
lemma cf_40:(3*10^19+1)*(3*65+1) < cf 44 40:=by
  rw [cf_eval]
  decide +kernel
lemma cf_200:(10^70+1)*(3*233+1) < cf 220 200:=by
  rw [cf_eval]
  decide +kernel
end
section
open Finset
lemma cf_mul (m L t k:ℕ) :
    cf m t * cf L k ≤ cf (m+L) (t+k):=by
  unfold cf
  rw [←cf_words_card,←cf_words_card,←cf_words_card,←Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun p:List ℕ × List ℕ => p.1++p.2)
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp h
    obtain ⟨hl,hs,hd⟩ := (cf_mem_word (by decide:1<10)).mp ha
    obtain ⟨hl',hs',hd'⟩ := (cf_mem_word (by decide:1<10)).mp hb
    apply (cf_mem_word (by decide:1<10)).mpr
    refine ⟨by rw [List.length_append,hl,hl'],by rw [List.sum_append,hs,hs'],?_⟩
    intro d he
    exact (List.mem_append.mp he).elim (hd d) (hd' d)
  · rintro ⟨a,b⟩ h ⟨c,d⟩ h' e
    have hl:=((cf_mem_word (by decide:1<10)).mp (Finset.mem_product.mp h).1).1
    have hl':=((cf_mem_word (by decide:1<10)).mp (Finset.mem_product.mp h').1).1
    obtain ⟨he,he'⟩ := List.append_inj e (hl.trans hl'.symm)
    exact Prod.ext he he'
lemma cf_pos {L s:ℕ} (hs:s≤9*L):1 ≤ cf L s:=by
  have h:cf 0 0=1:=by simp [cf,cfIn_zero_width]
  rw [←h]
  exact (cf_mono 0 (Nat.zero_le L)).trans
    (cf_mono_sum L (Nat.zero_le s) (by omega))
lemma cf_suffix_le {L k s m:ℕ} (hs:k ≤ s) (hm:s-k≤9*m) :
    cf L k ≤ cf (m+L) s:=by
  have h:=(Nat.mul_le_mul_right (cf L k) (cf_pos hm)).trans
    (cf_mul m L (s-k) k)
  rwa [one_mul,Nat.sub_add_cancel hs] at h
lemma cf_fresh {L s:ℕ} (u:Finset ℕ) (h:u.card < cf L s) :
    ∃ x:ℕ, x ∉ u∧(decimal x).sum=s ∧ x<10^L:=by
  by_contra! hn
  apply (Nat.not_le_of_gt h)
  rw [cf_card]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hl,hs⟩ := Finset.mem_filter.mp hx
  by_contra he
  exact (hn x he hs).not_gt (Finset.mem_range.mp hl)
lemma cf_suffix_fresh {L k s m:ℕ} (u:Finset ℕ) (h:u.card < cf L k)
    (hs:k ≤ s) (hm:s-k≤9*m) :
    ∃ x:ℕ, x ∉ u∧(decimal x).sum=s ∧ x<10^(m+L) :=
  cf_fresh u (h.trans_le (cf_suffix_le hs hm))
lemma cf_pure_missing {L:ℕ} (u:Finset ℕ) (h:u.card < cfPure L) :
    ∃ x:ℕ, x ∉ u∧(∃ e:ℕ, (decimal x).sum=10^(e+1)-1) ∧ x<10^L:=by
  have hm:¬ cfPureValues L ⊆ u:=fun he => (Nat.not_le_of_gt h) (Finset.card_le_card he)
  obtain ⟨x,hx,hu⟩ := Finset.not_subset.mp hm
  obtain ⟨hl,hs⟩ := cf_pure_mem.mp hx
  exact ⟨x,hu,hs,hl⟩
lemma cf_40_wide:3*10^19 < cf 80 40:=by
  rw [cf_eval]
  decide +kernel
end

/-! Rough digits and the number of exceptional words -/
def zeroStarts:List ℕ → ℕ
| [] => 0
| d::ds => (if d≠0 ∧ ds.head?=some 0 then 1 else 0) + zeroStarts ds
def rough (w:List ℕ):=mids w + zeroStarts w
lemma zeros_join (u v:List ℕ) :
    zeroStarts u + zeroStarts v ≤ zeroStarts (u++v) ∧
    (v.head? ≠ some 0 → zeroStarts (u++v)=zeroStarts u + zeroStarts v):=by
  induction u with
  | nil => simp [zeroStarts]
  | cons d t ih =>
    simp only [List.cons_append,zeroStarts]
    cases t with
    | nil =>
      simp only [List.nil_append,List.head?_nil,reduceCtorEq,and_false,
        ↓reduceIte,zeroStarts,Nat.add_zero,Nat.zero_add]
      constructor
      · omega
      · intro h; simp [h]
    | cons x t =>
      by_cases hd:d=0 <;> by_cases hx:x=0 <;> simp [hd,hx] at ih ⊢ <;>
        exact ⟨by omega,fun h => by have:=ih.2 h;omega⟩
lemma rough_join (u v:List ℕ) :
    rough u + rough v ≤ rough (u++v) ∧
    (v.head? ≠ some 0 → rough (u++v)=rough u + rough v):=by
  have h:=zeros_join u v
  simp only [rough,mids,List.filter_append,List.length_append]
  exact ⟨by omega,fun hv => by rw [h.2 hv];omega⟩
lemma rough_le {u v:List ℕ} (h:u <+: v):rough u ≤ rough v:=by
  obtain ⟨r,rfl⟩ := h
  exact (Nat.le_add_right _ _).trans (rough_join u r).1
lemma zeros_capacity (w:List ℕ) :
    zeroStarts w+(if w.head?=some 0 then 1 else 0) ≤ w.count 0 ∧
    zeroStarts w ≤ nonzeros w:=by
  induction w with
  | nil => simp [nonzeros,zeroStarts]
  | cons d t ih =>
    unfold nonzeros at *
    by_cases h:d=0
    · subst d; simp [zeroStarts];omega
    · by_cases hl:t.head?=some 0 <;> simp [h,hl,zeroStarts] at ih ⊢ <;> omega
lemma no_rough {w:List ℕ} (hh:w.head? ≠ some 0) (hn:rough w=0) :
    w=List.replicate w.length 9:=by
  unfold rough mids at hn
  induction w with
  | nil => rfl
  | cons d t ih =>
    have hd:d≠0:=by simpa using hh
    simp [List.filter_cons,hd,zeroStarts] at hn
    have hv:d=9:=by
      by_contra he
      simp [he] at hn
    subst d
    have ht:t.head? ≠ some 0:=by
      intro e
      simp [e] at hn
    rw [List.length_cons,List.replicate_succ]
    exact congrArg (List.cons 9) (ih ht (by simpa [ht] using hn))
lemma rough_digit {x q:ℕ} {xs:List ℕ} (hq:8 ≤ q)
    (hc:xs.length<2^q) (hp:0 < x)
    (hg:∀ y:ℕ, 0 < y → y < x→(decimal y).sum=(decimal x).sum → y ∈ xs) :
    rough (decimal x)≤3*q:=by
  have hw:=few_intermediate hq hc hp hg
  have hz:=zeros_capacity (decimal x)
  unfold rough
  omega
lemma rough_small (w:List ℕ) (hd:∀ d ∈ w, d<10):rough w ≤ w.length:=by
  have h:=zeros_capacity w
  have h':=write_word_stats w hd
  unfold rough
  omega
lemma rough_nil:rough []=0:=rfl
lemma rough_append (u:List ℕ) (x:ℕ) :
    rough (u++decimal x)=rough u + rough (decimal x) :=
  (rough_join u _).2 (head_clean _)
lemma rough_sources (xs:List ℕ) {q:ℕ}
    (h:∀ x ∈ xs, rough (decimal x) ≤ q) :
    rough (xs.flatMap decimal) ≤ xs.length * q:=by
  induction xs with
  | nil => simp [rough_nil]
  | cons x t ih =>
    have hl:=h x (by simp)
    have hr:=ih (fun y hy => h y (by simp [hy]))
    rw [List.flatMap_cons,(rough_join _ _).2 (head_of_source t),List.length_cons,Nat.succ_mul]
    omega
lemma rough_token_cost (xs:List ℕ) :
    ((xs.map (fun y => (decimal y).sum)).count 1) ≤
    (xs.flatMap (fun y => decimal (decimal y).sum)).count 1:=by
  induction xs with
  | nil => simp
  | cons x t ih =>
    rw [List.map_cons,List.count_cons,List.flatMap_cons,List.count_append]
    by_cases h:(decimal x).sum=1
    · have ho:(decimal 1).count 1=1:=by decide
      simp [h,ho];omega
    · simp [h];omega
section
variable {a:ℕ → List ℕ} (ini:Start a) (st:Steps a)
include ini st
lemma rough_word {t q:ℕ} (hq:8 ≤ q) (ht:t≤2^q) :
    ∀ x ∈ a t, rough (decimal x)≤3*q:=by
  have seq:=first_follows ini st
  have len:=natural_length seq (show a 0=[] by rw [ini _ (by decide),firstTerms])
  induction t with
  | zero =>
    rw [ini 0 (by decide),firstTerms]
    simp
  | succ t ih =>
    rcases lt_or_ge t 11 with h|h
    · intro x hx
      have hp:=(prior seq (by omega:t+1≤19)).subset hx
      rw [initial_nineteen ini st] at hp
      have hm:∀ y∈[1,2,3,4,5,6,7,8,9,109,18,10,17,19,89,100,27,26,36], rough (decimal y)≤3 :=
        by decide +kernel
      exact (hm x hp).trans (by omega)
    obtain ⟨p,x,_,g,e⟩ := st t h
    rw [e]
    intro y hy
    rcases List.mem_append.mp hy with f|f
    · exact ih (by omega) _ f
    · obtain rfl:=List.mem_singleton.mp f
      exact rough_digit hq (by rw [len];omega:(a t).length<2^q)
        (chosen_token g).1 g.1.2.2.2
lemma rough_source {t q:ℕ} (hq:8 ≤ q) (ht:t≤2^q) :
    rough (W a t) ≤ t*(3*q):=by
  have h:=rough_sources _ (rough_word ini st hq ht)
  rw [natural_length (first_follows ini st) (show a 0=[] by rw [ini _ (by decide),firstTerms])] at h
  exact h
lemma rough_read {t q:ℕ} (hq:8 ≤ q) (ht:J a t+1≤2^q) :
    rough (D a t)≤(J a t+1)*(3*q) :=
  (rough_le (J_rest ini st t)).trans (rough_source ini st hq ht)
lemma clock_h {t q:ℕ} (hq:8 ≤ q) (ht:J a t+1≤2^q) :
    H a t≤(J a t+1)*(2*q):=by
  rw [mul_comm]
  exact (rough_token_cost _).trans ((count_one_pre (J_rest ini st t)).trans (ones_read ini st hq ht))
end
def readNum (w:List ℕ):=Nat.ofDigits 10 w.reverse
lemma read_decimal (x:ℕ):readNum (decimal x)=x:=by
  simp [readNum,decimal,Nat.ofDigits_digits]
lemma read_join (u v:List ℕ) :
    readNum (u++v)=readNum v+10^v.length * readNum u:=by
  simp only [readNum,List.reverse_append,Nat.ofDigits_append,List.length_reverse]
lemma read_zero (n:ℕ):readNum (List.replicate n 0)=0:=by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ',read_join,ih]
    simp [readNum]
lemma read_one_more (u:List ℕ) (d:ℕ) :
    readNum (u++[d])=d+10*readNum u:=by
  rw [read_join]
  simp [readNum]
lemma read_grow (u v:List ℕ) (hv:v≠[]) :
    10*readNum u ≤ readNum (u++v):=by
  rw [read_join]
  have h:10≤10^v.length:=(show 10≤10^1 by decide).trans
    (Nat.pow_le_pow_right (by decide) (List.length_pos_iff.mpr hv))
  exact (Nat.mul_le_mul_right _ h).trans (Nat.le_add_left _ _)
lemma word_digits {x d:ℕ} (h:d ∈ decimal x):d<10 :=
  Nat.digits_lt_base (by decide:1<10) (List.mem_reverse.mp h)
lemma read_prefix {x:ℕ} {u v:List ℕ} (e:decimal x=u++v) :
    decimal (readNum u)=u:=by
  have h:u.head? ≠ some 0:=head_left (e ▸ head_clean x)
  have hd:∀ d ∈ u, d<10:=fun _ hf => word_digits (x:=x) (by rw [e];simp [hf])
  have he:Nat.digits 10 (readNum u)=u.reverse:=by
    apply Nat.digits_ofDigits 10 (by decide)
    · exact fun d hu => hd d (List.mem_reverse.mp hu)
    · intro hn he
      have hh:=List.getLast?_eq_some_getLast hn
      rw [List.getLast?_reverse,he] at hh
      exact h hh
  simp [decimal,he]
lemma split_trailing {x:ℕ} (hx:0 < x) :
    ∃ (u:List ℕ) (d r:ℕ), d≠0 ∧ d<10 ∧
      decimal x=u++(d :: List.replicate r 0) ∧ x=(d+10*readNum u)*10^r:=by
  obtain ⟨r,v,h,hv⟩ := gap_zeros (decimal x).reverse
  have e:=congrArg List.reverse h
  simp only [List.reverse_reverse,List.reverse_append,List.reverse_replicate] at e
  cases v with
  | nil =>
    have ht:=congrArg readNum e
    rw [read_decimal,List.reverse_nil,List.nil_append,read_zero] at ht
    omega
  | cons d v =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at e
    refine ⟨v.reverse,d,r,by simpa using hv,word_digits (x:=x) (by rw [e];simp),e,?_⟩
    have he:=congrArg readNum e
    rw [read_decimal,← List.singleton_append,← List.append_assoc,read_join,read_one_more,
      read_zero,List.length_replicate,zero_add,mul_comm] at he
    exact he
def tokenWall (xs:List ℕ) (s:ℕ):Prop :=
  0 < s∧∃ m y:ℕ, y ∉ xs∧(decimal y).sum=s ∧ y<10^m∧9*m<10*s
lemma short_on_wall {xs p:List ℕ} {x:ℕ}
    (g:IsLeast {y:ℕ | 0 < y ∧ y ∉ xs ∧
        (∃ r, p=decimal (decimal y).sum++r ∧ r.head? ≠ some 0) ∧
        ∀ z:ℕ, 0 < z → z < y→(decimal z).sum=(decimal y).sum → z ∈ xs} x)
    {l v:List ℕ} {d:ℕ} (hd:d≠0) (e:decimal (decimal x).sum=l++d :: v) :
    ¬tokenWall xs (readNum l):=by
  rintro ⟨hs,m,y,hy,he,hw,hb⟩
  have hp:0 < y:=by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn] at he
    have:(decimal 0).sum=0:=rfl
    omega
  obtain ⟨r,hr,_⟩ := (chosen_token g).2.2.2.2
  have hxy:=greedy_le g hp hy ⟨(d :: v)++r,by
    rw [hr,he,read_prefix e,e,List.append_assoc],by simpa using hd⟩
  have hl:=decimal_len (hxy.trans_lt hw)
  have hsum:=write_word_stats (decimal x) (fun _ hu => word_digits hu)
  have hread:=read_grow l (d::v) (by simp)
  rw [← e,read_decimal] at hread
  omega
lemma pair_wall {q:ℕ} (hq:8 ≤ q) (xs:List ℕ) (hx:xs.length<2^q)
    (s:ℕ) (hs:3*q ≤ s):tokenWall xs s:=by
  let n:=2*q+(s+8)/9
  obtain ⟨y,_,h₁,h₂,h₃⟩ := pairs_fresh q n s (by unfold n;omega) (by omega)
    (by unfold n;omega) (by omega) xs hx
  exact ⟨by omega,n,y,h₁,h₂,h₃,by unfold n;omega⟩
lemma cf_wall {L k s:ℕ} (xs:List ℕ)
    (h:xs.toFinset.card < cf L k) (hs:k ≤ s) (hp:0< s)
    (hw:9*L+8<9*s+k):tokenWall xs s:=by
  let m:=(s-k+8)/9
  obtain ⟨y,h₁,h₂,h₃⟩ := cf_suffix_fresh (m:=m) xs.toFinset h hs (by unfold m;omega)
  exact ⟨hp,m+L,y,by simpa using h₁,h₂,h₃,by unfold m;omega⟩
lemma p_on_split {x d r b:ℕ} {u:List ℕ} (hb:0 < b)
    (he:decimal x=u++d :: List.replicate r 0) (hd:d≠0)
    (hu:readNum u<10^(b-1)):nonzeros (decimal x) ≤ b:=by
  have h:=decimal_len hu
  rw [read_prefix he] at h
  have hz:(List.replicate r (0:ℕ)).filter (· != 0)=[]:=by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [List.replicate_succ,List.filter_cons]
      simp
  have hv:=List.length_filter_le (fun d:ℕ => d != 0) u
  simp [he,nonzeros,List.filter_append,hz,hd]
  omega
section
variable {a:ℕ → List ℕ} (ini:Start a) (st:Steps a)
include ini st
lemma clock_split {t k:ℕ} (hk:20 ≤ k)
    (hw:∀ xs:List ℕ, xs.length < t→∀ s, k ≤ s → tokenWall xs s) :
    ∀ x ∈ a t, ∃ (u:List ℕ) (d r:ℕ), d≠0 ∧ d<10 ∧
      decimal (decimal x).sum=u++d :: List.replicate r 0 ∧
      (decimal x).sum=(d+10*readNum u)*10^r ∧ readNum u < k:=by
  have seq:=first_follows ini st
  have len:=natural_length seq (show a 0=[] by rw [ini _ (by decide),firstTerms])
  induction t with
  | zero =>
    rw [ini 0 (by decide),firstTerms]
    simp
  | succ t ih =>
    rcases lt_or_ge t 11 with h|h
    · intro x hx
      have hp:=(prior seq (by omega:t+1≤19)).subset hx
      rw [initial_nineteen ini st] at hp
      have hm:∀ y∈[1,2,3,4,5,6,7,8,9,109,18,10,17,19,89,100,27,26,36],
          0<(decimal y).sum∧(decimal y).sum<20:=by decide +kernel
      obtain ⟨ho,hu⟩ := hm x hp
      obtain ⟨u,d,r,hd,hd',he,hv⟩ := split_trailing ho
      have hb:=read_grow u (d :: List.replicate r 0) (by simp)
      rw [← he,read_decimal] at hb
      exact ⟨u,d,r,hd,hd',he,hv,by omega⟩
    obtain ⟨p,x,_,g,e⟩ := st t h
    rw [e]
    intro y hy
    rcases List.mem_append.mp hy with f|f
    · exact ih (fun xs hxs => hw xs (by omega)) y f
    obtain rfl:=List.mem_singleton.mp f
    obtain ⟨u,d,r,hd,hd',he,hv⟩ := split_trailing (ds_pos (chosen_token g).1)
    refine ⟨u,d,r,hd,hd',he,hv,lt_of_not_ge ?_⟩
    exact fun h' => short_on_wall g hd he (hw (a t) (by rw [len];omega) _ h')
lemma clock_piece {t q:ℕ} (hq:8 ≤ q) (ht:t≤2^q) :
    ∀ x ∈ a t, ∃ r:ℕ, ∃ l:List ℕ,
    decimal (decimal x).sum=l++List.replicate r 0∧(decimal x).sum≤30*q*10^r:=by
  intro x hx
  obtain ⟨u,d,r,_,hd,he,hv,hu⟩ := clock_split ini st
    (show 20≤3*q by omega) (fun xs h => pair_wall hq xs (h.trans_le ht)) x hx
  refine ⟨r,u++[d],by rw [he,List.append_assoc,List.singleton_append],?_⟩
  rw [hv]
  exact Nat.mul_le_mul_right _ (by omega)
lemma clock_positive {t q b:ℕ} (hq:8 ≤ q) (ht:t≤2^q)
    (hb:0 < b) (hk:3*q≤10^(b-1)) :
    ∀ x ∈ a t, nonzeros (decimal (decimal x).sum) ≤ b:=by
  intro x hx
  obtain ⟨u,d,r,hd,_,he,_,hu⟩ := clock_split ini st
    (show 20≤3*q by omega) (fun xs h => pair_wall hq xs (h.trans_le ht)) x hx
  exact p_on_split hb he hd (hu.trans_le hk)
lemma clock_positive_three {t:ℕ} (ht:t≤3*10^19) :
    ∀ x ∈ a t, nonzeros (decimal (decimal x).sum)≤3:=by
  have hw:∀ xs:List ℕ, xs.length < t→∀ s, 80 ≤ s → tokenWall xs s:=by
    intro xs h s hs
    have hc:=xs.toFinset_card_le.trans_lt (h.trans_le ht)
    exact cf_wall xs (hc.trans cf_40_wide) (by omega) (by omega) (by omega)
  intro x hx
  obtain ⟨u,d,r,hd,_,he,_,hu⟩ := clock_split ini st (by decide:20≤80) hw x hx
  exact p_on_split (by decide) he hd (hu.trans_le (by decide))
end
lemma read_nines (r:ℕ) :
    readNum (List.replicate r 9)+1=10^r:=by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [List.replicate_succ',read_one_more,pow_succ]
    omega
lemma pure_nines (r:ℕ) :
    decimal (10^r-1)=List.replicate r 9:=by
  induction r with
  | zero => rfl
  | succ r ih =>
    unfold decimal at *
    rw [pow_succ]
    have hp:0<10^r:=Nat.pow_pos (by decide)
    rw [Nat.digits_def' (by decide:1<10) (by omega:0<10^r*10-1),
      show (10^r*10-1)%10=9 by omega,show (10^r*10-1)/10=10^r-1 by omega,
      List.reverse_cons,ih,List.replicate_succ']
lemma all_nine_sum {s:ℕ} (hp:0 < s) (h:rough (decimal s)=0) :
    ∃ e, s=10^(e+1)-1:=by
  have ne:=List.length_pos_iff.mpr (digit_nonempty hp)
  have hs:=congrArg readNum (no_rough (head_clean s) h)
  rw [read_decimal] at hs
  have he:=read_nines (decimal s).length
  exact ⟨(decimal s).length-1,by rw [Nat.sub_add_cancel ne];omega⟩
lemma digit_sum_upper {y L:ℕ} (h:y<10^L):(decimal y).sum≤9*L:=by
  have hw:=write_word_stats (decimal y) (fun _ hu => word_digits hu)
  have hl:=decimal_len h
  omega
lemma rep_nine_available {u:List ℕ} {d n:ℕ} (h:List.replicate (d+1) 9 <+: u)
    (hn:n ≤ d) :
    ∃ r, u=decimal (10^n-1)++r ∧ r.head? ≠ some 0:=by
  obtain ⟨v,hv⟩ := h
  refine ⟨List.replicate (d-n+1) 9++v,?_,?_⟩
  · rw [pure_nines,← List.append_assoc,← List.replicate_add,
      show n+(d-n+1)=d+1 by omega,hv]
  · simp [List.replicate_succ]
lemma nine_prefix {d:ℕ} {u:List ℕ} (hh:u.head? ≠ some 0)
    (hr:rough u=0) (hl:d ≤ u.length):List.replicate d 9 <+: u:=by
  exact ⟨List.replicate (u.length-d) 9,by
    rw [← List.replicate_add,Nat.add_sub_of_le hl,←no_rough hh hr]⟩
lemma pure_out {xs p:List ℕ} {x L d:ℕ}
    (g:IsLeast {y:ℕ | 0 < y ∧ y ∉ xs ∧
        (∃ r, p=decimal (decimal y).sum++r ∧ r.head? ≠ some 0) ∧
        ∀ z:ℕ, 0 < z → z < y→(decimal z).sum=(decimal y).sum → z ∈ xs} x)
    (h:List.replicate (d+1) 9 <+: p) (hd:9*L<10^d)
    {y:ℕ} (hy:y ∉ xs) (hm:y ∈ cfPureValues L)
    (hr:rough (decimal (decimal x).sum)=0) :
    x ∈ cfPureValues L:=by
  obtain ⟨hl,e,he⟩ := cf_pure_mem.mp hm
  have hp:=digit_sum_upper hl
  have heq:decimal (decimal y).sum=List.replicate (e+1) 9:=by rw [he,pure_nines]
  have hy':0 < y:=by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh] at heq
    rw [List.replicate_succ] at heq
    have:([]:List ℕ)=9 :: List.replicate e 9:=heq
    cases this
  have hw:=decimal_len (hp.trans_lt hd)
  rw [heq,List.length_replicate] at hw
  have hx:=greedy_le g hy' hy (by rw [he];exact rep_nine_available h hw)
  exact cf_pure_mem.mpr ⟨hx.trans_lt hl,all_nine_sum (ds_pos (chosen_token g).1) hr⟩
section
variable {a:ℕ → List ℕ} (ini:Start a) (st:Steps a)
include st in
lemma D_cut {n t:ℕ} (hn:11 ≤ n) (ht:n ≤ t) :
    ∃ u, D a t=D a n++u ∧ u.head? ≠ some 0 ∧ t-n ≤ u.length:=by
  induction t,ht using Nat.le_induction with
  | base => exact ⟨[],by simp⟩
  | succ t h ih =>
    obtain ⟨p,x,_,g,e⟩ := st t (by omega)
    obtain ⟨u,he,hu,hl⟩ := ih
    have hw:D a (t+1)=D a t++decimal (decimal x).sum:=read_step e
    have hp:=List.length_pos_iff.mpr (digit_nonempty (ds_pos (chosen_token g).1))
    exact ⟨u++decimal (decimal x).sum,by rw [hw,he,List.append_assoc],
      head_join hu (head_clean _),by rw [List.length_append];omega⟩
include ini st in
lemma pure_at_window {i d t L x y:ℕ} (hi:11 ≤ i) (ht:i+(d+1) ≤ t)
    (hj:J a t+1 ≤ i)
    (hd:9*L<10^d) (hy:y ∉ a t) (hm:y ∈ cfPureValues L)
    (hr:rough (D a (i+(d+1))) ≤ rough (D a i))
    (he:a (i+1)=a i++[x]):x ∈ cfPureValues L:=by
  obtain ⟨p,x',ew,g,e⟩ := st i hi
  have hx:x'=x:=List.singleton_inj.mp (List.append_cancel_left (e.symm.trans he))
  subst x'
  obtain ⟨u,hu,h₀,hl⟩ := D_cut st hi (by omega:i ≤ i+(d+1))
  have hz:=(rough_join (D a i) u).1
  rw [←hu] at hz
  have hp:=nine_prefix (d:=d+1) h₀ (by omega) (by omega)
  have hpre:=(D_mono ini st ht).trans ((J_rest ini st t).trans (W_mono ini st hj))
  have ew':W a i=D a i++p:=ew
  rw [hu,ew'] at hpre
  have hy':y ∉ a i:=fun hyi => hy ((prior (first_follows ini st) (by omega:i ≤ t)).subset hyi)
  refine pure_out g (hp.trans (strip_pre hpre)) hd hy' hm ?_
  have hz':=rough_le (D_mono ini st (by omega:i+1 ≤ i+(d+1)))
  have e':D a (i+1)=D a i++decimal (decimal x).sum:=read_step he
  rw [e',rough_append] at hz'
  omega
end
lemma count_flat_windows (e r:ℕ → ℕ) (t d s:ℕ)
    (h₁:∀ i j, i ≤ j → e j ≤ e i+(j-i))
    (h₂:∀ i, e i ≤ i)
    (h₃:Monotone r)
    (hz:∀ i, s ≤ i → i+(d+1) ≤ t → r (i+(d+1)) ≤ r i → e (i+1) ≤ e i) :
    e t ≤ s+d+(d+1)*r t:=by
  have aux:∀ m i, t-i=m → s ≤ i → i ≤ t →
      e t+(d+1)*r i ≤ e i + d+(d+1)*r t:=by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro i hm hs hi
      rcases le_or_gt (i+(d+1)) t with hw|hw
      · rcases le_or_gt (r (i+(d+1))) (r i) with h|h
        · have hv:=hz i hs hw h
          have ht:=ih (t-(i+1)) (by omega) (i+1) rfl (by omega) (by omega)
          have hr:=Nat.mul_le_mul_left (d+1) (h₃ (by omega:i ≤ i+1))
          omega
        · have hv:=h₁ i (i+(d+1)) (by omega)
          have ht:=ih (t-(i+(d+1))) (by omega) (i+(d+1)) rfl (by omega) hw
          have hr:=Nat.mul_le_mul_left (d+1) (show r i+1 ≤ r (i+(d+1)) from h)
          rw [Nat.mul_succ] at hr
          omega
      · have hv:=h₁ i t hi
        have hr:=Nat.mul_le_mul_left (d+1) (h₃ hi)
        omega
  rcases le_total s t with h|h
  · have:=aux (t-s) s rfl le_rfl h
    have:=h₂ s
    omega
  · have:=h₂ t
    omega
def toll (a:ℕ → List ℕ) (f:ℕ → Bool) (i:ℕ):=((a i).filter f).length
lemma toll_jump {a:ℕ → List ℕ} (seq:∀ n, ∃ x, a (n+1)=a n++[x]) (f:ℕ → Bool)
    (i j:ℕ) (h:i ≤ j):toll a f j ≤ toll a f i+(j-i):=by
  induction j,h using Nat.le_induction with
  | base => simp
  | succ j h ih =>
    obtain ⟨x,e⟩ := seq j
    unfold toll at *
    rw [e,List.filter_append,List.length_append]
    have hh:([x].filter f).length≤1:=List.length_filter_le _ _
    omega
lemma toll_upper {a:ℕ → List ℕ} (seq:∀ n, ∃ x, a (n+1)=a n++[x]) (h:a 0=[]) (f:ℕ → Bool) (i:ℕ) :
    toll a f i ≤ i:=by
  have hu:=List.length_filter_le f (a i)
  rw [natural_length seq h] at hu
  exact hu
section
variable {a:ℕ → List ℕ} (ini:Start a) (st:Steps a)
include ini st
lemma pure_exception {d t L q y:ℕ} (hd:9*L<10^d)
    (hq:8 ≤ q) (ht:J a t+1≤2^q)
    (hy:y ∉ a t) (hm:y ∈ cfPureValues L)
    (f:ℕ → Bool) (hf:∀ x ∈ cfPureValues L, f x=false) :
    ((a t).filter f).length≤(d+1)*((J a t+1)*(3*q+1))+12:=by
  let v:=J a t+1
  let r:=fun i => rough (D a i)
  have h₃:Monotone r:=fun _ _ h => rough_le (D_mono ini st h)
  have hs:=first_follows ini st
  have h₀:a 0=[]:=by rw [ini 0 (by decide),firstTerms]
  have he:∀ i, v+11 ≤ i → i+(d+1) ≤ t → r (i+(d+1)) ≤ r i →
      toll a f (i+1) ≤ toll a f i:=by
    intro i hi hw hr
    obtain ⟨x,hx⟩ := hs i
    have hb:=pure_at_window ini st (by omega:11 ≤ i) hw
      (by unfold v at hi;omega) hd hy hm hr hx
    simp [toll,hx,hf x hb]
  have hh:=count_flat_windows _ r t d (v+11) (toll_jump hs f) (toll_upper hs h₀ f) h₃ he
  have hu:r t ≤ v*(3*q):=rough_read ini st hq ht
  have hv:1 ≤ v:=Nat.succ_pos _
  apply hh.trans
  calc
    _ ≤ v+11+d+(d+1)*(v*(3*q)):=Nat.add_le_add_left (Nat.mul_le_mul_left _ hu) _
    _≤(d+1)*(v*(3*q+1))+12:=by nlinarith
lemma wide_exception {d t L q:ℕ} (hd:9*L<10^d)
    (hq:8 ≤ q) (ht:J a t+1≤2^q)
    (hc:t < cfPure L) :
    ((a t).filter (fun x => 10^L ≤ x)).length≤(d+1)*((J a t+1)*(3*q+1))+12:=by
  have hh:=natural_length (first_follows ini st) (show a 0=[] by rw [ini _ (by decide),firstTerms]) t
  obtain ⟨y,hy,hs,hl⟩ := cf_pure_missing (a t).toFinset
    ((a t).toFinset_card_le.trans_lt (show (a t).length < cfPure L by rw [hh];exact hc))
  refine pure_exception ini st hd hq ht (show y ∉ a t by simpa using hy) (cf_pure_mem.mpr ⟨hl,hs⟩) _ ?_
  intro x hx
  simp [(cf_pure_mem.mp hx).1.not_ge]
end
lemma inside_occupied (xs:List ℕ) (u:Finset ℕ) (hn:xs.Nodup) :
    xs.length ≤ u.card+(xs.filter (fun x => decide (x ∉ u))).length:=by
  have hm:(xs.filter (fun x => decide (x ∈ u))).toFinset ⊆ u:=by
    intro y h
    exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp h)).2
  have hb:=Finset.card_le_card hm
  rw [List.toFinset_card_of_nodup (hn.filter _)] at hb
  have hp:(xs.filter (fun x => decide (x ∈ u))).length +
      (xs.filter (fun x => decide (x ∉ u))).length=xs.length:=by
    clear hm hn hb
    induction xs with
    | nil => simp
    | cons x t ih =>
      by_cases h:x ∈ u <;> simp [h] at ih ⊢ <;> omega
  omega
section
variable {a:ℕ → List ℕ} (ini:Start a) (st:Steps a)
include ini st
lemma clock_nodup (t:ℕ):(a t).Nodup:=by
  induction t with
  | zero => rw [ini 0 (by decide),firstTerms];simp
  | succ t ih =>
    rcases lt_or_ge t 11 with h|h
    · have hp:=(prior (first_follows ini st) (by omega:t+1≤19)).sublist
      rw [initial_nineteen ini st] at hp
      exact (show List.Nodup [1,2,3,4,5,6,7,8,9,109,18,10,17,19,89,100,27,26,36]
        from by decide).sublist hp
    obtain ⟨p,x,_,g,e⟩ := st t h
    rw [e,List.nodup_append]
    exact ⟨ih,by simp,by simp; rintro z hz rfl;exact (chosen_token g).2.1 hz⟩
lemma missing_source {t d L q y:ℕ} (hd:9*L<10^d)
    (hq:8 ≤ q) (ht:J a t+1≤2^q)
    (hy:y ∉ a t) (hm:y ∈ cfPureValues L) :
    t ≤ cfPure L+((d+1)*((J a t+1)*(3*q+1))+12):=by
  have hh:=inside_occupied _ (cfPureValues L) (clock_nodup ini st t)
  rw [natural_length (first_follows ini st) (show a 0=[] by rw [ini 0 (by decide),firstTerms])] at hh
  exact hh.trans (Nat.add_le_add_left (pure_exception ini st hd hq ht hy hm _
    (by intro x hx;simp [hx])) _)
end
section
open Finset
lemma cf_period {w s u v a b:ℕ} (hu:u ≤ w*40/20) (hv:v ≤ s*40/20)
    (hstep:10^(20*a) ≤ cfPacked w s)
    (hbase:∀ i ∈ range 20, 10^(a*(40+i)+b) <
      cfPacked (w*(40+i)/20-u) (s*(40+i)/20-v))
    (p:ℕ) (hp:40 ≤ p) :
    10^(a*p+b) < cf (w*p/20-u) (s*p/20-v):=by
  rw [←cf_eval] at hstep
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases h:p<60
    · have h':=hbase (p-40) (Finset.mem_range.mpr (by omega))
      rwa [Nat.add_sub_cancel' hp,←cf_eval] at h'
    · have hi:=ih (p-20) (by omega) (by omega)
      have hs:=(Nat.mul_lt_mul_of_pos_right hi (show 0<10^(20*a) from Nat.pow_pos (by decide))).trans_le (Nat.mul_le_mul_left _ hstep)
      have h':=hs.trans_le (cf_mul _ _ _ _)
      have shift (n d:ℕ) (hd:d ≤ n*40/20) :
          n*(p-20)/20 - d + n=n*p/20-d:=by
        have hh:=Nat.div_le_div_right (c:=20)
          (Nat.mul_le_mul_left n (by omega:40≤ p-20))
        have he:n*p/20=n*(p-20)/20+n:=by
          conv_lhs => rw [show p=(p-20)+20 by omega,Nat.mul_add,Nat.mul_comm n 20]
          rw [Nat.add_mul_div_left _ _ (by decide:0<20)]
        omega
      rw [←pow_add,show a*(p-20)+b+20*a=a*p+b by
        rw [Nat.mul_sub]
        have h':=Nat.mul_le_mul_left a (by omega:20 ≤ p)
        rw [Nat.mul_comm 20 a]
        omega,shift w u hu,shift s v hv] at h'
      exact h'
set_option maxHeartbeats 1000000 in
lemma cf_linear_45 {p:ℕ} (hp:40 ≤ p) :
    10^(p+1) < cf (45*p/20) (33*p/20):=by
  simpa only [one_mul,Nat.sub_zero] using
    cf_period (w:=45) (s:=33) (u:=0) (v:=0) (a:=1) (b:=1)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) p hp
set_option maxHeartbeats 1000000 in
lemma cf_linear_32 {p:ℕ} (hp:40 ≤ p) :
    10^(p+1) < cf (32*p/20) (40*p/20):=by
  simpa only [one_mul,Nat.sub_zero] using
    cf_period (w:=32) (s:=40) (u:=0) (v:=0) (a:=1) (b:=1)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) p hp
set_option maxHeartbeats 1000000 in
lemma cf_linear_53 {p:ℕ} (hp:40 ≤ p) :
    10^(p+1) < cf (53*p/20) (26*p/20):=by
  simpa only [one_mul,Nat.sub_zero] using
    cf_period (w:=53) (s:=26) (u:=0) (v:=0) (a:=1) (b:=1)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) p hp
set_option maxHeartbeats 1000000 in
lemma cf_linear_72 {p:ℕ} (hp:40 ≤ p) :
    10^(p+1) < cf (72*p/20) (21*p/20):=by
  simpa only [one_mul,Nat.sub_zero] using
    cf_period (w:=72) (s:=21) (u:=0) (v:=0) (a:=1) (b:=1)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) p hp
set_option maxHeartbeats 1000000 in
lemma cf_linear_83 {p:ℕ} (hp:40 ≤ p) :
    10^(p+1) < cf (83*p/20) (20*p/20):=by
  simpa only [one_mul,Nat.sub_zero] using
    cf_period (w:=83) (s:=20) (u:=0) (v:=0) (a:=1) (b:=1)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) p hp
set_option maxHeartbeats 1000000 in
lemma cf_linear_110 {p:ℕ} (hp:40 ≤ p) :
    10^(4*p) < cf (110*p/20-1) (9*p-9):=by
  have h:=cf_period (w:=110) (s:=180) (u:=1) (v:=9) (a:=4) (b:=0)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) p hp
  rwa [Nat.add_zero,show 180*p/20=9*p by omega] at h
end
section
open Finset
lemma cf_zero (L:ℕ):cf L 0=1:=by
  induction L with
  | zero => simp [cf,cfIn_zero_width]
  | succ L ih =>
    rw [cf_succ,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by decide))]
    · simp [ih]
    · intro d _ hd
      rw [if_neg (by omega)]
lemma cf_one (L:ℕ):cf L 1=L:=by
  induction L with
  | zero => simp [cf,cfIn_zero_width]
  | succ L ih =>
    have h:cf (L+1) 1+0=cf (L+1) 0 + cf L 1:=by
      have e:=cfIn_slide (by decide:1<10) L 0
      rw [if_neg (by decide)] at e
      exact e
    rw [Nat.add_zero,cf_zero,ih,add_comm 1 L] at h
    exact h
lemma cf_pow (L s m:ℕ):cf L s ^ m ≤ cf (L*m) (s*m):=by
  induction m with
  | zero => simp [cf_zero]
  | succ m ih =>
    rw [pow_succ,Nat.mul_succ,Nat.mul_succ]
    exact (Nat.mul_le_mul_right _ ih).trans (cf_mul _ _ _ _)
lemma cf_units {V L s:ℕ} (hw:V*s ≤ L):V^s ≤ cf L s:=by
  have h:=cf_pow V 1 s
  rw [cf_one,one_mul] at h
  exact h.trans (cf_mono s hw)
lemma cf_pascal (L s:ℕ) :
    cf (L+1) (s+1) ≤ cf (L+1) s + cf L (s+1):=by
  have h:=cfIn_slide (by decide:1<10) L s
  unfold cf
  exact le_trans (Nat.le_add_right _ _) h.le
lemma cf_raise (L s:ℕ):cf L (s+1) ≤ L*cf L s:=by
  induction L with
  | zero =>
    rw [cf_outside (by omega)]
    omega
  | succ L ih =>
    have hh:=cf_mono s (Nat.le_succ L)
    apply le_trans (cf_pascal L s)
    rw [Nat.succ_mul,add_comm _ (cf (L+1) s)]
    exact Nat.add_le_add_left (ih.trans (Nat.mul_le_mul_left _ hh)) _
lemma cf_raise_three {L s:ℕ} (hs:3 ≤ s) :
    cf L s ≤ L^3 * cf L (s-3):=by
  have h:=(cf_raise L (s-3+2)).trans (Nat.mul_le_mul_left L
    ((cf_raise L (s-3+1)).trans (Nat.mul_le_mul_left L (cf_raise L (s-3)))))
  rw [show s-3+2+1=s by omega] at h
  exact h.trans_eq (by ring)
lemma cf_pow_upper (L s:ℕ):cf L s ≤ L^s:=by
  induction s with
  | zero => simp [cf_zero]
  | succ s ih =>
    rw [pow_succ']
    exact (cf_raise L s).trans (Nat.mul_le_mul_left L ih)
lemma cf_step_upper {w s:ℕ} (hs:2*s≤9*w) :
    cf (w+1) s≤10 * cf w s:=by
  rw [cf_succ]
  calc
    _ ≤ ∑ _d ∈ range 10, cf w s:=by
      apply Finset.sum_le_sum
      intro d _
      split
      · exact cf_mono_sum _ (by omega) (by omega)
      · exact Nat.zero_le _
    _=_:=by rw [Finset.sum_const,Finset.card_range];rfl
lemma cf_extend {w s:ℕ} (hs:2*s≤9*w) (b:ℕ) :
    cf (w+b) s≤10^b * cf w s:=by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [←Nat.add_assoc,pow_succ',mul_assoc]
    exact (cf_step_upper (by omega)).trans (Nat.mul_le_mul_left _ ih)
lemma cf_weight (h s A B:ℕ) :
    cf h s * A^s * B^h≤(A+B)^(s+h):=by
  induction h generalizing s with
  | zero =>
    cases s with
    | zero => simp [cf_zero]
    | succ s => rw [cf_outside (by omega)];simp
  | succ h ih =>
    induction s with
    | zero =>
      simp only [cf_zero,pow_zero,one_mul,zero_add]
      exact Nat.pow_le_pow_left (by omega) _
    | succ s is =>
      calc
        _≤(cf (h+1) s + cf h (s+1))*A^(s+1)*B^(h+1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (cf_pascal h s))
        _=(cf (h+1) s*A^s*B^(h+1))*A+(cf h (s+1)*A^(s+1)*B^h)*B:=by
          rw [pow_succ A,pow_succ B]
          ring
        _≤(A+B)^(s+(h+1))*A+(A+B)^(s+1+h)*B :=
          Nat.add_le_add (Nat.mul_le_mul_right _ is) (Nat.mul_le_mul_right _ (ih _))
        _=_:=by
          rw [show s+(h+1)=s+1+h by omega,←mul_add,←pow_succ]
          congr 1
lemma cf_weight_extend {A B n a b x y:ℕ}
    (hn:n*A^a*B^b≤(A+B)^(a+b)) (hx:a ≤ x) (hy:b ≤ y) :
    n*A^x*B^y≤(A+B)^(x+y):=by
  calc
    _=(n*A^a*B^b)*(A^(x-a)*B^(y-b)):=by
      conv_lhs => rw [←Nat.add_sub_cancel' hx,←Nat.add_sub_cancel' hy,pow_add,pow_add]
      ring
    _≤(A+B)^(a+b)*((A+B)^(x-a)*(A+B)^(y-b)):=by
      exact Nat.mul_le_mul hn (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
        (Nat.pow_le_pow_left (by omega) _))
    _=_:=by rw [←pow_add,←pow_add];congr 1;omega
lemma cf_strip_upper {A B h s p:ℕ} (ha:0 < A) (hb:0 < B)
    (hn:(A+B)^(A+B)≤10^36*A^A*B^B) (hs:20*s ≤ A*p) (hh:20*h ≤ B*p) :
    cf h s ^ 20≤10^(36*p):=by
  have hc:=Nat.pow_le_pow_left (cf_weight h s A B) 20
  rw [mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,
    Nat.mul_comm s 20,Nat.mul_comm h 20,show (s+h)*20=20*s+20*h by omega] at hc
  have hu:=cf_weight_extend hc hs hh
  have he:=Nat.pow_le_pow_left hn p
  rw [mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,←pow_mul,add_mul] at he
  have hv:=hu.trans he
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right hv (Nat.pow_pos hb)) (Nat.pow_pos ha)
end
section
open Finset
lemma cf_gap_small {p:ℕ} (hp:40 ≤ p) :
    10*p≤9*10^(p/20)∧110*p≤10^(p/20+2):=by
  have hh (n:ℕ) (hn:2 ≤ n):10*(20*n+19)≤9*10^n:=by
    induction n,hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [pow_succ]
      omega
  have h:=hh (p/20) (by omega)
  rw [pow_add]
  omega
lemma cf_guard_rank {p:ℕ} (hp:40 ≤ p) :
    ∃ e:ℕ, cfGuardWitness (7*p/2) (10^(e+1)-1) (110*p) (10^(p+1)):=by
  let g:=p/20+2
  let L:=7*p/2
  let w:=L-(g+(p+1)+3)
  have hw:80 ≤ w∧45*p/20 ≤ w∧33*p/20+3≤3*w/4+3:=by
    unfold w L g
    omega
  have pure:∃ e:ℕ, 3*w/4+3≤10^(e+1)-1∧10^(e+1)-1+3*w/4≤9*w:=by
    by_cases h:100 ≤ w
    · exact cf_good_sum h
    · exact ⟨1,by omega⟩
  obtain ⟨e,hs,hc⟩ := pure
  have hq:10^(p+1) < cf w (10^(e+1)-1-3) :=
    (cf_linear_45 hp).trans_le ((cf_mono _ hw.2.1).trans
      (cf_mono_sum _ (by omega) (by omega)))
  refine ⟨e,?_⟩
  apply cf_guard_witness {(1,g,1)} (p+1)
  · intro q hq'
    rw [Finset.mem_singleton] at hq'
    subst q
    refine ⟨le_rfl,by exact (by decide:1<10),?_,le_rfl,by exact (by decide:1<10),?_,?_⟩
    · change 1 ≤ g
      unfold g
      omega
    · simpa only [one_mul] using (cf_gap_small hp).2
    · change 9*(10^(p+1)+1)<11*10^(p+1)
      have h:0<10^p:=Nat.pow_pos (by decide)
      rw [pow_succ]
      omega
  · rw [Finset.sum_singleton]
    unfold cfGuardTerm
    dsimp only
    rw [if_pos (by unfold g; omega)]
    exact hq.trans_le (Nat.le_mul_of_pos_left _ (by omega))
lemma cf_rank_factor {p:ℕ} (hp:40 ≤ p) :
    1+2*((p+1)*(3*(31*p)+1)+12)<10^(p/4):=by
  have hh (n:ℕ) (hn:10 ≤ n) :
      1+2*((4*n+4)*(3*(31*(4*n+3))+1)+12)<10^n:=by
    induction n,hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [pow_succ]
      nlinarith
  have h:=hh (p/4) (by omega)
  apply lt_of_le_of_lt _ h
  have hh₁:=Nat.mul_le_mul (show p+1≤4*(p/4)+4 by omega)
    (show 3*(31*p)+1≤3*(31*(4*(p/4)+3))+1 by omega)
  omega
lemma cf_rank_step {p B v:ℕ} (hp:40 ≤ p) (hB:7*p/2 ≤ B) (hB':B≤9*p)
    (hv:v≤10^B) :
    8≤31*p ∧ v+1≤2^(31*p)∧9*(7*p/2)<10^p ∧
    cfPure (7*p/2)+((p+1)*((v+1)*(3*(31*p)+1))+12)<10^(B+p/4):=by
  have hv':=hv.trans (Nat.pow_le_pow_right (by decide:0<10) hB')
  have hD:9*(7*p/2)<10^p:=by
    have h:=cf_row6_factor hp
    nlinarith [show 7*p/2≤4*p by omega]
  refine ⟨by omega, Nat.succ_le_of_lt (hv'.trans_lt (cf_two_power hp)), hD,?_⟩
  let F:=(p+1)*(3*(31*p)+1)+12
  have he:(p+1)*((v+1)*(3*(31*p)+1))+12 ≤ F*(v+1):=by
    unfold F
    nlinarith
  have hh:v+1≤2*10^B:=by have hh:0<10^B:=Nat.pow_pos (by decide);omega
  have ha:=(cf_pure_le (7*p/2)).trans (Nat.pow_le_pow_right (by decide:0<10) hB)
  calc
    _≤10^B+F*(2*10^B):=Nat.add_le_add ha (he.trans (Nat.mul_le_mul_left _ hh))
    _=10^B*(1+2*F):=by ring
    _<10^B*10^(p/4):=Nat.mul_lt_mul_of_pos_left (cf_rank_factor hp) (Nat.pow_pos (by decide))
    _=_:=by rw [pow_add]
lemma cf_rank_lower {p v:ℕ} (hp:40 ≤ p) (hv:v≤10^(7*p/2)) :
    8≤31*p ∧ v+1≤2^(31*p)∧9*(7*p/2)<10^p ∧
    cfPure (7*p/2)+((p+1)*((v+1)*(3*(31*p)+1))+12)<10^(7*p/2+p/4) :=
  cf_rank_step hp le_rfl (by omega) hv
lemma cf_rank_upper {p v:ℕ} (hp:40 ≤ p) (hv:v≤10^(7*p/2+p/4)) :
    8≤31*p ∧ v+1≤2^(31*p)∧9*(7*p/2)<10^p ∧
    cfPure (7*p/2)+((p+1)*((v+1)*(3*(31*p)+1))+12)<10^(4*p):=by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := cf_rank_step hp (by omega) (by omega) hv
  exact ⟨h₁,h₂,h₃,h₄.trans_le (Nat.pow_le_pow_right (by decide) (by omega))⟩
lemma cf_10p {p:ℕ} (hp:40 ≤ p) :
    (10^(4*p)+1)*(3*(31*p)+1) < cf (11*p) (10*p):=by
  have h:10^5 < cf 11 10:=by rw [cf_eval];decide +kernel
  have h₁:10^(4*p)+1≤10^(4*p)*2:=by
    have:0<10^(4*p):=Nat.pow_pos (by decide)
    omega
  have hh:2*(3*(31*p)+1)≤10^p:=by
    apply le_trans _ (cf_row6_factor hp)
    nlinarith
  calc
    _≤(10^(4*p)*2)*(3*(31*p)+1):=Nat.mul_le_mul_right _ h₁
    _=10^(4*p)*(2*(3*(31*p)+1)):=by rw [mul_assoc]
    _≤10^(4*p)*10^p:=Nat.mul_le_mul_left _ hh
    _=(10^5)^p:=by rw [←pow_add,←pow_mul,show 4*p+p=5*p by omega]
    _ < cf 11 10 ^ p:=Nat.pow_lt_pow_left h (by omega)
    _≤_:=cf_pow 11 10 p
end

/-! Short competitors and forced markers -/
def wallRange (R t:ℕ):Prop :=
  ∀ xs:List ℕ, xs.length ≤ R→∀ s, t ≤ s → tokenWall xs s
lemma wall_from_coeff {R k L:ℕ} (h:R < cf L k)
    (hw:9*L<10*k):wallRange R k:=by
  intro xs hx s hs
  obtain ⟨y,hy,hy',hv⟩ := cf_suffix_fresh (m:=s-k) xs.toFinset
    (xs.toFinset_card_le.trans_lt (hx.trans_lt h)) hs (by omega)
  exact ⟨by omega,s-k+L,y,by simpa using hy,hy',hv,by omega⟩
lemma wall_weaken {R t t':ℕ} (h:wallRange R t) (ht:t ≤ t') :
    wallRange R t':=fun xs hx s hs => h xs hx s (ht.trans hs)
lemma rough_hits (xs:List ℕ) (f:ℕ → Bool)
    (h:∀ y, f y=true→1 ≤ rough (decimal (decimal y).sum)) :
    (xs.filter f).length ≤ rough (xs.flatMap (fun y => decimal (decimal y).sum)):=by
  induction xs with
  | nil => simp
  | cons x t ih =>
    rw [List.filter_cons,List.flatMap_cons]
    have hh:=(rough_join (decimal (decimal x).sum) (t.flatMap (fun y => decimal (decimal y).sum))).1
    split
    · rename_i hx
      have:=h x hx
      rw [List.length_cons]
      omega
    · omega
lemma wall_on_rough {R t:ℕ} (hw:wallRange R t) {xs:List ℕ}
    (h:rough (xs.flatMap (fun y => decimal (decimal y).sum)) ≤ R)
    {s:ℕ} (hs:t ≤ s) (hr:1 ≤ rough (decimal s)) :
    tokenWall xs s:=by
  let f:=fun x:ℕ => (decimal x).sum == s
  have hh:=rough_hits xs f (by
    intro y hy
    rw [show (decimal y).sum=s from beq_iff_eq.mp hy]
    exact hr)
  obtain ⟨hp,m,y,hy,he,hy',hl⟩ := hw _ (hh.trans h) _ hs
  refine ⟨hp,m,y,fun hv => hy ?_,he,hy',hl⟩
  exact List.mem_filter.mpr ⟨hv,beq_iff_eq.mpr he⟩
lemma rough_pre_zero {b g:ℕ} (hb:1 ≤ b) (hg:1 ≤ g) (w:List ℕ) :
    1 ≤ rough (w++b :: List.replicate g 0):=by
  obtain ⟨g,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega:g≠0)
  have h:=(rough_join w (b :: List.replicate (g+1) 0)).1
  have he:1 ≤ rough (b :: List.replicate (g+1) 0):=by
    rw [rough,zeroStarts]
    have hd:b≠0:=by omega
    simp [List.replicate_succ,hd]
    omega
  exact (he.trans (Nat.le_add_left _ _)).trans h
lemma read_charge (w:List ℕ) (b g:ℕ) :
    b*10^g ≤ readNum (w++b :: List.replicate g 0):=by
  rw [←List.singleton_append,←List.append_assoc,read_join,read_one_more,read_zero,
    List.length_replicate,zero_add,mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
lemma guarded_prefix {xs p:List ℕ} {x R t b g:ℕ} {w v:List ℕ}
    (good:IsLeast {y:ℕ | 0 < y ∧ y ∉ xs ∧
        (∃ r, p=decimal (decimal y).sum++r ∧ r.head? ≠ some 0) ∧
        ∀ z:ℕ, 0 < z → z < y→(decimal z).sum=(decimal y).sum → z ∈ xs} x)
    (hw:wallRange R t)
    (h:rough (xs.flatMap (fun y => decimal (decimal y).sum)) ≤ R)
    (hb:1 ≤ b) (hg:1 ≤ g) (ht:t ≤ b*10^g)
    (he:decimal (decimal x).sum=(w++b :: List.replicate g 0)++1 :: v) :
    False:=by
  apply short_on_wall good (by decide:1≠0) he
  apply wall_on_rough hw h (ht.trans (read_charge _ _ _))
  rw [read_prefix he]
  exact rough_pre_zero hb hg w
lemma count_ones_filter (xs:List ℕ) :
    (xs.filter (fun y => (decimal y).sum == 1)).length =
      ((xs.map (fun y => (decimal y).sum)).count 1):=by
  induction xs with
  | nil => rfl
  | cons x t ih =>
    by_cases h:(decimal x).sum=1 <;> simp [h,ih]
lemma fresh_one {xs:List ℕ} {K:ℕ}
    (h:((xs.map (fun y => (decimal y).sum)).count 1) ≤ K) :
    ∃ i ≤ K, 10^i ∉ xs:=by
  let ys:=xs.filter (fun y => (decimal y).sum == 1)
  have hc:ys.length<(Finset.range (K+1)).card:=by
    rw [Finset.card_range]
    exact Nat.lt_succ_of_le ((count_ones_filter xs).trans_le h)
  have hu:Set.InjOn (fun i:ℕ => 10^i) ↑(Finset.range (K+1)):=by
    intro i _ j _ he
    exact (Nat.pow_right_injective (by decide:1<10)) he
  obtain ⟨i,hi,hv⟩ := supply_missing _ _ _ hc hu
  refine ⟨i,Nat.le_of_lt_succ (Finset.mem_range.mp hi),fun hm => hv ?_⟩
  exact List.mem_filter.mpr ⟨hm,beq_iff_eq.mpr (supply_pow_sum i)⟩
lemma read_initial {u v:List ℕ} (h:u <+: v):readNum u ≤ readNum v:=by
  obtain ⟨w,rfl⟩ := h
  rw [read_join]
  exact (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))).trans (Nat.le_add_left _ _)
lemma single_or_many {x d r:ℕ} {a z:List ℕ}
    (h:decimal x++a=1 :: d :: (List.replicate r 0++z))
    (ha:a.head? ≠ some 0) (hp:0 < x) :
    x=1∨(∃ u, decimal x=1 :: d :: u)∧(10+d)*10^r ≤ x:=by
  cases hdec:decimal x with
  | nil => exact (digit_nonempty hp hdec).elim
  | cons v t =>
    rw [hdec,List.cons_append,List.cons.injEq] at h
    obtain ⟨rfl,ht⟩ := h
    cases t with
    | nil =>
      have he:=congrArg readNum hdec
      rw [read_decimal] at he
      exact Or.inl he
    | cons e t =>
      have he:d :: List.replicate r 0 <+: e :: t:=by
        apply entire_chunk (v:=z) (r:=a) _ (by simp) ha
        simpa using ht
      obtain ⟨b,hb⟩ := he
      have hu:1 :: d :: List.replicate r 0 <+: decimal x:=by
        exact ⟨b,by rw [hdec,List.cons_append,hb]⟩
      have hl:=read_initial hu
      rw [read_decimal,show 1 :: d :: List.replicate r 0=[1,d]++List.replicate r 0 by rfl,
        read_join,read_zero,List.length_replicate,zero_add,
        show readNum [1,d]=10+d by simp [readNum,Nat.ofDigits_cons,add_comm],
        mul_comm] at hl
      rw [←hb]
      exact Or.inr ⟨⟨_,rfl⟩,hl⟩
lemma single_gate {xs p:List ℕ} {x K d r:ℕ} {a z:List ℕ}
    (good:IsLeast {y:ℕ | 0 < y ∧ y ∉ xs ∧
        (∃ r, p=decimal (decimal y).sum++r ∧ r.head? ≠ some 0) ∧
        ∀ z:ℕ, 0 < z → z < y→(decimal z).sum=(decimal y).sum → z ∈ xs} x)
    (hh:((xs.map (fun y => (decimal y).sum)).count 1) ≤ K)
    (hd:1 ≤ d) (hw:9*(K+1)<(10+d)*10^r)
    (h:decimal (decimal x).sum++a=1 :: d :: (List.replicate r 0++z))
    (ha:a.head? ≠ some 0):(decimal x).sum=1:=by
  obtain ⟨hx,_,_,_,b,hb,_⟩ := chosen_token good
  rcases single_or_many h ha (ds_pos hx) with hs | ⟨⟨u,hu⟩,hp⟩
  · exact hs
  obtain ⟨i,hi,hv⟩ := fresh_one hh
  have h₁:decimal 1=[1]:=by decide
  have he:=greedy_le good (Nat.pow_pos (by decide:0<10)) hv
    ⟨d :: (u++b),by rw [hb,hu,supply_pow_sum,h₁];rfl,by simp;omega⟩
  have hlt:10^i<10^(K+1):=Nat.pow_lt_pow_right (by decide) (by omega)
  have hd':=digit_sum_upper (he.trans_lt hlt)
  omega
lemma intact_field {s l w:List ℕ} {b g:ℕ} (h:l++w=s++b :: List.replicate g 0)
    (hw:w.head? ≠ some 0) (hn:w≠[]) :
    ∃ v, w=v++b :: List.replicate g 0:=by
  have hs:s <+: l++w := ⟨_,h.symm⟩
  rcases List.prefix_or_prefix_of_prefix (List.prefix_append l w) hs with h₁|h₂
  · obtain ⟨v,hv⟩ := h₁
    rw [←hv,List.append_assoc] at h
    exact ⟨v,List.append_cancel_left h⟩
  · obtain ⟨v,hv⟩ := h₂
    rw [←hv,List.append_assoc] at h
    have he:=List.append_cancel_left h
    by_cases hem:v=[]
    · exact ⟨[],by simpa [hem] using he⟩
    have hpre:=entire_chunk (v:=[]) (r:=w) (by rw [List.append_nil];exact he) hem hw
    have hh:=hpre.length_le
    have hf:=congrArg List.length he
    rw [List.length_append] at hf
    have:=List.length_pos_iff.mpr hn
    omega
lemma cut_first_digit {l w t v:List ℕ} {c:ℕ}
    (he:t++v=l++c :: w) (h:l.length < t.length) :
    ∃ u, t=l++c :: u:=by
  have ht:t <+: l++c :: w := ⟨v,he⟩
  have hl:l++[c] <+: l++c :: w := ⟨w,by simp⟩
  obtain ⟨u,hu⟩ := segment_order hl ht (by simp;omega)
  exact ⟨u,by rw [←hu];simp⟩
lemma initial_forbidden {l u:List ℕ} {b g:ℕ} (hg:1 ≤ g)
    (e:((u++b :: List.replicate g 0)++[1]) <+: l):List.Sublist [0,1] l:=by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega:g≠0)
  rw [List.replicate_succ',←List.cons_append,←List.append_assoc,List.append_assoc] at e
  exact (List.sublist_append_right _ _).trans e.sublist
section
variable {a:ℕ → List ℕ} (ini:Start a) (st:Steps a)
include ini st
lemma D_eleven:¬List.Sublist [0,1] (D a 11):=by
  have hp:=List.prefix_iff_eq_take.mp
    (prior (first_follows ini st) (by decide:11≤19))
  rw [initial_nineteen ini st,natural_length (first_follows ini st)
    (show a 0=[] by rw [ini _ (by decide),firstTerms])] at hp
  unfold D
  rw [hp]
  decide +kernel
lemma D_locate {T:ℕ} {L:List ℕ}
    (hl:L++[1] <+: D a T)
    (he:List.Sublist [0,1] (L++[1])) :
    ∃ i, 11 ≤ i ∧ i < T∧(D a i).length ≤ L.length ∧
      L.length<(D a (i+1)).length:=by
  let P:=fun i => (D a i).length ≤ L.length
  have hz:P 0:=by simp [P,D,ini 0 (by decide),firstTerms]
  let i:=Nat.findGreatest P T
  have hi:i ≤ T:=Nat.findGreatest_le _
  have hu:(D a i).length ≤ L.length:=Nat.findGreatest_spec (P:=P) (Nat.zero_le T) hz
  have hs:=hl.length_le
  simp only [List.length_append,List.length_singleton] at hs
  have ht:i < T:=by
    by_contra! h
    have h':=(D_mono ini st h).length_le
    omega
  have hv:L.length<(D a (i+1)).length:=lt_of_not_ge
    (Nat.findGreatest_is_greatest (P:=P) (n:=T) (show i < i+1 by omega) ht)
  refine ⟨i,?_,ht,hu,hv⟩
  by_contra! hn
  have hp:=segment_order hl (D_mono ini st ht) (by simp;omega)
  exact D_eleven ini st (he.trans (hp.trans (D_mono ini st (by omega:i+1≤11))).sublist)
lemma gate_index {T z K R t b g d r:ℕ} {u v:List ℕ}
    (hk:H a T ≤ K) (hr:rough (W a z) ≤ R) (hw:wallRange R t)
    (hb:1 ≤ b) (hg:1 ≤ g) (hd:1 ≤ d) (ht:t ≤ b*10^g)
    (hK:9*(K+1)<(10+d)*10^r)
    (hz:u++b :: List.replicate g 0 <+: W a z)
    (he:D a T=(u++b :: List.replicate g 0)++1 :: d :: (List.replicate r 0++v)) :
    ∃ i, i < T ∧ D a i=u++b :: List.replicate g 0 ∧ H a i < H a (i+1):=by
  let L:=u++b :: List.replicate g 0
  let w:=d :: (List.replicate r 0++v)
  have eq:D a T=L++1 :: w:=he
  have hl:L++[1] <+: D a T := ⟨w,by rw [eq];simp⟩
  obtain ⟨i,hi,hiT,h₁,h₂⟩ := D_locate ini st hl (initial_forbidden hg (List.prefix_refl _))
  have hn:=segment_order (D_mono ini st hiT.le) (show L <+: D a T from ⟨1::w,eq.symm⟩) h₁
  obtain ⟨q,hq⟩ := hn
  obtain ⟨p,x,_,good,hx⟩ := st i hi
  obtain ⟨y,hy,hy',_⟩ := D_cut st (by omega:11 ≤ i+1) hiT
  have eh:D a (i+1)=D a i++decimal (decimal x).sum:=read_step hx
  have et:decimal (decimal x).sum++y=q++1 :: w:=by
    rw [eq,←hq,eh,List.append_assoc,List.append_assoc] at hy
    exact List.append_cancel_left hy.symm
  rw [←hq,eh,List.length_append,List.length_append] at h₂
  have hlen:q.length<(decimal (decimal x).sum).length:=by omega
  have hnil:q=[]:=by
    by_contra hne
    obtain ⟨s,hs⟩ := cut_first_digit et hlen
    have hc:q.head? ≠ some 0:=head_left (hs ▸ head_clean (decimal x).sum)
    obtain ⟨w',hw'⟩ := intact_field (show D a i++q=u++b :: List.replicate g 0 from hq) hc hne
    have hp:D a i <+: W a z:=(show D a i <+: L from ⟨q,hq⟩).trans hz
    rw [hw'] at hs
    exact guarded_prefix good hw ((rough_le hp).trans hr) hb hg ht hs
  rw [hnil,List.append_nil] at hq
  rw [hnil,List.nil_append] at et
  have h₃:=single_gate good ((H_mono ini st hiT.le).trans hk) hd hK et hy'
  refine ⟨i,hiT,hq,?_⟩
  simp [H,hx,h₃]
end
def gateCharge (a:ℕ → List ℕ) (x i n:ℕ):Prop :=
  H a n < H a (n+1)∧∃ j:ℕ, a (j+1)=a j++[x] ∧
    (W a j).length≤(D a n).length ∧
    (W a (j+1)).length=(D a n).length+i+1
section
variable {a:ℕ → List ℕ} (ini:Start a) (st:Steps a)
include ini st
lemma clock_at {x z:ℕ} (hx:x ∈ a z) :
    ∃ j, j < z ∧ a (j+1)=a j++[x]:=by
  induction z with
  | zero => rw [ini 0 (by decide),firstTerms] at hx;simp at hx
  | succ z ih =>
    obtain ⟨y,he⟩ := first_follows ini st z
    rw [he] at hx
    rcases List.mem_append.mp hx with h|h
    · obtain ⟨j,hj,hx⟩ := ih h
      exact ⟨j,by omega,hx⟩
    · rw [List.mem_singleton.mp h]
      exact ⟨z,by omega,he⟩
lemma charge_strict {n:ℕ} (h:H a n < H a (n+1)) :
    (D a n).length<(D a (n+1)).length:=by
  obtain ⟨x,hx⟩ := first_follows ini st n
  have hd:(decimal x).sum=1:=by
    by_contra hh
    simp [H,hx,hh] at h
  unfold D
  rw [read_step hx,List.length_append,hd]
  exact Nat.lt_add_of_pos_right (List.length_pos_iff.mpr (digit_nonempty (by decide)))
lemma gate_identical {x i y k m n:ℕ} (hx:gateCharge a x i n)
    (hy:gateCharge a y k m) (he:H a n=H a m):(x,i)=(y,k):=by
  obtain ⟨hu,j,hj,h₁,h₂⟩ := hx
  obtain ⟨hv,l,hl,h₃,h₄⟩ := hy
  have hnm:n=m:=by
    rcases lt_trichotomy n m with h|h|h
    · have:=H_mono ini st (show n+1 ≤ m from h)
      omega
    · exact h
    · have:=H_mono ini st (show m+1 ≤ n from h)
      omega
  subst m
  have hjl:j=l:=by
    rcases lt_trichotomy j l with h|h|h
    · have:=(W_mono ini st (show j+1 ≤ l from h)).length_le
      omega
    · exact h
    · have:=(W_mono ini st (show l+1 ≤ j from h)).length_le
      omega
  subst l
  have hxy:x=y:=List.singleton_inj.mp (List.append_cancel_left (hj.symm.trans hl))
  exact Prod.ext hxy (show i=k by omega)
lemma mark_occurrence {T z t K R B b0 x i b g d r:ℕ} {u v:List ℕ}
    (hz:z ≤ J a T) (hk:H a T ≤ K) (hr:rough (W a z) ≤ R)
    (hw:wallRange R t) (hb:D a B <+: W a b0)
    (hx:x ∈ a z) (hy:x ∉ a b0)
    (hp:1 ≤ b) (hg:1 ≤ g) (hd:1 ≤ d) (ht:t ≤ b*10^g)
    (hK:9*(K+1)<(10+d)*10^r)
    (he:decimal x=(u++b :: List.replicate g 0) ++
      (1 :: d :: (List.replicate r 0++v))) (hi:i=v.length+r+1) :
    ∃ n, H a B ≤ H a n ∧ H a n < H a T ∧ gateCharge a x i n:=by
  obtain ⟨j,hj,hxj⟩ := clock_at ini st hx
  have hb0:b0 ≤ j:=by
    by_contra! h
    exact hy ((prior (first_follows ini st) h).subset (by rw [hxj];simp))
  have hpre:=W_mono ini st hj
  have hwj:W a (j+1)=W a j++decimal x:=source_step hxj
  let L:=(W a j++u)++b :: List.replicate g 0
  let tail:=1 :: d :: (List.replicate r 0++v)
  have hwL:W a (j+1)=L++tail:=by
    unfold L tail
    rw [hwj,he];simp only [List.append_assoc]
  have hL:L <+: W a z:=(show L <+: W a (j+1) from ⟨tail,hwL.symm⟩).trans hpre
  obtain ⟨s,hs⟩ := hpre.trans ((W_mono ini st hz).trans (J_read ini st T))
  have hv:D a T=L++1 :: d :: (List.replicate r 0++(v++s)):=by
    rw [←hs,hwL,List.append_assoc]
    simp [tail]
  obtain ⟨n,hn,hen,hmark⟩ := gate_index ini st hk hr hw hp hg hd ht hK hL hv
  have hlen:(W a j).length≤(D a n).length:=by
    rw [hen,List.length_append,List.length_append]
    omega
  have hB:B ≤ n:=by
    by_contra! hf
    have h₁:=(D_mono ini st (show n+1 ≤ B from hf)).length_le
    have h₂:=(hb.trans (W_mono ini st hb0)).length_le
    have h₃:=charge_strict ini st hmark
    omega
  refine ⟨n,H_mono ini st hB,hmark.trans_le (H_mono ini st hn),hmark,j,hxj,hlen,?_⟩
  have hn':D a n=L:=hen
  rw [hwL,hn',List.length_append,hi]
  simp only [tail,List.length_cons,List.length_append,List.length_replicate]
  omega
end
section
variable {a:ℕ → List ℕ} (ini:Start a) (st:Steps a)
include ini st
lemma g_budget {T z t K R B b0:ℕ}
    (hz:z ≤ J a T) (hk:H a T ≤ K) (hr:rough (W a z) ≤ R)
    (hw:wallRange R t) (hb:D a B <+: W a b0) (hBT:B ≤ T)
    (G:Finset (ℕ × ℕ))
    (hg:∀ x i, (x,i)∈G → x ∈ a z ∧ x ∉ a b0 ∧
      ∃ b g d r:ℕ, ∃ u v:List ℕ,
      1 ≤ b ∧ b<10∧1 ≤ g∧1 ≤ d ∧ d<10 ∧ t ≤ b*10^g ∧
      9*(K+1)<(10+d)*10^r ∧
      decimal x=(u++b :: List.replicate g 0) ++
        (1 :: d :: (List.replicate r 0++v)) ∧ i=v.length+r+1) :
    G.card + H a B ≤ H a T:=by
  have ho:∀ p:ℕ × ℕ, p ∈ G →
      ∃ n, H a B ≤ H a n ∧ H a n < H a T ∧ gateCharge a p.1 p.2 n:=by
    rintro ⟨x,i⟩ he
    obtain ⟨hx,hy,b,g,d,r,u,v,hp,_,hh,hd,_,ht,hK,hs,hi⟩ := hg x i he
    exact mark_occurrence ini st hz hk hr hw hb hx hy hp hh hd ht hK hs hi
  let f:=fun p:ℕ × ℕ => if h:p ∈ G then (ho p h).choose else 0
  have hf:∀ p ∈ G, H a B ≤ H a (f p) ∧ H a (f p) < H a T ∧
      gateCharge a p.1 p.2 (f p):=by
    intro p hp
    simp only [f,dif_pos hp]
    exact (ho p hp).choose_spec
  let F:=fun p => H a (f p)-H a B
  have mm:Set.MapsTo F ↑G ↑(Finset.range (H a T-H a B)):=by
    intro p hp
    obtain ⟨hl,hh,_⟩ := hf p hp
    apply Finset.mem_range.mpr
    unfold F
    omega
  have inj:Set.InjOn F ↑G:=by
    intro p hp q hq h
    obtain ⟨hl,_,hx⟩ := hf p hp
    obtain ⟨hl',_,hy⟩ := hf q hq
    unfold F at h
    exact gate_identical ini st hx hy (by omega)
  have hc:=Finset.card_le_card_of_injOn F mm inj
  rw [Finset.card_range] at hc
  have:=H_mono ini st hBT
  omega
lemma g_exclude {T z t s L K R:ℕ}
    (hz:z ≤ J a T) (hk:H a T ≤ K) (hr:rough (W a z) ≤ R)
    (hw:wallRange R t) (ha:∀ x, x<10^L→(decimal x).sum=s → x ∈ a z) :
    ¬cfGuardWitness L s t K:=by
  rintro ⟨G,hG,hg⟩
  have h₀:a 0=[]:=by rw [ini 0 (by decide),firstTerms]
  have h:=g_budget ini st hz hk hr hw (D_read ini st 0) (Nat.zero_le T) G
  have hc:G.card + H a 0 ≤ H a T:=by
    apply h
    intro x i he
    obtain ⟨hl,hs,hp⟩ := hg x i he
    exact ⟨ha x hl hs,by simp [h₀],hp⟩
  omega
lemma g_missing {T z t L K R e:ℕ}
    (hz:z ≤ J a T) (hk:H a T ≤ K) (hr:rough (W a z) ≤ R)
    (hw:wallRange R t) (hg:cfGuardWitness L (10^(e+1)-1) t K) :
    ∃ y, y ∈ cfPureValues L ∧ y ∉ a z:=by
  by_contra! hh
  exact g_exclude ini st hz hk hr hw
    (fun x hl hs => hh x (cf_pure_mem.mpr ⟨hl,e,hs⟩)) hg
end
section
variable {a:ℕ → List ℕ} (ini:Start a) (st:Steps a)
include ini st
lemma shorter_present {x t:ℕ} (hx:x ∈ a (t+1))
    (hs:3≤(decimal x).sum) (hl:3<(decimal x).length)
    (y:ℕ) (hy:y<10^((decimal x).length-1))
    (he:(decimal y).sum=(decimal x).sum):y ∈ a t:=by
  obtain ⟨j,hj,hxj⟩ := clock_at ini st hx
  have hn:11 ≤ j:=by
    by_contra! h
    have ha:=(prior (first_follows ini st) (by omega:j+1≤19)).subset
      (show x ∈ a (j+1) by rw [hxj];simp)
    rw [initial_nineteen ini st] at ha
    have hb:∀ z∈[1,2,3,4,5,6,7,8,9,109,18,10,17,19,89,100,27,26,36],
        (decimal z).length≤3:=by decide +kernel
    exact hl.not_ge (hb x ha)
  have hp:0 < y:=by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at he
    have hz:(decimal 0).sum=0:=rfl
    omega
  have hxy:y < x:=by
    by_contra! h
    have:=decimal_len (h.trans_lt hy)
    omega
  obtain ⟨p,z,_,g,e⟩ := st j hn
  have hzx:z=x:=List.singleton_inj.mp (List.append_cancel_left (e.symm.trans hxj))
  subst z
  exact (prior (first_follows ini st) (by omega:j ≤ t)).subset (g.1.2.2.2 _ hp hxy he)
lemma g_for_sum {T K R t:ℕ} (hk:H a T ≤ K)
    (hr:rough (W a (J a T)) ≤ R) (hw:wallRange R t)
    {x:ℕ} (hx:x ∈ a (J a T+1))
    (hs:3≤(decimal x).sum) (hl:3<(decimal x).length) :
    ¬ cfGuardWitness ((decimal x).length-1) (decimal x).sum t K :=
  g_exclude ini st le_rfl hk hr hw (shorter_present ini st hx hs hl)
lemma g_for_sum_large {p T K:ℕ} (hp:40 ≤ p) (hk:H a T ≤ K)
    (hz:J a T+1≤10^(4*p))
    {x:ℕ} (hx:x ∈ a (J a T+1))
    (hs:3≤(decimal x).sum) (hl:p<(decimal x).length) :
    ¬cfGuardWitness ((decimal x).length-1) (decimal x).sum (10*p) K:=by
  have hh:10^(4*p)≤2^(31*p):=by
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have hr:=rough_source ini st (by omega:8≤31*p)
    (show J a T≤2^(31*p) by omega)
  exact g_for_sum ini st hk
    (hr.trans (Nat.mul_le_mul (by omega:J a T≤10^(4*p)+1) (Nat.le_succ _)))
    (wall_from_coeff (cf_10p hp) (by omega)) hx hs (by omega)
end

/-! The exact small cases and the compressed replay -/
def f_prior (xs:List ℕ) (d:ℕ) :=
  (xs.reverse.find? (fun y => y != 109 && (decimal y).sum == d)).getD 0
def f_at (xs:List ℕ) (x:ℕ):Bool :=
  let p:=(xs.flatMap decimal).drop (xs.flatMap (fun y => decimal (decimal y).sum)).length
  let w:=decimal x
  let t:=decimal w.sum
  decide (0 < x) && !(xs.contains x) && t.isPrefixOf p &&
    (p.drop t.length).head? != some 0 && decide (9*w.length<10^5) &&
    (List.range 6).all fun k =>
      if k == 0 || (p.drop k).head? == some 0 then true else
      let d:=Nat.ofDigits 10 (p.take k).reverse
      decide (9*w.length < d) || f_exclude d (f_prior xs d) x
lemma f_prior_lt {xs:List ℕ}
    (h:∀ z ∈ xs, z≠109→∀ y:ℕ, 0 < y → y < z →
      (decimal y).sum=(decimal z).sum → y ∈ xs)
    {y:ℕ} (hy:0 < y) (hu:y ∉ xs):f_prior xs (decimal y).sum < y:=by
  unfold f_prior
  cases he:xs.reverse.find? (fun z => z != 109 && (decimal z).sum == (decimal y).sum) with
  | none => exact hy
  | some z =>
    have hh:=List.find?_some he
    have hz:=List.mem_reverse.mp (List.mem_of_find?_eq_some he)
    rw [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at hh
    change z < y
    by_contra! hle
    rcases lt_or_eq_of_le hle with hlt|rfl
    · exact hu (h z hz hh.1 y hy hlt hh.2.symm)
    · exact hu hz
lemma f_strict {x y:ℕ} (hy:y < x) :
    (decimal y).sum≤9*(decimal x).length:=by
  have hw:y<10^(decimal x).length:=by
    rw [decimal,List.length_reverse]
    exact hy.trans (Nat.lt_base_pow_length_digits (by decide:1<10))
  have ht:=(f_threshold 0 (decimal x).length y (by decide) (by simpa using hw)).1
  simpa using ht
lemma f_at_sound {xs p:List ℕ} {x:ℕ}
    (hp:xs.flatMap decimal=xs.flatMap (fun y => decimal (decimal y).sum)++p)
    (h:∀ z ∈ xs, z≠109→∀ y:ℕ, 0 < y → y < z →
      (decimal y).sum=(decimal z).sum → y ∈ xs)
    (hc:f_at xs x=true) :
    IsLeast {y:ℕ | 0 < y ∧ y ∉ xs ∧
        (∃ r, p=decimal (decimal y).sum++r ∧ r.head? ≠ some 0) ∧
        ∀ z:ℕ, 0 < z → z < y→(decimal z).sum=(decimal y).sum → z ∈ xs} x:=by
  rw [f_at,hp,List.drop_left] at hc
  have hmem:xs.contains x=false ↔ x ∉ xs:=by simp
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,hmem,
    List.isPrefixOf_iff_prefix,bne_iff_ne,List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨hx,hu⟩,⟨r,hr⟩⟩,hr'⟩,hb⟩,ht⟩ := hc
  rw [← hr,List.drop_left] at hr'
  have hm (y:ℕ) (hy:0 < y) (hny:y ∉ xs)
      (hs:∃ r, p=decimal (decimal y).sum++r ∧ r.head? ≠ some 0):x ≤ y:=by
    by_contra! hlt
    have hd:=f_strict hlt
    obtain ⟨w,hw,hlead⟩ := hs
    let d:=(decimal y).sum
    have hpos:0 < d:=by
      have hn:Nat.digits 10 y≠[]:=Nat.digits_ne_nil_iff_ne_zero.mpr hy.ne'
      have hz:=Nat.getLast_digit_ne_zero 10 hy.ne'
      have hl:=List.getLast?_eq_some_getLast hn
      unfold d
      cases he:decimal y with
      | nil => simp [decimal] at he; exact False.elim (hn he)
      | cons a t =>
        have hd:(decimal y).head?=some a:=by simp [he]
        rw [decimal,List.head?_reverse,hl,Option.some.injEq] at hd
        rw [List.sum_cons]
        omega
    have hk:(decimal d).length<6:=by
      have hl:=Nat.base_pow_length_digits_le 10 d (by decide) hpos.ne'
      change d≤_ at hd
      by_contra! he
      rw [decimal,List.length_reverse] at he
      have hs:=Nat.pow_le_pow_right (n:=10) (by decide) he
      omega
    have hk0:(decimal d).length≠0:=by
      simpa [decimal] using (Nat.digits_ne_nil_iff_ne_zero (b:=10)).mpr hpos.ne'
    have ht':=ht (decimal d).length (List.mem_range.mpr hk)
    change p=decimal d++w at hw
    rw [hw,List.drop_left,List.take_left] at ht'
    have he:Nat.ofDigits 10 (decimal d).reverse=d:=by
      simp [decimal,Nat.ofDigits_digits]
    simp only [hk0,beq_iff_eq,hlead,he,Bool.or_eq_true,decide_eq_true_eq,or_self,if_false] at ht'
    exact f_exclude_sound (ht'.resolve_left (not_lt_of_ge hd))
      (f_prior_lt h hy hny) hlt rfl
  refine ⟨⟨hx,hu,⟨r,hr.symm,hr'⟩,?_⟩,fun y h => hm y h.1 h.2.1 h.2.2.1⟩
  intro y hy hlt he
  by_contra hny
  exact hlt.not_ge (hm y hy hny (by rw [he];exact ⟨r,hr.symm,hr'⟩))
lemma f_base_closed :
    ∀ z∈[1,2,3,4,5,6,7,8,9,109,18,10,17,19,89,100,27,26,36], z≠109→∀ y:ℕ, 0 < y → y < z →
      (decimal y).sum=(decimal z).sum → y∈[1,2,3,4,5,6,7,8,9,109,18,10,17,19,89,100,27,26,36]:=by
  let a:List ℕ:=[1,2,3,4,5,6,7,8,9,109,18,10,17,19,89,100,27,26,36]
  have h:a.all (fun z => z == 109 || (List.range z).all (fun y =>
      decide (0 < y→(decimal y).sum=(decimal z).sum → y ∈ a)))=true:=by
    unfold a
    decide +kernel
  intro z hz he y hy hlt hds
  have ha:=List.all_eq_true.mp h z hz
  rw [Bool.or_eq_true,beq_iff_eq] at ha
  exact of_decide_eq_true (List.all_eq_true.mp (ha.resolve_left he) y
    (List.mem_range.mpr hlt)) hy hds
lemma f_closed {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a)
    (n:ℕ) (hn:19 ≤ n) :
    ∀ z ∈ a n, z≠109→∀ y:ℕ, 0 < y → y < z →
      (decimal y).sum=(decimal z).sum → y ∈ a n:=by
  induction n,hn using Nat.le_induction with
  | base => rw [initial_nineteen h0 hs];exact f_base_closed
  | succ n hn ih =>
    obtain ⟨p,x,_,hx,ha⟩ := hs n (by omega)
    rw [ha]
    intro z hz he y hy hlt hds
    apply List.mem_append_left
    rcases List.mem_append.mp hz with hz|hz
    · exact ih z hz he y hy hlt hds
    · rw [List.mem_singleton] at hz
      subst z
      exact hx.1.2.2.2 y hy hlt hds
lemma f_history_mono {a:ℕ → List ℕ}
    (hs:Steps a)
    {i j:ℕ} (hi:11 ≤ i) (hij:i ≤ j):a i ⊆ a j:=by
  induction j,hij using Nat.le_induction with
  | base => exact fun _ hx => hx
  | succ j hj ih =>
    obtain ⟨_,x,_,_,ha⟩ := hs j (by omega)
    rw [ha]
    exact fun _ hx => List.mem_append_left _ (ih hx)
lemma f_unique_position {a:ℕ → List ℕ}
    (hs:Steps a)
    {i j x:ℕ} (hi:11 ≤ i) (hj:11 ≤ j)
    (he:a (i+1)=a i++[x]) (he':a (j+1)=a j++[x]):i=j:=by
  have aux {i j:ℕ} (hi:11 ≤ i) (hle:i < j)
      (e:a (i+1)=a i++[x]) (e':a (j+1)=a j++[x]):False:=by
    obtain ⟨_,y,_,hy,ha⟩ := hs j (by omega)
    have heq:=List.append_cancel_left (ha.symm.trans e')
    simp only [List.singleton_inj] at heq
    exact hy.1.2.1 (f_history_mono hs (by omega) hle (by rw [e,heq];simp))
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (aux hi h he he')
  · exact h
  · exact False.elim (aux hj h he' he)
lemma f_token_pos {x:ℕ} (hx:0 < x):0<(decimal (decimal x).sum).length:=by
  have hn:Nat.digits 10 x≠[]:=Nat.digits_ne_nil_iff_ne_zero.mpr hx.ne'
  have hz:=Nat.getLast_digit_ne_zero 10 hx.ne'
  have hl:=List.getLast?_eq_some_getLast hn
  have hs:0<(decimal x).sum:=by
    cases he:decimal x with
    | nil => simp [decimal] at he;exact False.elim (hn he)
    | cons d t =>
      have hd:(decimal x).head?=some d:=by simp [he]
      rw [decimal,List.head?_reverse,hl,Option.some.injEq] at hd
      rw [List.sum_cons]
      omega
  exact List.length_pos_iff.mpr (by simpa [decimal] using
    (Nat.digits_ne_nil_iff_ne_zero (b:=10)).mpr hs.ne')
lemma f_length {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a)
    (n:ℕ) (hn:19 ≤ n) :
    (a n).length=n ∧ n≤((a n).flatMap (fun y => decimal (decimal y).sum)).length:=by
  induction n,hn using Nat.le_induction with
  | base =>
    rw [initial_nineteen h0 hs]
    decide +kernel
  | succ n hn ih =>
    obtain ⟨p,x,_,hx,ha⟩ := hs n (by omega)
    have hp:=f_token_pos hx.1.1
    rw [ha,List.length_append,List.length_singleton,List.flatMap_append,List.flatMap_singleton,
      List.length_append]
    omega
def f_data:List ℕ :=
  [1,2,3,4,5,6,7,8,9,109,18,10,17,19,
   89,100,27,26,36,199999999999,11,16,20,15,12,24,199,45,
   54,63,72,81,90,108,117,126,135,29,79,299,69,39,
   101,13,289,144,22,14,23,31,33,21,25,110,35,1000,
   9999999999,28,44,38,34,48,42,49,32,200,153,43,162,1001,
   171,180,51,207,30,216,37,47,102,1010,53,225,59,40,
   499,68,599,111,58,120,399,799,10000,46,201,41,2*10^111-1,234,
   243,252,261,270,306,315,324,333,342,1100,62,103,112,210,
   71,300,121,130,80,202,699,351,1002,2000,3*10^22-1,78,1011,211,
   1020,88,10001,289999999999,56,52,65,899999999,50,100000,389,61,3999,489,
   60,1101,70,220,106,55,10010,64,73,104,1110,589,113,122,
   360,49999,301,405,414,105,107,131,423,432,74,87,116,1000000,
   398,1200,441,450,115,504,513,2*10^1111-1,310,114,479,77,83,522,
   531,540,603,612,621,630,702,711,720,801,810,900,1008,1017,
   1026,1035,1044,1053,1062,1071,1080,1107,1116,1125,1134,1143,1152,1161,
   1170,1206,1215,1224,1233,1242,1251,1260,1305,1314,1323,1332,1341,1350,
   1404,1413,1422,1431,1440,1503,1512,1521,1530,1602,1611,1620,1701,1710,
   1800,2007,2016,2025,2034,2043,2052,2061,2070,2106,2115,2124,2133,2142,
   2151,2160,2205,2214,2223,2232,2241,2250,2304,2313,2322,2331,2340,2403,
   2412,2421,2430,2502,2511,2520,2601,2610,2700,3006,3015,3024,3033,3042,
   3051,3060,3105,3114,3123,3132,3141,3150,3204,3213,3222,3231,689,400,
   789,2001,889,598,123,57,79999999,4899,132,2010,96,2100,798,3000,
   6999,7999,498,298999999999,141,10100,82,4999,66,11000,91,124,10000000]
lemma f_size:f_data.length=321:=by decide +kernel
def f_slice (j:ℕ):Bool :=
    f_at (f_data.take (j+19)) f_data[j+19]!
set_option maxHeartbeats 4000000 in
lemma f_checked (i:Fin 302) :
    f_at (f_data.take (i.val+19)) f_data[i.val+19]! = true:=by
  have cert:∀ j:ℕ, j<19→∀ k:Fin 16,
      16*j + k.val<302 → f_slice (16*j + k.val)=true:=by
    intro j hj
    interval_cases j <;> decide +kernel
  let k:Fin 16 := ⟨i.val%16,by omega⟩
  have e:16*(i.val/16) + k.val=i.val:=Nat.div_add_mod _ _
  have h:=cert (i.val/16) (by omega) k (by rw [e];exact i.isLt)
  rw [e] at h
  exact h
lemma f_indexed {m:ℕ} (hlo:19 ≤ m) (hhi:m<321) :
    f_at (f_data.take m) f_data[m]! = true:=by
  have ht:=f_checked ⟨m-19,by omega⟩
  rwa [Fin.val_mk,Nat.sub_add_cancel hlo] at ht
lemma f_take_step {i:ℕ} (hi:i<321) :
    f_data.take (i+1)=f_data.take i++[f_data[i]!]:=by
  have hl:i < f_data.length:=by rwa [f_size]
  rw [List.take_add_one,List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hl]
  rfl
lemma f_data_eq {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a)
    (m:ℕ) (hm:19 ≤ m) (hm':m≤321):a m=f_data.take m:=by
  induction m,hm using Nat.le_induction with
  | base =>
    rw [initial_nineteen h0 hs]
    rfl
  | succ m hm ih =>
    obtain ⟨p,y,hp,hy,ha⟩ := hs m (by omega)
    have he:=ih (by omega)
    have ht:=f_indexed hm hm'
    rw [← he] at ht
    have hx:=f_at_sound hp (f_closed h0 hs m hm) ht
    rw [ha,hy.unique hx,he,f_take_step hm']
lemma g_read {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a) (m n:ℕ) (hmn:m ≤ n) :
    a m=(a n).take m:=by
  have step (i:ℕ):∃ y, a (i+1)=a i++[y]:=by
    by_cases h:11 ≤ i
    · obtain ⟨p,x,_,_,e⟩ := hs i h
      exact ⟨x,e⟩
    · rw [h0 _ (by omega),h0 _ (by omega),firstTerms]
      exact ⟨_,rfl⟩
  have len (i:ℕ):(a i).length=i:=by
    induction i with
    | zero => rw [h0 _ (by decide),firstTerms];rfl
    | succ i ih =>
      obtain ⟨y,e⟩ := step i
      simp [e,ih]
  induction n,hmn using Nat.le_induction with
  | base => exact ((List.take_eq_self_iff _).mpr (len m).le).symm
  | succ i hi ih =>
    obtain ⟨y,e⟩ := step i
    rw [e,List.take_append_of_le_length (show m≤(a i).length by rw [len];exact hi)]
    exact ih
lemma g_source {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a) (m:ℕ) (hm:m≤321) :
    a m=f_data.take m:=by
  rw [g_read h0 hs m 321 hm, f_data_eq h0 hs 321 (by decide) le_rfl,
      List.take_take,min_eq_left hm]
lemma g_start (xs:List ℕ) (h:∀ y ∈ xs, 0 < y) :
    (xs.flatMap decimal).head? ≠ some 0:=by
  cases xs with
  | nil => simp
  | cons x xs =>
    have hx:0 < x:=h x (by simp)
    have hn:Nat.digits 10 x≠[]:=Nat.digits_ne_nil_iff_ne_zero.mpr hx.ne'
    have he:(decimal x).head?=some ((Nat.digits 10 x).getLast hn):=by
      rw [decimal,List.head?_reverse,List.getLast?_eq_some_getLast hn]
    rw [List.flatMap_cons,List.head?_append,he]
    exact fun e => Nat.getLast_digit_ne_zero 10 hx.ne' (Option.some.inj e)
lemma g_run (k:ℕ) (l r z:List ℕ) (hr:r.head? ≠ some 0)
    (he:l++r=List.replicate k 0++z):k ≤ l.count 0:=by
  induction k generalizing l with
  | zero => omega
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append] at he
    cases l with
    | nil => exact (hr (by simpa using congrArg List.head? he)).elim
    | cons x l =>
      rw [List.cons_append,List.cons.injEq] at he
      obtain ⟨rfl,he⟩ := he
      simpa using Nat.succ_le_succ (ih l he)
lemma g_flat {k:ℕ} (hk:0 < k) {xs:List ℕ}
    (h:∀ y ∈ xs, 0 < y∧(decimal y).count 0 < k) :
    ∀ l r:List ℕ, xs.flatMap decimal ≠ l++List.replicate k 0++r:=by
  induction xs with
  | nil =>
    intro l r e
    have hlen:=congrArg List.length e
    simp only [List.flatMap_nil,List.length_nil,List.length_append,
      List.length_replicate] at hlen
    omega
  | cons x xs ih =>
    have ht:∀ y ∈ xs, 0 < y∧(decimal y).count 0 < k :=
      fun y hy => h y (List.mem_cons_of_mem _ hy)
    intro l r e
    rw [List.flatMap_cons,List.append_assoc] at e
    rcases List.append_eq_append_iff.mp e with ⟨w,_,h₁⟩|⟨w,h₁,h₂⟩
    · exact ih ht w r (by rw [List.append_assoc]; exact h₁)
    · have hc:=(h x (by simp)).2
      have hp:=g_run k w _ r (g_start xs (fun y hy => (ht y hy).1)) h₂.symm
      rw [h₁,List.count_append] at hc
      omega
lemma g_positions (k:ℕ) (hk:2 ≤ k) (hu:k≤6) :
    ∃ i j:ℕ, 11 ≤ i ∧ i < j ∧ j<321 ∧
      f_data[i]! = 10^k ∧ f_data[j]! = 10^(k+1) ∧
      ((f_data.take j).drop (i+1)).all (fun y => decide (0 < y∧(decimal y).count 0 < k))=true:=by
  interval_cases k
  · exact ⟨15,55,by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨55,92,by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨92,135,by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨135,167,by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨167,320,by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel⟩
lemma g_small {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a)
    (k:ℕ) (hk:2 ≤ k) (hu:k≤6)
    (i j:ℕ) (hi:11 ≤ i) (hij:i < j)
    (mi:a (i+1)=a i++[10^k]) (mj:a (j+1)=a j++[10^(k+1)]) :
    let B:=(10^k-1)/9
    let W:=(a j).flatMap decimal
    (∀ u:List ℕ, W=(a (i+1)).flatMap decimal++u →
      ∀ l r:List ℕ, u ≠ l++List.replicate k 0++r) ∧
    (7 ≤ k → W.count 1 < B ∧ j*(B+1)<((B-10^(k-1))/2)^2):=by
  obtain ⟨p,q,hp,hpq,hq,he,hf,hg⟩ := g_positions k hk hu
  have ep:a (p+1)=a p++[10^k]:=by
    rw [g_source h0 hs _ (by omega),g_source h0 hs p (by omega),
      f_take_step (by omega:p<321),he]
  have eq:a (q+1)=a q++[10^(k+1)]:=by
    rw [g_source h0 hs _ hq,g_source h0 hs q hq.le,f_take_step hq,hf]
  have hip:=f_unique_position hs hi hp mi ep
  have hjq:=f_unique_position hs (by omega) (by omega) mj eq
  subst i j
  dsimp only
  refine ⟨?_,fun h => by omega⟩
  intro u heq
  have hspl:a q=a (p+1)++(f_data.take q).drop (p+1):=by
    rw [g_read h0 hs (p+1) q hpq,g_source h0 hs q hq.le,List.take_append_drop]
  rw [hspl,List.flatMap_append] at heq
  rw [← List.append_cancel_left heq]
  exact g_flat (by omega) (fun y hy => of_decide_eq_true (List.all_eq_true.mp hg y hy))
lemma g_ten {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a) (m:ℕ) (hm:321 ≤ m) :
    ∀ y:ℕ, 0 < y → y≤109→(decimal y).sum=10 → y ∈ a m:=by
  have he:∀ j:Fin 110, 0 < j.val→(decimal j.val).sum=10 →
      j.val ∈ f_data.take 321:=by decide +kernel
  intro y hp hu hd
  apply f_history_mono hs (by decide:11≤321) hm
  rw [g_source h0 hs _ le_rfl]
  exact he ⟨y,by omega⟩ hp hd
def g_prior (ys:List ℕ) (s:ℕ):ℕ :=
  if s=10 then max 109 (f_prior ys s) else f_prior ys s
lemma g_prior_lt {xs ys:List ℕ}
    (hc:∀ z ∈ xs, z≠109→∀ y:ℕ, 0 < y → y < z →
      (decimal y).sum=(decimal z).sum → y ∈ xs)
    (ht:∀ y:ℕ, 0 < y → y≤109→(decimal y).sum=10 → y ∈ xs)
    (hy:ys ⊆ xs) {y:ℕ} (hp:0 < y) (hu:y ∉ xs) :
    g_prior ys (decimal y).sum < y:=by
  have h:f_prior ys (decimal y).sum < y:=by
    unfold f_prior
    cases he:ys.reverse.find? (fun z => z != 109 && (decimal z).sum == (decimal y).sum) with
    | none => exact hp
    | some z =>
      have hh:=List.find?_some he
      have hz:=hy (List.mem_reverse.mp (List.mem_of_find?_eq_some he))
      rw [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at hh
      change z < y
      by_contra! hle
      rcases lt_or_eq_of_le hle with hlt|rfl
      · exact hu (hc z hz hh.1 y hp hlt hh.2.symm)
      · exact hu hz
  rw [g_prior]
  split
  · rename_i he
    exact max_lt (by by_contra! hle;exact hu (ht y hp hle he)) h
  · exact h
def g_probe (ys w:List ℕ) (x:ℕ):Bool :=
  let t:=decimal (decimal x).sum
  decide (0 < x) && !(ys.contains x) && t.isPrefixOf w &&
    (w.drop t.length).head? != some 0 && decide (9*(decimal x).length<10^5) &&
    decide (w.length=6) && decide (t.length<6) &&
    (List.range 6).all fun m =>
      if m == 0 || (w.drop m).head? == some 0 then true else
      let d:=Nat.ofDigits 10 (w.take m).reverse
      decide (9*(decimal x).length < d) ||
      decide (x+1≤(d%9+1)*10^(d/9)) || f_gap 240 (g_prior ys d+1) (x-1) d d
lemma g_probe_sound {xs ys p w:List ℕ} {x:ℕ}
    (hw:w <+: p)
    (hc:∀ z ∈ xs, z≠109→∀ y:ℕ, 0 < y → y < z →
      (decimal y).sum=(decimal z).sum → y ∈ xs)
    (ht:∀ y:ℕ, 0 < y → y≤109→(decimal y).sum=10 → y ∈ xs)
    (hy:ys ⊆ xs) (ha:x ∈ xs → x ∈ ys)
    (hk:g_probe ys w x=true) :
    IsLeast {y:ℕ | 0 < y ∧ y ∉ xs ∧
        (∃ r, p=decimal (decimal y).sum++r ∧ r.head? ≠ some 0) ∧
        ∀ z:ℕ, 0 < z → z < y→(decimal z).sum=(decimal y).sum → z ∈ xs} x:=by
  have hmem:ys.contains x=false ↔ x ∉ ys:=by simp
  simp only [g_probe,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,hmem,
    List.isPrefixOf_iff_prefix,bne_iff_ne,List.all_eq_true] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨hx,hu⟩,⟨r,hr⟩⟩,hr'⟩,hb⟩,hw6⟩,h6⟩,test⟩ := hk
  have hp:∃ r, p=decimal (decimal x).sum++r ∧ r.head? ≠ some 0:=by
    obtain ⟨v,hv⟩ := hw
    rw [←hr,List.drop_left] at hr'
    refine ⟨r++v, by rw [←hv,←hr,List.append_assoc],?_⟩
    cases r with
    | nil => simp [←hr] at hw6; omega
    | cons => exact hr'
  have hm (y:ℕ) (hy0:0 < y) (hny:y ∉ xs)
      (hs:∃ r, p=decimal (decimal y).sum++r ∧ r.head? ≠ some 0):x ≤ y:=by
    by_contra! hlt
    have hd:=f_strict hlt
    obtain ⟨z,hz,hlead⟩ := hs
    let d:=(decimal y).sum
    have hf:(decimal d).length≤5:=by
      rw [decimal,List.length_reverse]
      exact (Nat.digits_length_le_iff (by decide) d).mpr (hd.trans_lt hb)
    have hf0:(decimal d).length≠0:=(f_token_pos hy0).ne'
    have tw:=test (decimal d).length (List.mem_range.mpr (by omega))
    change p=decimal d++z at hz
    obtain ⟨v,hv⟩ := hw
    rcases List.append_eq_append_iff.mp (hv.trans hz) with ⟨u,he,_⟩ | ⟨u,he,he'⟩
    · have:=congrArg List.length he
      rw [List.length_append] at this
      omega
    have hn:u.head? ≠ some 0:=by
      rw [he'] at hlead
      cases u with
      | nil => simp
      | cons => exact hlead
    have ht':Nat.ofDigits 10 (decimal d).reverse=d:=by
      simp [decimal,Nat.ofDigits_digits]
    rw [he,List.drop_left,List.take_left] at tw
    simp only [hf0,beq_iff_eq,hn,ht',Bool.or_eq_true,decide_eq_true_eq,or_self,if_false] at tw
    rcases tw with (tw|tw)|tw
    · exact hd.not_gt tw
    · exact f_exclude_sound (d:=d) (z:=0) (x:=x)
        (by simp [f_exclude,tw]) hy0 hlt rfl
    · exact f_gap_sound tw (g_prior_lt hc ht hy hy0 hny) (by omega:y ≤ x-1)
        le_rfl le_rfl
  refine ⟨⟨hx,fun hm => hu (ha hm),hp,?_⟩,fun y h => hm y h.1 h.2.1 h.2.2.1⟩
  intro y hy0 hlt he
  by_contra hny
  exact hlt.not_ge (hm y hy0 hny (by rw [he];exact hp))
def g_data:List ℕ:=f_data ++
  [4*10^33-1,75,92,4989,989999999,488,899,3240,3303,8999,100000000,299899999999,
   20000,3*10^222-1,2999,3312,3321,3330,3402,3411,3420,3501,3510,3600,
   4005,4014,4023,4032,4041,4050,4104,4113,4122,4131,4140,4203,
   133,125,118,119,579,1000000000,127,497,134,143,29*10^110-1,84,
   152,4212,4221,4230,4302,4311,4320,4401,4410,4500,5004,140,
   150,203,989,212,161,5013,5022,5031,5040,5103,5112,5121,
   5130,599999]
lemma g_size:g_data.length=395:=by decide +kernel
def g_slice (j:ℕ):Bool :=
    let xs:=g_data.take (j+321)
    g_probe xs (((xs.flatMap decimal).drop
      (xs.flatMap (fun y => decimal (decimal y).sum)).length).take 6)
      g_data[j+321]!
set_option maxHeartbeats 3000000 in
lemma g_checked (i:Fin 74) :
    let xs:=g_data.take (i.val+321)
    g_probe xs (((xs.flatMap decimal).drop
      (xs.flatMap (fun y => decimal (decimal y).sum)).length).take 6)
      g_data[i.val+321]! = true:=by
  have cert:∀ j:ℕ, j<8→∀ k:Fin 10,
      10*j + k.val<74 → g_slice (10*j + k.val)=true:=by
    intro j hj
    interval_cases j <;> decide +kernel
  let k:Fin 10 := ⟨i.val%10,by omega⟩
  have e:10*(i.val/10) + k.val=i.val:=Nat.div_add_mod _ _
  have h:=cert (i.val/10) (by omega) k (by rw [e];exact i.isLt)
  rw [e] at h
  exact h
lemma g_take_step {i:ℕ} (hi:i<395) :
    g_data.take (i+1)=g_data.take i++[g_data[i]!]:=by
  have hl:i < g_data.length:=by rwa [g_size]
  rw [List.take_add_one,List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hl]
  rfl
lemma g_data_eq {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a) (m:ℕ) (hm:321 ≤ m) (hup:m≤395) :
    a m=g_data.take m:=by
  induction m,hm using Nat.le_induction with
  | base =>
    rw [g_source h0 hs _ le_rfl]
    exact (List.take_append_of_le_length f_size.ge).symm
  | succ n hn ih =>
    obtain ⟨p,y,hp,hy,ha⟩ := hs n (by omega)
    have he:=ih (by omega)
    have ht:=g_checked ⟨n-321, by omega⟩
    dsimp only [Fin.val_mk] at ht
    rw [Nat.sub_add_cancel hn,← he,hp,List.drop_left] at ht
    have hx:=g_probe_sound (List.take_prefix 6 p)
      (f_closed h0 hs n (by omega)) (g_ten h0 hs n hn)
      (fun _ h => h) (fun h => h) ht
    rw [ha,hy.unique hx,he,g_take_step hup]
set_option maxHeartbeats 2000000 in
lemma g_positions78 (k:ℕ) (hk:7 ≤ k) (hu:k≤8) :
    ∃ i j:ℕ, 320 ≤ i ∧ i < j ∧ j<395 ∧
      g_data[i]! = 10^k ∧ g_data[j]! = 10^(k+1) ∧
      ((g_data.take j).drop (i+1)).all
        (fun y => decide (0 < y∧(decimal y).count 0 < k))=true ∧
      let B:=(10^k-1)/9
      ((g_data.take j).flatMap decimal).count 1 < B ∧
      j*(B+1)<((B-10^(k-1))/2)^2:=by
  interval_cases k
  · exact ⟨320,331,by decide,by decide,by decide,by decide +kernel,by decide +kernel,
      by decide +kernel,by decide +kernel,by decide⟩
  · exact ⟨331,362,by decide,by decide,by decide,by decide +kernel,by decide +kernel,
      by decide +kernel,by decide +kernel,by decide⟩
lemma g_source395 {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a) (m:ℕ) (hm:m≤395) :
    a m=g_data.take m:=by
  rw [g_read h0 hs m 395 hm,g_data_eq h0 hs 395 (by decide) le_rfl,
    List.take_take,min_eq_left hm]
lemma g_medium {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a)
    (k:ℕ) (hk:7 ≤ k) (hu:k≤8)
    (i j:ℕ) (hi:11 ≤ i) (hij:i < j)
    (mi:a (i+1)=a i++[10^k]) (mj:a (j+1)=a j++[10^(k+1)]) :
    let B:=(10^k-1)/9
    let W:=(a j).flatMap decimal
    (∀ u:List ℕ, W=(a (i+1)).flatMap decimal++u →
      ∀ l r:List ℕ, u ≠ l++List.replicate k 0++r) ∧
    (7 ≤ k → W.count 1 < B ∧ j*(B+1)<((B-10^(k-1))/2)^2):=by
  obtain ⟨p,q,hp,hpq,hq,he,hf,hg,hc⟩ := g_positions78 k hk hu
  have ep:a (p+1)=a p++[10^k]:=by
    rw [g_source395 h0 hs _ (by omega),g_source395 h0 hs p (by omega),
      g_take_step (by omega:p<395),he]
  have eq:a (q+1)=a q++[10^(k+1)]:=by
    rw [g_source395 h0 hs _ hq,g_source395 h0 hs q hq.le,g_take_step hq,hf]
  have hip:=f_unique_position hs hi (by omega) mi ep
  have hjq:=f_unique_position hs (by omega) (by omega) mj eq
  subst i j
  dsimp only
  refine ⟨?_,fun _ => by rw [g_source395 h0 hs q hq.le];exact hc⟩
  intro u heq
  have hspl:a q=a (p+1)++(g_data.take q).drop (p+1):=by
    rw [g_read h0 hs (p+1) q hpq,g_source395 h0 hs q hq.le,List.take_append_drop]
  rw [hspl,List.flatMap_append] at heq
  rw [← List.append_cancel_left heq]
  exact g_flat (by omega) (fun y hy => of_decide_eq_true (List.all_eq_true.mp hg y hy))
lemma g_layer (n s:ℕ) (hs:s≤9) :
    Nat.choose (n+s) s ≤
      ((Finset.range (10^(n+1))).filter (fun x => (decimal x).sum=s)).card:=by
  induction n generalizing s with
  | zero =>
    rw [zero_add,Nat.choose_self]
    apply Finset.card_pos.mpr
    refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num;omega), ?_⟩⟩
    by_cases h:s=0
    · simp [h,decimal]
    · rw [decimal, Nat.digits_of_lt 10 s h (by omega)]
      simp
  | succ n ih =>
    induction s with
    | zero =>
      rw [Nat.choose_zero_right]
      apply Finset.card_pos.mpr
      exact ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.pow_pos (by decide)),
        by simp [decimal]⟩⟩
    | succ s js =>
      let A:=(Finset.range (10^(n+1+1))).filter (fun x => (decimal x).sum=s)
      let B:=(Finset.range (10^(n+1))).filter (fun x => (decimal x).sum=s+1)
      let T:=(Finset.range (10^(n+1+1))).filter (fun x => (decimal x).sum=s+1)
      have hA (x:ℕ) (hx:x ∈ A):x%10≤8:=by
        have h:=(Finset.mem_filter.mp hx).2
        rw [f_ds_div] at h
        omega
      have hsucc:(A.image (fun x => x+1)) ⊆ T:=by
        intro y hy
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
        have ha:=hA x hx
        obtain ⟨hl,h⟩ := Finset.mem_filter.mp hx
        rw [Finset.mem_range,pow_succ] at hl
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [pow_succ];omega),?_⟩
        rw [f_ds_div] at h
        rw [f_ds_div,show (x+1)/10=x/10 by omega]
        omega
      have hzero:(B.image (fun x => x*10)) ⊆ T:=by
        intro y hy
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨hl,h⟩ := Finset.mem_filter.mp hx
        rw [Finset.mem_range] at hl
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [pow_succ];omega),?_⟩
        rw [f_ds_div,show x*10/10=x by omega,show x*10%10=0 by omega]
        omega
      have dis:Disjoint (A.image (fun x => x+1)) (B.image (fun x => x*10)):=by
        apply Finset.disjoint_left.mpr
        intro y hy hz
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨z,_,he⟩ := Finset.mem_image.mp hz
        have:=hA x hx
        omega
      have add:=Finset.card_le_card (Finset.union_subset hsucc hzero)
      rw [Finset.card_union_of_disjoint dis, Finset.card_image_of_injective A
        (by intro x y h; dsimp only at h; omega), Finset.card_image_of_injective B (by intro x y h; dsimp only at h; omega)] at add
      rw [show n.succ+s.succ=(n+1+s).succ by omega,Nat.choose_succ_succ]
      have hh:=ih (s+1) hs
      rw [show n+(s+1)=n+1+s by omega] at hh
      exact (Nat.add_le_add (js (by omega)) hh).trans add
lemma g_nine_fresh {xs:List ℕ} (hl:xs.length<24310) :
    ∃ y:ℕ, 0 < y ∧ y ∉ xs∧(decimal y).sum=9 ∧ y<10^9:=by
  have h:=g_layer 8 9 le_rfl
  have c:Nat.choose (8+9) 9=24310:=by decide +kernel
  rw [c] at h
  let S:=(Finset.range (10^9)).filter (fun x => (decimal x).sum=9)
  by_contra! hn
  have hi:S ⊆ xs.toFinset:=by
    intro x hx
    obtain ⟨hw,he⟩ := Finset.mem_filter.mp hx
    have hp:0 < x:=by
      by_contra! ha
      simp [show x=0 by omega,decimal] at he
    rw [List.mem_toFinset]
    by_contra hu
    exact (Nat.not_le.mpr (Finset.mem_range.mp hw)) (hn x hp hu he)
  exact hl.not_ge (h.trans ((Finset.card_le_card hi).trans xs.toFinset_card_le))
lemma g_nine_step {xs p:List ℕ} {x:ℕ}
    (h:IsLeast {y:ℕ | 0 < y ∧ y ∉ xs ∧
        (∃ r, p=decimal (decimal y).sum++r ∧ r.head? ≠ some 0) ∧
        ∀ z:ℕ, 0 < z → z < y→(decimal z).sum=(decimal y).sum → z ∈ xs} x)
    (hl:xs.length<24310)
    (hp:∃ r, p=9 :: r ∧ r.head? ≠ some 0) :
    (decimal x).sum=9 ∧ x<10^9∧(decimal x).count 0<9 ∧
      (decimal x).count 1≤30:=by
  obtain ⟨r,hr,hr'⟩ := hp
  obtain ⟨y,hy,hn,hd,hb⟩ := g_nine_fresh hl
  have hx:x<10^9:=(greedy_le h hy hn
    ⟨r,by rw [hd,show decimal 9=[9] by decide];exact hr,hr'⟩).trans_lt hb
  have hs:(decimal x).sum≤81:=by
    simpa using (f_threshold 0 9 x (by decide) (by simpa using hx)).1
  have hpos:=ds_pos h.1.1
  have hsum:(decimal x).sum=9:=by
    obtain ⟨z,hz,_⟩ := h.1.2.2.1
    let d:=(decimal x).sum
    change 0 < d at hpos
    change d≤81 at hs
    change p=decimal d++z at hz
    rw [hr] at hz
    by_cases ht:d<10
    · rw [decimal,Nat.digits_of_lt 10 d hpos.ne' ht] at hz
      exact (List.cons.inj hz).1.symm
    · rw [decimal,Nat.digits_def' (by decide:1<10) hpos,
        Nat.digits_of_lt 10 (d/10) (by omega) (by omega)] at hz
      have he:9=d/10:=(List.cons.inj hz).1
      omega
  have len:=decimal_len hx
  have nz:=head_clean x
  refine ⟨hsum,hx,?_,List.count_le_length.trans (by omega)⟩
  cases he:decimal x with
  | nil => simp
  | cons d t =>
    rw [he,List.length_cons] at len
    rw [he] at nz
    have hd:d≠0:=by simpa using nz
    simp [hd]
    have hc:t.count 0 ≤ t.length:=List.count_le_length
    omega
def g_safe (x:ℕ):Bool :=
  decide (0 < x∧(decimal x).sum<10^5∧(decimal x).count 1≤30 ∧
    ((decimal x).count 0<9∨(decimal x).sum=1))
def g_tape (xs p:List ℕ):Prop :=
  xs.flatMap (fun y => decimal (decimal y).sum)++p <+: xs.flatMap decimal
lemma g_peek {xs p w:List ℕ} (h:g_tape xs w)
    (hp:xs.flatMap decimal=xs.flatMap (fun y => decimal (decimal y).sum)++p) :
    w <+: p:=by
  apply strip_pre (p:=xs.flatMap (fun y => decimal (decimal y).sum))
  rw [←hp]
  exact h
lemma g_eat {xs w:List ℕ} {x:ℕ}
    (h:g_tape xs (decimal (decimal x).sum++w)) :
    g_tape (xs++[x]) w:=by
  unfold g_tape
  simp only [List.flatMap_append,List.flatMap_singleton,List.append_assoc]
  exact List.IsPrefix.trans h (List.prefix_append _ _)
lemma g_one (x:ℕ) (h:(decimal x).sum=1):∃ r:ℕ, x=10^r:=by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rw [f_ds_div] at h
    by_cases hu:x/10=0
    · rw [hu,show (decimal 0).sum=0 by decide] at h
      exact ⟨0,by rw [pow_zero];omega⟩
    have h':=ds_pos (Nat.pos_of_ne_zero hu)
    obtain ⟨r,hr⟩ := ih (x/10) (by omega) (by omega)
    exact ⟨r+1, by rw [pow_succ,←hr];omega⟩
lemma g_ones (xs:List ℕ) (h:∀ y ∈ xs, (decimal y).count 1≤30) :
    (xs.flatMap decimal).count 1≤30 * xs.length:=by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hu:=h x (by simp)
    have ht:=ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [List.flatMap_cons,List.count_append,List.length_cons]
    omega
lemma g_mark_sum (k:ℕ):(decimal (10^k)).sum=1:=by simp [word_ten]
def r_val (p:ℕ × ℕ):ℕ:=(p.1+1)*10^p.2-1
lemma r_succ (a r:ℕ):r_val (a,r)+1=(a+1)*10^r:=by
  unfold r_val
  exact Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by decide)))
lemma r_digits (a r:ℕ) :
    decimal (r_val (a,r))=decimal a++List.replicate r 9:=by
  induction r with
  | zero => simp [r_val]
  | succ r ih =>
    have he:=r_succ a (r+1)
    rw [pow_succ,←mul_assoc,←r_succ] at he
    rw [decimal,Nat.digits_def' (by decide) (by omega:0 < r_val (a,r+1)),
      show r_val (a,r+1) / 10=r_val (a,r) by omega,
      show r_val (a,r+1) % 10=9 by omega,List.reverse_cons]
    change decimal (r_val (a,r))++[9]=_
    rw [ih,List.append_assoc,List.replicate_succ']
lemma r_sum (a r:ℕ):(decimal (r_val (a,r))).sum=(decimal a).sum+9*r:=by
  simp [r_digits,Nat.mul_comm]
lemma r_lower (s y:ℕ) (hy:(decimal y).sum=s) :
    r_val (s%9,s/9) ≤ y:=by
  by_contra! hl
  have hq:=r_succ (s%9) (s/9)
  have hh:=f_threshold (s%9) (s/9) y (by omega) (by omega)
  have:=hh.2 (by omega)
  omega
lemma r_first_sum (s:ℕ):(decimal (r_val (s%9,s/9))).sum=s:=by
  rw [r_sum]
  by_cases h:s%9=0
  · rw [h,show (decimal 0).sum=0 by decide]
    omega
  · rw [decimal,Nat.digits_of_lt 10 (s%9) h (by omega),List.sum_reverse,List.sum_singleton]
    omega
lemma r_chunk_bounds (q r y:ℕ) (hl:q*10^r ≤ y) (hu:y<(q+1)*10^r) :
    (decimal q).sum≤(decimal y).sum ∧
    ((decimal q).sum=(decimal y).sum → y=q*10^r) ∧
    (decimal y).sum≤(decimal q).sum+9*r ∧
    ((decimal y).sum=(decimal q).sum+9*r → y+1=(q+1)*10^r):=by
  induction r generalizing y with
  | zero =>
    rw [pow_zero,mul_one] at hl hu
    simp [show y=q by omega]
  | succ r ih =>
    rw [pow_succ,←mul_assoc] at hl hu
    rw [pow_succ,←mul_assoc,←mul_assoc,f_ds_div y]
    have:=ih (y/10) (by omega) (by omega)
    omega
lemma r_shift (a r:ℕ):(decimal (a*10^r)).sum=(decimal a).sum:=by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,←mul_assoc,f_ds_div,show (a*10^r*10)/10=a*10^r by omega,
      show (a*10^r*10)%10=0 by omega,ih,add_zero]
lemma r_add (a r d:ℕ) (hr:0 < r) (hd:d<10) :
    (decimal (a*10^r+d)).sum=(decimal a).sum + d:=by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [pow_succ,←mul_assoc,f_ds_div,
    show (a*10^r*10+d)/10=a*10^r by omega,
    show (a*10^r*10+d)%10=d by omega,r_shift]
lemma r_last (a d:ℕ) (hd:d<10) :
    (decimal (a*10+d)).sum=(decimal a).sum + d :=
  r_add a 1 d (by decide) hd
lemma r_carry (u v t d:ℕ) (hu:u%10≠0) (hd:0< d) (hle:d<10) :
    let a:=u*10^v-1
    let x:=(a*10+d)*10^t
    let z:=r_val (u*10^(t+1)+(d-1),v)
    x < z∧(decimal z).sum=(decimal x).sum ∧
      ∀ y:ℕ, x < y → y < z→(decimal y).sum≠(decimal x).sum:=by
  intro a x z
  have hu':0 < u:=by omega
  have hmul:0 < u*10^v:=Nat.mul_pos hu' (Nat.pow_pos (by decide))
  have hs:(decimal u).sum=(decimal (u-1)).sum+1:=by
    rw [f_ds_div,f_ds_div (u-1),show (u-1)/10=u/10 by omega]
    omega
  have ha:(decimal a).sum=(decimal (u-1)).sum+9*v:=by
    rw [←r_sum,show r_val (u-1,v)=a by simp [r_val,a, Nat.sub_add_cancel hu']]
  have hx:(decimal x).sum=(decimal a).sum + d:=by
    rw [show x=_ from rfl,r_shift,r_last _ _ hle]
  have hz:(decimal z).sum=(decimal x).sum:=by
    unfold z
    rw [r_sum,r_add _ _ _ (by omega) (by omega)]
    omega
  let b:=u*10^(t+1)
  have he:(a*10+10)*10^t=b*10^v:=by
    rw [show a*10+10=u*10^v*10 by unfold a;omega]
    unfold b
    rw [pow_succ]
    ring
  have hx':x < b*10^v:=by
    rw [←he]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by decide))
  have hz':z+1=(b+d)*10^v:=by
    unfold z
    rw [r_succ,show u*10^(t+1)+(d-1)+1=b+d by unfold b;omega]
  have hz'':b*10^v ≤ z:=by
    have ht:=Nat.mul_lt_mul_of_pos_right (show b< b+d by omega) (Nat.pow_pos (by decide:0<10) (n:=v))
    omega
  refine ⟨hx'.trans_le hz'',hz,?_⟩
  intro y hy hy' hy''
  by_cases hcut:y < b*10^v
  · rw [←he] at hcut
    let q:=y/10^t
    have hp:0<10^t:=Nat.pow_pos (by decide)
    have hq:a*10+d ≤ q:=(Nat.le_div_iff_mul_le hp).mpr hy.le
    have huq:q < a*10+10:=(Nat.div_lt_iff_lt_mul hp).mpr hcut
    have h1:q*10^t ≤ y:=Nat.div_mul_le_self _ _
    have h2:y<(q+1)*10^t:=(Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
    obtain ⟨hlo,heq,_⟩ := r_chunk_bounds _ _ _ h1 h2
    have hq':(decimal q).sum=(decimal a).sum+(q-a*10):=by
      have hw:=r_last a (q-a*10) (by omega)
      rwa [show a*10+(q-a*10)=q by omega] at hw
    have hyq:=heq (by omega)
    rw [show q=a*10+d by omega] at hyq
    exact hy.ne hyq.symm
  · let q:=y/10^v
    have hp:0<10^v:=Nat.pow_pos (by decide)
    have hq:b ≤ q:=(Nat.le_div_iff_mul_le hp).mpr (by omega)
    have huq:q < b+d:=(Nat.div_lt_iff_lt_mul hp).mpr (by omega)
    have h1:q*10^v ≤ y:=Nat.div_mul_le_self _ _
    have h2:y<(q+1)*10^v:=(Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
    obtain ⟨_,_,hup,heq⟩ := r_chunk_bounds _ _ _ h1 h2
    have hq':(decimal q).sum=(decimal u).sum+(q-b):=by
      have hw:=r_add u (t+1) (q-b) (by omega) (by omega)
      rwa [show u*10^(t+1)+(q-b)=q by unfold b at *;omega] at hw
    have hyq:=heq (by omega)
    rw [show q+1=b+d by omega] at hyq
    omega
def r_strip:ℕ → ℕ → ℕ × ℕ
  | 0, x => (x,0)
  | n+1, x =>
    if x%10=0 then
      let t:=r_strip n (x/10)
      (t.1,t.2+1)
    else (x,0)
lemma r_strip_eq (n x:ℕ) (hx:0 < x) (h:x ≤ n) :
    (r_strip n x).1 % 10≠0∧(r_strip n x).1*10^(r_strip n x).2=x:=by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    rw [r_strip]
    by_cases hm:x%10=0
    · rw [if_pos hm]
      obtain ⟨hw,he⟩ := ih (x/10) (by omega) (by omega)
      exact ⟨hw,by dsimp only;rw [pow_succ,←mul_assoc,he];omega⟩
    · simp [hm]
def r_next (p:ℕ × ℕ):ℕ × ℕ :=
  if p.2=0 then
    let a:=r_strip p.1 p.1
    let z:=a.1/10+1
    let b:=r_strip z z
    (b.1*10^(a.2+1)+(a.1%10-1), b.2)
  else ((p.1+1)*10+8, p.2-1)
lemma r_next_good (p:ℕ × ℕ) (hx:0 < r_val p) (hc:p.1%10≠9) :
    r_val p < r_val (r_next p)∧(decimal (r_val (r_next p))).sum =
      (decimal (r_val p)).sum∧(r_next p).1%10≠9 ∧
      ∀ y, r_val p < y → y < r_val (r_next p) →
        (decimal y).sum≠(decimal (r_val p)).sum:=by
  rcases p with ⟨a,_|r⟩
  · have ht:r_val (a,0)=a:=by simp [r_val]
    rw [ht] at hx ⊢
    let b:=r_strip a a
    let c:=b.1/10+1
    let q:=r_strip c c
    obtain ⟨h₁,h₂⟩ : b.1%10≠0 ∧ b.1*10^b.2=a:=r_strip_eq _ _ hx le_rfl
    obtain ⟨h₃,h₄⟩ : q.1%10≠0 ∧ q.1*10^q.2=c:=r_strip_eq _ _ (Nat.succ_pos _) le_rfl
    have hp:=r_carry q.1 q.2 b.2 (b.1%10) h₃ (by omega) (by omega)
    dsimp only at hp
    have he:(q.1*10^q.2-1)*10+b.1%10=b.1:=by rw [h₄];unfold c;omega
    rw [he,h₂] at hp
    have hm:(q.1*10^(b.2+1)+(b.1%10-1))%10≠9:=by
      rw [pow_succ,←mul_assoc]
      omega
    exact ⟨hp.1,hp.2.1,hm,hp.2.2⟩
  · change a%10≠9 at hc
    have hp:=r_carry (a+1) r 0 9 (by omega) (by decide) (by decide)
    dsimp only at hp
    have he:((a+1)*10^r-1)*10+9=r_val (a,r+1):=by
      have h:=r_succ a (r+1)
      have h':=r_succ a r
      rw [pow_succ,←mul_assoc] at h
      omega
    rw [he,pow_zero,mul_one] at hp
    have hm:((a+1)*10+8)%10≠9:=by omega
    exact ⟨hp.1,hp.2.1,hm,hp.2.2⟩
def r_head (xs:List ℕ) (s:ℕ) (p:ℕ × ℕ):Prop :=
  p.1%10≠9∧(decimal (r_val p)).sum=s∧0 < r_val p ∧
    r_val p ∉ xs∧∀ y:ℕ, 0 < y → y < r_val p→(decimal y).sum=s → y ∈ xs
lemma r_head_min {xs:List ℕ} {s y:ℕ} {p:ℕ × ℕ}
    (h:r_head xs s p) (hy:0< y) (hu:y ∉ xs) (hd:(decimal y).sum=s) :
    r_val p ≤ y:=by
  by_contra! hlt
  exact hu (h.2.2.2.2 y hy hlt hd)
lemma r_head_first {xs:List ℕ} {s:ℕ} (hs:0< s)
    (h:∀ y ∈ xs, (decimal y).sum ≠ s):r_head xs s (s%9,s/9):=by
  have h0:=r_first_sum s
  refine ⟨show s%9%10≠9 by omega,h0,?_,fun hx => h _ hx h0,?_⟩
  · by_contra! hq
    rw [Nat.eq_zero_of_le_zero hq,show (decimal 0).sum=0 by decide] at h0
    omega
  · intro y _ hlt he
    exact (hlt.not_ge (r_lower s y he)).elim
lemma r_head_next {xs:List ℕ} {p:ℕ × ℕ} {s:ℕ}
    (h:r_head xs s p)
    (hc:∀ z ∈ xs, z≠109→∀ y:ℕ, 0 < y → y < z →
      (decimal y).sum=(decimal z).sum → y ∈ xs)
    (ht:∀ y:ℕ, 0 < y → y≤109→(decimal y).sum=10 → y ∈ xs) :
    r_head (xs++[r_val p]) s (r_next p):=by
  obtain ⟨hp,hd,hp0,hnot,hall⟩ := h
  obtain ⟨hlt,he,hc',hgap⟩ := r_next_good p hp0 hp
  refine ⟨hc',he.trans hd,hp0.trans hlt,?_,?_⟩
  · intro hn
    rw [List.mem_append,List.mem_singleton] at hn
    rcases hn with hn | hn
    · apply hnot
      by_cases hw:r_val (r_next p)=109
      · rw [hw] at he
        exact ht _ hp0 (by omega) (he.symm.trans (by decide))
      · exact hc _ hn hw _ hp0 hlt he.symm
    · exact hlt.ne hn.symm
  · intro y hy hl he'
    rw [List.mem_append,List.mem_singleton]
    rcases lt_trichotomy y (r_val p) with h|h|h
    · exact Or.inl (hall y hy h he')
    · exact Or.inr h
    · exact (hgap y h hl (he'.trans hd.symm)).elim
def r_seed:List (ℕ × ℕ × ℕ) :=
  [(1,1000000000,0),(2,20000,0),(3,3000,0),(4,400,0),(5,212,0),(6,150,0),
   (7,133,0),(8,161,0),(9,5130,0),(10,127,0),(11,11,1),(12,84,0),
   (13,58,0),(14,77,0),(15,96,0),(16,88,0),(17,8,1),(19,28,1),
   (20,497,0),(21,57,1),(22,598,0),(23,68,1),(24,798,0),(25,88,1),
   (26,98,1),(29,2,3),(30,498,1),(31,4,3),(33,6,3),(34,7,3),
   (35,8,3),(40,4,4),(50,5,5),(70,7,7),(80,98,7),(90,0,10),
   (100,2998,8),(200,2,22),(300,3,33),(1000,28,110),(2000,2,222),(10000,1,1111)]
def r_table:List (ℕ × ℕ × ℕ) :=
  r_seed.map fun p => (p.1,r_next p.2)
def r_get (D:List (ℕ × ℕ × ℕ)) (s:ℕ):ℕ × ℕ :=
  ((D.find? fun v => v.1 == s).map Prod.snd).getD (s%9,s/9)
def r_write (D:List (ℕ × ℕ × ℕ)) (s:ℕ):List (ℕ × ℕ × ℕ) :=
  (s,r_next (r_get D s)) :: D.eraseP (fun e => e.1 == s)
lemma r_get_same (D:List (ℕ × ℕ × ℕ)) (s:ℕ) :
    r_get (r_write D s) s=r_next (r_get D s):=by
  simp [r_write,r_get]
lemma r_get_other (D:List (ℕ × ℕ × ℕ)) {s d:ℕ} (h:d ≠ s) :
    r_get (r_write D s) d=r_get D d:=by
  have he:((D.eraseP (fun e => e.1 == s)).find? (fun v => v.1 == d)) =
      D.find? (fun v => v.1 == d):=by
    induction D with
    | nil => rfl
    | cons e es ih =>
      by_cases hs:e.1=s
      · simp [hs,h.symm]
      · simp [hs,List.find?,ih]
  simp [r_write,r_get,h.symm,he]
lemma r_seed_checked :
    (r_seed.all fun e => decide (0 < r_val e.2 ∧ r_val e.2≠109 ∧
      e.2.1 % 10≠9∧(decimal (r_val e.2)).sum=e.1 ∧ r_val e.2 ∈ g_data))=true ∧
    (g_data.all fun x =>
      match r_seed.find? (fun e => e.1 == (decimal x).sum) with
      | none => false
      | some e => decide (x ≤ r_val e.2))=true:=by decide +kernel
lemma r_seed_head (hc:∀ z ∈ g_data, z≠109→∀ y:ℕ, 0 < y → y < z →
       (decimal y).sum=(decimal z).sum → y ∈ g_data) (s:ℕ) (hs:0< s) :
    r_head g_data s (r_get r_table s):=by
  have hm:=List.all_eq_true.mp r_seed_checked.2
  have eq:r_get r_table s =
      match r_seed.find? (fun e => e.1 == s) with
      | some e => r_next e.2
      | none => (s%9,s/9):=by
    unfold r_get r_table
    rw [List.find?_map]
    change (Option.map Prod.snd (Option.map _ (r_seed.find? (fun e => e.1 == s)))).getD _=_
    cases r_seed.find? (fun e => e.1 == s) <;> rfl
  rw [eq]
  cases he:r_seed.find? (fun e => e.1 == s) with
  | none =>
    apply r_head_first hs
    intro y hy hd
    have h:=hm _ hy
    rw [hd,he] at h
    exact Bool.false_ne_true h
  | some e =>
    have he':=List.find?_some he
    rw [beq_iff_eq] at he'
    have h:=of_decide_eq_true (List.all_eq_true.mp r_seed_checked.1 e
      (List.mem_of_find?_eq_some he))
    obtain ⟨h0,h109,h9,hd,hin⟩ := h
    rw [he'] at hd
    have high (x:ℕ) (hx:x ∈ g_data) (hsum:(decimal x).sum=s) :
        x ≤ r_val e.2:=by
      have h:=hm _ hx
      rw [hsum,he] at h
      exact of_decide_eq_true h
    obtain ⟨hlt,heq,hc',hg⟩ := r_next_good _ h0 h9
    refine ⟨hc',heq.trans hd,h0.trans hlt,fun hy => hlt.not_ge (high _ hy (heq.trans hd)),?_⟩
    intro y hy hu hs'
    rcases lt_trichotomy y (r_val e.2) with h|h|h
    · exact hc _ hin h109 _ hy h (hs'.trans hd.symm)
    · rw [h]
      exact hin
    · exact (hg _ h hu (hs'.trans hd.symm)).elim
def r_limit (D:List (ℕ × ℕ × ℕ)) (m d:ℕ):ℕ :=
  if m≠0∧(d=9 ∨ d=99) then
    if m=2 then (if d=9 then 10^11 else 189999999999) else 0
  else r_val (r_get D d)
def r_short (D:List (ℕ × ℕ × ℕ)) (m s x w:ℕ) (u:List ℕ):Bool :=
  decide (u.length=4) && decide (9*w<1000) &&
    [1,2,3].all fun i =>
      if (u.drop i).head? == some 0 then true else
      let d:=Nat.ofDigits 10 (u.take i).reverse
      d == s || decide (9*w < d) || decide (x ≤ r_limit D m d)
def r_test (D:List (ℕ × ℕ × ℕ)) (m s:ℕ) (tail:List ℕ):Bool :=
  decide (0 < s) && s != 99 && tail.head? != none && tail.head? != some 0 &&
  if m≠0 ∧ s=9 then
    m == 1 || (m == 2 && r_short D m s 130000000000 12 (([9]++tail).take 4))
  else
    let p:=r_get D s
    let u:=decimal p.1
    let w:=u.length + p.2
    decide (u.count 1≤30∧(u.count 0<21 ∨ s=1)) &&
    if s<1000 then
      r_short D m s (r_val p) w ((decimal s++tail).take 4)
    else
      decide ((decimal s).tail=List.replicate ((decimal s).length-1) 0) &&
        decide (9*w<10^(decimal s).length)
def r_update (m:ℕ) (D:List (ℕ × ℕ × ℕ)) (s:ℕ):List (ℕ × ℕ × ℕ) :=
  if m≠0 ∧ s=9 then D else r_write D s
def r_verify (m:ℕ) (q:List ℕ) :
    List ℕ → List (ℕ × ℕ × ℕ) → Bool
  | [], _ => true
  | s :: ss, D =>
    r_test D m s (ss.flatMap decimal++q) &&
      r_verify m q ss (r_update m D s)
def r_out:List ℕ → List (ℕ × ℕ × ℕ) → List (ℕ × ℕ)
  | [], _ => []
  | s :: ss, D => r_get D s :: r_out ss (r_write D s)
lemma r_layer_upper (n s:ℕ) (hs:s≤9) :
    ((Finset.range (10^(n+1))).filter (fun x => (decimal x).sum=s)).card ≤
      Nat.choose (n+s) s:=by
  induction n generalizing s with
  | zero =>
    rw [zero_add s,Nat.choose_self]
    apply le_trans _ (Finset.card_singleton s).le
    apply Finset.card_le_card
    intro y hy
    obtain ⟨hl,he⟩ := Finset.mem_filter.mp hy
    rw [Finset.mem_range,zero_add,pow_one] at hl
    rw [f_ds_div,show y/10=0 by omega,show y%10=y by omega,
      show (decimal 0).sum=0 by decide] at he
    exact Finset.mem_singleton.mpr (by omega)
  | succ n ih =>
    induction s with
    | zero =>
      rw [Nat.choose_zero_right]
      apply le_trans _ (Finset.card_singleton (0:ℕ)).le
      apply Finset.card_le_card
      intro y hy
      have he:=(Finset.mem_filter.mp hy).2
      apply Finset.mem_singleton.mpr
      by_contra h
      exact (ds_pos (Nat.pos_of_ne_zero h)).ne' he
    | succ s js =>
      let A:=(Finset.range (10^(n+1+1))).filter (fun x => (decimal x).sum=s)
      let B:=(Finset.range (10^(n+1))).filter (fun x => (decimal x).sum=s+1)
      let T:=(Finset.range (10^(n+1+1))).filter (fun x => (decimal x).sum=s+1)
      have hsub:T ⊆ (A.image (fun x => x+1)) ∪ (B.image (fun x => x*10)):=by
        intro y hy
        obtain ⟨hl,he⟩ := Finset.mem_filter.mp hy
        rw [Finset.mem_range,pow_succ] at hl
        rw [f_ds_div] at he
        apply Finset.mem_union.mpr
        by_cases hz:y%10=0
        · right
          exact Finset.mem_image.mpr ⟨y/10, Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega),by omega⟩,by omega⟩
        · left
          refine Finset.mem_image.mpr ⟨y-1, Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by rw [pow_succ];omega),?_⟩,by omega⟩
          rw [f_ds_div,show (y-1)/10=y/10 by omega]
          omega
      rw [show n.succ+s.succ=(n+1+s).succ by omega,Nat.choose_succ_succ]
      have hh:=ih (s+1) hs
      rw [show n+(s+1)=n+1+s by omega] at hh
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add (Finset.card_image_le.trans (js (by omega))) (Finset.card_image_le.trans hh)))
lemma r_cat_sum (a n y:ℕ) (hy:y<10^n) :
    (decimal (a*10^n+y)).sum=(decimal a).sum+(decimal y).sum:=by
  induction n generalizing y with
  | zero =>
    rw [pow_zero] at hy
    simp [show y=0 by omega,decimal]
  | succ n ih =>
    rw [pow_succ] at hy ⊢
    rw [←mul_assoc,f_ds_div,f_ds_div y,
      show (a*10^n*10+y)/10=a*10^n+y/10 by omega,
      show (a*10^n*10+y)%10=y%10 by omega,ih _ (by omega),Nat.add_assoc]
def r_pool (n:ℕ):=((Finset.range n).filter (fun x => (decimal x).sum=9))
lemma r_add_pool (q s:ℕ) (h:(decimal q).sum+s=9) :
    (r_pool (q*10^10)).card + Nat.choose (9+s) s≤(r_pool ((q+1)*10^10)).card:=by
  let B:=(Finset.range (10^10)).filter (fun x => (decimal x).sum=s)
  let U:=r_pool (q*10^10)
  let W:=B.image (fun x => q*10^10+x)
  have hsub:U ∪ W ⊆ r_pool ((q+1)*10^10):=by
    intro y hy
    rcases Finset.mem_union.mp hy with hu|hw
    · obtain ⟨hl,he⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        ((Finset.mem_range.mp hl).trans (by rw [add_mul,one_mul];omega)),he⟩
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hl,he⟩ := Finset.mem_filter.mp hx
    rw [Finset.mem_range] at hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [add_mul,one_mul];omega),
      by rw [r_cat_sum _ _ _ hl,he,h]⟩
  have hd:Disjoint U W:=by
    apply Finset.disjoint_left.mpr
    intro y hy hz
    have:=Finset.mem_range.mp (Finset.mem_filter.mp hy).1
    obtain ⟨x,_,hx⟩ := Finset.mem_image.mp hz
    omega
  have hw:=Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd] at hw
  have hb:W.card=B.card:=Finset.card_image_of_injective _ (by
    intro a b e
    exact Nat.add_left_cancel e)
  rw [hb] at hw
  exact (Nat.add_le_add_left (g_layer 9 s (by omega)) _).trans hw
lemma r_pool_high:1300000≤(r_pool (10^16)).card:=by
  have h:=g_layer 15 9 le_rfl
  rw [show Nat.choose (15+9) 9=1307504 by decide +kernel] at h
  exact le_trans (by decide:1300000≤1307504) h
lemma r_fresh {xs:List ℕ} {n:ℕ} (h:xs.length<(r_pool n).card) :
    ∃ y:ℕ, 0 < y ∧ y ∉ xs∧(decimal y).sum=9 ∧ y < n:=by
  by_contra! he
  have hi:r_pool n ⊆ xs.toFinset:=by
    intro x hx
    obtain ⟨hw,hd⟩ := Finset.mem_filter.mp hx
    have hp:0 < x:=by
      by_contra! ha
      simp [show x=0 by omega,decimal] at hd
    rw [List.mem_toFinset]
    by_contra hu
    exact (Nat.not_le.mpr (Finset.mem_range.mp hw)) (he x hp hu hd)
  exact h.not_ge ((Finset.card_le_card hi).trans xs.toFinset_card_le)
lemma r_ladder {a b c d:ℕ} (h0:92378 ≤ a) (h1:a+24310 ≤ b)
    (h2:b+11440 ≤ c) (h3:c+5005 ≤ d):130000 ≤ d:=by omega
lemma r_pool_low:130000≤(r_pool 130000000000).card:=by
  have h₀:=g_layer 10 9 le_rfl
  rw [show Nat.choose (10+9) 9=92378 by decide +kernel,
      show (10:ℕ)^(10+1)=100000000000 by decide] at h₀
  have h₁:=r_add_pool 10 8 (by decide)
  have h₂:=r_add_pool 11 7 (by decide)
  have h₃:=r_add_pool 12 6 (by decide)
  rw [show Nat.choose (9+8) 8=24310 by decide +kernel,
      show (10:ℕ)*10^10=100000000000 by decide,
      show (10+1:ℕ)*10^10=110000000000 by decide] at h₁
  rw [show Nat.choose (9+7) 7=11440 by decide +kernel,
      show (11:ℕ)*10^10=110000000000 by decide,
      show (11+1:ℕ)*10^10=120000000000 by decide] at h₂
  rw [show Nat.choose (9+6) 6=5005 by decide +kernel,
      show (12:ℕ)*10^10=120000000000 by decide,
      show (12+1:ℕ)*10^10=130000000000 by decide] at h₃
  exact r_ladder (a:=(r_pool 100000000000).card)
    (b:=(r_pool 110000000000).card) (c:=(r_pool 120000000000).card) h₀ h₁ h₂ h₃
lemma g_right {u v p:List ℕ} (h:u++v <+: p)
    (hv:v.head? ≠ none) (hz:v.head? ≠ some 0) :
    ∃ r, p=u++r ∧ r.head? ≠ some 0:=by
  obtain ⟨w,hw⟩ := h
  refine ⟨v++w,by rw [←hw,List.append_assoc],?_⟩
  cases v with
  | nil => exact (hv rfl).elim
  | cons => exact hz
def r_book (m:ℕ) (xs:List ℕ) (D:List (ℕ × ℕ × ℕ)):Prop :=
  ∀ s:ℕ, 0 < s→(m=0∨(s≠9 ∧ s≠99)) → r_head xs s (r_get D s)
def r_clean (xs:List ℕ):Prop :=
  ∀ x ∈ xs, (decimal x).count 1≤30∧((decimal x).count 0<21∨(decimal x).sum=1)
def r_full (xs:List ℕ):Prop :=
  ∀ y:ℕ, 0 < y → y<10^11→((decimal y).sum=9∨(decimal y).sum=99) → y ∈ xs
lemma r_full_other {y:ℕ} (h:(decimal y).sum=99) (hy:y<189999999999) :
    y<10^11:=by
  have hg:f_gap 15 (10^11) (189999999999-1) 99 99=true:=by decide +kernel
  by_contra! he
  exact f_gap_sound hg he (by omega) h.ge h.le
lemma r_limit_bound {m y:ℕ} {xs:List ℕ} {D:List (ℕ × ℕ × ℕ)}
    (hd:r_book m xs D) (hf:m=2 → r_full xs)
    (hy:0< y) (hu:y ∉ xs) :
    r_limit D m (decimal y).sum ≤ y:=by
  rw [r_limit]
  split
  · rename_i h
    split
    · rename_i he
      split
      · rename_i he'
        by_contra! hl
        exact hu (hf he y hy hl (Or.inl he'))
      · rename_i he'
        by_contra! hl
        have hh:=h.2.resolve_left he'
        exact hu (hf he y hy (r_full_other hh hl) (Or.inr hh))
    · exact Nat.zero_le _
  · rename_i h
    exact r_head_min (hd _ (ds_pos hy) (by tauto)) hy hu rfl
lemma r_short_bound {m s x w y:ℕ} {u p:List ℕ} {D:List (ℕ × ℕ × ℕ)}
    (ht:r_short D m s x w u=true) (hu:u <+: p)
    (hd:(decimal y).sum≤9*w) (hy:0< y) (hne:(decimal y).sum ≠ s)
    (hp:∃ r, p=decimal (decimal y).sum++r ∧ r.head? ≠ some 0) :
    x ≤ r_limit D m (decimal y).sum:=by
  simp only [r_short,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ht
  obtain ⟨⟨hl,hk⟩,ht⟩ := ht
  let d:=(decimal y).sum
  have hh:=decimal_len (show d<10^3 by unfold d;omega)
  have hh':(decimal d).length≠0:=(f_token_pos hy).ne'
  have hc:=ht (decimal d).length (by simp only [List.mem_cons,List.not_mem_nil];omega)
  obtain ⟨r,hr,hz⟩ := hp
  change p=decimal d++r at hr
  obtain ⟨v,hv⟩ := hu
  rcases List.append_eq_append_iff.mp (hv.trans hr) with ⟨z,he,_⟩|⟨z,he,he'⟩
  · have:=congrArg List.length he
    rw [List.length_append] at this
    omega
  have hn:z.head? ≠ some 0:=by
    rw [he'] at hz
    cases z with
    | nil => simp
    | cons => exact hz
  have hw:Nat.ofDigits 10 (decimal d).reverse=d:=by simp [decimal,Nat.ofDigits_digits]
  rw [he,List.drop_left,List.take_left] at hc
  change d ≠ s at hne
  simp only [beq_iff_eq,hn,hw,Bool.or_eq_true,decide_eq_true_eq,if_false,hne,false_or] at hc
  exact hc.resolve_left (Nat.not_lt.mpr hd)
lemma r_decimal_inj {s t:ℕ} (e:decimal s=decimal t):s=t:=by
  simpa [decimal,Nat.ofDigits_digits] using congrArg (fun l => (Nat.ofDigits 10 l.reverse:ℕ)) e
lemma r_big_token {s d:ℕ} {p:List ℕ}
    (hs:0< s) (hd:0< d)
    (hz:(decimal s).tail=List.replicate ((decimal s).length-1) 0)
    (hb:d<10^(decimal s).length) (hp:decimal s <+: p)
    (hu:∃ r, p=decimal d++r ∧ r.head? ≠ some 0):d=s:=by
  obtain ⟨v,hv⟩ := hp
  obtain ⟨r,hr,hw⟩ := hu
  have hle:=decimal_len hb
  apply r_decimal_inj
  have hsub:decimal s <+: decimal d:=by
    cases he:decimal s with
    | nil => exact (digit_nonempty hs he).elim
    | cons a t =>
      rw [he,List.tail_cons] at hz
      rw [he,hz] at hv
      rw [hz]
      exact entire_chunk (hr.symm.trans hv.symm) (digit_nonempty hd) hw
  exact (hsub.eq_of_length (le_antisymm hsub.length_le hle)).symm
lemma r_bound_sum {x w:ℕ} (h:x<10^w):(decimal x).sum≤9*w:=by
  simpa using (f_threshold 0 w x (by decide) (by simpa using h)).1
lemma r_clean_add {xs:List ℕ} {x:ℕ} (h:r_clean xs)
    (h₁:(decimal x).count 1≤30) (h₀:(decimal x).count 0<21∨(decimal x).sum=1) :
    r_clean (xs++[x]):=by
  intro y hy
  rw [List.mem_append,List.mem_singleton] at hy
  rcases hy with hy|rfl
  · exact h _ hy
  · exact ⟨h₁,h₀⟩
lemma r_clean_short {xs:List ℕ} {x:ℕ} (h:r_clean xs) (hx:x<10^16) :
    r_clean (xs++[x]):=by
  have hl:=decimal_len hx
  exact r_clean_add h (List.count_le_length.trans (by omega))
    (Or.inl (List.count_le_length.trans_lt (by omega)))
lemma r_book_omit {m x:ℕ} {xs:List ℕ} {D:List (ℕ × ℕ × ℕ)}
    (hd:r_book m xs D) (hm:m≠0)
    (hx:(decimal x).sum=9∨(decimal x).sum=99) :
    r_book m (xs++[x]) D:=by
  intro s hs ha
  obtain ⟨a,b,c,d,e⟩ := hd s hs ha
  refine ⟨a,b,c,?_,fun y hy hl he => List.mem_append_left _ (e _ hy hl he)⟩
  rw [List.mem_append,List.mem_singleton]
  rintro (h|h)
  · exact d h
  · rw [h] at b
    omega
lemma r_book_step {m s:ℕ} {xs:List ℕ} {D:List (ℕ × ℕ × ℕ)}
    (hd:r_book m xs D)
    (hc:∀ z ∈ xs, z≠109→∀ y:ℕ, 0 < y → y < z →
      (decimal y).sum=(decimal z).sum → y ∈ xs)
    (ht:∀ y:ℕ, 0 < y → y≤109→(decimal y).sum=10 → y ∈ xs)
    (hs:0 < s) (ha:m=0∨(s≠9 ∧ s≠99)) :
    r_book m (xs++[r_val (r_get D s)]) (r_write D s):=by
  intro d hd' ha'
  by_cases he:d=s
  · rw [he,r_get_same]
    exact r_head_next (hd _ hs ha) hc ht
  rw [r_get_other D he]
  obtain ⟨u,v,w,t,l⟩ := hd d hd' ha'
  refine ⟨u,v,w,?_,fun y hy hl hy' => List.mem_append_left _ (l _ hy hl hy')⟩
  rw [List.mem_append,List.mem_singleton]
  rintro (h|h)
  · exact t h
  · rw [h] at v
    exact he (v.symm.trans (hd s hs ha).2.1)
lemma r_short_resolve {xs p tail:List ℕ} {m s x v w:ℕ} {D:List (ℕ × ℕ × ℕ)}
    (h:IsLeast {y:ℕ | 0 < y ∧ y ∉ xs ∧
        (∃ r, p=decimal (decimal y).sum++r ∧ r.head? ≠ some 0) ∧
        ∀ z:ℕ, 0 < z → z < y→(decimal z).sum=(decimal y).sum → z ∈ xs} x)
    (hd:r_book m xs D) (hf:m=2 → r_full xs)
    (ht:r_short D m s v w ((decimal s++tail).take 4)=true)
    (hp:decimal s++tail <+: p)
    (hw:x<10^w) (hx:x < v∨(x=v∧(decimal v).sum=s)) :
    (decimal x).sum=s:=by
  by_contra hn
  have hl:=r_short_bound ht ((List.take_prefix _ _).trans hp)
    (r_bound_sum hw) h.1.1 hn h.1.2.2.1
  have hh:=hl.trans (r_limit_bound hd hf h.1.1 h.1.2.1)
  rcases hx with hlt|⟨rfl,he⟩
  · exact hlt.not_ge hh
  · exact hn he
def r_room (m n:ℕ):Prop:=(m=1 → n≤24310)∧(m=2 → n≤130000)
lemma r_room_le {m n t:ℕ} (h:r_room m n) (ht:t ≤ n):r_room m t :=
  ⟨fun he => ht.trans (h.1 he),fun he => ht.trans (h.2 he)⟩
lemma r_step {xs p tail:List ℕ} {m s x:ℕ} {D:List (ℕ × ℕ × ℕ)}
    (h:IsLeast {y:ℕ | 0 < y ∧ y ∉ xs ∧
        (∃ r, p=decimal (decimal y).sum++r ∧ r.head? ≠ some 0) ∧
        ∀ z:ℕ, 0 < z → z < y→(decimal z).sum=(decimal y).sum → z ∈ xs} x)
    (hc:∀ z ∈ xs, z≠109→∀ y:ℕ, 0 < y → y < z →
      (decimal y).sum=(decimal z).sum → y ∈ xs)
    (ht:∀ y:ℕ, 0 < y → y≤109→(decimal y).sum=10 → y ∈ xs)
    (hb:r_room m (xs.length+1)) (hd:r_book m xs D) (hf:m=2 → r_full xs)
    (hsafe:r_clean xs) (hp:decimal s++tail <+: p)
    (hv:r_test D m s tail=true) :
    (decimal x).sum=s ∧ r_clean (xs++[x]) ∧ r_book m (xs++[x]) (r_update m D s) ∧
      (m=0 → x=r_val (r_get D s)):=by
  rw [r_test,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
      decide_eq_true_eq,bne_iff_ne,bne_iff_ne,bne_iff_ne] at hv
  obtain ⟨⟨⟨⟨hs,hs'⟩,hn⟩,hz⟩,hv⟩ := hv
  have htok:=g_right hp hn hz
  by_cases h9:m≠0 ∧ s=9
  · rw [if_pos h9,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at hv
    rw [r_update,if_pos h9]
    obtain ⟨hm,rfl⟩ := h9
    have hw:(decimal x).sum=9 ∧ x<10^16:=by
      rcases hv with he|⟨he,hv⟩
      · obtain ⟨hd',h9',_⟩ := g_nine_step h (hb.1 he) htok
        exact ⟨hd',h9'.trans (by decide)⟩
      · obtain ⟨y,hy,hu,hsy,hl⟩ := r_fresh (lt_of_lt_of_le (hb.2 he) r_pool_low)
        have hx:=(greedy_le h hy hu (by rw [hsy];exact htok)).trans_lt hl
        have ht':r_short D m 9 130000000000 12 ((decimal 9++tail).take 4)=true:=by
          rw [show decimal 9=[9] by decide]
          exact hv
        exact ⟨r_short_resolve h hd hf ht' hp (hx.trans (by decide)) (Or.inl hx),
          hx.trans (by decide)⟩
    exact ⟨hw.1,r_clean_short hsafe hw.2,r_book_omit hd hm (Or.inl hw.1),
      fun he => (hm he).elim⟩
  rw [if_neg h9] at hv
  rw [Bool.and_eq_true,decide_eq_true_eq] at hv
  rw [r_update,if_neg h9]
  have ha:m=0∨(s≠9 ∧ s≠99):=by omega
  let e:=r_get D s
  let w:=(decimal e.1).length+e.2
  have he:r_head xs s e:=hd s hs ha
  have hx:=greedy_le h he.2.2.1 he.2.2.2.1 (by rw [he.2.1];exact htok)
  have hw:x<10^w:=by
    have hh:=Nat.lt_base_pow_length_digits (by decide:1<10) (m:=r_val e)
    have hw':(decimal (r_val e)).length=w:=by
      rw [r_digits e.1 e.2,List.length_append,List.length_replicate]
    rw [←hw',decimal,List.length_reverse]
    exact hx.trans_lt hh
  have hsum:(decimal x).sum=s:=by
    by_cases hsmall:s<1000
    · have hs':=hv.2
      rw [if_pos hsmall] at hs'
      exact r_short_resolve h hd hf hs' hp hw
        (Or.imp_right (fun heq => ⟨heq,he.2.1⟩) (lt_or_eq_of_le hx))
    · have hs':=hv.2
      rw [if_neg hsmall,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at hs'
      exact r_big_token hs (ds_pos h.1.1) hs'.1 ((r_bound_sum hw).trans_lt hs'.2)
        ((List.prefix_append _ _).trans hp) h.1.2.2.1
  have hex:=le_antisymm hx (r_head_min he h.1.1 h.1.2.1 hsum)
  rw [hex]
  refine ⟨he.2.1,?_,r_book_step hd hc ht hs ha,fun _ => rfl⟩
  have hh:decimal (r_val e)=decimal e.1++List.replicate e.2 9 :=
    r_digits e.1 e.2
  apply r_clean_add hsafe
  · rw [hh,List.count_append]
    simpa [List.count_replicate,e] using hv.1.1
  · rw [he.2.1,hh,List.count_append]
    simpa [List.count_replicate,e] using hv.1.2
def r_side:List ℕ → List (ℕ × ℕ × ℕ) → List (ℕ × ℕ)
  | [], _ => []
  | s :: ss, D =>
    if s=9 then r_side ss D
    else r_get D s :: r_side ss (r_write D s)
def r_keep (x:ℕ):Bool:=(decimal x).sum != 9 && (decimal x).sum != 99
lemma r_chain {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a)
    {n m:ℕ} {D:List (ℕ × ℕ × ℕ)} {ss q:List ℕ} (hn:395 ≤ n)
    (hroom:r_room m (n+ss.length)) (hd:r_book m (a n) D)
    (hf:m=2 → r_full (a n)) (hsafe:r_clean (a n))
    (hread:g_tape (a n) (ss.flatMap decimal++q))
    (hv:r_verify m q ss D=true) :
    let endWords:=a (n+ss.length)
    r_book m endWords (ss.foldl (r_update m) D) ∧
    r_clean endWords ∧
    endWords.flatMap (fun y => decimal (decimal y).sum) =
      (a n).flatMap (fun y => decimal (decimal y).sum)++ss.flatMap decimal ∧
    (m=0 → endWords=a n++(r_out ss D).map r_val) ∧
    (m≠0 → endWords.filter r_keep=(a n).filter r_keep++(r_side ss D).map r_val):=by
  induction ss generalizing n D with
  | nil => exact ⟨hd,hsafe,by simp [r_out,r_side]⟩
  | cons s ss ih =>
    obtain ⟨p,x,hp,hx,ha⟩ := hs n (by omega)
    rw [List.flatMap_cons,List.append_assoc] at hread
    rw [r_verify,Bool.and_eq_true] at hv
    rw [List.length_cons,show n+(ss.length+1)=n+1+ss.length by omega] at hroom ⊢
    have hb:r_room m ((a n).length+1):=by
      rw [(f_length h0 hs n (by omega)).1]
      exact r_room_le hroom (by omega)
    obtain ⟨hds,hcl,hbk,hx'⟩ := r_step hx (f_closed h0 hs n (by omega))
      (g_ten h0 hs n (by omega)) hb hd hf hsafe (g_peek hread hp) hv.1
    have hr:g_tape (a (n+1)) (ss.flatMap decimal++q):=by
      rw [ha]
      apply g_eat
      rw [hds]
      exact hread
    have hf':m=2 → r_full (a (n+1)):=by
      intro he y hy hl he'
      rw [ha]
      exact List.mem_append_left _ (hf he y hy hl he')
    rw [←ha] at hcl hbk
    obtain ⟨h1,h2,h3,h4,h5⟩ := ih (by omega) hroom hbk hf' hcl hr hv.2
    refine ⟨h1,h2,?_,?_,?_⟩
    · rw [h3,read_step ha,hds,List.flatMap_cons,List.append_assoc]
    · intro hm
      rw [h4 hm,ha,hx' hm,r_out]
      simp [r_update,hm]
    · intro hm
      have h99:s≠99:=by
        have hh:=hv.1
        simp only [r_test,Bool.and_eq_true,bne_iff_ne] at hh
        exact hh.1.1.1.2
      rw [h5 hm,ha,List.filter_append,r_side]
      by_cases h9:s=9
      · simp [r_update,hm,h9,r_keep,hds]
      have hd':=hd s (hds ▸ ds_pos hx.1.1) (Or.inr ⟨h9,h99⟩)
      have ht:x=r_val (r_get D s):=le_antisymm
        (greedy_le hx hd'.2.2.1 hd'.2.2.2.1 (by
          rw [hd'.2.1,←hds]
          exact hx.1.2.2.1))
        (r_head_min hd' hx.1.1 hx.1.2.1 hds)
      have hkeep:r_keep x=true:=by simp [r_keep,hds,h9,h99]
      rw [if_neg h9,r_update,if_neg (by tauto)]
      simp [hkeep,←ht]
def r_small_set:Finset ℕ:=insert 99999999999 (r_pool (10^11))
lemma r_small_mem (y:ℕ) (hy:y<10^11)
    (hd:(decimal y).sum=9∨(decimal y).sum=99) :
    y ∈ r_small_set∧((decimal y).sum=99 → y=99999999999):=by
  have he (h:(decimal y).sum=99):y=99999999999:=by
    have h':=r_lower 99 y h
    rw [show r_val (99%9,99/9)=99999999999 by decide] at h'
    omega
  refine ⟨Finset.mem_insert.mpr ?_,he⟩
  rcases hd with hd|hd
  · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hy,hd⟩)
  · exact Or.inl (he hd)
def r_budget (xs:List ℕ):ℕ :=
  (r_small_set.filter (fun x => x ∉ xs)).card + if 99999999999 ∈ xs then 0 else 1
lemma r_budget_upper (xs:List ℕ):r_budget xs≤92380:=by
  have hx:(r_pool (10^11)).card≤92378:=by
    have h:=r_layer_upper 10 9 le_rfl
    rw [show Nat.choose (10+9) 9=92378 by decide +kernel] at h
    exact h
  have hu:r_small_set.card≤92379:=(Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right hx 1)
  have hl:=(Finset.card_filter_le r_small_set (fun x => x ∉ xs)).trans hu
  unfold r_budget
  split <;> omega
lemma r_budget_dec {xs:List ℕ} {x c:ℕ} (hx:x ∉ xs)
    (hl:x<10^11) (hd:(decimal x).sum=9∨(decimal x).sum=99)
    (hc:c=1∨(c=2∧(decimal x).sum=99)) :
    r_budget (xs++[x]) + c ≤ r_budget xs:=by
  obtain ⟨hm,he⟩ := r_small_mem x hl hd
  have hlt:(r_small_set.filter (fun y => y ∉ xs++[x])).card <
      (r_small_set.filter (fun y => y ∉ xs)).card:=by
    apply Finset.card_lt_card
    constructor
    · intro y hy
      obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨h₁,fun h => h₂ (List.mem_append_left _ h)⟩
    · intro h
      exact (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨hm,hx⟩))).2 (by simp)
  unfold r_budget
  by_cases ht:99999999999 ∈ xs
  · rw [if_pos ht,if_pos (List.mem_append_left _ ht)]
    have h1:c=1:=hc.resolve_right (fun h => hx (by rw [he h.2];exact ht))
    omega
  rw [if_neg ht]
  rcases hc with rfl|⟨rfl,h⟩
  · split <;> omega
  · rw [if_pos (show 99999999999 ∈ xs++[x] by rw [he h];simp)]
    omega
lemma r_nine_token {p:List ℕ} {d k e:ℕ} {r:List ℕ}
    (hd:0< d) (hu:d≤144)
    (hp:List.replicate (k+1) 9++e :: 0 :: r <+: p)
    (ht:∃ w, p=decimal d++w ∧ w.head? ≠ some 0) :
    d=9∨(d=99∧0 < k):=by
  obtain ⟨w,hw,hw'⟩ := ht
  obtain ⟨v,hv⟩ := hp
  rw [hw,List.replicate_succ,List.cons_append,List.cons_append] at hv
  have hpre:(decimal d).head?=some 9:=by
    have hn:=digit_nonempty hd
    cases hh:decimal d with
    | nil => contradiction
    | cons a t =>
      rw [hh,List.cons_append] at hv
      exact congrArg some (List.cons.inj hv).1.symm
  have hcheck:∀ i:Fin 145, (decimal i.val).head?=some 9 →
      i.val=9∨(decimal i.val).length=2:=by decide +kernel
  rcases hcheck ⟨d,by omega⟩ hpre with h|h
  · exact Or.inl h
  change (decimal d).length=2 at h
  obtain ⟨a,b,he⟩ := List.length_eq_two.mp h
  rw [he,List.cons_append,List.cons_append,List.nil_append] at hv
  cases k with
  | zero =>
    simp only [List.replicate_zero,List.nil_append,List.cons_append,List.cons.injEq] at hv
    exact (hw' (by rw [←hv.2.2];rfl)).elim
  | succ k =>
    simp only [List.replicate_succ,List.cons_append,List.cons.injEq] at hv
    refine Or.inr ⟨r_decimal_inj ?_,by omega⟩
    rw [he,←hv.1,←hv.2.1]
    decide
lemma r_batch_token {xs p:List ℕ} {x k d:ℕ} {r:List ℕ}
    (h:IsLeast {y:ℕ | 0 < y ∧ y ∉ xs ∧
        (∃ r, p=decimal (decimal y).sum++r ∧ r.head? ≠ some 0) ∧
        ∀ z:ℕ, 0 < z → z < y→(decimal z).sum=(decimal y).sum → z ∈ xs} x)
    (hl:xs.length<1300000) (hd:d≠0)
    (hp:List.replicate (k+1) 9++d :: 0 :: r <+: p) :
    x<10^16∧((decimal x).sum=9∨((decimal x).sum=99∧0 < k)):=by
  obtain ⟨y,hy,hu,hs,hb⟩ := r_fresh (hl.trans_le r_pool_high)
  have hw:∃ v, p=decimal (decimal y).sum++v ∧ v.head? ≠ some 0:=by
    rw [hs,show decimal 9=[9] by decide]
    rw [List.replicate_succ,List.cons_append] at hp
    apply g_right (v:=List.replicate k 9++d :: 0 :: r) hp
    · cases k <;> simp [List.replicate_succ]
    · cases k <;> simp [List.replicate_succ,hd]
  have hx:=(greedy_le h hy hu hw).trans_lt hb
  exact ⟨hx,r_nine_token (ds_pos h.1.1) (r_bound_sum hx) hp h.1.2.2.1⟩
lemma r_two_options {p:List ℕ} {k d y:ℕ} {r:List ℕ}
    (hk:1 ≤ k) (hd:d≠0)
    (hp:List.replicate (k+1) 9++d :: 0 :: r <+: p)
    (hy:(decimal y).sum=9∨(decimal y).sum=99) :
    ∃ v, p=decimal (decimal y).sum++v ∧ v.head? ≠ some 0:=by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
  subst hk
  rw [List.replicate_succ,List.replicate_succ,List.cons_append,List.cons_append] at hp
  rcases hy with h|h
  · rw [h,show decimal 9=[9] by decide]
    exact g_right (v:=9 :: (List.replicate k 9++d :: 0 :: r)) hp (by simp) (by simp)
  · rw [h,show decimal 99=[9,9] by decide]
    apply g_right (v:=List.replicate k 9++d :: 0 :: r) hp
    · cases k <;> simp [List.replicate_succ]
    · cases k <;> simp [List.replicate_succ,hd]
lemma r_batch {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a)
    {n m k d:ℕ} {D:List (ℕ × ℕ × ℕ)} {r:List ℕ}
    (hn:395 ≤ n) (hm:m≠0) (hd:d≠0)
    (hroom:n+k≤1300000) (hb:r_book m (a n) D) (hsafe:r_clean (a n))
    (hread:g_tape (a n) (List.replicate k 9++d :: 0 :: r)) :
    ∃ j:ℕ, n ≤ j ∧ j ≤ n+k∧2*n+k≤2*j ∧
      r_book m (a j) D ∧ r_clean (a j) ∧
      (a j).flatMap (fun y => decimal (decimal y).sum) =
        (a n).flatMap (fun y => decimal (decimal y).sum)++List.replicate k 9 ∧
      (a j).filter r_keep=(a n).filter r_keep ∧
      (¬r_full (a j) → k ≤ r_budget (a n)+1):=by
  induction k using Nat.strong_induction_on generalizing n with
  | h k ih =>
    cases k with
    | zero => exact ⟨n,le_rfl,le_rfl,le_rfl,hb,hsafe,by simp, rfl,by omega⟩
    | succ k =>
      obtain ⟨p,x,hp,hx,ha⟩ := hs n (by omega)
      have hh:=g_peek hread hp
      obtain ⟨hx',hds⟩ := r_batch_token hx
        (by rw [(f_length h0 hs n (by omega)).1];omega) hd hh
      have h9:(decimal x).sum=9∨(decimal x).sum=99:=hds.imp_right And.left
      obtain ⟨c,hc,hcl,hread'⟩ :
          ∃ c:ℕ, (c=1∨(c=2∧(decimal x).sum=99)) ∧ c ≤ k+1 ∧
            decimal (decimal x).sum=List.replicate c 9:=by
        rcases hds with h|⟨h,hl⟩
        · exact ⟨1,Or.inl rfl,by omega,by rw [h];decide⟩
        · exact ⟨2,Or.inr ⟨rfl,h⟩,by omega,by rw [h];decide⟩
      have hc':0< c:=by omega
      have heq:List.replicate (k+1) 9 =
          decimal (decimal x).sum++List.replicate (k+1-c) 9:=by
        rw [hread',←List.replicate_add,Nat.add_sub_of_le hcl]
      have hnext:g_tape (a (n+1)) (List.replicate (k+1-c) 9++d :: 0 :: r):=by
        rw [ha]
        apply g_eat
        rwa [heq,List.append_assoc] at hread
      obtain ⟨j,hj,hj',h2,hd',hcl',ht,hw,hbudget⟩ :=
        ih (k+1-c) (by omega) (n:=n+1) (by omega) (by omega)
          (by rw [ha];exact r_book_omit hb hm h9)
          (by rw [ha];exact r_clean_short hsafe hx') hnext
      refine ⟨j,by omega,by omega,by omega,hd',hcl',?_,?_,?_⟩
      · rw [ht,read_step ha,heq,List.append_assoc]
      · have hkeep:r_keep x=false:=by rcases h9 with h|h <;> simp [r_keep,h]
        simp [hw,ha,hkeep]
      · intro hnot
        by_cases hk:1 ≤ k
        · have hn':=hbudget hnot
          rw [ha] at hn'
          unfold r_full at hnot
          push Not at hnot
          obtain ⟨y,hy,hl,hsum,hu⟩ := hnot
          have hnu:y ∉ a n:=fun h => hu (f_history_mono hs (by omega) (by omega) h)
          have hy':=(greedy_le hx hy hnu (r_two_options hk hd hh hsum)).trans_lt hl
          have hdec:=r_budget_dec hx.1.2.1 hy' h9 hc
          omega
        · omega
lemma r_prebatch {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a)
    {n k d:ℕ} {D:List (ℕ × ℕ × ℕ)} {r:List ℕ}
    (hn:395 ≤ n) (hd:d≠0)
    (hroom:n+k≤24310) (hb:r_book 1 (a n) D) (hsafe:r_clean (a n))
    (hread:g_tape (a n) (List.replicate k 9++d :: r)) :
    r_book 1 (a (n+k)) D ∧ r_clean (a (n+k)) ∧
      (a (n+k)).flatMap (fun y => decimal (decimal y).sum) =
        (a n).flatMap (fun y => decimal (decimal y).sum)++List.replicate k 9 ∧
      (a (n+k)).filter r_keep=(a n).filter r_keep:=by
  induction k generalizing n with
  | zero => exact ⟨hb,hsafe,by simp,rfl⟩
  | succ k ih =>
    obtain ⟨p,x,hp,hx,ha⟩ := hs n (by omega)
    rw [List.replicate_succ,List.cons_append] at hread
    have hh:∃ z, p=9 :: z ∧ z.head? ≠ some 0:=by
      apply g_right (u:=[9]) (v:=List.replicate k 9++d :: r) (g_peek hread hp)
      · cases k <;> simp [List.replicate_succ]
      · cases k <;> simp [List.replicate_succ,hd]
    obtain ⟨hx9,hl,_⟩ := g_nine_step hx
      (by rw [(f_length h0 hs n (by omega)).1];omega) hh
    have hnext:g_tape (a (n+1)) (List.replicate k 9++d :: r):=by
      rw [ha]
      apply g_eat
      rw [hx9,show decimal 9=[9] by decide]
      exact hread
    obtain ⟨h1,h2,h3,h4⟩ := ih (n:=n+1) (by omega) (by omega)
      (by rw [ha];exact r_book_omit hb (by decide) (Or.inl hx9))
      (by rw [ha];exact r_clean_short hsafe (hl.trans (by decide))) hnext
    rw [show n+k.succ=n+1+k by omega]
    refine ⟨h1,h2,?_,?_⟩
    · rw [h3,read_step ha,hx9,show decimal 9=[9] by decide,List.append_assoc,List.replicate_succ]
      rfl
    · simp [h4,ha,r_keep,hx9]

/-! Input data for the finite certificate -/
def packedNineChunk:ℕ:=48312247181157728130433880881296363435097391118777875372806279741786474007668352763685500289459163544539689362075194721824484985092663239852267058184159523186429049223473636380450402915975935637743261126576553969397598420117586615374398068985834741595248604079432080536770313761502243810710218902606345
def r_decode_list (l:List ℕ):List ℕ :=
  (l.flatMap (Nat.digits 512)).map (fun d => if d<200 then d else (d%10)*10^(d/10-18))
def r_A:List ℕ:=r_decode_list
  [48312247181157728130433880881296363435097391118777875372806279741786474007675761519094811296430107634180499556757772655005415267356202596283970995480561735116582087340388712162061891097070626254003089714528354804955726827078236074919785925267321315417035373660225661373665375142198151364679921980933863,
   packedNineChunk,
   packedNineChunk,
   packedNineChunk,
   packedNineChunk,
   packedNineChunk,
   packedNineChunk,
   packedNineChunk,
   packedNineChunk,
   packedNineChunk,
   139401106282323420665333846516362250020280747807894247189609500059549280464158615413750609485782101352895335677918370907635026204001115435740713765314787589861384297782485532385871194162129934232389409839758668251060048906716563936899177519099637597099134121071967883935905537119854536973010385760424457,
   376283810087161403302412710545764213336483387843447077940800977811515564657489049873899604662625838169999963804936765288619888914546650996348415556262134914844635628737465136570940078427620425065668352341900381063365621523095780763418336724861139324907753664473149612864065428361077234316960198367397386,
   26882054974325632327441787811448418168405331629808947750291384244885172402207712455186868585197065175803003426445623052426469243293526118521444639358667493488451935585260646453517652019394180419089448707033097636387892350987837831354050402617188626872110407598791560354567551960764442091778307488486402,
   2166396089057193497281070507140925596363183605922574546975296149832279060073361389729748526502175038637296613801766207154321361961796029809529806381152218301846552904813453046450612739887136594477432333172874337731275280020536946969470853103988849328838938633]
def r_B:List ℕ:=r_decode_list
  [48312247181157728130433880881296363435097391118777875372806279741786474007668352763685500289459163544539689362075194721824484985092663239852267058184159523186429049223589567245700982426884628291606065103725073827484504661359889910470299793607979456653250150853505873267416365203659835061138128309064201,
   packedNineChunk,
   37597058842711376776247979875753330243829523714317163188467002982311997096830772538023570275181254762624617735417829059767434964625775484875431737022702363031395369679268027951335822626322810836555333944324638506591000697898580262879547950141215772991973584294586549585898893600643221445502550061355529,
   48312247181157728130433880881296363435097391118777875372806279741786474007668352763685500289459163544539689362075194721824484985092663239852267058184159523186429049223473636380450402915975935637743261126576553969397598420117586615374398068985834741595248604079432080536770313761502243810710153271445517,
   68446879460463063746139991364241036801714970681659942736212795317839007189458272017670064264152857964530062413801541981739301465090591251862899640907738690770702857]
def r_C:List ℕ:=r_decode_list
  [321488185313274085337700625662899877446883983868901453734435984223876704240392978301063595209402136162103772927554014069719583293201874051929480693157123834720055760648026716994872874690430586993968896874267334130523262272913721297867738727695240541282042811055464201093004009474670329723782692362267347,
   122495935630131408476947741822519268255291460845130832448795367214547176617324691017971956858288546295688815516327330825574825621516]
def r_D:List ℕ:=r_decode_list
  [32260566333497118305074310569009908085144555022562114427270426575565532447165002772039048176988353131447274031639793137720372549941469839371055768982405486701369795219818117704212136858315888427490456181824617517670371187578688335216833414173334361707464284320619577107363986363909683156946530099794954,
   58995962315404224534083815375149353230653431523167155690787928623332434643166619345627036804785114940404829906073927167253767285612699566203803308562524201989925900542530439807539492575006734485527276116593626254586592581767510810131126139094105543800751300069381281980747722655659924515581197439735818,
   64426999058377841256260043699865996108230139899918304877257800250394790938273460907763851532113710415699623627776113329382023560987354150845172875155790179373193999731655228521863021543323200143430763183905966275281919550806885056240895327219434772424236586056296719969522393789452194285708700036140042,
   75214922962388595495723248767036960601865772699225786933994700317226520284614807270903404381665269296992505078260283591325670199501121206380031974128064851713672177646666961946183760436526039593405639873871047899838094642649837245606816671448242054632431047428693703161942524186288424988694693757331990,
   107193330447972624389873255734313765341276510907001763501658958385413641312905191421889324359516305058671902163758397815251857969711447127986016574721496398135364632842305567375536349142625888884896178203886196975644415013678271952435383098039166397595703883691972444581418938900830359515065011734844958,
   12871089613565175984775832638710932285544005350361546268188201388205554979737605729435909805265012392239636587316426023746550960310727474337194157068135045469015404778182214253528676868095952488033796083788706335435659084774430320389668499861144198724601531538980546504223743631857197260356794243352095,
   129837197951397640816366055404669082250344135032907255042046001325117625758325517976608601781400955551691315134520126084324170950644283827255286256922132256511267544890584313339024820625204711884779503340601780227521344423743681782186448187652219513006277975860831744060904084630312471692451394980678346,
   53607292672753312046489569723047364569920399021671603551996522336925996956414177110476034680829607016428141190232951477781687382025401712231068005072996474043550687083290633943056214614734373158584023924822359970821395912245741421127653736763946837017267471743150711391504589358416659073479441757247508,
   214546561681975534296294154318446620886732700695530801562876300534629702081960720216066727773002031658267809924856571808070308296417381385826547748939126368923717164211163638107610999631673314250302705791882327090880926584004168651282543440607344142444415017154510952155318676590768596078075549831398944,
   1082269719931041876010842298328011280182392664429547901732188913581237338401947016637859543279176990905936897695909975181801183692521680800313068636999410384631384173019422600986289644357663047007572797341158340394984367376898953809582027531080043019815578390757127118941039886567809040528268426077013515,
   136052404339392431997779422675123950784251555978271997823988309219915593288539667507712161620838795712366562080726859113119442082145234782733943882626002383302717512311320094658525712428965093189615680105580420824991870349203930093992844963638664355824874501419718506537295167717034138003102062913529890,
   1130812132221679987776160555628933330639965972783729654552508915487984450115144463274090659047597453146240427490214924818910046299899036368616378758497384032641294587214410788041873710286330918012061793664936560571213597215976319787542124920109783334911651242323433206817904044455046832092169334923990548,
   376074816634793059394821267322185702735468482057118233065286960715867488189189063844997045043824561670530321657688889337802530681712506043832028970124100537980149785542636907187410150319811756842901031283244336336986605587538385331062724474871612806905052350928450658854255992418025779169593455296226860,
   53680401273534425707058422670552854936283505008509564856535692178547593822408856256392953535742674199282417295140799176266710823808963545854854795559710174850921812723054752738058719141342809249998355240304248480523632336514521642994428583804748789640139395914987218207157600683794315295709122455717889,
   21534873371430947868952669955087367701049858923750332488993605761212686839879801353894049898137871804144384342267137237639800683275862081268934482519628780532063504893172713186939310025583567492781440691914145741302441197218770227568702781286749396397658981978150836860788524561360185885756687148228097,
   27938974828098985705621673097945649809550640636481218149150601529890401014268500805523082561285203972535410697396833866669429113273381689864437646315390655816168210579157957588003244664793393371773127685347287125887577078323929532172141092293709004056711844069011137407225466993062292612295646151720458,
   176903990161776957055666826546903457391671866881867896624524770707847926853255189181222237961345843591983064474885316923557279463962109547360489249403117990572147595440999789938623791783720922578900403352294778171736247622554834948789433220833700485560355197354516306499753978848465870116594912423318648,
   59051142910267465991122922955511840748346545597574937230334024852924446004239373216311022627283768658230994175430909993131117501401643969855317770026284194704050326894663612783911795482201280020003472610041632983001104143791634615012675955562590280741759505873351018030393757306121609152918346714059787,
   69763776173524104455526774002668210593636949090217762423548868182382662182949729383334654978120443863010558829403602136656268991697710201344040681718002680263673409087562660305876203664703077091860982865912950371838127538937519731780587976616752151168456466301677207051491749176268606598355518506144773,
   59174053861878483287265037467932471417549356741887475412835447161437802450772200713919083332924238483138226731884820022413844357573099510288663057181708878747432763790982215274973529040126348269596579125780502393716478269804493211846295544405452176286603512689179363727422522890478340718600812940235779,
   53596605108888042804516784433612225513532277397054878631230523032790795885505783874852591681917749679951661487663814197529697452566038326204868305480627424502127588738314033011541667778123682015091767760481371978299472409389566979680404155290825112319032693170361594165727014403842546775504464497345556,
   59247730275412721841998894689104663192589653874755992323259117462528752776677217008590447555368000999370902597310573188373183746297691793919401390326950644315510021790354167195044175860401103573708654386628198197873752990448711013404074162818890452814914653517237578253289539818644104977837624277085215,
   10851321894387157351670026691716568159824047904627584104335618939339711337801894425689276680713855099667834885233033484370779592768016592662946470854925588214131063344334299892846797505770265877438895666879654364960062253482164701556390287694795203399671843656466103301452951202460275538840729733315615,
   10861990936776093314813399208666697323267568232492016064247130575525244239269128529771490817228748121743994419397118717329181797798175028376559224100569289985864609158009223195335229718530405628576317866720024841806252852003556998398947642374304916162109912719803209668911868890190962121941699208682187,
   1191760363721136415779911136686611252085843621815288497932424101825768220797951511287848384716791638585934514733667848462462765584982244407450665279705923871015595995358552881186468693548889488707988940838818849960182370714501166964506159694948476978734504589014071418699721348830253341854126062258624010,
   107496376283870943145936757036883534353818029349367038742699536661496500876000200106097030190917124269583560848921792582867819103979572589268986750867704726604920247519370214109276883952987357686374203556697546112680181722888287089913881898476784247912634651897324502151150639519090011828593054347012103,
   107276878555009362145454915316748766735755671969821430585991517113417356444200046224046079518609727440015017804857906049336423349255334501044416947856377522090922725360276186114521368600374906679309645061435910601932897811246113649629237390112402327325566552574485182395018780517190289631296032556995594,
   42946018248124383798045554983101422801074461987774350354562795513103904506481048041247805392784806116244740933969388982507164598412892706431479546596188268026418754905011473073386551804204804756490193404115842119021274738486561421995113309805596525944976150998191788699811686996277440411936550814755350,
   48312247181157728130433880881296363435097391118777875372806279741786474007668352763685500289459163544539689362075194721824484985092663239852267058184159524817152448194790078248419610076517524022009400378985401336026880371181164868994543321178026983295368952469827715056808722474543831572986176584813261,
   48312247147789772955400281814338517018567460905733505377915705182384878048459774885973403652255626140228174630752385543720374541923075500335232145778552536505205571631660748316660429618766567651601913373262984526606333527740796233903019750116651279871855542440650520318495003074935635422227836598227465,
   69732081392011830107522180911842156502070115267045304896226391617665499356969831701179673414468074100346089354813662406976590137023421057969608903377472584574321129904258988455438369155079268189694670586730855878267849612914372698203934115758201662502059310544756032601463498977528067083247245725012489,
   48312247169463053023512727065615918274278743301044357056365944640097590951088822178646000881545733361230632497060059264706408085225206121129569650137201472606003613753642095015363295212598872948315767578450056583663528259350588090829937191121549304034299300398753520149770072195281734896263110121492065,
   37693114566047572357438648960986373349632475126073294509603956431317566519581127354219443678959543474124097093399383608101071373487352961615083938624682541979381670166668441376793986911568292921190030258882218829019270308704510277221490051946974030741708969483988636345954603966929947244946583468642825,
   42944199239276627939173829720760748367478484218435873736673811250995113677727419547094296172299168195329079606308932719725214873545589679282467324751629553220429205211407484544893931030384614741612670639559111743305376382328571923406524483414021423155443767016874027018815138416136793646564239542061574,
   48295856062889686351522323892403063322566391537316938396877383224203037117508703367370568623551963356797862695925779902625339499700302110171294828160835069940359282875833880318572518767313756015172600852403099379016322963432259796014497312224480290895543744352427469939524208230561613067111713493008391,
   48375868822205603538036428473034564302488551190700927705111661420539314103610886755486215288720061213558041640047282211870591771771555629269543934875779771161710739081225629550134958325071379603496122234161898512149520720568142831227159101946976699601739817165949849614957048745769097437127245063000585,
   42944240153924422030144101240194555607828162046567447390326933530303350890104714967107065971982600123704178447375953255606785369375161138622426862368895705440195318120939583490507943024221572566325662209952211740117014251339503283089809162257150679751651894354875002155703238341153901471376745968177160,
   12860604947454022014215372053149738324258992227332971153498554092096300837872290520428166562934478106102476815200116231515710669468396408754425730944474970505202467353454533130763262578354154279357941716270073217433029822593191196739877458881875834596715462375452794900725951114095533248468011802430472,
   48312247181157728130433880881296363435097391118777875372806279741786474007668352763685500289459163544539689362075194721824484985092663239852267058184371577001189920092125843143295620911036200302735410061035578350415749899311284824899514855678312913867336024866245823723296132045542142182251025232847892,
   packedNineChunk,
   packedNineChunk,
   118096359370838822343391343689172808848328541780335088368022119000197492865745812362675334464009922239021740621345172650413127855739572847632023803388090284242555835111203729783615517810487775446872674203961624851827816405026257495298158373426458478423201846285465280823665233467266639343288378101862921,
   48312247181157728130433880881296363435097391118777875372806279741786474007668352763685500289459163544539689362075194721824484985092663239852267058184159523186429049223468187825156061278246652307871118803491243648603882858882055423708453772179126933283955655223008384354081098392748112748122618714926602,
   7487347094724287838200468309738033151174186929268409146307770581131035377655349484774417720649945309369620020989921437276834508466765384833569289]
def r_E:List ℕ:=r_decode_list
  [202031857820393128514291417556774136588346001812639508263429492313488355072438435270767769288061486648143773420679857943587727481405178705565875344617199784532780064222576495464593266919781480011881437629139644900022247371695462612]
def r_early:=r_out r_A r_table
def r_u:=(r_early.drop 1).take 66
def r_v:=(r_early.drop 68).take 1454
def r_w:=r_early.drop 1523
def r_source (e:ℕ × ℕ):List ℕ:=decimal e.1++List.replicate e.2 9
set_option maxHeartbeats 5000000 in
lemma r_early_cut :
    r_early=[(1,11111)]++r_u++[(1,111111)]++r_v++[(1,1111111)]++r_w:=by
  decide +kernel
set_option maxHeartbeats 5000000 in
lemma r_cut_A :
    g_tape g_data (r_A.flatMap decimal++[9,9,9,9]):=by
  unfold g_tape
  exact List.isPrefixOf_iff_prefix.mp (by decide +kernel)
set_option maxHeartbeats 5000000 in
lemma r_cut_B :
    g_data.flatMap (fun y => decimal (decimal y).sum) ++
      r_A.flatMap decimal++r_B.flatMap decimal=g_data.flatMap decimal++[1,9]:=by
  decide +kernel
set_option maxHeartbeats 5000000 in
lemma r_cut_C:r_C.flatMap decimal=r_u.flatMap r_source++[1]:=by
  decide +kernel
set_option maxHeartbeats 5000000 in
lemma r_list_eq {u v:List ℕ} (h:u.isPrefixOf v=true ∧ u.length=v.length) :
    u=v:=(List.isPrefixOf_iff_prefix.mp h.1).eq_of_length h.2
set_option maxHeartbeats 5000000 in
lemma r_cut_Dl :
    (r_D.take 1800).flatMap decimal=(r_v.take 680).flatMap r_source :=
  r_list_eq (by decide +kernel)
set_option maxHeartbeats 5000000 in
lemma r_cut_Dm :
    ((r_D.drop 1800).take 1780).flatMap decimal =
      ((r_v.drop 680).take 577).flatMap r_source :=
  r_list_eq (by decide +kernel)
set_option maxHeartbeats 5000000 in
lemma r_cut_Dr :
    ((r_D.drop 1800).drop 1780).flatMap decimal =
      ((r_v.drop 680).drop 577).flatMap r_source++[1,9] :=
  r_list_eq (by decide +kernel)
set_option maxHeartbeats 5000000 in
lemma r_cut_D:r_D.flatMap decimal=r_v.flatMap r_source++[1,9]:=by
  have h:(r_D.drop 1800).flatMap decimal=(r_v.drop 680).flatMap r_source++[1,9]:=by
    rw [←List.take_append_drop 1780 (r_D.drop 1800),List.flatMap_append,r_cut_Dm,r_cut_Dr,
      ←List.append_assoc,←List.flatMap_append,List.take_append_drop]
  rw [←List.take_append_drop 1800 r_D,List.flatMap_append,r_cut_Dl,h,
    ←List.append_assoc,←List.flatMap_append,List.take_append_drop]
set_option maxHeartbeats 5000000 in
lemma r_cut_E:r_E.flatMap decimal++[5,0,0]=r_w.flatMap r_source:=by
  decide +kernel
lemma r_verify_join (m:ℕ) (q p r:List ℕ) (D:List (ℕ × ℕ × ℕ)) :
    r_verify m q (p++r) D=true ↔
    r_verify m (r.flatMap decimal++q) p D=true ∧
      r_verify m q r (p.foldl (r_update m) D)=true:=by
  induction p generalizing D with
  | nil => simp [r_verify]
  | cons e es ih =>
    simp only [List.cons_append,r_verify,List.flatMap_append,List.append_assoc,
      Bool.and_eq_true,ih,List.foldl_cons,and_assoc]
set_option maxHeartbeats 3000000 in
lemma r_verify_A_head :
    r_verify 0 ((r_A.drop 776).flatMap decimal++[9,9,9,9]) (r_A.take 776) r_table=true:=by
  decide +kernel
set_option maxHeartbeats 3000000 in
lemma r_verify_A_tail :
    r_verify 0 [9,9,9,9] (r_A.drop 776) ((r_A.take 776).foldl (r_update 0) r_table)=true:=by
  decide +kernel
set_option maxHeartbeats 3000000 in
lemma r_verify_A :
    r_verify 0 [9,9,9,9] r_A r_table=true:=by
  have h:=(r_verify_join 0 [9,9,9,9] (r_A.take 776) (r_A.drop 776) r_table).mpr
    ⟨r_verify_A_head,r_verify_A_tail⟩
  rwa [List.take_append_drop] at h
def r_TA:=r_A.foldl (r_update 0) r_table
def r_TB:=r_B.foldl (r_update 1) r_TA
def r_TC:=r_C.foldl (r_update 1) r_TB
def r_TD:=r_D.foldl (r_update 2) r_TC
def r_TE:=r_E.foldl (r_update 3) r_TD
set_option maxHeartbeats 3000000 in
lemma r_verify_B:r_verify 1 [9,9,9,9] r_B r_TA=true:=by decide +kernel
set_option maxHeartbeats 3000000 in
lemma r_verify_C:r_verify 1 [9,9,9,9] r_C r_TB=true:=by decide +kernel
def r_key:List (ℕ × ℕ × ℕ) :=
  [(11,416,0),(23,986,0),(6,1230,0),(14,374,0),(5,3101,0),(20,956,0),
   (4,21010,0),(22,985,0),(160,898,15),(8,1070,0),(17,197,0),(15,366,0),
   (190,28,20),(13,31,1),(18,27,1),(28,28,2),(10,460,0),(31,796,1),
   (1000000000000,28,111111111110),(30,7698,0),(60,88998,2),(21,966,0),(12,318,0),(3,101001,0),
   (600,798,64),(7,1015,0),(100,299999999998,0),(400,5998,41),(2,100000010,0),(16,25,1),
   (29,4898,0),(32,8798,0),(10000,298,1109),(100000000000,28,11111111110),(10000000000,28,1111111110),(1,10000000000000000000000,0),
   (70,89999998,0),(1000,29998,107),(19,388,0),(130,5998,11),(25,178,1),(35,188,2),
   (40,76,3),(50,7988,2),(150,7998,13),(39,48,3),(140,6998,12),(500,698,53),
   (24,1797,0),(1000000000,28,111111110),(33,8988,0),(34,988,1),(20000,38,2221),(100000000,28,11111110),
   (9,212004,0),(10000000,28,1111110),(110,3998,9),(3000,48,332),(200,39998,18),(300,498,31),
   (700,88,76),(120,498,11),(800,98,87),(80,99998,4),(26,17,2),(900,18,99),
   (27,18,2),(36,18,3),(1000000,28,111110),(100000,28,11110),(90,18,9),(2000,38,221)]
set_option maxHeartbeats 3000000 in
lemma r_TC_key:r_TC=r_key:=by decide +kernel
set_option maxHeartbeats 3000000 in
def r_decode_rows (rows:List ℕ):List (ℕ × ℕ × ℕ) :=
  rows.map fun z =>
    let p:=10^(z%100)
    let q:=10^(z/100%100)
    let r:=z/10000
    (r/p/q,r%p,r/p%q)
set_option maxHeartbeats 3000000 in
lemma r_key_step {D E:List (ℕ × ℕ × ℕ)} {i j:ℕ}
    (hi:(r_D.take i).foldl (r_update 2) r_key=D)
    (hj:((r_D.drop i).take j).foldl (r_update 2) D=E) :
    (r_D.take (i+j)).foldl (r_update 2) r_key=E:=by
  rw [List.take_add,List.foldl_append,hi,hj]
set_option maxHeartbeats 3000000 in
lemma r_checkpoint_0:(r_D.take 0).foldl (r_update 2) r_key=r_key:=rfl
set_option maxHeartbeats 3000000 in
def r_state_1218:=r_decode_rows
  [11014600104,25019870104,11074899980106,50130100105,30099750104,
   10024130104,21023970104,12011460104,3521970103,10033989999980109,
   400275999999999999999980218,5038960103,3021000000107,15057999999999980112,20026930104,
   20100000010000000114,13005999999999999980115,4028950103,50042699999999999980214,31099580104,
   22025870104,1307420103,401101100106,50005536980303,4429980103,
   1406260103,20023999999999999999999980121,430989980105,24026880104,3001549999999999999999980219,
   4229780103,1209589980105,340179980105,41189780104,14016999999999999980115,
   3221580103,2312570103,4000443580302,6000665780302,3321770103,
   60059799999980208,6018998980106,1010000000000000000000000000000000000134,1504830103,6022110104,
   30003314980303,7000776880302,26018980104,700728999980206,16013899980205,
   70198999980107,1603940103,7011140104,20002203980303,8000887980302,
   1702870103,8008599980204,17017980202,8039999980106,8011420104,
   10001062999980306,9000999180302,18019180202,2914970103,91729980104,
   989980102,969780102,383380102,100000000000001111111111110281302,19020280202,
   181270102,282280102,1000000000000111111111110281202,1000011092980403,10000000000011111111110281102,
   100000000001111111110281002,1903880103,393480102,1000000000111111110280902,200002221380402,
   10000000011111110280802,902120040106,100000001111110280702,90099180202,272180102,
   363180102,1000000111110280602,10000011110280502,909180102]
set_option maxHeartbeats 3000000 in
lemma r_checkpoint_1218 :
    (r_D.take 1218).foldl (r_update 2) r_key=r_state_1218:=by
  apply r_key_step (j:=1218) r_checkpoint_0
  decide +kernel
set_option maxHeartbeats 3000000 in
def r_state_2436:=r_decode_rows
  [100110260105,5008999780106,20100000100000000000117,11041510104,50036699999999999999999980220,
   12020550104,200748999999999999980116,402101000106,110649998980107,24028860104,
   20037280104,400969970105,21035940104,400215999999999999999999999980224,300649999999999999999999999999980128,
   30200010000108,23028850104,1206598999980108,300169770105,310178870105,
   22029470104,130868999980107,1311120103,410988880105,10100000000000000000000000000000000000000000000000000000000000159,
   140107899980206,320178880105,1408060103,501001120106,100547999980107,
   6005179999999999999980216,150179999999999999980116,60097999980107,420989970105,330187980105,
   1506180103,6060000104,2000218399980305,700077489980304,160889999999980110,
   70067899999999980211,70199899980107,43199970104,34118970104,2512770103,
   1604840103,7012400104,10009629999999999999980216,800088599980304,800839999980206,
   1701599980204,801999999980108,44199980104,35119880104,26019880104,
   171350102,8011600104,10000110829980404,900009999180402,300033049980304,
   60006647980303,40004425980303,50005536980303,9000999180302,18019180202,
   2914970103,91729980104,989980102,969780102,383380102,
   100000000000001111111111110281302,19020280202,181270102,282280102,1000000000000111111111110281202,
   10000000000011111111110281102,100000000001111111110281002,1903880103,393480102,1000000000111111110280902,
   200002221380402,10000000011111110280802,902120040106,100000001111110280702,90099180202,
   272180102,363180102,1000000111110280602,10000011110280502,909180102]
set_option maxHeartbeats 3000000 in
lemma r_checkpoint_2436 :
    (r_D.take 2436).foldl (r_update 2) r_key=r_state_2436:=by
  apply r_key_step (j:=1218) r_checkpoint_1218
  decide +kernel
set_option maxHeartbeats 3000000 in
def r_state_3654:=r_decode_rows
  [8022400104,100000000000000000001111111111111111110281902,7021220104,300187770105,13015070104,
   330189780105,60104010105,9223999999980109,1000000000000000000111111111111111110281802,501040000106,
   410998870105,25027970104,301002000000109,966799980105,10000000000000000011111111111111110281702,
   1803780103,1703950103,161610102,310189670105,100121150105,
   100000000000000001111111111111110281602,94759980104,910299999999980111,9758999980106,1000000000000000111111111111110281502,
   10004889999999980112,1010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000188,4531980103,12022710104,3002758999980207,
   484480102,1507350103,2213460103,3621980103,2009499899999999980114,
   2010000000100000000000119,474380102,21039720104,936499980105,10000000000000011111111111110281402,
   27019980104,959680102,2015150103,1903970103,292560102,
   50297880104,8009999999980109,1000942999999999999999980218,9810170202,494580102,
   24029760104,23029840104,26019970104,32118860104,350198980105,
   400988960105,50030699999999999999999999999980226,11055010104,4010001200107,110649999880107,
   400125999999999999999999999999999999980233,120759989980107,1411130103,6004879999999999999999980219,1501388980204,
   14047899999999980112,130126970203,602988980105,420997980105,7006589999999999980213,
   160589999999999980113,700998999980108,200021039999999999980313,430999880105,340189880105,
   2000022203980403,800008887980402,17014999980205,7000773899980305,6000662799980305,
   30003284999980306,5000551699980305,4000440599980305,800088599980304,800839999980206,
   44199980104,10000110829980404,900009999180402,9000999180302,18019180202,
   383380102,100000000000001111111111110281302,19020280202,282280102,1000000000000111111111110281202,
   10000000000011111111110281102,100000000001111111110281002,393480102,1000000000111111110280902,10000000011111110280802,
   902120040106,100000001111110280702,90099180202,1000000111110280602,10000011110280502,
   909180102]
set_option maxHeartbeats 3000000 in
lemma r_checkpoint_3654 :
    (r_D.take 3654).foldl (r_update 2) r_key=r_state_3654:=by
  apply r_key_step (j:=1218) r_checkpoint_2436
  decide +kernel
set_option maxHeartbeats 3000000 in
def r_state_4870:=r_decode_rows
  [191550102,9688880103,80100430105,12024060104,320189860105,
   100130420105,92748980104,2915870103,10000000000000000000011111111111111111110282002,2313380103,
   14011660104,20100000000000001000000120,3121930103,30118840104,4029940103,
   7050020104,13015430104,94459999980107,3924980103,501121000106,
   22035680104,21040980104,420999870105,20054380104,15012889980205,
   11060320104,3823980103,501979880105,301011000000109,60398970104,
   100248998999980110,3321950103,24029940104,1507530103,3421960103,
   60130110105,100089299999999999999999999980223,10000011107299980505,600467999999999999999999980221,70007728999980306,
   1704760103,10000001111092980603,120459989999980110,1102499998999980111,20084998999999999980115,
   500296999999999999999999999999980227,28029980104,30026589999980208,4010003000107,93149999999980110,
   916389980105,491599980105,410999680105,956699980105,970989999999980111,
   2000209399999999999980314,464280102,4834980103,1301169880204,2000000222221380602,
   2512860103,10100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000189,10000110529999980407,272270102,1606370103,
   373280102,20000022221380502,4733980103,40004395999980306,1803870103,
   100000000000000000001111111111111111110281902,1000000000000000000111111111111111110281802,10000000000000000011111111111111110281702,100000000000000001111111111111110281602,1000000000000000111111111111110281502,
   4531980103,3621980103,10000000000000011111111111110281402,8009999999980109,9810170202,
   26019970104,350198980105,400125999999999999999999999999999999980233,14047899999999980112,7006589999999999980213,
   160589999999999980113,700998999980108,430999880105,2000022203980403,800008887980402,
   17014999980205,6000662799980305,30003284999980306,5000551699980305,800088599980304,
   800839999980206,44199980104,900009999180402,9000999180302,18019180202,
   100000000000001111111111110281302,19020280202,1000000000000111111111110281202,10000000000011111111110281102,100000000001111111110281002,
   1000000000111111110280902,10000000011111110280802,902120040106,100000001111110280702,90099180202,
   909180102]
set_option maxHeartbeats 3000000 in
lemma r_checkpoint_4870 :
    (r_D.take 4870).foldl (r_update 2) r_key=r_state_4870:=by
  apply r_key_step (j:=1216) r_checkpoint_3654
  decide +kernel
set_option maxHeartbeats 3000000 in
lemma r_TD_key:r_TD=r_state_4870:=by
  have h:=r_checkpoint_4870
  rw [List.take_of_length_le (by decide +kernel:r_D.length≤4870)] at h
  rw [r_TD,r_TC_key,h]
set_option maxHeartbeats 3000000 in
def r_block (i:ℕ):Bool :=
  let pre:=r_D.take (i*406)
  let rem:=r_D.drop (i*406)
  r_verify 2 (((rem.drop 406).flatMap decimal)++[9,9,9,9])
      (rem.take 406) (pre.foldl (r_update 2) r_key)
set_option maxHeartbeats 3000000 in
lemma r_by_blocks (cert:∀ i, i<12 → r_block i=true) :
    r_verify 2 [9,9,9,9] r_D r_TC=true:=by
  have done (t:ℕ) (ht:t≤12) :
      let pre:=r_D.take (t*406)
      let rem:=r_D.drop (t*406)
      r_verify 2 (rem.flatMap decimal++[9,9,9,9]) pre r_key=true:=by
    induction t with
    | zero => simp [r_verify]
    | succ t ih =>
      dsimp only
      rw [Nat.succ_mul,List.take_add,←List.drop_drop]
      apply (r_verify_join ..).mpr
      refine ⟨?_,cert t ht⟩
      rw [←List.append_assoc,← List.flatMap_append,List.take_append_drop]
      exact ih (by omega)
  have he:=done 12 le_rfl
  have hl:r_D.length≤12*406:=by decide +kernel
  dsimp only at he
  rw [List.take_of_length_le hl,List.drop_eq_nil_of_le hl,List.flatMap_nil,List.nil_append] at he
  rw [r_TC_key]
  exact he
set_option maxHeartbeats 4000000 in
lemma r_block_0:r_block 0=true:=by
  decide +kernel
set_option maxHeartbeats 4000000 in
lemma r_block_1:r_block 1=true:=by
  decide +kernel
set_option maxHeartbeats 4000000 in
lemma r_block_2:r_block 2=true:=by
  decide +kernel
set_option maxHeartbeats 4000000 in
lemma r_block_3:r_block 3=true:=by
  unfold r_block
  dsimp only
  rw [show 3*406=1218 by decide,r_checkpoint_1218]
  decide +kernel
set_option maxHeartbeats 4000000 in
lemma r_block_4:r_block 4=true:=by
  unfold r_block
  dsimp only
  rw [show 4*406=1218+406 by decide,List.take_add,List.foldl_append,r_checkpoint_1218]
  decide +kernel
set_option maxHeartbeats 4000000 in
lemma r_block_5:r_block 5=true:=by
  unfold r_block
  dsimp only
  rw [show 5*406=1218+812 by decide,List.take_add,List.foldl_append,r_checkpoint_1218]
  decide +kernel
set_option maxHeartbeats 4000000 in
lemma r_block_6:r_block 6=true:=by
  unfold r_block
  dsimp only
  rw [show 6*406=2436 by decide,r_checkpoint_2436]
  decide +kernel
set_option maxHeartbeats 4000000 in
lemma r_block_7:r_block 7=true:=by
  unfold r_block
  dsimp only
  rw [show 7*406=2436+406 by decide,List.take_add,List.foldl_append,r_checkpoint_2436]
  decide +kernel
set_option maxHeartbeats 4000000 in
lemma r_block_8:r_block 8=true:=by
  unfold r_block
  dsimp only
  rw [show 8*406=2436+812 by decide,List.take_add,List.foldl_append,r_checkpoint_2436]
  decide +kernel
set_option maxHeartbeats 4000000 in
lemma r_block_9:r_block 9=true:=by
  unfold r_block
  dsimp only
  rw [show 9*406=3654 by decide,r_checkpoint_3654]
  decide +kernel
set_option maxHeartbeats 4000000 in
lemma r_block_10:r_block 10=true:=by
  unfold r_block
  dsimp only
  rw [show 10*406=3654+406 by decide,List.take_add,List.foldl_append,r_checkpoint_3654]
  decide +kernel
set_option maxHeartbeats 4000000 in
lemma r_block_11:r_block 11=true:=by
  unfold r_block
  dsimp only
  rw [show 11*406=3654+812 by decide,List.take_add,List.foldl_append,r_checkpoint_3654]
  decide +kernel
set_option maxHeartbeats 4000000 in
lemma r_verify_D:r_verify 2 [9,9,9,9] r_D r_TC=true:=by
  apply r_by_blocks
  intro i hi
  interval_cases i
  · exact r_block_0
  · exact r_block_1
  · exact r_block_2
  · exact r_block_3
  · exact r_block_4
  · exact r_block_5
  · exact r_block_6
  · exact r_block_7
  · exact r_block_8
  · exact r_block_9
  · exact r_block_10
  · exact r_block_11
set_option maxHeartbeats 4000000 in
lemma r_verify_E:r_verify 3 [5,0,0] r_E r_TD=true:=by
  rw [r_TD_key]
  decide +kernel
set_option maxHeartbeats 4000000 in
lemma r_final_head:r_get r_TE 1=(10^89,0):=by
  rw [r_TE,r_TD_key]
  decide +kernel
def r_tape_E:=r_E.flatMap decimal++[5,0,0]
def r_tape_D:=r_D.flatMap decimal++(List.replicate 1111110 9++r_tape_E)
def r_tape_C:=r_C.flatMap decimal++(List.replicate 111111 9++r_tape_D)
def r_tape_B:=r_B.flatMap decimal++(List.replicate 11110 9++r_tape_C)
lemma r_source_eq (e:ℕ × ℕ):decimal (r_val e)=r_source e :=
  r_digits e.1 e.2
lemma r_schedule :
    (g_data++r_early.map r_val).flatMap decimal =
    (g_data.flatMap (fun y => decimal (decimal y).sum)++r_A.flatMap decimal) ++
      r_tape_B:=by
  rw [List.flatMap_append,List.flatMap_map]
  have hr:(fun e => decimal (r_val e))=r_source:=funext r_source_eq
  rw [hr,r_early_cut,r_tape_B,←List.append_assoc _ (r_B.flatMap decimal),
    r_cut_B,r_tape_C,r_tape_D,r_tape_E,r_cut_C,r_cut_D,r_cut_E]
  have ht (k:ℕ):r_source (1,k)=1 :: List.replicate k 9:=by
    change decimal 1++List.replicate k 9=_
    rw [show decimal 1=[1] by decide]
    rfl
  have h5:List.replicate 11111 (9:ℕ)=9 :: List.replicate 11110 9:=List.replicate_succ
  have h7:List.replicate 1111111 (9:ℕ)=9 :: List.replicate 1111110 9:=List.replicate_succ
  simp only [List.flatMap_append,List.flatMap_cons,ht,h5,h7,List.append_assoc,
    List.cons_append,List.nil_append]
lemma r_stage_read {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a)
    {n:ℕ} (hn:1947 ≤ n) {ss q p:List ℕ}
    (he:(a 1947).flatMap decimal =
      (a n).flatMap (fun y => decimal (decimal y).sum)++(ss.flatMap decimal++p))
    (hp:q <+: p):g_tape (a n) (ss.flatMap decimal++q):=by
  have hw:=(prior (first_follows h0 hs) hn).flatMap decimal
  rw [he] at hw
  exact (prepend _ (prepend _ hp)).trans hw
lemma r_stage_nines {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a)
    {n:ℕ} (hn:1947 ≤ n) {p:List ℕ}
    (he:(a 1947).flatMap decimal =
      (a n).flatMap (fun y => decimal (decimal y).sum)++p):g_tape (a n) p:=by
  have hw:=(prior (first_follows h0 hs) hn).flatMap decimal
  rw [he] at hw
  exact hw
lemma r_four {k:ℕ} (h:4 ≤ k) (p:List ℕ) :
    [9,9,9,9] <+: List.replicate k 9++p:=by
  have hw:List.replicate k 9=List.replicate 4 9++List.replicate (k-4) 9:=by
    rw [←List.replicate_add,Nat.add_sub_of_le h]
  rw [hw,List.append_assoc]
  exact List.prefix_append _ _
lemma r_transfer {u v w p z:List ℕ} (he:u=v++(w++p))
    (hz:z=v++w):u=z++p:=by rw [he,hz,List.append_assoc]
lemma r_data_safe:g_data.all g_safe=true:=by decide +kernel
set_option maxHeartbeats 1000000 in
lemma r_early_init {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a) :
    a 1947=g_data++r_early.map r_val ∧
    r_book 0 (a 1947) r_TA ∧ r_clean (a 1947) ∧
    (a 1947).flatMap decimal =
      (a 1947).flatMap (fun y => decimal (decimal y).sum)++r_tape_B:=by
  have he:a 395=g_data:=by
    rw [g_source395 h0 hs _ le_rfl,List.take_of_length_le g_size.le]
  have hd:r_book 0 (a 395) r_table:=by
    have hc:=f_closed h0 hs 395 (by decide)
    rw [he] at hc ⊢
    exact fun s hs _ => r_seed_head hc s hs
  have hsafe:r_clean (a 395):=by
    rw [he]
    have ht:=r_data_safe
    intro x hx
    have hh:=List.all_eq_true.mp ht x hx
    simp only [g_safe,decide_eq_true_eq] at hh
    exact ⟨hh.2.2.1,hh.2.2.2.imp_left (fun h => h.trans (by decide))⟩
  have h:=r_chain h0 hs le_rfl
    (by unfold r_room;constructor <;> intro h <;> contradiction)
    hd (by intro h;contradiction) hsafe (by rw [he];exact r_cut_A) r_verify_A
  rw [show 395+r_A.length=1947 by decide +kernel] at h
  obtain ⟨hd',hc',ht,hw,_⟩ := h
  have hg:a 1947=g_data++r_early.map r_val:=by rw [hw rfl,he];rfl
  exact ⟨hg,hd',hc',by rw [ht,he,hg,r_schedule]⟩
lemma r_AB {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a) :
    r_book 1 (a 13727) r_TC ∧ r_clean (a 13727) ∧
    (a 1947).flatMap decimal=(a 13727).flatMap (fun y => decimal (decimal y).sum) ++
      (List.replicate 111111 9++r_tape_D) ∧
    (a 13727).filter r_keep=(a 1947).filter r_keep ++
      (r_side r_B r_TA++r_side r_C r_TB).map r_val:=by
  obtain ⟨_,hda,hca,ha⟩ := r_early_init h0 hs
  have hda':r_book 1 (a 1947) r_TA:=fun d hd _ => hda d hd (Or.inl rfl)
  rw [r_tape_B] at ha
  have hbs:1947+r_B.length=2456:=by decide +kernel
  have hroom:r_room 1 (1947+r_B.length):=by rw [hbs];unfold r_room;omega
  have hb:=r_chain h0 hs (by decide:395≤1947) hroom hda' (fun h => False.elim ((by decide:(1:ℕ)≠2) h)) hca
    (r_stage_read h0 hs le_rfl ha (r_four (by decide) _)) r_verify_B
  rw [hbs] at hb
  obtain ⟨hdb,hcb,htb,_,hwb⟩ := hb
  have he:=r_transfer ha htb
  have hv:=r_stage_nines h0 hs (by decide:1947≤2456) he
  have hvc:∃ r, r_tape_C=1 :: r:=by exact ⟨r_tape_C.tail,by rfl⟩
  obtain ⟨r,hr⟩ := hvc
  rw [hr] at hv
  obtain ⟨hd,hc,ht,hw⟩ := r_prebatch h0 hs (by decide:395≤2456)
    (by decide:(1:ℕ)≠0) (by decide:2456+11110≤24310) hdb hcb hv
  have he':=r_transfer he ht
  rw [r_tape_C] at he'
  have hcs:2456+11110+r_C.length=13727:=by decide +kernel
  have hroom':r_room 1 (2456+11110+r_C.length):=by rw [hcs];unfold r_room;omega
  have h:=r_chain h0 hs (by decide:395≤2456+11110) hroom' hd (fun h => False.elim ((by decide:(1:ℕ)≠2) h))
    hc (r_stage_read h0 hs (by decide) he' (r_four (by decide) _)) r_verify_C
  rw [hcs] at h
  obtain ⟨hds,hcs,hts,_,hws⟩ := h
  refine ⟨hds,hcs,r_transfer he' hts,?_⟩
  rw [hws (by decide),hw,hwb (by decide),List.map_append,List.append_assoc]
  rfl
lemma r_CD {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a) :
    ∃ n:ℕ, 13727 ≤ n ∧ n≤129708 ∧
      r_book 2 (a n) r_TD ∧ r_clean (a n) ∧
      (a 1947).flatMap decimal=(a n).flatMap (fun y => decimal (decimal y).sum) ++
        (List.replicate 1111110 9++r_tape_E) ∧
      (a n).filter r_keep=(a 1947).filter r_keep ++
        (r_side r_B r_TA++r_side r_C r_TB++r_side r_D r_TC).map r_val:=by
  obtain ⟨hd,hc,he,hw⟩ := r_AB h0 hs
  have hv:=r_stage_nines h0 hs (by decide:1947≤13727) he
  have hz:r_tape_D=1 :: 0 :: r_tape_D.tail.tail:=by rfl
  rw [hz] at hv
  have hd':r_book 2 (a 13727) r_TC:=fun d hs ha =>
    hd d hs (Or.inr (ha.resolve_left (by decide)))
  obtain ⟨j,hj,hju,_,hdb,hcb,htb,hwb,hfull⟩ :=
    r_batch h0 hs (by decide:395≤13727) (by decide:(2:ℕ)≠0)
      (by decide:(1:ℕ)≠0) (by decide:13727+111111≤1300000) hd' hc hv
  have hf:r_full (a j):=by
    by_contra hn
    have:=hfull hn
    have hw:=r_budget_upper (a 13727)
    omega
  have he':=r_transfer he htb
  rw [r_tape_D] at he'
  have hlen:r_D.length=4870:=by decide +kernel
  have hroom:r_room 2 (j+r_D.length):=by rw [hlen];unfold r_room;omega
  obtain ⟨hdd,hcd,htd,_,hwd⟩ := r_chain h0 hs (by omega:395 ≤ j) hroom hdb
    (fun _ => hf) hcb (r_stage_read h0 hs (by omega) he' (r_four (by decide) _)) r_verify_D
  refine ⟨j+r_D.length,by omega,by omega,hdd,hcd,r_transfer he' htd,?_⟩
  simp only [hwd (by decide),hwb,hw,List.map_append,List.append_assoc]
def r_later:=r_side r_B r_TA++r_side r_C r_TB ++
  r_side r_D r_TC++r_side r_E r_TD
lemma r_complete {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a) :
    ∃ N:ℕ, 500000 ≤ N ∧ N≤1300000 ∧
      r_head (a N) 1 (10^89,0) ∧ r_clean (a N) ∧
      (a 1947).flatMap decimal =
        (a N).flatMap (fun y => decimal (decimal y).sum)++[5,0,0] ∧
      (a N).filter r_keep=(a 1947).filter r_keep++r_later.map r_val:=by
  obtain ⟨n,hn,hn',hd,hc,he,hw⟩ := r_CD h0 hs
  have hv:=r_stage_nines h0 hs (by omega:1947 ≤ n) he
  have hz:r_tape_E=2 :: 0 :: r_tape_E.tail.tail:=by rfl
  rw [hz] at hv
  have hd':r_book 3 (a n) r_TD:=fun d hs ha =>
    hd d hs (Or.inr (ha.resolve_left (by decide)))
  obtain ⟨j,hj,hju,hj2,hdb,hcb,htb,hwb,_⟩ :=
    r_batch h0 hs (by omega:395 ≤ n) (by decide:(3:ℕ)≠0)
      (by decide:(2:ℕ)≠0) (by omega:n+1111110≤1300000) hd' hc hv
  have he':=r_transfer he htb
  rw [r_tape_E] at he'
  have hlen:r_E.length=86:=by decide +kernel
  have hroom:r_room 3 (j+r_E.length):=by unfold r_room;omega
  obtain ⟨hdd,hcd,htd,_,hwd⟩ := r_chain h0 hs (by omega:395 ≤ j) hroom hdb
    (fun h => False.elim ((by decide:(3:ℕ)≠2) h)) hcb
    (r_stage_read h0 hs (by omega) he' (List.prefix_refl _)) r_verify_E
  refine ⟨j+r_E.length,by omega,by omega,?_,hcd,r_transfer he' htd,?_⟩
  · rw [←r_final_head]
    exact hdd 1 (by decide) (by decide)
  · simp only [hwd (by decide),hwb,hw,r_later,List.map_append,List.append_assoc]
lemma r_interval {a:ℕ → List ℕ}
    (hs:Steps a)
    (k:ℕ) (i j:ℕ) (hi:11 ≤ i) (hij:i < j)
    (mi:a (i+1)=a i++[10^k]) (hj:10^(k+1) ∉ a j)
    (hd:∀ x ∈ a j, (decimal x).count 0 < k∨(decimal x).sum=1) :
    ∃ z, a j=a (i+1)++z∧∀ x ∈ z, 0 < x∧(decimal x).count 0 < k:=by
  have f (t:ℕ) (ht:i+1 ≤ t) (hle:t ≤ j) :
      ∃ z, a t=a (i+1)++z∧∀ x ∈ z, 0 < x∧(decimal x).count 0 < k:=by
    induction t,ht using Nat.le_induction with
    | base => exact ⟨[], by simp⟩
    | succ n hn ih =>
      obtain ⟨z,hz,hz'⟩ := ih (by omega)
      obtain ⟨p,x,_,hx,ha⟩ := hs n (by omega)
      have hm:x ∈ a j:=f_history_mono hs (by omega) hle (by rw [ha];simp)
      have hu:(decimal x).count 0 < k:=by
        by_contra! hb
        obtain ⟨r,rfl⟩ := g_one x ((hd x hm).resolve_left (by omega))
        have hr:k ≤ r:=by simpa [word_ten,List.count_replicate] using hb
        have hlt:k < r:=by
          rcases lt_or_eq_of_le hr with h|rfl
          · exact h
          · exact (hx.1.2.1 (f_history_mono hs (by omega) hn (by rw [mi];simp))).elim
        apply hj
        rcases lt_or_eq_of_le (show k+1 ≤ r by omega) with h|h
        · apply f_history_mono hs (i:=n) (by omega) (by omega)
          exact hx.1.2.2.2 _ (Nat.pow_pos (by decide))
            (Nat.pow_lt_pow_right (by decide) h) (by rw [g_mark_sum,g_mark_sum])
        · rw [h]
          exact hm
      refine ⟨z++[x],by rw [ha,hz,List.append_assoc],?_⟩
      intro y hy
      rw [List.mem_append,List.mem_singleton] at hy
      rcases hy with hy|rfl
      · exact hz' y hy
      · exact ⟨hx.1.1,hu⟩
  exact f j hij le_rfl
lemma r_numeric (j k:ℕ) (hk:1 ≤ k) (hb:10000*(j+1)≤10^k) :
    let B:=(10^k-1)/9
    30*j < B ∧ j*(B+1)<((B-10^(k-1))/2)^2:=by
  intro B
  let t:=(B-10^(k-1))/2
  have h:=power_nine k
  have he:10^(k-1)*10=10^k:=by rw [←pow_succ,Nat.sub_add_cancel hk]
  have hl:21*j< t:=by unfold t B;omega
  have hu:B+1≤21*t:=by unfold t B;omega
  have ht:0< t:=by omega
  refine ⟨by unfold B;omega,?_⟩
  change j*(B+1) < t^2
  rw [pow_two]
  apply lt_of_le_of_lt (Nat.mul_le_mul_left j hu)
  rw [←mul_assoc,mul_comm j]
  exact Nat.mul_lt_mul_of_pos_right hl ht
lemma r_derive {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a)
    {N c p:ℕ} (hn:395 ≤ N)
    (hhead:r_head (a N) 1 (10^p,0))
    (hwords:∀ x ∈ a N, (decimal x).count 1≤30 ∧
      ((decimal x).count 0 < c∨(decimal x).sum=1))
    (k:ℕ) (hk:c ≤ k) (hu:k+1 < p) (hk':2≤ k)
    (hb:10000*(N+1)≤10^k)
    (i j:ℕ) (hi:11 ≤ i) (hij:i < j)
    (mi:a (i+1)=a i++[10^k]) (mj:a (j+1)=a j++[10^(k+1)]) :
    let B:=(10^k-1)/9
    let W:=(a j).flatMap decimal
    (∀ u:List ℕ, W=(a (i+1)).flatMap decimal++u →
      ∀ l r:List ℕ, u ≠ l++List.replicate k 0++r) ∧
    (7 ≤ k → W.count 1 < B ∧ j*(B+1)<((B-10^(k-1))/2)^2):=by
  have hj:10^(k+1) ∉ a j:=by
    obtain ⟨_,x,_,hx,ha⟩ := hs j (by omega)
    have he:=List.append_cancel_left (ha.symm.trans mj)
    rw [List.singleton_inj] at he
    rw [←he]
    exact hx.1.2.1
  have hl:j < N:=by
    by_contra! hle
    apply hj
    apply f_history_mono hs (by omega:11 ≤ N) hle
    exact hhead.2.2.2.2 _ (Nat.pow_pos (by decide))
      (by rw [show r_val (10^p,0)=10^p by simp [r_val]]
          exact Nat.pow_lt_pow_right (by decide) hu)
      (g_mark_sum _)
  have hd:=f_history_mono hs (by omega:11 ≤ j) hl.le
  obtain ⟨z,hz,hz'⟩ := r_interval hs k i j hi hij mi hj
    (fun y hy => (hwords y (hd hy)).2.imp_left (fun h => h.trans_le hk))
  dsimp only
  refine ⟨?_,?_⟩
  · intro u he
    rw [hz,List.flatMap_append] at he
    rw [← List.append_cancel_left he]
    exact g_flat (by omega) hz'
  · intro _
    have hw:=g_ones (a j) (fun y hy => (hwords y (hd hy)).1)
    rw [natural_length (first_follows h0 hs) (h0 0 (by decide)) j] at hw
    obtain ⟨ht,hw'⟩ := r_numeric N k (by omega) hb
    exact ⟨(hw.trans (Nat.mul_le_mul_left _ hl.le)).trans_lt ht,
      (Nat.mul_le_mul_right _ hl.le).trans_lt hw'⟩
lemma r_large {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a)
    (k:ℕ) (hk:21 ≤ k) (hu:k≤87)
    (i j:ℕ) (hi:11 ≤ i) (hij:i < j)
    (mi:a (i+1)=a i++[10^k]) (mj:a (j+1)=a j++[10^(k+1)]) :
    let B:=(10^k-1)/9
    let W:=(a j).flatMap decimal
    (∀ u:List ℕ, W=(a (i+1)).flatMap decimal++u →
      ∀ l r:List ℕ, u ≠ l++List.replicate k 0++r) ∧
    (7 ≤ k → W.count 1 < B ∧ j*(B+1)<((B-10^(k-1))/2)^2):=by
  obtain ⟨N,hN,hN',hhead,hclean,_⟩ := r_complete h0 hs
  have hbig:=Nat.pow_le_pow_right (by decide:0<10) hk
  exact r_derive h0 hs (by omega:395≤ N) hhead (c:=21) hclean
    k hk (by omega) (by omega) (by omega) i j hi hij mi mj
lemma r_TC_head:r_get r_TC 1=(10^22,0):=by
  rw [r_TC_key]
  decide +kernel
def r_notzero (e:ℕ × ℕ):Bool :=
  decide ((decimal e.1).count 0<9∨(e.2=0∧(decimal e.1).sum=1))
set_option maxHeartbeats 3000000 in
lemma r_notzero_early:r_early.all r_notzero=true:=by decide +kernel
set_option maxHeartbeats 3000000 in
lemma r_notzero_later :
    (r_side r_B r_TA++r_side r_C r_TB).all r_notzero=true:=by
  decide +kernel
lemma r_early_word {x:ℕ} {words:List (ℕ × ℕ)}
    (h:words.all r_notzero=true) (hx:x ∈ words.map r_val) :
    (decimal x).count 0<9∨(decimal x).sum=1:=by
  obtain ⟨⟨u,r⟩,hm,rfl⟩ := List.mem_map.mp hx
  have hw:=List.all_eq_true.mp h _ hm
  simp only [r_notzero,decide_eq_true_eq] at hw
  rw [r_sum,r_digits,List.count_append]
  simp [List.count_replicate]
  omega
lemma r_small_pure {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a)
    (n:ℕ) (hn:395 ≤ n) (hu:n≤13727) :
    ∀ x ∈ a n, ((decimal x).sum=9∨(decimal x).sum=99) →
      ((decimal x).count 0<9∨(decimal x).sum=1):=by
  induction n,hn using Nat.le_induction with
  | base =>
    rw [g_source395 h0 hs _ le_rfl,List.take_of_length_le g_size.le]
    intro y hy _
    have ht:=List.all_eq_true.mp r_data_safe y hy
    simp only [g_safe,decide_eq_true_eq] at ht
    exact ht.2.2.2
  | succ n hn ih =>
    obtain ⟨p,x,_,hx,ha⟩ := hs n (by omega)
    rw [ha]
    intro y hy he
    rw [List.mem_append,List.mem_singleton] at hy
    rcases hy with h|rfl
    · exact ih (by omega) _ h he
    have hp:∃ z, p=9 :: z ∧ z.head? ≠ some 0:=by
      obtain ⟨z,hz,hz'⟩ := hx.1.2.2.1
      rcases he with h|h
      · rw [h,show decimal 9=[9] by decide] at hz
        exact ⟨z,hz,hz'⟩
      · rw [h,show decimal 99=[9,9] by decide] at hz
        exact ⟨9 :: z,hz,by simp⟩
    exact Or.inl (g_nine_step hx
      (by rw [(f_length h0 hs n (by omega)).1];omega) hp).2.2.1
lemma r_middle {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a)
    (k:ℕ) (hk:9 ≤ k) (hu:k≤20)
    (i j:ℕ) (hi:11 ≤ i) (hij:i < j)
    (mi:a (i+1)=a i++[10^k]) (mj:a (j+1)=a j++[10^(k+1)]) :
    let B:=(10^k-1)/9
    let W:=(a j).flatMap decimal
    (∀ u:List ℕ, W=(a (i+1)).flatMap decimal++u →
      ∀ l r:List ℕ, u ≠ l++List.replicate k 0++r) ∧
    (7 ≤ k → W.count 1 < B ∧ j*(B+1)<((B-10^(k-1))/2)^2):=by
  obtain ⟨hd,hc,_,hw⟩ := r_AB h0 hs
  have hh:=hd 1 (by decide) (by decide)
  rw [r_TC_head] at hh
  have hg:∀ x ∈ a 13727, (decimal x).count 1≤30 ∧
      ((decimal x).count 0<9∨(decimal x).sum=1):=by
    intro x hx
    refine ⟨(hc x hx).1,?_⟩
    by_cases hp:(decimal x).sum=9∨(decimal x).sum=99
    · exact r_small_pure h0 hs 13727 (by decide) le_rfl x hx hp
    have hm:x∈(a 13727).filter r_keep :=
      List.mem_filter.mpr ⟨hx,by simp only [r_keep,Bool.and_eq_true,bne_iff_ne];tauto⟩
    rw [hw,List.mem_append,List.mem_filter] at hm
    rcases hm with ⟨hm,_⟩|hm
    · rw [(r_early_init h0 hs).1,List.mem_append] at hm
      rcases hm with hm|hm
      · have ht:=List.all_eq_true.mp r_data_safe x hm
        simp only [g_safe,decide_eq_true_eq] at ht
        exact ht.2.2.2
      · exact r_early_word r_notzero_early hm
    · exact r_early_word r_notzero_later hm
  have hbig:=Nat.pow_le_pow_right (by decide:0<10) hk
  exact r_derive h0 hs (by decide:395≤13727) hh hg
    k hk (by omega) (by omega) (by omega) i j hi hij mi mj
lemma f_guard_87 {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a)
    (k:ℕ) (hk:2 ≤ k) (hu:k≤87)
    (i j:ℕ) (hi:11 ≤ i) (hij:i < j)
    (mi:a (i+1)=a i++[10^k]) (mj:a (j+1)=a j++[10^(k+1)]) :
    let B:=(10^k-1)/9
    let W:=(a j).flatMap decimal
    (∀ u:List ℕ, W=(a (i+1)).flatMap decimal++u →
      ∀ l r:List ℕ, u ≠ l++List.replicate k 0++r) ∧
    (7 ≤ k → W.count 1 < B ∧ j*(B+1)<((B-10^(k-1))/2)^2):=by
  by_cases h:k≤6
  · exact g_small h0 hs k hk h i j hi hij mi mj
  by_cases h':k≤8
  · exact g_medium h0 hs k (by omega) h' i j hi hij mi mj
  by_cases h'':k≤20
  · exact r_middle h0 hs k (by omega) h'' i j hi hij mi mj
  exact r_large h0 hs k (by omega) hu i j hi hij mi mj
def r_width (e:ℕ × ℕ):ℕ:=(decimal e.1).length + e.2
lemma r_fl_width (es:List (ℕ × ℕ)) :
    ((es.map r_val).flatMap decimal).length=(es.map r_width).sum:=by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons,List.flatMap_cons,List.length_append,ih,List.map_cons,List.sum_cons,
      r_digits e.1 e.2,List.length_append,List.length_replicate]
    rfl
lemma r_suffix {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a)
    {k:ℕ} (hk:k≤1947) (hl:395 ≤ k) {z r:List ℕ}
    (h:(a 1947).flatMap decimal=z++r)
    (hw:(((r_early.drop (k-395)).map r_width).sum) ≤ r.length) :
    z <+: (a k).flatMap decimal:=by
  have he:a 1947=a k++(a 1947).drop k:=by
    rw [g_read h0 hs k 1947 hk,List.take_append_drop]
  have hf:=(prior (first_follows h0 hs) hk).flatMap decimal
  apply segment_order (show z <+: (a 1947).flatMap decimal by rw [h];exact List.prefix_append _ _) hf
  have hg:(((a 1947).drop k).flatMap decimal).length ≤ r.length:=by
    rw [(r_early_init h0 hs).1,List.drop_append,List.drop_eq_nil_of_le (by rw [g_size];exact hl),List.nil_append,
      g_size,←List.map_drop,r_fl_width]
    exact hw
  have hh:=congrArg List.length h
  have hh':=congrArg (fun t:List ℕ => (t.flatMap decimal).length) he
  rw [List.flatMap_append,List.length_append] at hh'
  rw [List.length_append] at hh
  omega
lemma r_segment {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a)
    {n m i:ℕ} {D:List (ℕ × ℕ × ℕ)} {ss q:List ℕ} (hn:395 ≤ n)
    (hroom:r_room m (n+ss.length)) (hd:r_book m (a n) D)
    (hf:m=2 → r_full (a n)) (hsafe:r_clean (a n))
    (hread:g_tape (a n) (ss.flatMap decimal++q))
    (hv:r_verify m q ss D=true) (hi:i ≤ ss.length) :
    r_book m (a (n+i)) ((ss.take i).foldl (r_update m) D) ∧
    (a (n+i)).flatMap (fun y => decimal (decimal y).sum) =
      (a n).flatMap (fun y => decimal (decimal y).sum)++(ss.take i).flatMap decimal:=by
  have hw:=((r_verify_join m q (ss.take i) (ss.drop i) D).mp
    (by rw [List.take_append_drop];exact hv)).1
  have ht:g_tape (a n)
      ((ss.take i).flatMap decimal++((ss.drop i).flatMap decimal++q)):=by
    rw [←List.append_assoc,←List.flatMap_append,List.take_append_drop]
    exact hread
  have h:=r_chain h0 hs hn (r_room_le hroom (Nat.add_le_add_left ((List.length_take_le i ss).trans hi) n))
    hd hf hsafe ht hw
  rw [List.length_take,min_eq_left hi] at h
  exact ⟨h.1,h.2.2.1⟩
lemma r_20 {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a):a 1913=a 1912++[10^20]:=by
  have hh:(g_data++r_early.map r_val)[1912]! = 10^20:=by decide +kernel
  have hl:1912<(a 1947).length:=by rw [(f_length h0 hs _ (by decide)).1];decide
  rw [←(r_early_init h0 hs).1,List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hl,
    Option.getD_some] at hh
  rw [g_read h0 hs 1913 1947 (by decide),g_read h0 hs 1912 1947 (by decide),
    show 1913=1912+1 by rfl,List.take_add_one,List.getElem?_eq_getElem hl,hh]
  rfl
set_option maxHeartbeats 3000000 in
lemma r_head_21b :
    r_get ((r_B.take 425).foldl (r_update 1) r_TA) 1=(10^21,0):=by
  decide +kernel
set_option maxHeartbeats 3000000 in
lemma r_head_21c :
    r_get ((r_C.take 18).foldl (r_update 1) r_TB) 1=(10^22,0):=by
  decide +kernel
set_option maxHeartbeats 3000000 in
lemma r_head_74d :
    r_get ((r_D.take 2763).foldl (r_update 2) r_TC) 1=(10^75,0):=by
  rw [r_TC_key]
  decide +kernel
set_option maxHeartbeats 3000000 in
lemma r_width_21c :
    ((r_early.drop (405-395)).map r_width).sum ≤
      ((r_C.drop 18).flatMap decimal++(List.replicate 111111 9++r_tape_D)).length:=by
  simp only [r_tape_D,r_tape_E,List.length_append,List.length_replicate]
  decide +kernel
set_option maxHeartbeats 3000000 in
lemma r_width_74d :
    ((r_early.drop (1470-395)).map r_width).sum ≤
      ((r_D.drop 2763).flatMap decimal++(List.replicate 1111110 9++r_tape_E)).length:=by
  simp only [r_tape_E,List.length_append,List.length_replicate]
  decide +kernel
set_option maxHeartbeats 3000000 in
lemma r_cut_pre {l t z:List ℕ} {words p:List ℕ} (i:ℕ)
    (he:l=t++(words.flatMap decimal++p))
    (hz:z=t++(words.take i).flatMap decimal) :
    l=z++((words.drop i).flatMap decimal++p):=by
  rw [he,hz,List.append_assoc,←List.append_assoc _ ((words.drop i).flatMap decimal),
    ←List.flatMap_append,List.take_append_drop]
set_option maxHeartbeats 3000000 in
lemma r_21 {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a) :
    r_head (a 2372) 1 (10^21,0) ∧ r_head (a 13584) 1 (10^22,0) ∧
    (a 13584).flatMap (fun y => decimal (decimal y).sum) <+: (a 405).flatMap decimal:=by
  obtain ⟨_,hda,hca,ha⟩ := r_early_init h0 hs
  have hda':r_book 1 (a 1947) r_TA:=fun d hd _ => hda d hd (Or.inl rfl)
  rw [r_tape_B] at ha
  have hbs:1947+r_B.length=2456:=by decide +kernel
  have hroom:r_room 1 (1947+r_B.length):=by rw [hbs];unfold r_room;omega
  have hnf:(1:ℕ)=2 → r_full (a 1947):=fun h => False.elim ((by decide:(1:ℕ)≠2) h)
  have hr:=r_stage_read h0 hs le_rfl ha (r_four (by decide) _)
  have hba:=r_segment h0 hs (by decide:395≤1947) hroom hda' hnf hca hr
    r_verify_B (by decide +kernel:425≤ r_B.length)
  have hb:=r_chain h0 hs (by decide:395≤1947) hroom hda' hnf hca hr r_verify_B
  rw [hbs] at hb
  obtain ⟨hdb,hcb,htb,_,_⟩ := hb
  have he:=r_transfer ha htb
  have hv:=r_stage_nines h0 hs (by decide:1947≤2456) he
  have hvc:r_tape_C=1 :: r_tape_C.tail:=by rfl
  rw [hvc] at hv
  obtain ⟨hd,hc,ht,_⟩ := r_prebatch h0 hs (by decide:395≤2456)
    (by decide:(1:ℕ)≠0) (by decide:2456+11110≤24310) hdb hcb hv
  have he':=r_transfer he ht
  rw [r_tape_C] at he'
  have hcs:2456+11110+r_C.length=13727:=by decide +kernel
  have hroom':r_room 1 (2456+11110+r_C.length):=by rw [hcs];unfold r_room;omega
  have h:=r_segment h0 hs (by decide:395≤2456+11110) hroom' hd
    (fun h => False.elim ((by decide:(1:ℕ)≠2) h)) hc
    (r_stage_read h0 hs (by decide) he' (r_four (by decide) _)) r_verify_C
    (by decide +kernel:18≤ r_C.length)
  have hb':=hba.1 1 (by decide) (by decide)
  have hc':=h.1 1 (by decide) (by decide)
  rw [r_head_21b] at hb'
  rw [←r_TB,r_head_21c] at hc'
  exact ⟨hb',hc',r_suffix h0 hs (by decide:405≤1947) (by decide)
    (r_cut_pre 18 he' h.2) r_width_21c⟩
set_option maxHeartbeats 3000000 in
lemma r_74 {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a) :
    ∃ n:ℕ, 13727 ≤ n ∧ n≤127601 ∧ r_head (a n) 1 (10^75,0) ∧
      (a n).flatMap (fun y => decimal (decimal y).sum) <+: (a 1470).flatMap decimal:=by
  obtain ⟨hd,hc,he,_⟩ := r_AB h0 hs
  have hv:=r_stage_nines h0 hs (by decide:1947≤13727) he
  have hz:r_tape_D=1 :: 0 :: r_tape_D.tail.tail:=by rfl
  rw [hz] at hv
  have hd':r_book 2 (a 13727) r_TC:=fun d hs ha =>
    hd d hs (Or.inr (ha.resolve_left (by decide)))
  obtain ⟨j,hj,hju,_,hdb,hcb,htb,_,hfull⟩ :=
    r_batch h0 hs (by decide:395≤13727) (by decide:(2:ℕ)≠0)
      (by decide:(1:ℕ)≠0) (by decide:13727+111111≤1300000) hd' hc hv
  have hf:r_full (a j):=by
    by_contra hn
    have:=hfull hn
    have hw:=r_budget_upper (a 13727)
    omega
  have he':=r_transfer he htb
  rw [r_tape_D] at he'
  have hlen:r_D.length=4870:=by decide +kernel
  have hroom:r_room 2 (j+r_D.length):=by rw [hlen];unfold r_room;omega
  have h:=r_segment h0 hs (by omega:395 ≤ j) hroom hdb
    (fun _ => hf) hcb (r_stage_read h0 hs (by omega) he' (r_four (by decide) _)) r_verify_D
    (by omega:2763≤ r_D.length)
  have hd'':=h.1 1 (by decide) (by decide)
  rw [r_head_74d] at hd''
  exact ⟨j+2763,by omega,by omega,hd'',r_suffix h0 hs (by decide:1470≤1947) (by decide)
    (r_cut_pre 2763 he' h.2) r_width_74d⟩

/-! Refined estimates from the short prefix -/
def sideGap:List ℕ → Bool
  | d :: 0 :: 0 :: _ => d != 0
  | _ => false
def sideTwo:List ℕ → ℕ
  | [] => 0
  | d :: ds => (if d == 2 && (ds.isEmpty || sideGap ds) then 1 else 0) + sideTwo ds
def sideOther:List ℕ → ℕ
  | [] => 0
  | d :: ds => (if d == 9 || (d == 0 && ds.head? == some 0) then 0 else 1) + sideOther ds
def sideNine:List ℕ → ℕ
  | [] => 0
  | d :: ds => (if d == 9 && ds.head? != some 9 then 1 else 0) + sideNine ds
def sideWeight (ds:List ℕ):ℕ × ℕ × ℕ :=
  (sideTwo ds+(sideGap ds).toNat, sideOther ds, sideNine ds)
def sideTotal {α:Type} (f:α → ℕ × ℕ × ℕ):List α → ℕ × ℕ × ℕ
  | [] => (0,0,0)
  | d :: ds => f d + sideTotal f ds
def sideShort (p:ℕ × ℕ):List ℕ :=
  decimal p.1++(if p.2 == 0 then [] else [9])
lemma s_gap_suffix (xs:List ℕ) (n:ℕ) :
    sideGap (xs++9 :: List.replicate n 9)=sideGap (xs++[9]):=by
  rcases xs with _ | ⟨a,_ | ⟨b,_ | ⟨c,xs⟩⟩⟩
  · cases n <;> simp [sideGap,List.replicate_succ]
  · simp [sideGap]
  · cases b <;> simp [sideGap]
  · cases b <;> cases c <;> simp [sideGap]
lemma s_suffix (xs:List ℕ) (n:ℕ) :
    let ys:=xs++9 :: List.replicate n 9
    let zs:=xs++[9]
    sideTwo ys=sideTwo zs ∧ sideOther ys=sideOther zs ∧ sideNine ys=sideNine zs:=by
  induction xs with
  | nil =>
    induction n with
    | zero => simp
    | succ n ih =>
      dsimp only [List.nil_append] at ih ⊢
      rw [List.replicate_succ]
      exact ⟨by simpa [sideTwo] using ih.1, by simpa [sideOther] using ih.2.1,
        by simpa [sideNine] using ih.2.2⟩
  | cons a xs ih =>
    dsimp only [List.cons_append] at ih ⊢
    have hh:(xs++9 :: List.replicate n 9).head?=(xs++[9]).head?:=by cases xs <;> rfl
    simp only [sideTwo,sideOther,sideNine,ih.1,ih.2.1,ih.2.2,hh,s_gap_suffix]
    cases xs <;> simp
lemma sideShort_ok (p:ℕ × ℕ) :
    sideWeight (decimal (r_val p))=sideWeight (sideShort p):=by
  rcases p with ⟨a,_ | n⟩
  · simp [r_digits,sideShort]
  · obtain ⟨h1,h2,h3⟩ := s_suffix (decimal a) n
    simp only [r_digits,sideShort,List.replicate_succ,sideWeight,h1,h2,h3,s_gap_suffix]
    simp
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
def sideEval (xs:List (ℕ × ℕ)):ℕ × ℕ × ℕ:=sideTotal (fun e => sideWeight (sideShort e)) xs
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
lemma s_B:sideEval (r_side r_B r_TA)=(21,389,79):=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
lemma s_C:sideEval (r_side r_C r_TB)=(25,355,54):=by decide +kernel
lemma sideTotal_append {α:Type} (f:α → ℕ × ℕ × ℕ) (xs ys:List α) :
    sideTotal f (xs++ys)=sideTotal f xs + sideTotal f ys:=by
  induction xs with
  | nil => simp [sideTotal]
  | cons a xs ih => simp only [List.cons_append,sideTotal,ih,add_assoc]
lemma s_apply (xs ys:List ℕ) (D:List (ℕ × ℕ × ℕ)) :
    r_side (xs++ys) D=r_side xs D++r_side ys (xs.foldl (r_update 2) D):=by
  induction xs generalizing D with
  | nil => rfl
  | cons x xs ih =>
    by_cases h:x=9
    · subst x
      simp only [List.cons_append,r_side,List.foldl_cons,r_update,ne_eq,OfNat.ofNat_ne_zero,
        not_false_eq_true,and_self,if_true,ih]
    · simp only [List.cons_append,r_side,List.foldl_cons,r_update,h,and_false,if_false,ih]
lemma s_add (i j:ℕ) (D:List (ℕ × ℕ × ℕ))
    (h:(r_D.take i).foldl (r_update 2) r_key=D) :
    sideEval (r_side (r_D.take (i+j)) r_key)=
    sideEval (r_side (r_D.take i) r_key)+sideEval (r_side ((r_D.drop i).take j) D):=by
  unfold sideEval
  rw [List.take_add,s_apply,h,sideTotal_append]
lemma s_piece (i j k:ℕ) (D:List (ℕ × ℕ × ℕ)) (x y:ℕ × ℕ × ℕ)
    (a:i+j=k) (b:(r_D.take i).foldl (r_update 2) r_key=D)
    (c:sideEval (r_side (r_D.take i) r_key)=x)
    (d:sideEval (r_side ((r_D.drop i).take j) D)=y) :
    sideEval (r_side (r_D.take k) r_key)=x+y:=by
  rw [←a,s_add i j D b,c,d]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
lemma s_ck0:sideEval (r_side (r_D.take 1218) r_key)=(168,3665,869):=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
lemma s_ck1:sideEval (r_side ((r_D.drop 1218).take 1218) r_state_1218)=(231,4194,835):=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
lemma s_ck2:sideEval (r_side ((r_D.drop 2436).take 1218) r_state_2436)=(176,3125,680):=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
lemma s_ck3:sideEval (r_side ((r_D.drop 3654).take 1216) r_state_3654)=(70,1529,294):=by decide +kernel
lemma s_D:sideEval (r_side r_D r_TC)=(645,12513,2678):=by
  have h₁:=s_piece 1218 1218 2436 _ _ _ rfl r_checkpoint_1218 s_ck0 s_ck1
  have h₂:=s_piece 2436 1218 3654 _ _ _ rfl r_checkpoint_2436 h₁ s_ck2
  have h₃:=s_piece 3654 1216 4870 _ _ _ rfl r_checkpoint_3654 h₂ s_ck3
  rw [List.take_of_length_le (by decide +kernel:r_D.length≤4870)] at h₃
  rw [r_TC_key]
  exact h₃
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
lemma s_E:sideEval (r_side r_E r_TD)=(16,326,46):=by
  rw [r_TD_key]
  decide +kernel
def sideKeep (p:ℕ × ℕ):Bool :=
  let s:=(decimal p.1).sum+9 * p.2
  s != 9 && s != 99
lemma sideKeep_ok (p:ℕ × ℕ):r_keep (r_val p)=sideKeep p:=by
  rcases p with ⟨a,r⟩
  simp [sideKeep,r_keep,r_sum]
lemma sideTotal_map (xs:List (ℕ × ℕ)) :
    sideTotal (fun x => sideWeight (decimal x)) (xs.map r_val)=sideEval xs:=by
  unfold sideEval
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons,sideTotal,ih,sideShort_ok]
lemma s_filter_map (xs:List (ℕ × ℕ)) :
    (xs.map r_val).filter r_keep=(xs.filter sideKeep).map r_val:=by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons,List.filter_cons,sideKeep_ok,ih]
    split <;> rfl
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16384 in
lemma s_data:sideTotal (fun x => sideWeight (decimal x)) (g_data.filter r_keep)=(37,422,65) :=
  by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16384 in
lemma s_early:sideEval (r_early.filter sideKeep)=(63,964,180):=by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16384 in
lemma s_data_all:sideTotal (fun x => sideWeight (decimal x)) g_data=(76,1119,68) :=
  by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16384 in
lemma s_early_all:sideEval r_early=(428,7130,182):=by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16384 in
lemma s_seed {xs ys:List ℕ} (he:xs=g_data++r_early.map r_val)
    (hs:ys.filter r_keep=xs.filter r_keep ++
      (r_side r_B r_TA++r_side r_C r_TB++r_side r_D r_TC ++
       r_side r_E r_TD).map r_val) :
    sideTotal (fun x => sideWeight (decimal x)) (ys.filter r_keep)=(807,14969,3102) ∧
    sideTotal (fun x => sideWeight (decimal x)) xs=(504,8249,250):=by
  constructor
  · rw [hs,he,List.filter_append,s_filter_map]
    simp only [List.map_append,sideTotal_append,sideTotal_map,s_data,s_early,
      s_B,s_C,s_D,s_E]
    rfl
  · rw [he,sideTotal_append,sideTotal_map,s_data_all,s_early_all]
    rfl
def sideFields:List ℕ → ℕ × ℕ
  | [] => (1,0)
  | d :: ds =>
    let t:=sideFields ds
    if d == 0 then (10*t.1,t.2) else (1,(d*t.1+8)/9+t.2)
lemma s_fields_nines (ds:List ℕ) (r:ℕ) :
    sideFields (ds++List.replicate r 9)=((sideFields ds).1,(sideFields ds).2+r):=by
  induction ds with
  | nil =>
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [List.nil_append,List.replicate_succ,sideFields]
      simp only [List.nil_append,sideFields] at ih
      simp [sideFields,ih,Nat.add_comm]
  | cons d ds ih =>
    simp only [List.cons_append,sideFields,ih]
    split <;> simp [Nat.add_assoc]
def sideSize (ds:List ℕ):ℕ × ℕ × ℕ × ℕ :=
  (ds.length,ds.countP (· != 0),ds.countP (· != 9),(sideFields ds).2)
def sideStats (xs:List ℕ):ℕ × ℕ × ℕ × ℕ :=
  (xs.map (fun x => sideSize (decimal x))).sum
def sideBrief (p:ℕ × ℕ):ℕ × ℕ × ℕ × ℕ :=
  let s:=sideSize (decimal p.1)
  (s.1+p.2,s.2.1+p.2,s.2.2.1,s.2.2.2+p.2)
lemma s_brief (p:ℕ × ℕ):sideSize (decimal (r_val p))=sideBrief p:=by
  rcases p with ⟨a,r⟩
  simp only [r_digits,sideBrief,sideSize,List.length_append,List.length_replicate,
    List.countP_append,s_fields_nines]
  simp [List.countP_replicate]
lemma s_stats_width (xs:List ℕ):(sideStats xs).1=(xs.flatMap decimal).length:=by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,←ih]
    simp only [sideStats,List.map_cons,List.sum_cons]
    rfl
lemma s_stats_prefix {xs:List ℕ} (he:xs=g_data++r_early.map r_val)
    (k:ℕ) (hk:g_data.length ≤ k) :
    sideStats (xs.take k) =
      sideStats g_data+(((r_early.take (k-g_data.length)).map sideBrief).sum):=by
  rw [he,List.take_append,List.take_of_length_le hk,←List.map_take]
  simp only [sideStats,List.map_append,List.sum_append,List.map_map,Function.comp_def,s_brief]
def sideSmall (ds:List ℕ):Bool:=(ds.sum != 99) && (ds.sum != 9 || decide (ds.length≤6))
def sideSmallShort (p:ℕ × ℕ):Bool :=
  let d:=(decimal p.1).sum+9*p.2
  d != 99 && (d != 9 || decide ((decimal p.1).length+p.2≤6))
lemma s_small_short (p:ℕ × ℕ):sideSmall (decimal (r_val p))=sideSmallShort p:=by
  rcases p with ⟨a,r⟩
  simp only [sideSmall,sideSmallShort,r_sum]
  rw [r_digits,List.length_append,List.length_replicate]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16384 in
lemma s_data_size:sideStats g_data=(2949,2710,1187,123463684):=by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16384 in
lemma s_data_332:sideStats (g_data.take 332)=(2371,2182,964,12349504):=by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16384 in
lemma s_pre_405:((r_early.take 10).map sideBrief).sum=(11145,11135,34,11273):=by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16384 in
lemma s_pre_443:((r_early.take 48).map sideBrief).sum=(11326,11258,182,123333346010) :=
  by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16384 in
lemma s_pre_1470:((r_early.take 1075).map sideBrief).sum=(128009,126442,5712,1234444608609) :=
  by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16384 in
lemma s_pre_1913:((r_early.take 1518).map sideBrief).sum=(130948,128772,7571,12345679012222799208) :=
  by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16384 in
lemma s_data_small:g_data.all (fun x => sideSmall (decimal x))=true:=by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16384 in
lemma s_early_small:r_early.all sideSmallShort=true:=by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16384 in
lemma s_mem_8:10^8 ∈ g_data.take 332:=by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16384 in
lemma s_mem_12:(10^12,0) ∈ r_early.take 48:=by decide +kernel
lemma s_take {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a)
    {j k:ℕ} (hj:19 ≤ j) (hk:j ≤ k):(a k).take j=a j:=by
  induction k,hk using Nat.le_induction with
  | base => exact List.take_of_length_le (f_length h0 hs j hj).1.le
  | succ k hk ih =>
    obtain ⟨_,_,_,_,he⟩ := hs k (by omega)
    rw [he,List.take_append_of_le_length,ih]
    rw [(f_length h0 hs k (by omega)).1]
    exact hk
lemma s_prefix_stats {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a) :
    10^8 ∈ a 332∧10^12 ∈ a 443 ∧
    ((a 332).flatMap decimal).length=2371 ∧
    ((a 443).flatMap decimal).length=14275 ∧
    ((a 1913).flatMap decimal).length=133897 ∧
    sideStats (a 405)=(14094,13845,1221,123474957) ∧
    sideStats (a 1470)=(130958,129152,6899,1234568072293) ∧
    (a 1947).all (fun x => sideSmall (decimal x))=true:=by
  have he:=(r_early_init h0 hs).1
  have hlen:g_data.length=395:=by decide +kernel
  have ha:a 332=g_data.take 332:=by
    rw [←s_take h0 hs (by decide:19≤332) (by decide:332≤1947),
      he,List.take_append_of_le_length (by omega)]
  have hb:a 443=g_data++(r_early.take 48).map r_val:=by
    rw [←s_take h0 hs (by decide:19≤443) (by decide:443≤1947),
      he,List.take_append,List.take_of_length_le (by omega),hlen,←List.map_take]
  have hstats (n:ℕ) (h:395 ≤ n) (h':n≤1947) :
      sideStats (a n)=(2949,2710,1187,123463684) +
        (((r_early.take (n-395)).map sideBrief).sum):=by
    rw [←s_take h0 hs (by omega) h',s_stats_prefix he n (by omega),hlen,s_data_size]
  refine ⟨ha ▸ s_mem_8,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hb]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨(10^12,0),s_mem_12,by decide +kernel⟩)
  · rw [ha,←s_stats_width,s_data_332]
  · rw [←s_stats_width,hstats 443 (by decide) (by decide),show 443-395=48 by rfl,s_pre_443]
    rfl
  · rw [←s_stats_width,hstats 1913 (by decide) (by decide),show 1913-395=1518 by rfl,s_pre_1913]
    rfl
  · rw [hstats 405 (by decide) (by decide),show 405-395=10 by rfl,s_pre_405]
    rfl
  · rw [hstats 1470 (by decide) (by decide),show 1470-395=1075 by rfl,s_pre_1470]
    rfl
  · rw [he,List.all_append,s_data_small,List.all_map]
    simp only [Function.comp_def,s_small_short,s_early_small]
    rfl

/-! The two nested read positions -/
lemma c_data_width:(g_data.flatMap decimal).length=2949:=by
  rw [←s_stats_width,s_data_size]
lemma c_pure_head :
    g_data.all (fun x => r_keep x || decide ((decimal x).length≤9))=true:=by
  decide +kernel
set_option maxHeartbeats 3000000 in
lemma c_first_width:(r_early.map r_width).sum=1242357:=by decide +kernel
set_option maxHeartbeats 3000000 in
lemma c_extra_width :
    ((r_side r_B r_TA++r_side (r_C.take 18) r_TB).map r_width).sum =
      122225461:=by decide +kernel
lemma c_partial_bits {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a) :
    (a 13584).filter r_keep =
      (a 1947).filter r_keep ++
      (r_side r_B r_TA++r_side (r_C.take 18) r_TB).map r_val:=by
  obtain ⟨_,hda,hca,ha⟩ := r_early_init h0 hs
  have hda':r_book 1 (a 1947) r_TA:=fun d hd _ => hda d hd (Or.inl rfl)
  rw [r_tape_B] at ha
  have hbs:1947+r_B.length=2456:=by decide +kernel
  have hroom:r_room 1 (1947+r_B.length):=by rw [hbs];unfold r_room;omega
  have hnf:(1:ℕ)=2 → r_full (a 1947):=fun h => False.elim ((by decide:(1:ℕ)≠2) h)
  have hr:=r_stage_read h0 hs le_rfl ha (r_four (by decide) _)
  have hb:=r_chain h0 hs (by decide:395≤1947) hroom hda' hnf hca hr r_verify_B
  rw [hbs] at hb
  obtain ⟨hdb,hcb,htb,_,hwb⟩ := hb
  have he:=r_transfer ha htb
  have hv:=r_stage_nines h0 hs (by decide:1947≤2456) he
  have hvc:r_tape_C=1 :: r_tape_C.tail:=by rfl
  rw [hvc] at hv
  obtain ⟨hd,hc,ht,hw⟩ := r_prebatch h0 hs (by decide:395≤2456)
    (by decide:(1:ℕ)≠0) (by decide:2456+11110≤24310) hdb hcb hv
  have he':=r_transfer he ht
  rw [r_tape_C] at he'
  have hroom':r_room 1 (2456+11110+(r_C.take 18).length):=by
    rw [List.length_take,min_eq_left (by decide +kernel:18≤ r_C.length)]
    unfold r_room
    omega
  have hv':=((r_verify_join 1 [9,9,9,9] (r_C.take 18) (r_C.drop 18) r_TB).mp
    (by rw [List.take_append_drop];exact r_verify_C)).1
  have ht':=r_stage_read h0 hs (by decide) he' (r_four (by decide) _)
  have ht'':g_tape (a (2456+11110)) ((r_C.take 18).flatMap decimal ++
      ((r_C.drop 18).flatMap decimal++[9,9,9,9])):=by
    rw [←List.append_assoc,←List.flatMap_append,List.take_append_drop]
    exact ht'
  have h:=r_chain h0 hs (by decide:395≤2456+11110) hroom' hd
    (fun h => False.elim ((by decide:(1:ℕ)≠2) h)) hc ht'' hv'
  rw [show 2456+11110+(r_C.take 18).length=13584 by decide +kernel] at h
  rw [h.2.2.2.2 (by decide),hw,hwb (by decide),List.map_append,List.append_assoc]
  rfl
lemma c_nine_width {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a) (n:ℕ) (hn:395 ≤ n) (hu:n≤13584) :
    ∀ x ∈ a n, r_keep x=false→(decimal x).length≤9:=by
  induction n,hn using Nat.le_induction with
  | base =>
    rw [g_source395 h0 hs _ le_rfl,List.take_of_length_le g_size.le]
    intro x hx hh
    have h:=List.all_eq_true.mp c_pure_head x hx
    simpa [hh] using h
  | succ n hn ih =>
    obtain ⟨p,x,_,hx,ha⟩ := hs n (by omega)
    rw [ha]
    intro y hy he
    rw [List.mem_append,List.mem_singleton] at hy
    rcases hy with hy|rfl
    · exact ih (by omega) _ hy he
    have h9:(decimal y).sum=9∨(decimal y).sum=99:=by
      simp [r_keep] at he
      tauto
    have hp:∃ z, p=9 :: z ∧ z.head? ≠ some 0:=by
      obtain ⟨z,hz,hz'⟩ := hx.1.2.2.1
      rcases h9 with h|h
      · rw [h,show decimal 9=[9] by decide] at hz
        exact ⟨z,hz,hz'⟩
      · rw [h,show decimal 99=[9,9] by decide] at hz
        exact ⟨9 :: z,hz,by simp⟩
    exact decimal_len (g_nine_step hx
      (by rw [(f_length h0 hs n (by omega)).1];omega) hp).2.1
lemma c_partition_width {xs:List ℕ}
    (h:∀ x ∈ xs, r_keep x=false→(decimal x).length≤9) :
    (xs.flatMap decimal).length≤((xs.filter r_keep).flatMap decimal).length+9*xs.length:=by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hw:=h x (by simp)
    have ht:=ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    cases he:r_keep x with
    | false =>
      have hl:=hw he
      simp only [List.filter_cons,he,Bool.false_eq_true,if_false,List.flatMap_cons,
        List.length_append,List.length_cons]
      omega
    | true =>
      simp only [List.filter_cons,he,if_true,List.flatMap_cons,List.length_append,List.length_cons]
      omega
lemma c_width_21 {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a) :
    (W a 13584).length≤123593023:=by
  have h:=c_partition_width (c_nine_width h0 hs 13584 (by decide) le_rfl)
  rw [(f_length h0 hs 13584 (by decide)).1,c_partial_bits h0 hs,List.flatMap_append,
    List.length_append,r_fl_width,c_extra_width] at h
  have hv:((a 1947).flatMap decimal).length=1245306:=by
    rw [(r_early_init h0 hs).1,List.flatMap_append,List.length_append,c_data_width,
      r_fl_width,c_first_width]
  have hw:(((a 1947).filter r_keep).flatMap decimal).length ≤
      ((a 1947).flatMap decimal).length :=
    ((List.filter_sublist).flatMap decimal).length_le
  unfold W
  omega
lemma c_sum_pre {v w:List ℕ} (h:v <+: w):v.sum ≤ w.sum:=by
  obtain ⟨u,hu⟩ := h
  rw [←hu,List.sum_append]
  omega
lemma c_ds_term {x:ℕ} {xs:List ℕ} (h:x ∈ xs) :
    (decimal x).sum≤(xs.flatMap decimal).sum:=by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rw [List.flatMap_cons,List.sum_append]
    rcases List.mem_cons.mp h with rfl|hx
    · omega
    · exact (ih hx).trans (Nat.le_add_left _ _)
lemma c_token_sum {b:ℕ} {xs:List ℕ}
    (h:∀ x ∈ xs, nonzeros (decimal (decimal x).sum) ≤ b) :
    (xs.flatMap (fun y => decimal (decimal y).sum)).sum≤9*b*xs.length:=by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hl:=h x (by simp)
    have hw:=(write_word_stats (decimal (decimal x).sum)
      (fun _ hd => Nat.digits_lt_base (by decide:1<10) (List.mem_reverse.mp hd))).2.2.2.2
    have ht:=ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [List.flatMap_cons,List.sum_append,List.length_cons,Nat.mul_succ]
    omega
lemma c_zero_count {x d:ℕ} (hp:0< x) (h:x<10^d) :
    (decimal x).count 0 < d:=by
  have hl:=decimal_len h
  have hh:=head_clean x
  cases he:decimal x with
  | nil => exact (digit_nonempty hp he).elim
  | cons y ys =>
    rw [he,List.length_cons] at hl
    rw [he] at hh
    have hy:y≠0:=by simpa using hh
    simpa [hy] using (List.count_le_length (a:=0) (l:=ys)).trans_lt (by omega:ys.length< d)
lemma c_seed_11 (n:ℕ) (hn:n≤11) :
    let xs:=[1,2,3,4,5,6,7,8,9,109,18,10,17,19,89,100,27,26,36].take n
    (∀ x ∈ xs, 0 < x ∧ x<1000) ∧
    ((xs.map (fun y => (decimal y).sum)).count 1≤1) ∧
    ∀ k:Fin 3, 10^k.val ∈ xs ↔ k.val<(xs.map (fun y => (decimal y).sum)).count 1:=by
  interval_cases n <;> decide +kernel
section
variable {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a)
include h0 hs
lemma c_len (t:ℕ):(a t).length=t :=
  natural_length (first_follows h0 hs) (show a 0=[] by rw [h0 0 (by decide),firstTerms]) t
lemma c_positive (t:ℕ):∀ x ∈ a t, 0< x:=by
  induction t with
  | zero => simp [h0 0 (by decide),firstTerms]
  | succ t ih =>
    by_cases ht:11 ≤ t
    · obtain ⟨_,x,_,hx,ha⟩ := hs t ht
      rw [ha]
      intro y hy
      rw [List.mem_append,List.mem_singleton] at hy
      rcases hy with h|rfl
      · exact ih _ h
      · exact hx.1.1
    · rw [g_read h0 hs _ 19 (by omega),initial_nineteen h0 hs]
      exact fun y hy => ((c_seed_11 _ (by omega)).1 _ hy).1
lemma c_D_lower (t:ℕ):t≤(D a t).length:=by
  induction t with
  | zero => omega
  | succ t ih =>
    obtain ⟨x,hx⟩ := first_follows h0 hs t
    have hp:=f_token_pos (c_positive h0 hs (t+1) x (by rw [hx];simp))
    unfold D at ih ⊢
    rw [read_step hx,List.length_append]
    omega
lemma c_markers (t r:ℕ):10^r ∈ a t ↔ r < H a t:=by
  rcases le_or_gt t 11 with ht|ht
  · rw [H,g_read h0 hs _ 19 (by omega),initial_nineteen h0 hs]
    obtain ⟨hl,hb,he⟩ := c_seed_11 t ht
    by_cases hr:r<3
    · exact he ⟨r,hr⟩
    have hu:=Nat.pow_le_pow_right (by decide:0<10) (by omega:3 ≤ r)
    exact ⟨fun h => ((hl _ h).2.not_ge hu).elim,fun h => by omega⟩
  have ht':11 ≤ t:=ht.le
  clear ht
  induction t,ht' using Nat.le_induction generalizing r with
  | base =>
    rw [H,g_read h0 hs _ 19 (by decide),initial_nineteen h0 hs]
    obtain ⟨hl,hb,he⟩ := c_seed_11 11 le_rfl
    by_cases hr:r<3
    · exact he ⟨r,hr⟩
    have hu:=Nat.pow_le_pow_right (by decide:0<10) (by omega:3 ≤ r)
    exact ⟨fun h => ((hl _ h).2.not_ge hu).elim,fun h => by omega⟩
  | succ t ht ih =>
    obtain ⟨p,x,_,hx,ha⟩ := hs t ht
    have hH:H a (t+1)=H a t+[(decimal x).sum].count 1:=by
      rw [H,ha,List.map_append,List.count_append,H];rfl
    rw [hH,ha,List.mem_append,List.mem_singleton,propext (ih r)]
    by_cases h1:(decimal x).sum=1
    · obtain ⟨k,rfl⟩ := g_one x h1
      have hk:k=H a t:=by
        have hl:¬k< H a t:=fun h => hx.1.2.1 ((ih k).mpr h)
        by_contra hne
        have hm:=hx.1.2.2.2 (10^(H a t)) (Nat.pow_pos (by decide))
          (Nat.pow_lt_pow_right (by decide) (by omega))
          ((g_mark_sum _).trans h1.symm)
        exact (lt_irrefl _ ((ih _).mp hm))
      rw [h1,show [1].count 1=1 by decide]
      have he:10^r=(10:ℕ)^k ↔ r=k:=(Nat.pow_right_injective (by decide:1<10)).eq_iff
      rw [he]
      omega
    · have he:10^r ≠ x:=fun h => h1 (h ▸ g_mark_sum r)
      simp [h1,he]
lemma second_clock {z b d:ℕ}
    (ht:∀ x ∈ a z, nonzeros (decimal (decimal x).sum) ≤ b)
    (hd:9*b*z<10^d) :
    10^d ∉ a (J a (J a z)) ∧ H a (J a (J a z)) ≤ d:=by
  suffices h:10^d ∉ a (J a (J a z)) from
    ⟨h, Nat.le_of_not_lt (fun e => h ((c_markers h0 hs _ _).mpr e))⟩
  let m:=J a z
  let u:=J a m
  have hb:(W a m).sum<10^d:=by
    have hl:=c_token_sum ht
    rw [c_len h0 hs] at hl
    exact (c_sum_pre (J_read h0 hs z)).trans_lt (hl.trans_lt hd)
  have hw (x:ℕ) (hx:x ∈ a m):(decimal x).sum<10^d :=
    (c_ds_term hx).trans_lt hb
  intro hm
  change 10^d ∈ a u at hm
  have hpos:0< d:=by
    have h:=hw _ ((prior (first_follows h0 hs) (J_le a m)).subset hm)
    rw [g_mark_sum] at h
    by_contra! h0
    rw [show d=0 by omega,pow_zero] at h
    omega
  have ht':∀ y∈(a m).map (fun x => (decimal x).sum), 0 < y ∧
      (decimal y).count 0 < d:=by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    have hp:=ds_pos (c_positive h0 hs _ _ hx)
    exact ⟨hp,c_zero_count hp (hw x hx)⟩
  have hflat:=g_flat hpos ht'
  rw [List.flatMap_map] at hflat
  obtain ⟨l,r,he⟩ := List.append_of_mem hm
  obtain ⟨q,hq⟩ := J_read h0 hs m
  change (a u).flatMap decimal++q=D a m at hq
  rw [he,List.flatMap_append,List.flatMap_cons,word_ten] at hq
  apply hflat (l.flatMap decimal++[1]) (r.flatMap decimal++q)
  change D a m=_
  rw [←hq]
  simp only [List.append_assoc,List.cons_append,List.nil_append]
end
section
variable {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a)
include h0 hs
lemma c_head_clock {t d:ℕ} (hh:r_head (a t) 1 (10^(d+1),0)) :
    H a t=d+1:=by
  have hu:r_val (10^(d+1),0)=10^(d+1):=by simp [r_val]
  have he:=hh.2.2.2.1
  rw [hu,c_markers h0 hs] at he
  have hd:=hh.2.2.2.2 (10^d) (Nat.pow_pos (by decide))
    (by rw [hu];exact Nat.pow_lt_pow_right (by decide) (by omega)) (g_mark_sum d)
  rw [c_markers h0 hs] at hd
  omega
lemma c_first_clock {z b d t:ℕ}
    (ht:∀ x ∈ a z, nonzeros (decimal (decimal x).sum) ≤ b)
    (hd:9*b*z<10^d) (he:10^d ∈ a t) :
    J a (J a z) < t ∧ D a (J a z) <+: W a t ∧ J a z≤(W a t).length:=by
  have hh:J a (J a z) < t:=by
    by_contra! hle
    exact (second_clock h0 hs ht hd).1 ((prior (first_follows h0 hs) hle).subset he)
  have hw:=(J_rest h0 hs (J a z)).trans (W_mono h0 hs hh)
  exact ⟨hh,hw,(c_D_lower h0 hs _).trans hw.length_le⟩
lemma c_8 {z:ℕ} (hz:z≤10^6)
    (ht:∀ x ∈ a z, nonzeros (decimal (decimal x).sum)≤3) :
    J a (J a z)<332 ∧ J a z≤2371:=by
  obtain ⟨he,_,hw,_⟩ := s_prefix_stats h0 hs
  obtain ⟨h,_,hl⟩ := c_first_clock h0 hs ht (by omega:9*3*z<10^8) he
  exact ⟨h,hl.trans hw.le⟩
lemma c_20 {z:ℕ} (hz:z≤10^18)
    (ht:∀ x ∈ a z, nonzeros (decimal (decimal x).sum)≤3) :
    J a (J a z)<1913 ∧ J a z≤133897:=by
  have he:10^20 ∈ a 1913:=by rw [r_20 h0 hs];simp
  obtain ⟨_,_,_,_,hw,_⟩ := s_prefix_stats h0 hs
  obtain ⟨h,_,hl⟩ := c_first_clock h0 hs ht (by omega:9*3*z<10^20) he
  exact ⟨h,hl.trans hw.le⟩
lemma c_21 {z:ℕ} (hz:z≤3*10^19)
    (ht:∀ x ∈ a z, nonzeros (decimal (decimal x).sum)≤3) :
    J a (J a z)<13584 ∧ J a z≤123593023 ∧
      D a (J a (J a z)+1) <+: W a 405:=by
  obtain ⟨_,hh,hw⟩ := r_21 h0 hs
  have hm:=c_head_clock h0 hs (d:=21) hh
  have he:10^21 ∈ a 13584:=(c_markers h0 hs _ _).mpr (by omega)
  obtain ⟨h,_,hl⟩ := c_first_clock h0 hs ht (by omega:9*3*z<10^21) he
  exact ⟨h,hl.trans (c_width_21 h0 hs),(D_mono h0 hs h).trans hw⟩
lemma c_74 {z:ℕ} (hz:z≤10^70)
    (ht:∀ x ∈ a z, nonzeros (decimal (decimal x).sum)≤5) :
    J a (J a z)<127601 ∧ D a (J a (J a z)+1) <+: W a 1470:=by
  obtain ⟨t,_,hu,hh,hw⟩ := r_74 h0 hs
  have hm:=c_head_clock h0 hs (d:=74) hh
  have he:10^74 ∈ a t:=(c_markers h0 hs _ _).mpr (by omega)
  have h:=(c_first_clock h0 hs ht (by omega:9*5*z<10^74) he).1
  exact ⟨h.trans_le hu,(D_mono h0 hs h).trans hw⟩
lemma c_few_zeros {N n h:ℕ} (hl:n ≤ N)
    (hc:r_clean (a N)) (hh:H a n ≤ h+1) (hh':20≤ h) :
    ∀ x ∈ a n, (decimal x).count 0 ≤ h:=by
  intro x hx
  rcases (hc x ((prior (first_follows h0 hs) hl).subset hx)).2 with h0'|h1
  · omega
  obtain ⟨d,rfl⟩ := g_one x h1
  have hd:=(c_markers h0 hs _ _).mp hx
  simpa [word_ten,List.count_replicate] using (show d ≤ h by omega)
lemma c_2372:∀ x ∈ a 2372, (decimal x).count 0≤20:=by
  have hh:=c_head_clock h0 hs (d:=20) (r_21 h0 hs).1
  exact c_few_zeros h0 hs (by decide:2372≤13727) (r_AB h0 hs).2.1 hh.le le_rfl
lemma c_134001:∀ x ∈ a 134001, (decimal x).count 0≤88:=by
  obtain ⟨N,hl,_,hhead,hc,_⟩ := r_complete h0 hs
  have hh:=c_head_clock h0 hs (d:=88) hhead
  have hu:134001 ≤ N:=by omega
  exact c_few_zeros h0 hs hu hc ((H_mono h0 hs hu).trans hh.le) (by decide)
end
def c_fee (r:ℕ):List ℕ → ℕ
  | [] => 0
  | x :: xs => c_fee r xs + if x≠0 ∧ List.replicate r 0 <+: xs then 1 else 0
lemma c_fee_mono {r:ℕ} {u v:List ℕ} (h:u <+: v):c_fee r u ≤ c_fee r v:=by
  obtain ⟨z,rfl⟩ := h
  induction u with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [List.cons_append,c_fee,c_fee]
    apply Nat.add_le_add ih
    split
    · rename_i hh
      rw [if_pos (And.intro hh.1 (hh.2.trans (List.prefix_append _ _)))]
    · exact Nat.zero_le _
lemma c_fee_add (r:ℕ) (u v:List ℕ) (hv:v.head? ≠ some 0) :
    c_fee r (u++v)=c_fee r u + c_fee r v:=by
  induction u with
  | nil => simp [c_fee]
  | cons x xs ih =>
    have he:(List.replicate r 0 <+: xs++v) ↔ List.replicate r 0 <+: xs:=by
      constructor
      · rintro ⟨w,hw⟩
        exact past_zeros hw.symm hv
      · exact fun h => h.trans (List.prefix_append _ _)
    rw [List.cons_append,c_fee,c_fee,ih]
    simp only [he]
    omega
lemma c_fee_sep (r:ℕ) (xs:List ℕ) :
    c_fee r (xs.flatMap decimal)=(xs.map (fun y => c_fee r (decimal y))).sum:=by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,c_fee_add _ _ _ (head_of_source xs),ih,List.map_cons,List.sum_cons]
lemma c_fee_skip (r n:ℕ) (xs:List ℕ) :
    c_fee r (List.replicate n 0++xs)=c_fee r xs:=by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,c_fee,ih]
lemma c_fee_count (r:ℕ) (w:List ℕ) :
    r * c_fee r w ≤ w.count 0:=by
  generalize hn:w.length=n
  induction n using Nat.strong_induction_on generalizing w with
  | h n ih =>
    subst n
    cases w with
    | nil => simp [c_fee]
    | cons x xs =>
      rw [c_fee]
      split
      · rename_i h
        obtain ⟨t,ht⟩ := h.2
        have hl:t.length<(x::xs).length:=by
          rw [←ht,List.length_cons,List.length_append]
          omega
        have hh:=ih _ hl t rfl
        rw [←ht,c_fee_skip,Nat.mul_succ,List.count_cons,List.count_append,
          List.count_replicate_self]
        omega
      · rw [add_zero,List.count_cons]
        exact (ih xs.length (by simp) xs rfl).trans (Nat.le_add_right _ _)
lemma c_fee_filter (r:ℕ) (xs:List ℕ) :
    c_fee r (xs.flatMap decimal) =
    c_fee r ((xs.filter r_keep).flatMap decimal) +
      c_fee r ((xs.filter (fun x => !r_keep x)).flatMap decimal):=by
  rw [c_fee_sep,c_fee_sep,c_fee_sep]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h:r_keep x <;> simp [h] <;> omega
lemma c_fee_coarse {xs:List ℕ}
    (h:∀ x ∈ xs, (decimal x).length≤12∧0 < x) :
    c_fee 4 (xs.flatMap decimal)≤2 * xs.length:=by
  rw [c_fee_sep]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hi:=ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    obtain ⟨hl,hp⟩ := h x (by simp)
    have hu:=c_zero_count hp (Nat.digits_length_le_iff (by decide:1<10) x |>.mp
      (by simpa [decimal] using hl))
    have hh:=c_fee_count 4 (decimal x)
    rw [List.map_cons,List.sum_cons,List.length_cons]
    omega
def c_pool8:=(Finset.range (10^6)).filter (fun y => (decimal y).sum=8)
def c_ins (z:ℕ × ℕ):ℕ × ℕ :=
  (z.2 % 10^z.1+10^z.1*(10^3*(z.2 / 10^z.1+1)), z.1)
def c_inc:=(Finset.range 6 ×ˢ c_pool8).image c_ins
lemma c_inc_bound:c_inc.card≤7722:=by
  have h:=r_layer_upper 5 8 (by decide)
  rw [show Nat.choose (5+8) 8=1287 by decide +kernel] at h
  have hl:c_pool8.card≤1287:=h
  apply Finset.card_image_le.trans
  rw [Finset.card_product,Finset.card_range]
  exact (Nat.mul_le_mul_left 6 hl).trans (by decide)
lemma c_encode {x d:ℕ} {l u:List ℕ}
    (hx:(decimal x).length≤9) (hs:(decimal x).sum=9)
    (hd:d≠0) (he:decimal x=l++d :: (List.replicate 3 0++u)) :
    (x,u.length) ∈ c_inc:=by
  have hlt:∀ a ∈ decimal x, a<10 :=
    fun _ h => Nat.digits_lt_base (by decide:1<10) (List.mem_reverse.mp h)
  rw [he] at hx hs hlt
  simp only [List.length_append,List.length_cons,List.length_replicate] at hx
  simp only [List.sum_append,List.sum_cons,List.sum_replicate,show (3:ℕ) • (0:ℕ)=0 by decide] at hs
  have hd':d<10:=hlt _ (by simp)
  let t:=u.reverse++(d-1) :: l.reverse
  let y:=Nat.ofDigits 10 t
  have ht:t.length≤6:=by
    simp only [t,List.length_append,List.length_reverse,List.length_cons]
    omega
  have hv:∀ a ∈ t, a<10:=by
    intro a ha
    simp only [t,List.mem_append,List.mem_reverse,List.mem_cons] at ha
    rcases ha with h|rfl|h
    · exact hlt _ (by simp [h])
    · omega
    · exact hlt _ (by simp [h])
  have hy:y ∈ c_pool8:=by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      ((Nat.ofDigits_lt_base_pow_length (by decide:1<10) hv).trans_le
        (Nat.pow_le_pow_right (by decide) ht)),?_⟩
    rw [decimal,List.sum_reverse]
    have hq:=Nat.sum_digits_ofDigits_eq_sum (b:=10) (L:=t) (l:=t.length)
      (by decide) ⟨rfl,hv⟩
    change (Nat.digits 10 (Nat.ofDigits 10 t)).sum=8
    rw [hq]
    simp only [t,List.sum_append,List.sum_reverse,List.sum_cons]
    omega
  have hdiv:y / 10^u.length=d-1+10*(Nat.ofDigits 10 l.reverse):=by
    unfold y
    rw [Nat.ofDigits_div_pow_eq_ofDigits_drop _ (by decide) _ hv]
    unfold t
    rw [←List.length_reverse (as:=u),List.drop_left,Nat.ofDigits_cons]
  have hmod:y % 10^u.length=Nat.ofDigits 10 u.reverse:=by
    unfold y
    rw [Nat.ofDigits_mod_pow_eq_ofDigits_take _ (by decide) _ hv]
    unfold t
    rw [←List.length_reverse (as:=u),List.take_left]
  apply Finset.mem_image.mpr
  refine ⟨(u.length,y),Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),hy⟩,?_⟩
  refine Prod.ext ?_ rfl
  change y % 10^u.length+10^u.length*(10^3*(y / 10^u.length+1))=x
  have he':Nat.ofDigits 10 (decimal x).reverse=x:=by simp [decimal,Nat.ofDigits_digits]
  rw [he,List.reverse_append,List.reverse_cons,List.reverse_append,List.reverse_replicate,
    List.append_assoc,List.append_assoc,List.cons_append,List.nil_append] at he'
  rw [Nat.ofDigits_append,Nat.ofDigits_append,Nat.ofDigits_replicate_zero,List.length_reverse,
    List.length_replicate,zero_add,Nat.ofDigits_cons] at he'
  rw [hmod,hdiv,show d-1+10*(Nat.ofDigits 10 l.reverse)+1=d+10*(Nat.ofDigits 10 l.reverse) by omega]
  exact he'
lemma c_charge_count (x:ℕ) (w:List ℕ)
    (h:∀ (l:List ℕ) (d:ℕ) (u:List ℕ), d≠0 →
      w=l++d :: (List.replicate 3 0++u)→(x,u.length) ∈ c_inc) :
    c_fee 3 w≤(c_inc.filter (fun p => p.1=x ∧ p.2+3 < w.length)).card:=by
  induction w with
  | nil => exact Nat.zero_le _
  | cons d w ih =>
    have hh:=ih (by
      intro l e u he hw
      exact h (d::l) e u he (by rw [hw,List.cons_append]))
    let S:=c_inc.filter (fun p => p.1=x ∧ p.2+3 < w.length)
    let U:=c_inc.filter (fun p => p.1=x ∧ p.2+3<(d::w).length)
    have hsub:S ⊆ U:=by
      intro y hy
      obtain ⟨hm,he,hl⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨hm,he,by rw [List.length_cons];omega⟩
    rw [c_fee]
    split
    · rename_i hz
      obtain ⟨u,hu⟩ := hz.2
      have he:=h [] d u hz.1 (by rw [hu,List.nil_append])
      have hl:w.length=3+u.length:=by rw [←hu,List.length_append,List.length_replicate]
      have hlt:S.card < U.card:=by
        apply Finset.card_lt_card
        refine ⟨hsub,?_⟩
        intro hbad
        have hn:(x,u.length) ∈ U:=Finset.mem_filter.mpr
          ⟨he,rfl,by dsimp only;rw [List.length_cons];omega⟩
        have hf:u.length+3 < w.length:=(Finset.mem_filter.mp (hbad hn)).2.2
        omega
      exact Nat.succ_le_of_lt (hh.trans_lt hlt)
    · rw [add_zero]
      exact hh.trans (Finset.card_le_card hsub)
lemma c_fee_bound_word {x:ℕ} (hx:(decimal x).length≤9)
    (hs:(decimal x).sum=9) :
    c_fee 3 (decimal x)≤(c_inc.filter (fun p => p.1=x)).card :=
  (c_charge_count x _ (fun _ _ _ hd he => c_encode hx hs hd he)).trans
    (Finset.card_le_card (fun _ h => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2.1⟩))
lemma c_fibers {xs:List ℕ} (hn:xs.Nodup) {U:Finset (ℕ × ℕ)}
    (h:∀ x ∈ xs, c_fee 3 (decimal x)≤(U.filter (fun p => p.1=x)).card) :
    c_fee 3 (xs.flatMap decimal) ≤ U.card:=by
  induction xs generalizing U with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp hn
    have h0:=h x (by simp)
    have ht:=ih hn (U:=U.filter (fun p => p.1 ≠ x)) (by
      intro y hy
      apply (h _ (List.mem_cons_of_mem _ hy)).trans
      apply Finset.card_le_card
      intro p hp
      obtain ⟨hu,he⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hu,fun h' => hx (by
        rw [←h',he];exact hy)⟩,he⟩)
    rw [List.flatMap_cons,c_fee_add _ _ _ (head_of_source xs)]
    exact (Nat.add_le_add h0 ht).trans (Finset.card_filter_add_card_filter_not _).le
lemma c_fee_all {xs:List ℕ} (hn:xs.Nodup)
    (h:∀ x ∈ xs, (decimal x).length≤9∧(decimal x).sum=9) :
    c_fee 3 (xs.flatMap decimal)≤7722 :=
  (c_fibers hn (U:=c_inc)
    (fun x hx => c_fee_bound_word (h x hx).1 (h x hx).2)).trans c_inc_bound
lemma c_zero_width (es:List (ℕ × ℕ)) :
    ((es.map r_val).flatMap decimal).count 0=(es.map (fun e => (decimal e.1).count 0)).sum:=by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons,List.flatMap_cons,List.count_append,ih,List.map_cons,List.sum_cons,
      r_digits e.1 e.2,List.count_append]
    simp [List.count_replicate]
lemma c_initial_zero:(g_data.flatMap decimal).count 0=239:=by decide +kernel
set_option maxHeartbeats 3000000 in
lemma c_early_zero:(r_early.map (fun e => (decimal e.1).count 0)).sum=2212:=by
  decide +kernel
set_option maxHeartbeats 3000000 in
lemma c_extra_zero :
    ((r_side r_B r_TA++r_side (r_C.take 18) r_TB).map
       (fun e => (decimal e.1).count 0)).sum=120:=by decide +kernel
lemma c_side_len (ss:List ℕ) (d:List (ℕ × ℕ × ℕ)) :
    (r_side ss d).length ≤ ss.length:=by
  induction ss generalizing d with
  | nil => rfl
  | cons s ss ih =>
    rw [r_side,List.length_cons]
    split
    · exact (ih d).trans (Nat.le_succ _)
    · rw [List.length_cons]
      exact Nat.succ_le_succ (ih _)
lemma c_later_len:r_later.length≤5626:=by
  unfold r_later
  simp only [List.length_append]
  have h:r_B.length+r_C.length+r_D.length+r_E.length=5626:=by decide +kernel
  exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (c_side_len _ _)
    (c_side_len _ _)) (c_side_len _ _)) (c_side_len _ _)).trans h.le
lemma c_nonpure_word {xs:List ℕ} (hc:r_clean xs) {x:ℕ} (hx:x ∈ xs) :
    c_fee 4 (decimal x)≤5:=by
  rcases (hc x hx).2 with hl|hl
  · have hw:=c_fee_count 4 (decimal x)
    omega
  obtain ⟨r,rfl⟩ := g_one x hl
  have hw:=c_fee_skip 4 r []
  rw [List.append_nil] at hw
  rw [word_ten,c_fee,hw]
  simp [c_fee]
  split <;> omega
lemma c_nonpure_count {xs:List ℕ} (hc:r_clean xs) :
    c_fee 4 ((xs.filter r_keep).flatMap decimal)≤5*(xs.filter r_keep).length:=by
  rw [c_fee_sep]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h:=ih (fun y hy => hc y (List.mem_cons_of_mem _ hy))
    have ht:=c_nonpure_word hc (x:=x) (by simp)
    cases he:r_keep x <;> simp only [List.filter_cons,he,Bool.false_eq_true,if_false,if_true,
      List.length_cons,List.map_cons,List.sum_cons] <;> omega
section
variable {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a)
include h0 hs
lemma c_nonpure_3 :
    c_fee 3 (((a 13584).filter r_keep).flatMap decimal)≤857:=by
  have hh:=c_fee_count 3 (((a 13584).filter r_keep).flatMap decimal)
  rw [c_partial_bits h0 hs,List.flatMap_append,List.count_append,c_zero_width,
    c_extra_zero] at hh
  have hw:((a 1947).flatMap decimal).count 0=2451:=by
    rw [(r_early_init h0 hs).1,List.flatMap_append,List.count_append,c_initial_zero,
      c_zero_width,c_early_zero]
  have hl:(((a 1947).filter r_keep).flatMap decimal).count 0 ≤
      ((a 1947).flatMap decimal).count 0 :=
    ((List.filter_sublist).flatMap decimal).count_le 0
  rw [c_partial_bits h0 hs,List.flatMap_append]
  omega
lemma c_nonpure_4 :
    c_fee 4 (((a 127601).filter r_keep).flatMap decimal)≤37865:=by
  obtain ⟨N,hN,_,_,hc,_,hf⟩ := r_complete h0 hs
  have hl:=prior (first_follows h0 hs) (by omega:127601 ≤ N)
  have hw:=c_nonpure_count hc
  have hi:=(hl.filter r_keep).flatMap decimal
  have ht:=(c_fee_mono (r:=4) hi).trans hw
  rw [hf,List.length_append,List.length_map] at ht
  have hz:((a 1947).filter r_keep).length≤1947 :=
    List.length_filter_le _ _ |>.trans (c_len h0 hs 1947).le
  have h:=c_later_len
  omega
end
section
variable {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a)
include h0 hs
lemma c_distinct (t:ℕ) (h:19 ≤ t):(a t).Nodup:=by
  induction t,h using Nat.le_induction with
  | base => rw [initial_nineteen h0 hs];decide +kernel
  | succ t ht ih =>
    obtain ⟨p,x,_,hx,ha⟩ := hs t (by omega)
    rw [ha,List.nodup_append]
    exact ⟨ih,by simp,by simp; intro y hy he; exact hx.1.2.1 (he ▸ hy)⟩
lemma c_pure_3 {x:ℕ} (hx:x ∈ a 13584) (hp:r_keep x=false) :
    (decimal x).length≤9∧(decimal x).sum=9:=by
  have hl:=c_nine_width h0 hs 13584 (by decide) le_rfl x hx hp
  have hy:x<10^9:=(Nat.digits_length_le_iff (by decide:1<10) x).mp
    (by simpa [decimal] using hl)
  have hsum:=r_bound_sum hy
  simp [r_keep] at hp
  exact ⟨hl,by omega⟩
lemma c_pure_4 (n:ℕ) (hn:13584 ≤ n) (hu:n≤127601) :
    ∀ x ∈ a n, r_keep x=false→(decimal x).length≤12:=by
  induction n,hn using Nat.le_induction with
  | base =>
    intro x hx he
    exact (c_pure_3 h0 hs hx he).1.trans (by decide)
  | succ n hn ih =>
    obtain ⟨p,x,_,hx,ha⟩ := hs n (by omega)
    rw [ha]
    intro y hy he
    rw [List.mem_append,List.mem_singleton] at hy
    rcases hy with hy|rfl
    · exact ih (by omega) _ hy he
    have h9:(decimal y).sum=9∨(decimal y).sum=99:=by
      simp [r_keep] at he
      tauto
    obtain ⟨z,hz,hzu,hzd,hzb⟩ := r_fresh (xs:=a n)
      (lt_of_lt_of_le (by rw [c_len h0 hs];omega) r_pool_low)
    have hle:y≤ z:=by
      apply greedy_le hx hz hzu
      rw [hzd,show decimal 9=[9] by decide]
      obtain ⟨v,hv,hv'⟩ := hx.1.2.2.1
      rcases h9 with h|h
      · rw [h] at hv
        exact ⟨v,hv,hv'⟩
      · rw [h,show decimal 99=[9,9] by decide] at hv
        exact ⟨9 :: v,hv,by simp⟩
    exact decimal_len (show y<10^12 by omega)
lemma c_fee_3:c_fee 3 (W a 13584)≤8579:=by
  have h:c_fee 3 (((a 13584).filter (fun x => !r_keep x)).flatMap decimal)≤7722:=by
    apply c_fee_all ((c_distinct h0 hs 13584 (by decide)).filter _)
    intro x hx
    obtain ⟨hm,hp⟩ := List.mem_filter.mp hx
    exact c_pure_3 h0 hs hm (by simpa using hp)
  rw [W,c_fee_filter]
  exact Nat.add_le_add (c_nonpure_3 h0 hs) h
lemma c_fee_4:c_fee 4 (W a 127601)≤293067:=by
  have h:c_fee 4 (((a 127601).filter (fun x => !r_keep x)).flatMap decimal) ≤
      2*127601:=by
    apply le_trans (c_fee_coarse ?_) (Nat.mul_le_mul_left 2
      ((List.length_filter_le _ _).trans (c_len h0 hs 127601).le))
    intro x hx
    obtain ⟨hm,hp⟩ := List.mem_filter.mp hx
    exact ⟨c_pure_4 h0 hs _ (by decide) le_rfl x hm (by simpa using hp),
      c_positive h0 hs _ x hm⟩
  rw [W,c_fee_filter]
  exact Nat.add_le_add (c_nonpure_4 h0 hs) h
end
lemma c_token_frequency {s:ℕ} (hs:1 ∈ decimal s) (xs:List ℕ) :
    (xs.filter (fun x => (decimal x).sum == s)).length ≤
      (xs.flatMap (fun y => decimal (decimal y).sum)).count 1:=by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons,List.flatMap_cons,List.count_append]
    by_cases h:(decimal x).sum=s
    · rw [if_pos (beq_iff_eq.mpr h),h,List.length_cons]
      have hp:=List.count_pos_iff.mpr hs
      omega
    · rw [if_neg (by simpa using h)]
      omega
lemma c_suffix_pool:3828030<(r_pool (10^19)).card:=by
  have h:=g_layer 18 9 le_rfl
  have he:Nat.choose (18+9) 9=4686825:=by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  rw [he] at h
  exact (by decide:3828030<4686825).trans_le h
lemma c_prefix_value (s:ℕ):r_val (s%9,s/9)<10^(s/9+1):=by
  have h:=Nat.mul_le_mul_right (10^(s/9)) (show s%9+1≤10 by omega)
  rw [←r_succ] at h
  rw [pow_succ,mul_comm]
  exact h
lemma c_alt_fresh {xs:List ℕ} {s K:ℕ} (hs:9 ≤ s) (hp:1 ∈ decimal s)
    (hk:(s-9)/9+20 ≤ K)
    (h:(xs.flatMap (fun y => decimal (decimal y).sum)).count 1≤3828030) :
    ∃ y:ℕ, 0 < y ∧ y ∉ xs∧(decimal y).sum=s ∧ y<10^K:=by
  let p:=r_val ((s-9)%9,(s-9)/9)
  let f:=fun v => p*10^19+v
  let A:=r_pool (10^19)
  let B:=xs.filter (fun x => (decimal x).sum == s)
  have hc:B.length < A.card:=((c_token_frequency hp xs).trans h).trans_lt c_suffix_pool
  have hsum (v:ℕ) (hv:v ∈ A):(decimal (f v)).sum=s:=by
    obtain ⟨hl,he⟩ := Finset.mem_filter.mp hv
    rw [show f v=p*10^19+v by rfl,r_cat_sum _ _ _ (Finset.mem_range.mp hl)]
    unfold p
    rw [r_first_sum,he]
    omega
  have hf:∃ v ∈ A, f v ∉ xs:=by
    by_contra! hn
    have hsub:A.image f ⊆ B.toFinset:=by
      intro y hy
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
      exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hn _ hv,beq_iff_eq.mpr (hsum v hv)⟩)
    have ht:=(Finset.card_le_card hsub).trans B.toFinset_card_le
    rw [Finset.card_image_of_injective A (show Function.Injective f from
      fun _ _ he => Nat.add_left_cancel he)] at ht
    exact hc.not_ge ht
  obtain ⟨v,hv,hu⟩ := hf
  have he:=hsum v hv
  refine ⟨f v,?_,hu,he,?_⟩
  · by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,show (decimal 0).sum=0 by decide] at he
    omega
  · have hl:=Finset.mem_range.mp (Finset.mem_filter.mp hv).1
    have h₀:p<10^((s-9)/9+1):=c_prefix_value (s-9)
    have h₁:=Nat.mul_le_mul_right (10^19) (show p+1≤10^((s-9)/9+1) from h₀)
    rw [add_mul,one_mul,←pow_add] at h₁
    exact (Nat.add_lt_add_left hl _).trans_le
      (h₁.trans (Nat.pow_le_pow_right (by decide) hk))
lemma c_candidate_digits {d:ℕ} (hp:0< d) (hd:d<10) (e:ℕ) :
    decimal ((10+d)*10^e)=1 :: d :: List.replicate e 0:=by
  have ht:=Nat.digits_base_pow_mul (k:=e) (b:=10) (m:=10+d) (by decide) (by omega)
  rw [mul_comm,decimal,ht,Nat.digits_def' (by decide:1<10) (by omega:0<10+d),
    show (10+d)%10=d by omega,show (10+d)/10=1 by omega,
    show Nat.digits 10 1=[1] by decide]
  simp
lemma c_weight_sum {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a)
    {n t:ℕ} (ht:t≤127601) (hp:D a n <+: W a t) :
    (D a n).count 1≤3828030:=by
  obtain ⟨N,hn,_,_,hc,_⟩ := r_complete h0 hs
  have hm:=prior (first_follows h0 hs) (by omega:t≤ N)
  have hw:=g_ones (a t) (fun x hx => (hc _ (hm.subset hx)).1)
  rw [c_len h0 hs] at hw
  exact (count_one_pre hp).trans (hw.trans (by omega))
lemma c_fee_positive {r e d:ℕ} {w:List ℕ} (hd:d≠0)
    (hl:r ≤ e) (h:d :: List.replicate e 0 <+: w):1 ≤ c_fee r w:=by
  have hh:List.replicate r (0:ℕ) <+: List.replicate e 0 :=
    ⟨List.replicate (e-r) 0,by rw [← List.replicate_add,Nat.add_sub_of_le hl]⟩
  apply le_trans _ (c_fee_mono h)
  rw [c_fee,if_pos (And.intro hd hh)]
  omega
lemma c_token_width (x:ℕ):(decimal (decimal x).sum).length≤(decimal x).length:=by
  have h:=Nat.sum_le_ofDigits (Nat.digits 10 x) (by decide:1≤10)
  rw [Nat.ofDigits_digits] at h
  apply decimal_len
  rw [decimal,List.length_reverse,List.sum_reverse]
  exact h.trans_lt (Nat.lt_base_pow_length_digits (by decide))
section
variable {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a)
include h0 hs
lemma c_buffer (n:ℕ) (hn:11 ≤ n):(D a n).length+2≤(W a n).length:=by
  induction n,hn using Nat.le_induction with
  | base =>
    rw [D,W,g_read h0 hs _ 19 (by decide),initial_nineteen h0 hs]
    decide +kernel
  | succ n _ ih =>
    obtain ⟨x,hx⟩ := first_follows h0 hs n
    have hw:=c_token_width x
    unfold D W at ih ⊢
    rw [source_step hx,read_step hx,List.length_append,List.length_append]
    omega
lemma c_fee_step {n r K:ℕ} (hn:11 ≤ n)
    (hcount:(D a n).count 1≤3828030)
    (hprice:∀ d e:ℕ, 0< d → d<10 → e< r→((10+d)*10^e-9)/9+20 ≤ K)
    (hmark:H a (n+1)=H a n+1) (hk:K ≤ H a n) :
    c_fee r (D a (n+1))+1 ≤ c_fee r (D a (n+1+1)):=by
  obtain ⟨p,x,hp,hx,ax⟩ := hs n hn
  obtain ⟨q,y,hq,hy,ay⟩ := hs (n+1) (by omega)
  have he:x=10^(H a n):=by
    have ht:=(c_markers h0 hs (n+1) (H a n)).mpr (by omega)
    rw [ax,List.mem_append,List.mem_singleton,c_markers h0 hs] at ht
    exact (ht.resolve_left (lt_irrefl _)).symm
  have h1:decimal (decimal x).sum=[1]:=by
    rw [he,g_mark_sum];decide
  obtain ⟨v,hv,hv'⟩ := hx.1.2.2.1
  rw [h1,List.singleton_append] at hv
  have hvne:v≠[]:=by
    have hl:=c_buffer h0 hs n hn
    rw [D,W,hp,hv,List.length_append,List.length_cons] at hl
    intro h
    rw [h,List.length_nil] at hl
    omega
  obtain ⟨d,l,rfl⟩ := List.exists_cons_of_ne_nil hvne
  have hd:d≠0:=by simpa using hv'
  have hd':=gap_digit hp d (by simp [hv])
  obtain ⟨e,u,hu,hu'⟩ := gap_zeros l
  have hr:r ≤ e:=by
    by_contra! hlt
    have hword:=c_candidate_digits (Nat.pos_of_ne_zero hd) hd' e
    have hs9:9≤(10+d)*10^e:=by
      have hh:=Nat.le_mul_of_pos_right (10+d) (Nat.pow_pos (by decide:0<10) (n:=e))
      omega
    obtain ⟨z,hz,hzu,hzs,hzk⟩ := c_alt_fresh (xs:=a n)
      hs9 (by rw [hword];simp) (hprice d e (Nat.pos_of_ne_zero hd) hd' hlt) hcount
    have hxz:=greedy_le hx hz hzu
      ⟨u,by rw [hzs,hword,hv,hu,List.cons_append,List.cons_append],hu'⟩
    rw [he] at hxz
    exact hzk.not_ge ((Nat.pow_le_pow_right (by decide) hk).trans hxz)
  have hq':q=(d :: List.replicate e 0)++(u++decimal x):=by
    rw [source_step ax,read_step ax,hp,h1,hv,hu,List.append_assoc,List.append_assoc] at hq
    have h:=List.append_cancel_left hq
    simp only [List.cons_append,List.nil_append,List.cons.injEq,List.append_assoc,true_and] at h
    rw [List.cons_append]
    exact h.symm
  obtain ⟨w,hw,hw'⟩ := hy.1.2.2.1
  have hy':=entire_chunk (hw.symm.trans hq') (digit_nonempty (ds_pos hy.1.1)) hw'
  have hpay:=c_fee_positive hd hr hy'
  unfold D
  rw [read_step ay,c_fee_add _ _ _ (head_clean _)]
  exact Nat.add_le_add_left hpay _
end
lemma c_price_3 (d e:ℕ) (_h0:0< d) (hd:d<10) (he:e<3) :
    ((10+d)*10^e-9)/9+20≤230:=by
  have hh:=Nat.mul_le_mul (show 10+d≤19 by omega)
    (Nat.pow_le_pow_right (by decide:0<10) (show e≤2 by omega))
  omega
lemma c_price_4 (d e:ℕ) (_h0:0< d) (hd:d<10) (he:e<4) :
    ((10+d)*10^e-9)/9+20≤2130:=by
  have hh:=Nat.mul_le_mul (show 10+d≤19 by omega)
    (Nat.pow_le_pow_right (by decide:0<10) (show e≤3 by omega))
  omega
section
variable {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a)
include h0 hs
lemma c_delta (n:ℕ):H a (n+1) ≤ H a n+1:=by
  obtain ⟨x,hx⟩ := first_follows h0 hs n
  rw [H,hx,List.map_append,List.count_append,H]
  apply Nat.add_le_add_left
  exact List.count_le_length
lemma c_charge_bound {m t r K:ℕ}
    (ht:t≤127601) (hm:D a m <+: W a t) (hk:11≤ K)
    (hprice:∀ d e:ℕ, 0< d → d<10 → e< r→((10+d)*10^e-9)/9+20 ≤ K) :
    H a m+1 ≤ K + c_fee r (W a t)+2:=by
  have base (n:ℕ) (hn:n≤11):H a n ≤ K:=by
    have hh:H a n≤(a n).length:=by
      rw [← List.length_map (f:=fun y => (decimal y).sum)]
      exact List.count_le_length
    rw [c_len h0 hs] at hh
    omega
  have bound (n:ℕ) (hn:11≤ n) (hu:n+1≤ m) :
      H a n ≤ K + c_fee r (D a (n+1)):=by
    induction n,hn using Nat.le_induction with
    | base => exact (base 11 le_rfl).trans (Nat.le_add_right _ _)
    | succ n hn ih =>
      have hprev:=ih (by omega)
      have hcost:=c_fee_mono (r:=r)
        (D_mono h0 hs (show n+1 ≤ n+1+1 by omega))
      have hinc:=c_delta h0 hs n
      by_cases he:H a (n+1)=H a n+1 ∧ K≤ H a n
      · have hh:=c_weight_sum h0 hs ht
          ((D_mono h0 hs (by omega:n ≤ m)).trans hm)
        have hf:=c_fee_step h0 hs hn hh hprice he.1 he.2
        omega
      · omega
  by_cases h:m≤11
  · have:=base m h
    omega
  have hb:=bound (m-1) (by omega) (by omega)
  have hi:=c_delta h0 hs (m-1)
  rw [Nat.sub_add_cancel (by omega:1≤ m)] at hb hi
  have hm':=c_fee_mono (r:=r) hm
  omega
lemma c_row_3 {m z:ℕ} (hm:m ≤ J a z)
    (h:J a (J a z)<13584):H a m+1≤8811:=by
  have hw:=((D_mono h0 hs hm).trans (J_rest h0 hs _)).trans (W_mono h0 hs h)
  have hc:=c_charge_bound h0 hs (by decide:13584≤127601) hw (by decide:11≤230) c_price_3
  have:=c_fee_3 h0 hs
  omega
lemma c_row_4 {m z:ℕ} (hm:m ≤ J a z)
    (h:J a (J a z)<127601):H a m+1≤295199:=by
  have hw:=((D_mono h0 hs hm).trans (J_rest h0 hs _)).trans (W_mono h0 hs h)
  have hc:=c_charge_bound h0 hs (by decide:127601≤127601) hw (by decide:11≤2130) c_price_4
  have:=c_fee_4 h0 hs
  omega
end
lemma c_shift_sum (x L:ℕ) :
    (decimal (x*10^L)).sum=(decimal x).sum:=by
  simpa [show (decimal 0).sum=0 by decide] using r_cat_sum x L 0 (Nat.pow_pos (by decide))
lemma c_exception {xs:List ℕ} {x L b:ℕ}
    (hf:(xs.filter (fun y => 10^L ≤ y)).length < b^2)
    (hp:2≤(decimal x).sum)
    (hg:∀ y:ℕ, 0 < y → y < x→(decimal y).sum=(decimal x).sum → y ∈ xs) :
    (decimal x).count 0 ≤ L+2*b:=by
  let n:=nonzeros (decimal x)
  let ys:=xs.filter (fun y => 10^L ≤ y)
  let zs:=ys.map (fun y => y/10^L)
  have hh:zs.length < b^2:=by simpa [zs,ys] using hf
  have ha:=write_word_stats (decimal x)
    (fun _ hd => Nat.digits_lt_base (by decide:1<10) (List.mem_reverse.mp hd))
  obtain ⟨y,hy,he,hd,hu⟩ := supply_many n b (b+(b+n)) le_rfl zs hh
    (decimal x).sum hp (by unfold n;omega)
  have hl:10^L ≤ y*10^L:=by
    simpa using Nat.mul_le_mul_right (10^L) (show 1 ≤ y from hy)
  have hx:x ≤ y*10^L:=by
    by_contra! h
    have hm:=hg (y*10^L) (Nat.mul_pos hy (Nat.pow_pos (by decide))) h
      ((c_shift_sum _ _).trans hd)
    apply he
    apply List.mem_map.mpr
    exact ⟨_,List.mem_filter.mpr ⟨hm,by simp [hl]⟩,Nat.mul_div_cancel _ (Nat.pow_pos (by decide))⟩
  have bound:=hx.trans_lt (Nat.mul_lt_mul_of_pos_right hu
    (Nat.pow_pos (by decide):0<10^L))
  rw [←pow_add] at bound
  have:=decimal_len bound
  unfold n at this
  omega
lemma c_zeros {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a) {m L b:ℕ}
    (hf:((a m).filter (fun x => 10^L ≤ x)).length < b^2) (hL:3 ≤ L) :
    ∀ x ∈ a (m+1), (decimal x).count 0 ≤ max (H a m+1) (L+2*b):=by
  have hnon (n:ℕ) (hn:n ≤ m+1) :
      ∀ x ∈ a n, 2≤(decimal x).sum→(decimal x).count 0 ≤ L+2*b:=by
    induction n with
    | zero => simp [h0 0 (by decide),firstTerms]
    | succ n ih =>
      by_cases hu:11 ≤ n
      · obtain ⟨p,x,_,hx,ha⟩ := hs n hu
        rw [ha]
        intro y hy hp
        rw [List.mem_append,List.mem_singleton] at hy
        rcases hy with h|rfl
        · exact ih (by omega) y h hp
        have hl:=(prior (first_follows h0 hs) (by omega:n ≤ m)).filter
          (fun x => decide (10^L ≤ x))
        exact c_exception (hl.length_le.trans_lt hf) hp hx.1.2.2.2
      · intro x hx _
        rw [g_read h0 hs _ 19 (by omega),initial_nineteen h0 hs] at hx
        have hw:=decimal_len (k:=3) ((c_seed_11 _ (by omega)).1 x hx).2
        exact List.count_le_length.trans (by omega)
  intro x hx
  by_cases hp:2≤(decimal x).sum
  · exact (hnon _ le_rfl x hx hp).trans (le_max_right _ _)
  have hh:=ds_pos (c_positive h0 hs _ x hx)
  obtain ⟨d,rfl⟩ := g_one x (by omega)
  have hd:=(c_markers h0 hs _ _).mp hx
  have ht:=c_delta h0 hs m
  rw [word_ten,List.count_cons,List.count_replicate]
  simp
  omega
lemma c_shift_fresh {xs:List ℕ} {x:ℕ}
    (hp:0< x)
    (hg:∀ y:ℕ, 0 < y → y < x→(decimal y).sum=(decimal x).sum → y ∈ xs) :
    (decimal x).length≤(decimal x).sum + xs.length:=by
  let s:=(decimal x).sum
  let y:=r_val (s%9,s/9)
  have hy:(decimal y).sum=s:=by unfold y;rw [r_first_sum]
  have hs:0< s:=ds_pos hp
  have hy':0< y:=by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,show (decimal 0).sum=0 by decide] at hy
    omega
  let f:=fun i:ℕ => y*10^i
  have hinj:Function.Injective f:=by
    intro i j he
    exact Nat.pow_right_injective (by decide:2≤10) (Nat.eq_of_mul_eq_mul_left hy' he)
  obtain ⟨i,hi,hu⟩ := supply_missing (Finset.range (xs.length+1)) f xs
    (by simp) hinj.injOn
  have hx:x ≤ y*10^i:=by
    by_contra! h
    exact hu (hg _ (Nat.mul_pos hy' (Nat.pow_pos (by decide))) h ((c_shift_sum _ _).trans hy))
  have hl:=hx.trans_lt (Nat.mul_lt_mul_of_pos_right (c_prefix_value s)
    (Nat.pow_pos (by decide):0<10^i))
  rw [←pow_add] at hl
  have:=decimal_len hl
  have:=Finset.mem_range.mp hi
  change (decimal x).length ≤ s + xs.length
  omega
lemma c_flat_length {xs:List ℕ} {k:ℕ}
    (h:∀ x ∈ xs, (decimal x).length ≤ k) :
    (xs.flatMap decimal).length ≤ xs.length*k:=by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih (fun y hy => h y (List.mem_cons_of_mem _ hy))) (h x (by simp))
section
variable {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a)
include h0 hs
lemma c_trailing {t x r M:ℕ} {l:List ℕ} (hx:x ∈ a t)
    (he:decimal (decimal x).sum=l++List.replicate r 0)
    (hM:∀ y ∈ a (J a t+1), (decimal y).count 0 ≤ M) :
    r ≤ M:=by
  by_contra! h
  obtain ⟨p,q,hx⟩ := List.append_of_mem hx
  obtain ⟨v,hv⟩ := J_rest h0 hs t
  let f:=fun y => decimal (decimal y).sum
  have hh:=g_flat (by omega:0< r) (xs:=a (J a t+1))
    (fun y hy => ⟨c_positive h0 hs _ _ hy,(hM y hy).trans_lt h⟩)
  apply hh (p.flatMap f++l) (q.flatMap f++v)
  rw [← show D a t++v=(a (J a t+1)).flatMap decimal from hv]
  rw [D,hx,List.flatMap_append,List.flatMap_cons,he]
  simp only [f,List.append_assoc]
lemma c_width_by_sum {t x:ℕ} (hx:x ∈ a t) :
    (decimal x).length≤(decimal x).sum + t:=by
  induction t with
  | zero => simp [h0 0 (by decide),firstTerms] at hx
  | succ n ih =>
    by_cases hn:11 ≤ n
    · obtain ⟨p,y,_,hy,ha⟩ := hs n hn
      rw [ha,List.mem_append,List.mem_singleton] at hx
      rcases hx with h|rfl
      · exact (ih h).trans (by omega)
      have hh:=c_shift_fresh hy.1.1 hy.1.2.2.2
      rw [c_len h0 hs] at hh
      omega
    · rw [g_read h0 hs _ 19 (by omega),initial_nineteen h0 hs] at hx
      have hh:∀ x∈[1,2,3,4,5,6,7,8,9,109,18,10,17,19,89,100,27,26,36],
          (decimal x).length≤(decimal x).sum+3:=by decide +kernel
      have hl:=hh x (List.mem_of_mem_take hx)
      by_cases h:3 ≤ n+1
      · omega
      rcases (show n=0 ∨ n=1 by omega) with rfl|rfl
      · simp at hx;subst x;decide
      · simp at hx;rcases hx with rfl|rfl <;> decide
lemma c_six {T z q M:ℕ} (hz:J a T < z)
    (hp:∀ x ∈ a z, ∃ r:ℕ, ∃ l:List ℕ,
      decimal (decimal x).sum=l++List.replicate r 0∧(decimal x).sum≤30*q*10^r)
    (hM:∀ x ∈ a (J a (J a T+1)+1), (decimal x).count 0 ≤ M) :
    T ≤ z*(30*q*10^M + z):=by
  have hw:∀ x ∈ a (J a T+1), (decimal x).length≤30*q*10^M + z:=by
    intro x hx
    obtain ⟨r,l,he,hr⟩ := hp x ((prior (first_follows h0 hs) hz).subset hx)
    have hs':=hr.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (c_trailing h0 hs hx he hM)))
    exact (c_width_by_sum h0 hs hx).trans (Nat.add_le_add hs' hz)
  have hl:=c_flat_length hw
  rw [c_len h0 hs] at hl
  exact (c_D_lower h0 hs T).trans ((J_rest h0 hs T).length_le.trans
    (hl.trans (Nat.mul_le_mul_right _ hz)))
end
lemma c_compress {z c M d k:ℕ} (hz:z≤10^d) (hc:c≤10^d)
    (he:d+(d+M+1) ≤ k) :
    z*(c*10^M + z)≤10^k:=by
  have h1:c*10^M≤10^(d+M):=by rw [pow_add];exact Nat.mul_le_mul_right _ hc
  have h2:z≤10^(d+M):=hz.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h3:c*10^M + z≤10^(d+M+1):=by rw [pow_succ];omega
  have hl:=Nat.mul_le_mul hz h3
  rw [←pow_add] at hl
  exact hl.trans (Nat.pow_le_pow_right (by decide) he)
lemma c_exponent (r:ℕ) (hr:4 ≤ r):1440*r≤10^r:=by
  induction r,hr using Nat.le_induction with
  | base => decide
  | succ r hr ih => rw [pow_succ];omega
lemma c_budget {p u:ℕ} (hp:40 ≤ p) (hu:u≤10^((9*p+(p+9)/10)/10)) :
    100*p*(u+20)≤10^p:=by
  let e:=(9*p+(p+9)/10)/10
  let r:=p-e
  have hr:4 ≤ r:=by unfold r e;omega
  have hr':p≤12*r:=by unfold r e;omega
  have he:100≤10^e:=(show 100≤10^2 by decide).trans
    (Nat.pow_le_pow_right (by decide) (by unfold e;omega))
  have h1:120*p≤10^r:=(show 120*p≤1440*r by omega).trans (c_exponent r hr)
  have he':100*(u+20)≤120*10^e:=by change u≤10^e at hu;omega
  have h:=Nat.mul_le_mul_right (10^e) h1
  rw [←pow_add,show r+e=p by unfold r e;omega] at h
  apply le_trans _ h
  calc
    _=p*(100*(u+20)):=by ring
    _ ≤ p*(120*10^e):=Nat.mul_le_mul_left _ he'
    _=_:=by ring
lemma c_square {p u:ℕ} (hp:40 ≤ p) :
    (p+1)*((u+1)*(3*(4*p)+1))+12<(4*p*(u+1))^2:=by
  have h:(p+1)*(3*(4*p)+1)+12<(4*p)^2:=by nlinarith
  calc
    _≤((p+1)*(3*(4*p)+1)+12)*(u+1):=by nlinarith
    _<(4*p)^2*(u+1):=Nat.mul_lt_mul_of_pos_right h (by omega)
    _≤(4*p)^2*(u+1)^2:=Nat.mul_le_mul_left _ (by nlinarith)
    _=_:=by ring
lemma c_binary (d:ℕ):10^d≤2^(4*d):=by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (by decide) _
lemma c_exp_align {p u h:ℕ} (hu:100*p*(u+20)≤10^p)
    (hp:40 ≤ p) (hk:10^p ≤ h) :
    9*p+(9*p+(8*p*(u+1)+50*p)+1) ≤ h/10:=by
  rw [Nat.le_div_iff_mul_le (by decide)]
  apply le_trans _ (hu.trans hk)
  nlinarith
section
variable {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a)
include h0 hs
lemma c_out_1 {T:ℕ} (hz:J a T<10^6) (hu:J a (10^6)≤2371) :
    T≤10^30:=by
  have hm:J a (J a T+1)+1≤2372:=Nat.succ_le_succ ((J_mono h0 hs hz).trans hu)
  have he:=c_six h0 hs hz (clock_piece h0 hs (by decide:8≤20) (by decide))
    (M:=20) (fun x hx => c_2372 h0 hs x ((prior (first_follows h0 hs) hm).subset hx))
  exact he.trans (by decide)
lemma c_out_2 {T:ℕ} (hz:J a T<10^18) (hu:J a (10^18)≤134000) :
    T≤10^110:=by
  have hm:J a (J a T+1)+1≤134001:=Nat.succ_le_succ ((J_mono h0 hs hz).trans hu)
  have he:=c_six h0 hs hz (clock_piece h0 hs (by decide:8≤60) (by decide))
    (M:=88) (fun x hx => c_134001 h0 hs x ((prior (first_follows h0 hs) hm).subset hx))
  exact he.trans (by decide)
lemma c_out_3 {T:ℕ} (hz:J a T<3*10^19) (hu:J a (J a (3*10^19))<13584)
    (hf:((a (J a (J a T+1))).filter (fun x => 10^14 ≤ x)).length ≤
      (3+1)*((J a (J a (J a T+1))+1)*(3*14+1))+12) :
    T≤10^12025:=by
  have hm:=J_mono h0 hs (i:=J a T+1) hz
  have hs':=(J_mono h0 hs hm).trans_lt hu
  have ht:=c_row_3 h0 hs hm hu
  have hh:=c_zeros h0 hs (hf.trans_lt (show _<2000^2 by omega)) (by decide)
  have he:=c_six h0 hs hz (clock_piece h0 hs (by decide:8≤65) (by decide))
    (M:=8811) (fun x hx => (hh x hx).trans (by omega))
  exact he.trans (c_compress (d:=20) (by decide) (by decide) (by decide))
lemma c_out_4 {T:ℕ} (hz:J a T<10^70) (hu:J a (J a (10^70))<127601)
    (hf:((a (J a (J a T+1))).filter (fun x => 10^300 ≤ x)).length ≤
      (4+1)*((J a (J a (J a T+1))+1)*(3*17+1))+12) :
    T≤10^377100:=by
  have hm:=J_mono h0 hs (i:=J a T+1) hz
  have hs':=(J_mono h0 hs hm).trans_lt hu
  have ht:=c_row_4 h0 hs hm hu
  have hh:=c_zeros h0 hs (hf.trans_lt (show _<6000^2 by omega)) (by decide)
  have he:=c_six h0 hs hz (clock_piece h0 hs (by decide:8≤233) (by decide))
    (M:=295199) (fun x hx => (hh x hx).trans (by omega))
  exact he.trans (c_compress (d:=70) le_rfl (by decide) (by decide))
lemma c_out_large {p T:ℕ} (hp:40 ≤ p) (hk:10^p ≤ H a T)
    (hz:J a T<10^(9*p)) (hu:J a (J a (10^(9*p)))≤10^((9*p+(p+9)/10)/10))
    (hf:((a (J a (J a T+1))).filter (fun x => 10^(50*p) ≤ x)).length ≤
      (p+1)*((J a (J a (J a T+1))+1)*(3*(4*p)+1))+12) :
    T≤10^((H a T)/10):=by
  let m:=J a (J a T+1)
  let u:=J a m
  have hu':u≤10^((9*p+(p+9)/10)/10):=(J_mono h0 hs (J_mono h0 hs hz)).trans hu
  have hb:=c_budget hp hu'
  have hb':u+1≤10^p:=by
    apply le_trans _ hb
    have h:u+20≤100*p*(u+20):=by
      simpa using Nat.mul_le_mul_right (u+20) (show 1≤100*p by omega)
    omega
  have ht:=clock_h h0 hs (show 8≤4*p by omega) (hb'.trans (c_binary _))
  have hh:=c_zeros h0 hs (hf.trans_lt (c_square hp)) (by omega)
  have hw:∀ x ∈ a (m+1), (decimal x).count 0≤8*p*(u+1)+50*p:=by
    intro x hx
    apply (hh x hx).trans
    apply max_le
    · change H a m+1≤_
      change H a m≤(u+1)*(2*(4*p)) at ht
      nlinarith
    · change 50*p+2*(4*p*(u+1))≤_
      exact le_of_eq (by ring)
  have he:=c_six h0 hs hz (clock_piece h0 hs (by omega:8≤4*(9*p)) (c_binary _)) hw
  have hc:30*(4*(9*p))≤10^(9*p):=by
    have hl:1080*p≤100*p*(u+20):=by nlinarith
    exact (by omega:30*(4*(9*p))≤100*p*(u+20)).trans
      (hb.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  exact he.trans (c_compress le_rfl hc (c_exp_align hb hp hk))
end
section
variable {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a)
include h0 hs
lemma c_U {T p:ℕ} (hp:40≤ p) (hk:10^p ≤ H a T)
    (ih:∀ t, H a t < H a T → t≤10^(max 30 (H a t/10))) :
    J a (J a (10^(9*p)))≤10^((9*p+(p+9)/10)/10):=by
  let d:=9*p+(p+9)/10
  let u:=J a (J a (10^(9*p)))
  have h₁:=c_exponent (p-1) (by omega)
  have ht:=clock_positive h0 hs (by omega:8≤4*(9*p)) (c_binary _)
    (by omega:0< p) (by omega)
  have he:9*p*10^(9*p)<10^d:=by
    rw [show d=9*p+(p+9)/10 by rfl,pow_add,mul_comm (9*p)]
    have h:=c_exponent ((p+9)/10) (by omega)
    exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by decide))
  have hb:H a u ≤ d:=(second_clock h0 hs ht he).2
  have hlow:=c_exponent p (by omega)
  have hlt:H a u < H a T:=by unfold d at hb;omega
  exact (ih _ hlt).trans (Nat.pow_le_pow_right (by decide) (by unfold d at hb;omega))
lemma c_u1:J a (10^6)≤2371 :=
  (c_8 h0 hs le_rfl (clock_positive_three h0 hs (by decide))).2
lemma c_u2:J a (10^18)≤134000 :=
  (c_20 h0 hs le_rfl (clock_positive_three h0 hs (by decide))).2.trans (by decide)
lemma c_u3:J a (J a (3*10^19))<13584 :=
  (c_21 h0 hs le_rfl (clock_positive_three h0 hs le_rfl)).1
lemma c_u4:J a (J a (10^70))<127601 :=
  (c_74 h0 hs le_rfl (clock_positive h0 hs (by decide:8≤233) (by decide)
    (by decide:0<5) (by decide))).1
end
section
variable {a:ℕ → List ℕ} (ini:Start a) (st:Steps a)
include ini st
lemma rough_below {z z' q:ℕ} (hq:8 ≤ q) (hz:z ≤ z') (hb:z'≤2^q) :
    rough (W a z)≤(z'+1)*(3*q+1) :=
  (rough_source ini st hq (hz.trans hb)).trans
    (Nat.mul_le_mul (hz.trans (Nat.le_succ _)) (Nat.le_succ _))
lemma p_layer {T z j L K R t e d q P:ℕ}
    (hz:z ≤ J a T) (hk:H a T ≤ K)
    (hr:rough (W a z) ≤ R) (hw:wallRange R t)
    (hg:cfGuardWitness L (10^(e+1)-1) t K)
    (h:j ≤ z) (hc:8 ≤ q ∧ J a j+1≤2^q∧9*L<10^d ∧
        cfPure L+((d+1)*((J a j+1)*(3*q+1))+12) < P):j < P:=by
  obtain ⟨y,hy,hm⟩ := g_missing ini st hz hk hr hw hg
  obtain ⟨hq,ht,hd,hb⟩ := hc
  have he:y ∉ a j:=fun hu => hm ((prior (first_follows ini st) h).subset hu)
  exact (missing_source ini st hd hq ht he hy).trans_lt hb
lemma p_row1 {T:ℕ} (hk:H a T≤1200):J a T<10^6:=by
  by_contra! h
  exact lt_irrefl _ (p_layer (e:=0) ini st h hk
    (rough_below ini st (by decide:8≤20) le_rfl (by decide))
    (wall_from_coeff cf_30 (by decide)) cf_guard_11
    le_rfl (cf_row11 (c_u1 ini st)))
lemma p_row2 {T:ℕ} (hk:H a T≤200000):J a T<10^18:=by
  by_contra! h
  exact lt_irrefl _ (p_layer (e:=1) ini st h hk
    (rough_below ini st (by decide:8≤65) (by decide:10^18≤3*10^19) (by decide))
    (wall_from_coeff cf_40 (by decide)) cf_guard_19
    le_rfl (cf_row19 (c_u2 ini st)))
lemma p_read3:J a (3*10^19)≤130000000 :=
  (c_21 ini st le_rfl (clock_positive_three ini st le_rfl)).2.1.trans (by decide)
lemma p_row3 {T:ℕ} (hk:H a T≤3800000):J a T<3*10^19:=by
  by_contra! h
  exact lt_irrefl _ (p_layer (e:=1) ini st h hk
    (rough_below ini st (by decide:8≤65) le_rfl (by decide))
    (wall_from_coeff cf_40 (by decide)) cf_guard_21
    le_rfl (cf_row21 (p_read3 ini st)))
lemma p_row4 {T:ℕ} (hk:H a T≤10^40):J a T<10^70:=by
  by_contra! h
  have bound:=p_layer (e:=1) (j:=J a (10^70)) ini st h hk
    (rough_below ini st (by decide:8≤233) le_rfl (by decide))
    (wall_weaken (wall_from_coeff cf_200 (by decide)) (by decide:200≤1000))
    cf_guard_105
    (J_le _ _) (cf_row105_lower (c_u4 ini st).le)
  exact lt_irrefl _ (p_layer (e:=1) ini st h hk
    (rough_below ini st (by decide:8≤233) le_rfl (by decide))
    (wall_weaken (wall_from_coeff cf_200 (by decide)) (by decide:200≤1000))
    cf_guard_105
    le_rfl (cf_row105_upper bound.le))
lemma p_out1 {T:ℕ} (hk:H a T≤1200):T≤10^30 :=
  c_out_1 ini st (p_row1 ini st hk) (c_u1 ini st)
lemma p_out2 {T:ℕ} (hk:H a T≤200000):T≤10^110 :=
  c_out_2 ini st (p_row2 ini st hk) (c_u2 ini st)
lemma p_out3 {T:ℕ} (hk:H a T≤3800000):T≤10^12025:=by
  have hz:=p_row3 ini st hk
  have hm:=J_mono ini st (i:=J a T+1) hz
  have hu:=c_u3 ini st
  have hh:=(J_mono ini st hm).trans_lt hu
  have he:130000000 < cfPure 14:=by
    rw [cfPure_eval (D:=3) (by decide)]
    decide +kernel
  exact c_out_3 ini st hz hu
    (wide_exception ini st (by decide) (by decide) (by omega)
      ((hm.trans (p_read3 ini st)).trans_lt he))
lemma p_out4 {T:ℕ} (hk:H a T≤10^40):T≤10^377100:=by
  have hz:=p_row4 ini st hk
  have hm:=J_mono ini st (i:=J a T+1) hz
  have hu:=c_u4 ini st
  have hh:=(J_mono ini st hm).trans_lt hu
  have he:10^70 < cfPure 300:=by
    rw [cfPure_eval (D:=4) (by decide)]
    decide +kernel
  exact c_out_4 ini st hz hu
    (wide_exception ini st (by decide) (by decide) (by omega)
      ((hm.trans (J_le _ _)).trans_lt he))
end

/-! Charges for short words with excessive zeros -/
lemma c_sum_positive {x s:ℕ} (he:(decimal x).sum=s) (hs:0< s):0< x:=by
  by_contra! hz
  rw [Nat.eq_zero_of_le_zero hz,show (decimal 0).sum=0 by decide] at he
  omega
lemma c_wide_fresh {xs:List ℕ} {L w b s m:ℕ}
    (hf:(xs.filter (fun x => 10^L ≤ x)).length < cf w b)
    (hb:0< b) (hs:b≤ s) (hm:s-b≤9*m) :
    ∃ y ∉ xs, (decimal y).sum=s ∧ y<10^(m+w+L):=by
  let ys:=xs.filter (fun x => 10^L ≤ x)
  let zs:=ys.map (fun x => x/10^L)
  have hh:zs.toFinset.card < cf w b:=by
    apply zs.toFinset_card_le.trans_lt
    simpa [zs,ys] using hf
  obtain ⟨x,hx,he,hu⟩ := cf_suffix_fresh _ hh hs hm
  have hl:10^L ≤ x*10^L:=by
    simpa using Nat.mul_le_mul_right (10^L)
      (show 1 ≤ x from c_sum_positive he (hb.trans_le hs))
  refine ⟨x*10^L,?_,(c_shift_sum x L).trans he,?_⟩
  · intro h
    apply hx
    exact List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨_,List.mem_filter.mpr ⟨h,by simp [hl]⟩,Nat.mul_div_cancel _ (Nat.pow_pos (by decide))⟩)
  · rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_right hu (Nat.pow_pos (by decide))
lemma c_same_fresh {xs:List ℕ} {w b s m:ℕ}
    (hf:(xs.filter (fun x => (decimal x).sum == s)).length < cf w b)
    (hs:b≤ s) (hm:s-b≤9*m) :
    ∃ y ∉ xs, (decimal y).sum=s ∧ y<10^(m+w):=by
  obtain ⟨x,hx,he,hu⟩ := cf_suffix_fresh _ ((List.toFinset_card_le _).trans_lt hf) hs hm
  exact ⟨x,fun h => hx (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨h,beq_iff_eq.mpr he⟩)),he,hu⟩
section
variable {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a)
include h0 hs
lemma c_earlier {T x:ℕ} (hx:x ∈ a T) (hl:3<(decimal x).length) :
    ∀ y:ℕ, 0 < y → y < x→(decimal y).sum=(decimal x).sum → y ∈ a T:=by
  induction T with
  | zero => simp [h0 0 (by decide),firstTerms] at hx
  | succ n ih =>
    by_cases hn:11≤ n
    · obtain ⟨p,z,_,hg,ha⟩ := hs n hn
      rw [ha,List.mem_append,List.mem_singleton] at hx
      intro y hy hyx he
      apply (prior (first_follows h0 hs) (Nat.le_succ n)).subset
      rcases hx with h|rfl
      · exact ih h _ hy hyx he
      · exact hg.1.2.2.2 _ hy hyx he
    · rw [g_read h0 hs _ 19 (by omega),initial_nineteen h0 hs] at hx
      exact False.elim (hl.not_ge (decimal_len (k:=3) ((c_seed_11 _ (by omega)).1 x hx).2))
lemma c_gap_exclude {T x L w b:ℕ}
    (hf:((a T).filter (fun x => 10^L ≤ x)).length < cf w b)
    (hb:0< b) (hx:x∈a T) (hs':b≤(decimal x).sum) :
    (decimal x).count 0 ≤ max 3 (L+w):=by
  by_contra! h
  have ht:=write_word_stats (decimal x) (fun _ hd => word_digits hd)
  have hl:3<(decimal x).length:=by omega
  obtain ⟨y,hy,he,hu⟩ := c_wide_fresh hf hb hs'
    (by omega:(decimal x).sum-b≤9*nonzeros (decimal x))
  apply hy
  apply c_earlier h0 hs hx hl _ (c_sum_positive he (hb.trans_le hs')) _ he
  by_contra! he'
  have:=decimal_len (he'.trans_lt hu)
  omega
lemma c_gap_lower {T x k s:ℕ} (hx:x∈a T) (he:(decimal x).sum=s)
    (hk:3≤ k) (hz:k≤(decimal x).count 0) :
    cf k s≤((a T).filter (fun y => (decimal y).sum == s)).length:=by
  have hp:=ds_pos (c_positive h0 hs _ x hx)
  have ht:=write_word_stats (decimal x) (fun _ hd => word_digits hd)
  have hl:k<(decimal x).length:=by omega
  rw [cf_card]
  apply le_trans _ (List.toFinset_card_le _)
  apply Finset.card_le_card
  intro y hy
  obtain ⟨hu,he'⟩ := Finset.mem_filter.mp hy
  apply List.mem_toFinset.mpr
  refine List.mem_filter.mpr ⟨?_,beq_iff_eq.mpr he'⟩
  apply c_earlier h0 hs hx (by omega) _ (c_sum_positive he' (by omega)) _ (he'.trans he.symm)
  by_contra! h
  exact hl.not_ge (decimal_len (h.trans_lt (Finset.mem_range.mp hu)))
end
def c_alternatives (xs:List ℕ) (s w:ℕ) (r:ℕ → ℕ):Prop :=
  ∀ d e:ℕ, 0 < d → d<10 → e < r d →
    ∃ y ∉ xs, (decimal y).sum=(10*s+d)*10^e ∧ y<10^w
lemma c_extend_digits {s d:ℕ} (hs:0< s) (hd:d<10) (e:ℕ) :
    decimal ((10*s+d)*10^e)=decimal s++(d :: List.replicate e 0):=by
  have hp:0<10*s+d:=by omega
  have ht:=Nat.digits_base_pow_mul (k:=e) (b:=10) (m:=10*s+d) (by decide) hp
  rw [mul_comm,decimal,ht,Nat.digits_def' (by decide:1<10) hp,
    show (10*s+d)%10=d by omega,show (10*s+d)/10=s by omega]
  simp [decimal]
section
variable {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a)
include h0 hs
lemma c_buffer_four (n:ℕ) (hn:19 ≤ n):(D a n).length+4≤(W a n).length:=by
  induction n,hn using Nat.le_induction with
  | base =>
    rw [D,W,initial_nineteen h0 hs]
    decide +kernel
  | succ n _ ih =>
    obtain ⟨x,hx⟩ := first_follows h0 hs n
    have hw:=c_token_width x
    unfold D W at ih ⊢
    rw [source_step hx,read_step hx,List.length_append,List.length_append]
    omega
lemma c_charge_extension {n T s w:ℕ} {r:ℕ → ℕ}
    (hn:19 ≤ n) (hnT:n ≤ T)
    (hs':0< s) (hu:s<1000) (halt:c_alternatives (a T) s w r)
    {x:ℕ} (ha:a (n+1)=a n++[x]) (he:(decimal x).sum=s) (hl:10^w≤ x) :
    ∃ d:ℕ, 0 < d ∧ d<10 ∧
      D a (n+1)++(d :: List.replicate (r d) 0) <+: D a (n+1+1):=by
  obtain ⟨p,x',hp,hx,ax⟩ := hs n (by omega)
  have hx':=List.append_cancel_left (ax.symm.trans ha)
  have ht:x'=x:=List.singleton_inj.mp hx'
  subst x'
  obtain ⟨q,y,hq,hy,ay⟩ := hs (n+1) (by omega)
  obtain ⟨v,hv,hv'⟩ := hx.1.2.2.1
  rw [he] at hv
  have hn':v≠[]:=by
    have h:=c_buffer_four h0 hs n hn
    have h':=decimal_len (k:=3) hu
    rw [D,W,hp,hv,List.length_append,List.length_append] at h
    intro he'
    rw [he',List.length_nil] at h
    omega
  obtain ⟨d,l,rfl⟩ := List.exists_cons_of_ne_nil hn'
  have hd:d≠0:=by simpa using hv'
  have hd':=gap_digit hp d (by simp [hv])
  obtain ⟨e,u,hu,hu'⟩ := gap_zeros l
  have hr:r d ≤ e:=by
    by_contra! he'
    obtain ⟨z,hz,hsz,hz'⟩ := halt d e (by omega) hd' he'
    have hzp:=c_sum_positive hsz (Nat.mul_pos (by omega) (Nat.pow_pos (by decide)))
    have hzu:z ∉ a n:=fun h => hz ((prior (first_follows h0 hs) hnT).subset h)
    have hxz:=greedy_le hx hzp hzu
      ⟨u,by rw [hsz,c_extend_digits hs' hd',hv,hu,List.append_assoc,List.cons_append],hu'⟩
    exact hz'.not_ge (hl.trans hxz)
  have hq':q=(d :: List.replicate e 0)++(u++decimal x):=by
    rw [source_step ha,read_step ha,hp,he,hv,hu,List.append_assoc,List.append_assoc] at hq
    rw [List.append_assoc] at hq
    have h:=List.append_cancel_left (List.append_cancel_left hq)
    simpa only [List.append_assoc,List.cons_append] using h.symm
  obtain ⟨v,hv,hv'⟩ := hy.1.2.2.1
  have hy':=entire_chunk (hv.symm.trans hq') (digit_nonempty (ds_pos hy.1.1)) hv'
  have hsuf:d :: List.replicate (r d) 0 <+: d :: List.replicate e 0 :=
    ⟨List.replicate (e-r d) 0, by rw [List.cons_append,← List.replicate_add,Nat.add_sub_of_le hr]⟩
  refine ⟨d,by omega,hd',?_⟩
  unfold D
  rw [read_step ay]
  exact prepend _ (hsuf.trans hy')
end
def c_long (s w x:ℕ):Bool:=(decimal x).sum == s && decide (10^w ≤ x)
lemma c_short_long {xs:List ℕ} (hn:xs.Nodup) (s w:ℕ) :
    (xs.filter (fun y => (decimal y).sum == s)).length ≤
      cf w s+(xs.filter (c_long s w)).length:=by
  let short:=fun y => (decimal y).sum == s && decide (y<10^w)
  have hs:(xs.filter short).length ≤ cf w s:=by
    rw [← List.toFinset_card_of_nodup (hn.filter _),cf_card]
    apply Finset.card_le_card
    intro y hy
    obtain ⟨_,he⟩ := List.mem_filter.mp (List.mem_toFinset.mp hy)
    obtain ⟨he',hy'⟩ := Bool.and_eq_true _ _ |>.mp he
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (of_decide_eq_true hy'),beq_iff_eq.mp he'⟩
  apply le_trans _ (Nat.add_le_add_right hs _)
  clear hs hn
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h:(decimal x).sum == s <;> by_cases hl:10^w≤ x <;>
      simp [List.filter_cons,short,c_long,h,hl,
        show x<10^w ↔ ¬10^w≤ x from not_le.symm] at ih ⊢ <;> omega
lemma c_long_one (s w x:ℕ) (xs:List ℕ) :
    ((xs++[x]).filter (c_long s w)).length≤(xs.filter (c_long s w)).length+1:=by
  rw [List.filter_append,List.length_append]
  exact Nat.add_le_add_left (List.length_filter_le _ _) _
section
variable {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a)
include h0 hs
lemma c_long_initial {i s w:ℕ} (hi:i≤19) (hw:3≤ w) :
    ((a i).filter (c_long s w)).length=0:=by
  have h:∀ x ∈ a 19, x<1000:=by rw [initial_nineteen h0 hs];decide
  rw [List.length_eq_zero_iff,List.filter_eq_nil_iff]
  intro x hx
  have hl:x<10^w:=(h x ((prior (first_follows h0 hs) hi).subset hx)).trans_le
    (Nat.pow_le_pow_right (by decide:0<10) hw)
  simp [c_long,hl.not_ge]
lemma c_long_upper {T s w:ℕ} {r:ℕ → ℕ}
    (hs':0< s) (hu:s<1000) (hw:3≤ w) (halt:c_alternatives (a T) s w r)
    {Q:List ℕ → ℕ} (hq:∀ {u v:List ℕ}, u <+: v → Q u ≤ Q v)
    (hinc:∀ (u:List ℕ) (d:ℕ), 0< d → d<10 →
      Q (u++decimal s)+1 ≤ Q ((u++decimal s)++(d :: List.replicate (r d) 0))) :
    ((a T).filter (c_long s w)).length ≤ Q (W a (J a T+1))+1:=by
  have step (i:ℕ) (hi:19 ≤ i) (hiT:i+1≤ T) :
      ((a i).filter (c_long s w)).length ≤ Q (D a (i+1)):=by
    induction i,hi using Nat.le_induction with
    | base => rw [c_long_initial h0 hs le_rfl hw];omega
    | succ i hi ih =>
      obtain ⟨x,hx⟩ := first_follows h0 hs i
      have hh:=ih (by omega)
      rw [hx,List.filter_append,List.length_append]
      by_cases ht:c_long s w x
      · have he:(decimal x).sum=s∧10^w≤ x:=by simpa [c_long] using ht
        obtain ⟨d,hd,hd',hh'⟩ := c_charge_extension h0 hs hi (by omega:i≤ T)
          hs' hu halt hx he.1 he.2
        have hb:=hq hh'
        have hh₁:D a (i+1)=D a i++decimal s:=by rw [D,D,read_step hx,he.1]
        rw [hh₁] at hh hb
        have hc:=(hinc (D a i) d hd hd').trans hb
        rw [List.filter_cons,if_pos ht,List.filter_nil,List.length_singleton]
        exact (Nat.add_le_add_right hh _).trans hc
      · rw [List.filter_cons,if_neg ht,List.filter_nil,List.length_nil,add_zero]
        exact hh.trans (hq (D_mono h0 hs (by omega)))
  by_cases h:T≤19
  · rw [c_long_initial h0 hs h hw];omega
  obtain ⟨x,hx⟩ := first_follows h0 hs (T-1)
  have hh:=step (T-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega:1≤ T)] at hh hx
  rw [hx]
  exact (c_long_one _ _ _ _).trans
    (Nat.add_le_add_right (hh.trans (hq (J_rest h0 hs T))) _)
lemma c_all_distinct (T:ℕ):(a T).Nodup:=by
  rcases le_total 19 T with h|h
  · exact c_distinct h0 hs _ h
  exact (c_distinct h0 hs _ le_rfl).sublist
    (prior (first_follows h0 hs) h).sublist
lemma c_gap_upper {T s w:ℕ} {r:ℕ → ℕ}
    (hs':0< s) (hu:s<1000) (hw:3≤ w) (halt:c_alternatives (a T) s w r)
    {Q:List ℕ → ℕ} (hq:∀ {u v:List ℕ}, u <+: v → Q u ≤ Q v)
    (hinc:∀ (u:List ℕ) (d:ℕ), 0< d → d<10 →
      Q (u++decimal s)+1 ≤ Q ((u++decimal s)++(d :: List.replicate (r d) 0))) :
    ((a T).filter (fun y => (decimal y).sum == s)).length ≤
      cf w s + Q (W a (J a T+1))+1:=by
  have h:=c_short_long (c_all_distinct h0 hs T) s w
  have hl:=c_long_upper h0 hs hs' hu hw halt hq hinc
  omega
lemma c_gap_rank {T x k s w:ℕ} {r:ℕ → ℕ}
    (hx:x∈a T) (he:(decimal x).sum=s) (hk:3≤ k) (hz:k≤(decimal x).count 0)
    (hu:s<1000) (hw:3≤ w) (halt:c_alternatives (a T) s w r)
    {Q:List ℕ → ℕ} (hq:∀ {u v:List ℕ}, u <+: v → Q u ≤ Q v)
    (hinc:∀ (u:List ℕ) (d:ℕ), 0< d → d<10 →
      Q (u++decimal s)+1 ≤ Q ((u++decimal s)++(d :: List.replicate (r d) 0))) :
    cf k s ≤ cf w s + Q (W a (J a T+1))+1 :=
  (c_gap_lower h0 hs hx he hk hz).trans
    (c_gap_upper h0 hs (he ▸ ds_pos (c_positive h0 hs _ x hx)) hu hw halt hq hinc)
end
lemma c_fee_next (s r:ℕ) (u:List ℕ) (d:ℕ) (hd:0< d) (_:d<10) :
    c_fee r (u++decimal s)+1 ≤
      c_fee r ((u++decimal s)++(d :: List.replicate r 0)):=by
  have hd':d≠0:=by omega
  rw [c_fee_add _ _ (d :: List.replicate r 0) (by simp [hd'])]
  exact Nat.add_le_add_left (c_fee_positive hd' le_rfl (List.prefix_refl _)) _
def c_head_two (r:ℕ → ℕ):List ℕ → Bool
  | [] => false
  | d :: v => decide (0 < d ∧ List.replicate (r d) 0 <+: v)
def c_two (r:ℕ → ℕ):List ℕ → ℕ
  | [] => 0
  | d :: v => c_two r v + if d=2 ∧ c_head_two r v then 1 else 0
lemma c_two_head_pre {r:ℕ → ℕ} {v:List ℕ} (hv:c_head_two r v) (z:List ℕ) :
    c_head_two r (v++z):=by
  cases v with
  | nil => simp [c_head_two] at hv
  | cons d v =>
    simp only [c_head_two,decide_eq_true_eq,List.cons_append] at hv ⊢
    exact ⟨hv.1,hv.2.trans (List.prefix_append _ _)⟩
lemma c_two_mono {r:ℕ → ℕ} {u v:List ℕ} (h:u <+: v):c_two r u ≤ c_two r v:=by
  obtain ⟨z,rfl⟩ := h
  induction u with
  | nil => exact Nat.zero_le _
  | cons d v ih =>
    rw [List.cons_append,c_two,c_two]
    apply Nat.add_le_add ih
    split
    · rename_i he
      rw [if_pos (And.intro he.1 (c_two_head_pre he.2 z))]
    · exact Nat.zero_le _
lemma c_two_next (r:ℕ → ℕ) (u:List ℕ) (d:ℕ) (hd:0< d) (_:d<10) :
    c_two r (u++decimal 2)+1 ≤
      c_two r ((u++decimal 2)++(d :: List.replicate (r d) 0)):=by
  rw [show decimal 2=[2] by decide]
  induction u with
  | nil =>
    simp [c_two,c_head_two,hd]
  | cons x u ih =>
    simp only [List.cons_append,c_two]
    by_cases h:x=2 ∧ c_head_two r (u++[2])
    · rw [if_pos h,if_pos (And.intro h.1 (c_two_head_pre h.2 _))]
      omega
    · rw [if_neg h];omega
section
variable {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a)
include h0 hs
lemma c_fee_upper {T s w r:ℕ}
    (hs':0< s) (hu:s<1000) (hw:3≤ w)
    (halt:c_alternatives (a T) s w (fun _ => r)) :
    ((a T).filter (fun y => (decimal y).sum == s)).length ≤
      cf w s + c_fee r (W a (J a T+1))+1 :=
  c_gap_upper h0 hs hs' hu hw halt c_fee_mono (c_fee_next s r)
lemma c_fee_rank {T x k s w r:ℕ}
    (hx:x∈a T) (he:(decimal x).sum=s) (hk:3≤ k) (hz:k≤(decimal x).count 0)
    (hu:s<1000) (hw:3≤ w)
    (halt:c_alternatives (a T) s w (fun _ => r)) :
    cf k s ≤ cf w s + c_fee r (W a (J a T+1))+1 :=
  c_gap_rank h0 hs hx he hk hz hu hw halt c_fee_mono (c_fee_next s r)
lemma c_two_rank {T x k w:ℕ} {r:ℕ → ℕ}
    (hx:x∈a T) (he:(decimal x).sum=2) (hk:3≤ k) (hz:k≤(decimal x).count 0)
    (hw:3≤ w) (halt:c_alternatives (a T) 2 w r) :
    cf k 2 ≤ cf w 2 + c_two r (W a (J a T+1))+1 :=
  c_gap_rank h0 hs hx he hk hz (by decide) hw halt c_two_mono (c_two_next r)
end
lemma c_frequency_rough {s:ℕ} (hs:0< rough (decimal s)) (xs:List ℕ) :
    (xs.filter (fun x => (decimal x).sum == s)).length ≤
      rough (xs.flatMap (fun y => decimal (decimal y).sum)):=by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [List.filter_cons,List.flatMap_cons]
    apply le_trans _ (rough_join _ _).1
    split
    · rename_i h
      rw [beq_iff_eq.mp h,List.length_cons]
      omega
    · exact ih.trans (Nat.le_add_left _ _)
lemma c_huge_count {p:ℕ} (hp:40≤ p) :
    (p+3)*(10^(4*p)*(3*(16*p)+1))+12 < cf (10^(p-3)*5) 5:=by
  let e:=(p-15)/2
  have h₀:=c_exponent e (by unfold e;omega)
  have h₁:p+4≤10^e:=by unfold e at *;omega
  have h₂:3*(16*p)+13≤10^e:=by unfold e at *;omega
  have h₃:0<10^(4*p):=Nat.pow_pos (by decide)
  have h₄:=Nat.mul_le_mul h₁ (Nat.mul_le_mul_left (10^(4*p)) h₂)
  have h₅:(p+3)*(10^(4*p)*(3*(16*p)+1))+12 <
      (p+4)*(10^(4*p)*(3*(16*p)+13)):=by nlinarith
  apply (h₅.trans_le h₄).trans_le
  apply le_trans _ (cf_units le_rfl)
  rw [←pow_add,←pow_add,←pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by unfold e;omega)
lemma c_huge_price {p K s d e:ℕ} (hp:40≤ p) (hk:10^p ≤ K)
    (hl:2≤ s) (hs:s≤4) (hd:d<10) (he:e< p) :
    ((10*s+d)*10^e-5+8)/9+10^(p-3)*5≤(if s=2 then 2*K/5 else 4*K/5):=by
  have hx:10^p=10^(p-1)*10:=by rw [←pow_succ,Nat.sub_add_cancel (by omega:1≤ p)]
  have hy:10^p=10^(p-3)*1000:=by
    rw [show (1000:ℕ)=10^3 by decide,←pow_add,Nat.sub_add_cancel (by omega:3≤ p)]
  have hz:0<10^(p-3):=Nat.pow_pos (by decide)
  have hw:10^e≤10^(p-1):=Nat.pow_le_pow_right (by decide) (by omega)
  split
  · have:=Nat.mul_le_mul (show 10*s+d≤29 by omega) hw
    omega
  · have:=Nat.mul_le_mul (show 10*s+d≤49 by omega) hw
    omega
section
variable {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a)
include h0 hs
lemma c_huge_alt {T p K s:ℕ} (hp:40≤ p) (hk:10^p≤ K)
    (hn:J a T+1≤10^(4*p)) (hs':2≤ s) (hu:s≤4) :
    c_alternatives (a T) s (if s=2 then 2*K/5 else 4*K/5) (fun _ => p):=by
  intro d e hd hd' he
  let v:=(10*s+d)*10^e
  have hv:5≤ v:=by
    have:=Nat.le_mul_of_pos_right (10*s+d) (Nat.pow_pos (by decide:0<10) (n:=e))
    unfold v
    omega
  have ht:0 < rough (decimal s):=by interval_cases s <;> decide
  have hv':0 < rough (decimal v):=by
    rw [show v=(10*s+d)*10^e by rfl,c_extend_digits (by omega) hd' e]
    exact lt_of_lt_of_le ht (rough_le (List.prefix_append _ _))
  have hle:J a T+1≤2^(16*p):=by
    rw [show 16*p=4*(4*p) by omega]
    exact hn.trans (c_binary _)
  have hc:=rough_read h0 hs (by omega:8≤16*p) hle
  have hw:=(c_frequency_rough hv' (a T)).trans hc
  have hw':((a T).filter (fun x => (decimal x).sum == v)).length < cf (10^(p-3)*5) 5:=by
    apply lt_of_le_of_lt hw
    apply lt_of_le_of_lt _ (c_huge_count hp)
    have h:=Nat.mul_le_mul hn (show 3*(16*p)≤3*(16*p)+1 by omega)
    have hh:=Nat.le_mul_of_pos_left (10^(4*p)*(3*(16*p)+1)) (by omega:0< p+3)
    omega
  obtain ⟨y,hy,he',hz⟩ := c_same_fresh hw' hv (by omega:v-5≤9*((v-5+8)/9))
  exact ⟨y,hy,he',hz.trans_le (Nat.pow_le_pow_right (by decide)
    (c_huge_price hp hk hs' hu hd' he))⟩
lemma c_huge_small {T x p K:ℕ} (hp:40≤ p) (hk:10^p≤ K)
    (hn:J a T+1≤10^(4*p))
    (hf:((a T).filter (fun y => 10^(K/3) ≤ y)).length ≤
      (p+2+1)*((J a T+1)*(3*(16*p)+1))+12)
    (hx:x∈a T) (hz:K-1≤(decimal x).count 0) :
    (decimal x).sum≤4:=by
  have hh:=Nat.mul_le_mul_left (p+3) (Nat.mul_le_mul_right (3*(16*p)+1) hn)
  have ht:=(hf.trans (Nat.add_le_add_right hh 12)).trans_lt (c_huge_count hp)
  by_contra! h
  have hl:=c_gap_exclude h0 hs ht (by decide) hx h
  have hy:10^p=10^(p-3)*1000:=by
    rw [show (1000:ℕ)=10^3 by decide,←pow_add,Nat.sub_add_cancel (by omega:3≤ p)]
  have hpos:0<10^(p-3):=Nat.pow_pos (by decide)
  omega
end
section
open Finset
lemma cf_positions_intro {x L s:ℕ} {u w v:List ℕ} (k:ℕ)
    (hl:(decimal x).length ≤ L) (hs:(decimal x).sum=s)
    (he:decimal x=u++(w++v)) :
    (x,v.length+k) ∈ cfPositions L s k w:=by
  let t:=List.replicate (L-(decimal x).length) 0
  let b:=v.reverse++(u.reverse++t)
  have hd:∀ d ∈ decimal x, d<10 :=
    fun _ h => Nat.digits_lt_base (by decide:1<10) (List.mem_reverse.mp h)
  have hlen:=congrArg List.length he
  rw [List.length_append,List.length_append] at hlen
  rw [he,List.sum_append,List.sum_append] at hs
  rw [he] at hd
  have hb:b ∈ cfWords 10 (L-w.length) (s-w.sum):=by
    apply (cf_mem_word (by decide:1<10)).mpr
    refine ⟨?_,?_,?_⟩
    · simp only [b,t,List.length_replicate,List.length_append,List.length_reverse]
      omega
    · simp [b,t,List.sum_replicate]
      omega
    · intro d h
      simp only [b,List.mem_append,List.mem_reverse] at h
      rcases h with h|h|h
      · apply hd
        simp [h]
      · apply hd
        simp [h]
      · have:d=0:=(List.mem_replicate.mp h).2
        omega
  have hmark:Nat.ofDigits 10 (cfInsert w v.length b)=x:=by
    have hh:cfInsert w v.length b=(decimal x).reverse++t:=by
      unfold cfInsert b
      rw [←List.length_reverse (as:=v),List.take_left,List.drop_left,he,List.reverse_append,
        List.reverse_append]
      simp only [List.append_assoc]
    rw [hh]
    simp only [decimal,List.reverse_reverse,t,Nat.ofDigits_append_replicate_zero,Nat.ofDigits_digits]
  unfold cfPositions
  rw [if_pos (by omega)]
  exact Finset.mem_image.mpr ⟨(v.length,b),Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (by omega),hb⟩,Prod.ext hmark rfl⟩
lemma cf_zero_positions (h p s:ℕ) :
    (cfPositions (h+p) s 0 (List.replicate p 0)).card=(h+1)*cf h s:=by
  rw [cf_positions_card _ _ _ (by
    intro d hd
    rw [(List.mem_replicate.mp hd).2]
    decide)]
  simp [List.sum_replicate]
end
section
open Finset
lemma cf_fee_hits (x p:ℕ) (w:List ℕ) (U:Finset (ℕ × ℕ))
    (h:∀ (l:List ℕ) (d:ℕ) (u:List ℕ), d≠0 →
      w=l++d :: (List.replicate p 0++u)→(x,u.length) ∈ U) :
    c_fee p w≤(U.filter (fun e => e.1=x ∧ e.2+p < w.length)).card:=by
  induction w with
  | nil => exact Nat.zero_le _
  | cons d w ih =>
    have hh:=ih (fun l e u he hw => h (d::l) e u he (by rw [hw,List.cons_append]))
    let S:=U.filter (fun e => e.1=x ∧ e.2+p < w.length)
    let V:=U.filter (fun e => e.1=x ∧ e.2+p<(d::w).length)
    have hsub:S ⊆ V:=by
      intro y hy
      obtain ⟨hm,he,hl⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨hm,he,by rw [List.length_cons];omega⟩
    rw [c_fee]
    split
    · rename_i hz
      obtain ⟨u,hu⟩ := hz.2
      have he:=h [] d u hz.1 (by rw [hu,List.nil_append])
      have hl:w.length=p+u.length:=by rw [←hu,List.length_append,List.length_replicate]
      have hlt:S.card < V.card:=by
        apply Finset.card_lt_card
        refine ⟨hsub,?_⟩
        intro hbad
        have hn:(x,u.length) ∈ V:=Finset.mem_filter.mpr
          ⟨he,rfl,by dsimp only;rw [List.length_cons];omega⟩
        have hf:u.length+p < w.length:=(Finset.mem_filter.mp (hbad hn)).2.2
        omega
      exact Nat.succ_le_of_lt (hh.trans_lt hlt)
    · rw [add_zero]
      exact hh.trans (Finset.card_le_card hsub)
lemma cf_fee_fibers {p:ℕ} {xs:List ℕ} (hn:xs.Nodup) {U:Finset (ℕ × ℕ)}
    (h:∀ x ∈ xs, c_fee p (decimal x)≤(U.filter (fun q => q.1=x)).card) :
    c_fee p (xs.flatMap decimal) ≤ U.card:=by
  induction xs generalizing U with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp hn
    have h0:=h x (by simp)
    have ht:=ih hn (U:=U.filter (fun q => q.1 ≠ x)) (by
      intro y hy
      apply (h _ (List.mem_cons_of_mem _ hy)).trans
      apply Finset.card_le_card
      intro q hq
      obtain ⟨hu,he⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hu,fun h' => hx (by
        rw [←h',he];exact hy)⟩,he⟩)
    rw [List.flatMap_cons,c_fee_add _ _ _ (head_of_source xs)]
    exact (Nat.add_le_add h0 ht).trans (Finset.card_filter_add_card_filter_not _).le
lemma cf_fee_zero {p h s:ℕ} {xs:List ℕ} (hn:xs.Nodup)
    (hxs:∀ x ∈ xs, (decimal x).length ≤ h+p∧(decimal x).sum=s) :
    c_fee p (xs.flatMap decimal)≤(h+1)*cf h s:=by
  rw [←cf_zero_positions]
  apply cf_fee_fibers hn
  intro x hx
  have he (l:List ℕ) (d:ℕ) (u:List ℕ) (_hd:d≠0)
      (hw:decimal x=l++d :: (List.replicate p 0++u)) :
      (x,u.length) ∈ cfPositions (h+p) s 0 (List.replicate p 0):=by
    exact cf_positions_intro (u:=l++[d]) (v:=u) 0 (hxs x hx).1 (hxs x hx).2
      (by rw [hw,List.append_assoc];rfl)
  exact (cf_fee_hits x p (decimal x) _ he).trans
    (Finset.card_le_card (fun _ h' => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp h').1,(Finset.mem_filter.mp h').2.1⟩))
lemma cf_fee_digit (p:ℕ) (xs:List ℕ):c_fee p xs ≤ xs.sum:=by
  induction xs with
  | nil => exact le_rfl
  | cons d xs ih =>
    rw [c_fee,List.sum_cons]
    split <;> omega
lemma cf_fee_length {p s:ℕ} {xs:List ℕ}
    (hxs:∀ x ∈ xs, (decimal x).sum=s) :
    c_fee p (xs.flatMap decimal) ≤ s*xs.length:=by
  induction xs with
  | nil => simp [c_fee]
  | cons x xs ih =>
    rw [List.flatMap_cons,c_fee_add _ _ _ (head_of_source xs),List.length_cons,
      Nat.mul_succ,add_comm]
    exact Nat.add_le_add (ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy)))
      ((cf_fee_digit _ _).trans_eq (hxs _ (by simp)))
lemma cf_fee_bounds {p h s:ℕ} {xs:List ℕ} (hp:1 ≤ p) (hn:xs.Nodup)
    (hxs:∀ x ∈ xs, (decimal x).length ≤ h+p∧(decimal x).sum=s) :
    c_fee p (xs.flatMap decimal)≤(h+p)*cf h s ∧
    c_fee p (xs.flatMap decimal) ≤ s*cf (h+p) s:=by
  refine ⟨(cf_fee_zero hn hxs).trans (Nat.mul_le_mul_right _ (by omega)),?_⟩
  apply le_trans (cf_fee_length (fun x hx => (hxs x hx).2))
  apply Nat.mul_le_mul_left
  rw [←List.toFinset_card_of_nodup hn,cf_card]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hl,hs⟩ := hxs x (List.mem_toFinset.mp hx)
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    ((Nat.digits_length_le_iff (by decide:1<10) x).mp
      (by simpa [decimal] using hl)),hs⟩
end
section
open Finset
lemma cf_pow_cancel {x y j:ℕ} (hj:0 < j) (h:x^j ≤ y^j):x ≤ y:=by
  by_contra! he
  exact h.not_gt (Nat.pow_lt_pow_left he (by omega))
lemma cf_large_poly {p:ℕ} (hp:40 ≤ p):(6000*p^2)^5≤10^p:=by
  induction p,hp using Nat.le_induction with
  | base => decide +kernel
  | succ p hp ih =>
    have hf:2*(6000*(p+1)^2)≤3*(6000*p^2):=by nlinarith
    have hh:=Nat.pow_le_pow_left hf 5
    rw [mul_pow,mul_pow 3] at hh
    rw [pow_succ 10]
    omega
lemma cf_large_gate {L s t K r:ℕ} {v:ℕ × ℕ × ℕ}
    (hn:¬ cfGuardWitness L s t K) (hv:cfGate t K r v) :
    cfGuardTerm L s v (fun _ => r) ≤ K:=by
  by_contra! hh
  apply hn
  apply cf_guard_witness {v} r
  · intro p hp
    rwa [Finset.mem_singleton.mp hp]
  · simpa only [Finset.sum_singleton] using hh
lemma cf_large_rank_cut {p h s:ℕ} (hp:40 ≤ p)
    (hs:s≤9*h) (hr:cf (h+p-1) s≤10^(4*p)) (hh:9*p≤2*h) :
    s<9*p-9:=by
  by_contra! e
  have hc:=(cf_linear_110 hp).trans_le ((cf_mono _ (by omega :
    110*p/20-1 ≤ h+p-1)).trans (cf_mono_sum _ e (by omega)))
  exact hc.not_ge hr
lemma cf_large_sum_cap {p h s:ℕ} (hp:40 ≤ p)
    (hs:s≤9*h) (hr:cf (h+p-1) s≤10^(4*p)):s≤41*p:=by
  by_cases hh:9*p≤2*h
  · have:=cf_large_rank_cut hp hs hr hh
    omega
  · omega
lemma cf_high_deficit {p h s K W q:ℕ} (hp:40 ≤ p) (hK:K<10^(p+1))
    (hh:18*p≤10*h) (hs:9*(h-p/20-6)<2*s)
    (hn:¬ cfGuardWitness (h+p-1) s (10*p) K)
    (hw:W ≤ h-p/20-5) (hq:q≤2*p) (hc:10^(p+1) < cf W q) :
    9*h-s < q+9*(p/20)+26:=by
  by_contra! hd
  have hgate:cfGate (10*p) K (p+1) (9,p/20,9):=by
    change 1≤9∧9<10∧1≤ p/20∧1≤9∧9<10∧10*p≤9*10^(p/20) ∧
      9*(K+1)<19*10^(p+1)
    have:=(cf_gap_small hp).1
    omega
  have hg:=cf_large_gate hn hgate
  unfold cfGuardTerm at hg
  dsimp only at hg
  rw [if_pos (by omega),show h+p-1-(p/20+(p+1)+3)=h-p/20-5 by omega] at hg
  have he:cf W q ≤ cf (h-p/20-5) (s-(9+1+9)) :=
    (cf_mono q hw).trans (cf_mono_sum _ (by omega) (by omega))
  have hb:=(he.trans (Nat.le_mul_of_pos_left _ (by omega))).trans hg
  omega
lemma cf_high_bound {p h s K:ℕ} (hp:40 ≤ p) (hK:K<10^(p+1))
    (hs:s≤9*h) (hr:cf (h+p-1) s≤10^(4*p))
    (hn:¬ cfGuardWitness (h+p-1) s (10*p) K)
    (hhi:10*h≤18*p∨9*(h-p/20-6)<2*s) :
    cf h s ^ 20≤10^(36*p):=by
  by_cases hh:10*h≤18*p
  · apply le_trans (Nat.pow_le_pow_left (cf_bound h s) 20)
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hl:=hhi.resolve_left hh
  have hw:2*h<9*p:=by
    by_contra! e
    have:=cf_large_rank_cut hp hs hr e
    omega
  rw [cf_symm hs]
  by_cases h1:20*h≤57*p
  · have hf:=cf_high_deficit hp hK (by omega) hl hn (by omega) (by omega)
      (cf_linear_32 hp)
    exact cf_strip_upper (by decide:0<62) (by decide:0<57)
      (by decide +kernel) (by omega) h1
  by_cases h2:20*h≤76*p
  · have hf:=cf_high_deficit hp hK (by omega) hl hn (by omega) (by omega)
      (cf_linear_53 hp)
    exact cf_strip_upper (by decide:0<48) (by decide:0<76)
      (by decide +kernel) (by omega) h2
  by_cases h3:20*h≤87*p
  · have hf:=cf_high_deficit hp hK (by omega) hl hn (by omega) (by omega)
      (cf_linear_72 hp)
    exact cf_strip_upper (by decide:0<43) (by decide:0<87)
      (by decide +kernel) (by omega) h3
  have hf:=cf_high_deficit hp hK (by omega) hl hn (by omega) (by omega)
    (cf_linear_83 hp)
  exact cf_strip_upper (by decide:0<42) (by decide:0<90)
    (by decide +kernel) (by omega) (by omega)
lemma cf_high_runs {p h s K:ℕ} (hp:40 ≤ p) (hk:10^p ≤ K)
    (hK:K<10^(p+1)) (hs:s≤9*h) (hr:cf (h+p-1) s≤10^(4*p))
    (hn:¬ cfGuardWitness (h+p-1) s (10*p) K)
    (hhi:10*h≤18*p∨9*(h-p/20-6)<2*s) :
    1000*p*((h+p)*cf h s) ≤ K^2:=by
  have hl:2*h<9*p:=by
    by_contra! he
    have:=cf_large_rank_cut hp hs hr he
    omega
  have hf:1000*p*(h+p)≤6000*p^2:=by nlinarith
  have hc:cf h s ^ 5≤10^(9*p):=by
    apply cf_pow_cancel (by decide:0<4)
    rw [←pow_mul,←pow_mul,show 9*p*4=36*p by omega]
    exact cf_high_bound hp hK hs hr hn hhi
  rw [←mul_assoc]
  refine le_trans (Nat.mul_le_mul_right _ hf) ?_
  apply cf_pow_cancel (by decide:0<5)
  rw [mul_pow,←pow_mul]
  have he:=Nat.mul_le_mul (cf_large_poly hp) hc
  rw [←pow_add,show p+9*p=p*(2*5) by omega,pow_mul] at he
  exact he.trans (Nat.pow_le_pow_left hk _)
end
section
open Finset
lemma cf_unit_gate {p K:ℕ} (hp:40 ≤ p) (hK:K<10^(p+1)) (i:ℕ) :
    cfGate (10*p) K (p+1) (1,p/20+1+i,1):=by
  have hg:=(cf_gap_small hp).1
  have hh:=Nat.pow_le_pow_right (by decide:0<10)
    (show p/20+1 ≤ p/20+1+i by omega)
  rw [pow_succ] at hh
  change 1≤1∧1<10∧1 ≤ p/20+1+i∧1≤1∧1<10 ∧
    10*p≤1*10^(p/20+1+i)∧9*(K+1)<11*10^(p+1)
  omega
lemma cf_low_gate {p h s K:ℕ} (hp:40 ≤ p) (hK:K<10^(p+1))
    (hh:18*p≤10*h) (hs:3 ≤ s)
    (hn:¬ cfGuardWitness (h+p-1) s (10*p) K) :
    (h-p/20-6+1)*cf (h-p/20-6) (s-3) ≤ K:=by
  have hc:=cf_large_gate hn (cf_unit_gate hp hK 0)
  unfold cfGuardTerm at hc
  dsimp only at hc
  rw [if_pos (by omega), show h+p-1-(p/20+1+0+(p+1)+3)=h-p/20-6 by omega] at hc
  exact hc
lemma cf_low_runs {p h s K:ℕ} (hp:40 ≤ p) (hk:10^p ≤ K)
    (hK:K<10^(p+1)) (hh:18*p≤10*h) (hs:3 ≤ s)
    (hn:¬ cfGuardWitness (h+p-1) s (10*p) K)
    (hl:2*s≤9*(h-p/20-6)) (h5:h^5 ≤ K) :
    1000*p*((h+p)*cf h s) ≤ K^2:=by
  let w:=h-p/20-6
  let b:=p/20+6
  have he:h=w+b:=by unfold w b; omega
  have hw:h+p≤3*(w+1):=by unfold w;omega
  have hg:(w+1)*cf w (s-3) ≤ K:=cf_low_gate hp hK hh hs hn
  have hc:cf h s≤10^b*(h^3*cf w (s-3)):=by
    conv_lhs => rw [he]
    exact (cf_extend (w:=w) hl b).trans (Nat.mul_le_mul_left _
      ((cf_raise_three hs).trans (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_left (by unfold w; omega) _))))
  calc
    _≤1000*p*((3*(w+1))*(10^b*(h^3*cf w (s-3)))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hw hc)
    _=(3000*p*10^b*h^3)*((w+1)*cf w (s-3)):=by ring
    _≤(3000*p*10^b*h^3)*K:=Nat.mul_le_mul_left _ hg
    _ ≤ K^2:=by
      rw [pow_two]
      apply Nat.mul_le_mul_right
      apply cf_pow_cancel (by decide:0<5)
      have h1:(3000*p)^5 ≤ K:=by
        apply le_trans _ ((cf_large_poly hp).trans hk)
        exact Nat.pow_le_pow_left (by nlinarith) _
      have h2:(10^b)^5 ≤ K:=by
        rw [←pow_mul]
        exact le_trans (Nat.pow_le_pow_right (by decide) (by unfold b; omega)) hk
      have h3:(h^3)^5 ≤ K^3:=by
        rw [←pow_mul,show 3*5=5*3 by decide,pow_mul]
        exact Nat.pow_le_pow_left h5 _
      rw [mul_pow,mul_pow]
      exact (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3).trans_eq (by ring)
lemma cf_grid {p h s K r:ℕ} (hp:40 ≤ p) (hK:K<10^(p+1))
    (hh:18*p≤10*h) (hl:2*s≤9*(h-p/20-6))
    (hn:¬ cfGuardWitness (h+p-1) s (10*p) K)
    (hr:r≤4) (hs:r+3 ≤ s):(h/12)^(r+2) ≤ K:=by
  let Q:=h/3
  let V:=h/12
  let f:=fun i:ℕ => (1,p/20+1+i,1)
  have hf:Function.Injective f:=by
    intro i j e
    exact Nat.add_left_cancel (congrArg (fun z:ℕ × ℕ × ℕ => z.2.1) e)
  have hv:V*r ≤ Q:=by
    have:=Nat.mul_le_mul_left V hr
    unfold Q V at *
    omega
  have term (i:ℕ) (hi:i ∈ range Q) :
      V * V^r ≤ cfGuardTerm (h+p-1) s (f i) (fun _ => p+1):=by
    have hi':=Finset.mem_range.mp hi
    unfold Q at hi'
    unfold cfGuardTerm f
    dsimp only
    rw [if_pos (by omega)]
    apply Nat.mul_le_mul
    · unfold V
      omega
    · have e:V^r ≤ cf Q r:=cf_units hv
      exact e.trans ((cf_mono r (by unfold Q;omega)).trans
        (cf_mono_sum _ (by omega) (by omega)))
  by_contra! he
  apply hn
  apply cf_guard_witness ((range Q).image f) (p+1)
  · intro p' h'
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h'
    exact cf_unit_gate hp hK i
  · rw [Finset.sum_image hf.injOn]
    apply lt_of_lt_of_le he
    apply le_trans _ (Finset.sum_le_sum term)
    rw [Finset.sum_const,Finset.card_range]
    change V^(r+2) ≤ Q*(V*V^r)
    rw [show V^(r+2)=V*(V*V^r) by ring]
    exact Nat.mul_le_mul_right _ (by unfold V Q; omega)
lemma cf_huge_poly {p:ℕ} (hp:40 ≤ p) :
    (1000*p*(6*26^6))^2≤10^p:=by
  induction p,hp using Nat.le_induction with
  | base => decide +kernel
  | succ p hp ih =>
    rw [pow_succ 10 p]
    nlinarith
lemma cf_huge_runs {p h s K:ℕ} (hp:40 ≤ p) (hk:10^p ≤ K)
    (hK:K<10^(p+1)) (hh:18*p≤10*h) (hs:3 ≤ s)
    (hn:¬ cfGuardWitness (h+p-1) s (10*p) K)
    (hl:2*s≤9*(h-p/20-6)) (h5:K < h^5) :
    1000*p*(s*cf (h+p) s) ≤ K^2:=by
  let V:=h/12
  have h8:10^8 < h:=by
    by_contra! h'
    have h'':=(Nat.pow_le_pow_left h' 5).trans
      (show (10^8)^5≤10^p by rw [←pow_mul];exact Nat.pow_le_pow_right (by decide) hp)
    exact h5.not_ge (h''.trans hk)
  have hv:h≤13*V:=by unfold V;omega
  have hu:s≤6:=by
    by_contra! h'
    have h6:V^6 ≤ K:=cf_grid hp hK hh hl hn (by decide:4≤4) (by omega)
    have ht:=Nat.pow_le_pow_left hv 6
    rw [mul_pow, pow_succ h 5] at ht
    have hz:0 < h^5:=Nat.zero_lt_of_lt h5
    have hq:13^6 ≤ h:=by omega
    have ha:=Nat.mul_le_mul_left (h^5) hq
    nlinarith
  have h1:V^(s-1) ≤ K:=by
    rw [show s-1=(s-3)+2 by omega]
    exact cf_grid hp hK hh hl hn (by omega) (by omega)
  have h2:V^2 ≤ K:=cf_grid hp hK hh hl hn (by decide:0≤4) hs
  have h3:s*cf (h+p) s≤(6*26^6)*V*K:=by
    have hq:cf (h+p) s≤(26*V)^s :=
      (cf_pow_upper _ _).trans (Nat.pow_le_pow_left (by omega) _)
    rw [mul_pow,show V^s=V*V^(s-1) by
      conv_lhs => rw [←Nat.sub_add_cancel (by omega:1 ≤ s),pow_succ']] at hq
    have h4:=Nat.mul_le_mul (Nat.pow_le_pow_right (by decide:0<26) hu) (Nat.mul_le_mul_left V h1)
    exact (Nat.mul_le_mul hu (hq.trans h4)).trans_eq (by ring)
  apply le_trans (Nat.mul_le_mul_left (1000*p) h3)
  rw [←mul_assoc,←mul_assoc]
  have hk':1000*p*(6*26^6)*V ≤ K:=by
    apply cf_pow_cancel (by decide:0<2)
    rw [mul_pow,pow_two K]
    exact Nat.mul_le_mul ((cf_huge_poly hp).trans hk) h2
  rw [pow_two]
  exact Nat.mul_le_mul_right _ hk'
theorem cf_large_runs {p h s K:ℕ} (hp:40 ≤ p) (hk:10^p ≤ K)
    (hK:K<10^(p+1)) (hs:3 ≤ s) (hu:s≤9*h)
    (hr:cf (h+p-1) s≤10^(4*p)) (hn:¬ cfGuardWitness (h+p-1) s (10*p) K) :
    s≤41*p∧1000*p*min ((h+p)*cf h s) (s*cf (h+p) s) ≤ K^2:=by
  refine ⟨cf_large_sum_cap hp hu hr,?_⟩
  by_cases hh:10*h≤18*p∨9*(h-p/20-6)<2*s
  · exact (Nat.mul_le_mul_left _ (min_le_left _ _)).trans (cf_high_runs hp hk hK hu hr hn hh)
  push Not at hh
  rcases le_or_gt (h^5) K with h5|h5
  · exact (Nat.mul_le_mul_left _ (min_le_left _ _)).trans
      (cf_low_runs hp hk hK hh.1.le hs hn hh.2 h5)
  · exact (Nat.mul_le_mul_left _ (min_le_right _ _)).trans
      (cf_huge_runs hp hk hK hh.1.le hs hn hh.2 h5)
end
section
open Finset
lemma cf_two (L:ℕ):2 * cf L 2=L*(L+1):=by
  induction L with
  | zero => rw [cf_outside (by decide)]
  | succ L ih =>
    have h:cf (L+1) 2+0=cf (L+1) 1 + cf L 2:=by
      have e:=cfIn_slide (by decide:1<10) L 1
      rw [if_neg (by decide)] at e
      exact e
    rw [Nat.add_zero,cf_one] at h
    rw [h,mul_add,ih]
    ring
lemma cf_width_step (L s:ℕ):cf L s + cf L (s+1) ≤ cf (L+1) (s+1):=by
  rw [cf_succ]
  let f:=fun d:ℕ => if d ≤ s+1 then cf L (s+1-d) else 0
  have h : ∑ d ∈ range 2, f d ≤ ∑ d ∈ range 10, f d :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (by decide))
  rw [Finset.sum_range_succ,Finset.sum_range_one] at h
  simp only [f,Nat.zero_le,if_true,Nat.sub_zero,Nat.succ_sub_one,
    show 1 ≤ s+1 by omega] at h
  rwa [add_comm] at h
lemma cf_deficit {L n s:ℕ} (h:L ≤ n) (hs:1 ≤ s) :
    cf L s+(n-L)*cf L (s-1) ≤ cf n s:=by
  induction n,h using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    rw [show n+1-L=(n-L)+1 by omega,add_mul,one_mul,←add_assoc,add_comm]
    have he:=cf_width_step n (s-1)
    rw [Nat.sub_add_cancel hs] at he
    exact (Nat.add_le_add (cf_mono _ h) ih).trans he
lemma cf_large_deficit {K L s:ℕ} (hk:100 ≤ K) (hl:K≤2*L)
    (hh:5*L≤4*K+5) (hs:3 ≤ s) (hu:s≤20) :
    cf L s + K^2 < cf (K-1) s:=by
  have h:K^2<9*cf L 2:=by
    nlinarith [cf_two L, Nat.pow_le_pow_left hl 2]
  have hc:=Nat.mul_le_mul (show 9 ≤ K-1-L by omega)
    (cf_mono_sum L (show 2 ≤ s-1 by omega) (by omega))
  exact lt_of_lt_of_le (Nat.add_lt_add_left (h.trans_le hc) _)
    (cf_deficit (by omega) (by omega))
end
section
open Finset
lemma cf_large_sum {p K:ℕ} (hp:40 ≤ p) (hk:10^p ≤ K)
    (hK:K<10^(p+1)) (S:Finset ℕ) (f:ℕ → ℕ)
    (hf:∀ s ∈ S, 3 ≤ s∧∃ h:ℕ, s≤9*h ∧ cf (h+p-1) s≤10^(4*p) ∧
       ¬ cfGuardWitness (h+p-1) s (10*p) K ∧
       f s≤(h+p)*cf h s ∧ f s ≤ s*cf (h+p) s) :
    1000*(∑ s ∈ S, f s)≤41*K^2:=by
  have ht (s:ℕ) (hs:s ∈ S):s≤41*p∧1000*p*f s ≤ K^2:=by
    obtain ⟨h3,h,hu,hr,hn,h₁,h₂⟩ := hf s hs
    obtain ⟨hc,hc'⟩ := cf_large_runs hp hk hK h3 hu hr hn
    exact ⟨hc,(Nat.mul_le_mul_left _ (le_min h₁ h₂)).trans hc'⟩
  have hs:S.card≤41*p:=by
    rw [←Finset.card_range (41*p)]
    apply Finset.card_le_card_of_injOn (fun s:ℕ => s-1)
    · intro s h
      have:=(ht s h).1
      apply Finset.mem_range.mpr
      change s-1<41*p
      omega
    · intro s h t h' e
      have:=(hf s h).1
      have:=(hf t h').1
      change s-1=t-1 at e
      omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < p by omega)
  calc
    _ = ∑ s ∈ S, 1000*p*f s:=by rw [←Finset.mul_sum];ring
    _ ≤ ∑ _s ∈ S, K^2:=Finset.sum_le_sum (fun s h => (ht s h).2)
    _=S.card * K^2:=by rw [Finset.sum_const];rfl
    _≤(41*p)*K^2:=Nat.mul_le_mul_right _ hs
    _=p*(41*K^2):=by ring
lemma cf_large_two {K L P Q R:ℕ} (hk:1000 ≤ K) (hL:5*L≤2*K+5)
    (hr:1000*R≤41*K^2) (hp:P ≤ cf L 2 + R+3*K+3)
    (hq:Q ≤ cf L 2 + R + K+2*P+1):Q < cf (K-1) 2:=by
  have ha:20*L≤9*K:=by omega
  have hb:20*(L+1)≤9*K:=by omega
  have hc:2*cf L 2=L*(L+1):=cf_two _
  have hd:=Nat.mul_le_mul ha hb
  have hg:=cf_two (K-1)
  rw [Nat.sub_add_cancel (by omega:1 ≤ K)] at hg
  have hh:=congrArg (fun x:ℕ => x*K) (Nat.sub_add_cancel (by omega:1 ≤ K))
  nlinarith only [hh,hg,hc,hd,hp,hq,hr,hk,Nat.mul_le_mul_right K hk]
lemma cf_large_other {K L P R Q w s:ℕ} (hk:100 ≤ K) (hL:5*L≤2*K+5)
    (hr:1000*R≤41*K^2) (hp:P ≤ cf L 2 + R+3*K+3)
    (hs:3 ≤ s) (hu:s≤20) (hw:K≤2*w) (hw':5*w≤4*K+5)
    (hq:Q ≤ cf w s + R + K+2*P+1):Q < cf (K-1) s:=by
  have ht:=cf_large_deficit hk hw hw' hs hu
  have hd:=Nat.mul_le_mul (show 5*L≤3*K by omega) (show 5*(L+1)≤3*K by omega)
  have hc:=cf_two L
  nlinarith only [ht,hc,hd,hp,hq,hr,hk,Nat.mul_le_mul_right K hk]
end
section
open Finset
def cfFeeAt (p:ℕ) (xs:List ℕ) (s:ℕ) :=
  c_fee p ((xs.filter (fun x => (decimal x).sum == s)).flatMap decimal)
lemma cf_fee_cons (p x s:ℕ) (xs:List ℕ) :
    cfFeeAt p (x::xs) s =
      (if (decimal x).sum=s then c_fee p (decimal x) else 0) + cfFeeAt p xs s:=by
  unfold cfFeeAt
  by_cases h:(decimal x).sum=s
  · rw [if_pos h,List.filter_cons,if_pos (beq_iff_eq.mpr h),List.flatMap_cons,
      c_fee_add _ _ _ (head_of_source _)]
  · rw [if_neg h,List.filter_cons_of_neg (by simpa using h),zero_add]
lemma cf_fee_partition (p:ℕ) (xs:List ℕ) (S:Finset ℕ)
    (h:∀ x ∈ xs, 3≤(decimal x).sum→0 < c_fee p (decimal x)→(decimal x).sum ∈ S) :
    c_fee p (xs.flatMap decimal)≤(xs.map (fun y => (decimal y).sum)).count 1 +
      2*(xs.filter (fun y => (decimal y).sum == 2)).length + ∑ s ∈ S, cfFeeAt p xs s:=by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have hi:=ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hd:=cf_fee_digit p (decimal x)
    have hh:c_fee p (decimal x) ≤
        (if (decimal x).sum=1 then 1 else 0)+(if (decimal x).sum=2 then 2 else 0) +
        ∑ s ∈ S, if (decimal x).sum=s then c_fee p (decimal x) else 0:=by
      by_cases hx:3≤(decimal x).sum∧0 < c_fee p (decimal x)
      · have ht:=h x (by simp) hx.1 hx.2
        rw [Finset.sum_eq_single_of_mem _ ht,if_pos rfl]
        · omega
        · intro s _ he
          exact if_neg (Ne.symm he)
      · split <;> split <;> omega
    rw [List.flatMap_cons,c_fee_add _ _ _ (head_of_source _),List.map_cons,List.count_cons]
    simp only [cf_fee_cons,Finset.sum_add_distrib]
    rw [List.filter_cons]
    by_cases hx:(decimal x).sum=2
    · simp only [beq_iff_eq,if_pos hx,List.length_cons] at hh ⊢
      omega
    · simp only [beq_iff_eq,if_neg hx] at hh ⊢
      omega
lemma cf_fee_active {p:ℕ} {xs:List ℕ} (h:0 < c_fee p (xs.flatMap decimal)) :
    ∃ x ∈ xs, 0 < c_fee p (decimal x):=by
  induction xs with
  | nil => exact False.elim (Nat.lt_irrefl 0 h)
  | cons x xs ih =>
    rw [List.flatMap_cons,c_fee_add _ _ _ (head_of_source _)] at h
    by_cases hh:0 < c_fee p (decimal x)
    · exact ⟨x,by simp,hh⟩
    obtain ⟨y,hy,h'⟩ := ih (by omega)
    exact ⟨y,List.mem_cons_of_mem _ hy,h'⟩
lemma cf_fee_maximum {xs:List ℕ} {y:ℕ} (hy:y ∈ xs) :
    ∃ x ∈ xs, ∀ z ∈ xs, (decimal z).length≤(decimal x).length:=by
  induction xs generalizing y with
  | nil => simp at hy
  | cons x xs ih =>
    by_cases hh:∀ z ∈ xs, (decimal z).length≤(decimal x).length
    · exact ⟨x,by simp,by simpa using hh⟩
    push Not at hh
    obtain ⟨v,hv,he⟩ := hh
    obtain ⟨w,hw,h⟩ := ih hv
    refine ⟨w,List.mem_cons_of_mem _ hw,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact he.le.trans (h v hv)
    · exact h z hz
lemma cf_fee_support {p s:ℕ} {xs:List ℕ}
    (hs:3 ≤ s) (hf:0 < cfFeeAt p xs s) :
    ∃ x ∈ xs, (decimal x).sum=s ∧ p<(decimal x).length ∧
      s≤9*((decimal x).length-p) ∧
      ∀ y ∈ xs, (decimal y).sum=s→(decimal y).length≤(decimal x).length:=by
  obtain ⟨y,hy,hd⟩ := cf_fee_active hf
  obtain ⟨x,hx,hm⟩ := cf_fee_maximum hy
  have he:=hm y hy
  have ht:=write_word_stats (decimal y) (fun _ h => Nat.digits_lt_base (by decide:1<10) (List.mem_reverse.mp h))
  have hc:=(Nat.le_mul_of_pos_right p hd).trans (c_fee_count _ _)
  have hy':=beq_iff_eq.mp (List.mem_filter.mp hy).2
  exact ⟨x,(List.mem_filter.mp hx).1,beq_iff_eq.mp (List.mem_filter.mp hx).2,
    by omega,by omega,fun v hv hv' => hm _ (List.mem_filter.mpr ⟨hv,beq_iff_eq.mpr hv'⟩)⟩
theorem cf_fee_total {p K:ℕ} (hp:40 ≤ p) (hk:10^p ≤ K)
    (hK:K<10^(p+1)) {xs:List ℕ} (hn:xs.Nodup)
    (hh:∀ x ∈ xs, 3≤(decimal x).sum → p<(decimal x).length →
        (decimal x).sum≤9*((decimal x).length-p) →
        cf ((decimal x).length-1) (decimal x).sum≤10^(4*p) ∧
        ¬ cfGuardWitness ((decimal x).length-1) (decimal x).sum (10*p) K) :
    c_fee p (xs.flatMap decimal)≤(xs.map (fun y => (decimal y).sum)).count 1 +
      2*(xs.filter (fun y => (decimal y).sum == 2)).length+41*K^2/1000:=by
  let S:=(xs.toFinset.image (fun x => (decimal x).sum)).filter
    (fun s => 3 ≤ s∧0 < cfFeeAt p xs s)
  have hS (x:ℕ) (hx:x ∈ xs) (h3:3≤(decimal x).sum) (hd:0 < c_fee p (decimal x)) :
      (decimal x).sum ∈ S:=by
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x,List.mem_toFinset.mpr hx,rfl⟩,h3,?_⟩
    unfold cfFeeAt
    rw [c_fee_sep]
    apply lt_of_lt_of_le hd
    apply List.single_le_sum (fun _ _ => Nat.zero_le _) _
    apply List.mem_map.mpr
    exact ⟨x,List.mem_filter.mpr ⟨hx,beq_iff_eq.mpr rfl⟩,rfl⟩
  apply le_trans (cf_fee_partition p xs S hS)
  apply Nat.add_le_add_left
  apply (Nat.le_div_iff_mul_le (by decide:0<1000)).mpr
  rw [mul_comm]
  apply cf_large_sum hp hk hK
  intro s hs
  obtain ⟨_,hs',hf⟩ := Finset.mem_filter.mp hs
  obtain ⟨x,hx,he,hl,hc,hm⟩ := cf_fee_support hs' hf
  subst s
  obtain ⟨hr,hg⟩ := hh x hx hs' hl hc
  refine ⟨hs',(decimal x).length-p,hc,?_,?_,?_⟩
  · rwa [Nat.sub_add_cancel hl.le]
  · rwa [Nat.sub_add_cancel hl.le]
  · apply cf_fee_bounds (by omega) (hn.filter _)
    intro y hy
    obtain ⟨hy,he⟩ := List.mem_filter.mp hy
    rw [Nat.sub_add_cancel hl.le]
    exact ⟨hm y hy (beq_iff_eq.mp he),beq_iff_eq.mp he⟩
end
section
open Finset
section
variable {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a)
include h0 hs
lemma cf_source_rank {t x:ℕ} (hx:x ∈ a t) (hl:3<(decimal x).length) :
    cf ((decimal x).length-1) (decimal x).sum ≤ t:=by
  have hp:=ds_pos (c_positive h0 hs t x hx)
  rw [cf_card,←c_len h0 hs t]
  apply le_trans _ (List.toFinset_card_le _)
  apply Finset.card_le_card
  intro y hy
  obtain ⟨hu,he⟩ := Finset.mem_filter.mp hy
  apply List.mem_toFinset.mpr
  apply c_earlier h0 hs hx hl _ (c_sum_positive he hp) _ he
  by_contra! h
  have:=decimal_len (h.trans_lt (Finset.mem_range.mp hu))
  omega
lemma cf_source_fee {p K N v:ℕ} (hp:40 ≤ p) (hk:10^p ≤ K)
    (hK:K<10^(p+1)) (hz:N≤10^(4*p))
    (hg:∀ x ∈ a N, 3≤(decimal x).sum → p<(decimal x).length →
       ¬ cfGuardWitness ((decimal x).length-1) (decimal x).sum (10*p) K)
    (hv:v ≤ N) (hh:H a v ≤ K) :
    c_fee p (W a v) ≤ K+2*((a v).filter (fun y => (decimal y).sum == 2)).length +
      41*K^2/1000:=by
  have hn:(a v).Nodup :=
    ((prior (first_follows h0 hs) (le_max_left v 19)).sublist).nodup
      (c_distinct h0 hs _ (le_max_right _ _))
  apply le_trans (cf_fee_total hp hk hK hn ?_)
  · exact Nat.add_le_add_right (Nat.add_le_add_right hh _) _
  intro x hx h3 hl _
  have hx':=(prior (first_follows h0 hs) hv).subset hx
  exact ⟨(cf_source_rank h0 hs hx' (by omega)).trans hz,hg x hx' h3 hl⟩
lemma cf_source_jump {t:ℕ} :
    ((a (t+1)).filter (fun y => (decimal y).sum == 2)).length ≤
      ((a t).filter (fun y => (decimal y).sum == 2)).length+1:=by
  obtain ⟨xs,he⟩ := prior (first_follows h0 hs) (Nat.le_succ t)
  have hl:=congrArg List.length he
  rw [List.length_append,c_len h0 hs,c_len h0 hs] at hl
  rw [←he,List.filter_append,List.length_append]
  exact Nat.add_le_add_left ((List.length_filter_le _ _).trans (by omega)) _
lemma cf_second_two {p K n:ℕ} (hp:40 ≤ p) (hk:10^p ≤ K) (hz:n≤10^(4*p))
    (hu:J a (J a (10^(9*p)))≤10^((9*p+(p+9)/10)/10)) :
    ((a (J a n+1)).filter (fun y => (decimal y).sum == 2)).length ≤ K:=by
  let v:=J a (J a n)
  have hv:v≤10^((9*p+(p+9)/10)/10) :=
    (J_mono h0 hs (J_mono h0 hs (hz.trans
      (Nat.pow_le_pow_right (by decide) (by omega:4*p≤9*p))))).trans hu
  have hb:=c_budget hp hv
  have hh:v+1≤2^(4*p):=by
    apply le_trans _ (c_binary _)
    nlinarith only [hb,hp]
  have hc:=rough_read h0 hs (by omega:8≤4*p) (t:=J a n) hh
  have hq:=(c_frequency_rough (s:=2) (by decide) (a (J a n))).trans hc
  apply le_trans (cf_source_jump h0 hs)
  apply le_trans (Nat.add_le_add_right hq 1)
  change (v+1)*(3*(4*p))+1 ≤ K
  nlinarith only [hb,hp,hk]
lemma cf_source_after {n:ℕ} (hn:19 ≤ n):J a n+1 ≤ n:=by
  have h:=c_buffer_four h0 hs n hn
  have he:=(J_read h0 hs n).length_le
  have hh:=J_le a n
  by_contra! h'
  rw [show J a n=n by omega] at he
  omega
lemma cf_many_markers {p T:ℕ} (hp:40 ≤ p) (hk:10^p ≤ H a T) :
    19 ≤ J a T+1 ∧ J a T+1 ≤ T:=by
  have he:=(Nat.pow_le_pow_right (by decide:0<10) hp).trans hk
  have h:19 ≤ J a T+1:=by
    by_contra! hv
    have:=clock_h h0 hs (by decide:8≤8) (t:=T) (by omega)
    omega
  have hT:H a T ≤ T:=by
    unfold H
    apply le_trans List.count_le_length
    rw [List.length_map,c_len h0 hs]
  exact ⟨h,cf_source_after h0 hs (by omega)⟩
end
end

/-! From the estimates to the spacing of powers -/
section
variable {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a)
include h0 hs
lemma c_huge_exclude {T x p K:ℕ} (hp:40≤ p) (hk:10^p≤ K)
    (hK:K<10^(p+1)) (hn:J a T+1≤10^(4*p))
    (ht:T≤10^(max 30 (K/10))) (hx:x∈a T) (hz:K-1≤(decimal x).count 0) :
    (decimal x).sum≤4:=by
  have hd:9*(K/3)<10^(p+2):=by rw [pow_succ];omega
  have hle:J a T+1≤2^(16*p):=by
    rw [show 16*p=4*(4*p) by omega]
    exact hn.trans (c_binary _)
  have hb:2500 ≤ K:=(show 2500≤10^4 by decide).trans
    ((Nat.pow_le_pow_right (by decide) (by omega:4≤ p)).trans hk)
  have hc:T < cfPure (K/3):=ht.trans_lt
    ((Nat.pow_le_pow_right (by decide) (by omega)).trans_lt (cf_pure_third hb))
  exact c_huge_small h0 hs hp hk hn (wide_exception h0 hs hd (by omega) hle hc) hx hz
lemma c_before_marker {j k:ℕ} (hj:11 ≤ j) (mj:a (j+1)=a j++[10^k]) :
    H a j=k:=by
  obtain ⟨_,x,_,hx,ha⟩ := hs j hj
  have hx':x=10^k:=List.singleton_inj.mp (List.append_cancel_left (ha.symm.trans mj))
  subst x
  have h₁:k < H a (j+1):=(c_markers h0 hs _ _).mp (by rw [mj];simp)
  have h₂:¬k < H a j:=fun h => hx.1.2.1 ((c_markers h0 hs _ _).mpr h)
  have h₃:=c_delta h0 hs j
  omega
lemma c_gap_suffix {i j k:ℕ} (hk:0 < k) (hij:i < j)
    (mi:a (i+1)=a i++[10^k]) (hj:H a j=k+1)
    (he:∀ x ∈ a j, 2≤(decimal x).sum→(decimal x).count 0 < k)
    (u:List ℕ) (hu:W a j=W a (i+1)++u) :
    ∀ l r:List ℕ, u ≠ l++List.replicate k 0++r:=by
  obtain ⟨z,hz⟩ := prior (first_follows h0 hs) hij
  have ht:(a (i+1)).Disjoint z:=by
    have h:=c_all_distinct h0 hs j
    rw [←hz,List.nodup_append] at h
    exact fun _ hx hz' => h.2.2 _ hx _ hz' rfl
  have hu':u=z.flatMap decimal:=by
    unfold W at hu
    rw [←hz,List.flatMap_append] at hu
    exact (List.append_cancel_left hu).symm
  rw [hu']
  apply g_flat hk
  intro x hx
  have hm:x∈a j:=by rw [← hz];exact List.mem_append_right _ hx
  have hp:=c_positive h0 hs _ _ hm
  refine ⟨hp,he x hm ?_⟩
  have hs':=ds_pos hp
  by_contra! h
  obtain ⟨r,rfl⟩ := g_one x (by omega)
  have hl:=(c_markers h0 hs _ _).mp hm
  have hh:=(c_markers h0 hs (i+1) k).mp (by rw [mi];simp)
  exact ht ((c_markers h0 hs _ _).mpr (by omega:r< H a (i+1))) hx
lemma c_gap_finish (pos:∀ t, t≤10^(max 30 (H a t/10)))
    (excl:∀ t, 89 ≤ H a t→∀ x ∈ a t, 2≤(decimal x).sum →
      (decimal x).count 0 < H a t-1)
    (k:ℕ) (hk:2 ≤ k) (i j:ℕ) (hi:11 ≤ i) (hij:i < j)
    (mi:a (i+1)=a i++[10^k]) (mj:a (j+1)=a j++[10^(k+1)]) :
    let B:=(10^k-1)/9
    let W:=(a j).flatMap decimal
    (∀ u:List ℕ, W=(a (i+1)).flatMap decimal++u →
      ∀ l r:List ℕ, u ≠ l++List.replicate k 0++r) ∧
    (7 ≤ k → W.count 1 < B ∧ j*(B+1)<((B-10^(k-1))/2)^2):=by
  by_cases h:k≤87
  · exact f_guard_87 h0 hs k hk h i j hi hij mi mj
  have hj:=c_before_marker h0 hs (by omega) mj
  have ht:j≤10^(k/2):=(pos j).trans (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨c_gap_suffix h0 hs (by omega) hij mi hj ?_,fun _ =>
    numeric_half h0 hs (by omega) ht⟩
  intro x hx hs'
  have:=excl j (by omega) x hx hs'
  omega
end
section
open Finset
section
variable {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a)
include h0 hs
lemma cf_first_two {p T:ℕ} (hp:40 ≤ p) (hk:10^p ≤ H a T)
    (hK:H a T<10^(p+1)) (hz:J a T+1≤10^(4*p))
    (ih:∀ t, H a t < H a T → t≤10^(max 30 (H a t/10)))
    (hg:∀ x ∈ a (J a T+1), 3≤(decimal x).sum → p<(decimal x).length →
       ¬ cfGuardWitness ((decimal x).length-1) (decimal x).sum (10*p) (H a T)) :
    ((a (J a T+1)).filter (fun y => (decimal y).sum == 2)).length ≤
      cf (2*H a T/5) 2+41*(H a T)^2/1000+3*H a T+3:=by
  have he:=(Nat.pow_le_pow_right (by decide:0<10) hp).trans hk
  obtain ⟨h₁,h₂⟩ := cf_many_markers h0 hs hp hk
  have h₃:=cf_source_after h0 hs h₁
  have hu:=c_U h0 hs hp hk ih
  have hm:=cf_second_two h0 hs hp hk hz hu
  have hf:=cf_source_fee h0 hs hp hk hK hz hg h₃ (H_mono h0 hs (h₃.trans h₂))
  have halt:=c_huge_alt h0 hs hp hk (h₃.trans hz) (by decide:2≤2) (by decide)
  rw [if_pos rfl] at halt
  have hh:=c_fee_upper h0 hs (by decide:0<2) (by decide) (by omega) halt
  omega
lemma cf_fee_gap_small {p T x:ℕ} (hp:40 ≤ p) (hk:10^p ≤ H a T)
    (hK:H a T<10^(p+1)) (hz:J a T+1≤10^(4*p))
    (ih:∀ t, H a t < H a T → t≤10^(max 30 (H a t/10)))
    (hg:∀ y ∈ a (J a T+1), 3≤(decimal y).sum → p<(decimal y).length →
       ¬ cfGuardWitness ((decimal y).length-1) (decimal y).sum (10*p) (H a T))
    (hx:x ∈ a T) (hs':2≤(decimal x).sum) (hu:(decimal x).sum≤4) :
    (decimal x).count 0 < H a T-1:=by
  by_contra! h
  have he:=(Nat.pow_le_pow_right (by decide:0<10) hp).trans hk
  have hj:=(cf_many_markers h0 hs hp hk).2
  have hf:=cf_source_fee h0 hs hp hk hK hz hg le_rfl (H_mono h0 hs hj)
  have ht:=cf_first_two h0 hs hp hk hK hz ih hg
  have halt:=c_huge_alt h0 hs hp hk hz hs' hu
  have hr:=Nat.div_mul_le_self (41*(H a T)^2) 1000
  rw [mul_comm] at hr
  have hg':=c_gap_lower h0 hs hx rfl (by omega) h
  split at halt
  · rename_i h2
    have hh:=c_fee_upper h0 hs (by omega:0<(decimal x).sum) (by omega) (by omega) halt
    rw [h2] at hh hg'
    have ha:=cf_large_two (by omega:1000 ≤ H a T) (by omega) hr ht
      (Q:=((a T).filter (fun y => (decimal y).sum == 2)).length) (by omega)
    exact ha.not_ge hg'
  · have hh:=c_fee_upper h0 hs (by omega:0<(decimal x).sum) (by omega) (by omega) halt
    have ha:=cf_large_other (by omega:100 ≤ H a T) (by omega) hr ht
      (by omega:3≤(decimal x).sum) (by omega) (by omega:H a T≤2*(4*H a T/5))
      (by omega) (Q:=((a T).filter (fun y => (decimal y).sum == (decimal x).sum)).length)
      (by omega)
    exact ha.not_ge hg'
theorem cf_fee_gap {p T x:ℕ} (hp:40 ≤ p) (hk:10^p ≤ H a T)
    (hK:H a T<10^(p+1)) (hz:J a T+1≤10^(4*p))
    (ht:∀ t, t≤10^(max 30 (H a t/10)))
    (hg:∀ y ∈ a (J a T+1), 3≤(decimal y).sum → p<(decimal y).length →
       ¬ cfGuardWitness ((decimal y).length-1) (decimal y).sum (10*p) (H a T))
    (hx:x ∈ a T) (hs':2≤(decimal x).sum) :
    (decimal x).count 0 < H a T-1:=by
  by_contra! h
  have hu:=c_huge_exclude h0 hs hp hk hK hz (ht T) hx h
  exact (cf_fee_gap_small h0 hs hp hk hK hz (fun t _ => ht t) hg hx hs' hu).not_ge h
end
end

/-! Strong induction at every scale -/
section
variable {a:ℕ → List ℕ} (ini:Start a) (st:Steps a)
include ini st
lemma p_large_source {p T:ℕ} (hp:40 ≤ p) (hK:H a T<10^(p+1))
    (hu:J a (J a (10^(9*p)))≤10^((9*p+(p+9)/10)/10)) :
    J a T<10^(4*p):=by
  by_contra! hz
  have hpow:10^(4*p)≤2^(31*p):=by
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have hr:=rough_below ini st (by omega:8≤31*p) le_rfl hpow
  have hw:=wall_weaken (wall_from_coeff (cf_10p hp) (by omega))
    (by omega:10*p≤110*p)
  obtain ⟨e,hg⟩ := cf_guard_rank hp
  have zle:10^(4*p)≤10^(9*p):=Nat.pow_le_pow_right (by decide) (by omega)
  have hu':J a (J a (10^(4*p)))≤10^(7*p/2) :=
    (J_mono ini st (J_mono ini st zle)).trans
      (hu.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have hm:=p_layer (j:=J a (10^(4*p))) (e:=e) ini st hz hK.le hr hw hg
    (J_le _ _) (cf_rank_lower hp hu')
  exact lt_irrefl _ (p_layer (e:=e) ini st hz hK.le hr hw hg le_rfl
    (cf_rank_upper hp hm.le))
lemma p_large {p T:ℕ} (hp:40 ≤ p) (hk:10^p ≤ H a T) (hK:H a T<10^(p+1))
    (ih:∀ t, H a t < H a T → t≤10^(max 30 (H a t/10))) :
    T≤10^(H a T/10):=by
  have hu:=c_U ini st hp hk ih
  have hz:=p_large_source ini st hp hK hu
  have hz':J a T<10^(9*p):=hz.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hm:=J_mono ini st (i:=J a T+1) hz'
  have hh:=(J_mono ini st hm).trans hu
  have he:(10:ℕ)^((9*p+(p+9)/10)/10)<10^p :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  have hq:(10:ℕ)^p≤2^(4*p):=by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have ht:J a (J a (J a T+1))+1≤2^(4*p):=(hh.trans_lt he).trans_le hq
  have hd:9*(50*p)<10^p:=by nlinarith [cf_row6_factor hp]
  exact c_out_large ini st hp hk hz' hu
    (wide_exception ini st hd (by omega) ht ((hm.trans (J_le _ _)).trans_lt (cf_pure_50 hp)))
lemma p_every (T:ℕ):T≤10^(max 30 (H a T/10)):=by
  suffices ∀ n t:ℕ, H a t=n → t≤10^(max 30 (H a t/10)) from this _ _ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t ht
    subst n
    by_cases h₁:H a t≤1200
    · exact (p_out1 ini st h₁).trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    by_cases h₂:H a t≤200000
    · exact (p_out2 ini st h₂).trans (Nat.pow_le_pow_right (by decide) (by omega))
    by_cases h₃:H a t≤3800000
    · exact (p_out3 ini st h₃).trans (Nat.pow_le_pow_right (by decide) (by omega))
    by_cases h₄:H a t≤10^40
    · exact (p_out4 ini st h₄).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hp:=Nat.le_log_of_pow_le (by decide:1<10) (le_of_not_ge h₄)
    have hk:=Nat.pow_log_le_self 10 (x:=H a t) (by omega)
    have hK:=Nat.lt_pow_succ_log_self (by decide:1<10) (H a t)
    exact (p_large ini st hp hk hK (fun j hj => ih _ hj _ rfl)).trans
      (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
lemma p_fee_large {T x:ℕ} (h:10^40 ≤ H a T)
    (hx:x ∈ a T) (hs:2≤(decimal x).sum) :
    (decimal x).count 0 < H a T-1:=by
  have hp:=Nat.le_log_of_pow_le (by decide:1<10) h
  have hk:=Nat.pow_log_le_self 10 (x:=H a T) (by omega)
  have hK:=Nat.lt_pow_succ_log_self (by decide:1<10) (H a T)
  have hu:=c_U ini st hp hk (fun t _ => p_every ini st t)
  have hz:=p_large_source ini st hp hK hu
  exact cf_fee_gap ini st hp hk hK hz (p_every ini st)
    (fun _ hy => g_for_sum_large ini st hp le_rfl hz hy) hx hs
end

/-! Marker counts from 89 through 2499 -/
section
open Finset
def c_grid (t K:ℕ) (R:ℕ → ℕ):Finset (ℕ × ℕ × ℕ) :=
  (Icc 1 7 ×ˢ (Icc 1 5 ×ˢ Icc 1 7)).filter fun p =>
    cfGate t K (R p.2.2) p ∧
    (6 < p.2.1 + R p.2.2+3 ∨
      (6=p.2.1 + R p.2.2+3 ∧ p.1+1+p.2.2<9))
def c_grid_sum (L t K:ℕ) (R:ℕ → ℕ):ℕ :=
  ∑ p ∈ c_grid t K R, cfGateCount L 9 (R p.2.2) p
def c_guarded (L t K:ℕ):Prop :=
  ∃ G:Finset (ℕ × ℕ), K < G.card+89∧∀ x i, (x,i) ∈ G →
    x<10^L∧(decimal x).sum=9∧6<(decimal x).length ∧
    ∃ a g d r:ℕ, ∃ u v:List ℕ,
      1 ≤ a ∧ a<10∧1 ≤ g∧1 ≤ d ∧ d<10 ∧ t ≤ a*10^g ∧
      9*(K+1)<(10+d)*10^r ∧
      decimal x=(u++(a :: List.replicate g 0)) ++
        (1 :: d :: (List.replicate r 0++v)) ∧ i=v.length + r+1
lemma c_grid_ok {L t K:ℕ} {R:ℕ → ℕ} (hc:K < c_grid_sum L t K R+89) :
    c_guarded L t K:=by
  have ok (p) (h:p ∈ c_grid t K R):cfGuardOK p:=by
    obtain ⟨a,b,_,d,e,_⟩ := (Finset.mem_filter.mp h).2.1
    exact ⟨a,b,d,e⟩
  refine ⟨cfGuards L {9} (c_grid t K R) R,?_,?_⟩
  · rw [cf_guards_card L {9} R ok,Finset.sum_singleton]
    simpa only [c_grid_sum,cfGateCount,cfGuardTerm,cf_eval] using hc
  intro x i hx
  obtain ⟨hl,hs,p,hm,u,v,he,hi⟩ := cf_guards_mem ok hx
  obtain ⟨⟨a,b,c,d,e,f,g⟩,ht⟩ := (Finset.mem_filter.mp hm).2
  have h₉:=Finset.mem_singleton.mp hs
  refine ⟨hl,h₉,?_,p.1,p.2.1,p.2.2,R p.2.2,u,v,a,b,c,d,e,f,g,he,hi⟩
  rw [he] at h₉ ⊢
  simp only [List.length_append,List.length_cons,List.length_replicate]
  by_contra! h
  have h₁:u=[]:=List.length_eq_zero_iff.mp (by omega)
  have h₂:v=[]:=List.length_eq_zero_iff.mp (by omega)
  simp [h₁,h₂,List.sum_replicate] at h₉
  omega
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma c_grid_7:c_guarded 7 20 119 :=
  c_grid_ok (R:=fun _ => 2) (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma c_grid_8:c_guarded 8 20 149 :=
  c_grid_ok (R:=fun d => if d<4 then 3 else 2) (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma c_grid_9:c_guarded 9 20 299 :=
  c_grid_ok (R:=fun _ => 3) (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma c_grid_10:c_guarded 10 20 799 :=
  c_grid_ok (R:=fun _ => 3) (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma c_grid_12:c_guarded 12 20 2499 :=
  c_grid_ok (R:=fun _ => 4) (by decide +kernel)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma c_grid_13:c_guarded 13 40 2499 :=
  c_grid_ok (R:=fun _ => 4) (by decide +kernel)
end
lemma c_order9 {xs p:List ℕ} {x y:ℕ}
    (hg:IsLeast {x:ℕ | 0 < x ∧ x ∉ xs ∧
      (∃ r, p=decimal (decimal x).sum++r ∧ r.head? ≠ some 0) ∧
      ∀ z:ℕ, 0 < z → z < x→(decimal z).sum=(decimal x).sum → z ∈ xs} x)
    (hy:y ∉ xs) (hy':(decimal y).sum=9) (hp:r_keep x=false) :
    x ≤ y:=by
  apply greedy_le hg (c_sum_positive hy' (by decide)) hy
  rw [hy',show decimal 9=[9] by decide]
  obtain ⟨r,he,hr⟩ := hg.1.2.2.1
  have h:(decimal x).sum=9∨(decimal x).sum=99:=by
    simp [r_keep] at hp
    tauto
  rcases h with h|h
  · rw [h,show decimal 9=[9] by decide] at he
    exact ⟨r,he,hr⟩
  · rw [h,show decimal 99=[9,9] by decide] at he
    exact ⟨9::r,he,by simp⟩
lemma c_early_size12:cfPure 12≤335920:=by
  rw [cfPure_eval (D:=3) (by decide)]
  decide +kernel
lemma c_early_size13:cfPure 13≤85149545:=by
  rw [cfPure_eval (D:=3) (by decide)]
  decide +kernel
lemma c_filter_imp {xs:List ℕ} {f g:ℕ → Bool}
    (h:∀ x ∈ xs, f x → g x) :
    (xs.filter f).length≤(xs.filter g).length:=by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx:=h x (by simp)
    have hh:=ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    cases hf:f x <;> cases hg:g x <;> simp [hf,hg] at hx ⊢ <;> omega
lemma c_keep_mem {x L:ℕ} (h:r_keep x=false) (hw':(decimal x).length ≤ L) :
    x ∈ cfPureValues L:=by
  refine (cf_pure_mem (L:=L) (x:=x)).mpr ?_
  refine ⟨(Nat.digits_length_le_iff (by decide:1<10) x).mp
    (by simpa [decimal] using hw'),?_⟩
  have hsum:(decimal x).sum=9∨(decimal x).sum=99:=by
    simp [r_keep] at h
    tauto
  rcases hsum with hsum|hsum
  · exact ⟨0,hsum⟩
  · exact ⟨1,hsum⟩
lemma c_filter_pure {L:ℕ} {xs:List ℕ}
    (hw:∀ x ∈ xs, r_keep x=false→(decimal x).length ≤ L) :
    (xs.filter (fun x => decide (x ∉ cfPureValues L))).length ≤
      (xs.filter r_keep).length:=by
  apply c_filter_imp
  intro x hm hx
  by_contra! h'
  have h:r_keep x=false:=by simpa using h'
  have hn':x ∉ cfPureValues L:=of_decide_eq_true hx
  exact hn' (c_keep_mem h (hw x hm h))
section
variable {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a)
include h0 hs
lemma c_order_cap {n y L:ℕ} (hL:3≤ L)
    (hy:y ∉ a n) (hy9:(decimal y).sum=9) (hyL:y<10^L) :
    ∀ x ∈ a (n+1), r_keep x=false→(decimal x).length ≤ L:=by
  have hh (i:ℕ) (hi:i≤ n+1) :
      ∀ x ∈ a i, r_keep x=false→(decimal x).length ≤ L:=by
    induction i with
    | zero => simp [h0 0 (by decide),firstTerms]
    | succ i ih =>
      by_cases h:11 ≤ i
      · obtain ⟨p,x,_,hg,ha⟩ := hs i h
        rw [ha]
        intro z hz hp
        rw [List.mem_append,List.mem_singleton] at hz
        rcases hz with hz|rfl
        · exact ih (by omega) z hz hp
        have hy':y ∉ a i:=fun h' => hy ((prior (first_follows h0 hs)
          (by omega:i ≤ n)).subset h')
        exact decimal_len ((c_order9 hg hy' hy9 hp).trans_lt hyL)
      · intro x hx _
        rw [g_read h0 hs _ 19 (by omega),initial_nineteen h0 hs] at hx
        exact (decimal_len (k:=3) ((c_seed_11 _ (by omega)).1 x hx).2).trans hL
  exact hh _ le_rfl
lemma c_before_seed {n:ℕ} (hw:∀ x ∈ a n, r_keep x=false→(decimal x).length≤12) :
    n<500000:=by
  by_contra! hn
  obtain ⟨N,hl,_,_,_,_,hh⟩ := r_complete h0 hs
  have he:=(prior (first_follows h0 hs) hl).filter r_keep
  have h₁:=he.length_le
  rw [hh,List.length_append,List.length_map] at h₁
  have h₂:((a 1947).filter r_keep).length≤1947 :=
    (List.length_filter_le _ _).trans (c_len h0 hs 1947).le
  have h₃:=c_later_len
  have h₄:=inside_occupied _ (cfPureValues 12) (clock_nodup h0 hs 500000)
  rw [c_len h0 hs] at h₄
  have h₅:=c_filter_pure (L:=12) (xs:=a 500000) (fun x hx =>
    hw x ((prior (first_follows h0 hs) hn).subset hx))
  have h₆:(cfPureValues 12).card≤335920:=c_early_size12
  omega
lemma c_seed_scores {n:ℕ} (hn:n≤500000) :
    (sideTotal (fun x => sideWeight (decimal x)) ((a n).filter r_keep)).1≤807 ∧
    (sideTotal (fun x => sideWeight (decimal x)) ((a n).filter r_keep)).2.1≤14969:=by
  obtain ⟨N,hl,_,_,_,_,hh⟩ := r_complete h0 hs
  have he:=(s_seed (r_early_init h0 hs).1 hh).1
  obtain ⟨r,hr⟩ := (prior (first_follows h0 hs) (hn.trans hl)).filter r_keep
  rw [←hr,sideTotal_append] at he
  exact ⟨(Nat.le_add_right _ _).trans (congrArg (fun v => v.1) he).le,
    (Nat.le_add_right _ _).trans (congrArg (fun v => v.2.1) he).le⟩
end
def c_two_cost (w:List ℕ):=c_two (fun _ => 2) w+(sideGap w).toNat
lemma c_head_gap (w:List ℕ):c_head_two (fun _ => 2) w=sideGap w:=by
  rcases w with _ | ⟨a,_ | ⟨b,_ | ⟨c,w⟩⟩⟩
  · rfl
  · simp [c_head_two,sideGap]
  · cases b <;> simp [c_head_two,sideGap]
  · cases a <;> cases b <;> cases c <;> simp [c_head_two,sideGap]
lemma c_side_gap_join (u v:List ℕ) (hu:u≠[]) (hv:v.head? ≠ some 0) :
    sideGap (u++v)=sideGap u:=by
  rcases u with _ | ⟨a,_ | ⟨b,_ | ⟨c,u⟩⟩⟩
  · contradiction
  · cases v with
    | nil => rfl
    | cons b v =>
      cases b
      · simp at hv
      · rfl
  · cases b
    · cases v with
      | nil => rfl
      | cons c v =>
        cases c
        · simp at hv
        · rfl
    · rfl
  · cases b <;> cases c <;> rfl
lemma c_two_join (u v:List ℕ) (hv:v.head? ≠ some 0) :
    c_two (fun _ => 2) (u++v) ≤ c_two (fun _ => 2) u + c_two_cost v:=by
  induction u with
  | nil => simp [c_two,c_two_cost]
  | cons x u ih =>
    rw [List.cons_append,c_two,c_two,c_head_gap,c_head_gap]
    by_cases he:u=[]
    · subst u
      cases hg:sideGap v <;> by_cases h:x=2 <;>
        simp [c_two,c_two_cost,hg,h,show sideGap []=false by rfl]
    · rw [c_side_gap_join u v he hv]
      omega
lemma c_two_cost_append (u v:List ℕ) (hv:v.head? ≠ some 0) :
    c_two_cost (u++v) ≤ c_two_cost u + c_two_cost v:=by
  by_cases h:u=[]
  · simp [h]
  have hh:=c_two_join u v hv
  unfold c_two_cost at *
  rw [c_side_gap_join u v h hv]
  omega
lemma c_two_total (xs:List ℕ) :
    c_two (fun _ => 2) (xs.flatMap decimal) ≤
      (xs.map (fun x => c_two_cost (decimal x))).sum:=by
  apply le_trans (Nat.le_add_right _ ((sideGap (xs.flatMap decimal)).toNat))
  change c_two_cost (xs.flatMap decimal)≤_
  induction xs with
  | nil => simp [c_two_cost,c_two,sideGap]
  | cons x xs ih =>
    rw [List.flatMap_cons,List.map_cons,List.sum_cons]
    exact (c_two_cost_append _ _ (head_of_source _)).trans (Nat.add_le_add_left ih _)
lemma c_cost_side (w:List ℕ) :
    c_two_cost w≤(sideWeight w).1:=by
  apply Nat.add_le_add_right
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [c_two,c_head_gap,sideTwo,add_comm]
    refine Nat.add_le_add ?_ ih
    split
    · rename_i he
      simp [he.1,he.2]
    · omega
lemma c_one_side (w:List ℕ) :
    c_fee 1 w+(if w.head?=some 0 then 1 else 0) ≤ sideOther w:=by
  induction w with
  | nil => simp [c_fee,sideOther]
  | cons x w ih =>
    have he:(List.replicate 1 0 <+: w) ↔ w.head?=some 0:=by
      cases w <;> simp [eq_comm]
    rw [c_fee,sideOther]
    simp only [he]
    by_cases h:x=0 <;> by_cases hv:w.head?=some 0 <;>
      by_cases hu:x=9 <;> simp [h,hu,hv] at ih ⊢ <;> omega
lemma c_nonpure_costs (xs:List ℕ) :
    (xs.map (fun x => c_two_cost (decimal x))).sum ≤
      (sideTotal (fun x => sideWeight (decimal x)) xs).1 ∧
    c_fee 1 (xs.flatMap decimal) ≤
      (sideTotal (fun x => sideWeight (decimal x)) xs).2.1:=by
  induction xs with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,sideTotal,List.flatMap_cons,c_fee_add _ _ _ (head_of_source _)]
    exact ⟨Nat.add_le_add (c_cost_side _) ih.1,
      Nat.add_le_add ((Nat.le_add_right _ _).trans (c_one_side _)) ih.2⟩
lemma c_part_sum (f:ℕ → ℕ) (xs:List ℕ) :
    (xs.map f).sum=((xs.filter r_keep).map f).sum +
      ((xs.filter (fun y => !r_keep y)).map f).sum:=by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h:r_keep x <;> simp [h] <;> omega
def c_pair_ins (z:ℕ × ℕ):ℕ × ℕ :=
  let a:=z.2 / 10^z.1+1
  (z.2 % 10^z.1+10^z.1*(10^2*(a%10+10*(2+10*(a/10)))),z.1)
def c_pair_hits (L:ℕ) :=
  ((Finset.range (L-3)) ×ˢ ((Finset.range (10^(L-3))).filter
    (fun y => (decimal y).sum=6))).image c_pair_ins
lemma c_pair_bound (L:ℕ):(c_pair_hits L).card≤(L-3)*cf (L-3) 6:=by
  unfold c_pair_hits
  apply Finset.card_image_le.trans
  rw [Finset.card_product,Finset.card_range,cf_card]
lemma c_pair_encode {L x d:ℕ} {l u:List ℕ}
    (hx:(decimal x).length ≤ L) (hs:(decimal x).sum=9)
    (hd:d≠0) (he:decimal x=l++2 :: d :: (List.replicate 2 0++u)) :
    (x,u.length) ∈ c_pair_hits L:=by
  have hlt:∀ a ∈ decimal x, a<10 :=
    fun _ h => Nat.digits_lt_base (by decide:1<10) (List.mem_reverse.mp h)
  rw [he] at hx hs hlt
  simp only [List.length_append,List.length_cons,List.length_replicate] at hx
  simp only [List.sum_append,List.sum_cons,List.sum_replicate,show (2:ℕ) • (0:ℕ)=0 by decide] at hs
  have hd':d<10:=hlt _ (by simp)
  let t:=u.reverse++(d-1) :: l.reverse
  let y:=Nat.ofDigits 10 t
  have ht:t.length ≤ L-3:=by
    simp only [t,List.length_append,List.length_reverse,List.length_cons]
    omega
  have hv:∀ a ∈ t, a<10:=by
    intro a ha
    simp only [t,List.mem_append,List.mem_reverse,List.mem_cons] at ha
    rcases ha with h|rfl|h
    · exact hlt _ (by simp [h])
    · omega
    · exact hlt _ (by simp [h])
  have hy:y∈((Finset.range (10^(L-3))).filter (fun y => (decimal y).sum=6)):=by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      ((Nat.ofDigits_lt_base_pow_length (by decide:1<10) hv).trans_le
        (Nat.pow_le_pow_right (by decide) ht)),?_⟩
    rw [decimal,List.sum_reverse]
    have hq:=Nat.sum_digits_ofDigits_eq_sum (b:=10) (L:=t) (l:=t.length)
      (by decide) ⟨rfl,hv⟩
    change (Nat.digits 10 (Nat.ofDigits 10 t)).sum=6
    rw [hq]
    simp only [t,List.sum_append,List.sum_reverse,List.sum_cons]
    omega
  have hdiv:y / 10^u.length=d-1+10*(Nat.ofDigits 10 l.reverse):=by
    unfold y
    rw [Nat.ofDigits_div_pow_eq_ofDigits_drop _ (by decide) _ hv]
    unfold t
    rw [←List.length_reverse (as:=u),List.drop_left,Nat.ofDigits_cons]
  have hmod:y % 10^u.length=Nat.ofDigits 10 u.reverse:=by
    unfold y
    rw [Nat.ofDigits_mod_pow_eq_ofDigits_take _ (by decide) _ hv]
    unfold t
    rw [←List.length_reverse (as:=u),List.take_left]
  apply Finset.mem_image.mpr
  refine ⟨(u.length,y),Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),hy⟩,?_⟩
  refine Prod.ext ?_ rfl
  change y % 10^u.length+10^u.length *
    (10^2*((y/10^u.length+1)%10+10*(2+10*((y/10^u.length+1)/10))))=x
  have he':Nat.ofDigits 10 (decimal x).reverse=x:=by simp [decimal,Nat.ofDigits_digits]
  rw [he,List.reverse_append,List.reverse_cons,List.reverse_cons,List.reverse_append,
    List.reverse_replicate] at he'
  simp only [List.append_assoc,List.cons_append,List.nil_append] at he'
  rw [Nat.ofDigits_append,Nat.ofDigits_append,Nat.ofDigits_replicate_zero,List.length_reverse,
    List.length_replicate,zero_add,Nat.ofDigits_cons,Nat.ofDigits_cons] at he'
  rw [hmod,hdiv,show (d-1+10*(Nat.ofDigits 10 l.reverse)+1)%10=d by omega,
    show (d-1+10*(Nat.ofDigits 10 l.reverse)+1)/10=Nat.ofDigits 10 l.reverse by omega]
  exact he'
lemma c_head_two_iff {w:List ℕ} (h:c_head_two (fun _ => 2) w) :
    ∃ d:ℕ, ∃ u:List ℕ, d≠0 ∧ w=d :: (List.replicate 2 0++u):=by
  cases w with
  | nil => contradiction
  | cons d w =>
    simp only [c_head_two,decide_eq_true_eq] at h
    obtain ⟨u,hu⟩ := h.2
    exact ⟨d,u,by omega,by rw [hu]⟩
lemma c_pair_count (L x:ℕ) (w:List ℕ)
    (h:∀ (l:List ℕ) (d:ℕ) (u:List ℕ), d≠0 →
      w=l++2 :: d :: (List.replicate 2 0++u)→(x,u.length)∈(c_pair_hits L)) :
    c_two (fun _ => 2) w≤((c_pair_hits L).filter (fun p => p.1=x ∧ p.2+3 < w.length)).card:=by
  induction w with
  | nil => exact Nat.zero_le _
  | cons d w ih =>
    have hh:=ih (by
      intro l e u he hw
      exact h (d::l) e u he (by rw [hw,List.cons_append]))
    let S:=(c_pair_hits L).filter (fun p => p.1=x ∧ p.2+3 < w.length)
    let U:=(c_pair_hits L).filter (fun p => p.1=x ∧ p.2+3<(d::w).length)
    have hsub:S ⊆ U:=by
      intro y hy
      obtain ⟨hm,he,hl⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨hm,he,by rw [List.length_cons];omega⟩
    rw [c_two]
    split
    · rename_i hz
      obtain ⟨b,u,hb,hu⟩ := c_head_two_iff hz.2
      have he:=h [] b u hb (by rw [hu,List.nil_append,hz.1])
      have hl:w.length=3+u.length:=by rw [hu,List.length_cons,List.length_append,List.length_replicate];omega
      have hlt:S.card < U.card:=by
        apply Finset.card_lt_card
        refine ⟨hsub,?_⟩
        intro hbad
        have hn:(x,u.length) ∈ U:=Finset.mem_filter.mpr
          ⟨he,rfl,by dsimp only;rw [List.length_cons];omega⟩
        have hf:u.length+3 < w.length:=(Finset.mem_filter.mp (hbad hn)).2.2
        omega
      exact Nat.succ_le_of_lt (hh.trans_lt hlt)
    · rw [add_zero]
      exact hh.trans (Finset.card_le_card hsub)
lemma c_pair_bound_word {L x:ℕ} (hx:(decimal x).length ≤ L)
    (hs:(decimal x).sum=9) :
    c_two (fun _ => 2) (decimal x)≤((c_pair_hits L).filter (fun p => p.1=x)).card :=
  (c_pair_count L x _ (fun _ _ _ hd he => c_pair_encode hx hs hd he)).trans
    (Finset.card_le_card (fun _ h => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2.1⟩))
lemma c_pair_sum (f:ℕ → ℕ) {xs:List ℕ} (hn:xs.Nodup) {U:Finset (ℕ × ℕ)}
    (h:∀ x ∈ xs, f x≤(U.filter (fun p => p.1=x)).card) :
    (xs.map f).sum ≤ U.card:=by
  induction xs generalizing U with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp hn
    have h0:=h x (by simp)
    have ht:=ih hn (U:=U.filter (fun p => p.1 ≠ x)) (by
      intro y hy
      apply (h _ (List.mem_cons_of_mem _ hy)).trans
      apply Finset.card_le_card
      intro p hp
      obtain ⟨hu,he⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hu,fun h' => hx (by
        rw [←h',he];exact hy)⟩,he⟩)
    rw [List.map_cons,List.sum_cons]
    exact (Nat.add_le_add h0 ht).trans (Finset.card_filter_add_card_filter_not _).le
def c_head_restore (y:ℕ):ℕ :=
  match decimal y with
  | [] => 0
  | d :: v => readNum (d :: 0 :: 0 :: v)
lemma c_head_restore_mem {x L:ℕ} (hx:(decimal x).length ≤ L)
    (hs:(decimal x).sum=9) (hh:sideGap (decimal x)) :
    x∈((Finset.range (10^(L-2))).filter (fun y => (decimal y).sum=9)).image c_head_restore:=by
  rw [←c_head_gap] at hh
  obtain ⟨d,u,hd,he⟩ := c_head_two_iff hh
  change decimal x=d :: 0 :: 0 :: u at he
  have hv:∀ b∈(d::u), b<10:=by
    intro b hb
    exact word_digits (x:=x) (by rw [he];simp at hb ⊢;tauto)
  have hy:decimal (readNum (d::u))=d::u:=by
    have heq:Nat.digits 10 (readNum (d::u))=(d::u).reverse:=by
      apply Nat.digits_ofDigits 10 (by decide)
      · exact fun b hb => hv b (List.mem_reverse.mp hb)
      · intro hn hn'
        have hh:=List.getLast?_eq_some_getLast hn
        rw [List.getLast?_reverse,hn'] at hh
        simp [hd] at hh
    simp [decimal,heq]
  apply Finset.mem_image.mpr
  refine ⟨readNum (d::u),Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,?_⟩,?_⟩
  · apply (Nat.digits_length_le_iff (by decide:1<10) _).mp
    rw [←List.length_reverse]
    change (decimal (readNum (d::u))).length ≤ L-2
    rw [hy,List.length_cons]
    rw [he,List.length_cons,List.length_cons,List.length_cons] at hx
    omega
  · rw [hy]
    simpa [he] using hs
  · rw [c_head_restore,hy]
    change readNum (d::0::0::u)=x
    rw [←he,read_decimal]
lemma c_wall20:wallRange (120000000*(3*27)) 20:=by
  apply wall_from_coeff (L:=21) _ (by decide)
  rw [cf_eval]
  decide +kernel
lemma c_wall40:wallRange (10^18*(3*60)) 40 :=
  wall_from_coeff (lt_of_le_of_lt (by decide) cf_40) (by decide)
section
variable {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a)
include h0 hs
lemma c_owned_cut {z L d q:ℕ}
    (hd:9*L<10^d) (hq:8≤ q) (ht:J a z+1≤2^q) {y:ℕ}
    (hy:y∉a z) (hl:y<10^L) (hs':(decimal y).sum=9) :
    z ≤ cfPure L+(d+1)*((J a z+1)*(3*q+1))+12:=by
  have hm:=c_keep_mem (x:=y) (by simp [r_keep,hs']) (decimal_len hl)
  have h:=missing_source h0 hs hd hq ht hy hm
  omega
lemma c_guard_cut {T z t L K R e d q:ℕ}
    (hz:z ≤ J a T) (hk:H a T ≤ K) (hr:rough (W a z) ≤ R)
    (hw:wallRange R t) (hg:cfGuardWitness L (10^(e+1)-1) t K)
    (hd:9*L<10^d) (hq:8≤ q) (ht:J a z+1≤2^q) :
    z ≤ cfPure L+((d+1)*((J a z+1)*(3*q+1))+12):=by
  obtain ⟨_,hy,hu⟩ := g_missing h0 hs hz hk hr hw hg
  exact missing_source h0 hs hd hq ht hu hy
lemma c_row2_source {T:ℕ} (hk:H a T<200000):J a T<10^18:=by
  by_contra! h
  have hr:=rough_source h0 hs (by decide:8≤60) (by decide:10^18≤2^60)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := cf_row19 (c_u2 h0 hs)
  exact h₄.not_ge (c_guard_cut h0 hs (e:=1) h hk.le hr c_wall40 cf_guard_19 h₃ h₁ h₂)
lemma c_grid_missing {T t K R L B:ℕ} (hk:H a T ≤ K)
    (hr:rough (W a (J a T)) ≤ R) (hw:wallRange R t)
    (hd:D a B <+: W a 1947) (hb:B ≤ T) (he:H a B=89)
    (hg:c_guarded L t K) :
    ∃ y, y<10^L∧(decimal y).sum=9 ∧ y ∉ a (J a T):=by
  obtain ⟨G,hg,hh⟩ := hg
  by_contra! h
  have h₁:=g_budget h0 hs le_rfl hk hr hw hd hb G (by
    intro x i hx
    obtain ⟨hl,hs',hw',hg'⟩ := hh x i hx
    refine ⟨h x hl hs',?_,hg'⟩
    intro hm
    obtain ⟨_,_,_,_,_,_,_,hall⟩ := s_prefix_stats h0 hs
    have:=List.all_eq_true.mp hall x hm
    simp [sideSmall,hs',hw'.not_ge] at this)
  omega
lemma c_first_cut {T B:ℕ} (hk:H a T<2500)
    (hd:D a B <+: W a 1947) (hb:B ≤ T) (he:H a B=89) :
    J a T≤120000000:=by
  have ht:=c_row2_source h0 hs (by omega:H a T<200000)
  have hr:=(rough_le (W_mono h0 hs ht.le)).trans
    (rough_source h0 hs (by decide:8≤60) (by decide))
  obtain ⟨y,hl,hs',hy⟩ := c_grid_missing h0 hs (by omega:H a T≤2499)
    hr c_wall40 hd hb he c_grid_13
  have hv:=(J_mono h0 hs ht.le).trans (c_u2 h0 hs)
  have hh:=c_owned_cut h0 hs (by decide:9*13<10^3) (by decide:8≤18)
    (by omega) hy hl hs'
  have hc:=c_early_size13
  omega
lemma c_grid_width {T B K L:ℕ} (hk:H a T ≤ K)
    (ht:J a T≤120000000)
    (hd:D a B <+: W a 1947) (hb:B ≤ T) (he:H a B=89)
    (hL:3≤ L) (hg:c_guarded L 20 K) :
    ∀ x ∈ a (J a T+1), r_keep x=false→(decimal x).length ≤ L:=by
  have hr:=(rough_le (W_mono h0 hs ht)).trans
    (rough_source h0 hs (by decide:8≤27) (by decide))
  obtain ⟨_,hl,hs',hy⟩ := c_grid_missing h0 hs hk hr c_wall20 hd hb he hg
  exact c_order_cap h0 hs hL hy hs' hl
lemma c_seed_cut {T B:ℕ} (hk:H a T<2500)
    (hd:D a B <+: W a 1947) (hb:B ≤ T) (he:H a B=89) :
    J a T+1≤500000:=by
  have ht:=c_first_cut h0 hs hk hd hb he
  have hw:=c_grid_width h0 hs (by omega:H a T≤2499) ht hd hb he
    (by decide:3≤12) c_grid_12
  exact (c_before_seed h0 hs hw).le
end
lemma c_few_zero_of_99 {x:ℕ} (h:(decimal x).length≤12)
    (hs:(decimal x).sum=99):(decimal x).count 0≤1:=by
  have:=write_word_stats (decimal x) (fun _ hd => word_digits hd)
  omega
lemma c_head_two_zero {u:List ℕ} (h:u.count 0≤1) :
    c_head_two (fun _ => 2) u=false:=by
  cases e:c_head_two (fun _ => 2) u with
  | false => rfl
  | true =>
    obtain ⟨d,v,hd,hu⟩ := c_head_two_iff e
    rw [hu,List.count_cons,List.count_append,List.count_replicate_self] at h
    omega
lemma c_no_pair {w:List ℕ} (h:w.count 0≤1) :
    c_two (fun _ => 2) w=0:=by
  induction w with
  | nil => rfl
  | cons d w ih =>
    rw [List.count_cons] at h
    have hh:w.count 0≤1:=by omega
    simp [c_two,ih hh,c_head_two_zero hh]
lemma c_early_head {L:ℕ} {xs:List ℕ} (hn:xs.Nodup) (hL:L≤12)
    (hw:∀ x ∈ xs, (decimal x).length ≤ L ∧ r_keep x=false) :
    (xs.map (fun y => (sideGap (decimal y)).toNat)).sum ≤ cf (L-2) 9:=by
  let U:=((Finset.range (10^(L-2))).filter (fun y => (decimal y).sum=9)).image c_head_restore
  have hh:(U ×ˢ ({0}:Finset ℕ)).card ≤ cf (L-2) 9:=by
    rw [Finset.card_product,Finset.card_singleton,mul_one,cf_card]
    exact Finset.card_image_le
  apply le_trans _ hh
  apply c_pair_sum _ hn
  intro x hx
  obtain ⟨hl,hk⟩ := hw x hx
  have hs:(decimal x).sum=9∨(decimal x).sum=99:=by simp [r_keep] at hk;tauto
  cases e:sideGap (decimal x) with
  | false => exact Nat.zero_le _
  | true =>
    rcases hs with hs|hs
    · apply Finset.card_pos.mpr
      exact ⟨(x,0),Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨c_head_restore_mem hl hs e,by simp⟩,rfl⟩⟩
    · rw [←c_head_gap,c_head_two_zero (c_few_zero_of_99 (hl.trans hL) hs)] at e
      contradiction
lemma c_early_cost {L:ℕ} {xs:List ℕ} (hn:xs.Nodup) (hL:L≤12)
    (hw:∀ x ∈ xs, (decimal x).length ≤ L ∧ r_keep x=false) :
    (xs.map (fun x => c_two_cost (decimal x))).sum ≤
      (L-3)*cf (L-3) 6 + cf (L-2) 9:=by
  have hh:(xs.map (fun x => c_two (fun _ => 2) (decimal x))).sum ≤
      (L-3)*cf (L-3) 6:=by
    apply le_trans _ (c_pair_bound L)
    apply c_pair_sum _ hn
    intro x hx
    obtain ⟨hl,hk⟩ := hw x hx
    have hs:(decimal x).sum=9∨(decimal x).sum=99:=by simp [r_keep] at hk;tauto
    rcases hs with hs|hs
    · exact c_pair_bound_word hl hs
    · rw [c_no_pair (c_few_zero_of_99 (hl.trans hL) hs)]
      exact Nat.zero_le _
  have hb:=Nat.add_le_add hh (c_early_head hn hL hw)
  simp only [c_two_cost,List.sum_map_add]
  exact hb
lemma c_early_fee {L:ℕ} {xs:List ℕ} (hn:xs.Nodup)
    (hw:∀ x ∈ xs, (decimal x).length ≤ L ∧ r_keep x=false) :
    c_fee 1 (xs.flatMap decimal) ≤ cfPure L * L:=by
  have hs:xs.toFinset ⊆ cfPureValues L:=by
    intro x hx
    obtain ⟨hl,hk⟩ := hw _ (List.mem_toFinset.mp hx)
    exact c_keep_mem hk hl
  have hn':xs.length ≤ cfPure L:=by
    rw [←List.toFinset_card_of_nodup hn]
    exact Finset.card_le_card hs
  have hf:=c_fee_count 1 (xs.flatMap decimal)
  rw [one_mul] at hf
  exact hf.trans (List.count_le_length.trans
    ((c_flat_length (fun x hx => (hw x hx).1)).trans (Nat.mul_le_mul_right L hn')))
lemma c_early_total {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a) {n L:ℕ}
    (hn:n≤500000) (hL:L≤12)
    (hw:∀ x ∈ a n, r_keep x=false→(decimal x).length ≤ L) :
    c_two (fun _ => 2) (W a n)≤807+((L-3)*cf (L-3) 6 + cf (L-2) 9) ∧
    c_fee 1 (W a n)≤14969+cfPure L * L:=by
  have hp:∀ x∈(a n).filter (fun x => !r_keep x),
      (decimal x).length≤ L ∧ r_keep x=false:=by
    intro x hx
    obtain ⟨hm,he⟩ := List.mem_filter.mp hx
    have he':r_keep x=false:=by simpa using he
    exact ⟨hw _ hm he',he'⟩
  have hnd:=(clock_nodup h0 hs n).filter (fun x => !r_keep x)
  have hh:=c_nonpure_costs ((a n).filter r_keep)
  obtain ⟨h₁,h₂⟩ := c_seed_scores h0 hs hn
  constructor
  · apply (c_two_total _).trans
    rw [c_part_sum]
    exact Nat.add_le_add (hh.1.trans h₁) (c_early_cost hnd hL hp)
  · rw [W,c_fee_filter]
    exact Nat.add_le_add (hh.2.trans h₂) (c_early_fee hnd hp)
lemma c_small_supply:500000*(3*19) < cf 12 21:=by
  rw [cf_eval]
  decide +kernel
lemma c_small_supply':(3+1)*(500000*(3*19+1))+12 < cf 52 8:=by
  rw [cf_eval]
  decide +kernel
lemma c_small_miss:10^30 < cfPure 35:=by
  rw [cfPure_eval (D:=3) (by decide)]
  decide +kernel
section
variable {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a)
include h0 hs
lemma c_small_alt {T s r:ℕ} (hn:J a T+1≤500000) (hl:2≤ s) (hu:s≤7)
    (hr:r=1∨(s=2 ∧ r=2)) :
    c_alternatives (a T) s 44 (fun _ => r):=by
  intro d e hd hd' he
  change e < r at he
  let v:=(10*s+d)*10^e
  have hv:21 ≤ v:=by
    have:=Nat.le_mul_of_pos_right (10*s+d) (Nat.pow_pos (by decide:0<10) (n:=e))
    unfold v
    omega
  have hv':v≤290:=by
    unfold v
    rcases hr with rfl|⟨rfl,rfl⟩
    · rw [show e=0 by omega,pow_zero,mul_one];omega
    · exact (Nat.mul_le_mul (show 10*2+d≤29 by omega)
        (Nat.pow_le_pow_right (by decide) (show e≤1 by omega))).trans (by decide)
  have ht:0 < rough (decimal s):=by interval_cases s <;> decide
  have hr':0 < rough (decimal v):=by
    unfold v
    rw [c_extend_digits (by omega) hd' e]
    exact lt_of_lt_of_le ht (rough_le (List.prefix_append _ _))
  have hc:=rough_read h0 hs (by decide:8≤19) (hn.trans (by decide))
  have hw:=(c_frequency_rough hr' (a T)).trans hc
  have hh:=(hw.trans (Nat.mul_le_mul_right _ hn)).trans_lt c_small_supply
  exact c_same_fresh hh hv (by omega:v-21≤9*32)
lemma c_small_exclude {T x:ℕ} (hn:J a T+1≤500000)
    (hx:x∈a T) (hz:88≤(decimal x).count 0) :
    (decimal x).sum≤7:=by
  have ht:=c_out_1 h0 hs (by omega:J a T<10^6) (c_u1 h0 hs)
  have hf:=wide_exception h0 hs (by decide:9*35<10^3) (by decide:8≤19)
    (hn.trans (by decide)) (ht.trans_lt c_small_miss)
  have hg:=(hf.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hn)) 12)).trans_lt c_small_supply'
  by_contra! h
  have:=c_gap_exclude h0 hs hg (by decide) hx h
  omega
end
def c_limits (L k:ℕ):Prop :=
  cf 44 2+(807+((L-3)*cf (L-3) 6 + cf (L-2) 9))+1 < cf k 2 ∧
  ∀ s:ℕ, 3≤ s → s≤7 →
    cf 44 s+(14969+cfPure L * L)+1 < cf k s
lemma c_pair_min (k:ℕ):(k/2)^2 ≤ cf k 2 :=
  cf_units (by omega)
lemma c_many_min (s k:ℕ):(k/s)^s ≤ cf k s :=
  cf_units (Nat.div_mul_le_self _ _)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
lemma c_limits_7:c_limits 7 88:=by
  constructor
  · simp only [cf_eval]
    decide +kernel
  · intro s hs hu
    rw [cfPure_eval (D:=3) (by decide),cf_eval,cf_eval]
    interval_cases s <;> decide +kernel
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
lemma c_limits_8:c_limits 8 119:=by
  constructor
  · simp only [cf_eval]
    decide +kernel
  · intro s hs hu
    rw [cfPure_eval (D:=3) (by decide),cf_eval,cf_eval]
    interval_cases s <;> decide +kernel
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
lemma c_limits_9:c_limits 9 149:=by
  constructor
  · simp only [cf_eval]
    decide +kernel
  · intro s hs hu
    rw [cfPure_eval (D:=3) (by decide),cf_eval,cf_eval]
    interval_cases s <;> decide +kernel
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
lemma c_limits_10:c_limits 10 299:=by
  constructor
  · apply lt_of_lt_of_le _ (c_pair_min 299)
    simp only [cf_eval]
    decide +kernel
  · intro s hs hu
    apply lt_of_lt_of_le _ (c_many_min s 299)
    rw [cfPure_eval (D:=3) (by decide),cf_eval]
    interval_cases s <;> decide +kernel
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
lemma c_limits_12:c_limits 12 799:=by
  constructor
  · apply lt_of_lt_of_le _ (c_pair_min 799)
    simp only [cf_eval]
    decide +kernel
  · intro s hs hu
    apply lt_of_lt_of_le _ (c_many_min s 799)
    rw [cfPure_eval (D:=3) (by decide),cf_eval]
    interval_cases s <;> decide +kernel
section
variable {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a)
include h0 hs
lemma c_small_bound {T L k:ℕ}
    (hn:J a T+1≤500000) (hK:89 ≤ H a T) (hk:k ≤ H a T-1)
    (hL:L≤12) (hc:c_limits L k)
    (hw:∀ x ∈ a (J a T+1), r_keep x=false→(decimal x).length ≤ L) :
    ∀ x ∈ a T, 2≤(decimal x).sum→(decimal x).count 0 < H a T - 1:=by
  obtain ⟨h₂,ho⟩ := c_early_total h0 hs hn hL hw
  intro x hx hs'
  by_contra! hz
  have hu:=c_small_exclude h0 hs hn hx (by omega)
  rcases eq_or_lt_of_le hs' with he|he
  · have halt:=c_small_alt h0 hs hn (by decide:2≤2) (by decide)
      (Or.inr ⟨rfl,rfl⟩)
    have h:=c_two_rank h0 hs hx he.symm (by omega) hz (by decide) halt
    have hh:=hc.1.trans_le (cf_mono _ hk)
    omega
  · have halt:=c_small_alt h0 hs hn hs' hu (Or.inl (rfl:1=1))
    have h:=c_fee_rank h0 hs hx rfl (by omega) hz (by omega) (by decide) halt
    have hh:=(hc.2 _ he hu).trans_le (cf_mono _ hk)
    omega
lemma c_gap_early {T:ℕ} (hl:89 ≤ H a T) (hu:H a T<2500) :
    ∀ x ∈ a T, 2≤(decimal x).sum→(decimal x).count 0 < H a T - 1:=by
  obtain ⟨N,_,_,hh,hc,hd,_⟩ := r_complete h0 hs
  rcases le_total T N with ht|ht
  · intro x hx hs'
    have hw:=(hc x ((prior (first_follows h0 hs) ht).subset hx)).2
    omega
  have he:=c_head_clock h0 hs (d:=88) hh
  have hd':D a N <+: W a 1947 := ⟨[5,0,0],hd.symm⟩
  have hn:=c_seed_cut h0 hs hu hd' ht he
  have hb:J a T≤120000000:=by omega
  by_cases h₇:H a T≤119
  · exact c_small_bound h0 hs hn hl (by omega) (by decide) c_limits_7
      (c_grid_width h0 hs h₇ hb hd' ht he (by decide) c_grid_7)
  by_cases h₈:H a T≤149
  · exact c_small_bound h0 hs hn hl (by omega) (by decide) c_limits_8
      (c_grid_width h0 hs h₈ hb hd' ht he (by decide) c_grid_8)
  by_cases h₉:H a T≤299
  · exact c_small_bound h0 hs hn hl (by omega) (by decide) c_limits_9
      (c_grid_width h0 hs h₉ hb hd' ht he (by decide) c_grid_9)
  by_cases h₁₀:H a T≤799
  · exact c_small_bound h0 hs hn hl (by omega) (by decide) c_limits_10
      (c_grid_width h0 hs h₁₀ hb hd' ht he (by decide) c_grid_10)
  exact c_small_bound h0 hs hn hl (by omega) (by decide) c_limits_12
    (c_grid_width h0 hs (by omega:H a T≤2499) hb hd' ht he (by decide) c_grid_12)
end

/-! Intermediate counts and the second digit -/
lemma m_sweep (i j k:ℕ) (D:List (ℕ × ℕ × ℕ)) (x y:ℕ)
    (a:i+j=k) (b:(r_D.take i).foldl (r_update 2) r_key=D)
    (c:((r_side (r_D.take i) r_key).map r_width).sum=x)
    (d:((r_side ((r_D.drop i).take j) D).map r_width).sum=y) :
    ((r_side (r_D.take k) r_key).map r_width).sum=x+y:=by
  rw [←a,List.take_add,s_apply,b,List.map_append,List.sum_append,c,d]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
lemma m_part0:((r_side (r_D.take 1218) r_key).map r_width).sum=1111111125902:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
lemma m_part1:((r_side ((r_D.drop 1218).take 1218) r_state_1218).map r_width).sum=27696:=by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
lemma m_part2:((r_side ((r_D.drop 2436).take 327) r_state_2436).map r_width).sum=7232:=by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16384 in
lemma m_phase :
    ((r_side r_B r_TA++r_side r_C r_TB).map r_width).sum≤123455560457 ∧
    ((r_side (r_D.take 2763) r_TC).map r_width).sum≤1111111160830:=by
  constructor
  · decide +kernel
  · rw [r_TC_key]
    have h:=m_sweep 1218 1218 2436 _ _ _ rfl r_checkpoint_1218 m_part0 m_part1
    exact le_of_eq (m_sweep 2436 327 2763 _ _ _ rfl r_checkpoint_2436 h m_part2)
lemma m_pure_width {xs:List ℕ}
    (h:∀ x ∈ xs, r_keep x=false→(decimal x).length≤12) :
    (xs.flatMap decimal).length≤((xs.filter r_keep).flatMap decimal).length+12*xs.length:=by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hw:=h x (by simp)
    have ht:=ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    cases he:r_keep x with
    | false =>
      have hl:=hw he
      simp only [List.filter_cons,he,Bool.false_eq_true,if_false,List.flatMap_cons,
        List.length_append,List.length_cons]
      omega
    | true =>
      simp only [List.filter_cons,he,if_true,List.flatMap_cons,List.length_append,List.length_cons]
      omega
section
variable {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a)
include h0 hs
lemma m_width_74 :
    ∃ t≤127601, 10^74 ∈ a t∧(W a t).length≤1240*10^9:=by
  obtain ⟨hd,hc,he,hside⟩ := r_AB h0 hs
  have hv:=r_stage_nines h0 hs (by decide:1947≤13727) he
  have hz:r_tape_D=1 :: 0 :: r_tape_D.tail.tail:=by rfl
  rw [hz] at hv
  have hd':r_book 2 (a 13727) r_TC:=fun d hs ha =>
    hd d hs (Or.inr (ha.resolve_left (by decide)))
  obtain ⟨j,hj,hju,_,hdb,hcb,htb,hkeep,hfull⟩ :=
    r_batch h0 hs (by decide:395≤13727) (by decide:(2:ℕ)≠0)
      (by decide:(1:ℕ)≠0) (by decide:13727+111111≤1300000) hd' hc hv
  have hf:r_full (a j):=by
    by_contra hn
    have:=hfull hn
    have hw:=r_budget_upper (a 13727)
    omega
  have he':=r_transfer he htb
  rw [r_tape_D] at he'
  have hlen:(r_D.take 2763).length=2763:=by
    rw [List.length_take,min_eq_left (by decide +kernel:2763≤ r_D.length)]
  have hroom:r_room 2 (j+(r_D.take 2763).length):=by
    rw [hlen]
    unfold r_room
    omega
  have hv':=((r_verify_join 2 [9,9,9,9] (r_D.take 2763) (r_D.drop 2763) r_TC).mp
    (by rw [List.take_append_drop];exact r_verify_D)).1
  have ht':=r_stage_read h0 hs (by omega) he' (r_four (by decide) _)
  have ht'':g_tape (a j) ((r_D.take 2763).flatMap decimal ++
      ((r_D.drop 2763).flatMap decimal++[9,9,9,9])):=by
    rw [←List.append_assoc,←List.flatMap_append,List.take_append_drop]
    exact ht'
  have hh:=r_chain h0 hs (by omega:395 ≤ j) hroom hdb (fun _ => hf) hcb ht'' hv'
  dsimp only at hh
  rw [hlen] at hh
  have hb:=hh.1 1 (by decide) (by decide)
  rw [r_head_74d] at hb
  have hm:=c_head_clock h0 hs (d:=74) hb
  refine ⟨j+2763,by omega,(c_markers h0 hs _ _).mpr (by omega),?_⟩
  have ht:=m_pure_width (c_pure_4 h0 hs (j+2763) (by omega) (by omega))
  rw [c_len h0 hs,hh.2.2.2.2 (by decide),hkeep,hside,
    List.flatMap_append,List.length_append,List.flatMap_append,List.length_append,
    r_fl_width,r_fl_width] at ht
  have ht₀:((a 1947).flatMap decimal).length=1245306:=by
    rw [(r_early_init h0 hs).1,List.flatMap_append,List.length_append,c_data_width,
      r_fl_width,c_first_width]
  have ht₁:(((a 1947).filter r_keep).flatMap decimal).length ≤
      ((a 1947).flatMap decimal).length:=((List.filter_sublist).flatMap decimal).length_le
  have hmj:j+2763≤127601:=by omega
  exact ht.trans ((Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (ht₁.trans ht₀.le)
    m_phase.1) m_phase.2) (Nat.mul_le_mul_left 12 hmj)).trans (by decide))
lemma m_clocks {z:ℕ} (hz:z≤10^70) :
    J a z≤1240*10^9 ∧ J a (J a z)<127601:=by
  obtain ⟨t,ht,he,hw⟩ := m_width_74 h0 hs
  have ht':=clock_positive h0 hs (by decide:8≤233)
    (hz.trans (by decide:10^70≤2^233)) (by decide:0<5) (by decide)
  obtain ⟨hu,_,hm⟩ := c_first_clock h0 hs ht' (by omega:9*5*z<10^74) he
  exact ⟨hm.trans hw,hu.trans_le ht⟩
end
section
open Finset
def midCost (p x:ℕ):=c_two (fun _ => p) (2 :: decimal x)
lemma m_head (p:ℕ) {u v:List ℕ} (hu:u≠[]) (hv:v.head? ≠ some 0) :
    c_head_two (fun _ => p) (u++v)=c_head_two (fun _ => p) u:=by
  cases u with
  | nil => contradiction
  | cons d u =>
    have h:List.replicate p 0 <+: u++v ↔ List.replicate p 0 <+: u:=by
      constructor
      · rintro ⟨w,hw⟩
        exact past_zeros hw.symm hv
      · exact fun hh => hh.trans (List.prefix_append _ _)
    simp only [List.cons_append,c_head_two,h]
lemma m_cut (p:ℕ) (u v:List ℕ) (hv:v.head? ≠ some 0) :
    c_two (fun _ => p) (u++v) ≤ c_two (fun _ => p) u + c_two (fun _ => p) (2::v):=by
  induction u with
  | nil => simp [c_two]
  | cons d u ih =>
    by_cases he:u=[]
    · subst u
      by_cases hv':c_head_two (fun _ => p) v <;>
        simp [c_two,hv',show c_head_two (fun _ => p) []=false by rfl]
      split <;> omega
    rw [List.cons_append,c_two,c_two,m_head p he hv]
    omega
lemma m_cut_full (p:ℕ) (u v:List ℕ) (hv:v.head? ≠ some 0) :
    c_two (fun _ => p) (2::(u++v)) ≤
    c_two (fun _ => p) (2::u) + c_two (fun _ => p) (2::v) :=
  m_cut p (2::u) v hv
lemma m_all (p:ℕ) {xs:List ℕ} (hn:xs.Nodup) :
    c_two (fun _ => p) (xs.flatMap decimal) ≤ ∑ x ∈ xs.toFinset, midCost p x:=by
  apply le_trans (show c_two (fun _ => p) (xs.flatMap decimal) ≤
      c_two (fun _ => p) (2::xs.flatMap decimal) by rw [c_two];omega)
  induction xs with
  | nil => simp [c_two,c_head_two]
  | cons x xs ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp hn
    rw [List.flatMap_cons,List.toFinset_cons,Finset.sum_insert (by simpa using hx)]
    exact (m_cut_full _ _ _ (head_of_source _)).trans (Nat.add_le_add_left (ih hn) _)
lemma m_at_most (p:ℕ) (u:List ℕ) :
    c_two (fun _ => p) (2::u) ≤ c_fee p u:=by
  induction u with
  | nil => simp [c_two,c_head_two,c_fee]
  | cons d u ih =>
    have h:c_two (fun _ => p) (d::u) ≤ c_two (fun _ => p) (2::u):=by
      rw [c_two,c_two]
      split
      · rename_i hh
        rw [if_pos ⟨rfl,hh.2⟩]
      · omega
    rw [c_two,c_fee]
    apply Nat.add_le_add (h.trans ih)
    simp only [c_head_two,decide_eq_true_eq,true_and,Nat.pos_iff_ne_zero]
    exact le_rfl
lemma m_fee_list (p:ℕ) {xs:List ℕ} (hn:xs.Nodup) :
    ∑ x ∈ xs.toFinset, midCost p x ≤ c_fee p (xs.flatMap decimal):=by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp hn
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using hx),List.flatMap_cons,
      c_fee_add _ _ _ (head_of_source _)]
    exact Nat.add_le_add (m_at_most _ _) (ih hn)
def midExpand (p y:ℕ):ℕ :=
  match decimal y with
  | [] => 0
  | d::u => readNum (d::(List.replicate p 0++u))
lemma m_compress {p x h s:ℕ} (hl:(decimal x).length ≤ h+p)
    (hs:(decimal x).sum=s) (he:c_head_two (fun _ => p) (decimal x)) :
    x∈(cfValues 10 h s).image (midExpand p):=by
  cases hw:decimal x with
  | nil => simp [hw,c_head_two] at he
  | cons d w =>
    rw [hw,c_head_two,decide_eq_true_eq] at he
    obtain ⟨hd,u,hu⟩ := he
    rw [←hu] at hw
    have ha:∀ e ∈ d::u, e<10:=by
      intro e hi
      apply word_digits (x:=x)
      rw [hw]
      simp only [List.mem_cons,List.mem_append]
      exact (List.mem_cons.mp hi).elim Or.inl (fun h => Or.inr (Or.inr h))
    let y:=readNum (d::u)
    have hy:decimal y=d::u:=by
      have h:Nat.digits 10 y=(d::u).reverse:=by
        apply Nat.digits_ofDigits 10 (by decide)
        · exact fun e hj => ha e (List.mem_reverse.mp hj)
        · intro hn hh
          have hj:=List.getLast?_eq_some_getLast hn
          rw [List.getLast?_reverse,hh,List.head?_cons,Option.some.injEq] at hj
          omega
      rw [decimal,h,List.reverse_reverse]
    rw [hw,List.length_cons,List.length_append,List.length_replicate] at hl
    rw [hw] at hs
    simp [List.sum_replicate] at hs
    refine Finset.mem_image.mpr ⟨y,cf_mem_values.mpr ⟨?_,?_⟩,?_⟩
    · apply (Nat.digits_length_le_iff (by decide:1<10) y).mp
      have ht:=congrArg List.length hy
      rw [decimal,List.length_reverse,List.length_cons] at ht
      omega
    · rw [←List.sum_reverse]
      change (decimal y).sum=s
      rw [hy,List.sum_cons,hs]
    · rw [midExpand,hy]
      change readNum (d::(List.replicate p 0++u))=x
      rw [←hw,read_decimal]
end
section
open Finset
def midInner (h p s:ℕ):Finset (ℕ × ℕ) :=
  (range 10).biUnion fun d => cfPositions (h+p) s 0 (2::d::List.replicate p 0)
def midBill (h s:ℕ):=(h-1)*cf (h-1) (s-2) + cf h s
lemma m_inner_bound {h s:ℕ} (p:ℕ) (hh:2 ≤ h) (hs:2 ≤ s) :
    (midInner h p s).card≤(h-1)*cf (h-1) (s-2):=by
  unfold midInner
  apply Finset.card_biUnion_le.trans
  rw [show h-1=h-2+1 by omega,cf_succ,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d hd
  have hd':=Finset.mem_range.mp hd
  have hv:∀ x∈2::d::List.replicate p (0:ℕ), x<10:=by
    intro x hx
    simp only [List.mem_cons,List.mem_replicate] at hx
    omega
  rw [cf_positions_card _ _ _ hv]
  simp [List.sum_replicate,show h+p-(p+1+1)=h-2 by omega]
  rw [Nat.sub_sub s 2 d]
  split <;> split <;> omega
lemma m_two_hits (x p:ℕ) (w:List ℕ) (U:Finset (ℕ × ℕ))
    (h:∀ (l:List ℕ) (d:ℕ) (u:List ℕ), 0< d →
      w=l++2 :: d :: (List.replicate p 0++u)→(x,u.length) ∈ U) :
    c_two (fun _ => p) w≤(U.filter (fun e => e.1=x ∧ e.2+p+1 < w.length)).card:=by
  induction w with
  | nil => exact Nat.zero_le _
  | cons d w ih =>
    have hh:=ih (fun l e u he hw => h (d::l) e u he (by rw [hw,List.cons_append]))
    let S:=U.filter (fun e => e.1=x ∧ e.2+p+1 < w.length)
    let V:=U.filter (fun e => e.1=x ∧ e.2+p+1<(d::w).length)
    have hsub:S ⊆ V:=by
      intro y hy
      obtain ⟨hm,he,hl⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨hm,he,by rw [List.length_cons];omega⟩
    rw [c_two]
    split
    · rename_i hz
      obtain ⟨e,u,he,hu⟩ : ∃ e u, 0< e ∧ w=e::(List.replicate p 0++u):=by
        have hh':=hz.2
        cases w with
        | nil => simp [c_head_two] at hh'
        | cons e w =>
          rw [c_head_two,decide_eq_true_eq] at hh'
          obtain ⟨he,u,hu⟩ := hh'
          exact ⟨e,u,he,by rw [hu]⟩
      have he':=h [] e u he (by rw [hz.1,hu,List.nil_append])
      have hl:w.length=p+u.length+1:=by
        rw [hu,List.length_cons,List.length_append,List.length_replicate]
      have hlt:S.card < V.card:=by
        apply Finset.card_lt_card
        refine ⟨hsub,?_⟩
        intro hbad
        have hn:(x,u.length) ∈ V:=Finset.mem_filter.mpr
          ⟨he',rfl,by dsimp only;rw [List.length_cons];omega⟩
        have hf:u.length+p+1 < w.length:=(Finset.mem_filter.mp (hbad hn)).2.2
        omega
      exact Nat.succ_le_of_lt (hh.trans_lt hlt)
    · rw [add_zero]
      exact hh.trans (Finset.card_le_card hsub)
lemma m_cost_inner {h p s x:ℕ} (hl:(decimal x).length ≤ h+p)
    (hs:(decimal x).sum=s):c_two (fun _ => p) (decimal x) ≤
      ((midInner h p s).filter (fun e => e.1=x)).card:=by
  apply le_trans (m_two_hits x p (decimal x) (midInner h p s) ?_)
  · exact Finset.card_le_card (fun _ he => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp he).1,(Finset.mem_filter.mp he).2.1⟩)
  intro l d u _ he
  apply Finset.mem_biUnion.mpr
  have hd:=word_digits (d:=d) (x:=x) (by rw [he];simp)
  exact ⟨d,Finset.mem_range.mpr hd,cf_positions_intro (u:=l) (v:=u) 0 hl hs
    (by rw [he];rfl)⟩
lemma m_cost_bound {h p s:ℕ} (hh:2 ≤ h) (hs:2 ≤ s)
    (X:Finset ℕ) (hx:∀ x ∈ X, (decimal x).length ≤ h+p∧(decimal x).sum=s) :
    ∑ x ∈ X, midCost p x ≤ midBill h s:=by
  let V:=(cfValues 10 h s).image (midExpand p)
  let U:=midInner h p s
  have hu (x:ℕ) (hy:x ∈ X) :
      midCost p x≤(U.filter (fun e => e.1=x)).card+(if x∈V then 1 else 0):=by
    rw [midCost,c_two]
    refine Nat.add_le_add (m_cost_inner (hx x hy).1 (hx x hy).2) ?_
    split
    · rename_i he
      rw [if_pos (m_compress (hx x hy).1 (hx x hy).2 he.2)]
    · omega
  unfold midBill
  apply (Finset.sum_le_sum hu).trans
  rw [Finset.sum_add_distrib,Finset.sum_card_fiberwise_eq_card_filter U X Prod.fst,
    Finset.sum_boole]
  exact Nat.add_le_add ((Finset.card_filter_le _ _).trans (m_inner_bound _ hh hs))
    ((Finset.card_le_card (show X.filter (fun x => x∈V) ⊆ V from fun _ h =>
      (Finset.mem_filter.mp h).2)).trans Finset.card_image_le)
lemma m_cost_zero {x p:ℕ} (he:0 < midCost p x) :
    p≤(decimal x).count 0:=by
  have hm:=he.trans_le (m_at_most p (decimal x))
  exact (Nat.le_mul_of_pos_right _ hm).trans (c_fee_count _ _)
end
lemma c_starts {r:ℕ} (hr:1≤ r) (w:List ℕ) :
    c_fee r w ≤ zeroStarts w:=by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [c_fee,zeroStarts,add_comm]
    refine Nat.add_le_add ?_ ih
    split
    · rename_i h
      obtain ⟨z,hz⟩ := h.2
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega:r≠0)
      have he:w.head?=some 0:=by rw [←hz,List.replicate_succ,List.cons_append];rfl
      rw [if_pos (And.intro h.1 he)]
    · omega
def c_class (xs:List ℕ) (s:ℕ):=xs.filter (fun y => (decimal y).sum == s)
lemma c_split_bill (f:ℕ → ℕ) (xs:List ℕ) :
    (xs.map f).sum=((xs.filter r_keep).map f).sum +
      (((c_class xs 9).map f).sum+((c_class xs 99).map f).sum):=by
  unfold c_class
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h:(decimal x).sum=9
    · simp [h,r_keep] at ih ⊢;omega
    by_cases h':(decimal x).sum=99
    · simp [h',r_keep] at ih ⊢;omega
    have he:r_keep x=true:=by simp [r_keep,h,h']
    simp only [List.filter_cons,he,beq_iff_eq,h,h',ite_true,ite_false,List.map_cons,List.sum_cons]
    omega
lemma c_fsum {xs:List ℕ} (hn:xs.Nodup) (f:ℕ → ℕ) :
    (xs.map f).sum = ∑ x ∈ xs.toFinset, f x:=by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp hn
    rw [List.map_cons,List.sum_cons,List.toFinset_cons,Finset.sum_insert (by simpa using hx),ih hn]
lemma c_one_bill {xs:List ℕ} {s h r:ℕ} (hs:2≤ s) (hh:2≤ h)
    (hn:xs.Nodup)
    (hw:∀ x ∈ xs, (decimal x).sum=s→(decimal x).length ≤ h+r) :
    ((c_class xs s).map (midCost r)).sum ≤ midBill h s ∧
    ((c_class xs s).map (fun x => c_fee r (decimal x))).sum≤(h+1)*cf h s:=by
  have hh':∀ x ∈ c_class xs s, (decimal x).length ≤ h+r∧(decimal x).sum=s:=by
    intro x hx
    obtain ⟨hm,hx⟩ := List.mem_filter.mp hx
    exact ⟨hw x hm (beq_iff_eq.mp hx),beq_iff_eq.mp hx⟩
  have hn':(c_class xs s).Nodup:=hn.filter _
  rw [c_fsum hn',←c_fee_sep]
  exact ⟨m_cost_bound hh hs _ (fun x hx => hh' x (List.mem_toFinset.mp hx)),
    cf_fee_zero hn' hh'⟩
lemma c_fee_prod {r q:ℕ} {xs:List ℕ}
    (h:∀ x ∈ xs, c_fee r (decimal x) ≤ q) :
    c_fee r (xs.flatMap decimal) ≤ xs.length*q:=by
  induction xs with
  | nil => simp [c_fee]
  | cons x xs ih =>
    rw [List.flatMap_cons,c_fee_add _ _ _ (head_of_source xs),List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih (fun y hy => h y (List.mem_cons_of_mem _ hy))) (h x (by simp))
section
variable {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a)
include h0 hs
lemma c_other_fee {N r q X:ℕ} (hr:1≤ r) (hq:8≤ q) (hX:X<2^q)
    (hc:((a N).filter r_keep).length ≤ X) :
    c_fee r (((a N).filter r_keep).flatMap decimal) ≤ X*q:=by
  apply le_trans _ (Nat.mul_le_mul_right _ hc)
  apply c_fee_prod
  intro x hx
  obtain ⟨hm,he⟩ := List.mem_filter.mp hx
  by_cases hl:3<(decimal x).length
  · have hh:∀ y:ℕ, 0 < y → y < x→(decimal y).sum=(decimal x).sum →
        y∈(a N).filter r_keep:=by
      intro y hy hu hd
      exact List.mem_filter.mpr ⟨c_earlier h0 hs hm hl y hy hu hd,
        by simpa only [r_keep,hd] using he⟩
    have h:=(few_intermediate hq (hc.trans_lt hX) (c_positive h0 hs _ x hm) hh).2
    have h₁:=zeros_capacity (decimal x)
    exact (c_starts hr _).trans (by omega)
  have h:=c_fee_count r (decimal x)
  have h₁:(decimal x).count 0≤(decimal x).length:=List.count_le_length
  exact (Nat.le_mul_of_pos_left _ hr).trans (by omega)
lemma c_mid_bill {N h g r q X:ℕ} (hr:1≤ r) (hh:2≤ h) (hg:2≤ g)
    (hq:8≤ q) (hX:X<2^q) (hc:((a N).filter r_keep).length ≤ X)
    (h9:∀ x ∈ a N, (decimal x).sum=9→(decimal x).length ≤ h+r)
    (h99:∀ x ∈ a N, (decimal x).sum=99→(decimal x).length ≤ g+r) :
    c_two (fun _ => r) (W a N) ≤ X*q+(midBill h 9 + midBill g 99) ∧
    c_fee r (W a N) ≤ X*q+((h+1)*cf h 9+(g+1)*cf g 99):=by
  have hn:=clock_nodup h0 hs N
  have hm:=c_other_fee h0 hs hr hq hX hc
  have h₉:=c_one_bill (by decide:2≤9) hh hn h9
  have h₉₉:=c_one_bill (by decide:2≤99) hg hn h99
  constructor
  · apply (m_all r hn).trans
    rw [←c_fsum hn,c_split_bill,c_fsum (hn.filter _)]
    exact Nat.add_le_add ((m_fee_list r (hn.filter _)).trans hm)
      (Nat.add_le_add h₉.1 h₉₉.1)
  · rw [W,c_fee_sep,c_split_bill,←c_fee_sep]
    exact Nat.add_le_add hm (Nat.add_le_add h₉.2 h₉₉.2)
end
lemma c_rough_side (w:List ℕ) :
    rough w+(if w.head?=some 0 then 1 else 0)=sideOther w:=by
  unfold rough mids
  induction w with
  | nil => rfl
  | cons d w ih =>
    rw [List.filter_cons,zeroStarts,sideOther]
    by_cases hd:d=0 <;> by_cases hd':d=9 <;> by_cases h:w.head?=some 0 <;>
      simp [hd,hd',h] at ih ⊢ <;> omega
lemma c_rough_total {L:ℕ} {xs:List ℕ}
    (hw:∀ x ∈ xs, r_keep x=false→(decimal x).length≤ L) :
    rough (xs.flatMap decimal) ≤ xs.length*L +
      (sideTotal (fun x => sideWeight (decimal x)) (xs.filter r_keep)).2.1:=by
  induction xs with
  | nil => simp [rough_nil,sideTotal]
  | cons x xs ih =>
    have ht:=ih (fun y hy => hw y (List.mem_cons_of_mem _ hy))
    have h:rough (decimal x)≤(sideWeight (decimal x)).2.1 :=
      (Nat.le_add_right _ _).trans (c_rough_side _).le
    rw [List.flatMap_cons,(rough_join _ _).2 (head_of_source _),List.filter_cons,
      List.length_cons,Nat.succ_mul]
    cases he:r_keep x with
    | false =>
      rw [if_neg (by decide:false≠true)]
      have hl:=(rough_small _ (fun _ hd => word_digits hd)).trans (hw x (by simp) he)
      omega
    | true =>
      rw [if_pos rfl,sideTotal]
      change _≤_+((sideWeight (decimal x)).2.1+_)
      omega
lemma c_charge_nonpure {xs:List ℕ}
    (h:∀ x ∈ xs, r_keep x→1 ≤ rough (decimal (decimal x).sum)) :
    (xs.filter r_keep).length ≤ rough (xs.flatMap (fun x => decimal (decimal x).sum)):=by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    have ht:=ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [List.flatMap_cons,List.filter_cons]
    apply le_trans _ (rough_join _ _).1
    split
    · rename_i he
      rw [List.length_cons]
      have:=h x (by simp) he
      omega
    · omega
lemma c_keep_step {p xs:List ℕ} {x y:ℕ}
    (hg:IsLeast {x:ℕ | 0 < x ∧ x ∉ xs ∧
      (∃ r, p=decimal (decimal x).sum++r ∧ r.head? ≠ some 0) ∧
      ∀ z:ℕ, 0 < z → z < x→(decimal z).sum=(decimal x).sum → z ∈ xs} x)
    (hy:y∉xs) (hy9:(decimal y).sum=9) (hl:y<10^100) (hk:r_keep x) :
    1 ≤ rough (decimal (decimal x).sum):=by
  by_contra! h
  obtain ⟨e,he⟩ := all_nine_sum (ds_pos hg.1.1) (by omega)
  have ht:2≤ e:=by
    by_contra! h
    interval_cases e <;> simp [r_keep,he] at hk
  have hx:x≤ y:=by
    apply greedy_le hg (c_sum_positive hy9 (by decide)) hy
    rw [hy9]
    obtain ⟨u,hv,_⟩ := hg.1.2.2.1
    rw [he,pure_nines,List.replicate_succ,List.cons_append] at hv
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega:e≠0)
    rw [List.replicate_succ,List.cons_append] at hv
    exact ⟨9::(List.replicate d 9++u),by rw [hv];rfl,by simp⟩
  have hu:=digit_sum_upper (hx.trans_lt hl)
  have hpow:=Nat.pow_le_pow_right (by decide:0<10) (by omega:3≤ e+1)
  omega
section
variable {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a)
include h0 hs
lemma c_keep_rough {t y:ℕ} (hy:y∉a (t-1))
    (hy9:(decimal y).sum=9) (hl:y<10^100) :
    ((a t).filter r_keep).length ≤ rough (D a t):=by
  apply c_charge_nonpure
  have hm (i:ℕ) (hi:i ≤ t) :
      ∀ x ∈ a i, r_keep x→1 ≤ rough (decimal (decimal x).sum):=by
    induction i with
    | zero => simp [h0 0 (by decide),firstTerms]
    | succ i ih =>
      by_cases ht:11 ≤ i
      · obtain ⟨_,x,_,hg,ha⟩ := hs i ht
        rw [ha]
        intro z hz hk
        rcases List.mem_append.mp hz with he|he
        · exact ih (by omega) _ he hk
        obtain rfl:=List.mem_singleton.mp he
        exact c_keep_step hg (fun h => hy
          ((prior (first_follows h0 hs) (by omega:i ≤ t-1)).subset h)) hy9 hl hk
      · have hh:∀ x ∈ a 19, r_keep x→1 ≤ rough (decimal (decimal x).sum):=by
          rw [initial_nineteen h0 hs]
          decide +kernel
        exact fun x hx => hh x ((prior (first_follows h0 hs) (by omega:i+1≤19)).subset hx)
  exact hm _ le_rfl
lemma c_source_rough {N L:ℕ} (hN:N≤500000) (hL:3≤ L) (hc:N< cf L 9) :
    rough (W a N) ≤ N*L+14969:=by
  have ht:(a N).toFinset.card < cf L 9:=(List.toFinset_card_le _).trans_lt
    (by rw [c_len h0 hs];exact hc)
  obtain ⟨y,hy,hd,hl⟩ := cf_fresh _ ht
  have hh:=c_order_cap h0 hs hL (show y∉a N by simpa using hy) hd hl
  have hw:=c_rough_total (xs:=a N) (L:=L) (fun x hx =>
    hh x ((prior (first_follows h0 hs) (Nat.le_succ N)).subset hx))
  rw [c_len h0 hs] at hw
  exact hw.trans (Nat.add_le_add_left (c_seed_scores h0 hs hN).2 _)
lemma c_keep_length {N t y:ℕ} (hN:N≤134000) (hv:J a t+1≤ N)
    (hy:y∉a (t-1)) (hy9:(decimal y).sum=9) (hl:y<10^100) :
    ((a t).filter r_keep).length ≤ N*12+14969:=by
  have h:=(J_rest h0 hs t).trans (W_mono h0 hs hv)
  exact ((c_keep_rough h0 hs hy hy9 hl).trans (rough_le h)).trans
    (c_source_rough h0 hs (by omega) (by decide:3≤12) (hN.trans_lt
      (by rw [cf_eval];decide +kernel)))
lemma c_keep_tighter {N t y:ℕ} (hN:N≤14300) (hv:J a t+1≤ N)
    (hy:y∉a (t-1)) (hy9:(decimal y).sum=9) (hl:y<10^100) :
    ((a t).filter r_keep).length ≤ N*9+14969:=by
  have h:=(J_rest h0 hs t).trans (W_mono h0 hs hv)
  exact ((c_keep_rough h0 hs hy hy9 hl).trans (rough_le h)).trans
    (c_source_rough h0 hs (by omega) (by decide:3≤9) (hN.trans_lt
      (by rw [cf_eval];decide +kernel)))
end
section
open Finset
def c_grid_ext (K r:ℕ):Finset (ℕ × ℕ × ℕ) :=
  (Icc 1 7 ×ˢ (Icc 1 10 ×ˢ Icc 1 7)).filter fun p =>
    cfGate 40 K r p ∧ p.1+1+p.2.2≤9
lemma c_grid_ext_ok {L K r:ℕ} (hr:4≤ r)
    (hc:K<(∑ p ∈ c_grid_ext K r, cfGateCount L 9 r p)+89) :
    c_guarded L 40 K:=by
  have ok (p) (h:p ∈ c_grid_ext K r):cfGuardOK p:=by
    obtain ⟨a,b,_,d,e,_⟩ := (Finset.mem_filter.mp h).2.1
    exact ⟨a,b,d,e⟩
  refine ⟨cfGuards L {9} (c_grid_ext K r) (fun _ => r),?_,?_⟩
  · rw [cf_guards_card L {9} _ ok,Finset.sum_singleton]
    simpa only [cfGateCount,cfGuardTerm,cf_eval] using hc
  intro x i hx
  obtain ⟨hl,hs,p,hm,u,v,he,hi⟩ := cf_guards_mem ok hx
  obtain ⟨a,b,c,d,e,f,g⟩ := (Finset.mem_filter.mp hm).2.1
  refine ⟨hl,Finset.mem_singleton.mp hs,?_,p.1,p.2.1,p.2.2,r,u,v,a,b,c,d,e,f,g,he,hi⟩
  rw [he]
  simp only [List.length_append,List.length_cons,List.length_replicate]
  omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
lemma c_grid_mid_13:c_guarded 13 40 3899 :=
  c_grid_ext_ok (by decide:4≤4) (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
lemma c_grid_mid_14:c_guarded 14 40 9799 :=
  c_grid_ext_ok (by decide:4≤4) (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
lemma c_grid_mid_15:c_guarded 15 40 11999 :=
  c_grid_ext_ok (by decide:4≤4) (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
lemma c_grid_mid_16:c_guarded 16 40 21999 :=
  c_grid_ext_ok (by decide:4≤5) (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
lemma c_grid_mid_17:c_guarded 17 40 46999 :=
  c_grid_ext_ok (by decide:4≤5) (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
lemma c_grid_mid_18:c_guarded 18 40 92999 :=
  c_grid_ext_ok (by decide:4≤5) (by decide +kernel)
end
lemma c_mid14_count:cfPure 14≤10400000000:=by
  rw [cfPure_eval (D:=3) (by decide)]
  decide +kernel
lemma c_mid_occupy {xs:List ℕ} {L:ℕ} (hn:xs.Nodup)
    (hw:∀ x ∈ xs, r_keep x=false→(decimal x).length ≤ L) :
    xs.length ≤ cfPure L+(xs.filter r_keep).length :=
  (inside_occupied xs (cfPureValues L) hn).trans
    (Nat.add_le_add_left (c_filter_pure hw) _)
section
variable {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a)
include h0 hs
lemma c_mid_missing {T L K:ℕ}
    (hK:2500 ≤ H a T) (hk:H a T ≤ K) (hU:H a T≤200000)
    (hg:c_guarded L 40 K) :
    ∃ y, y<10^L∧(decimal y).sum=9 ∧ y ∉ a (J a T):=by
  obtain ⟨N,_,_,hh,_,hd,_⟩ := r_complete h0 hs
  have he:=c_head_clock h0 hs (d:=88) hh
  have hb:N ≤ T:=by
    by_contra! h
    have:=H_mono h0 hs h.le
    omega
  have hr:=(rough_le (W_mono h0 hs (p_row2 h0 hs hU).le)).trans
    (rough_source h0 hs (by decide:8≤60) (by decide))
  exact c_grid_missing h0 hs hk hr c_wall40 (show D a N <+: W a 1947 from
    ⟨[5,0,0],hd.symm⟩) hb he hg
lemma c_mid_small {T L K:ℕ}
    (hK:2500 ≤ H a T) (hk:H a T ≤ K) (hU:H a T≤200000)
    (hg:c_guarded L 40 K) (hL:3≤ L) (hL':L≤100) :
    (∀ x ∈ a (J a T+1), r_keep x=false→(decimal x).length ≤ L) ∧
    ((a (J a T+1)).filter r_keep).length≤(if L≤14 then 145000 else 1623000):=by
  obtain ⟨y,hy,hy9,hm⟩ := c_mid_missing h0 hs hK hk hU hg
  have hw:=c_order_cap h0 hs hL hm hy9 hy
  refine ⟨hw,?_⟩
  have hm':y∉a (J a T+1-1):=by simpa using hm
  have hy':y<10^100:=hy.trans_le (Nat.pow_le_pow_right (by decide) hL')
  have hn:J a T+1≤10^18:=p_row2 h0 hs hU
  have hv:J a (J a T+1)≤133897 :=
    (J_mono h0 hs hn).trans (c_20 h0 hs le_rfl
      (clock_positive_three h0 hs (by decide))).2
  have hc:=c_keep_length h0 hs (by decide:134000≤134000)
    (by omega) hm' hy9 hy'
  split
  · rename_i h
    have h₁:=c_mid_occupy (L:=14) (clock_nodup h0 hs (J a T+1))
      (fun x hx hp => (hw x hx hp).trans h)
    rw [c_len h0 hs] at h₁
    have hs':=c_mid14_count
    have h₂:J a T+1≤11000000000:=by omega
    obtain ⟨_,he,_,hl,_⟩ := s_prefix_stats h0 hs
    have h₃:=(c_first_clock h0 hs
      (clock_positive_three h0 hs (h₂.trans (by decide))) (by omega) he).2.2
    rw [W,hl] at h₃
    exact (c_keep_tighter h0 hs (by decide:14300≤14300)
      (by omega) hm' hy9 hy').trans (by decide)
  · exact hc.trans (by decide)
end
lemma c_210_pool:10^18*(3*60) < cf 210 21 :=
  (show 10^18*(3*60)<10^21 by decide).trans_le (cf_units le_rfl)
lemma c_1700_pool:(6+1)*(10^18*(3*60+1))+12 < cf 1700 9:=by
  have h:=g_layer 1699 9 le_rfl
  rw [show 1699+1=1700 by decide] at h
  rw [cf_card]
  apply lt_of_lt_of_le _ h
  rw [Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel
section
variable {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a)
include h0 hs
lemma c_mid_exclude {T K x:ℕ} (hl:2500≤ K) (hk:K≤200000)
    (hT:T≤10^110) (hn:J a T+1≤10^18)
    (hx:x∈a T) (hz:K-1≤(decimal x).count 0) :
    (decimal x).sum≤8:=by
  have hf:=wide_exception h0 hs (by omega:9*(K/5)<10^6) (by decide:8≤60)
    (hn.trans (by decide)) (hT.trans_lt (cf_pure_fifth hl))
  have hg:=(hf.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hn)) 12)).trans_lt c_1700_pool
  by_contra! h
  have:=c_gap_exclude h0 hs hg (by decide) hx h
  omega
lemma c_mid_alt {T s S w r:ℕ} (hn:J a T+1≤10^18)
    (hs':2≤ s) (hu:s≤8) (hsu:s≤ S)
    (hr:1≤ r) (hw:210≤ w)
    (hv:(10*S+9)*10^(r-1)≤21+9*(w-210)) :
    c_alternatives (a T) s w (fun _ => r):=by
  intro d e hd hd' he
  change e< r at he
  let v:=(10*s+d)*10^e
  have hl:21 ≤ v:=by
    have:=Nat.le_mul_of_pos_right (10*s+d) (Nat.pow_pos (by decide:0<10) (n:=e))
    unfold v
    omega
  have hh:v≤21+9*(w-210) :=
    (Nat.mul_le_mul (by omega:10*s+d≤10*S+9)
      (Nat.pow_le_pow_right (by decide) (by omega:e≤ r-1))).trans hv
  have ht:0 < rough (decimal s):=by interval_cases s <;> decide
  have hr':0 < rough (decimal v):=by
    unfold v
    rw [c_extend_digits (by omega) hd' e]
    exact lt_of_lt_of_le ht (rough_le (List.prefix_append _ _))
  have hc:=rough_read h0 hs (by decide:8≤60) (hn.trans (by decide))
  have h₁:=(c_frequency_rough hr' (a T)).trans hc
  have h₂:=(h₁.trans (Nat.mul_le_mul_right _ hn)).trans_lt c_210_pool
  have h₃:=c_same_fresh h₂ hl (by omega:v-21≤9*(w-210))
  rwa [Nat.sub_add_cancel hw] at h₃
end
def c_mlimits_aux (b c:ℕ → ℕ → ℕ) (L k X q r w p:ℕ):Prop :=
  8≤ q ∧ X<2^q∧1≤ r∧1≤ p∧2+r≤ L∧2+p≤ L ∧
  210≤ w∧210≤ k/2 ∧
  29*10^(r-1)≤21+9*(w-210)∧89*10^(p-1)≤21+9*(k/2-210) ∧
  w*(w+1)+2*(X*q+(b (L-r) 9 + b (L-r) 99)+1) <
    (k-1)*k ∧
  2*(X*q+((L-p+1)*c (L-p) 9+(L-p+1)*c (L-p) 99)+1) <
    (k-1-k/2)*(k/2*(k/2+1))
def c_mlimits:=c_mlimits_aux midBill cf
def c_mbill (h s:ℕ):=(h-1)*cfPacked (h-1) (s-2) + cfPacked h s
lemma c_mlimits_ok {L k X q r w p:ℕ} 
    (hc:c_mlimits_aux c_mbill cfPacked L k X q r w p) :
    c_mlimits L k X q r w p:=by
  have he:cf=cfPacked:=funext (fun l => funext (cf_eval l))
  have hb:midBill=c_mbill:=by
    funext l s
    rw [midBill,c_mbill,he]
  rw [c_mlimits,he,hb]
  exact hc
lemma c_mlimits_13:c_mlimits 13 2500 145000 18 3 530 3:=c_mlimits_ok (by unfold c_mlimits_aux;decide +kernel)
lemma c_mlimits_14:c_mlimits 14 3900 145000 18 3 530 3:=c_mlimits_ok (by unfold c_mlimits_aux;decide +kernel)
lemma c_mlimits_15:c_mlimits 15 9800 1623000 21 3 530 3:=c_mlimits_ok (by unfold c_mlimits_aux;decide +kernel)
lemma c_mlimits_16:c_mlimits 16 12000 1623000 21 4 3430 3:=c_mlimits_ok (by unfold c_mlimits_aux;decide +kernel)
lemma c_mlimits_17:c_mlimits 17 22000 1623000 21 4 3430 4:=c_mlimits_ok (by unfold c_mlimits_aux;decide +kernel)
lemma c_mlimits_18:c_mlimits 18 47000 1623000 21 5 32430 4:=c_mlimits_ok (by unfold c_mlimits_aux;decide +kernel)
lemma c_mid_deficit {k s y:ℕ} (hk:2500≤ k) (hs:3≤ s) (hu:s≤8)
    (hy:2*y<(k-1-k/2)*(k/2*(k/2+1))) :
    cf (k/2) s + y < cf (k-1) s:=by
  have h₁:cf (k/2) 2 ≤ cf (k/2) (s-1) :=
    cf_mono_sum _ (by omega) (by omega)
  have h₂:y<(k-1-k/2)*cf (k/2) 2:=by
    rw [←cf_two,mul_left_comm] at hy
    omega
  exact (Nat.add_lt_add_left (h₂.trans_le (Nat.mul_le_mul_left _ h₁)) _).trans_le
    (cf_deficit (by omega) (by omega))
lemma c_two_deficit {k w y:ℕ} (hk:2500≤ k)
    (hy:w*(w+1)+2*y<(k-1)*k) :
    cf w 2 + y < cf (k-1) 2:=by
  have h:=cf_two (k-1)
  rw [Nat.sub_add_cancel (by omega:1≤ k)] at h
  rw [←cf_two,←h] at hy
  omega
section
variable {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a)
include h0 hs
lemma c_mid_pay {T k L X q r w p:ℕ}
    (hk:2500≤ k) (hK:k ≤ H a T) (hu:H a T≤200000)
    (hnum:c_mlimits L k X q r w p)
    (hw:∀ x ∈ a (J a T+1), r_keep x=false→(decimal x).length ≤ L)
    (hc:((a (J a T+1)).filter r_keep).length ≤ X) :
    ∀ x ∈ a T, 2≤(decimal x).sum→(decimal x).count 0 < H a T - 1:=by
  obtain ⟨hq,hX,hr,hp,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hnum
  have hn:J a T+1≤10^18:=p_row2 h0 hs hu
  have h₉ (u:ℕ) (h:u≤ L) :
      ∀ x ∈ a (J a T+1), (decimal x).sum=9→(decimal x).length ≤ L-u+u:=by
    rw [Nat.sub_add_cancel h]
    intro x hx he
    exact hw x hx (by simp [r_keep,he])
  have h₉₉ (u:ℕ) (h:u≤ L) :
      ∀ x ∈ a (J a T+1), (decimal x).sum=99→(decimal x).length ≤ L-u+u:=by
    rw [Nat.sub_add_cancel h]
    intro x hx he
    exact hw x hx (by simp [r_keep,he])
  intro x hx hs'
  by_contra! hz
  have hsum:=c_mid_exclude h0 hs (hk.trans hK) hu (p_out2 h0 hs hu) hn hx hz
  have hzero:k-1≤(decimal x).count 0:=by omega
  rcases eq_or_lt_of_le hs' with he|he
  · have ha:=c_mid_alt h0 hs hn (by decide:2≤2) (by decide) (le_rfl:2≤2)
      hr h₃ h₅
    have hc':=(c_mid_bill h0 hs hr (by omega:2≤ L-r) (by omega:2≤ L-r)
      hq hX hc (h₉ r (by omega)) (h₉₉ r (by omega))).1
    have ht:=c_two_rank h0 hs hx he.symm (by omega) hzero (by omega) ha
    have hlim:=c_two_deficit hk h₇
    omega
  · have ha:=c_mid_alt h0 hs hn hs' hsum hsum hp h₄ h₆
    have hc':=(c_mid_bill h0 hs hp (by omega:2≤ L-p) (by omega:2≤ L-p)
      hq hX hc (h₉ p (by omega)) (h₉₉ p (by omega))).2
    have ht:=c_fee_rank h0 hs hx rfl (by omega) hzero (by omega) (by omega) ha
    have hlim:=c_mid_deficit hk (by omega:3≤(decimal x).sum) hsum h₈
    omega
lemma c_mid_row {T k K L X q r w p:ℕ}
    (hk:2500≤ k) (hK:k≤ H a T) (hu:H a T≤ K)
    (hc:K≤200000) (hL:3≤ L) (hL':L≤100)
    (hg:c_guarded L 40 K) (hX:(if L≤14 then 145000 else 1623000) ≤ X)
    (hnum:c_mlimits L k X q r w p) :
    ∀ x ∈ a T, 2≤(decimal x).sum→(decimal x).count 0 < H a T - 1:=by
  obtain ⟨hw,hx⟩ := c_mid_small h0 hs (hk.trans hK) hu (hu.trans hc) hg hL hL'
  exact c_mid_pay h0 hs hk hK (hu.trans hc) hnum hw (hx.trans hX)
lemma c_gap_mid {T:ℕ} (hl:2500 ≤ H a T) (hu:H a T<93000) :
    ∀ x ∈ a T, 2≤(decimal x).sum→(decimal x).count 0 < H a T - 1:=by
  by_cases h13:H a T≤3899
  · exact c_mid_row h0 hs (by decide) (by omega) h13 (by decide) (by decide)
      (by decide) c_grid_mid_13 (by decide) c_mlimits_13
  by_cases h14:H a T≤9799
  · exact c_mid_row h0 hs (by decide) (by omega) h14 (by decide) (by decide)
      (by decide) c_grid_mid_14 (by decide) c_mlimits_14
  by_cases h15:H a T≤11999
  · exact c_mid_row h0 hs (by decide) (by omega) h15 (by decide) (by decide)
      (by decide) c_grid_mid_15 (by decide) c_mlimits_15
  by_cases h16:H a T≤21999
  · exact c_mid_row h0 hs (by decide) (by omega) h16 (by decide) (by decide)
      (by decide) c_grid_mid_16 (by decide) c_mlimits_16
  by_cases h17:H a T≤46999
  · exact c_mid_row h0 hs (by decide) (by omega) h17 (by decide) (by decide)
      (by decide) c_grid_mid_17 (by decide) c_mlimits_17
  exact c_mid_row h0 hs (by decide) (by omega) (by omega) (by decide) (by decide)
      (by decide) c_grid_mid_18 (by decide) c_mlimits_18
end

/-! Exceptions near the end of a run of nines -/
section
open Finset
def c_twice (L s:ℕ):Finset ℕ :=
  (range (2*10^L)).filter fun x => (decimal x).sum=s
lemma c_twice_card (L s:ℕ) (hs:1≤ s) :
    (c_twice L s).card=cf L s + cf L (s-1):=by
  let f:=fun y => 10^L + y
  let A:=(range (10^L)).filter (fun x => (decimal x).sum=s)
  let B:=(range (10^L)).filter (fun x => (decimal x).sum=s-1)
  have hf (y:ℕ) (hy:y<10^L):(decimal (f y)).sum=1+(decimal y).sum:=by
    simpa [f,show (decimal 1).sum=1 by decide] using r_cat_sum 1 L y hy
  have he:c_twice L s=A ∪ B.image f:=by
    ext x
    simp only [c_twice,A,B,Finset.mem_union,Finset.mem_filter,Finset.mem_range,
      Finset.mem_image]
    constructor
    · rintro ⟨hx,hd⟩
      rcases lt_or_ge x (10^L) with h|h
      · exact Or.inl ⟨h,hd⟩
      have hh:f (x-10^L)=x:=Nat.add_sub_of_le h
      have ht:=hf (x-10^L) (by omega)
      rw [hh] at ht
      exact Or.inr ⟨_,⟨by omega,by omega⟩,hh⟩
    · rintro (⟨h,hd⟩|⟨y,⟨h,hd⟩,rfl⟩)
      · exact ⟨by omega,hd⟩
      · exact ⟨by unfold f;omega,by rw [hf _ h];omega⟩
  have hdis:Disjoint A (B.image f):=by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hy
    have:=Finset.mem_range.mp (Finset.mem_filter.mp hx).1
    unfold f at this
    omega
  have hinj:Function.Injective f:=fun _ _ h => Nat.add_left_cancel h
  rw [he,Finset.card_union_of_disjoint hdis,Finset.card_image_of_injective _ hinj,
    cf_card,cf_card]
lemma c_twice_nine:134000<(c_twice 11 9).card:=by
  rw [c_twice_card _ _ (by decide),cf_eval,cf_eval]
  decide +kernel
lemma c_twice_ninetynine:(c_twice 11 99).card=12:=by
  rw [c_twice_card _ _ (by decide),cf_eval,cf_eval]
  decide +kernel
lemma c_ninth_count (x:ℕ) (w:List ℕ) (U:Finset (ℕ × ℕ))
    (h:∀ u v:List ℕ, w=u++9::v→(x,v.length)∈U) :
    sideNine w≤(U.filter (fun p => p.1=x ∧ p.2< w.length)).card:=by
  induction w with
  | nil => exact Nat.zero_le _
  | cons d w ih =>
    have hh:=ih (fun u v hu => h (d::u) v (by rw [hu,List.cons_append]))
    let S:=U.filter (fun p => p.1=x ∧ p.2< w.length)
    let V:=U.filter (fun p => p.1=x ∧ p.2<(d::w).length)
    have hsub:S ⊆ V:=by
      intro y hy
      obtain ⟨hm,he,hl⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨hm,he,by rw [List.length_cons];omega⟩
    rw [sideNine,add_comm]
    split
    · rename_i he
      have hd:=beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp he).1
      have hlt:S.card < V.card:=by
        apply Finset.card_lt_card
        refine ⟨hsub,?_⟩
        intro hbad
        have hm:(x,w.length) ∈ V:=Finset.mem_filter.mpr
          ⟨h [] w (by rw [hd];rfl),rfl,Nat.lt_succ_self _⟩
        exact (Nat.lt_irrefl _ (Finset.mem_filter.mp (hbad hm)).2.2)
      exact Nat.succ_le_of_lt (hh.trans_lt hlt)
    · exact hh.trans (Finset.card_le_card hsub)
lemma c_count_nines {xs:List ℕ} (hn:xs.Nodup)
    (h:∀ x ∈ xs, (decimal x).length≤12∧(decimal x).sum=9) :
    (xs.map (fun x => sideNine (decimal x))).sum≤12:=by
  let U:=cfPositions 12 9 0 [9]
  have hc:U.card≤12:=by
    rw [show U=cfPositions 12 9 0 [9] by rfl,cf_positions_card _ _ _ (by simp)]
    simp [cf_zero]
  apply le_trans _ hc
  apply c_pair_sum _ hn
  intro x hx
  apply (c_ninth_count x (decimal x) U ?_).trans
  · exact Finset.card_le_card (fun _ h' => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp h').1,(Finset.mem_filter.mp h').2.1⟩)
  intro u v he
  exact cf_positions_intro (u:=u) (v:=v) 0 (h x hx).1 (h x hx).2 (by rw [he];rfl)
end
lemma c_nine_join (u v:List ℕ):sideNine (u++v) ≤ sideNine u + sideNine v:=by
  induction u with
  | nil => simp [sideNine]
  | cons d u ih =>
    rw [List.cons_append,sideNine,sideNine,add_assoc]
    refine Nat.add_le_add ?_ ih
    cases u with
    | nil =>
      by_cases h:d=9
      · simp [h];split <;> omega
      · simp [h]
    | cons d u => exact le_rfl
lemma c_nine_flat (xs:List ℕ) :
    sideNine (xs.flatMap decimal)≤(xs.map (fun x => sideNine (decimal x))).sum:=by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.map_cons,List.sum_cons]
    exact (c_nine_join _ _).trans (Nat.add_le_add_left ih _)
lemma c_nine_other (xs:List ℕ) :
    (xs.map (fun x => sideNine (decimal x))).sum =
      (sideTotal (fun x => sideWeight (decimal x)) xs).2.2:=by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,sideTotal,ih];rfl
lemma c_nine_short (w:List ℕ):sideNine w ≤ w.length:=by
  induction w with
  | nil => rfl
  | cons d w ih => rw [sideNine,List.length_cons];split <;> omega
lemma c_nine_by_width {xs:List ℕ} (hw:∀ x ∈ xs, (decimal x).length≤12) :
    (xs.map (fun x => sideNine (decimal x))).sum ≤ xs.length*12:=by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih (fun y hy => hw y (List.mem_cons_of_mem _ hy)))
      ((c_nine_short _).trans (hw x (by simp)))
lemma c_count_ninetynines {xs:List ℕ} (hn:xs.Nodup)
    (h:∀ x ∈ xs, x<2*10^11∧(decimal x).sum=99) :
    (xs.map (fun x => sideNine (decimal x))).sum≤144:=by
  have hw:∀ x ∈ xs, (decimal x).length≤12:=fun x hx => decimal_len
    ((h x hx).1.trans_le (by decide))
  have hsub:xs.toFinset ⊆ c_twice 11 99:=by
    intro x hx
    obtain ⟨hl,hs⟩ := h x (List.mem_toFinset.mp hx)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl,hs⟩
  have ht:=Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hn,c_twice_ninetynine] at ht
  exact (c_nine_by_width hw).trans (Nat.mul_le_mul_right _ ht)
section
variable {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a)
include h0 hs
lemma c_small_head {N:ℕ} (hn:N≤134000) :
    ∀ x ∈ a N, r_keep x=false → x<2*10^11:=by
  have hc:(a N).length<(r_pool (2*10^11)).card:=by
    rw [c_len h0 hs]
    exact hn.trans_lt c_twice_nine
  obtain ⟨y,_,hy,hd,hl⟩ := r_fresh hc
  induction N with
  | zero => simp [h0 0 (by decide),firstTerms]
  | succ n ih =>
    by_cases h:11≤ n
    · obtain ⟨p,x,_,hg,ha⟩ := hs n h
      rw [ha]
      intro z hz hp
      rw [List.mem_append,List.mem_singleton] at hz
      have hu:=prior (first_follows h0 hs) (Nat.le_succ n)
      have hh:y∉a n:=fun h => hy (hu.subset h)
      rcases hz with hz|rfl
      · exact ih (by omega) (by rw [c_len h0 hs];exact
          (show n≤134000 by omega).trans_lt c_twice_nine) hh _ hz hp
      · exact (c_order9 hg hh hd hp).trans_lt hl
    · intro x hx _
      rw [g_read h0 hs _ 19 (by omega),initial_nineteen h0 hs] at hx
      exact ((c_seed_11 _ (by omega)).1 x hx).2.trans_le (by decide)
lemma c_nine_runs {n:ℕ} (hn:n≤134000):sideNine (W a n)≤3258:=by
  obtain ⟨N,hl,_,_,_,_,hh⟩ := r_complete h0 hs
  have he:=(s_seed (r_early_init h0 hs).1 hh).1
  obtain ⟨r,hr⟩ := (prior (first_follows h0 hs) (by omega:n≤ N)).filter r_keep
  rw [←hr,sideTotal_append] at he
  have hx:(sideTotal (fun x => sideWeight (decimal x)) ((a n).filter r_keep)).2.2≤3102 :=
    (Nat.le_add_right _ _).trans (congrArg (fun v => v.2.2) he).le
  have hu:=c_small_head h0 hs hn
  have h₉:=c_count_nines (xs:=c_class (a n) 9) ((clock_nodup h0 hs n).filter _)
    (by
      intro x hx
      obtain ⟨hm,he⟩ := List.mem_filter.mp hx
      have hd:=beq_iff_eq.mp he
      exact ⟨decimal_len ((hu _ hm (by simp [r_keep,hd])).trans_le (by decide)),hd⟩)
  have h₉₉:=c_count_ninetynines (xs:=c_class (a n) 99) ((clock_nodup h0 hs n).filter _)
    (by
      intro x hx
      obtain ⟨hm,he⟩ := List.mem_filter.mp hx
      have hd:=beq_iff_eq.mp he
      exact ⟨hu _ hm (by simp [r_keep,hd]),hd⟩)
  apply (c_nine_flat _).trans
  rw [c_split_bill,c_nine_other]
  exact Nat.add_le_add hx (Nat.add_le_add h₉ h₉₉)
end
section
open Finset
def c_stops (v:List ℕ):Finset ℕ :=
  (range v.length).filter fun i =>
    (v.drop i).head?=some 9∧(v.drop (i+1)).head? ≠ some 9
def c_last_four (v:List ℕ):Finset ℕ :=
  (c_stops v ×ˢ range 4).image fun p => p.1-p.2
lemma c_stops_card (v:List ℕ):(c_stops v).card ≤ sideNine v:=by
  induction v with
  | nil => simp [c_stops,sideNine]
  | cons d v ih =>
    let U:=(c_stops v).image Nat.succ
    have hh (j:ℕ) (h:j+1 ∈ c_stops (d::v)):j+1 ∈ U:=by
      obtain ⟨hj,h₁,h₂⟩ := Finset.mem_filter.mp h
      refine Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨?_,?_,?_⟩,rfl⟩
      · exact Finset.mem_range.mpr (Nat.lt_of_succ_lt_succ (Finset.mem_range.mp hj))
      · simpa only [List.drop_succ_cons] using h₁
      · simpa only [List.drop_succ_cons] using h₂
    have hm:U.card ≤ sideNine v:=Finset.card_image_le.trans ih
    rw [sideNine]
    split
    · apply le_trans _ (Nat.add_le_add_left hm _)
      rw [add_comm]
      apply le_trans _ (Finset.card_insert_le 0 U)
      apply Finset.card_le_card
      rintro (_|j) h
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hh j h)
    · rename_i he
      rw [zero_add]
      apply le_trans _ hm
      apply Finset.card_le_card
      rintro (_|j) h
      · obtain ⟨_,h₁,h₂⟩ := Finset.mem_filter.mp h
        have hd:d=9:=by simpa using h₁
        have hg:v.head? ≠ some 9:=by simpa using h₂
        simp [hd,hg] at he
      · exact hh j h
lemma c_last_card (v:List ℕ):(c_last_four v).card ≤ sideNine v*4:=by
  unfold c_last_four
  apply Finset.card_image_le.trans
  rw [Finset.card_product,Finset.card_range]
  exact Nat.mul_le_mul_right _ (c_stops_card v)
lemma c_all_nines {v:List ℕ} {i n:ℕ}
    (h:∀ j:ℕ, j< n→(v.drop (i+j)).head?=some 9) :
    List.replicate n 9 <+: v.drop i:=by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    have hg:=ih (i:=i+1) (by
      intro j hj
      rw [show i+1+j=i+(j+1) by omega]
      exact h _ (by omega))
    have hf:=h 0 (by omega)
    rw [add_zero] at hf
    rw [←List.drop_drop] at hg
    rw [List.replicate_succ]
    cases he:v.drop i with
    | nil => simp [he] at hf
    | cons d ds =>
      rw [he] at hg hf
      have hd:d=9:=by simpa using hf
      subst d
      simpa using hg
lemma c_safe_four {v:List ℕ} {i:ℕ}
    (h:(v.drop i).head?=some 9) (hi:i∉c_last_four v) :
    List.replicate 4 9 <+: v.drop (i+1):=by
  have hp (j:ℕ) (hj:j≤4):(v.drop (i+j)).head?=some 9:=by
    induction j with
    | zero => exact h
    | succ j ih =>
      have h₁:=ih (by omega)
      by_contra he
      apply hi
      apply Finset.mem_image.mpr
      refine ⟨(i+j,j),Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr ?_,h₁,?_⟩,Finset.mem_range.mpr hj⟩,by simp⟩
      · by_contra! hl
        rw [List.drop_eq_nil_of_le hl] at h₁
        contradiction
      · simpa only [Nat.add_assoc] using he
  apply c_all_nines
  intro j hj
  rw [show i+1+j=i+(j+1) by omega]
  exact hp _ (by omega)
end
section
open Finset
section
variable {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a)
include h0 hs
lemma c_index_strict:StrictMono (fun i => (D a i).length+1):=by
  apply strictMono_nat_of_lt_succ
  intro i
  obtain ⟨x,hx⟩ := first_follows h0 hs i
  have hp:=f_token_pos (c_positive h0 hs _ x (show x∈a (i+1) by rw [hx];simp))
  unfold D
  rw [read_step hx,List.length_append]
  omega
lemma c_next_block {M:ℕ} (hm:J a M+1≤134000) :
    ∃ S:Finset ℕ, S.card≤14000∧∀ j x:ℕ,
      j+2 ≤ M → a (j+1)=a j++[x]→(decimal x).sum=99 → j∉S →
      19≤ j ∧ D a (j+1)++List.replicate 4 9 <+: W a (J a M+1):=by
  let w:=W a (J a M+1)
  let f:=fun j => (D a j).length+1
  let U:=(range M).filter fun j => f j ∈ c_last_four w
  refine ⟨range 19 ∪ U,?_,?_⟩
  · have hc:U.card≤(c_last_four w).card :=
      Finset.card_le_card_of_injOn f (fun _ he => (Finset.mem_filter.mp he).2)
        (c_index_strict h0 hs).injective.injOn
    have hb:=hc.trans ((c_last_card w).trans
      (Nat.mul_le_mul_right 4 (c_nine_runs h0 hs hm)))
    apply (Finset.card_union_le _ _).trans
    rw [Finset.card_range]
    omega
  intro j x hj hx h₉₉ hs'
  have h₁:19≤ j:=Nat.le_of_not_lt (fun h =>
    hs' (Finset.mem_union_left _ (Finset.mem_range.mpr h)))
  have h₂:f j ∉ c_last_four w:=fun h => hs' (Finset.mem_union_right _ <|
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h⟩)
  refine ⟨h₁,?_⟩
  obtain ⟨u,hu⟩ := (D_mono h0 hs (by omega:j+1≤ M)).trans (J_rest h0 hs M)
  have h₃:D a (j+1)=D a j++[9,9]:=by
    rw [D,D,read_step hx,h₉₉]
    rfl
  have h₄:w=D a j++(9::9::u):=by unfold w;rw [←hu,h₃,List.append_assoc];rfl
  have h₅:(w.drop (f j)).head?=some 9:=by
    rw [h₄,show f j=(D a j).length+1 by rfl,←List.drop_drop,List.drop_left]
    rfl
  have h₆:=c_safe_four h₅ h₂
  have h₇:(D a (j+1)).length=f j+1:=by rw [h₃,List.length_append];rfl
  rw [←h₇,← show D a (j+1)++u=w from hu,List.drop_left] at h₆
  rw [←hu]
  exact prepend _ h₆
lemma c_inside_both {j M x:ℕ} (hj:j+2≤ M) (hj':19≤ j)
    (hx:a (j+1)=a j++[x]) (hd:(decimal x).sum=99)
    (hp:D a (j+1)++List.replicate 4 9 <+: W a (J a M+1)) :
    D a j++List.replicate 4 9 <+: W a j ∧
    D a (j+1)++List.replicate 4 9 <+: W a (j+1):=by
  have hv:=hp.trans (W_mono h0 hs (Nat.succ_le_succ (J_le a M)))
  have hf:D a j++List.replicate 4 9 <+: W a (M+1):=by
    apply List.IsPrefix.trans _ hv
    have he:D a (j+1)=D a j++[9,9]:=by rw [D,D,read_step hx,hd];rfl
    rw [he,List.append_assoc]
    exact prepend _ (by decide)
  have grow (n:ℕ) (hn:19≤ n) (hu:n≤ M+1)
      (hh:D a n++List.replicate 4 9 <+: W a (M+1)) :
      D a n++List.replicate 4 9 <+: W a n:=by
    apply segment_order hh (W_mono h0 hs hu)
    rw [List.length_append,List.length_replicate]
    exact c_buffer_four h0 hs _ hn
  exact ⟨grow _ hj' (by omega) hf,grow _ (by omega) (by omega) hv⟩
end
end
lemma c_next_allowed {p q u:List ℕ}
    (hp:List.replicate 4 9 <+: p) (hq:List.replicate 4 9 <+: q)
    (hu:u <+: q) (ht:nonzeros u≤3) :
    ∃ r, p=u++r ∧ r.head? ≠ some 0:=by
  have hn:¬ List.replicate 4 9 <+: u:=by
    intro h
    have hh:=(h.filter (fun x => x != 0)).length_le
    exact (show ¬4≤3 by decide) (show 4≤3 from hh.trans ht)
  have he:u <+: List.replicate 4 9 :=
    (List.prefix_or_prefix_of_prefix hu hq).resolve_right hn
  have hl:u.length<4:=by
    by_contra! h
    exact hn (segment_order hq hu (by rw [List.length_replicate];exact h))
  obtain ⟨v,hv⟩ := hp
  have h:u=List.replicate u.length 9:=by
    have hh:=List.prefix_iff_eq_take.mp he
    rwa [List.take_replicate,min_eq_left hl.le] at hh
  refine ⟨List.replicate (4-u.length) 9++v,?_,?_⟩
  · conv => rhs;lhs;rw [h]
    rw [←List.append_assoc,←List.replicate_add,Nat.add_sub_of_le hl.le,hv]
  · obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero (by omega:4-u.length≠0)
    rw [e,List.replicate_succ,List.cons_append]
    simp
lemma c_successors {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a) {M:ℕ}
    (hn:M≤3*10^19) (hm:J a M+1≤134000) :
    ∃ S:Finset ℕ, S.card≤14000∧∀ j x y:ℕ,
    j+2 ≤ M → a (j+1)=a j++[x] → a (j+2)=a (j+1)++[y] →
    (decimal x).sum=99 → j∉S →
    ∀ z:ℕ, z∉a (j+1)→((decimal z).sum=9∨(decimal z).sum=99) →
      x < y ∧ y ≤ z:=by
  obtain ⟨S,hS,he⟩ := c_next_block h0 hs hm
  refine ⟨S,hS,?_⟩
  intro j x y hj hx hy h₉₉ hj' z hz hsz
  obtain ⟨hi,hh⟩ := he j x hj hx h₉₉ hj'
  obtain ⟨hh₁,hh₂⟩ := c_inside_both h0 hs hj hi hx h₉₉ hh
  obtain ⟨p,x',hp,hg,ha⟩ := hs j (by omega)
  have hx':x'=x:=List.singleton_inj.mp (List.append_cancel_left (ha.symm.trans hx))
  subst x'
  obtain ⟨q,y',hq,hf,hb⟩ := hs (j+1) (by omega)
  have hy':y'=y:=List.singleton_inj.mp (List.append_cancel_left (hb.symm.trans hy))
  subst y'
  have h₁:List.replicate 4 9 <+: p:=by
    rw [W,hp] at hh₁
    exact strip_pre hh₁
  have h₂:List.replicate 4 9 <+: q:=by
    rw [W,hq] at hh₂
    exact strip_pre hh₂
  have ht:=clock_positive_three h0 hs hn y
    ((prior (first_follows h0 hs) hj).subset (by rw [hy];simp))
  have h₃:decimal (decimal y).sum <+: q:=by
    obtain ⟨r,hr,_⟩ := hf.1.2.2.1
    exact ⟨r,hr.symm⟩
  have hxy:=greedy_le hg hf.1.1
    (fun h => hf.1.2.1 ((prior (first_follows h0 hs) (Nat.le_succ _)).subset h))
    (c_next_allowed h₁ h₂ h₃ ht)
  have hne:x≠y:=by
    intro h
    apply hf.1.2.1
    rw [hx,h];simp
  refine ⟨lt_of_le_of_ne hxy hne,?_⟩
  apply greedy_le hf (c_sum_positive rfl (by omega)) hz
  rcases hsz with h|h
  · rw [h];exact rep_nine_available (d:=3) (n:=1) h₂ (by decide)
  · rw [h];exact rep_nine_available (d:=3) (n:=2) h₂ (by decide)

/-! From 3800000 through the large induction threshold -/
section
open Finset
lemma m_pascal (l:ℕ) {s:ℕ} (hs:s<9) :
    cf (l+1) (s+1)=cf (l+1) s + cf l (s+1):=by
  have e:=cfIn_slide (by decide:1<10) l s
  rw [if_neg (by omega),add_zero] at e
  exact e
lemma m_rise (l:ℕ) {s:ℕ} (hs:s<9) :
    (s+1) * cf l (s+1)=(l+s)*cf l s:=by
  induction s generalizing l with
  | zero => simp [cf_zero,cf_one]
  | succ t ih =>
    have step (i:ℕ):i*cf (i+1) (t+1)=(i+(t+1))*cf i (t+1):=by
      rw [m_pascal _ (show t<9 by omega)]
      have h₁:=ih (i+1) (by omega)
      have h₂:=ih i (by omega)
      rw [m_pascal _ (show t<9 by omega)] at h₁
      nlinarith only [h₁,h₂]
    induction l with
    | zero => simp [cf,cfIn_zero_width]
    | succ i hi =>
      rw [m_pascal _ hs]
      nlinarith only [hi,step i]
def midSmall (l:ℕ):ℕ → ℕ
  | 0 => 1
  | s+1 => (l+s)*midSmall l s/(s+1)
lemma m_small {l s:ℕ} (hs:s≤9):cf l s=midSmall l s:=by
  induction s with
  | zero => exact cf_zero l
  | succ s ih =>
    rw [midSmall,←ih (by omega),←m_rise l (show s<9 by omega),Nat.mul_div_cancel_left _ (by omega)]
lemma m_cap :
    (42+1)*(10^70*(3*233+1))+12 < cf 39000 21:=by
  have h:=cf_pow 13000 7 3
  rw [m_small (by decide)] at h
  exact lt_of_lt_of_le (by decide +kernel) h
lemma m_nine:cf 106 9<7*10^12:=by
  rw [m_small (by decide)]
  decide +kernel
lemma m_sixteen:1240*10^9 < cfPure 16:=by
  rw [cfPure_eval (D:=3) (by decide)]
  decide +kernel
lemma m_low_count:cf 27 99+10^15<10^26:=by
  rw [cf_eval]
  decide +kernel
lemma m_wall:wallRange ((10^70+1)*(3*233+1)) 200 :=
  wall_from_coeff cf_200 (by decide)
lemma m_small_wall:wallRange (10^26*(3*90)) 50:=by
  apply wall_from_coeff (L:=55) _ (by decide)
  rw [cf_eval]
  decide +kernel
lemma m_27:cfGuardWitness 27 99 200 (38*10^8):=by
  apply cf_guard_packed {(9,2,9)} 10 <;> decide +kernel
lemma m_guard_mono {L M s t K:ℕ}
    (hg:cfGuardWitness L s t K) (h:L ≤ M) :
    cfGuardWitness M s t K:=by
  obtain ⟨G,hn,hh⟩ := hg
  refine ⟨G,hn,fun x i hx => ?_⟩
  have he:=hh x i hx
  exact ⟨he.1.trans_le (Nat.pow_le_pow_right (by decide) h),he.2⟩
end
section
open Finset
set_option maxRecDepth 4096 in
def midOther (x:ℕ):=(decimal x).sum != 99
set_option maxRecDepth 4096 in
lemma m_filter_card (xs:List ℕ) (hn:xs.Nodup) (P Q:ℕ → Bool)
    (h:∀ x∈xs, P x=true → Q x=true) :
    (xs.filter P).length≤(xs.filter Q).length:=by
  rw [←List.toFinset_card_of_nodup (hn.filter P),←List.toFinset_card_of_nodup (hn.filter Q)]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hm,he⟩ := List.mem_filter.mp (List.mem_toFinset.mp hx)
  exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hm,h x hm he⟩)
set_option maxRecDepth 4096 in
lemma m_inside {L:ℕ} (xs:List ℕ) (hn:xs.Nodup)
    (hl:∀ x ∈ xs, (decimal x).sum=99→(decimal x).length ≤ L) :
    xs.length ≤ cf L 99+(xs.filter midOther).length:=by
  apply le_trans (inside_occupied xs (cfValues 10 L 99) hn)
  apply Nat.add_le_add_left
  apply m_filter_card xs hn
  intro x hx he
  apply bne_iff_ne.mpr
  intro hs
  apply of_decide_eq_true he
  exact cf_mem_values.mpr ⟨(Nat.digits_length_le_iff (by decide:1<10) x).mp
      (by simpa [decimal] using hl x hx hs),by simpa [decimal] using hs⟩
set_option maxRecDepth 4096 in
def midTail (L x:ℕ):=midOther x && !((decimal x).sum == 9 && decide (x<10^L))
set_option maxRecDepth 4096 in
lemma m_skip_nine (L:ℕ) (xs:List ℕ) (hn:xs.Nodup) :
    (xs.filter midOther).length ≤ cf L 9+(xs.filter (midTail L)).length:=by
  have h:=inside_occupied _ (cfValues 10 L 9) (hn.filter midOther)
  rw [List.filter_filter] at h
  refine h.trans (Nat.add_le_add_left (m_filter_card xs hn _ _ ?_) _)
  intro x _ he
  have hh:=Bool.and_eq_true_iff.mp he
  apply Bool.and_eq_true_iff.mpr
  refine ⟨hh.2,?_⟩
  by_cases hx:x<10^L
  · have hm:(decimal x).sum≠9:=fun h' => of_decide_eq_true hh.1
      (cf_mem_values.mpr ⟨hx,by simpa [decimal] using h'⟩)
    simp [hm]
  · simp [hx]
set_option maxRecDepth 4096 in
lemma m_pure_false {L:ℕ} (h:9*L<999):∀ x ∈ cfPureValues L, midTail L x=false:=by
  intro x hx
  obtain ⟨hl,e,hs⟩ := cf_pure_mem.mp hx
  have ht:=digit_sum_upper hl
  have he:e≤1:=by
    by_contra! h
    have hh:=Nat.pow_le_pow_right (by decide:0<10) (show 3 ≤ e+1 by omega)
    omega
  interval_cases e
  · have hh:(decimal x).sum=9:=hs
    simp [midTail,hh,hl]
  · have hh:(decimal x).sum=99:=hs
    simp [midTail,midOther,hh]
set_option maxRecDepth 4096 in
def midNoGuard (xs:List ℕ) (t K:ℕ):Prop :=
  ∀ x ∈ xs, 3≤(decimal x).sum→3<(decimal x).length →
    ¬cfGuardWitness ((decimal x).length-1) (decimal x).sum t K
set_option maxRecDepth 4096 in
lemma m_ninety_nine {L t K:ℕ} {xs:List ℕ} (hn:midNoGuard xs t K)
    (hl:3 ≤ L) (hg:cfGuardWitness L 99 t K) :
    ∀ x ∈ xs, (decimal x).sum=99→(decimal x).length ≤ L:=by
  intro x hx hs
  by_contra! hh
  have hh':=hn x hx (by omega) (by omega)
  rw [hs] at hh'
  exact hh' (m_guard_mono hg (by omega))
section
variable {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a)
include h0 hs
set_option maxRecDepth 4096 in
lemma m_no_guard {T K:ℕ} (hk:H a T ≤ K) (hz:J a T+1≤10^70) :
    midNoGuard (a (J a T+1)) 200 K:=by
  have h:=rough_source h0 hs (by decide:8≤233)
    (show J a T≤2^233 by omega)
  have h':rough (W a (J a T))≤(10^70+1)*(3*233+1) :=
    h.trans (Nat.mul_le_mul (by omega) (Nat.le_succ _))
  exact fun _ hx he hl => g_for_sum h0 hs hk h' m_wall hx he hl
set_option maxRecDepth 4096 in
lemma m_pure_cut {L t x:ℕ} (h:9*L<999)
    (hn:x ∉ a t) (hx:x<10^L) (hs':(decimal x).sum=99)
    (hm:J a t≤1240*10^9) :
    ((a t).filter (midTail L)).length≤9*10^14:=by
  have hq:=pure_exception h0 hs (by omega:9*L<10^3)
    (by decide:8≤41) (by omega:J a t+1≤2^41) hn
    (cf_pure_mem.mpr ⟨hx,1,hs'⟩) (midTail L) (m_pure_false h)
  omega
set_option maxRecDepth 4096 in
lemma m_other {T:ℕ} (hk:H a T≤10^40) (hz:J a T+1≤10^70) :
    ((a (J a T+1)).filter midOther).length≤10^15:=by
  have h:=rough_source h0 hs (by decide:8≤233)
    (show J a T≤2^233 by omega)
  have h':rough (W a (J a T))≤(10^70+1)*(3*233+1) :=
    h.trans (Nat.mul_le_mul (by omega) (Nat.le_succ _))
  have hlen:=m_ninety_nine (show midNoGuard (a (J a T+1)) 1000 (10^40) from
    (fun _ hx he hl => g_for_sum h0 hs hk h' (wall_weaken m_wall (by decide)) hx he hl))
    (by decide) cf_guard_105
  have hu:105<(decimal ((10^11-1)*10^95)).length ∧
      (decimal ((10^11-1)*10^95)).sum=99∧(10^11-1)*10^95<10^106:=by decide +kernel
  have hn:(10^11-1)*10^95 ∉ a (J a T+1):=fun hh => hu.1.not_ge (hlen _ hh hu.2.1)
  have hm:=(m_clocks h0 hs hz).1
  have hq:=m_pure_cut h0 hs (L:=106) (by decide) hn hu.2.2 hu.2.1 hm
  apply (m_skip_nine 106 _ (clock_nodup h0 hs _)).trans
  exact (Nat.add_le_add m_nine.le hq).trans (by omega)
set_option maxRecDepth 4096 in
lemma m_no_guard_small {T K:ℕ} (hk:H a T ≤ K) (hu:K≤38*10^8)
    (hz:J a T+1≤10^70):midNoGuard (a (J a T+1)) 50 K:=by
  have hl:=m_ninety_nine (m_no_guard h0 hs (hk.trans hu) hz) (by decide) m_27
  have ht:=m_inside _ (clock_nodup h0 hs _) hl
  rw [c_len h0 hs] at ht
  have he:=ht.trans_lt ((Nat.add_le_add_left (m_other h0 hs
    (hk.trans (hu.trans (by decide))) hz) _).trans_lt m_low_count)
  have h:=rough_source h0 hs (by decide:8≤90) (show J a T≤2^90 by omega)
  have h':rough (W a (J a T))≤10^26*(3*90) :=
    h.trans (Nat.mul_le_mul_right _ (by omega))
  exact fun _ hx he hl => g_for_sum h0 hs hk h' m_small_wall hx he hl
set_option maxRecDepth 4096 in
lemma m_other_rank {T x:ℕ} (hk:H a T≤10^40) (hz:J a T+1≤10^70)
    (hx:x ∈ a (J a T+1)) (hs':3≤(decimal x).sum)
    (hl:3<(decimal x).length) (he:(decimal x).sum≠99) :
    cf ((decimal x).length-1) (decimal x).sum≤10^15:=by
  rw [cf_card]
  apply le_trans _ (m_other h0 hs hk hz)
  apply le_trans _ (List.toFinset_card_le _)
  apply Finset.card_le_card
  intro y hy
  obtain ⟨hu,hd⟩ := Finset.mem_filter.mp hy
  exact List.mem_toFinset.mpr (List.mem_filter.mpr
    ⟨(prior (first_follows h0 hs) (Nat.le_succ (J a T))).subset
      (shorter_present h0 hs hx hs' hl y (Finset.mem_range.mp hu) hd),
     bne_iff_ne.mpr (hd ▸ he)⟩)
end
end
section
open Finset
lemma m_rough {p:ℕ} (hp:1 ≤ p) (w:List ℕ):c_fee p w ≤ rough w:=by
  apply le_trans _ (Nat.le_add_left (zeroStarts w) (mids w))
  induction w with
  | nil => exact le_rfl
  | cons d w ih =>
    rw [c_fee,zeroStarts,add_comm _ (zeroStarts w)]
    apply Nat.add_le_add ih
    split
    · rename_i h
      obtain ⟨u,hu⟩ := h.2
      have ht:w.head?=some 0:=by
        rw [←hu]
        cases p with
        | zero => omega
        | succ p => simp [List.replicate_succ]
      rw [if_pos ⟨h.1,ht⟩]
    · omega
lemma m_fee_split (p:ℕ) (xs:List ℕ) (f:ℕ → Bool) :
    c_fee p (xs.flatMap decimal) =
    c_fee p ((xs.filter f).flatMap decimal) +
    c_fee p ((xs.filter (fun x => !(f x))).flatMap decimal):=by
  rw [c_fee_sep,c_fee_sep,c_fee_sep]
  induction xs with
  | nil => simp
  | cons x xs ih => cases h:f x <;> simp [h] <;> omega
lemma m_fee_coarse {p b:ℕ} (hp:1 ≤ p) {xs:List ℕ}
    (hh:∀ x ∈ xs, rough (decimal x) ≤ b) :
    c_fee p (xs.flatMap decimal) ≤ b*xs.length:=by
  induction xs with
  | nil => simp [c_fee]
  | cons x xs ih =>
    rw [List.flatMap_cons,c_fee_add _ _ _ (head_of_source xs),List.length_cons,
      Nat.mul_succ,add_comm]
    exact Nat.add_le_add (ih (fun y hy => hh y (List.mem_cons_of_mem x hy)))
      ((m_rough hp _).trans (hh x (by simp)))
lemma m_fee_short {p h:ℕ} {xs:List ℕ} (hn:xs.Nodup)
    (hl:∀ x ∈ xs, (decimal x).length ≤ h+p) :
    c_fee p (xs.flatMap decimal)≤(h+1)*10^h:=by
  let f:=fun s => cfPositions (h+p) s 0 (List.replicate p 0)
  let U:=(range (9*h+1)).biUnion f
  have hu:U.card≤(h+1)*10^h:=by
    apply Finset.card_biUnion_le.trans
    simp only [f,cf_zero_positions,←Finset.mul_sum]
    exact (Nat.mul_le_mul_left _ (cfIn_sum 10 h (by decide)).le)
  apply le_trans _ hu
  apply cf_fee_fibers hn
  intro x hx
  by_cases he:0 < c_fee p (decimal x)
  · have hc:=(Nat.le_mul_of_pos_right p he).trans (c_fee_count _ _)
    have hw:=write_word_stats (decimal x) (fun _ h => word_digits h)
    have h':=hl x hx
    have hs:(decimal x).sum ∈ range (9*h+1):=Finset.mem_range.mpr (by omega)
    have hh (l:List ℕ) (d:ℕ) (u:List ℕ) (_hd:d≠0)
        (e:decimal x=l++d :: (List.replicate p 0++u)) :
        (x,u.length) ∈ U :=
      Finset.mem_biUnion.mpr ⟨_,hs,cf_positions_intro (u:=l++[d]) (v:=u) 0 h' rfl
        (by rw [e,List.append_assoc];rfl)⟩
    exact (cf_fee_hits x p (decimal x) U hh).trans
      (Finset.card_le_card (fun _ h'' => Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp h'').1,(Finset.mem_filter.mp h'').2.1⟩))
  · omega
section
variable {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a)
include h0 hs
lemma m_second_fee {t:ℕ} (ht:t≤10^70) :
    c_fee 6 (W a (J a t+1))≤12*10^10:=by
  obtain ⟨hm,hu⟩ := m_clocks h0 hs ht
  have hq:=wide_exception h0 hs (by decide:9*16<10^3) (by decide:8≤17)
    (by omega:J a (J a t)+1≤2^17) (hm.trans_lt m_sixteen)
  have hb:=rough_word h0 hs (by decide:8≤41) (by omega:J a t+1≤2^41)
  have hp:=first_follows h0 hs
  obtain ⟨x,he⟩ := hp (J a t)
  have hw:=hb x (by rw [he];simp)
  let f:=fun y:ℕ => decide (10^16 ≤ y)
  have hc:c_fee 6 (((a (J a t)).filter f).flatMap decimal)≤123*((a (J a t)).filter f).length :=
    m_fee_coarse (by decide) (fun y hy => hb y
      ((prior hp (Nat.le_succ _)).subset (List.mem_filter.mp hy).1))
  have hs':c_fee 6 (((a (J a t)).filter (fun y => !(f y))).flatMap decimal)≤11*10^10:=by
    apply m_fee_short (h:=10) ((clock_nodup h0 hs _).filter _)
    intro y hy
    apply decimal_len
    simpa [f] using (List.mem_filter.mp hy).2
  have he':=m_rough (by decide:1≤6) (decimal x)
  change ((a (J a t)).filter f).length≤_ at hq
  rw [W,he,List.flatMap_append,c_fee_add _ _ _ (head_of_source _),
    m_fee_split _ _ f,List.flatMap_singleton]
  omega
end
end
section
open Finset
lemma m_deficit {K s:ℕ} (hk:10000 ≤ K) (hs:3 ≤ s) (hu:s≤20) :
    20*cf (4*K/5) s + K^3≤20*cf (K-1) s:=by
  let L:=4*K/5
  have h₁:79*K≤100*L:=by unfold L;omega
  have h₂:19*K≤100*(K-1-L):=by unfold L;omega
  have hx:=Nat.mul_le_mul h₂ (Nat.mul_le_mul h₁ h₁)
  have hb:K^3≤20*((K-1-L)*cf L 2):=by
    have ht:=cf_two L
    rw [←mul_assoc 20 _ _,show 20*(K-1-L)=10*(K-1-L)*2 by ring,mul_assoc _ 2,ht]
    nlinarith only [hx,Nat.zero_le ((K-1-L)*L)]
  have hc:=Nat.mul_le_mul_left (K-1-L)
    (cf_mono_sum L (show 2 ≤ s-1 by omega) (by omega))
  have hd:=cf_deficit (by unfold L;omega:L ≤ K-1) (show 1≤ s by omega)
  change 20*cf L s + K^3≤_
  omega
section
variable {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a)
include h0 hs
lemma m_wide_supply {T:ℕ} (hk:3800000 ≤ H a T) (hu:H a T≤10^40)
    (hz:J a T+1≤10^70) (ht:T≤10^(max 30 (H a T/10))) :
    ((a T).filter (fun y => 10^(H a T/3) ≤ y)).length < cf 39000 21:=by
  have hc:T < cfPure (H a T/3):=ht.trans_lt
    ((Nat.pow_le_pow_right (by decide) (by omega)).trans_lt (cf_pure_third (by omega)))
  have hh:=wide_exception h0 hs (by omega:9*(H a T/3)<10^42) (by decide:8≤233)
    (hz.trans (by decide)) hc
  exact lt_of_le_of_lt (hh.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ hz)) _)) m_cap
lemma m_sum_two_alt {t r w:ℕ} (hz:J a t+1≤10^70)
    (hw:29*10^(r-1)+8+9*39000≤9*w) :
    c_alternatives (a t) 2 w (fun _ => r):=by
  intro d e hd hd' he
  change e < r at he
  let v:=(10*2+d)*10^e
  have hv:21 ≤ v :=
    (show 21≤10*2+d by omega).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
  have hv':0 < rough (decimal v):=by
    unfold v
    rw [c_extend_digits (by decide) hd' e]
    exact lt_of_lt_of_le (by decide:0 < rough (decimal 2)) (rough_le (List.prefix_append _ _))
  have hc:=rough_read h0 hs (by decide:8≤233) (hz.trans (by decide))
  have hq:=(c_frequency_rough hv' (a t)).trans hc
  have hq':((a t).filter (fun x => (decimal x).sum == v)).length < cf 39000 21 :=
    hq.trans_lt (lt_of_le_of_lt (by omega) m_cap)
  obtain ⟨y,hy,hs',hl⟩ := c_same_fresh hq' hv (by omega:v-21≤9*((v+8)/9))
  have hh:v≤29*10^(r-1):=Nat.mul_le_mul (by omega)
    (Nat.pow_le_pow_right (by decide) (by omega))
  exact ⟨y,hy,hs',hl.trans_le (Nat.pow_le_pow_right (by decide) (by omega))⟩
lemma m_second_freq {t:ℕ} (hz:t≤10^70) :
    ((a t).filter (fun y => (decimal y).sum == 2)).length≤19*10^10:=by
  have hm:=(m_clocks h0 hs hz).1
  have ha:=m_sum_two_alt h0 hs (by omega:J a t+1≤10^70)
    (by decide:29*10^(6-1)+8+9*39000≤9*370000)
  have hh:=c_fee_upper h0 hs (by decide:0<2) (by decide) (by decide) ha
  have he:=m_second_fee h0 hs hz
  have:=cf_two 370000
  omega
omit h0 hs in
lemma m_other_alt {T s r:ℕ} (hs':3 ≤ s) (hu:s≤20)
    (hf:((a T).filter (fun y => 10^(H a T/3) ≤ y)).length < cf 39000 21)
    (hk:3800000 ≤ H a T) (hr:7 ≤ r) (hK:38*10^(r-2) ≤ H a T) :
    c_alternatives (a T) s (4*H a T/5) (fun _ => r-2):=by
  intro d e hd hd' he
  change e < r-2 at he
  let v:=(10*s+d)*10^e
  have hv:21 ≤ v :=
    (show 21≤10*s+d by omega).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
  obtain ⟨y,hy,he',hl⟩ := c_wide_fresh hf (by decide) hv
    (by omega:v-21≤9*((v+8)/9))
  have hh:v≤209*10^(r-3):=Nat.mul_le_mul (by omega)
    (Nat.pow_le_pow_right (by decide) (by omega))
  rw [show r-2=r-3+1 by omega,pow_succ 10] at hK
  exact ⟨y,hy,he',hl.trans_le (Nat.pow_le_pow_right (by decide) (by omega))⟩
lemma m_coarse_fee {T L r:ℕ} (hk:H a T≤10^40) (hz:J a T+1≤10^70)
    (hr:1 ≤ r) (hL:r ≤ L)
    (hl:∀ x ∈ a (J a T+1), (decimal x).sum=99→(decimal x).length ≤ L) :
    c_fee r (W a (J a T+1))≤7*10^17+(L-r+1)*cf (L-r) 99:=by
  have hb:=rough_word h0 hs (by decide:8≤233) (hz.trans (by decide))
  rw [W,m_fee_split r _ midOther]
  apply Nat.add_le_add
  · have hh:=m_fee_coarse hr (xs:=(a (J a T+1)).filter midOther)
      (fun x hx => hb x (List.mem_filter.mp hx).1)
    exact (hh.trans (Nat.mul_le_mul_left _ (m_other h0 hs hk hz))).trans (by decide)
  · apply cf_fee_zero ((clock_nodup h0 hs _).filter _)
    intro x hx
    obtain ⟨hm,he⟩ := List.mem_filter.mp hx
    have hh:(decimal x).sum=99:=by simpa [midOther] using he
    exact ⟨(hl x hm hh).trans_eq (Nat.sub_add_cancel hL).symm,hh⟩
end
end
section
open Finset
def midEval (l s:ℕ):ℕ:=if s≤9 then midSmall l s else cfPacked l s
lemma m_eval (l s:ℕ):midEval l s=cf l s:=by
  unfold midEval
  split
  · exact (m_small (by assumption)).symm
  · exact (cf_eval _ _).symm
def midGates:Finset (ℕ × ℕ × ℕ) :=
  {(1,2,1),(5,1,1),(5,1,4),(5,1,7),(5,1,9)}
lemma m_grid {L s R K w:ℕ} (hs:3 ≤ s) (hr:9*(K+1)<11*10^R)
    (hw:2*w+R+5 ≤ L) (he:K<(w+1)^2 * cf w (s-3)) :
    cfGuardWitness L s 50 K:=by
  let f:=fun i:ℕ => (1,2+i,1)
  have hf:Function.Injective f:=by
    intro i j h
    exact Nat.add_left_cancel (congrArg (fun z:ℕ × ℕ × ℕ => z.2.1) h)
  apply cf_guard_witness ((range (w+1)).image f) R
  · intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    change 1≤1∧1<10∧1≤2+i∧1≤1∧1<10∧50≤1*10^(2+i)∧9*(K+1)<11*10^R
    have h:=Nat.pow_le_pow_right (by decide:0<10) (show 2≤2+i by omega)
    omega
  · rw [Finset.sum_image hf.injOn]
    apply he.trans_le
    calc
      _ = ∑ _i ∈ range (w+1), (w+1)*cf w (s-3):=by
        rw [Finset.sum_const,Finset.card_range,pow_two,mul_assoc]
        rfl
      _≤_:=by
        apply Finset.sum_le_sum
        intro i hi
        have h:=Finset.mem_range.mp hi
        unfold cfGuardTerm f
        dsimp only
        rw [if_pos (by omega)]
        exact Nat.mul_le_mul (by omega) (cf_mono _ (by omega))
def midCell (L s R K:ℕ):Bool :=
  let w:=(L-R-5)/2
  decide (10^15 < midEval L s) ||
  decide (2*w+R+5 ≤ L ∧ K<(w+1)^2 * midEval w (s-3)) ||
  decide (K < ∑ v ∈ midGates, cfGateCount L s R v)
lemma m_cell_sound {L s R K:ℕ} (hs:3 ≤ s) (hr:9*(K+1)<11*10^R)
    (hc:midCell L s R K) :
    10^15 < cf L s ∨ cfGuardWitness L s 50 K:=by
  simp only [midCell,Bool.or_eq_true,decide_eq_true_eq,m_eval] at hc
  rcases hc with (he|⟨hw,he⟩)|he
  · exact Or.inl he
  · exact Or.inr (m_grid hs hr hw he)
  · right
    apply cf_guard_packed midGates R _ he
    intro v hv
    simp only [midGates,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl <;> unfold cfGate <;> dsimp only <;> omega
def midCellWidth (hs:List ℕ) (s:ℕ):=hs[s-3]?.getD 11
def midCellCost (hs:List ℕ) (s:ℕ) :=
  let h:=midCellWidth hs s
  (h-1)*midEval (h-1) (s-2) + midEval h s
def midCellCheck (hs:List ℕ) (r R K B:ℕ):Prop :=
  9*(K+1)<11*10^R ∧
  (∀ s∈Icc 3 98, 2 ≤ midCellWidth hs s ∧ midCell (midCellWidth hs s+r) s R K) ∧
  (∑ s∈Icc 3 98, midCellCost hs s) ≤ B
instance midCellDec (hs:List ℕ) (r R K B:ℕ):Decidable (midCellCheck hs r R K B):=by
  unfold midCellCheck
  infer_instance
lemma m_cell_cost (hs:List ℕ) (s:ℕ) :
    midCellCost hs s=midBill (midCellWidth hs s) s:=by
  simp only [midCellCost,midBill,m_eval]
lemma m_active_sum {r x:ℕ} (hr:7 ≤ r) (hx:0 < midCost r x)
    (ht:cf ((decimal x).length-1) (decimal x).sum≤10^15) :
    (decimal x).sum≤99:=by
  have h₁:=m_cost_zero hx
  have h₂:=write_word_stats (decimal x) (fun _ h => word_digits h)
  by_contra! h
  have h₃:10^15 < cf 18 49:=by rw [cf_eval];decide +kernel
  exact ht.not_gt (h₃.trans_le ((cf_mono _ (by omega:18≤(decimal x).length-1)).trans
    (cf_mono_sum _ (by omega) (by omega))))
end
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def midWidths1:List ℕ :=
  [6997,465,145,79,53,37,30,25,22,20,19,18,17,16,16,15,
   15,14,14,14,13,13,13,13,12,12,12,12,12,12,12,
   12,12,12,11,11,11,11,11,11,11,11,11,11,11,11]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
lemma m_check_1:midCellCheck midWidths1 7 7 12222221 400000000000:=by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def midWidths2:List ℕ :=
  [12334,678,192,98,66,45,35,30,26,24,22,20,19,19,18,17,
   17,16,16,15,15,15,15,14,14,14,14,14,14,13,13,
   13,13,13,13,13,13,13,13,13,13,12,12,12,12,12]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
lemma m_check_2:midCellCheck midWidths2 7 8 38000000 4000000000000:=by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def midWidths3:List ℕ :=
  [38992,1454,338,154,96,64,47,38,33,29,26,24,23,22,21,20,
   19,19,18,18,17,17,16,16,16,16,15,15,15,15,15,
   15,14,14,13,13,13,12,12,12,12,11,11,11,11,11]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
lemma m_check_3:midCellCheck midWidths3 8 9 380000000 20000000000000:=by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def midWidths4:List ℕ :=
  [123294,3126,596,240,138,92,64,50,41,36,32,29,27,25,24,23,
   22,21,21,20,19,19,19,18,18,17,17,16,15,15,14,
   14,13,13,12,12,12,11,11,11,11,10,10,10,10,10]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
lemma m_check_4:midCellCheck midWidths4 9 10 3800000000 400000000000000:=by decide +kernel
section
open Finset
def midLayer (r:ℕ) (X:Finset ℕ) (s:ℕ) :=
  ∑ x ∈ X, if (decimal x).sum=s then midCost r x else 0
lemma m_layer {h s r:ℕ} (X:Finset ℕ) (hh:2 ≤ h) (hs:2 ≤ s)
    (hl:∀ x ∈ X, (decimal x).sum=s→0 < midCost r x→(decimal x).length ≤ h+r) :
    midLayer r X s ≤ midBill h s:=by
  let P:=fun x => (decimal x).sum=s∧0< midCost r x
  apply le_trans _ (m_cost_bound (p:=r) hh hs (X.filter P) ?_)
  · rw [midLayer,Finset.sum_filter]
    apply Finset.sum_le_sum
    intro x _
    split <;> split <;> omega
  · intro x hx
    obtain ⟨hm,he,hc⟩ := Finset.mem_filter.mp hx
    exact ⟨hl x hm he hc,he⟩
lemma m_low_summary {r:ℕ} {xs:List ℕ} (hn:xs.Nodup)
    (ht:∀ x ∈ xs, 3≤(decimal x).sum→0 < midCost r x→(decimal x).sum≤99) :
    c_two (fun _ => r) (xs.flatMap decimal) ≤
      (xs.map (fun y => (decimal y).sum)).count 1 +
      2*(xs.filter (fun y => (decimal y).sum == 2)).length +
      midLayer r xs.toFinset 99 + ∑ s∈Icc 3 98, midLayer r xs.toFinset s:=by
  have hb (x:ℕ) (hx:x∈xs.toFinset) :
      midCost r x≤(if (decimal x).sum=1 then 1 else 0) +
        (if (decimal x).sum=2 then 2 else 0) +
        (if (decimal x).sum=99 then midCost r x else 0) +
        ∑ s∈Icc 3 98, if (decimal x).sum=s then midCost r x else 0:=by
    have he:midCost r x≤(decimal x).sum:=(m_at_most r _).trans (cf_fee_digit r _)
    by_cases h:3≤(decimal x).sum∧0 < midCost r x
    · have hu:=ht x (List.mem_toFinset.mp hx) h.1 h.2
      by_cases hh:(decimal x).sum=99
      · rw [if_pos hh];omega
      have hi:(decimal x).sum∈Icc 3 98:=Finset.mem_Icc.mpr (by omega)
      rw [Finset.sum_eq_single_of_mem _ hi,if_pos rfl]
      · omega
      · intro s _ he
        exact if_neg (Ne.symm he)
    · split <;> split <;> omega
  have h₁ : ∑ x∈xs.toFinset, (if (decimal x).sum=1 then 1 else 0) =
      (xs.map (fun x => (decimal x).sum)).count 1:=by
    clear hb ht
    induction xs with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨hx,hn⟩ := List.nodup_cons.mp hn
      rw [List.toFinset_cons,Finset.sum_insert (by simpa using hx),ih hn,
        List.map_cons,List.count_cons,add_comm]
      simp only [beq_iff_eq]
  have h₂ : ∑ x∈xs.toFinset, (if (decimal x).sum=2 then 2 else 0) =
      2*(xs.filter (fun y => (decimal y).sum == 2)).length:=by
    clear hb ht h₁
    induction xs with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨hx,hn⟩ := List.nodup_cons.mp hn
      rw [List.toFinset_cons,Finset.sum_insert (by simpa using hx),ih hn,List.filter_cons]
      simp only [beq_iff_eq]
      split <;> simp
      omega
  apply le_trans ((m_all _ hn).trans (Finset.sum_le_sum hb))
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,h₁,h₂,
    Finset.sum_comm (s:=xs.toFinset) (t:=Icc 3 98)]
  exact le_rfl
section
variable {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a)
include h0 hs
lemma m_layer_cut {T r R K B:ℕ} {widths:List ℕ} (hk:H a T ≤ K)
    (hu:K≤38*10^8) (hz:J a T+1≤10^70) (hr:7 ≤ r)
    (hc:midCellCheck widths r R K B) :
    ∑ s∈Icc 3 98, midLayer r (a (J a T+1)).toFinset s ≤ B:=by
  apply le_trans _ hc.2.2
  apply Finset.sum_le_sum
  intro s h
  have ⟨hh,he⟩ := hc.2.1 s h
  obtain ⟨hl,hs'⟩ := Finset.mem_Icc.mp h
  rw [m_cell_cost]
  apply m_layer _ hh (by omega)
  intro x hx hsum hcost
  by_contra! hb
  have hlen:midCellWidth widths s+r≤(decimal x).length-1:=by omega
  have hx':=List.mem_toFinset.mp hx
  rcases m_cell_sound hl hc.1 he with ht|hg
  · have hh:=m_other_rank h0 hs (hk.trans (hu.trans (by decide))) hz hx'
      (by omega) (by omega) (by omega)
    rw [hsum] at hh
    exact ht.not_ge ((cf_mono _ hlen).trans hh)
  · have hh:=m_no_guard_small h0 hs hk hu hz x hx' (by omega) (by omega)
    rw [hsum] at hh
    exact hh (m_guard_mono hg hlen)
lemma m_two_cut {T r R K B L:ℕ} {widths:List ℕ} (hk:H a T ≤ K)
    (hu:K≤38*10^8) (hz:J a T+1≤10^70) (hr:7 ≤ r)
    (hc:midCellCheck widths r R K B) (hL:r+2≤ L)
    (hl:∀ x ∈ a (J a T+1), (decimal x).sum=99→(decimal x).length ≤ L) :
    c_two (fun _ => r) (W a (J a T+1)) ≤ K+38*10^10 + midBill (L-r) 99 + B+1:=by
  have hb:H a (J a T+1) ≤ K+1:=(H_mono h0 hs (Nat.succ_le_succ (J_le a T))).trans
    ((c_delta h0 hs T).trans (Nat.succ_le_succ hk))
  have ht:=m_second_freq h0 hs hz
  have hh:=m_layer_cut h0 hs hk hu hz hr hc
  have he:=m_layer (a (J a T+1)).toFinset (by omega:2≤ L-r) (by decide:2≤99)
    (fun x hx h _ => (hl x (List.mem_toFinset.mp hx) h).trans_eq (Nat.sub_add_cancel (by omega)).symm)
  have hmax:∀ x ∈ a (J a T+1), 3≤(decimal x).sum→0 < midCost r x →
      (decimal x).sum≤99:=by
    intro x hx h3 hpos
    by_cases h:(decimal x).sum=99
    · omega
    have hlen:=m_cost_zero hpos
    have ha:=List.count_le_length (a:=0) (l:=decimal x)
    exact m_active_sum hr hpos (m_other_rank h0 hs
      (hk.trans (hu.trans (by decide))) hz hx h3 (by omega) h)
  apply (m_low_summary (clock_nodup h0 hs _) hmax).trans
  unfold H at hb
  omega
end
end
section
open Finset
set_option maxRecDepth 4096 in
def midPrice (r:ℕ):=33*10^(r-2)
set_option maxRecDepth 4096 in
def midCoarse (L r:ℕ):=7*10^17+(L-r+1)*cfPacked (L-r) 99
set_option maxRecDepth 4096 in
def midSharp (L r N B:ℕ):=N+38*10^10 +
  ((L-r)-1)*cfPacked ((L-r)-1) 97 + cfPacked (L-r) 99 + B+1
set_option maxRecDepth 4096 in
def midPass (M L r A:ℕ):Prop :=
  7 ≤ r ∧ r+2 ≤ L∧38*10^(r-2) ≤ M∧3 ≤ midPrice r ∧
  29*10^(r-1)+8+9*39000≤9*midPrice r ∧
  midPrice r*(midPrice r+1)+2*(A+1)<(M-1)*M ∧
  20*(midCoarse L (r-2)+1) < M^3
set_option maxRecDepth 4096 in
instance m_pass_dec (M L r A:ℕ):Decidable (midPass M L r A):=by
  unfold midPass
  infer_instance
set_option maxRecDepth 4096 in
lemma m_coarse (L r:ℕ):midCoarse L r=7*10^17+(L-r+1)*cf (L-r) 99:=by
  rw [midCoarse,cf_eval]
set_option maxRecDepth 4096 in
lemma m_sharp (L r N B:ℕ):midSharp L r N B=N+38*10^10+midBill (L-r) 99 + B+1:=by
  rw [midSharp,midBill,cf_eval,cf_eval,show 99-2=97 by decide]
  omega
set_option maxRecDepth 4096 in
lemma m_late {k n:ℕ} (hk:3800000 ≤ k) (he:k-1 ≤ n) (hh:n ≤ max 3 (k/3+39000)) :
    False:=by omega
section
variable {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a)
include h0 hs
set_option maxRecDepth 4096 in
lemma m_core {T x M L r A:ℕ} (hk:3800000 ≤ H a T) (hu:H a T≤10^40)
    (hz:J a T+1≤10^70) (ht:T≤10^(max 30 (H a T/10)))
    (hm:M ≤ H a T) (hp:midPass M L r A)
    (hl:∀ y ∈ a (J a T+1), (decimal y).sum=99→(decimal y).length ≤ L)
    (hf:c_two (fun _ => r) (W a (J a T+1)) ≤ A)
    (hx:x ∈ a T) (hs':2≤(decimal x).sum) :
    (decimal x).count 0 < H a T-1:=by
  by_contra! he
  obtain ⟨hr,hL,hM,hw,ha,hb,hc⟩ := hp
  have hwide:=m_wide_supply h0 hs hk hu hz ht
  have hlim:(decimal x).sum≤20:=by
    by_contra! h
    have hh:=c_gap_exclude h0 hs hwide (by decide) hx h
    exact m_late hk he hh
  by_cases h:(decimal x).sum=2
  · have halt:=m_sum_two_alt h0 hs hz ha
    have hh:=c_two_rank h0 hs hx h (by omega) he hw halt
    have hlow:=(cf_mono 2 (Nat.sub_le_sub_right hm 1)).trans hh
    have hh':0<10^(r-2):=Nat.pow_pos (by decide)
    have h₁:=cf_two (M-1)
    rw [Nat.sub_add_cancel (by omega:1≤ M)] at h₁
    have h₂:=cf_two (midPrice r)
    clear hwide
    omega
  · have halt:=m_other_alt (a:=a) (T:=T) (by omega:3≤(decimal x).sum)
      hlim hwide hk hr (hM.trans hm)
    clear hwide
    have hh:=c_fee_rank h0 hs hx rfl (by omega) he (by omega) (by omega) halt
    have hlow:=m_deficit (by omega:10000 ≤ H a T)
      (by omega:3≤(decimal x).sum) hlim
    have hg:=m_coarse_fee h0 hs hu hz (by omega:1 ≤ r-2) (by omega) hl
    rw [m_coarse] at hc
    have hh':=hc.trans_le (Nat.pow_le_pow_left hm 3)
    omega
set_option maxRecDepth 4096 in
lemma m_low {T x M N L r R B:ℕ} {widths:List ℕ}
    (hk:3800000 ≤ H a T) (hu:H a T≤10^40)
    (hz:J a T+1≤10^70) (ht:T≤10^(max 30 (H a T/10)))
    (hx:x ∈ a T) (hs':2≤(decimal x).sum)
    (hm:M ≤ H a T) (hn:H a T ≤ N) (hN:N≤38*10^8)
    (hc:midCellCheck widths r R N B) (hg:cfGuardWitness L 99 50 N)
    (hp:midPass M L r (midSharp L r N B)) :
    (decimal x).count 0 < H a T-1:=by
  have hr:=hp.1
  have hL:=hp.2.1
  have hl:=m_ninety_nine (m_no_guard_small h0 hs hn hN hz) (by omega) hg
  apply m_core h0 hs hk hu hz ht hm hp hl _ hx hs'
  rw [m_sharp]
  exact m_two_cut h0 hs hn hN hz hr hc hL hl
set_option maxRecDepth 4096 in
lemma m_high {T x M N L r:ℕ}
    (hk:3800000 ≤ H a T) (hu:H a T≤10^40)
    (hz:J a T+1≤10^70) (ht:T≤10^(max 30 (H a T/10)))
    (hx:x ∈ a T) (hs':2≤(decimal x).sum)
    (hm:M ≤ H a T) (hn:H a T ≤ N)
    (hg:cfGuardWitness L 99 200 N)
    (hp:midPass M L r (midCoarse L r)) :
    (decimal x).count 0 < H a T-1:=by
  have hr:=hp.1
  have hL:=hp.2.1
  have hl:=m_ninety_nine (m_no_guard h0 hs hn hz) (by omega) hg
  apply m_core h0 hs hk hu hz ht hm hp hl _ hx hs'
  rw [m_coarse]
  apply le_trans _ (m_coarse_fee h0 hs hu hz (by omega) (by omega) hl)
  exact le_trans (show c_two (fun _ => r) (W a (J a T+1)) ≤
    c_two (fun _ => r) (2::W a (J a T+1)) by rw [c_two];omega)
    (m_at_most _ _)
end
end
section
open Finset
section
variable {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a)
include h0 hs
theorem m_gap {T x:ℕ} (hk:3800000 ≤ H a T) (hu:H a T≤10^40)
    (hz:J a T+1≤10^70) (ht:T≤10^(max 30 (H a T/10)))
    (hx:x ∈ a T) (hs':2≤(decimal x).sum) :
    (decimal x).count 0 < H a T-1:=by
  by_cases hb1:H a T≤12222221
  · apply m_low h0 hs (L:=22) (r:=7) hk hu hz ht hx hs' hk hb1 (by decide) m_check_1
    · apply cf_guard_packed {(9,1,9)} 7 <;> decide +kernel
    · decide +kernel
  by_cases hb2:H a T≤38000000
  · apply m_low h0 hs (L:=23) (r:=7) hk hu hz ht hx hs' (by omega:12222221 ≤ H a T) hb2 (by decide) m_check_2
    · apply cf_guard_packed {(9,1,9)} 8 <;> decide +kernel
    · decide +kernel
  by_cases hb3:H a T≤380000000
  · apply m_low h0 hs (L:=24) (r:=8) hk hu hz ht hx hs' (by omega:38000000 ≤ H a T) hb3 (by decide) m_check_3
    · apply cf_guard_packed {(9,1,9),(8,1,9),(9,1,8)} 9 <;> decide +kernel
    · decide +kernel
  by_cases hb4:H a T≤3800000000
  · apply m_low h0 hs (L:=26) (r:=9) hk hu hz ht hx hs' (by omega:380000000 ≤ H a T) hb4 (by decide) m_check_4
    · apply cf_guard_packed {(9,1,9)} 10 <;> decide +kernel
    · decide +kernel
  by_cases hb5:H a T≤2*10^10
  · apply m_high h0 hs (L:=28) (r:=10) hk hu hz ht hx hs' (by omega:3800000000 ≤ H a T) hb5
    · apply cf_guard_packed {(9,2,9)} 10 <;> decide +kernel
    · decide +kernel
  by_cases hb6:H a T≤2*10^11
  · apply m_high h0 hs (L:=29) (r:=10) hk hu hz ht hx hs' (by omega:2*10^10 ≤ H a T) hb6
    · apply cf_guard_packed {(9,2,9)} 11 <;> decide +kernel
    · decide +kernel
  by_cases hb7:H a T≤15*10^12
  · apply m_high h0 hs (L:=32) (r:=11) hk hu hz ht hx hs' (by omega:2*10^11 ≤ H a T) hb7
    · apply cf_guard_packed {(9,2,9)} 13 <;> decide +kernel
    · decide +kernel
  by_cases hb8:H a T≤2*10^16
  · apply m_high h0 hs (L:=38) (r:=13) hk hu hz ht hx hs' (by omega:15*10^12 ≤ H a T) hb8
    · apply cf_guard_packed {(9,2,9)} 16 <;> decide +kernel
    · decide +kernel
  by_cases hb9:H a T≤15*10^21
  · apply m_high h0 hs (L:=50) (r:=16) hk hu hz ht hx hs' (by omega:2*10^16 ≤ H a T) hb9
    · apply cf_guard_packed {(9,2,9)} 22 <;> decide +kernel
    · decide +kernel
  by_cases hb10:H a T≤2*10^32
  · apply m_high h0 hs (L:=77) (r:=22) hk hu hz ht hx hs' (by omega:15*10^21 ≤ H a T) hb10
    · apply cf_guard_packed {(9,2,9)} 33 <;> decide +kernel
    · decide +kernel
  apply m_high h0 hs (L:=109) (r:=32) hk hu hz ht hx hs' (by omega:2*10^32 ≤ H a T) hu
  · apply cf_guard_packed {(9,2,9)} 41 <;> decide +kernel
  · decide +kernel
end
end

/-! From 93000 to 3800000, including cross-word guards -/
section
open Finset
lemma e_guard_30:cfGuardWitness 30 9 40 3800000:=by
  apply cf_guard_packed {(1,2,1),(1,3,1),(1,4,1)} 7 <;> decide +kernel
lemma e_guard_20:cfGuardWitness 20 99 40 1800000:=by
  apply cf_guard_packed {(9,1,9),(8,1,9),(7,1,9)} 6 <;> decide +kernel
lemma e_layer {v:ℕ} (hv:v≤130000000) :
    8≤27 ∧ v+1≤2^27∧9*20<10^3 ∧
    cfPure 20+((3+1)*((v+1)*(3*27+1))+12)<3*10^18:=by
  have h:cfPure 20=2427740327471973600:=by
    rw [cfPure_eval (D:=3) (by decide)]
    decide +kernel
  omega
lemma e_wall:wallRange ((3*10^19+1)*(3*65+1)) 40 :=
  wall_from_coeff cf_40 (by decide)
lemma e_decimal {x L:ℕ} (h:(decimal x).length ≤ L):x<10^L :=
  (Nat.digits_length_le_iff (by decide:1<10) x).mp (by simpa [decimal] using h)
section
variable {a:ℕ → List ℕ} (ini:Start a) (st:Steps a)
include ini st
lemma e_clock {n:ℕ} (hn:n≤3*10^18):J a n+1≤134000:=by
  have he:10^20 ∈ a 1913:=by rw [r_20 ini st];simp
  obtain ⟨_,_,_,_,hw,_⟩ := s_prefix_stats ini st
  obtain ⟨_,_,hl⟩ := c_first_clock ini st (clock_positive_three ini st
    (hn.trans (show 3*10^18≤3*10^19 by decide))) (by omega:9*3*n<10^20) he
  have:=hl.trans hw.le
  omega
lemma e_source {T:ℕ} (hu:H a T≤1800000):J a T<3*10^18:=by
  by_contra! h
  have hm:J a (3*10^18)≤130000000 :=
    (J_mono ini st (by decide:3*10^18≤3*10^19)).trans (p_read3 ini st)
  exact lt_irrefl _ (p_layer (e:=1) ini st h hu
    (rough_below ini st (by decide:8≤65) (by decide:3*10^18≤3*10^19) (by decide))
    e_wall e_guard_20 le_rfl (e_layer hm))
lemma e_rough {T:ℕ} (hu:H a T≤3800000) :
    rough (W a (J a T))≤(3*10^19+1)*(3*65+1) :=
  rough_below ini st (by decide) (p_row3 ini st hu).le (by decide)
lemma e_missing {T K L s:ℕ} (hu:H a T≤3800000) (hk:H a T ≤ K)
    (hg:cfGuardWitness L s 40 K) :
    ∃ y, y<10^L∧(decimal y).sum=s ∧ y ∉ a (J a T):=by
  by_contra! he
  exact g_exclude ini st le_rfl hk (e_rough ini st hu) e_wall he hg
lemma e_cap {T K L x:ℕ} (hu:H a T≤3800000) (hk:H a T ≤ K)
    (hg:cfGuardWitness L 99 40 K) (hl:3≤ L)
    (hx:x∈a (J a T+1)) (hs:(decimal x).sum=99):(decimal x).length ≤ L:=by
  obtain ⟨y,hy,he,hm⟩ := e_missing ini st hu hk hg
  by_contra! h
  exact hm (shorter_present ini st hx (by omega) (by omega) y
    (hy.trans_le (Nat.pow_le_pow_right (by decide) (by omega))) (by omega))
lemma e_nine {T:ℕ} (hu:H a T≤3800000) :
    ∀ x ∈ a (J a T+1), (decimal x).sum=9→(decimal x).length≤30:=by
  obtain ⟨y,hy,he,hm⟩ := e_missing ini st hu hu e_guard_30
  intro x hx hx'
  exact c_order_cap ini st (by decide) hm he hy x hx (by simp [r_keep,hx'])
lemma e_keep20 {T:ℕ} (hu:H a T≤1800000) :
    ((a (J a T+1)).filter r_keep).length≤1623000:=by
  have hU:H a T≤3800000:=by omega
  obtain ⟨y,hy,he,hm⟩ := e_missing ini st hU hU e_guard_30
  have h:=c_keep_length ini st (le_refl 134000)
    (e_clock ini st (show J a T+1≤3*10^18 from e_source ini st hu))
    (y:=y) (by simpa using hm) he (hy.trans_le (by decide))
  exact h.trans (by decide)
lemma e_keep21 {T:ℕ} (hu:H a T≤3800000) :
    ((a (J a T+1)).filter r_keep).length≤10700000000:=by
  obtain ⟨y,hy,he,hm⟩ := e_missing ini st hu hu e_guard_30
  have hs:=c_keep_rough (t:=J a T+1) ini st (y:=y)
    (by simpa using hm) he (hy.trans_le (by decide))
  have hm':J a (J a T+1)≤130000000 :=
    (J_mono ini st (show J a T+1≤3*10^19 from p_row3 ini st hu)).trans (p_read3 ini st)
  exact ((hs.trans (rough_le (J_rest ini st _))).trans
    (rough_below ini st (by decide:8≤27) (Nat.succ_le_succ hm') (by decide))).trans
    (by decide)
end
end
section
open Finset
lemma e_stock:3*10^19*(3*65) < cf 210 21:=by
  rw [cf_eval]
  decide +kernel
lemma e_fresh:(7+1)*(3*10^19*(3*65+1))+12 < cf 1700 9:=by
  have h:=g_layer 1699 9 le_rfl
  rw [show 1699+1=1700 by decide] at h
  rw [cf_card]
  apply lt_of_lt_of_le _ h
  rw [Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel
section
variable {a:ℕ → List ℕ} (ini:Start a) (st:Steps a)
include ini st
lemma e_exclude {T x:ℕ} (hl:93000≤ H a T) (hu:H a T≤3800000)
    (hx:x∈a T) (hz:H a T-1≤(decimal x).count 0) :
    (decimal x).sum≤8:=by
  by_cases h:H a T≤200000
  · exact c_mid_exclude ini st (by omega) h (p_out2 ini st h) (p_row2 ini st h) hx hz
  have hn:J a T+1≤3*10^19:=p_row3 ini st hu
  have hf:=wide_exception ini st (by omega:9*(H a T/5)<10^7) (by decide:8≤65)
    (hn.trans (by decide)) ((p_out3 ini st hu).trans_lt (cf_pure_fifth' (by omega)))
  have hg:=(hf.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hn)) 12)).trans_lt e_fresh
  by_contra! hh
  have:=c_gap_exclude ini st hg (by decide) hx hh
  omega
lemma e_alt {T s S w r:ℕ} (hu:H a T≤3800000)
    (hs':2≤ s) (hᵤ:s≤8) (hsu:s≤ S) (hr:1≤ r) (hw:210≤ w)
    (hv:(10*S+9)*10^(r-1)≤21+9*(w-210)) :
    c_alternatives (a T) s w (fun _ => r):=by
  have hn:J a T+1≤3*10^19:=p_row3 ini st hu
  intro d e hd hd' he
  change e< r at he
  let v:=(10*s+d)*10^e
  have hl:21 ≤ v:=by
    have:=Nat.le_mul_of_pos_right (10*s+d) (Nat.pow_pos (by decide:0<10) (n:=e))
    unfold v
    omega
  have hh:v≤21+9*(w-210) :=
    (Nat.mul_le_mul (by omega:10*s+d≤10*S+9)
      (Nat.pow_le_pow_right (by decide) (by omega:e≤ r-1))).trans hv
  have ht:0 < rough (decimal s):=by interval_cases s <;> decide
  have hr':0 < rough (decimal v):=by
    unfold v
    rw [c_extend_digits (by omega) hd' e]
    exact lt_of_lt_of_le ht (rough_le (List.prefix_append _ _))
  have hc:=rough_read ini st (by decide:8≤65) (hn.trans (by decide))
  have h₁:=(c_frequency_rough hr' (a T)).trans hc
  have h₂:=(h₁.trans (Nat.mul_le_mul_right _ hn)).trans_lt e_stock
  have h₃:=c_same_fresh h₂ hl (by omega:v-21≤9*(w-210))
  rwa [Nat.sub_add_cancel hw] at h₃
end
end
def e_pay_aux (c:ℕ → ℕ → ℕ) (k L X q p r w Y:ℕ):Prop :=
  93000≤ k∧8≤ q ∧ X<2^q∧1≤ p∧1≤ r∧2+p≤30∧2+p≤ L∧210≤ w ∧
  29*10^(r-1)≤21+9*(w-210)∧89*10^(p-1)≤21+9*(k/2-210) ∧
  w*(w+1)+2*(Y+1)<(k-1)*k ∧
  2*(X*q+((30-p+1)*c (30-p) 9+(L-p+1)*c (L-p) 99)+1) <
    (k-1-k/2)*(k/2*(k/2+1))
def e_pay:=e_pay_aux cf
lemma e_pay_ok {k L X q p r w Y:ℕ}
    (h:e_pay_aux cfPacked k L X q p r w Y) :
    e_pay k L X q p r w Y:=by
  rw [e_pay,show cf=cfPacked from funext (fun l => funext (cf_eval l))]
  exact h
lemma e_pay1:e_pay 93000 19 1623000 21 4 5 32430 3700000000 :=
  e_pay_ok (by unfold e_pay_aux;decide +kernel)
lemma e_pay2:e_pay 200000 20 1623000 21 5 5 32430 9100000000 :=
  e_pay_ok (by unfold e_pay_aux;decide +kernel)
lemma e_pay3:e_pay 380000 20 1623000 21 5 6 322430 14000000000 :=
  e_pay_ok (by unfold e_pay_aux;decide +kernel)
lemma e_pay4:e_pay 1800000 21 10700000000 34 5 6 322430 1300000000000 :=
  e_pay_ok (by unfold e_pay_aux;decide +kernel)
lemma e_bill_eq:midBill=c_mbill:=by
  funext h s
  rw [midBill,c_mbill,cf_eval,cf_eval]
lemma e_bill3:1623000*21+(midBill 24 9 + midBill 14 99)≤14000000000:=by
  rw [e_bill_eq]
  decide +kernel
lemma e_bill4:10700000000*34+(midBill 24 9 + midBill 15 99)≤1300000000000:=by
  rw [e_bill_eq]
  decide +kernel
section
variable {a:ℕ → List ℕ} (ini:Start a) (st:Steps a)
include ini st
lemma e_close {T k L X q p r w Y:ℕ} (hk:k ≤ H a T) (hu:H a T≤3800000)
    (he:e_pay k L X q p r w Y)
    (hc:((a (J a T+1)).filter r_keep).length ≤ X)
    (h99:∀ x ∈ a (J a T+1), (decimal x).sum=99→(decimal x).length ≤ L)
    (hy:c_two (fun _=>r) (W a (J a T+1)) ≤ Y) :
    ∀ x ∈ a T, 2≤(decimal x).sum→(decimal x).count 0 < H a T - 1:=by
  obtain ⟨hl,hq,hX,hp,hr,hp9,hp99,hw,h₂,h₃,h₂',h₃'⟩ := he
  intro x hx hs
  by_contra! hz
  have hsum:=e_exclude ini st (hl.trans hk) hu hx hz
  have hz':k-1≤(decimal x).count 0:=by omega
  rcases eq_or_lt_of_le hs with hs'|hs'
  · have ha:=e_alt ini st hu (by decide:2≤2) (by decide) (le_rfl:2≤2) hr hw h₂
    have ht:=c_two_rank ini st hx hs'.symm (by omega) hz' (by omega) ha
    have:=c_two_deficit (by omega:2500≤ k) h₂'
    omega
  · have ha:=e_alt ini st hu hs hsum hsum hp (by omega) h₃
    have hh:=(c_mid_bill ini st hp (by omega:2≤30-p) (by omega:2≤ L-p)
      hq hX hc (by rw [Nat.sub_add_cancel (by omega:p≤30)];exact e_nine ini st hu)
      (by rw [Nat.sub_add_cancel (by omega:p≤ L)];exact h99)).2
    have ht:=c_fee_rank ini st hx rfl (by omega) hz' (by omega) (by omega) ha
    have hb:=c_mid_deficit (by omega:2500≤ k) (by omega:3≤(decimal x).sum) hsum h₃'
    omega
lemma e_upper {T:ℕ} (hk:380000 ≤ H a T) (hu:H a T≤3800000) :
    ∀ x ∈ a T, 2≤(decimal x).sum→(decimal x).count 0 < H a T - 1:=by
  have h9:=e_nine ini st hu
  by_cases h:H a T≤1800000
  · have hc:=e_keep20 ini st h
    have h99:∀ x ∈ a (J a T+1), (decimal x).sum=99→(decimal x).length≤20 :=
      fun _ hx he => e_cap ini st hu h e_guard_20 (by decide) hx he
    refine e_close ini st hk hu e_pay3 hc h99 ?_
    exact (c_mid_bill ini st (by decide:1≤6) (by decide:2≤24) (by decide:2≤14)
      (by decide:8≤21) (by decide) hc h9 h99).1.trans e_bill3
  · have hc:=e_keep21 ini st hu
    have h99:∀ x ∈ a (J a T+1), (decimal x).sum=99→(decimal x).length≤21 :=
      fun _ hx he => e_cap ini st hu hu cf_guard_21 (by decide) hx he
    refine e_close ini st (by omega) hu e_pay4 hc h99 ?_
    exact (c_mid_bill ini st (by decide:1≤6) (by decide:2≤24) (by decide:2≤15)
      (by decide:8≤34) (by decide) hc h9 h99).1.trans e_bill4
end
lemma m_read_back {w:List ℕ} (hw:w.head? ≠ some 0) (hd:∀ d∈w, d<10) :
    decimal (readNum w)=w:=by
  have he:Nat.digits 10 (readNum w)=w.reverse:=by
    apply Nat.digits_ofDigits 10 (by decide)
    · exact fun _ h => hd _ (List.mem_reverse.mp h)
    · intro hn h
      have hh:=List.getLast?_eq_some_getLast hn
      rw [List.getLast?_reverse,h] at hh
      exact hw hh
  rw [decimal,he,List.reverse_reverse]
lemma m_prefix_interval {b m x:ℕ} (hb:0< b) :
    b*10^m ≤ x ∧ x < b*10^m+10^m ↔
      ∃ v:List ℕ, decimal x=decimal b++v ∧ v.length=m:=by
  constructor
  · rintro ⟨hl,hu⟩
    let r:=x-b*10^m
    have hr:r<10^m:=by unfold r;omega
    let v:=(Nat.digitsAppend 10 m r).reverse
    have hv:v.length=m:=by
      unfold v
      rw [List.length_reverse,Nat.length_digitsAppend (by decide) m hr]
    have hh:readNum v=r:=by
      simp [readNum,v,Nat.digitsAppend,Nat.ofDigits_append_replicate_zero,Nat.ofDigits_digits]
    have he:readNum (decimal b++v)=x:=by
      rw [read_join,read_decimal,hv,hh,mul_comm (10^m)]
      exact Nat.sub_add_cancel hl
    have h0:(decimal b++v).head? ≠ some 0:=by
      rw [List.head?_append_of_ne_nil _ (digit_nonempty hb)]
      exact head_clean _
    have hd:∀ d∈decimal b++v, d<10:=by
      intro d h
      rcases List.mem_append.mp h with h|h
      · exact word_digits h
      · exact Nat.lt_of_mem_digitsAppend (by decide:1<10) m d (List.mem_reverse.mp h)
    exact ⟨v,by rw [←he,m_read_back h0 hd],hv⟩
  · rintro ⟨v,he,hl⟩
    have hh:∀ d∈v.reverse, d<10:=fun d h =>
      word_digits (x:=x) (by rw [he];exact List.mem_append_right _ (List.mem_reverse.mp h))
    have ht:readNum v<10^m:=by
      simpa only [readNum,List.length_reverse,hl] using
        Nat.ofDigits_lt_base_pow_length (by decide:1<10) hh
    have h:=congrArg readNum he
    rw [read_decimal,read_join,read_decimal,hl,mul_comm (10^m)] at h
    omega
lemma m_digit_interval {x d g m:ℕ} (hd:1 ≤ d) (hu:d<10) :
    d*10^(g+m) ≤ x ∧ x < d*10^(g+m)+10^m ↔
      ∃ v:List ℕ, decimal x=d::(List.replicate g 0++v) ∧ v.length=m:=by
  have he:decimal (d*10^g)=d :: List.replicate g 0:=by
    rw [mul_comm,decimal,Nat.digits_base_pow_mul (by decide) hd,
      Nat.digits_of_lt 10 d (by omega) hu]
    simp
  rw [pow_add,←mul_assoc,m_prefix_interval (Nat.mul_pos hd (Nat.pow_pos (by decide))),he]
  simp only [List.cons_append]
lemma m_pair_interval {x d:ℕ} (_hd:1 ≤ d) (hu:d<10) :
    (10+d)*10^18 ≤ x ∧ x<(10+d)*10^18+10^12 ↔
      ∃ v:List ℕ, decimal x=1::d::(List.replicate 6 0++v) ∧ v.length=12:=by
  have he:decimal ((10+d)*10^6)=1 :: d :: List.replicate 6 0 :=
    c_extend_digits (by decide:0<1) hu 6
  rw [show (10+d)*10^18=((10+d)*10^6)*10^12 by ring,
    m_prefix_interval (Nat.mul_pos (by omega) (Nat.pow_pos (by decide))),he]
  simp only [List.cons_append]
section
open Finset
def midCrossParams:Finset (ℕ × ℕ):=Icc 4 9 ×ˢ Icc 1 9
def midCrossSources:Finset (Σ _:ℕ × ℕ, List ℕ) :=
  midCrossParams.sigma (fun p => cfWords 10 10 (98-p.2-p.1))
lemma m_cross_card:midCrossSources.card=351329:=by
  rw [midCrossSources,Finset.card_sigma]
  have hh (p:ℕ × ℕ) :
      (cfWords 10 10 (98-p.2-p.1)).card=cfPacked 10 (98-p.2-p.1) :=
    (cf_words_card _ _ _).trans (cf_eval _ _)
  simp_rw [hh]
  unfold midCrossParams
  decide +kernel
def midCrossText (p:Σ _:ℕ × ℕ, List ℕ):List ℕ :=
  1 :: p.1.2 :: (List.replicate 6 0++(p.2++[p.1.1,0]))
def midCrossValue (p:Σ _:ℕ × ℕ, List ℕ):ℕ:=readNum (midCrossText p)
def midCrossSpec (p:Σ _:ℕ × ℕ, List ℕ):Prop :=
    (4 ≤ p.1.1 ∧ p.1.1≤9)∧(1 ≤ p.1.2 ∧ p.1.2≤9) ∧
    p.2.length=10 ∧ p.2.sum=98-p.1.2-p.1.1∧∀ d∈p.2, d<10
lemma m_cross_sources {G:Finset (Σ _:ℕ × ℕ, List ℕ)}
    (hG:G=midCrossSources):∀ p∈G, midCrossSpec p:=by
  intro p h
  rw [hG,midCrossSources,Finset.mem_sigma,midCrossParams,Finset.mem_product,
    Finset.mem_Icc,Finset.mem_Icc,cf_mem_word (by decide:1<10)] at h
  exact ⟨h.1.1,h.1.2,h.2⟩
lemma m_cross_digits {p:Σ _:ℕ × ℕ, List ℕ} (h:midCrossSpec p) :
    decimal (midCrossValue p)=midCrossText p:=by
  obtain ⟨hb,hd,_,_,hw⟩ := h
  apply m_read_back (by simp [midCrossText])
  intro d hm
  simp only [midCrossText,List.mem_cons,List.mem_append,List.mem_replicate,
    List.not_mem_nil] at hm
  rcases hm with h|h|h|h|h|h|h
  · omega
  · omega
  · omega
  · exact hw d h
  · omega
  · omega
  · contradiction
lemma m_cross_injective {G:Finset (Σ _:ℕ × ℕ, List ℕ)}
    (hG:∀ p∈G, midCrossSpec p):Set.InjOn midCrossValue ↑G:=by
  intro p hp q hq e
  have hp:=hG p hp
  have hq:=hG q hq
  have h:=congrArg decimal e
  rw [m_cross_digits hp,m_cross_digits hq] at h
  simp only [midCrossText,List.cons.injEq,List.append_cancel_left_eq,true_and] at h
  obtain ⟨hd,hw⟩ := h
  obtain ⟨hv,hb⟩ := List.append_inj hw
    (hp.2.2.1.trans hq.2.2.1.symm)
  exact Sigma.ext (Prod.ext (List.cons.inj hb).1 hd) (heq_of_eq hv)
lemma m_cross_pool :
    ∃ G:Finset ℕ, 351329 ≤ G.card ∧
      ∀ x ∈ G, 10^19 ≤ x ∧ x<2*10^19∧(decimal x).sum=99 ∧
        ∃ b d:ℕ, ∃ u v:List ℕ, 4≤ b∧1≤ d ∧ d<10 ∧
          decimal x=u++[b,0] ∧
          decimal x=1 :: d :: (List.replicate 6 0++v) ∧ v.length=12:=by
  have hsrc:∃ G:Finset (Σ _:ℕ × ℕ, List ℕ), G.card=351329∧∀ p∈G, midCrossSpec p :=
    ⟨midCrossSources,m_cross_card,m_cross_sources rfl⟩
  obtain ⟨G,hcard,hG⟩ := hsrc
  refine ⟨G.image midCrossValue,?_,?_⟩
  · rw [Finset.card_image_of_injOn (m_cross_injective hG),hcard]
  · intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨p,hp,rfl⟩ := hx
    have hp:=hG p hp
    have he:=m_cross_digits hp
    obtain ⟨hb,hd,hl,hs,_⟩ := hp
    have hv:(p.2++[p.1.1,0]).length=12:=by simp [hl]
    have hi:=(m_pair_interval hd.1 (Nat.lt_succ_of_le hd.2)).mpr
      ⟨_,he,hv⟩
    refine ⟨by omega,by omega,?_,p.1.1,p.1.2,1::p.1.2::(List.replicate 6 0++p.2),
      _,hb.1,hd.1,Nat.lt_succ_of_le hd.2,?_,he,hv⟩
    · simp [he,midCrossText,hs]
      omega
    · simp [he,midCrossText]
end
section
open Finset
def midLoopHit (x:ℕ) :=
  c_head_two (fun _ => 5) (decimal x)∧(decimal x).getLast?=some 2
instance midLoopDec (x:ℕ):Decidable (midLoopHit x):=by
  unfold midLoopHit
  infer_instance
def midLoopCost (x:ℕ) :=
  c_two (fun _ => 5) (decimal x) + if midLoopHit x then 1 else 0
lemma m_loop_iff (x:ℕ) :
    midLoopHit x ↔ (∃ d v, 0 < d ∧ decimal x=d :: (List.replicate 5 0++v)) ∧
      (decimal x).getLast?=some 2:=by
  unfold midLoopHit
  apply and_congr_left'
  cases he:decimal x with
  | nil => simp [c_head_two]
  | cons d v =>
    simp only [c_head_two,decide_eq_true_eq,List.cons.injEq]
    constructor
    · rintro ⟨hd,u,hu⟩
      exact ⟨d,u,hd,rfl,hu.symm⟩
    · rintro ⟨e,u,he,rfl,h⟩
      exact ⟨he,u,h.symm⟩
lemma m_loop_parse {x:ℕ} (hh:midLoopHit x) :
    ∃ d u, 0 < d ∧ decimal x=(d :: (List.replicate 5 0++u))++[2]:=by
  obtain ⟨⟨d,v,hd,he⟩,hl⟩ := (m_loop_iff x).mp hh
  have hv:v≠[]:=by
    intro hz
    rw [he,hz,List.append_nil] at hl
    have h:(d :: List.replicate 5 (0:ℕ)).getLast?=some 0:=rfl
    rw [h] at hl
    contradiction
  have hh':=List.getLast?_eq_some_getLast hv
  rw [he,← List.singleton_append,List.getLast?_append,List.getLast?_append,
    hh'] at hl
  have hs:v.getLast?=some 2:=hh'.trans hl
  obtain ⟨u,hu⟩ := List.getLast?_eq_some_iff.mp hs
  exact ⟨d,u,hd,by rw [he,hu,List.cons_append,List.append_assoc]⟩
lemma m_inner_sum {s:ℕ} (X:Finset ℕ) (hs:2 ≤ s)
    (hx:∀ x∈X, (decimal x).length≤19∧(decimal x).sum=s) :
    ∑ x∈X, c_two (fun _ => 5) (decimal x)≤13*cf 13 (s-2):=by
  apply (Finset.sum_le_sum (fun x h =>
    m_cost_inner (h:=14) (p:=5) (hx x h).1 (hx x h).2)).trans
  rw [Finset.sum_card_fiberwise_eq_card_filter _ _ Prod.fst]
  exact (Finset.card_filter_le _ _).trans (m_inner_bound _ (by decide) hs)
lemma m_loop_short {x:ℕ} (hl:x<10^19) (hs:(decimal x).sum=99)
    (hh:midLoopHit x) :
    x∈(cfValues 10 13 97).image (fun y => 2+10*midExpand 5 y):=by
  obtain ⟨d,u,hd,he⟩ := m_loop_parse hh
  have hw:=decimal_len hl
  rw [he,List.length_append,List.length_cons,List.length_append,List.length_replicate,
    List.length_singleton] at hw
  rw [he,List.sum_append] at hs
  let w:=d::(List.replicate 5 0++u)
  have he':=read_prefix he
  have hl':(decimal (readNum w)).length≤13+5:=by
    unfold w
    rw [he',List.length_cons,List.length_append,List.length_replicate]
    omega
  have hs':(decimal (readNum w)).sum=97:=by
    unfold w
    rw [he']
    change _+2=99 at hs
    omega
  have hhead:c_head_two (fun _ => 5) (decimal (readNum w)):=by
    unfold w
    rw [he',c_head_two,decide_eq_true_eq]
    exact ⟨hd,List.prefix_append _ _⟩
  obtain ⟨y,hy,hy'⟩ := Finset.mem_image.mp (m_compress hl' hs' hhead)
  have hr:=congrArg readNum he
  rw [read_decimal,read_one_more] at hr
  exact Finset.mem_image.mpr ⟨y,hy,by rw [hy'];exact hr.symm⟩
lemma m_loop_19 (X:Finset ℕ) (hx:∀ x∈X, x<10^19∧(decimal x).sum=99) :
    ∑ x∈X, midLoopCost x≤3043411280:=by
  have h₁:=m_inner_sum X (by decide:2≤99)
    (fun x h => ⟨decimal_len (hx x h).1,(hx x h).2⟩)
  rw [show (99:ℕ)-2=97 by decide] at h₁
  have h₂:(X.filter midLoopHit).card ≤ cf 13 97:=by
    apply le_trans _ (Finset.card_image_le (f:=fun y => 2+10*midExpand 5 y)
      (s:=cfValues 10 13 97))
    apply Finset.card_le_card
    intro x h
    obtain ⟨hm,hh⟩ := Finset.mem_filter.mp h
    exact m_loop_short (hx x hm).1 (hx x hm).2 hh
  unfold midLoopCost
  rw [Finset.sum_add_distrib,Finset.sum_boole]
  have hh:13*cf 13 97 + cf 13 97≤3043411280:=by
    rw [cf_eval]
    decide +kernel
  exact (Nat.add_le_add h₁ h₂).trans hh
end
section
open Finset
lemma m_loop_leading {x:ℕ} (hl:10^19 ≤ x) (hu:x<2*10^19) :
    ∃ w:List ℕ, decimal x=1::w ∧ w.length=19 ∧ x=10^19+readNum w:=by
  have h₁:=decimal_len (show x<10^20 by omega)
  have h₂:¬ (decimal x).length≤19:=fun h => hl.not_gt
    ((Nat.digits_length_le_iff (by decide:1<10) x).mp (by simpa [decimal] using h))
  have hh:=head_clean x
  cases hw:decimal x with
  | nil => simp [hw] at h₂
  | cons d w =>
    rw [hw,List.length_cons] at h₁ h₂
    rw [hw,List.head?_cons,ne_eq,Option.some.injEq] at hh
    have hl':w.length=19:=by omega
    have h:=congrArg readNum hw
    rw [read_decimal,←List.singleton_append,read_join,hl'] at h
    have he:readNum [d]=d:=by simp [readNum]
    rw [he] at h
    refine ⟨w,by rw [show d=1 by omega],hl',?_⟩
    omega
lemma m_loop_stripped {x:ℕ} (hl:10^19 ≤ x) (hu:x<2*10^19)
    (hs:(decimal x).sum=99) :
    (decimal (x-10^19)).length≤19∧(decimal (x-10^19)).sum=98 ∧
    c_two (fun _ => 5) (decimal x)=c_two (fun _ => 5) (decimal (x-10^19)):=by
  obtain ⟨w,he,hw,hx⟩ := m_loop_leading hl hu
  have hs':w.sum=98:=by rw [he,List.sum_cons] at hs;omega
  have hd:∀ d ∈ w.reverse, d<10:=fun d h => word_digits (x:=x)
    (by rw [he];exact List.mem_cons_of_mem _ (List.mem_reverse.mp h))
  have hl':w.reverse.length=19:=by rw [List.length_reverse,hw]
  have h:=(Nat.setInvOn_digitsAppend_ofDigits (by decide:1<10) 19).1
    (show w.reverse∈{v:List ℕ | v.length=19∧∀ d∈v, d<10} from ⟨hl',hd⟩)
  change Nat.digitsAppend 10 19 (readNum w)=_ at h
  rw [show readNum w=x-10^19 by omega] at h
  have hr:=congrArg List.reverse h
  rw [Nat.digitsAppend,List.reverse_append,List.reverse_replicate,List.reverse_reverse] at hr
  have hv:∃ t:ℕ, w=List.replicate t 0++decimal (x-10^19) := ⟨_,hr.symm⟩
  obtain ⟨t,ht⟩ := hv
  have hk (n:ℕ) (v:List ℕ):c_two (fun _ => 5) (List.replicate n 0++v) =
      c_two (fun _ => 5) v:=by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,c_two,ih]
  rw [ht,List.length_append] at hw
  rw [ht,List.sum_append] at hs'
  simp [List.sum_replicate] at hs'
  exact ⟨by omega,hs',by rw [he,c_two,ht,hk];simp⟩
lemma m_loop_long {x:ℕ} (hl:10^19 ≤ x) (hu:x<2*10^19) (hs:(decimal x).sum=99)
    (hh:midLoopHit x) :
    x∈(cfValues 10 13 96).image (fun y => 2+10*(10^18+y)):=by
  obtain ⟨w,he,hw,hx⟩ := m_loop_leading hl hu
  obtain ⟨d,u,_,hd⟩ := m_loop_parse hh
  rw [he,List.cons_append,List.cons.injEq] at hd
  rw [hd.2,List.length_append,List.length_append,List.length_singleton,List.length_replicate] at hw
  have hl':u.length=13:=by omega
  rw [he,hd.2,List.sum_cons,List.sum_append,List.sum_append] at hs
  simp at hs
  have hs':u.sum=96:=by omega
  have hv:∀ d∈u.reverse, d<10:=fun d h => word_digits (x:=x)
    (by rw [he,hd.2];simp [List.mem_reverse.mp h])
  have hy:readNum u ∈ cfValues 10 13 96:=by
    apply cf_mem_values.mpr
    have ht:u.reverse.length=13:=by rw [List.length_reverse,hl']
    refine ⟨by simpa only [readNum,ht] using Nat.ofDigits_lt_base_pow_length (by decide:1<10) hv,?_⟩
    rw [readNum,Nat.sum_digits_ofDigits_eq_sum (by decide:1<10)
      (l:=13) (L:=u.reverse) ⟨ht,hv⟩,List.sum_reverse,hs']
  rw [hd.2,read_one_more,read_join,read_zero] at hx
  exact Finset.mem_image.mpr ⟨readNum u,hy,by omega⟩
lemma m_loop_upper_half (X:Finset ℕ)
    (hx:∀ x∈X, 10^19 ≤ x ∧ x<2*10^19∧(decimal x).sum=99) :
    ∑ x∈X, midLoopCost x≤4721378480:=by
  let f:=fun x:ℕ => x-10^19
  have hinj:Set.InjOn f ↑X:=by
    intro x hx' y hy' he
    have h:=(hx x hx').1
    have h':=(hx y hy').1
    unfold f at he
    omega
  have hd (x:ℕ) (h:x∈X):=m_loop_stripped (hx x h).1 (hx x h).2.1 (hx x h).2.2
  have h₁ : ∑ x∈X, c_two (fun _ => 5) (decimal x)≤13*cf 13 (98-2):=by
    have hg:∀ y ∈ X.image f, (decimal y).length≤19∧(decimal y).sum=98:=by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact ⟨(hd x hx).1,(hd x hx).2.1⟩
    have hb:=m_inner_sum _ (by decide) hg
    rw [Finset.sum_image hinj] at hb
    exact le_trans (Finset.sum_le_sum (fun x h => (hd x h).2.2.le)) hb
  rw [show (98:ℕ)-2=96 by decide] at h₁
  have h₂:(X.filter midLoopHit).card ≤ cf 13 96:=by
    apply le_trans _ (Finset.card_image_le (f:=fun y => 2+10*(10^18+y))
      (s:=cfValues 10 13 96))
    apply Finset.card_le_card
    intro x h
    obtain ⟨hm,hh⟩ := Finset.mem_filter.mp h
    exact m_loop_long (hx x hm).1 (hx x hm).2.1 (hx x hm).2.2 hh
  unfold midLoopCost
  rw [Finset.sum_add_distrib,Finset.sum_boole]
  have hh:13*cf 13 96 + cf 13 96≤4721378480:=by
    rw [cf_eval]
    decide +kernel
  exact (Nat.add_le_add h₁ h₂).trans hh
lemma m_loop_20 (X:Finset ℕ) (hx:∀ x∈X, x<2*10^19∧(decimal x).sum=99) :
    ∑ x∈X, midLoopCost x≤7764789760:=by
  rw [←Finset.sum_filter_add_sum_filter_not X (fun x => x<10^19) midLoopCost]
  apply Nat.add_le_add (m_loop_19 _ ?_) (m_loop_upper_half _ ?_)
  · intro x h
    obtain ⟨hx',hl⟩ := Finset.mem_filter.mp h
    exact ⟨hl,(hx x hx').2⟩
  · intro x h
    obtain ⟨hx',hl⟩ := Finset.mem_filter.mp h
    exact ⟨le_of_not_gt hl,hx x hx'⟩
end
def c_pending (x:ℕ):=if (decimal x).sum=99 then (if midLoopHit x then 1 else 0) else 1
def c_loop_pay (x:ℕ):=if (decimal x).sum=99 then midLoopCost x else midCost 5 x+1
def c_loop_end (xs:List ℕ):=xs.getLast?.elim 0 c_pending
def c_gates (xs:List ℕ) :=
  ((Finset.range 10) ×ˢ (Finset.range 21)).filter
    (fun p => xs.any (fun x => decide ((decimal x).sum=99 ∧ p.1*10^(5+p.2)≤ x)))
lemma c_gate_mem {d m:ℕ} {xs:List ℕ} :
    (d,m) ∈ c_gates xs ↔ d<10 ∧ m<21∧∃ x ∈ xs, (decimal x).sum=99 ∧ d*10^(5+m)≤ x:=by
  simp only [c_gates,Finset.mem_filter,Finset.mem_product,Finset.mem_range,List.any_eq_true,
    decide_eq_true_eq,and_assoc]
lemma c_gate_mono (xs:List ℕ) (y:ℕ):c_gates xs ⊆ c_gates (xs++[y]):=by
  rintro ⟨d,m⟩ h
  obtain ⟨hd,hm,x,hx,he,hl⟩ := c_gate_mem.mp h
  exact c_gate_mem.mpr ⟨hd,hm,x,List.mem_append_left _ hx,he,hl⟩
lemma c_loop_append {xs:List ℕ} {x:ℕ}:c_loop_end (xs++[x])=c_pending x:=by
  simp [c_loop_end]
lemma c_gate_max (xs:List ℕ):(c_gates xs).card≤210 :=
  (Finset.card_filter_le _ _).trans (by simp)
lemma c_loop_cut (u v:List ℕ) (hv:v.head? ≠ some 0) :
    c_two (fun _ => 5) (u++v) =
      c_two (fun _ => 5) u + c_two (fun _ => 5) v +
      if u.getLast?=some 2 ∧ c_head_two (fun _ => 5) v then 1 else 0:=by
  induction u with
  | nil => simp [c_two]
  | cons d u ih =>
    by_cases he:u=[]
    · subst u
      simp [c_two,show c_head_two (fun _ => 5) []=false by rfl]
    rw [List.cons_append,c_two,c_two,m_head 5 he hv,List.getLast?_cons_of_ne_nil he]
    omega
section
variable {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a)
include h0 hs
lemma c_99_before {n x:ℕ} (ha:a (n+1)=a n++[x]) (hx:(decimal x).sum=99) :
    ∀ z∈a (n+1), (decimal z).sum=99 → z≤ x:=by
  intro z hz he
  rw [ha,List.mem_append,List.mem_singleton] at hz
  rcases hz with hz|rfl
  · have ht:=write_word_stats (decimal z) (fun _ hd => word_digits hd)
    have hn:=clock_nodup h0 hs (n+1)
    rw [ha,List.nodup_append] at hn
    by_contra! h
    have hh:=c_earlier h0 hs hz (by omega) x (c_sum_positive hx (by decide)) h (hx.trans he.symm)
    exact hn.2.2 x hh x (by simp) rfl
  · exact le_rfl
end
lemma c_gate_cross {xs:List ℕ} {x y:ℕ}
    (hm:x ∈ xs) (hx:(decimal x).sum=99) (hy:(decimal y).sum=99)
    (hb:y<2*10^19) (hxy:∀ z∈xs, (decimal z).sum=99 → z < y)
    (hmax:∀ z∈xs, (decimal z).sum=99 → z ≤ x)
    (h₂:(decimal x).getLast?=some 2) (hc:¬midLoopHit x)
    (hh:c_head_two (fun _ => 5) (decimal y)) :
    (c_gates xs).card<(c_gates (xs++[y])).card:=by
  cases hw:decimal y with
  | nil => simp [hw,c_head_two] at hh
  | cons d w =>
    rw [hw,c_head_two,decide_eq_true_eq] at hh
    obtain ⟨hd,u,hu⟩ := hh
    rw [←hu] at hw
    have hd':d<10:=word_digits (x:=y) (by rw [hw];simp)
    have hl:=decimal_len (show y<10^20 by omega)
    rw [hw,List.length_cons,List.length_append] at hl
    have hv:=(m_digit_interval (x:=y) (g:=5) (m:=u.length) hd hd').mpr ⟨u,hw,rfl⟩
    apply Finset.card_lt_card
    refine ⟨c_gate_mono _ _,?_⟩
    intro hbad
    have he:=hbad ((c_gate_mem (xs:=xs++[y]) (d:=d) (m:=u.length)).mpr
      ⟨hd',by omega,y,by simp,hy,hv.1⟩)
    obtain ⟨_,_,z,hz,hs,hl'⟩ := c_gate_mem.mp he
    have h₁:=hl'.trans (hmax z hz hs)
    have h₃:=(hxy x hm hx).trans hv.2
    obtain ⟨v,he',_⟩ := (m_digit_interval (x:=x) (g:=5) (m:=u.length) hd hd').mp ⟨h₁,h₃⟩
    exact hc ((m_loop_iff x).mpr ⟨⟨d,v,hd,he'⟩,h₂⟩)
section
variable {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a)
include h0 hs
lemma c_gate_step {n y:ℕ} (ha:a (n+1)=a n++[y]) (hy:(decimal y).sum=99)
    (hb:y<2*10^19) (h₂:(W a n).getLast?=some 2)
    (hh:c_head_two (fun _ => 5) (decimal y)) :
    (c_gates (a n)).card+1 ≤ c_loop_end (a n)+(c_gates (a (n+1))).card:=by
  have hmono:=Finset.card_le_card (c_gate_mono (a n) y)
  rw [←ha] at hmono
  by_cases he:0 < c_loop_end (a n)
  · omega
  cases n with
  | zero => simp [W,h0 0 (by decide),firstTerms] at h₂
  | succ n =>
    obtain ⟨x,hx⟩ := first_follows h0 hs n
    rw [hx,c_loop_append,c_pending] at he
    have hsx:(decimal x).sum=99:=by
      by_contra h
      simp [h] at he
    have hnx:¬midLoopHit x:=by
      intro h
      simp [hsx,h] at he
    have hu:(decimal x).getLast?=some 2:=by
      have hp:=digit_nonempty (c_sum_positive hsx (by decide))
      rw [W,hx,List.flatMap_append,List.flatMap_singleton,List.getLast?_append,
        List.getLast?_eq_some_getLast hp] at h₂
      rw [List.getLast?_eq_some_getLast hp]
      exact h₂
    have hxy:∀ z∈a (n+1), (decimal z).sum=99 → z< y:=by
      intro z hz hd
      have hn:=clock_nodup h0 hs (n+1+1)
      rw [ha,List.nodup_append] at hn
      have ht:=c_99_before h0 hs ha hy z (by rw [ha]; exact List.mem_append_left _ hz) hd
      exact lt_of_le_of_ne ht (hn.2.2 z hz y (by simp))
    have hlt:=c_gate_cross (by rw [hx];simp:x∈a (n+1)) hsx hy hb hxy
      (c_99_before h0 hs hx hsx) hu hnx hh
    rw [←ha] at hlt
    omega
end
section
variable {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a)
include h0 hs
lemma c_loop_rule {n:ℕ} (h99:∀ x∈a n, (decimal x).sum=99 → x<2*10^19) :
    c_two (fun _ => 5) (W a n) + c_loop_end (a n) ≤
      ((a n).map c_loop_pay).sum+(c_gates (a n)).card:=by
  induction n with
  | zero => simp [W,h0 0 (by decide),firstTerms,c_two,c_loop_end]
  | succ n ih =>
    obtain ⟨y,ha⟩ := first_follows h0 hs n
    have ih':=ih (fun x hx => h99 x (by rw [ha];exact List.mem_append_left _ hx))
    have hmono:=Finset.card_le_card (c_gate_mono (a n) y)
    rw [←ha] at hmono
    have hw:W a (n+1)=W a n++decimal y:=by
      rw [W,W,ha,List.flatMap_append,List.flatMap_singleton]
    have he:c_loop_end (a (n+1))=c_pending y:=by rw [ha,c_loop_append]
    have hp:((a (n+1)).map c_loop_pay).sum=((a n).map c_loop_pay).sum + c_loop_pay y:=by
      rw [ha,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]
    rw [hw,he,hp,c_pending,c_loop_pay]
    by_cases hy:(decimal y).sum=99
    · rw [if_pos hy,if_pos hy,midLoopCost,c_loop_cut _ _ (head_clean _)]
      by_cases hh:(W a n).getLast?=some 2 ∧ c_head_two (fun _ => 5) (decimal y)
      · have ht:=c_gate_step h0 hs ha hy (h99 y (by rw [ha];simp) hy) hh.1 hh.2
        rw [if_pos hh]
        omega
      · rw [if_neg hh]
        omega
    · rw [if_neg hy,if_neg hy,midCost]
      have hh:=m_cut 5 (W a n) (decimal y) (head_clean _)
      omega
lemma c_loop_sum {N:ℕ} (h99:∀ x∈a N, (decimal x).sum=99 → x<2*10^19) :
    c_two (fun _ => 5) (W a N)≤((a N).map c_loop_pay).sum+210 :=
  (Nat.le_add_right _ _).trans ((c_loop_rule h0 hs h99).trans
      (Nat.add_le_add_left (c_gate_max _) _))
end
lemma c_loop_other {xs:List ℕ} (h:∀ x∈xs, (decimal x).sum≠99) :
    (xs.map c_loop_pay).sum=(xs.map (midCost 5)).sum + xs.length:=by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hh:=ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.length_cons,
      c_loop_pay,if_neg (h x (by simp)),hh]
    omega
lemma c_loop_class {xs:List ℕ} {s L:ℕ} (hn:xs.Nodup)
    (hw:∀ x∈xs, (decimal x).sum=s→(decimal x).length ≤ L) :
    (c_class xs s).length ≤ cf L s:=by
  have hn':(c_class xs s).Nodup:=hn.filter _
  rw [←List.toFinset_card_of_nodup hn',cf_card]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hm,hs⟩ := List.mem_filter.mp (List.mem_toFinset.mp hx)
  have he:=beq_iff_eq.mp hs
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    ((Nat.digits_length_le_iff (by decide:1<10) x).mp
      (by simpa [decimal] using hw x hm he)),he⟩
lemma c_loop_last {xs:List ℕ} {L:ℕ} (hn:xs.Nodup)
    (h99:∀ x∈xs, (decimal x).sum=99 → x < L) :
    ((c_class xs 99).map c_loop_pay).sum = ∑ x∈(c_class xs 99).toFinset, midLoopCost x ∧
    ∀ x∈(c_class xs 99).toFinset, x< L∧(decimal x).sum=99:=by
  have hn':(c_class xs 99).Nodup:=hn.filter _
  have hh:∀ x∈(c_class xs 99).toFinset, x< L∧(decimal x).sum=99:=by
    intro x hx
    obtain ⟨hm,hs⟩ := List.mem_filter.mp (List.mem_toFinset.mp hx)
    have he:=beq_iff_eq.mp hs
    exact ⟨h99 x hm he,he⟩
  refine ⟨?_,hh⟩
  rw [c_fsum hn']
  apply Finset.sum_congr rfl
  intro x hx
  rw [c_loop_pay,if_pos (hh x hx).2]
lemma c_loop_nine {xs:List ℕ} (hn:xs.Nodup)
    (h9:∀ x∈xs, (decimal x).sum=9→(decimal x).length≤30) :
    ((c_class xs 9).map c_loop_pay).sum≤250437940:=by
  rw [c_loop_other]
  · apply (Nat.add_le_add
      (c_one_bill (by decide:2≤9) (by decide:2≤25) (r:=5) hn h9).1
      (c_loop_class hn h9)).trans
    have he:cf=cfPacked:=funext (fun l => funext (cf_eval l))
    rw [midBill,he]
    decide +kernel
  · intro x hx
    have he:=beq_iff_eq.mp (List.mem_filter.mp hx).2
    omega
section
variable {a:ℕ → List ℕ}
    (h0:Start a)
    (hs:Steps a)
include h0 hs
lemma c_loop_base (N:ℕ) (hc:((a N).filter r_keep).length≤1623000)
    (h9:∀ x∈a N, (decimal x).sum=9→(decimal x).length≤30)
    (h99:∀ x∈a N, (decimal x).sum=99 → x<2*10^19) :
    c_two (fun _ => 5) (W a N)≤286144150+((c_class (a N) 99).map c_loop_pay).sum:=by
  have hn:=clock_nodup h0 hs N
  have hkeep:(((a N).filter r_keep).map c_loop_pay).sum≤1623000*22:=by
    rw [c_loop_other,c_fsum (hn.filter _)]
    · exact Nat.add_le_add
        ((m_fee_list 5 (hn.filter _)).trans (c_other_fee h0 hs (by decide)
          (by decide:8≤21) (by decide:1623000<2^21) hc)) hc
    · intro x hx
      have h:=(List.mem_filter.mp hx).2
      simp [r_keep] at h
      tauto
  apply (c_loop_sum h0 hs h99).trans
  rw [c_split_bill]
  have hh:=c_loop_nine hn h9
  omega
lemma c_loop_19 (N:ℕ) (hc:((a N).filter r_keep).length≤1623000)
    (h9:∀ x∈a N, (decimal x).sum=9→(decimal x).length≤30)
    (h99:∀ x∈a N, (decimal x).sum=99 → x<10^19) :
    c_two (fun _ => 5) (W a N)≤3700000000:=by
  have h:=c_loop_base h0 hs N hc h9 (fun x hx he => (h99 x hx he).trans_le (by decide))
  obtain ⟨he,hx⟩ := c_loop_last (clock_nodup h0 hs N) h99
  rw [he] at h
  exact h.trans ((Nat.add_le_add_left (m_loop_19 _ hx) _).trans (by decide))
lemma c_loop_20 (N:ℕ) (hc:((a N).filter r_keep).length≤1623000)
    (h9:∀ x∈a N, (decimal x).sum=9→(decimal x).length≤30)
    (h99:∀ x∈a N, (decimal x).sum=99 → x<2*10^19) :
    c_two (fun _ => 5) (W a N)≤9100000000:=by
  have h:=c_loop_base h0 hs N hc h9 h99
  obtain ⟨he,hx⟩ := c_loop_last (clock_nodup h0 hs N) h99
  rw [he] at h
  exact h.trans ((Nat.add_le_add_left (m_loop_20 _ hx) _).trans (by decide))
end
section
open Finset
lemma e_count {α:Type} (A:Finset α) (U:Finset ℕ) (R:α → ℕ → Prop)
    (h:∀ x ∈ A, ∃ i ∈ U, R x i)
    (inj:∀ x y i, R x i → R y i → x=y):A.card ≤ U.card:=by
  classical
  let f:=fun x => if p:x∈A then (h x p).choose else 0
  have hf (x) (hx:x ∈ A):f x ∈ U ∧ R x (f x):=by
    simp only [f,dif_pos hx]
    exact (h x hx).choose_spec
  apply Finset.card_le_card_of_injOn f (fun x hx => (hf x hx).1)
  intro x hx y hy he
  exact inj x y _ (he ▸ (hf x hx).2) (hf y hy).2
def edgeInside (a:ℕ → List ℕ) (r:ℕ):Prop :=
  ∃ x i n, x<10^19 ∧ r=H a n ∧ gateCharge a x i n
noncomputable instance edgeInsideDec (a:ℕ → List ℕ):DecidablePred (edgeInside a) :=
  fun _ => Classical.propDecidable _
def edgeOutside (a:ℕ → List ℕ) (x r:ℕ):Prop :=
  ∃ j y n:ℕ, a (j+1)=a j++[x] ∧ a (j+2)=a (j+1)++[y] ∧
    10^19 ≤ y ∧ r=H a n ∧ gateCharge a y 19 n
section
variable {a:ℕ → List ℕ} (ini:Start a) (st:Steps a)
include ini st
lemma e_old {j x:ℕ} (h:a (j+1)=a j++[x]):x ∉ a j:=by
  have hn:=clock_nodup ini st (j+1)
  rw [h,List.nodup_append] at hn
  exact fun he => hn.2.2 x he x (by simp) rfl
lemma e_prior {z x y:ℕ} (hx:x ∈ a (z+1)) (hs:(decimal x).sum=99)
    (hy:y< x) (he:(decimal y).sum=99):y∈a z:=by
  obtain ⟨j,hj,h⟩ := clock_at ini st hx
  have hn:11 ≤ j:=by
    by_contra! hh
    have hx':=(prior (first_follows ini st) (by omega:j+1≤19)).subset
      (show x∈a (j+1) by rw [h]; simp)
    rw [initial_nineteen ini st] at hx'
    have hh':∀ x∈[1,2,3,4,5,6,7,8,9,109,18,10,17,19,89,100,27,26,36], (decimal x).sum≠99:=by decide +kernel
    exact hh' x hx' hs
  obtain ⟨_,v,_,hg,hv⟩ := st j hn
  have hvx:=List.singleton_inj.mp (List.append_cancel_left (hv.symm.trans h))
  subst v
  exact (prior (first_follows ini st) (show j≤ z by omega)).subset
    (hg.1.2.2.2 y (c_sum_positive he (by decide)) hy (he.trans hs.symm))
lemma e_disjoint {x r:ℕ} (ho:edgeOutside a x r):¬ edgeInside a r:=by
  obtain ⟨j,y,n,_,_,hl,rfl,hy⟩ := ho
  rintro ⟨z,i,m,hz,he,hg⟩
  have:=congrArg Prod.fst (gate_identical ini st hy hg he)
  change y=z at this
  omega
lemma e_unique (x y r:ℕ) (ho:edgeOutside a x r) (ho':edgeOutside a y r) :
    x=y:=by
  obtain ⟨j,u,n,hx,hu,_,rfl,hc⟩ := ho
  obtain ⟨k,v,m,hy,hv,_,he,hg⟩ := ho'
  have huv:u=v:=congrArg Prod.fst (gate_identical ini st hc hg he)
  subst v
  have hjk:j=k:=by
    rcases lt_trichotomy j k with h|h|h
    · exact False.elim (e_old ini st hv ((prior (first_follows ini st)
        (show j+2≤ k+1 by omega)).subset (by rw [hu];simp)))
    · exact h
    · exact False.elim (e_old ini st hu ((prior (first_follows ini st)
        (show k+2≤ j+1 by omega)).subset (by rw [hv];simp)))
  subst k
  exact List.singleton_inj.mp (List.append_cancel_left (hx.symm.trans hy))
lemma e_mark {T j x y b d:ℕ} {u v:List ℕ}
    (hk:H a T≤380000) (hj:j+2 ≤ J a T)
    (hx:a (j+1)=a j++[x]) (hy:a (j+2)=a (j+1)++[y])
    (hb:4≤ b) (hd:1≤ d) (hu:decimal x=u++[b,0])
    (hv:decimal y=1::d::(List.replicate 6 0++v)) (hl:v.length=12)
    (hly:10^19 ≤ y) :
    ∃ r∈(range (H a T)).filter (fun r => ¬edgeInside a r), edgeOutside a x r:=by
  let L:=(W a j++u)++b :: List.replicate 1 0
  have hh:W a (j+1)=L:=by
    rw [show W a (j+1)=W a j++decimal x from source_step hx,hu]
    unfold L
    rw [List.append_assoc];rfl
  have hw:W a (j+2)=L++1::d::(List.replicate 6 0++v):=by
    rw [show W a (j+2)=W a (j+1)++decimal y from source_step hy,hh,hv]
  have hL:=W_mono ini st (by omega:j+1 ≤ J a T)
  rw [hh] at hL
  obtain ⟨s,hs⟩ := (W_mono ini st hj).trans (J_read ini st T)
  have he:D a T=L++1::d::(List.replicate 6 0++(v++s)):=by
    rw [←hs,hw,List.append_assoc]
    simp
  obtain ⟨n,hn,hen,hmark⟩ := gate_index ini st hk (e_rough ini st (by omega))
    e_wall (by omega:1≤ b) (by decide:1≤1) hd (by omega)
    (by omega:9*(380000+1)<(10+d)*10^6) hL he
  have ho:edgeOutside a x (H a n):=by
    refine ⟨j,y,n,hx,hy,hly,rfl,hmark,j+1,hy,?_,?_⟩
    · rw [hen,hh]
    · rw [hen,hw]
      simp [hl,L]
      <;> omega
  exact ⟨_,Finset.mem_filter.mpr ⟨mem_range.mpr
    (hmark.trans_le (H_mono ini st hn)),e_disjoint ini st ho⟩,ho⟩
end
end
section
open Finset
section
variable {a:ℕ → List ℕ} (ini:Start a) (st:Steps a)
include ini st
lemma e_interior {T:ℕ} (hk:H a T≤380000)
    (h9:∀ x, x<10^19→(decimal x).sum=9 → x ∈ a (J a T))
    (P:Finset (ℕ × ℕ × ℕ)) (hp:∀ p ∈ P, cfGate 40 380000 6 p)
    (hc:43000 ≤ ∑ p∈P, cfGateCount 19 9 6 p) :
    43000≤((range (H a T)).filter (edgeInside a)).card:=by
  have ok (p) (h:p∈P):cfGuardOK p:=by
    obtain ⟨a,b,_,d,e,_⟩ := hp p h
    exact ⟨a,b,d,e⟩
  let U:=cfGuards 19 {9} P (fun _ => 6)
  have hU:43000 ≤ U.card:=by
    unfold U
    rw [cf_guards_card _ _ _ ok,Finset.sum_singleton]
    simpa only [cfGateCount,cfGuardTerm,cf_eval] using hc
  apply hU.trans
  apply e_count U _ (fun p r => ∃ n, r=H a n ∧ gateCharge a p.1 p.2 n)
  · rintro ⟨x,i⟩ he
    obtain ⟨hl,hs,p,hm,u,v,ht,hi⟩ := cf_guards_mem ok he
    obtain ⟨ha,_,hg,hd,_,hw,hr⟩ := hp p hm
    have hx:=h9 x hl (mem_singleton.mp hs)
    have hn:x ∉ a 0:=by rw [ini 0 (by decide), firstTerms]; simp
    obtain ⟨n,_,hlt,hg'⟩ := mark_occurrence ini st le_rfl hk (e_rough ini st (by omega))
      e_wall (D_read ini st 0) hx hn ha hg hd hw hr ht hi
    exact ⟨_,mem_filter.mpr ⟨mem_range.mpr hlt,x,i,n,hl,rfl,hg'⟩,n,rfl,hg'⟩
  · rintro ⟨x,i⟩ ⟨y,j⟩ r ⟨n,rfl,hg⟩ ⟨m,he,hg'⟩
    exact gate_identical ini st hg hg' he
lemma e_low_count {T y:ℕ} (hk:H a T≤380000) (hy:y∈a (J a T+1))
    (hs:(decimal y).sum=99) (h:2*10^19 ≤ y) :
    43000≤((range (H a T)).filter (edgeInside a)).card:=by
  have h9:∀ x, x<10^19→(decimal x).sum=9 → x ∈ a (J a T):=by
    intro x hx he
    by_contra hn
    have:=e_decimal (c_order_cap ini st (by decide) hn he hx y hy
      (by simp [r_keep,hs]))
    omega
  exact e_interior ini st hk h9
    {(1,2,1),(1,3,1),(2,2,1),(1,2,2),(2,3,1),(1,3,2)}
    (by decide +kernel) (by decide +kernel)
end
end
section
open Finset
def edgeTail (G:Finset ℕ) (x:ℕ):Prop :=
  ¬ ∃ z∈G, x< z ∧ z/10^18=x/10^18
noncomputable instance edgeTailDec (G:Finset ℕ):DecidablePred (edgeTail G) :=
  fun _ => Classical.propDecidable _
lemma e_last (G:Finset ℕ) (h:∀ x∈G, x<2*10^19) :
    (G.filter (edgeTail G)).card≤20:=by
  apply le_trans _ (Finset.card_range 20).le
  apply Finset.card_le_card_of_injOn (fun x => x/10^18)
  · intro x hx
    have:=h x (mem_filter.mp hx).1
    exact mem_range.mpr (show x / 10^18<20 by omega)
  · intro x hx y hy he
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    rcases lt_trichotomy x y with h|h|h
    · exact False.elim (hx' ⟨y,hy,h,he.symm⟩)
    · exact h
    · exact False.elim (hy' ⟨x,hx,h,he⟩)
section
variable {a:ℕ → List ℕ} (ini:Start a) (st:Steps a)
include ini st
lemma e_many {T w:ℕ} (hk:H a T≤380000) (hw:w ∈ a (J a T+1))
    (hs:(decimal w).sum=99) (hl:2*10^19 ≤ w) :
    337309≤((range (H a T)).filter (fun r => ¬edgeInside a r)).card:=by
  have hn:=e_source ini st (show H a T≤1800000 by omega)
  obtain ⟨S,hS,hcmp⟩ := c_successors ini st (by omega:J a T≤3*10^19)
    (e_clock ini st hn.le)
  obtain ⟨G,hcard,hG⟩ := m_cross_pool
  let f:=fun j => (a (j+1)).getLast?.getD 0
  let B:=G.filter (edgeTail G) ∪ S.image f
  let A:=G \ B
  have hA:337309 ≤ A.card:=by
    have h₁:=e_last G (fun x hx => (hG x hx).2.1)
    have h₂:=Finset.card_union_le (G.filter (edgeTail G)) (S.image f)
    have h₃:(S.image f).card ≤ S.card:=Finset.card_image_le
    have h₄:G.card ≤ A.card+B.card:=Finset.card_le_card_sdiff_add_card
    unfold B at h₄
    omega
  have ha (x) (hx:x∈G):x∈a (J a T) :=
    e_prior ini st hw hs ((hG x hx).2.1.trans_le hl) (hG x hx).2.2.1
  apply hA.trans
  refine e_count A _ (edgeOutside a) ?_ (e_unique ini st)
  intro x hx
  obtain ⟨hx,hb⟩ := Finset.mem_sdiff.mp hx
  have hn:¬edgeTail G x:=fun h => hb (Finset.mem_union_left _
    (Finset.mem_filter.mpr ⟨hx,h⟩))
  obtain ⟨z,hz,hxz,hq⟩ := not_not.mp hn
  obtain ⟨j,_,hj⟩ := clock_at ini st (ha x hx)
  have hjS:j∉S:=by
    intro hh
    exact hb (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨j,hh,by simp [f,hj]⟩))
  have hz':z∉a (j+1):=by
    intro he
    have:=e_prior ini st he (hG z hz).2.2.1 hxz (hG x hx).2.2.1
    exact e_old ini st hj this
  have hj':j+2 ≤ J a T:=by
    by_contra! h
    exact hz' ((prior (first_follows ini st) (by omega:J a T ≤ j+1)).subset (ha z hz))
  obtain ⟨y,hy⟩ := first_follows ini st (j+1)
  obtain ⟨hx₀,_,hsx,b,d,u,v,hb,hd,hd',hu,hv,hv'⟩ := hG x hx
  obtain ⟨hxy,hyz⟩ := hcmp j x y hj' hj hy hsx hjS z hz' (.inr (hG z hz).2.2.1)
  have hxx:=(m_pair_interval hd hd').mpr ⟨v,hv,hv'⟩
  obtain ⟨_,e,_,v',_,he,he',_,hv'',hv'''⟩ := (hG z hz).2.2.2
  have hzz:=(m_pair_interval he he').mpr ⟨v',hv'',hv'''⟩
  have hde:d=e:=by omega
  subst e
  obtain ⟨v,hdv,hvl⟩ := (m_pair_interval hd hd' (x:=y)).mp
    ⟨hxx.1.trans hxy.le,hyz.trans_lt hzz.2⟩
  exact e_mark ini st hk hj' hj hy hb hd hu hdv hvl (hx₀.trans hxy.le)
lemma e_cutoff {T w:ℕ} (hk:H a T≤380000)
    (hw:w∈a (J a T+1)) (hs:(decimal w).sum=99):w<2*10^19:=by
  by_contra! hl
  have h₁:=e_low_count ini st hk hw hs hl
  have h₂:=e_many ini st hk hw hs hl
  have h₃:=Finset.card_filter_add_card_filter_not (s:=range (H a T)) (edgeInside a)
  rw [Finset.card_range] at h₃
  omega
end
end

/-! Combining the disjoint ranges -/
section
variable {a:ℕ → List ℕ} (ini:Start a) (st:Steps a)
include ini st
lemma e_lower {T:ℕ} (hl:93000 ≤ H a T) (hu:H a T≤380000) :
    ∀ x ∈ a T, 2≤(decimal x).sum→(decimal x).count 0 < H a T-1:=by
  have hU:H a T≤3800000:=by omega
  have hc:=e_keep20 ini st (by omega:H a T≤1800000)
  have h9:=e_nine ini st hU
  by_cases h:H a T≤200000
  · have h99:∀ x ∈ a (J a T+1), (decimal x).sum=99→(decimal x).length≤19 :=
      fun _ hx he => e_cap ini st hU h cf_guard_19 (by decide) hx he
    exact e_close ini st hl hU e_pay1 hc h99 (c_loop_19 ini st _ hc h9
      (fun x hx he => e_decimal (h99 x hx he)))
  · have h99:∀ x ∈ a (J a T+1), (decimal x).sum=99 → x<2*10^19 :=
      fun _ hx he => e_cutoff ini st hu hx he
    exact e_close ini st (by omega) hU e_pay2 hc
      (fun x hx he => decimal_len ((h99 x hx he).trans_le (by decide)))
      (c_loop_20 ini st _ hc h9 h99)
lemma e_exclusion (T:ℕ) (h:89 ≤ H a T) :
    ∀ x ∈ a T, 2≤(decimal x).sum→(decimal x).count 0 < H a T-1:=by
  by_cases h₁:H a T<2500
  · exact c_gap_early ini st h h₁
  by_cases h₂:H a T<93000
  · exact c_gap_mid ini st (by omega) h₂
  by_cases h₃:H a T≤380000
  · exact e_lower ini st (by omega) h₃
  by_cases h₄:H a T≤3800000
  · exact e_upper ini st (by omega) h₄
  by_cases h₅:H a T≤10^40
  · exact fun _ hx hs => m_gap ini st (by omega) h₅ (p_row4 ini st h₅)
      (p_every ini st _) hx hs
  exact fun _ hx hs => p_fee_large ini st (by omega) hx hs
end

end OMA.R_oeis_a377903_R1_H2_R1

open OMA.R_oeis_a377903_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a377903_R1_H2_R1.H2 := by
  intro a ini st
  exact c_gap_finish ini st (p_every ini st) (e_exclusion ini st)
