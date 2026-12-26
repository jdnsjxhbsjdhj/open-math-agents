import FormalConjectures.ErdosProblems.«141»
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic

section
open List

private def res (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | h + 1, n => if n = 0 then 1 else (2 ^ (n % 64) * (res p h (n / 64)) ^ 64) % p

private lemma cR (p h n : ℕ) (hn : n < 64 ^ h) : (res p h n : ZMod p) = 2 ^ n := by
  induction h generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    simp [this, res]
  | succ h ih =>
    by_cases h0 : n = 0
    · simp [h0, res]
    rw [pow_succ] at hn
    simp only [res, if_neg h0, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ih (n / 64) (by omega), ← pow_mul, ← pow_add]
    congr 1; omega

private def pO (p : ℕ) (fs : List ℕ) : Bool :=
  decide (1 < p ∧ (p - 1) % fs.prod = 0 ∧ p < fs.prod ^ 2 ∧ p < 64 ^ 52 ∧ res p 52 (p - 1) = 1 ∧
    fs.all (fun q => decide (Nat.gcd (res p 52 ((p - 1) / q) + p - 1) p = 1)) = true)

private lemma pS (p : ℕ) (fs : List ℕ) (h : pO p fs = true) (hpr : ∀ q ∈ fs, q.Prime) : p.Prime := by
  simp only [pO, decide_eq_true_eq, all_eq_true] at h
  obtain ⟨hp1, hmod, hsq, hsz, hfull, hgcd⟩ := h
  have hdvd : fs.prod ∣ p - 1 := Nat.dvd_of_mod_eq_zero hmod
  by_contra hnp; set r := p.minFac; have hr : r.Prime := Nat.minFac_prime hp1.ne'; have hrp : r ∣ p := Nat.minFac_dvd p
  have : Fact r.Prime := ⟨hr⟩
  have hcast n (hn : n < 64 ^ 52) : (res p 52 n : ZMod r) = 2 ^ n := by simpa [map_pow, map_ofNat] using congrArg (ZMod.castHom hrp (ZMod r)) (cR p 52 n hn)
  have hx : (2 : ZMod r) ^ (p - 1) = 1 := by rw [← hcast _ (by omega), hfull]; simp
  have hx0 : (2 : ZMod r) ≠ 0 := fun h => zero_ne_one (by rw [h, zero_pow (by omega)] at hx; exact hx)
  have hord : orderOf (2 : ZMod r) ∣ r - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx0)
  obtain ⟨k, hk⟩ := orderOf_dvd_of_pow_eq_one hx
  have hcop : ∀ l : List ℕ, (∀ q ∈ l, q.Prime ∧ ¬ q ∣ k) → Nat.Coprime l.prod k := fun l => by
    induction l with | nil => simp | cons q l ih => intro hl; rw [prod_cons]; exact ((hl q (by simp)).1.coprime_iff_not_dvd.2 (hl q (by simp)).2).mul_left (ih fun x hx => hl x (by simp [hx]))
  have hFcop : Nat.Coprime fs.prod k := hcop fs fun q hq => ⟨hpr q hq, fun ⟨m, hm⟩ => by
    have hdiv : (p - 1) / q = orderOf (2 : ZMod r) * m := by rw [hk, hm, mul_left_comm, Nat.mul_div_cancel_left _ (hpr q hq).pos]
    have h1 : (res p 52 ((p - 1) / q) : ZMod r) = 1 := by rw [hcast _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)), hdiv, pow_mul, pow_orderOf_eq_one, one_pow]
    have h0 : ((res p 52 ((p - 1) / q) + p - 1 : ℕ) : ZMod r) = 0 := by rw [Nat.cast_sub (by omega), Nat.cast_add, h1, (ZMod.natCast_eq_zero_iff p r).2 hrp]; simp
    have hrd := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ _).1 h0) hrp; rw [hgcd q hq] at hrd; exact hr.not_dvd_one hrd⟩
  have hFd : fs.prod ∣ r - 1 := dvd_trans (hFcop.dvd_of_dvd_mul_right (hk ▸ hdvd)) hord
  have hFr : fs.prod < r := Nat.lt_of_le_of_lt (Nat.le_of_dvd (by have := hr.two_le; omega) hFd) (by have := hr.two_le; omega)
  exact hsq.not_ge ((Nat.pow_lt_pow_left hFr (by decide : 2 ≠ 0)).le.trans (Nat.minFac_sq_le_self (by omega) hnp))

private def bs : ℕ := 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067229719

private def dc (k qs : List ℕ) := qs.map fun x => if x < k.length then k.getD x 0 else x

private def cT (k : List ℕ) (i : ℕ) : List (List ℕ) → Bool
  | [] => true
  | t :: ts => t.all (fun x => decide (x < k.length)) && pO (bs + i * 210) (t.map (k.getD · 0)) && cT k (i + 1) ts

private lemma cTs (k : List ℕ) (hk : ∀ p ∈ k, p.Prime) (ts : List (List ℕ)) :
    ∀ i, cT k i ts = true → ∀ j < ts.length, Nat.Prime (bs + (i + j) * 210) := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    intro i h j hj; simp only [cT, Bool.and_eq_true, all_eq_true, decide_eq_true_eq] at h
    cases j with
    | zero =>
      refine pS _ _ h.1.2 fun q hq => ?_
      obtain ⟨x, hx, rfl⟩ := mem_map.1 hq; have hlt := h.1.1 x hx; rw [getD_eq_getElem _ _ hlt]; exact hk _ (getElem_mem hlt)
    | succ j => simpa [Nat.add_assoc, Nat.add_comm 1 j] using ih (i + 1) h.2 j (Nat.lt_of_succ_lt_succ hj)

private def cC (ts : List (List ℕ)) : List ℕ → List (ℕ × List ℕ) → Bool
  | k, [] => cT k 0 ts
  | k, (c, qs) :: cs =>
    let fs := dc k qs; let p := c * fs.prod + 1
    qs.all (fun x => decide (x < k.length) || @decide x.Prime (Nat.decidablePrime' x)) && pO p fs && cC ts (p :: k) cs

private lemma cCs (ts : List (List ℕ)) (cs : List (ℕ × List ℕ)) :
    ∀ k, cC ts k cs = true → (∀ p ∈ k, p.Prime) → ∀ j < ts.length, Nat.Prime (bs + j * 210) := by
  induction cs with
  | nil => intro k h hk j hj; simpa using cTs k hk ts 0 h j hj
  | cons x cs ih =>
    obtain ⟨c, qs⟩ := x; intro k h hk
    simp only [cC, Bool.and_eq_true, all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    have hp := pS _ _ h.1.2 fun q hq => by
      obtain ⟨y, hy, rfl⟩ := mem_map.1 hq
      split_ifs with hlt
      · rw [getD_eq_getElem _ _ hlt]; exact hk _ (getElem_mem hlt)
      · exact (h.1.1 y hy).resolve_left hlt
    exact ih _ h.2 fun p hp' => (mem_cons.1 hp').elim (· ▸ hp) (hk p)

private def cr : List (ℕ × List ℕ) :=
  [(40,[3331]),(90,[3061]),(4,[90073]),(384,[1283]),(268,[2689]),(12,[77513]),(6,[1777,1499]),(16,[1597,751]),(84,[877,587]),(2626,[37003]),(30,[12263,499]),(20,[15443,1087]),(5780,[13313,43]),(6,[66109,17203]),(1228,[23767,313]),(158286,[37489,89]),(12340,[26417,1787]),(1707978,[23971,13309]),(6,[15]),(21131472,[10,0]),(678,[0]),(6251759817310333474,[0]),(20549756577980,[0]),(36598352,[0]),(6,[22]),(1276,[0]),(4292,[0]),(4014,[0]),(8230,[0]),(495912566,[0]),(130724,[0]),(18,[16]),(3738841836,[0]),(899728,[0]),(84,[29]),(870,[0,92269]),(12,[0]),(281112,[31,59]),(185124390035342441862,[1,0]),(1789050,[0]),(4876,[24]),(6,[24]),(2618442752,[1,0]),(1726399267953712238758604,[0]),(10252,[30]),(1694,[0]),(43546052,[0]),(14,[0]),(3224,[0]),(1012,[42]),(11032950,[0]),(732916281256320779894,[2,0]),(159148780,[51,49019]),(272055154653889530,[0]),(9078108,[0]),(2962421386932,[0]),(35970,[0]),(3420,[39]),(3248331556,[0]),(55196980841645894,[0]),(6348982,[49]),(1212,[57,23671]),(68961886,[0]),(1344,[0]),(360569251350439491132490,[0]),(944386031254743838879040713448888,[0]),(68,[54]),(170,[59]),(1218899445582,[1,0]),(1821329946550,[0]),(371793594629707231288085555124996,[0]),(60,[58]),(22369089288,[0]),(7039313101224990684,[0]),(57222412,[64,63617]),(750453840776,[0]),(1547204,[0])]

private def tr : List (List ℕ) := [[53],[46,43],[37],[33],[25],[20],[17,16],[11],[6],[3,0]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private lemma ht : cC tr [] cr = true := by decide +kernel

private def P : ℕ := 2305567963945518424753102147331756070

private def gO (n : ℕ) : Bool := decide (1 < Nat.gcd n P ∧ Nat.gcd n P < n) || decide (n < 64 ^ 52 ∧ res n 52 n % n ≠ 2 % n)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private lemma hg : ((range 9).all fun i => (range 209).all fun j => gO (bs + i * 210 + j + 1)) = true := by decide +kernel

theorem OMA.solution : type_of% @Erdos141.erdos_141.variants.first_cases := fun k _ hk => by
  have primes : ∀ i < 10, Nat.Prime (bs + i * 210) := cCs tr cr [] ht (by simp)
  have gaps i (hi : i < 9) j (hj : j < 209) : ¬ Nat.Prime (bs + i * 210 + j + 1) := fun hp => by
    have h := all_eq_true.1 (all_eq_true.1 hg i (mem_range.2 hi)) j (mem_range.2 hj)
    simp only [gO, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨h1, h2⟩ | ⟨hsz, hpow⟩
    · rcases (Nat.dvd_prime hp).1 (Nat.gcd_dvd_left _ P) with h | h <;> omega
    · have : Fact (bs + i * 210 + j + 1).Prime := ⟨hp⟩
      exact hpow ((ZMod.natCast_eq_natCast_iff ..).1 (by rw [cR _ _ _ hsz, Nat.cast_ofNat, ZMod.pow_card]))
  let start := Nat.count Nat.Prime bs
  have idx : ∀ i < 10, Nat.nth Nat.Prime (start + i) = bs + i * 210 := fun i => by
    induction i with
    | zero => simpa [start] using Nat.nth_count (primes 0 (by decide) : Nat.Prime (bs + 0 * 210))
    | succ i ih =>
      intro hi; have prev := ih (by omega); let nxt := Nat.nth Nat.Prime (start + (i + 1))
      have hlt : bs + i * 210 < nxt := prev ▸ Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
      have hle : nxt ≤ bs + (i + 1) * 210 := by
        by_contra! hc; have hc' : bs + (i + 1) * 210 < Nat.nth Nat.Prime (start + i + 1) := by rwa [Nat.add_assoc]
        have := Nat.le_nth_of_lt_nth_succ hc' (primes (i + 1) hi); omega
      by_contra h
      exact gaps i (by omega) (nxt - (bs + i * 210 + 1)) (by omega) (by rw [show bs + i * 210 + (nxt - (bs + i * 210 + 1)) + 1 = nxt by omega]; exact Nat.prime_nth_prime _)
  let tm (i : Fin k) := bs + i.1 * 210
  have hcard : ENat.card (Set.range tm) = k := by rw [← ENat.card_congr (Equiv.ofInjective tm fun _ _ h => Fin.ext (by dsimp [tm] at h; omega))]; simp
  refine ⟨Set.range tm, ⟨bs, 210, hcard, ?_⟩, start, hcard, ?_⟩
  · ext x; exact ⟨fun ⟨i, hi⟩ => ⟨i.1, by exact_mod_cast i.2, hi⟩, fun ⟨i, hi, e⟩ => ⟨⟨i, by exact_mod_cast hi⟩, e⟩⟩
  · ext x; exact ⟨fun ⟨i, hi⟩ => ⟨i.1, by exact_mod_cast i.2, hi ▸ idx i.1 (by have := i.2; omega)⟩,
      fun ⟨i, hi, e⟩ => ⟨⟨i, by exact_mod_cast hi⟩, e ▸ (idx i (by
        have : i < k := by exact_mod_cast hi
        omega)).symm⟩⟩

end
