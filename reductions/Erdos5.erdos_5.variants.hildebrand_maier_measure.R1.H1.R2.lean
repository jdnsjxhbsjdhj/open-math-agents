import OMAReductions.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R1

namespace OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R1_H1_R2

open Real

-- Follow the primes until the first upward transition of window labels.
private lemma step {m a b : ℕ} (W : ℕ → Fin (m+1) → Prop)
    (hab : a < b) (cover : ∀ t, a ≤ t → t ≤ b → ∃ k, W t k)
    (i j : Fin (m+1)) (hi : W a i) (hj : W b j) (hij : i < j) :
    ∃ t ≥ a, t < b ∧ ∃ u v, u < v ∧ W t u ∧ W (t+1) v := by
  induction b generalizing j with
  | zero => omega
  | succ b ih =>
    by_cases h : a = b
    · subst b
      exact ⟨a, le_rfl, by omega, i, j, hij, hi, hj⟩
    obtain ⟨k,hk⟩ := cover b (by omega) (by omega)
    by_cases hkj : k < j
    · exact ⟨b, by omega, by omega, k, j, hkj, hk, hj⟩
    obtain ⟨t,ht,ht',hw⟩ := ih (by omega) (fun t ha hb => cover t ha (by omega))
      k hk (hij.trans_le (le_of_not_gt hkj))
    exact ⟨t,ht,by omega,hw⟩

-- A block sieve: two ordered windows are occupied and all intervening
-- primes lie in the union of the windows. Multiplicities are unrestricted.
def H1 : Prop := ∃ m : ℕ, 0 < m ∧ ∀ β : Fin (m+1) → ℝ,
    (∀ i, 0 ≤ β i) → StrictMono β → ∀ δ : ℝ, 0 < δ → ∀ X : ℕ,
    ∃ x ≥ X, ∃ p q : ℕ, x ≤ p ∧ p < q ∧ q ≤ 2*x ∧ p.Prime ∧ q.Prime ∧
      ∃ i j, i < j ∧ |((p:ℝ)-x) / log x - β i| < δ ∧
        |((q:ℝ)-x) / log x - β j| < δ ∧
        ∀ r : ℕ, r.Prime → p ≤ r → r ≤ q →
          ∃ k, |((r:ℝ)-x) / log x - β k| < δ

-- Uniform change of logarithmic scale on a dyadic interval.
def H2 : Prop := ∀ C ε : ℝ, 0 < C → 0 < ε → ∃ X : ℕ,
    ∀ x p : ℕ, X ≤ x → x ≤ p → p ≤ 2*x →
      ∀ d : ℝ, 0 ≤ d → d / log x ≤ C → |d / log p - d / log x| < ε

theorem main : H1 → H2 → OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R1.H1 := by
  rintro ⟨m,hm,sieve⟩ scale
  refine ⟨m,hm,?_⟩
  intro β hb hs ε he N
  obtain ⟨X,hX⟩ := scale (β (Fin.last m) + ε) (ε/2) (by linarith [hb (Fin.last m)]) (by positivity)
  let P := Nat.nth Nat.Prime
  have mono : StrictMono P := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  obtain ⟨x,hx,p,q,hp,hpq,hq,pp,pq,i,j,hij,hi,hj,hc⟩ :=
    sieve β hb hs (ε/4) (by positivity) (max X (P N))
  let a := Nat.count Nat.Prime p
  let b := Nat.count Nat.Prime q
  have ha : P a = p := Nat.nth_count pp
  have hB : P b = q := Nat.nth_count pq
  have hab : a < b := mono.lt_iff_lt.mp (by rwa [ha,hB])
  let W := fun (t : ℕ) (k : Fin (m+1)) => |((P t:ℝ)-x) / log x - β k| < ε/4
  have cover (t : ℕ) (ht : a ≤ t) (ht' : t ≤ b) : ∃ k, W t k :=
    hc (P t) (Nat.prime_nth_prime t) (ha ▸ mono.monotone ht) (hB ▸ mono.monotone ht')
  obtain ⟨n,hn,hn',u,v,huv,hu,hv⟩ := step W hab cover i j
    (by simpa [W,ha] using hi) (by simpa [W,hB] using hj) hij
  have low : x ≤ P n := hp.trans (ha.ge.trans (mono.monotone hn))
  have high : P n ≤ 2*x := (mono.monotone hn'.le).trans (hB.le.trans hq)
  refine ⟨n,mono.le_iff_le.mp ((le_max_right _ _).trans (hx.trans low)),u,v,huv,?_⟩
  have hgap : (primeGap n : ℝ) = (P (n+1):ℝ) - P n :=
    Nat.cast_sub (mono.monotone (Nat.le_succ n))
  have idgap : (primeGap n : ℝ) / log x =
      ((P (n+1):ℝ)-x) / log x - ((P n:ℝ)-x) / log x := by
    rw [hgap, ← sub_div]
    ring
  unfold W at hu hv
  rw [abs_lt] at hu hv
  have bound : (primeGap n : ℝ) / log x ≤ β (Fin.last m) + ε := by
    linarith [hs.monotone (Fin.le_last v), hb u]
  have err := hX x (P n) ((le_max_left _ _).trans hx) low high (primeGap n) (by positivity) bound
  rw [abs_lt] at err ⊢
  change -ε < (primeGap n:ℝ) / log (P n) - (β v - β u) ∧
    (primeGap n:ℝ) / log (P n) - (β v - β u) < ε
  constructor <;> linarith

end OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R1_H1_R2
