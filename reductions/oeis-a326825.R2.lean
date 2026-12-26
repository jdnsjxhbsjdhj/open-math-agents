import OMAStatements.S_oeis_a326825

/-!
# A326825 via orbit intersections in bands of four triangular intervals

Write T j for j(j+1)/2, and S x for the index of the first triangular
number above x. Induct on [T p,T (p+4)) with p starting at 10 and increasing
by four. Within each band process the integers in descending order. Thus a
meeting, at any times, with an orbit from a lower band or a higher point
of this band suffices. Below 55 use a kernel-checked list of hitting times.

Even starts and the upper half of each band are automatic. The square
window test also deletes all starts with an odd one-step predecessor
in a lower band. For the others, follow odd steps up to the first even
value y. The index dynamics force this to occur after L steps with
2^L < 28n. Tracking the spare room below the top of the band shows that
if y is divisible by 2^L we can climb within the band. The two open cases
are short rises and longer rises, which start in just the first interval.

Credit to Cameron-Lyons with OpenAI Codex. The six-step argument uses
the two-step index observation of @wzwzwz9394, desk note 2433580.
See also my note 2970152 for sharp order of magnitude of a single rise.
-/

namespace OMA.R_oeis_a326825_R2
open OMA.S_oeis_a326825


/-- Short rises in the lower two intervals. Find a meeting point with an
orbit from a previous band or from a larger number in the current band. -/
def H1 : Prop :=
  ∀ p n L : ℕ, 10 ≤ p → p % 4 = 2 →
    p*(p+1)/2 ≤ n → n < (p+2)*(p+3)/2 →
    (∀ j : ℕ, j^2 ≤ n → n < j*(j+1) → j*(j+1)%4 = 2) →
    2 ≤ L → L ≤ 5 → (∀ i, i < L → f^[i] n % 2 = 1) →
    let y := f^[L] n
    y%2 = 0 → ¬ 2^L ∣ y → 2^L*n < y → y < 2^L*((p+4)*(p+5)/2) →
    ∃ j k m : ℕ, 0 < m ∧ (m < p*(p+1)/2 ∨ (n < m ∧ m < (p+4)*(p+5)/2)) ∧
      f^[j] y = f^[k] m

/-- Longer rises are confined to the first interval of the band, with
a logarithmic length bound. Seek the same orbit intersection there. -/
def H2 : Prop :=
  ∀ p n L : ℕ, 10 ≤ p → p % 4 = 2 →
    p*(p+1)/2 ≤ n → n < (p+1)*(p+2)/2 →
    (∀ j : ℕ, j^2 ≤ n → n < j*(j+1) → j*(j+1)%4 = 2) →
    6 ≤ L → 2^L < 28*n → (∀ i, i < L → f^[i] n % 2 = 1) →
    let y := f^[L] n
    y%2 = 0 → ¬ 2^L ∣ y → 2^L*n < y → y < 2^L*((p+4)*(p+5)/2) →
    ∃ j k m : ℕ, 0 < m ∧ (m < p*(p+1)/2 ∨ (n < m ∧ m < (p+4)*(p+5)/2)) ∧
      f^[j] y = f^[k] m

variable {T S : ℕ → ℕ}


lemma tri_formula (i : ℕ) : 2 * (i * (i+1) / 2) = i*(i+1) := by
  exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self i))

lemma tri_succ (hT : ∀ i, 2 * T i = i * (i + 1)) (n : ℕ) :
    T (n+1) = T n + (n+1) := by
  nlinarith [hT n, hT (n+1)]

lemma tri_mono (hT : ∀ i, 2 * T i = i * (i + 1)) : StrictMono T := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [tri_succ hT n]
  omega

lemma indices (hT : ∀ i, 2 * T i = i * (i + 1)) :
    ∃ S : ℕ → ℕ, ∀ x, 0 < S x ∧ T (S x) = nextTri x ∧ T (S x) ≤ x + S x ∧ x < T (S x) := by
  have hx (x : ℕ) : ∃ m, 0 < m ∧ T m = nextTri x ∧ T m ≤ x + m ∧ x < T m := by
    have eqn (k : ℕ) : T k = k*(k+1)/2 := by have := hT k; omega
    let U := {t : ℕ | x < t ∧ ∃ j : ℕ, t = j*(j+1)/2}
    have hb : x < T (2*x+1) := by nlinarith [hT (2*x+1)]
    have ne : U.Nonempty := ⟨T (2*x+1),hb,2*x+1,eqn _⟩
    obtain ⟨hlt,m,hm⟩ := Nat.sInf_mem ne
    have hu : T m = nextTri x := (eqn m).trans hm.symm
    have hm' : x < T m := hu.symm ▸ (show x < nextTri x from hlt)
    have mp : 0 < m := by
      by_contra! h
      have : m = 0 := by omega
      subst m
      have := hT 0
      norm_num at this
      omega
    refine ⟨m,mp,hu,?_,hm'⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero mp.ne'
    have he : T j ≤ x := by
      by_contra! hc
      have mbr : T j ∈ U := ⟨hc,j,eqn j⟩
      have mn : nextTri x ≤ T j := Nat.sInf_le mbr
      rw [tri_succ hT j] at hu
      omega
    rw [tri_succ hT j]
    omega
  exact ⟨fun x => Classical.choose (hx x),fun x => Classical.choose_spec (hx x)⟩

lemma index_le (hT : ∀ i, 2 * T i = i * (i + 1))
    (hS : ∀ x, 0 < S x ∧ T (S x) = nextTri x ∧ T (S x) ≤ x + S x ∧ x < T (S x))
    {x m : ℕ} (h : x < T m) : S x ≤ m := by
  by_contra! hh
  have he := (tri_mono hT).monotone (show m ≤ S x - 1 by omega)
  have hp := hS x
  have k := tri_succ hT (S x - 1)
  rw [Nat.sub_add_cancel (show 1 ≤ S x from hp.1)] at k
  omega

lemma odd_step (hT : ∀ i, 2 * T i = i * (i + 1))
    (hS : ∀ x, 0 < S x ∧ T (S x) = nextTri x ∧ T (S x) ≤ x + S x ∧ x < T (S x))
    {x : ℕ} (h : x % 2 = 1) :
    f x = x + T (S x) ∧ 2*x < f x ∧ f x ≤ 2*x + S x ∧
    S x ^ 2 ≤ f x ∧ f x < S x * (S x + 1) := by
  obtain ⟨_,he,hb,hl⟩ := hS x
  rw [f,if_neg (by omega : ¬ x % 2 = 0),← he]
  refine ⟨rfl, by omega, by omega, ?_, ?_⟩ <;> nlinarith [hT (S x)]

lemma index_parity (hT : ∀ i, 2 * T i = i * (i + 1))
    (hS : ∀ x, 0 < S x ∧ T (S x) = nextTri x ∧ T (S x) ≤ x + S x ∧ x < T (S x))
    {x : ℕ} (hx : x % 2 = 1) (hy : f x % 2 = 1) :
    S x % 4 = 0 ∨ S x % 4 = 3 := by
  have h := (odd_step hT hS hx).1
  have hu := hT (S x)
  have hh : (S x * (S x + 1)) % 4 = 0 := by omega
  rw [Nat.mul_mod, Nat.add_mod] at hh
  by_contra! hn
  have hc : S x % 4 = 1 ∨ S x % 4 = 2 := by omega
  rcases hc with e | e <;> rw [e] at hh <;> norm_num at hh

-- Four odd inputs constrain a two-step jump. Six force the residue 3.
lemma jump_pair (hT : ∀ i, 2 * T i = i * (i + 1))
    (hS : ∀ x, 0 < S x ∧ T (S x) = nextTri x ∧ T (S x) ≤ x + S x ∧ x < T (S x))
    {x : ℕ} (hx : x%2 = 1) (hy : f x % 2 = 1) :
    2*S x ≤ S (f (f x)) ∧ S (f (f x)) ≤ 2*S x + 2 ∧
    2*S x ^ 2 < f (f x) := by
  obtain ⟨mp,_,_,_⟩ := hS x
  obtain ⟨_,_,_,h1,h2⟩ := odd_step hT hS hx
  obtain ⟨_,h3,h4,_,_⟩ := odd_step hT hS hy
  have h5 : S (f x) ≤ 2*S x := by
    apply index_le hT hS
    nlinarith [hT (2*S x)]
  have h6 : S (f (f x)) ≤ 2*S x+2 := by
    apply index_le hT hS
    nlinarith [hT (2*S x+2)]
  have h7 : 2*S x ^ 2 < f (f x) := by omega
  refine ⟨?_,h6,h7⟩
  by_contra! hl
  have hs := (hS (f (f x))).2.2.2
  have hb := Nat.mul_le_mul (show S (f (f x)) ≤ 2*S x by omega)
    (show S (f (f x))+1 ≤ 2*S x by omega)
  nlinarith [hT (S (f (f x)))]

lemma jump_zero (hT : ∀ i, 2 * T i = i * (i + 1))
    (hS : ∀ x, 0 < S x ∧ T (S x) = nextTri x ∧ T (S x) ≤ x + S x ∧ x < T (S x))
    {x : ℕ} (hx : x%2 = 1) (hy : f x % 2 = 1)
    (hz : f (f x) % 2 = 1) (hw : f (f (f x)) % 2 = 1)
    (h : S x % 4 = 0) : S (f (f x)) = 2 * S x := by
  have hc := index_parity hT hS hz hw
  have he := jump_pair hT hS hx hy
  omega

lemma six_odd (hT : ∀ i, 2 * T i = i * (i + 1))
    (hS : ∀ x, 0 < S x ∧ T (S x) = nextTri x ∧ T (S x) ≤ x + S x ∧ x < T (S x))
    {x : ℕ} (hx : x%2 = 1) (hy : f x % 2 = 1)
    (hz : f (f x) % 2 = 1) (hw : f (f (f x)) % 2 = 1)
    (hu : f (f (f (f x))) % 2 = 1) (hv : f (f (f (f (f x)))) % 2 = 1) :
    S x % 4 = 3 := by
  rcases index_parity hT hS hx hy with h | h
  · have ha := jump_zero hT hS hx hy hz hw h
    have hb := jump_zero hT hS hz hw hu hv (by omega)
    have hc := (jump_pair hT hS hx hy).2.2
    have hd := (odd_step hT hS hz).1
    have he := (odd_step hT hS hw).2.1
    have hf := (hS (f (f (f (f x))))).2.2.2
    rw [ha] at hd
    rw [hb,ha] at hf
    nlinarith only [hc,hd,he,hf,hT (2*S x),hT (2*(2*S x))]
  · exact h

lemma six_inside (hT : ∀ i, 2 * T i = i * (i + 1))
    (hS : ∀ x, 0 < S x ∧ T (S x) = nextTri x ∧ T (S x) ≤ x + S x ∧ x < T (S x))
    {x L : ℕ} (ho : ∀ i, i < L → f^[i] x % 2 = 1)
    {j : ℕ} (hj : j + 6 ≤ L) : S (f^[j] x) % 4 = 3 := by
  apply six_odd hT hS
  · exact ho j (by omega)
  · exact (Function.iterate_succ_apply' f j x) ▸ ho (j+1) (by omega)
  · simpa only [Function.iterate_succ_apply'] using ho (j+2) (by omega)
  · simpa only [Function.iterate_succ_apply'] using ho (j+3) (by omega)
  · simpa only [Function.iterate_succ_apply'] using ho (j+4) (by omega)
  · simpa only [Function.iterate_succ_apply'] using ho (j+5) (by omega)

lemma scaled_indices (hT : ∀ i, 2 * T i = i * (i + 1))
    (hS : ∀ x, 0 < S x ∧ T (S x) = nextTri x ∧ T (S x) ≤ x + S x ∧ x < T (S x))
    {x L : ℕ} (ho : ∀ i, i < L → f^[i] x % 2 = 1)
    (k j : ℕ) (hk : j + 2*k + 6 ≤ L) :
    S (f^[j+2*k] x) + 1 = 2^k * (S (f^[j] x) + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let i := j+2*k
    have h := ih (by omega)
    change S (f^[i] x)+1 = _ at h
    have ht : f (f^[i] x) % 2 = 1 := by
      rw [← Function.iterate_succ_apply' f i x]
      apply ho
      unfold i
      omega
    have h1 := six_inside hT hS ho (j:=i) (by unfold i; omega)
    have h2 := six_inside hT hS ho (j:=i+2) (by unfold i; omega)
    have h3 := jump_pair hT hS (ho i (by unfold i; omega)) ht
    rw [show j+2*(k+1)=i+2 by unfold i; omega,pow_succ',mul_assoc,← h]
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply'] at h2 ⊢
    omega

-- The squared difference at two multiples of four cannot vanish.
lemma gap_sixteen {A B : ℕ} (ha : 0 < A) (hb : 0 < B)
    (h : 4 ∣ A) (g : 4 ∣ B) : B^2 + 16 ≤ 2*A^2 ∨ 2*A^2 + 16 ≤ B^2 := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := g
  have haa : 0 < a := by omega
  have hbb : 0 < b := by omega
  have ne : b^2 ≠ 2*a^2 := by
    intro he
    have hh := congrArg (fun x : ℕ => x.factorization 2) he
    rw [Nat.factorization_mul (by decide) (by positivity), Nat.factorization_pow,
      Nat.factorization_pow] at hh
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      Nat.prime_two.factorization_self] at hh
    omega
  rcases lt_or_gt_of_ne ne with ht | ht
  · left
    nlinarith
  · right
    nlinarith

lemma next_gap (hT : ∀ i, 2 * T i = i * (i + 1))
    (hS : ∀ x, 0 < S x ∧ T (S x) = nextTri x ∧ T (S x) ≤ x + S x ∧ x < T (S x))
    {x a b : ℕ} (hx : x % 2 = 1) (ha : S x + 1 = a) (hb : S (f x)+1 = b) :
    b^2 < 2*a^2+3*a ∧ 2*a^2 < b^2+3*a := by
  obtain ⟨_,_,_,hl,hr⟩ := odd_step hT hS hx
  obtain ⟨_,_,hm,hn⟩ := hS (f x)
  have ht := hT (S (f x))
  have h1 : a < b := by
    by_contra! e
    have hi := Nat.mul_le_mul (show S (f x) ≤ S x by omega)
      (show S (f x)+1 ≤ S x+1 by omega)
    nlinarith [(hS x).1]
  have h2 : 2*b ≤ 3*a + 2 := by
    by_contra! e
    subst a b
    obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le
      (show 3*(S x+1) + 3 ≤ 2*(S (f x)+1) by omega)
    have hz2 := congrArg (fun t : ℕ => t^2) hz
    nlinarith [Nat.zero_le (z*S x)]
  subst a b
  constructor <;> nlinarith

-- Follow two consecutive index progressions until six odd inputs remain.
lemma excursion_bound (hT : ∀ i, 2 * T i = i * (i + 1))
    (hS : ∀ x, 0 < S x ∧ T (S x) = nextTri x ∧ T (S x) ≤ x + S x ∧ x < T (S x))
    {x L : ℕ} (h0 : 55 ≤ x) (ho : ∀ i, i < L → f^[i] x % 2 = 1) :
    2^L < 28*x := by
  by_cases hL : L ≤ 6
  · have hh := Nat.pow_le_pow_right (show 0 < 2 by decide) hL
    norm_num at hh
    omega
  let k := (L-7)/2
  let u := 2^k
  let A := S x+1
  let B := S (f x)+1
  have up : 0 < u := by unfold u; positivity
  have ap : 0 < A := Nat.succ_pos _
  have bp : 0 < B := Nat.succ_pos _
  have ca : S x % 4 = 3 := six_inside hT hS ho (j:=0) (by omega)
  have cb : S (f x) % 4 = 3 := six_inside hT hS ho (j:=1) (by omega)
  have diff := gap_sixteen ap bp (by unfold A; omega) (by unfold B; omega)
  have ha : S (f^[2*k] x) + 1 = u*A := by
    simpa only [Nat.zero_add,Function.iterate_zero_apply] using
      scaled_indices hT hS ho k 0 (by unfold k; omega)
  have hb : S (f (f^[2*k] x)) + 1 = u*B := by
    have hh := scaled_indices hT hS ho k 1 (by unfold k; omega)
    rw [Nat.add_comm 1, Function.iterate_succ_apply'] at hh
    exact hh
  have ⟨hl,hr⟩ := next_gap hT hS (ho (2*k) (by unfold k; omega)) ha hb
  have hmul : u*(16*u) < u*(3*A) := by
    rcases diff with e | e
    · nlinarith only [hr, Nat.mul_le_mul_left (u^2) e]
    · nlinarith only [hl, Nat.mul_le_mul_left (u^2) e]
  have hu : 16*u < 3*A := by
    by_contra! hn
    exact hmul.not_ge (Nat.mul_le_mul_left u hn)
  have hlb : 2^L ≤ 256*u^2 := by
    calc
      2^L ≤ 2^(8 + k*2) := Nat.pow_le_pow_right (by decide) (by unfold k; omega)
      _ = 256*u^2 := by rw [pow_add,pow_mul]; rfl
  have hsq : 256*u^2 < 9*A^2 := by
    nlinarith only [Nat.mul_self_lt_mul_self hu]
  have hlt : 9*A^2 ≤ 28*x := by
    have ax : 10 ≤ S x := by
      by_contra! z
      have he := (tri_mono hT).monotone (show S x ≤ 9 by omega)
      have h9 := hT 9
      norm_num at h9
      have ht := hS x
      omega
    unfold A
    nlinarith only [(hS x).2.2.1,hT (S x),ax, Nat.mul_le_mul_left (S x) ax]
  exact lt_of_le_of_lt hlb (lt_of_lt_of_le hsq hlt)

lemma first_even (hT : ∀ i, 2 * T i = i * (i + 1))
    (hS : ∀ x, 0 < S x ∧ T (S x) = nextTri x ∧ T (S x) ≤ x + S x ∧ x < T (S x))
    {x : ℕ} (h0 : 55 ≤ x) (h : x%2 = 1) :
    ∃ L : ℕ, 0 < L ∧ (∀ i, i < L → f^[i] x % 2 = 1) ∧
      f^[L] x % 2 = 0 ∧ 2^L < 28*x := by
  have he : ∃ L : ℕ, f^[L] x % 2 = 0 := by
    by_contra! fail
    have hodd (i : ℕ) : f^[i] x % 2 = 1 := by have := fail i; omega
    have hh := excursion_bound hT hS h0 (L:=28*x) (fun i _ => hodd i)
    exact hh.asymm Nat.lt_two_pow_self
  have ho (i : ℕ) (hi : i < Nat.find he) : f^[i] x % 2 = 1 := by
    have hh := Nat.find_min he hi
    omega
  refine ⟨Nat.find he,?_,ho,Nat.find_spec he,excursion_bound hT hS h0 ho⟩
  by_contra! hh
  have hz := Nat.find_spec he
  rw [Nat.eq_zero_of_le_zero hh,Function.iterate_zero_apply] at hz
  omega

-- Reserve a linear margin while the value grows geometrically.
lemma scaled_room (hT : ∀ i, 2 * T i = i * (i + 1))
    (hS : ∀ x, 0 < S x ∧ T (S x) = nextTri x ∧ T (S x) ≤ x + S x ∧ x < T (S x))
    {p q y : ℕ}
    (h : y < 4*q^2*T (p+4)) : S y ≤ 2*q*(p+5) := by
  apply index_le hT hS
  apply lt_of_lt_of_le h
  have h0 := congrArg (fun x : ℕ => 4*q^2*x) (hT (p+4))
  have h1 := hT (2*q*(p+5))
  nlinarith only [h0,h1,Nat.zero_le (q^2*p),Nat.zero_le (q^2),
    Nat.zero_le (q*p), Nat.zero_le q]

lemma safe_band (hT : ∀ i, 2 * T i = i * (i + 1))
    (hS : ∀ x, 0 < S x ∧ T (S x) = nextTri x ∧ T (S x) ≤ x + S x ∧ x < T (S x))
    {p x : ℕ} (hp : 10 ≤ p) (h : x < T (p+2))
    (j : ℕ) (ho : ∀ i, i < j + 1 → f^[i] x % 2 = 1) :
    ∃ q : ℕ, 1 ≤ q ∧
       ((2^(j+1) = 2*q^2 ∧ f^[j+1] x + 3*q*(p+5) ≤ 2*q^2*T (p+4)) ∨
        (2^(j+1) = 4*q^2 ∧ f^[j+1] x + 4*q*(p+5) ≤ 4*q^2*T (p+4))) := by
  induction j with
  | zero =>
    have hx : x % 2 = 1 := ho 0 (by decide)
    have ht := (tri_mono hT).monotone (index_le hT hS h)
    refine ⟨1,by decide,Or.inl ⟨rfl,?_⟩⟩
    change f x + 3*1*(p+5) ≤ _
    rw [(odd_step hT hS hx).1]
    nlinarith only [hp,h,ht,hT (p+2),hT (p+4)]
  | succ j ih =>
    obtain ⟨q,hq,hw⟩ := ih (fun i hi => ho i (by omega))
    have hy := (odd_step hT hS (ho (j+1) (by omega))).2.2.1
    have hD : 0 < q * (p+5) := by positivity
    rw [Function.iterate_succ_apply' f (j+1) x,pow_succ 2 (j+1)]
    rcases hw with ⟨he,hb⟩ | ⟨he,hb⟩
    · have hq2 : f^[j+1] x < 4*q^2*T (p+4) := by
        nlinarith only [hb,hD,Nat.zero_le (q^2*T (p+4))]
      have hr := scaled_room hT hS hq2
      refine ⟨q,hq,Or.inr ⟨by rw [he]; ring,?_⟩⟩
      nlinarith only [hb,hy,hr]
    · have hq2 : f^[j+1] x < 4*q^2*T (p+4) := by
        nlinarith only [hb,hD]
      have hr := scaled_room hT hS hq2
      refine ⟨2*q,by omega,Or.inl ⟨by rw [he]; ring,?_⟩⟩
      nlinarith only [hb,hy,hr]

lemma overshoot (hT : ∀ i, 2 * T i = i * (i + 1))
    (hS : ∀ x, 0 < S x ∧ T (S x) = nextTri x ∧ T (S x) ≤ x + S x ∧ x < T (S x))
    {p x L : ℕ} (hp : 10 ≤ p) (h : x < T (p+2))
    (hL : 0 < L) (ho : ∀ i, i < L → f^[i] x % 2 = 1) :
    2^L*x < f^[L] x ∧ f^[L] x < 2^L * T (p+4) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  constructor
  · clear hL
    induction j with
    | zero =>
      have hx : x%2 = 1 := ho 0 (by decide)
      exact (odd_step hT hS hx).2.1
    | succ j ih =>
      have hl := ih (fun i hi => ho i (by omega))
      have hu := (odd_step hT hS (ho (j+1) (by omega))).2.1
      rw [Function.iterate_succ_apply' f (j+1),pow_succ' 2 (j+1),mul_assoc]
      exact lt_trans (Nat.mul_lt_mul_of_pos_left hl (by decide : 0 < 2)) hu
  · obtain ⟨q,hq,hw⟩ := safe_band hT hS hp h j ho
    rcases hw with ⟨he,hb⟩ | ⟨he,hb⟩ <;> rw [he] <;>
      exact lt_of_lt_of_le (Nat.lt_add_of_pos_right (by positivity)) hb

lemma halves (L x : ℕ) : f^[L] (2^L*x) = x := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [pow_succ',mul_assoc,Function.iterate_succ_apply]
    have h (y : ℕ) : f (2*y) = y := by simp [f]
    rw [h,ih]

-- Evaluate the map on the base band using integer square roots.
lemma eval_index (hT : ∀ i, 2 * T i = i * (i + 1))
    (hS : ∀ x, 0 < S x ∧ T (S x) = nextTri x ∧ T (S x) ≤ x + S x ∧ x < T (S x)) (x : ℕ) :
    S x = (Nat.sqrt (8*x+1)+1)/2 := by
  have h := hS x
  have he := hT (S x)
  have hb := Nat.sqrt_le (8*x+1)
  have hl := Nat.lt_succ_sqrt (8*x+1)
  have upper : Nat.sqrt (8*x+1) < 2*S x+1 := by
    by_contra! e
    nlinarith [Nat.mul_self_le_mul_self e]
  have lower : 2*S x < Nat.sqrt (8*x+1) + 2 := by
    by_contra! e
    have hh : Nat.sqrt (8*x+1)+1 ≤ 2*S x-1 := by omega
    have hhh := Nat.mul_self_le_mul_self hh
    have hp : 2*S x - 1 + 1 = 2*S x := by omega
    have hs := congrArg (fun k : ℕ => k^2) hp
    nlinarith
  omega

lemma small_starts (hT : ∀ i, 2 * T i = i * (i + 1))
    (hS : ∀ x, 0 < S x ∧ T (S x) = nextTri x ∧ T (S x) ≤ x + S x ∧ x < T (S x)) {n : ℕ} (hn : 0 < n) (hu : n < 55) :
    ∃ i : ℕ, f^[i] n = 1 ∨ f^[i] n = 5 := by
  let g := fun x : ℕ => if x%2 = 0 then x/2 else
    let j := (Nat.sqrt (8*x+1)+1)/2
    x + j*(j+1)/2
  have eq : f = g := by
    funext x
    have ht := hT (S x)
    have hs := (hS x).2.1
    rw [eval_index hT hS x] at ht hs
    dsimp only [g,f]
    rw [← hs,← ht,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  let t : List ℕ := [0,0,1,6,2,0,7,7,3,5,1,12,8,10,8,8,4,6,6,4,2,15,13,58,
    9,56,11,52,9,36,9,15,5,28,7,13,7,20,5,18,3,18,16,16,14,59,59,59,10,
    14,57,57,12,55,53]
  have check : ∀ x : Fin 55, x.val = 0 ∨
      g^[t[x.val]?.getD 0] x.val = 1 ∨ g^[t[x.val]?.getD 0] x.val = 5 := by
    decide +kernel
  rw [eq]
  exact ⟨_, (check ⟨n,hu⟩).resolve_left hn.ne'⟩

-- The terminal set is recurrent, so a meeting in either time order works.
lemma climb_orbit {x y j : ℕ} (hxy : f^[j] x = y)
    (hy : ∃ i : ℕ, f^[i] y = 1 ∨ f^[i] y = 5) :
    ∃ i : ℕ, f^[i] x = 1 ∨ f^[i] x = 5 := by
  obtain ⟨i,hi⟩ := hy
  refine ⟨i+j,?_⟩
  rw [Function.iterate_add_apply,hxy]
  exact hi

lemma strong_terminal (hT : ∀ i, 2 * T i = i * (i + 1))
    (hS : ∀ x, 0 < S x ∧ T (S x) = nextTri x ∧ T (S x) ≤ x + S x ∧ x < T (S x)) {x : ℕ}
    (hx : ∃ i : ℕ, f^[i] x = 1 ∨ f^[i] x = 5) (j : ℕ) :
    ∃ i : ℕ, f^[i] (f^[j] x) = 1 ∨ f^[i] (f^[j] x) = 5 := by
  induction j with
  | zero => exact hx
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨i,hi⟩ := ih
    cases i with
    | succ i =>
      rw [Function.iterate_succ_apply] at hi
      exact ⟨i,hi⟩
    | zero =>
      simp only [Function.iterate_zero_apply] at hi
      rcases hi with he | he
      · rw [he]
        have hi := index_le hT hS (x:=1) (m:=2) (by have := hT 2; norm_num at this; omega)
        have hl := (tri_mono hT).monotone hi
        have hu := hT 2
        norm_num at hu
        have h := (odd_step hT hS (x:=1) rfl).1
        apply small_starts hT hS <;> omega
      · rw [he]
        have hi := index_le hT hS (x:=5) (m:=3) (by have := hT 3; norm_num at this; omega)
        have hl := (tri_mono hT).monotone hi
        have hu := hT 3
        norm_num at hu
        have h := (odd_step hT hS (x:=5) rfl).1
        apply small_starts hT hS <;> omega

lemma step_positive {x : ℕ} (hx : 0 < x) (j : ℕ) : 0 < f^[j] x := by
  induction j with
  | zero => exact hx
  | succ j ih =>
    rw [Function.iterate_succ_apply',f]
    split <;> omega

lemma predecessor (hT : ∀ i, 2 * T i = i * (i + 1))
    (hS : ∀ x, 0 < S x ∧ T (S x) = nextTri x ∧ T (S x) ≤ x + S x ∧ x < T (S x))
    {p n j : ℕ} (hp : 10 ≤ p) (hl : T p ≤ n) (hu : n < T (p+2))
    (hn : n%2 = 1) (ha : j^2 ≤ n) (hb : n < j*(j+1))
    (he : j*(j+1)%4 ≠ 2) :
    ∃ m : ℕ, 0 < m ∧ m < T p ∧ f m = n := by
  have ht := hT j
  have hs := hT p
  have ht2 := hT (p+2)
  have h0 : 55 ≤ T p := by
    have ht0 := (tri_mono hT).monotone hp
    have heq := hT 10
    norm_num at heq
    omega
  have hj : 2 ≤ j := by
    by_contra! hc
    have hf := Nat.mul_le_mul (show j ≤ 1 by omega) (show j+1 ≤ 2 by omega)
    omega
  have hmul : 2*T j ≤ 2*n := by nlinarith [Nat.mul_le_mul_left j hj]
  let m := n - T j
  have hs1 : n = m + T j := by unfold m; omega
  have hm : m%2 = 1 := by omega
  have hm2 : m < T j := by omega
  have hj1 := index_le hT hS hm2
  have hsj : S m = j := by
    by_contra! hn'
    have hh := (tri_mono hT).monotone (show S m ≤ j-1 by omega)
    have htj := tri_succ hT (j-1)
    rw [Nat.sub_add_cancel (by omega)] at htj
    have hh1 := (hS m).2.2.2
    nlinarith
  refine ⟨m,by omega,?_,?_⟩
  · have hl2 : T (p+2) ≤ 2*T p := by nlinarith [Nat.mul_le_mul_left p hp]
    omega
  · rw [(odd_step hT hS hm).1,hsj,← hs1]

lemma upper_part (hT : ∀ i, 2 * T i = i * (i + 1))
    (hS : ∀ x, 0 < S x ∧ T (S x) = nextTri x ∧ T (S x) ≤ x + S x ∧ x < T (S x))
    {p n : ℕ} (hp : p%4 = 2) (hm : T (p+2) ≤ n) (hu : n < T (p+4))
    (hn : n%2 = 1) :
    n < f (f n) ∧ f (f n) < T (p+4) := by
  have hv := index_le hT hS hu
  have h1 : p+2 < S n := by
    by_contra! hc
    have hb := (tri_mono hT).monotone hc
    have he := (hS n).2.2.2
    omega
  have ht := (tri_mono hT).monotone hv
  have hmod : f n % 2 = 0 := by
    by_contra! e
    have h := index_parity hT hS hn (by omega)
    omega
  have ⟨he,h2,_⟩ := odd_step hT hS hn
  have ev (x : ℕ) (hx : x%2 = 0) : f x = x/2 := by simp [f,hx]
  rw [ev _ hmod]
  omega

-- Use the square window and divisibility tests before the two open cases.
lemma lower_part (hT : ∀ i, 2 * T i = i * (i + 1))
    (hS : ∀ x, 0 < S x ∧ T (S x) = nextTri x ∧ T (S x) ≤ x + S x ∧ x < T (S x)) (s : H1) (t : H2)
    {p n : ℕ} (hp : 10 ≤ p) (hc : p%4 = 2) (hl : T p ≤ n)
    (hu : n < T (p+2)) (hn : n%2 = 1)
    (ih : ∀ m, 0 < m → (m < T p ∨ (n < m ∧ m < T (p+4))) →
      ∃ i : ℕ, f^[i] m = 1 ∨ f^[i] m = 5) :
    ∃ i : ℕ, f^[i] n = 1 ∨ f^[i] n = 5 := by
  by_cases hpre : ∀ j : ℕ, j^2 ≤ n → n < j*(j+1) → j*(j+1)%4 = 2
  · have h0 : 55 ≤ n := by
      have hm := (tri_mono hT).monotone hp
      have h := hT 10
      norm_num at h
      omega
    obtain ⟨L,hL,ho,he,hb⟩ := first_even hT hS h0 hn
    obtain ⟨ha,hc'⟩ := overshoot hT hS hp hu hL ho
    apply climb_orbit (x:=n) (j:=L) rfl
    by_cases hd : 2^L ∣ f^[L] n
    · obtain ⟨m,hm⟩ := hd
      rw [hm] at ha hc' ⊢
      have h1 : n < m := by
        by_contra! e
        exact ha.not_ge (Nat.mul_le_mul_left _ e)
      have h2 : m < T (p+4) := by
        by_contra! e
        exact hc'.not_ge (Nat.mul_le_mul_left _ e)
      exact climb_orbit (halves L m) (ih m (by omega) (Or.inr ⟨h1,h2⟩))
    have hT' (i : ℕ) : T i = i*(i+1)/2 := by have := hT i; omega
    have hm : ∃ j k m : ℕ, 0 < m ∧ (m < T p ∨ (n < m ∧ m < T (p+4))) ∧
        f^[j] (f^[L] n) = f^[k] m := by
      rw [hT' p,hT' (p+4)]
      rw [hT' p] at hl
      rw [hT' (p+4)] at hc'
      by_cases hlen : L ≤ 5
      · have hl2 : 2 ≤ L := by
          by_contra! hv
          have h1 : L = 1 := by omega
          rw [h1] at hd he
          exact hd (by rw [pow_one]; exact Nat.dvd_of_mod_eq_zero he)
        rw [hT' (p+2)] at hu
        exact s p n L hp hc hl hu hpre hl2 hlen ho he hd ha hc'
      · have hs : S n % 4 = 3 := six_inside hT hS ho (j:=0) (by omega)
        have hsn := index_le hT hS hu
        have hsm := (tri_mono hT).monotone (show S n ≤ p+1 by omega)
        have hf := (hS n).2.2.2.trans_le hsm
        rw [hT' (p+1)] at hf
        exact t p n L hp hc hl hf hpre (by omega) hb ho he hd ha hc'
    obtain ⟨j,k,m,mp,ms,hm⟩ := hm
    exact climb_orbit hm (strong_terminal hT hS (ih m mp ms) k)
  · obtain ⟨j,hj⟩ := not_forall.mp hpre
    have ha : j^2 ≤ n := by by_contra hn; exact hj (fun e => (hn e).elim)
    have hb : n < j*(j+1) := by by_contra hn; exact hj (fun _ e => (hn e).elim)
    have he : j*(j+1)%4 ≠ 2 := fun h => hj (fun _ _ => h)
    obtain ⟨m,hm,hs,he⟩ := predecessor hT hS hp hl hu hn ha hb he
    rw [← he]
    exact strong_terminal hT hS (ih m hm (Or.inl hs)) 1

-- Induct downward inside a band, then upward through the bands.
lemma band (hT : ∀ i, 2 * T i = i * (i + 1))
    (hS : ∀ x, 0 < S x ∧ T (S x) = nextTri x ∧ T (S x) ≤ x + S x ∧ x < T (S x)) (s : H1) (t : H2)
    {p : ℕ} (hp : 10 ≤ p) (hc : p%4 = 2)
    (prev : ∀ m, 0 < m → m < T p → ∃ i : ℕ, f^[i] m = 1 ∨ f^[i] m = 5)
    (n : ℕ) (hn : 0 < n) (hu : n < T (p+4)) :
    ∃ i : ℕ, f^[i] n = 1 ∨ f^[i] n = 5 := by
  suffices h : ∀ d n : ℕ, 0 < n → n < T (p+4) → T (p+4)-n ≤ d →
      ∃ i : ℕ, f^[i] n = 1 ∨ f^[i] n = 5 from h _ n hn hu (le_refl _)
  intro d
  induction d with
  | zero =>
    intro m _ h1 h2
    omega
  | succ d ih =>
    intro m h1 h2 h3
    by_cases hl : m < T p
    · exact prev m h1 hl
    by_cases he : m%2 = 0
    · have hb : T (p+4) ≤ 2*T p := by
        nlinarith [hT (p+4),hT p,Nat.mul_le_mul_left p hp]
      have hf : f m = m/2 := by simp [f,he]
      exact climb_orbit (x:=m) (j:=1) hf (prev (m/2) (by omega) (by omega))
    by_cases hm : m < T (p+2)
    · apply lower_part hT hS s t hp hc (le_of_not_gt hl) hm (by omega)
      intro x hx hv
      rcases hv with hs | ⟨hs,ht⟩
      · exact prev x hx hs
      · exact ih x hx ht (by omega)
    · have ⟨hb,hu⟩ := upper_part hT hS hc (le_of_not_gt hm) h2 (by omega)
      exact climb_orbit (x:=m) (j:=2) (y:=f (f m)) rfl
        (ih _ (by omega) hu (by omega))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a326825.main := by
  intro s t
  let T : ℕ → ℕ := fun j => j*(j+1)/2
  have hT : ∀ j, 2*T j = j*(j+1) := tri_formula
  obtain ⟨S,hS⟩ := indices hT
  have all_bands (k : ℕ) : ∀ n, 0 < n → n < T (4*k+10) →
      ∃ i : ℕ, f^[i] n = 1 ∨ f^[i] n = 5 := by
    induction k with
    | zero =>
      intro n hn hu
      exact small_starts hT hS hn hu
    | succ k ih =>
      rw [show 4*(k+1)+10 = 4*k+10+4 by omega]
      exact band hT hS s t (by omega) (by omega) ih
  intro n hn
  apply all_bands n n hn
  nlinarith [hT (4*n+10)]

end OMA.R_oeis_a326825_R2
