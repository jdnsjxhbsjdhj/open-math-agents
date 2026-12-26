import OMAReductions.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R2

-- Credit: @Pampasgras
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a246133.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1.lean

/-!
A kernel-checked Wolstenholme-prime search over `2457600 ≤ p < 5406720`: for every prime `p`
in `[2457600, 5406720)`, `∑ k ∈ Ico 1 (p / 6 + 1), ((k : ZMod p))⁻¹ ^ 3 ≠ 0`.

Adapts the `O(N log^2 N)` accumulating remainder tree (`WS`) from
`proofs/oeis-a246133.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1.lean`, removing the two small-prime
exceptions (`16843`, `2124679`, both `< 2457600`), reducing the prefix accumulator `(Pc, Ps)`
modulo each chunk modulus `Q`, and certifying all six 81920-wide `h = p / 6` chunks
(`409600 ≤ h < 901120`, i.e., `g = 5..10`) in a single kernel evaluation so prefix step trees
are shared in Lean's WHNF cache.
-/

namespace WS

def qA (r : ℕ → ℕ) (h : ℕ) : ℕ := Nat.mul (Nat.succ (Nat.mul 6 h)) (r (Nat.succ h))
def qB (r : ℕ → ℕ) (h : ℕ) : ℕ := Nat.mul (Nat.add (Nat.mul 36 (Nat.mul h (Nat.succ h))) 5) (r (Nat.succ h))
def qC (r : ℕ → ℕ) (h : ℕ) : ℕ := Nat.mul (Nat.add (Nat.mul 6 h) 5) (r (Nat.succ h))
def lq : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1) (fun _ g => qA (qB (qB (qB (qC g)))))

def lc : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
  (fun _ g h => Nat.mul (Nat.mul (Nat.succ h) (Nat.mul (Nat.succ h) (Nat.succ h))) (g (Nat.succ h)))
def ls : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
  (fun n g h => Nat.add (lc n (Nat.succ h))
    (Nat.mul (Nat.mul (Nat.succ h) (Nat.mul (Nat.succ h) (Nat.succ h))) (g (Nat.succ h))))

def sA (r : ℕ → ℕ → ℕ → ℕ) (h C N : ℕ) : ℕ :=
  Nat.mul (Nat.gcd N (Nat.div (Nat.succ (Nat.mul 6 h)) (Nat.gcd C (Nat.succ (Nat.mul 6 h)))))
    (r (Nat.succ h) (Nat.mul C (Nat.mul (Nat.succ h) (Nat.mul (Nat.succ h) (Nat.succ h))))
      (Nat.add (Nat.mul N (Nat.mul (Nat.succ h) (Nat.mul (Nat.succ h) (Nat.succ h)))) C))
def sB (r : ℕ → ℕ → ℕ → ℕ) (h C N : ℕ) : ℕ :=
  Nat.mul (Nat.gcd N (Nat.div (Nat.add (Nat.mul 36 (Nat.mul h (Nat.succ h))) 5)
      (Nat.gcd C (Nat.add (Nat.mul 36 (Nat.mul h (Nat.succ h))) 5))))
    (r (Nat.succ h) (Nat.mul C (Nat.mul (Nat.succ h) (Nat.mul (Nat.succ h) (Nat.succ h))))
      (Nat.add (Nat.mul N (Nat.mul (Nat.succ h) (Nat.mul (Nat.succ h) (Nat.succ h)))) C))
def sC (r : ℕ → ℕ → ℕ → ℕ) (h C N : ℕ) : ℕ :=
  Nat.mul (Nat.gcd N (Nat.div (Nat.add (Nat.mul 6 h) 5) (Nat.gcd C (Nat.add (Nat.mul 6 h) 5))))
    (r (Nat.succ h) (Nat.mul C (Nat.mul (Nat.succ h) (Nat.mul (Nat.succ h) (Nat.succ h))))
      (Nat.add (Nat.mul N (Nat.mul (Nat.succ h) (Nat.mul (Nat.succ h) (Nat.succ h)))) C))
def lw : ℕ → ℕ → ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ _ => 1)
  (fun _ g => sA (sB (sB (sB (sC g)))))

def Ac (b : ℕ) : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun h => lc (Nat.mul 5 b) h)
  (fun j g h => Nat.mul (g h) (g (Nat.add h (Nat.mul (Nat.mul 5 b) (Nat.pow 2 j)))))
def As (b : ℕ) : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun h => ls (Nat.mul 5 b) h)
  (fun j g h => Nat.add (Nat.mul (g h) (Ac b j (Nat.add h (Nat.mul (Nat.mul 5 b) (Nat.pow 2 j)))))
    (Nat.mul (Ac b j h) (g (Nat.add h (Nat.mul (Nat.mul 5 b) (Nat.pow 2 j))))))
def Q (b : ℕ) : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun h => lq b h)
  (fun j g h => Nat.mul (g h) (g (Nat.add h (Nat.mul (Nat.mul 5 b) (Nat.pow 2 j)))))
def T (b : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun h C N => lw b h C N)
  (fun j g h C N => Nat.mul (g h (Nat.mod C (Q b j h)) (Nat.mod N (Q b j h)))
    (g (Nat.add h (Nat.mul (Nat.mul 5 b) (Nat.pow 2 j)))
      (Nat.mod (Nat.mul C (Ac b j h)) (Q b j (Nat.add h (Nat.mul (Nat.mul 5 b) (Nat.pow 2 j)))))
      (Nat.mod (Nat.add (Nat.mul N (Ac b j h)) (Nat.mul C (As b j h)))
        (Q b j (Nat.add h (Nat.mul (Nat.mul 5 b) (Nat.pow 2 j)))))))

def cf : ℕ → ℕ
  | 0 => 1
  | h + 1 => cf h * ((h + 1) * ((h + 1) * (h + 1)))
def nf : ℕ → ℕ
  | 0 => 0
  | h + 1 => nf h * ((h + 1) * ((h + 1) * (h + 1))) + cf h

def StepSpec (a l c s : ℕ) : Prop := cf (a + l) = cf a * c ∧ nf (a + l) = nf a * c + cf a * s

lemma stepSpec_trans {a l c s l' c' s' : ℕ} (h1 : StepSpec a l c s)
    (h2 : StepSpec (a + l) l' c' s') :
    StepSpec a (l + l') (c * c') (s * c' + c * s') := by
  obtain ⟨a1, a2⟩ := h1
  obtain ⟨b1, b2⟩ := h2
  constructor
  · rw [← Nat.add_assoc, b1, a1]; ring
  · rw [← Nat.add_assoc, b2, a2, a1]; ring

lemma lc_succ (n h : ℕ) : lc (n + 1) h = (h + 1) * ((h + 1) * (h + 1)) * lc n (h + 1) := rfl
lemma ls_succ (n h : ℕ) :
    ls (n + 1) h = lc n (h + 1) + (h + 1) * ((h + 1) * (h + 1)) * ls n (h + 1) := rfl

lemma stepSpec_leaf (n : ℕ) : ∀ h, StepSpec h n (lc n h) (ls n h) := by
  induction n with
  | zero => intro h; exact ⟨(Nat.mul_one _).symm, by show nf h = nf h * 1 + cf h * 0; ring⟩
  | succ n ih =>
    intro h
    have e1 : StepSpec h 1 ((h + 1) * ((h + 1) * (h + 1))) 1 :=
      ⟨rfl, by show nf h * _ + cf h = nf h * _ + cf h * 1; ring⟩
    have e := stepSpec_trans e1 (ih (h + 1))
    rw [Nat.add_comm 1 n, one_mul] at e
    rw [lc_succ, ls_succ]
    exact e

lemma Ac_succ (b j h : ℕ) : Ac b (j + 1) h = Ac b j h * Ac b j (h + 5 * b * 2 ^ j) := rfl
lemma As_succ (b j h : ℕ) :
    As b (j + 1) h = As b j h * Ac b j (h + 5 * b * 2 ^ j) + Ac b j h * As b j (h + 5 * b * 2 ^ j) := rfl

lemma stepSpec_tree (b j : ℕ) : ∀ h, StepSpec h (5 * b * 2 ^ j) (Ac b j h) (As b j h) := by
  induction j with
  | zero =>
    intro h
    have e := stepSpec_leaf (5 * b) h
    rw [show 5 * b * 2 ^ 0 = 5 * b by ring]
    exact e
  | succ j ih =>
    intro h
    rw [show 5 * b * 2 ^ (j + 1) = 5 * b * 2 ^ j + 5 * b * 2 ^ j by ring, Ac_succ, As_succ]
    exact stepSpec_trans (ih h) (ih _)

def Cand (h n : ℕ) : Prop := (n = 6 * h + 1 ∨ n = 6 * h + 5) ∧ ¬ 5 ∣ n

lemma dvd_candA (h : ℕ) (h5 : h % 5 = 0) : ∀ n, Cand h n → n ∣ 6 * h + 1 := by
  rintro n ⟨rfl | rfl, h5n⟩
  · exact dvd_rfl
  · exact absurd (by omega) h5n
lemma dvd_candB (h : ℕ) : ∀ n, Cand h n → n ∣ 36 * (h * (h + 1)) + 5 := by
  rintro n ⟨rfl | rfl, -⟩
  · exact Dvd.intro (6 * h + 5) (by ring)
  · exact Dvd.intro_left (6 * h + 1) (by ring)
lemma dvd_candC (h : ℕ) (h5 : h % 5 = 4) : ∀ n, Cand h n → n ∣ 6 * h + 5 := by
  rintro n ⟨rfl | rfl, h5n⟩
  · exact absurd (by omega) h5n
  · exact dvd_rfl

lemma lq_succ (m h : ℕ) : lq (m + 1) h = (6 * h + 1) * ((36 * ((h + 1) * (h + 1 + 1)) + 5) *
    ((36 * ((h + 1 + 1) * (h + 1 + 1 + 1)) + 5) * ((36 * ((h + 1 + 1 + 1) * (h + 1 + 1 + 1 + 1)) + 5) *
    ((6 * (h + 1 + 1 + 1 + 1) + 5) * lq m (h + 1 + 1 + 1 + 1 + 1))))) := rfl

lemma dvd_lq (m : ℕ) : ∀ h0, h0 % 5 = 0 → ∀ h n, h0 ≤ h → h < h0 + 5 * m → Cand h n → n ∣ lq m h0 := by
  induction m with
  | zero => intro h0 _ h n h1 h2; omega
  | succ m ih =>
    intro h0 h5 h n h1 h2 hr
    rw [lq_succ]
    obtain rfl | rfl | rfl | rfl | rfl | hh : h = h0 ∨ h = h0 + 1 ∨ h = h0 + 1 + 1 ∨ h = h0 + 1 + 1 + 1 ∨
        h = h0 + 1 + 1 + 1 + 1 ∨ h0 + 1 + 1 + 1 + 1 + 1 ≤ h := by omega
    · exact (dvd_candA _ h5 n hr).mul_right _
    · exact ((dvd_candB _ n hr).mul_right _).mul_left _
    · exact (((dvd_candB _ n hr).mul_right _).mul_left _).mul_left _
    · exact ((((dvd_candB _ n hr).mul_right _).mul_left _).mul_left _).mul_left _
    · exact (((((dvd_candC _ (by omega) n hr).mul_right _).mul_left _).mul_left _).mul_left _).mul_left _
    · exact (((((ih _ (by omega) h n hh (by omega) hr).mul_left _).mul_left _).mul_left _).mul_left _).mul_left _

lemma Q_succ (b j h : ℕ) : Q b (j + 1) h = Q b j h * Q b j (h + 5 * b * 2 ^ j) := rfl

lemma dvd_Q (b j : ℕ) : ∀ h0, h0 % 5 = 0 → ∀ h n, h0 ≤ h → h < h0 + 5 * b * 2 ^ j → Cand h n →
    n ∣ Q b j h0 := by
  induction j with
  | zero => intro h0 h5 h n h1 h2 hr; exact dvd_lq b h0 h5 h n h1 (by simpa using h2) hr
  | succ j ih =>
    intro h0 h5 h n h1 h2 hr
    rw [Q_succ]
    have e : 5 * b * 2 ^ (j + 1) = 5 * (b * 2 ^ j) + 5 * (b * 2 ^ j) := by ring
    have e' : 5 * b * 2 ^ j = 5 * (b * 2 ^ j) := by ring
    by_cases hh : h < h0 + 5 * b * 2 ^ j
    · exact (ih h0 h5 h n h1 hh hr).mul_right _
    · exact (ih (h0 + 5 * b * 2 ^ j) (by omega) h n (by omega) (by omega) hr).mul_left _

def Inv (lo hi h C N : ℕ) : Prop :=
  ∀ h' n, lo ≤ h' → h' < hi → Cand h' n → (C ≡ cf h [MOD n] ∧ N ≡ nf h [MOD n])
def Good (h : ℕ) : Prop := ∀ n, Cand h n → n.Prime → ¬ n ∣ nf h

lemma coprime_cf (n : ℕ) (hn : n.Prime) : ∀ h, h < n → Nat.Coprime (cf h) n := by
  intro h
  induction h with
  | zero => intro _; exact Nat.coprime_one_left n
  | succ h ih =>
    intro hl
    have c := (Nat.coprime_of_lt_prime (Nat.succ_ne_zero h) hl hn).symm
    exact (ih (by omega)).mul_left (c.mul_left (c.mul_left c))

lemma step_good {lo hi q h C N : ℕ} (r : ℕ → ℕ → ℕ → ℕ) (hI : Inv lo hi h C N) (h1 : lo ≤ h) (h2 : h < hi)
    (hq : ∀ n, Cand h n → n ∣ q)
    (hv : Nat.gcd N (q / Nat.gcd C q) *
      r (h + 1) (C * ((h + 1) * ((h + 1) * (h + 1)))) (N * ((h + 1) * ((h + 1) * (h + 1))) + C) = 1) :
    Good h ∧ Inv lo hi (h + 1) (C * ((h + 1) * ((h + 1) * (h + 1)))) (N * ((h + 1) * ((h + 1) * (h + 1))) + C) ∧
      r (h + 1) (C * ((h + 1) * ((h + 1) * (h + 1)))) (N * ((h + 1) * ((h + 1) * (h + 1))) + C) = 1 := by
  refine ⟨?_, ?_, Nat.dvd_one.mp (Dvd.intro_left _ hv)⟩
  · intro n hr hp hd
    obtain ⟨hC, hN⟩ := hI h n h1 h2 hr
    have hlt : h < n := by rcases hr.1 with rfl | rfl <;> omega
    have nC : ¬ n ∣ C := by
      intro hc
      have hcf : n ∣ cf h := (hC.dvd_iff dvd_rfl).mp hc
      have hg : n ∣ Nat.gcd (cf h) n := Nat.dvd_gcd hcf dvd_rfl
      rw [(coprime_cf n hp h hlt).gcd_eq_one] at hg
      exact hp.one_lt.ne' (Nat.dvd_one.mp hg)
    have hqd : n ∣ q / Nat.gcd C q := by
      have e : Nat.gcd C q * (q / Nat.gcd C q) = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right C q)
      rcases (hp.dvd_mul).mp (e ▸ hq n hr) with h3 | h3
      · exact absurd (h3.trans (Nat.gcd_dvd_left C q)) nC
      · exact h3
    have hN' : n ∣ N := (hN.dvd_iff dvd_rfl).mpr hd
    have := Nat.dvd_gcd hN' hqd
    rw [Nat.dvd_one.mp (Dvd.intro _ hv)] at this
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  · intro h' n l1 l2 hr
    obtain ⟨hC, hN⟩ := hI h' n l1 l2 hr
    exact ⟨hC.mul_right _, (hN.mul_right _).add hC⟩

lemma lw_succ (m : ℕ) : lw (m + 1) = sA (sB (sB (sB (sC (lw m))))) := rfl

lemma good_of_lw (m : ℕ) : ∀ lo hi h0 C N, h0 % 5 = 0 → lo ≤ h0 → h0 + 5 * m ≤ hi → Inv lo hi h0 C N →
    lw m h0 C N = 1 → ∀ h, h0 ≤ h → h < h0 + 5 * m → Good h := by
  induction m with
  | zero => intro lo hi h0 C N _ _ _ _ _ h h1 h2; omega
  | succ m ih =>
    intro lo hi h0 C N h5 l1 l2 hI hv h h1 h2
    rw [lw_succ] at hv
    obtain ⟨g0, i0, v0⟩ := step_good (q := 6 * h0 + 1) _ hI l1 (by omega) (dvd_candA _ h5) hv
    obtain ⟨g1, i1, v1⟩ := step_good (q := 36 * ((h0 + 1) * (h0 + 1 + 1)) + 5) _ i0 (by omega) (by omega) (dvd_candB _) v0
    obtain ⟨g2, i2, v2⟩ := step_good (q := 36 * ((h0 + 1 + 1) * (h0 + 1 + 1 + 1)) + 5) _ i1 (by omega) (by omega) (dvd_candB _) v1
    obtain ⟨g3, i3, v3⟩ := step_good (q := 36 * ((h0 + 1 + 1 + 1) * (h0 + 1 + 1 + 1 + 1)) + 5) _ i2 (by omega) (by omega) (dvd_candB _) v2
    obtain ⟨g4, i4, v4⟩ := step_good (q := 6 * (h0 + 1 + 1 + 1 + 1) + 5) _ i3 (by omega) (by omega) (dvd_candC _ (by omega)) v3
    have g5 := ih lo hi _ _ _ (by omega) (by omega) (by omega) i4 v4
    obtain rfl | rfl | rfl | rfl | rfl | hh : h = h0 ∨ h = h0 + 1 ∨ h = h0 + 1 + 1 ∨ h = h0 + 1 + 1 + 1 ∨
        h = h0 + 1 + 1 + 1 + 1 ∨ h0 + 1 + 1 + 1 + 1 + 1 ≤ h := by omega
    · exact g0
    · exact g1
    · exact g2
    · exact g3
    · exact g4
    · exact g5 h hh (by omega)

lemma T_succ (b j h C N : ℕ) : T b (j + 1) h C N =
    T b j h (C % Q b j h) (N % Q b j h) *
    T b j (h + 5 * b * 2 ^ j) ((C * Ac b j h) % Q b j (h + 5 * b * 2 ^ j))
      ((N * Ac b j h + C * As b j h) % Q b j (h + 5 * b * 2 ^ j)) := rfl

lemma good_of_T (b j : ℕ) : ∀ h0 C N, h0 % 5 = 0 → Inv h0 (h0 + 5 * b * 2 ^ j) h0 C N → T b j h0 C N = 1 →
    ∀ h, h0 ≤ h → h < h0 + 5 * b * 2 ^ j → Good h := by
  induction j with
  | zero =>
    intro h0 C N h5 hI hv h l1 l2
    exact good_of_lw b h0 _ h0 C N h5 le_rfl (by simp) hI hv h l1 (by simpa using l2)
  | succ j ih =>
    intro h0 C N h5 hI hv h l1 l2
    rw [T_succ] at hv
    have e : 5 * b * 2 ^ (j + 1) = 5 * (b * 2 ^ j) + 5 * (b * 2 ^ j) := by ring
    have e' : 5 * b * 2 ^ j = 5 * (b * 2 ^ j) := by ring
    by_cases hh : h < h0 + 5 * b * 2 ^ j
    · refine ih h0 _ _ h5 ?_ (Nat.dvd_one.mp (Dvd.intro _ hv)) h l1 hh
      intro h' n l1' l2' hr
      obtain ⟨hC, hN⟩ := hI h' n l1' (by omega) hr
      have d := dvd_Q b j h0 h5 h' n l1' l2' hr
      exact ⟨((Nat.mod_modEq _ _).of_dvd d).trans hC, ((Nat.mod_modEq _ _).of_dvd d).trans hN⟩
    · refine ih (h0 + 5 * b * 2 ^ j) _ _ (by omega) ?_ (Nat.dvd_one.mp (Dvd.intro_left _ hv)) h (by omega) (by omega)
      intro h' n l1' l2' hr
      obtain ⟨hC, hN⟩ := hI h' n (by omega) (by omega) hr
      have d := dvd_Q b j (h0 + 5 * b * 2 ^ j) (by omega) h' n l1' l2' hr
      obtain ⟨e1, e2⟩ := stepSpec_tree b j h0
      refine ⟨((Nat.mod_modEq _ _).of_dvd d).trans ?_, ((Nat.mod_modEq _ _).of_dvd d).trans ?_⟩
      · rw [e1]; exact hC.mul_right _
      · rw [e2]; exact (hN.mul_right _).add (hC.mul_right _)

def Pc (b j q : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) (Nat.mod 1 q)
    (fun g c => Nat.mod (Nat.mul c (Ac b j (Nat.mul g (Nat.mul (Nat.mul 5 b) (Nat.pow 2 j))))) q)

def Ps (b j q : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun g s =>
      Nat.mod
        (Nat.add
          (Nat.mul s (Ac b j (Nat.mul g (Nat.mul (Nat.mul 5 b) (Nat.pow 2 j)))))
          (Nat.mul (Pc b j q g) (As b j (Nat.mul g (Nat.mul (Nat.mul 5 b) (Nat.pow 2 j))))))
        q)

lemma prefix_modEq (b j q g : ℕ) :
    Pc b j q g ≡ cf (g * (5 * b * 2 ^ j)) [MOD q] ∧
      Ps b j q g ≡ nf (g * (5 * b * 2 ^ j)) [MOD q] := by
  induction g with
  | zero =>
    rw [Nat.zero_mul]
    exact ⟨Nat.mod_modEq 1 q, rfl⟩
  | succ g ih =>
    obtain ⟨ihc, ihs⟩ := ih
    obtain ⟨e1, e2⟩ := stepSpec_tree b j (g * (5 * b * 2 ^ j))
    rw [Nat.succ_mul]
    refine ⟨(Nat.mod_modEq _ q).trans ?_, (Nat.mod_modEq _ q).trans ?_⟩
    · rw [e1]; exact ihc.mul_right _
    · rw [e2]; exact (ihs.mul_right _).add (ihc.mul_right _)

lemma good_chunk (b j g : ℕ)
    (hv : T b j (g * (5 * b * 2 ^ j))
      (Pc b j (Q b j (g * (5 * b * 2 ^ j))) g)
      (Ps b j (Q b j (g * (5 * b * 2 ^ j))) g) = 1) :
    ∀ h, g * (5 * b * 2 ^ j) ≤ h → h < g * (5 * b * 2 ^ j) + 5 * b * 2 ^ j → Good h := by
  have h5 : (g * (5 * b * 2 ^ j)) % 5 = 0 :=
    Nat.mod_eq_zero_of_dvd ⟨g * (b * 2 ^ j), by ring⟩
  refine good_of_T b j (g * (5 * b * 2 ^ j)) _ _ h5 ?_ hv
  intro h' n l1 l2 hr
  have d := dvd_Q b j (g * (5 * b * 2 ^ j)) h5 h' n l1 l2 hr
  obtain ⟨e1, e2⟩ := prefix_modEq b j (Q b j (g * (5 * b * 2 ^ j))) g
  exact ⟨e1.of_dvd d, e2.of_dvd d⟩

lemma nf_eq_sum_inv_cube (p : ℕ) (hp : p.Prime) : ∀ h, h < p →
    ((nf h : ℕ) : ZMod p) = (cf h : ZMod p) * ∑ k ∈ Finset.Ico 1 (h + 1), ((k : ZMod p))⁻¹ ^ 3 := by
  have : Fact p.Prime := ⟨hp⟩
  intro h
  induction h with
  | zero => intro _; simp [nf]
  | succ h ih =>
    intro hl
    have hx : ((h + 1 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos h) hl
    rw [Finset.sum_Ico_succ_top (by omega)]
    show ((nf h * ((h + 1) * ((h + 1) * (h + 1))) + cf h : ℕ) : ZMod p) =
      ((cf h * ((h + 1) * ((h + 1) * (h + 1))) : ℕ) : ZMod p) * _
    push_cast at hx ⊢
    rw [ih (by omega)]
    field_simp

lemma sum_inv_cube_ne_zero (hB : ∀ h, 409600 ≤ h → h < 901120 → Good h) (p : ℕ) (hp : p.Prime)
    (hlo : 2457600 ≤ p) (hhi : p < 5406720) :
    (∑ k ∈ Finset.Ico 1 (p / 6 + 1), ((k : ZMod p))⁻¹ ^ 3) ≠ 0 := by
  intro hs
  have h2 := hp.eq_one_or_self_of_dvd 2
  have h3 := hp.eq_one_or_self_of_dvd 3
  have h5 := hp.eq_one_or_self_of_dvd 5
  have hr : Cand (p / 6) p := ⟨by omega, by omega⟩
  refine hB (p / 6) (by omega) (by omega) p hr hp ?_
  have := nf_eq_sum_inv_cube p hp (p / 6) (by omega)
  rw [hs, mul_zero] at this
  exact (ZMod.natCast_eq_zero_iff _ _).mp this

def chk (g : ℕ) : ℕ :=
  T 2 13 (g * (5 * 2 * 2 ^ 13))
    (Pc 2 13 (Q 2 13 (g * (5 * 2 * 2 ^ 13))) g)
    (Ps 2 13 (Q 2 13 (g * (5 * 2 * 2 ^ 13))) g)

set_option maxHeartbeats 0 in
def allChunks : PLift (chk 5 * (chk 6 * (chk 7 * (chk 8 * (chk 9 * chk 10)))) = 1) :=
  ⟨by decide +kernel⟩

lemma mul_eq_one_split {a b : ℕ} (h : a * b = 1) : a = 1 ∧ b = 1 :=
  ⟨Nat.dvd_one.mp (Dvd.intro b h), Nat.dvd_one.mp (Dvd.intro_left a h)⟩

lemma good_range : ∀ h, 409600 ≤ h → h < 901120 → Good h := by
  obtain ⟨h5, r1⟩ := mul_eq_one_split allChunks.down
  obtain ⟨h6, r2⟩ := mul_eq_one_split r1
  obtain ⟨h7, r3⟩ := mul_eq_one_split r2
  obtain ⟨h8, r4⟩ := mul_eq_one_split r3
  obtain ⟨h9, h10⟩ := mul_eq_one_split r4
  intro h hlo hhi
  obtain hc | hc | hc | hc | hc | hc :
      h < 491520 ∨ (491520 ≤ h ∧ h < 573440) ∨ (573440 ≤ h ∧ h < 655360) ∨
      (655360 ≤ h ∧ h < 737280) ∨ (737280 ≤ h ∧ h < 819200) ∨ (819200 ≤ h ∧ h < 901120) := by omega
  · exact good_chunk 2 13 5 h5 h (by norm_num; omega) (by norm_num; omega)
  · exact good_chunk 2 13 6 h6 h (by norm_num; omega) (by norm_num; omega)
  · exact good_chunk 2 13 7 h7 h (by norm_num; omega) (by norm_num; omega)
  · exact good_chunk 2 13 8 h8 h (by norm_num; omega) (by norm_num; omega)
  · exact good_chunk 2 13 9 h9 h (by norm_num; omega) (by norm_num; omega)
  · exact good_chunk 2 13 10 h10 h (by norm_num; omega) (by norm_num; omega)

end WS

theorem OMA.solution : OMA.R_oeis_a246133_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R2.H1 :=
  fun p hp hlo hhi => WS.sum_inv_cube_ne_zero WS.good_range p hp hlo hhi
