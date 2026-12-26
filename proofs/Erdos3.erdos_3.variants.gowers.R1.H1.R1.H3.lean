import OMAReductions.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1

/-!
Progression counts in the quantitative Szemerédi reduction #361890.
The diagonal in A competes with the rectangle of starts up to N/2
and differences up to N/(2k) in the interval. This part is elementary.
The larger density argument is based on Leng, Sah and Sawhney,
https://arxiv.org/abs/2402.17995.
-/

open Finset
open scoped Classical

-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/361890
private theorem no_positive_progression {A : Finset ℕ} {k a d : ℕ}
    (hfree : (A : Set ℕ).IsAPOfLengthFree k) (hk : 2 ≤ k) (hd : 0 < d)
    (hmem : ∀ i < k, a + i * d ∈ A) : False := by
  let T := (range k).image (fun i : ℕ => a + i * d)
  have hinj : Function.Injective (fun i : ℕ => a + i * d) := fun i j he =>
    Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel he)
  have hcard : T.card = k := by simp only [T, card_image_of_injective _ hinj, card_range]
  have hsubset : (T : Set ℕ) ⊆ A := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact hmem i (mem_range.mp hi)
  have hp : (T : Set ℕ).IsAPOfLength k := by
    refine ⟨a, d, ?_, ?_⟩
    · rw [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard, hcard]
    · ext x
      constructor
      · intro hx
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
        exact ⟨i, by exact_mod_cast (mem_range.mp hi), by simp⟩
      · rintro ⟨i, hi, rfl⟩
        exact mem_image.mpr ⟨i, mem_range.mpr (by exact_mod_cast hi), by simp⟩
  have h : k ≤ 1 := by exact_mod_cast hfree (T : Set ℕ) hsubset hp
  omega

private theorem compare_model {a b u n k : ℕ} (hk : 2 ≤ k) (hn : 2*k ≤ n)
    (ha : a ≤ u) (hb : n*n ≤ 6*k*b)
    (h : 128 * (k:ℝ) ≤ n * ((u:ℝ)/n) ^ (k-1)) :
    ((u:ℝ)/n)^k / (128 * (k:ℝ)) ≤
    |(a:ℝ) / ((n:ℝ)+1)^2 - ((u:ℝ)/n)^k * b / ((n:ℝ)+1)^2| := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hn0 : 0 < (n:ℝ) := by linarith
  let δ := (u:ℝ)/n
  have he : δ * n = (u:ℝ) := div_mul_cancel₀ _ hn0.ne'
  have hd : 0 ≤ δ ^ k := by unfold δ; positivity
  have h1 : 128 * (k:ℝ) * a ≤ (n:ℝ)^2 * δ^k := by
    calc
      _ ≤ 128 * (k:ℝ) * u := by gcongr
      _ ≤ (n * δ^(k-1)) * u := mul_le_mul_of_nonneg_right h (by positivity)
      _ = _ := by
        conv_rhs => rw [show δ^k = δ^(k-1)*δ by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]]
        linear_combination -(n:ℝ) * δ^(k-1) * he
  have h2 : ((n:ℝ)+1)^2 + (n:ℝ)^2 ≤ 128 * (k:ℝ) * b := by
    have hb' : (n:ℝ)*n ≤ 6*(k:ℝ)*b := by exact_mod_cast hb
    nlinarith [sq_nonneg ((n:ℝ)-1), show (0:ℝ) ≤ (k:ℝ)*b by positivity]
  refine le_trans ?_ (neg_le_abs _)
  rw [← sub_div, ← neg_div, neg_sub, div_le_div_iff₀ (by positivity) (by positivity)]
  change δ^k * ((n:ℝ)+1)^2 ≤ (δ^k * (b:ℝ) - (a:ℝ)) * (128 * (k:ℝ))
  linear_combination h1 + δ^k * h2

theorem OMA.solution : OMA.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1.H3 := by
  intro N k A hk hN hsub hfree count δ total hδ
  have ha : count A ≤ A.card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro p hp
      simpa using (mem_filter.mp hp).2 0 (by omega)
    · have zero : ∀ p ∈ ((range (N+1) ×ˢ range (N+1)).filter
          (fun p => ∀ i < k, p.1+i*p.2 ∈ A)), p.2 = 0 := by
        intro p hp
        by_contra h
        exact no_positive_progression hfree hk (Nat.pos_of_ne_zero h) (mem_filter.mp hp).2
      intro p hp q hq he
      exact Prod.ext he ((zero p hp).trans (zero q hq).symm)
  have hk0 : 0 < 2*k := by omega
  let r := N / (2*k)
  have hr : r * (2*k) ≤ N := Nat.div_mul_le_self _ _
  have hrr : N < (r+1)*(2*k) := (Nat.div_lt_iff_lt_mul hk0).mp (by exact Nat.lt_succ_self r)
  have hb : (N/2)*(r+1) ≤ count (Icc 1 N) := by
    have hbox : (Icc 1 (N/2) ×ˢ range (r+1)) ⊆
        ((range (N+1) ×ˢ range (N+1)).filter
          (fun p => ∀ i < k, p.1+i*p.2 ∈ Icc 1 N)) := by
      rintro ⟨a,d⟩ h
      simp only [mem_product, mem_Icc, mem_range] at h
      obtain ⟨⟨ha1,ha2⟩,hd⟩ := h
      have hrN : r ≤ N := Nat.div_le_self _ _
      simp only [mem_filter,mem_product,mem_range,mem_Icc]
      refine ⟨⟨by omega,by omega⟩,?_⟩
      intro i hi
      have bound := Nat.mul_le_mul hi.le (show d ≤ r by omega)
      rw [show r*(2*k) = 2*(k*r) by ring] at hr
      omega
    have hc := Finset.card_le_card hbox
    simpa only [card_product,Nat.card_Icc,card_range,Nat.add_sub_cancel] using hc
  have hcount : N*N ≤ 6*k*count (Icc 1 N) := by
    calc
      _ ≤ (3*(N/2))*((r+1)*(2*k)) := Nat.mul_le_mul (by omega) hrr.le
      _ = 6*k*((N/2)*(r+1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hb
  exact compare_model hk hN ha hcount hδ
