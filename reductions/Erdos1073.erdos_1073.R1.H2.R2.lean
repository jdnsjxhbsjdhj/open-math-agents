import OMAReductions.R_Erdos1073_erdos_1073_R1

namespace OMA.R_Erdos1073_erdos_1073_R1_H2_R2

open Filter Asymptotics Set Nat

-- Count primes admitting a lift, independently of the number of witnesses.
-- Project onto one coordinate. The two other factors and the witness
-- are forgotten, and no primality or distinctness is imposed.
def H1 : Prop :=
  ∃ f : ℕ → ℝ, f =o[atTop] (1 : ℕ → ℝ) ∧
    ∀ x : ℕ, ((({p : ℕ | p < x ∧ p.Prime ∧ ∃ n : ℕ, n ! + 1 ≡ 0 [MOD p * p]} : Set ℕ)).ncard : ℝ) ≤ (x : ℝ) ^ f x

def H2 : Prop :=
  ∃ g : ℕ → ℝ, g =o[atTop] (1 : ℕ → ℝ) ∧
    ∀ x : ℕ, ((({a : ℕ | a < x ∧ 1 < a ∧ ∃ b c : ℕ, 1 < b ∧ 1 < c ∧ a*b*c < x ∧ ∃ n : ℕ, n ! + 1 ≡ 0 [MOD a*b*c]} : Set ℕ)).ncard : ℝ) ≤ (x : ℝ) ^ g x

def H3 : Prop :=
  ∀ u : ℕ, u.Composite →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ u = p*q) ∨
    (∃ a b c : ℕ, 1 < a ∧ 1 < b ∧ 1 < c ∧ u = a*b*c)

lemma splitComposite (u : ℕ) (h : u.Composite) :
    ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ u = a*b := by
  obtain ⟨a,b,ha,hb,he⟩ := (Nat.not_prime_iff_exists_mul_eq h.1).mp h.2
  refine ⟨a,b,?_,?_,he.symm⟩
  · by_contra! hn
    interval_cases a <;> simp at he <;> omega
  · by_contra! hn
    interval_cases b <;> simp at he <;> omega

theorem factorization : H3 := by
  intro u hu
  obtain ⟨a,b,ha,hb,rfl⟩ := splitComposite u hu
  by_cases pa : a.Prime
  · by_cases pb : b.Prime
    · exact Or.inl ⟨a,b,pa,pb,rfl⟩
    obtain ⟨c,d,hc,hd,rfl⟩ := splitComposite b ⟨hb,pb⟩
    exact Or.inr ⟨a,c,d,ha,hc,hd,(mul_assoc _ _ _).symm⟩
  obtain ⟨c,d,hc,hd,rfl⟩ := splitComposite a ⟨ha,pa⟩
  exact Or.inr ⟨c,d,b,hc,hd,hb,rfl⟩

lemma project (x a b c n : ℕ) (ha : 1 < a) (hb : 1 < b) (hc : 1 < c)
    (hx : a*b*c < x) (hm : n ! + 1 ≡ 0 [MOD a*b*c]) : a ∈ ({a : ℕ | a < x ∧ 1 < a ∧ ∃ b c : ℕ, 1 < b ∧ 1 < c ∧ a*b*c < x ∧ ∃ n : ℕ, n ! + 1 ≡ 0 [MOD a*b*c]} : Set ℕ) := by
  have hab : a ≤ a*b := Nat.le_mul_of_pos_right a (by omega)
  have habc : a*b ≤ a*b*c := Nat.le_mul_of_pos_right _ (by omega)
  exact ⟨by omega,ha,b,c,hb,hc,hx,n,hm⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos1073_erdos_1073_R1.H2 := by
  rintro ⟨f,hf,bf⟩ ⟨g,hg,bg⟩ splitU
  have tf : Tendsto f atTop (nhds 0) := by
    simpa using (Asymptotics.isLittleO_iff_tendsto (by intro x hx; norm_num at hx)).mp hf
  have tg : Tendsto g atTop (nhds 0) := by
    simpa using (Asymptotics.isLittleO_iff_tendsto (by intro x hx; norm_num at hx)).mp hg
  refine ⟨fun x => |f x| + |g x * 3| + 1 / Real.log (x : ℝ), ?_, ?_⟩
  · have ti : Tendsto (fun x : ℕ => (Real.log (x : ℝ))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    rw [Asymptotics.isLittleO_iff_tendsto]
    · simpa using (tf.abs.add (tg.mul_const 3).abs).add ti
    · intro x hx
      norm_num at hx
  intro x
  let S : Set ℕ := {u | u < x ∧ u.Composite ∧
    ¬ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ u = p*q) ∧
    ∃ n, n ! + 1 ≡ 0 [MOD u]}
  change (S.ncard : ℝ) ≤ _
  by_cases small : x < 2
  · have he : S = ∅ := Set.eq_empty_of_forall_notMem fun u hu => by
      have := hu.2.1.1
      have := hu.1
      omega
    rw [he, Set.ncard_empty, Nat.cast_zero]
    exact Real.rpow_nonneg (by positivity) _
  let A := ({p : ℕ | p < x ∧ p.Prime ∧ ∃ n : ℕ, n ! + 1 ≡ 0 [MOD p * p]} : Set ℕ)
  let B := ({a : ℕ | a < x ∧ 1 < a ∧ ∃ b c : ℕ, 1 < b ∧ 1 < c ∧ a*b*c < x ∧ ∃ n : ℕ, n ! + 1 ≡ 0 [MOD a*b*c]} : Set ℕ)
  have fa : A.Finite := (Set.finite_Iio x).subset fun _ h => h.1
  have fb : B.Finite := (Set.finite_Iio x).subset fun _ h => h.1
  let sq := fun p : ℕ => p*p
  let prod3 := fun t : ℕ × ℕ × ℕ => t.1*t.2.1*t.2.2
  have cover : S ⊆ sq '' A ∪ prod3 '' (B ×ˢ (B ×ˢ B)) := by
    rintro u ⟨hx,hu,hn,n,hm⟩
    rcases splitU u hu with ⟨p,q,hp,hq,rfl⟩ | ⟨a,b,c,ha,hb,hc,rfl⟩
    · have he : p = q := by
        by_contra h
        exact hn ⟨p,q,hp,hq,h,rfl⟩
      subst q
      exact Or.inl ⟨p,⟨lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hp.pos) hx,hp,n,hm⟩,rfl⟩
    · right
      refine ⟨(a,b,c),⟨project x a b c n ha hb hc hx hm, ?_, ?_⟩,rfl⟩
      · rw [mul_comm a b] at hx hm
        exact project x b a c n hb ha hc hx hm
      · rw [show a*b*c = c*a*b by ac_rfl] at hx hm
        exact project x c a b n hc ha hb hx hm
  have fp := fb.prod (fb.prod fb)
  have count : S.ncard ≤ A.ncard + B.ncard ^ 3 := by
    refine (Set.ncard_le_ncard cover ((fa.image sq).union (fp.image prod3))).trans ?_
    refine (Set.ncard_union_le _ _).trans (Nat.add_le_add (Set.ncard_image_le fa) ?_)
    refine (Set.ncard_image_le fp).trans ?_
    rw [Set.ncard_prod, Set.ncard_prod]
    exact le_of_eq (by ring)
  have hx : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have xp : (0 : ℝ) < x := by linarith
  let e := |f x| + |g x * 3|
  have hA : (A.ncard : ℝ) ≤ (x : ℝ) ^ e :=
    (bf x).trans (Real.rpow_le_rpow_of_exponent_le hx.le
      ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))))
  have hB : (B.ncard : ℝ)^3 ≤ (x : ℝ) ^ e := by
    calc
      _ ≤ ((x : ℝ) ^ g x)^3 := pow_le_pow_left₀ (by positivity) (bg x) _
      _ = (x : ℝ) ^ (g x * 3) := by rw [← Real.rpow_mul_natCast xp.le]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx.le
        ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))
  have shift : (x : ℝ) ^ (1 / Real.log (x : ℝ)) = Real.exp 1 := by
    rw [Real.rpow_def_of_pos xp, mul_one_div_cancel (Real.log_pos hx).ne']
  rw [Real.rpow_add xp, shift]
  calc
    _ ≤ (A.ncard : ℝ) + (B.ncard : ℝ)^3 := by exact_mod_cast count
    _ ≤ (x : ℝ)^e + (x : ℝ)^e := add_le_add hA hB
    _ ≤ _ := by
      rw [← mul_two]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (1 : ℝ)])
        (Real.rpow_nonneg xp.le _)

end OMA.R_Erdos1073_erdos_1073_R1_H2_R2
