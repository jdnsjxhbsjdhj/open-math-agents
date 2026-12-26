import OMAStatements.S_mo_39789
open Filter Set Uniformity UniformSpace Dynamics ExpGrowth OMA.S_mo_39789
open scoped SetRel ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_39789.main := by
  intro X G _ _ T a c U B s ent square small ends inj
  refine le_trans ?_ (netEntropyEntourage_le_coverEntropy T univ ent)
  apply expGrowthSup_eventually_monotone
  filter_upwards [eventually_gt_atTop 0] with n hn
  have net : IsDynNetIn T univ U n (s n : Set X) := by
    refine ⟨subset_univ _, ?_⟩
    intro x hx y hy ne
    apply Set.disjoint_left.mpr
    intro z zx zy
    have close (k : ℕ) (hk : k < n) : Near U (T^[k] x) (T^[k] y) :=
      ⟨T^[k] z, mem_ball_dynEntourage.mp zx k hk, mem_ball_dynEntourage.mp zy k hk⟩
    have chain (k : ℕ) (hk : k < n) :
        word T a x k * c (T^[k] x) (T^[k] y) = c x y * word T a y k := by
      induction k with
      | zero => simp [word]
      | succ k ih =>
        have prev := Nat.lt_of_succ_lt hk
        have nxt := close (k+1) hk
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at nxt
        rw [word, word, Function.iterate_succ_apply', Function.iterate_succ_apply',
          mul_assoc, square _ _ (close k prev) nxt, ← mul_assoc, ih prev, mul_assoc]
    obtain ⟨x₀,x₁⟩ := ends n x hx
    obtain ⟨y₀,y₁⟩ := ends n y hy
    have last : n-1 < n := Nat.sub_lt hn (by decide)
    have h := chain (n-1) last
    rw [small _ x₁ _ y₁ (close _ last), small _ x₀ _ y₀ (close 0 hn), one_mul, mul_one] at h
    exact ne (inj n hx hy h)
  simpa using ENat.toENNReal_mono net.card_le_netMaxcard
