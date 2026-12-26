import OMAStatements.S_mo_110844
import Mathlib.Tactic.Linarith

-- Credit: @pankajarm

open OMA.S_mo_110844

namespace OMA.P_mo_110844

lemma no_hodge {d e : ℤ} (hd : 0 < d) (he : 0 ≤ e) : ¬ hodge d e := by
  rintro ⟨u, v, hu, hv, h⟩
  have hzero : v * u + (-u) * v = 0 := by ring
  have hpos : 0 < v ^ 2 * d := mul_pos (pow_pos hv _) hd
  have hnonneg : 0 ≤ (-u) ^ 2 * e := mul_nonneg (sq_nonneg _) he
  exact (not_lt_of_ge (h v (-u) hzero)) (add_pos_of_pos_of_nonneg hpos hnonneg)

end OMA.P_mo_110844

open OMA.P_mo_110844

theorem OMA.solution : type_of% @OMA.S_mo_110844.main := by
  classical
  intro I _ d G _ H s K Y _ q hd hsum hh hfin hcover hout hsq hcos hcomm hsur hker
  obtain ⟨i, hi⟩ : ∃ i, 0 < d i := by
    by_contra! hall
    exact (not_le_of_gt hsum) (Finset.sum_nonpos fun j _ => hall j)
  have heq (j : I) : i = j := by
    by_contra hne
    exact no_hodge hi (hd j) (hh i j hne)
  have htop : K i = ⊤ := by
    have hf := hfin i hi
    apply Subgroup.index_eq_one.mp
    have hn := hf.index_ne_zero
    by_contra hne
    have hlt : 1 < (K i).index := by omega
    have hcast : (1 : ℤ) < ((K i).index : ℤ) := by exact_mod_cast hlt
    exact no_hodge hi (mul_nonneg (sub_nonneg.mpr hcast.le) (hd i)) (hcover i hf hlt)
  refine ⟨fun j => heq j ▸ htop, ?_, ?_⟩
  let t := s i
  have ht : t * t = 1 := hsq i
  have hinv : t⁻¹ = t := (eq_inv_of_mul_eq_one_left ht).symm
  have hc (g : G) (hg : g ∈ H) : g * t = t * g := by
    exact hcomm i ⟨g, hg⟩ (by rw [htop]; exact Subgroup.mem_top _)
  have hcentral (g : G) : g * t = t * g := by
    rcases hcos i g with hg | hg
    · exact hc g hg
    · change g * t ∈ H at hg
      have h := hc (g * t) hg
      calc
        g * t = ((g * t) * t) * t := by simp [mul_assoc, ht]
        _ = (t * (g * t)) * t := by rw [h]
        _ = t * g := by simp [mul_assoc, ht]
  let N : Subgroup G :=
    { carrier := {g | g = 1 ∨ g = t}
      one_mem' := Or.inl rfl
      mul_mem' := by
        intro a b ha hb
        change a = 1 ∨ a = t at ha
        change b = 1 ∨ b = t at hb
        change a * b = 1 ∨ a * b = t
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [ht]
      inv_mem' := by
        intro a ha
        change a = 1 ∨ a = t at ha
        change a⁻¹ = 1 ∨ a⁻¹ = t
        rcases ha with rfl | rfl <;> simp [hinv] }
  haveI : N.Normal := by
    constructor
    intro a ha g
    change a = 1 ∨ a = t at ha
    change g * a * g⁻¹ = 1 ∨ g * a * g⁻¹ = t
    rcases ha with rfl | rfl
    · simp
    · exact Or.inr (by rw [hcentral g, mul_assoc, mul_inv_cancel, mul_one])
  have hle : q.ker ≤ N := by
    rw [hker]
    apply Subgroup.normalClosure_le_normal
    rintro a ⟨j, rfl⟩
    exact Or.inr (congrArg s (heq j).symm)
  · intro a b hab
    change q (a : G) = q (b : G) at hab
    have hm := hle ((q.div_mem_ker_iff).mpr hab)
    change (a : G) / (b : G) = 1 ∨ (a : G) / (b : G) = t at hm
    rcases hm with hm | hm
    · exact Subtype.ext (div_eq_one.mp hm)
    · have hdmem := H.div_mem a.property b.property
      rw [hm] at hdmem
      exact (hout i hdmem).elim
  · intro y
    obtain ⟨g, rfl⟩ := hsur y
    rcases hcos i g with hg | hg
    · exact ⟨⟨g, hg⟩, rfl⟩
    · refine ⟨⟨g * s i, hg⟩, ?_⟩
      have hs : s i ∈ q.ker := by
        rw [hker]
        exact Subgroup.subset_normalClosure ⟨i, rfl⟩
      change q (g * s i) = q g
      change q (s i) = 1 at hs
      rw [map_mul, hs, mul_one]
