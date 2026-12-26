import OMAStatements.S_mo_246819

open OMA.S_mo_246819

theorem OMA.solution : type_of% @OMA.S_mo_246819.main := by
  intro R _ cancel a b c u v w
  unfold mixed curv
  constructor
  · rintro ⟨h, k⟩
    constructor
    · apply sub_eq_zero.mp
      apply cancel
      rw [← h]
      noncomm_ring
    · apply cancel
      exact Eq.trans (by noncomm_ring : _ =
        ((a+u)*(b+v)-(b+v)*(a+u)-(c+w)) -
        ((a-u)*(b-v)-(b-v)*(a-u)-(c-w))) (sub_eq_zero.mpr k)
  · rintro ⟨h, k⟩
    constructor
    · calc
        _ = (a*b-b*a-c-(u*v-v*u)) + (a*b-b*a-c-(u*v-v*u)) := by noncomm_ring
        _ = 0 := by rw [h, sub_self, zero_add]
    · apply sub_eq_zero.mp
      calc
        _ = (a*v-v*a+u*b-b*u-w) + (a*v-v*a+u*b-b*u-w) := by noncomm_ring
        _ = 0 := by rw [k, zero_add]
