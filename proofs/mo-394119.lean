import OMAStatements.S_mo_394119

open OMA.S_mo_394119

namespace OMA.P_mo_394119

private theorem pullBij (A : Type) [Zero A] : Function.Bijective (pull (A := A)) := by
  constructor
  · intro a b h
    exact congrArg (fun s : PSections A => s.left 0) h
  · rintro ⟨l, r, hn, hp, he⟩
    refine ⟨l 0, ?_⟩
    have hl : (fun j : ℤ => if j = 0 then l 0 else 0) = l := by
      funext j
      rcases lt_trichotomy j 0 with h | h | h
      · rw [if_neg (ne_of_lt h), hn j h]
      · subst j
        rfl
      · rw [if_neg (ne_of_gt h), he j, hp j h]
    have hr : (fun j : ℤ => if j = 0 then l 0 else 0) = r :=
      hl.trans (funext he)
    unfold pull
    congr 1

private theorem twiceBij (A : Type) [Zero A] : Function.Bijective (twice (A := A)) :=
  (pullBij (PSections A)).comp (pullBij A)

end OMA.P_mo_394119

open OMA.P_mo_394119

theorem OMA.solution : type_of% @OMA.S_mo_394119.main := by
  refine ⟨?_, by decide, pullBij, twiceBij, ?_⟩
  · constructor
    rw [isUnit_iff_ne_zero]
    norm_num [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  · rintro ⟨u, v, h⟩
    have he := (twiceBij (ℚ × ℚ)).injective (h (-1))
    have bad := congrArg Prod.snd he
    norm_num [infinityChart, finiteChart, eta] at bad
