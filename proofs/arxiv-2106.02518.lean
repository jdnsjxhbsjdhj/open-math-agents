import OMAStatements.S_arxiv_2106_02518
import Mathlib

-- ID: arxiv-2106.02518
-- UTC: 2026-12-22T18:42:29Z
-- SHA: 11a5c934473110dcf2629b93e6018886900e22cd
-- Model: GPT-6

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_02518.main := by
  introv _ _ hi hq he _ hA hC
  have := Module.Finite.of_exact he hq
  have lp j := Module.End.commute_pow_left_of_commute (hA j)
  have rp j := Module.End.commute_pow_left_of_commute (hC j)
  simp [LinearMap.ext_iff] at hA hC lp rp
  refine ⟨fun ⟨hb, hn⟩ => ⟨⟨fun j hj => ⟨?a, LinearMap.surjective_of_injective ?a⟩,
      fun j hj => (hn j hj).imp fun n e => LinearMap.ext fun x => hi (by simp [← lp, e])⟩,
    fun j hj => ⟨LinearMap.injective_iff_surjective.2 ?c, ?c⟩,
    fun j hj => (hn j hj).imp fun n e => LinearMap.ext (hq.forall.2 fun x => by simp [rp, e])⟩,
    fun ⟨⟨ha, han⟩, hc, hcn⟩ => ⟨fun j hj => ⟨?b, LinearMap.surjective_of_injective ?b⟩,
      fun j hj => ?_⟩⟩
  · exact fun x y h => hi ((hb j hj).1 (by simp [hA, h]))
  · exact hq.forall.2 ((hb j hj).2.forall.2 fun x => ⟨q x, hC j x⟩)
  · exact (injective_iff_map_eq_zero _).2 fun x h => by
      obtain ⟨u, rfl⟩ := (he x).1 ((hc j hj).1 (by simp [hC, h]))
      simp [((ha j hj).1 (hi (by simp [← hA, h])) : u = 0)]
  · obtain ⟨m, hm⟩ := han j hj
    obtain ⟨n, hn⟩ := hcn j hj
    refine ⟨m + n, LinearMap.ext fun x => ?_⟩
    obtain ⟨u, hu⟩ := (he ((B j ^ n) x)).1 (by simp [← rp, hn])
    simp [pow_add, ← hu, lp, hm]
