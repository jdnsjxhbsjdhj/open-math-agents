import OMAStatements.S_mo_499251
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_499251 OMA.S_mo_499251.CA

variable {A : Type} [CA A]

theorem p0_pair (x y : A) : p0 (pair x y) = x := by
  simp only [p0, pair, app_S, app_K]

theorem p1_pair (x y : A) : p1 (pair x y) = y := by
  simp only [p1, pair, app_S, app_K]

theorem noEx (s : Shape) : NoEx (rzShape s) := by
  induction s with
  | atom => trivial
  | and a b iha ihb => exact ⟨iha, ihb⟩
  | imp a b iha ihb => exact ⟨iha, ihb⟩
  | all a ih => exact ih
  | ex a ih => exact ih

theorem key (s : Shape) : ∃ j : A, ∀ (p : Fm A s) (x : A),
    (OMA.S_mo_499251.Real p x → OMA.S_mo_499251.Real (rz p x) j) ∧
    (∀ d, OMA.S_mo_499251.Real (rz p x) d → OMA.S_mo_499251.Real p x) := by
  induction s with
  | atom =>
    refine ⟨K, fun p x => ?_⟩
    cases p with
    | atom P => exact ⟨fun h => h, fun d h => h⟩
  | and a b iha ihb =>
    obtain ⟨ja, ha⟩ := iha
    obtain ⟨jb, hb⟩ := ihb
    refine ⟨pair ja jb, fun p x => ?_⟩
    cases p with
    | and p q =>
      simp only [rz, OMA.S_mo_499251.Real, p0_pair, p1_pair]
      exact ⟨fun h => ⟨(ha p _).1 h.1, (hb q _).1 h.2⟩,
        fun d h => ⟨(ha p _).2 _ h.1, (hb q _).2 _ h.2⟩⟩
  | imp a b iha ihb =>
    obtain ⟨ja, ha⟩ := iha
    obtain ⟨jb, hb⟩ := ihb
    refine ⟨app K (app K jb), fun p x => ?_⟩
    cases p with
    | imp p q =>
      simp only [rz, OMA.S_mo_499251.Real, app_K]
      exact ⟨fun h y d hd => (hb q _).1 (h y ((ha p y).2 d hd)),
        fun d h y hy => (hb q _).2 _ (h y ja ((ha p y).1 hy))⟩
  | all a ih =>
    obtain ⟨j, hj⟩ := ih
    refine ⟨app K j, fun p x => ?_⟩
    cases p with
    | all f =>
      simp only [rz, OMA.S_mo_499251.Real, app_K]
      exact ⟨fun h z => (hj (f z) _).1 (h z), fun d h z => (hj (f z) _).2 _ (h z)⟩
  | ex a ih =>
    obtain ⟨j, hj⟩ := ih
    refine ⟨j, fun p x => ?_⟩
    cases p with
    | ex f => exact hj (f (p0 x)) (p1 x)

theorem fix (h : A) : ∃ z : A, z = app h z := by
  let w : A := app (app S (app K h)) (app (app S (app (app S K) K)) (app (app S K) K))
  refine ⟨app w w, ?_⟩
  have : ∀ v : A, app w v = app h (app v v) := fun v => by
    simp only [w, app_S, app_K]
  exact this w

end OMA_Helpers

open OMA.S_mo_499251 OMA.S_mo_499251.CA OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_499251.main := by
  intro A _
  refine ⟨noEx, fun s => ?_, fun s => ?_, fun s p => ?_, ?_⟩
  · obtain ⟨j, hj⟩ := key (A := A) s
    exact ⟨j, fun p x d h => (hj p x).1 ((hj p x).2 d h)⟩
  · obtain ⟨j, hj⟩ := key (A := A) s
    refine ⟨app (app S (app (app S (app K S))
      (app (app S (app K (app S (app (app S K) K)))) K))) (app K (app K j)),
      app (app S (app (app S K) K)) (app K K), fun p => ⟨fun e he => ?_, fun d hd => ?_⟩⟩
    · have : app (app (app S (app (app S (app K S))
          (app (app S (app K (app S (app (app S K) K)))) K))) (app K (app K j))) e
          = pair e j := by
        simp only [pair, app_S, app_K]
      rw [this]
      simp only [OMA.S_mo_499251.Real, p0_pair, p1_pair]
      exact (hj p e).1 he
    · have : app (app (app S (app (app S K) K)) (app K K)) d = p0 d := by
        simp only [p0, app_S, app_K]
      rw [this]
      simp only [OMA.S_mo_499251.Real] at hd
      exact (hj p _).2 _ hd
  · obtain ⟨j, hj⟩ := key (A := A) s
    exact ⟨fun ⟨e, he⟩ => ⟨e, j, (hj p e).1 he⟩, fun ⟨x, d, h⟩ => ⟨x, (hj p x).2 d h⟩⟩
  · rintro ⟨a, b, hab⟩ ⟨dec, hdec⟩
    obtain ⟨z, hz⟩ := fix (app (app S (app (app S (app (app S dec) (app K a))) (app K b))) (app K a))
    simp only [app_S, app_K] at hz
    rcases hdec z a with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2, app_K] at hz
      exact hab (h1.symm.trans hz)
    · rw [h2] at hz
      simp only [app_S, app_K] at hz
      exact h1 hz
