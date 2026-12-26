import OMAStatements.S_mo_363103
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_363103

universe u v

lemma map_inv {R S : Type v} [CommRing R] [CommRing S] (f : R →+* S) (W : WModel R) :
    (W.map f).c₄ = f W.c₄ ∧ (W.map f).c₆ = f W.c₆ ∧ (W.map f).disc = f W.disc := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [WModel.map, WModel.c₄, WModel.c₆, WModel.disc, WModel.b₂, WModel.b₄, WModel.b₆,
      WModel.b₈, map_ofNat]

lemma descend {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]
    {A : I → Type v} [∀ i, CommRing (A i)] {L : Type v} [CommRing L]
    (tr : ∀ {i j : I}, i ≤ j → A i →+* A j)
    (tr_comp : ∀ {i j k} (hij : i ≤ j) (hjk : j ≤ k),
      (tr hjk).comp (tr hij) = tr (hij.trans hjk))
    (ι : ∀ i, A i →+* L)
    (ι_comm : ∀ {i j} (hij : i ≤ j), (ι j).comp (tr hij) = ι i)
    (surj : ∀ a : L, ∃ i : I, ∃ x : A i, ι i x = a)
    (ker_eq : ∀ (i : I) (x : A i), ι i x = 0 → ∃ (j : I) (hij : i ≤ j), tr hij x = 0)
    (i : I) (p q : A i) (a b : L) (h : a * ι i p + b * ι i q = 1) :
    ∃ (j : I) (hij : i ≤ j) (a' b' : A j), a' * tr hij p + b' * tr hij q = 1 := by
  have hc : ∀ {i j} (hij : i ≤ j) (x : A i), ι j (tr hij x) = ι i x :=
    fun hij x => DFunLike.congr_fun (ι_comm hij) x
  have ht : ∀ {i j k} (hij : i ≤ j) (hjk : j ≤ k) (x : A i),
      tr hjk (tr hij x) = tr (hij.trans hjk) x :=
    fun hij hjk x => DFunLike.congr_fun (tr_comp hij hjk) x
  obtain ⟨k, x, rfl⟩ := surj a
  obtain ⟨l, y, rfl⟩ := surj b
  obtain ⟨m, hkm, hlm⟩ := exists_ge_ge k l
  obtain ⟨n, him, hmn⟩ := exists_ge_ge i m
  obtain ⟨j, hnj, hj⟩ := ker_eq n
    (tr (hkm.trans hmn) x * tr him p + tr (hlm.trans hmn) y * tr him q - 1) (by
      simp only [map_sub, map_add, map_mul, map_one, hc, h, sub_self])
  refine ⟨j, him.trans hnj, tr hnj (tr (hkm.trans hmn) x), tr hnj (tr (hlm.trans hmn) y), ?_⟩
  rw [← ht him hnj p, ← ht him hnj q]
  simpa only [map_sub, map_add, map_mul, map_one, sub_eq_zero] using hj

end OMA_Helpers

open OMA.S_mo_363103 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_363103.main := by
  refine ⟨?_, fun R S _ _ f W => map_inv f W, ?_⟩
  · intro R _ W
    simp only [WModel.c₄, WModel.c₆, WModel.disc, WModel.b₂, WModel.b₄, WModel.b₆, WModel.b₈]
    ring
  · intro I _ _ _ D
    letI := D.instCR
    letI := D.instCRL
    have key := descend D.tr D.tr_comp D.ι D.ι_comm D.surj D.ker_eq
    have hc : ∀ {i j} (hij : i ≤ j) (x : D.A i), D.ι j (D.tr hij x) = D.ι i x :=
      fun hij x => DFunLike.congr_fun (D.ι_comm hij) x
    have ku : ∀ (i : I) (p : D.A i), IsUnit (D.ι i p) →
        ∃ (j : I) (hij : i ≤ j), IsUnit (D.tr hij p) := by
      intro i p hp
      obtain ⟨b, hb⟩ := hp.exists_left_inv
      obtain ⟨j, hij, a', b', h⟩ := key i p 0 b 0 (by rw [hb]; simp)
      exact ⟨j, hij, IsUnit.of_mul_eq_one_right a' (by simpa using h)⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨a, b, c, d, e⟩
      obtain ⟨i₁, a, rfl⟩ := D.surj a
      obtain ⟨i₂, b, rfl⟩ := D.surj b
      obtain ⟨i₃, c, rfl⟩ := D.surj c
      obtain ⟨i₄, d, rfl⟩ := D.surj d
      obtain ⟨i₅, e, rfl⟩ := D.surj e
      obtain ⟨j, h1, h2⟩ := exists_ge_ge i₁ i₂
      obtain ⟨k, h3, h4⟩ := exists_ge_ge i₃ i₄
      obtain ⟨l, h5, h6⟩ := exists_ge_ge j k
      obtain ⟨m, h7, h8⟩ := exists_ge_ge l i₅
      refine ⟨m, ⟨D.tr (h1.trans (h5.trans h7)) a, D.tr (h2.trans (h5.trans h7)) b,
        D.tr (h3.trans (h6.trans h7)) c, D.tr (h4.trans (h6.trans h7)) d, D.tr h8 e⟩, ?_⟩
      simp only [WModel.map, hc]
    · intro i W hW
      obtain ⟨j, hij, h⟩ := ku i _ hW
      exact ⟨j, hij, by rw [(map_inv (D.tr hij) W).2.2]; exact h⟩
    · rintro i W ⟨a, b, h⟩
      obtain ⟨j, hij, a', b', h'⟩ := key i _ _ a b h
      refine ⟨j, hij, a', b', ?_⟩
      rw [(map_inv (D.tr hij) W).2.2, (map_inv (D.tr hij) W).1]
      exact h'
    · intro n hn
      obtain ⟨i⟩ := (inferInstance : Nonempty I)
      obtain ⟨j, hij, h⟩ := ku i (n : D.A i) (by rw [map_natCast]; exact hn)
      exact ⟨j, by rwa [map_natCast] at h⟩
