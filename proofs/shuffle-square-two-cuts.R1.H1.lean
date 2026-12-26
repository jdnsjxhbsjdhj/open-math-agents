import OMAReductions.R_shuffle_square_two_cuts_R1
import Mathlib

namespace OMA.P_shuffle_square_two_cuts_R1_H1

open OMA.S_shuffle_square_two_cuts
open OMA.R_shuffle_square_two_cuts_R1

private def CutSS (w : List (Fin 2)) : Prop :=
  ∃ a b c : List (Fin 2), w = a ++ b ++ c ∧
    (IsShuffleSquare (b ++ a ++ c) ∨
     IsShuffleSquare (a ++ c ++ b) ∨
     IsShuffleSquare (c ++ b ++ a))

private lemma cutSS_to_goal {w : List (Fin 2)} (h : CutSS w) :
    ∃ a b c : List (Fin 2), w = a ++ b ++ c ∧
    ∃ u v : List (Fin 2 × Bool),
      ((u.map Prod.fst = b ++ a ∧ v.map Prod.fst = c) ∨
       (u.map Prod.fst = a ∧ v.map Prod.fst = c ++ b) ∨
       (u.map Prod.fst = c ∧ v.map Prod.fst = b ++ a)) ∧
      ∃ t q r : List (Fin 2),
        (u.filter Prod.snd).map Prod.fst = t ++ q ∧
        (u.filter (fun p => !p.2)).map Prod.fst = t ∧
        (v.filter Prod.snd).map Prod.fst = r ∧
        (v.filter (fun p => !p.2)).map Prod.fst = q ++ r := by
  obtain ⟨a, b, c, hw, hs⟩ := h
  refine ⟨a, b, c, hw, ?_⟩
  rcases hs with h1 | h2 | h3
  · obtain ⟨u, v, hu, hv, hj⟩ := (join_iff (b ++ a) c).mp h1
    exact ⟨u, v, Or.inl ⟨hu, hv⟩, hj⟩
  · have h2' : IsShuffleSquare (a ++ (c ++ b)) := by simpa [List.append_assoc] using h2
    obtain ⟨u, v, hu, hv, hj⟩ := (join_iff a (c ++ b)).mp h2'
    exact ⟨u, v, Or.inr (Or.inl ⟨hu, hv⟩), hj⟩
  · have h3' : IsShuffleSquare (c ++ (b ++ a)) := by simpa [List.append_assoc] using h3
    obtain ⟨u, v, hu, hv, hj⟩ := (join_iff c (b ++ a)).mp h3'
    exact ⟨u, v, Or.inr (Or.inr ⟨hu, hv⟩), hj⟩

private def flip2 (d : Fin 2) : Fin 2 := 1 - d

private lemma flip2_invol (d : Fin 2) : flip2 (flip2 d) = d := by
  fin_cases d <;> rfl

private lemma flip2_ne (d : Fin 2) : flip2 d ≠ d := by
  fin_cases d <;> decide

private lemma fin2_eq_or_flip (d x : Fin 2) : x = d ∨ x = flip2 d := by
  fin_cases d <;> fin_cases x <;> simp [flip2]

private lemma shuf_sq_map_flip {w : List (Fin 2)} (h : IsShuffleSquare w) :
    IsShuffleSquare (w.map flip2) := by
  rw [tagged_iff] at h ⊢
  obtain ⟨z, rfl, he⟩ := h
  refine ⟨z.map (fun p => (flip2 p.1, p.2)), ?_, ?_⟩
  · simp [List.map_map, Function.comp_def]
  · have hmap : ∀ (f : Bool → Bool),
        ((z.map (fun p => (flip2 p.1, p.2))).filter (fun p => f p.2)).map Prod.fst =
        ((z.filter (fun p => f p.2)).map Prod.fst).map flip2 := by
      intro f
      simp [List.filter_map, List.map_map, Function.comp_def]
    exact (hmap id).trans ((congrArg (List.map flip2) he).trans (hmap not).symm)

private lemma cutSS_map_flip {w : List (Fin 2)} (h : CutSS (w.map flip2)) : CutSS w := by
  obtain ⟨a, b, c, hw, hs⟩ := h
  have hw' : w = a.map flip2 ++ b.map flip2 ++ c.map flip2 := by
    have := congrArg (List.map flip2) hw
    simp [List.map_map, Function.comp_def, flip2_invol, List.append_assoc] at this
    simpa [List.append_assoc] using this
  refine ⟨a.map flip2, b.map flip2, c.map flip2, hw', ?_⟩
  rcases hs with h1 | h2 | h3
  · exact Or.inl (by simpa [List.map_append] using shuf_sq_map_flip h1)
  · exact Or.inr (Or.inl (by simpa [List.map_append] using shuf_sq_map_flip h2))
  · exact Or.inr (Or.inr (by simpa [List.map_append] using shuf_sq_map_flip h3))

private lemma count_map_flip (w : List (Fin 2)) (d : Fin 2) :
    (w.map flip2).count (flip2 d) = w.count d := by
  induction w with
  | nil => simp
  | cons x w ih =>
    simp only [List.map_cons, List.count_cons, ih]
    fin_cases d <;> fin_cases x <;> simp [flip2]

private lemma shuf_sq_of_tags (z : List (Fin 2 × Bool)) (w : List (Fin 2))
    (hw : z.map Prod.fst = w)
    (he : (z.filter Prod.snd).map Prod.fst = (z.filter (fun p => !p.2)).map Prod.fst) :
    IsShuffleSquare w :=
  (tagged_iff w).mpr ⟨z, hw, he⟩

private def repT (k : ℕ) (d : Fin 2) : List (Fin 2 × Bool) :=
  List.replicate k (d, true)

private def repF (k : ℕ) (d : Fin 2) : List (Fin 2 × Bool) :=
  List.replicate k (d, false)

@[simp] private lemma map_fst_repT (k : ℕ) (d : Fin 2) :
    (repT k d).map Prod.fst = List.replicate k d := by
  simp [repT]

@[simp] private lemma map_fst_repF (k : ℕ) (d : Fin 2) :
    (repF k d).map Prod.fst = List.replicate k d := by
  simp [repF]

@[simp] private lemma filter_snd_repT (k : ℕ) (d : Fin 2) :
    (repT k d).filter Prod.snd = repT k d := by
  simp [repT, List.filter_replicate]

@[simp] private lemma filter_snd_repF (k : ℕ) (d : Fin 2) :
    (repF k d).filter Prod.snd = [] := by
  simp [repF, List.filter_replicate]

@[simp] private lemma filter_nsnd_repT (k : ℕ) (d : Fin 2) :
    (repT k d).filter (fun p => !p.2) = [] := by
  simp [repT, List.filter_replicate]

@[simp] private lemma filter_nsnd_repF (k : ℕ) (d : Fin 2) :
    (repF k d).filter (fun p => !p.2) = repF k d := by
  simp [repF, List.filter_replicate]

private lemma rep_add (a b : ℕ) (d : Fin 2) :
    List.replicate a d ++ List.replicate b d = List.replicate (a + b) d :=
  (List.replicate_add a b d).symm

private lemma rep_add_cons (a b : ℕ) (d : Fin 2) (t : List (Fin 2)) :
    List.replicate a d ++ (List.replicate b d ++ t) = List.replicate (a + b) d ++ t := by
  rw [← List.append_assoc, rep_add]

private lemma shuf_sq_c1 (d : Fin 2) (A B C D E F n m : ℕ)
    (hA : A + C + E = 2 * n) (hB : B + D + F = 2 * m)
    (hEC : E ≤ C) (hCn : C ≤ n) (hBD : B ≤ D) (hDm : D ≤ m) :
    IsShuffleSquare (
      List.replicate A d ++ List.replicate B (flip2 d) ++
      List.replicate C d ++ List.replicate D (flip2 d) ++
      List.replicate E d ++ List.replicate F (flip2 d)) := by
  let e := flip2 d
  let z :=
    repT (n - E) d ++ repF (n - C) d ++
    repT B e ++
    repF (C - E) d ++ repT E d ++
    repF B e ++ repT (D - B) e ++
    repF E d ++
    repT (m - D) e ++ repF (m - B) e
  refine shuf_sq_of_tags z _ ?_ ?_
  · dsimp only [z]
    simp only [List.map_append, map_fst_repT, map_fst_repF, List.append_assoc, rep_add, rep_add_cons]
    have e1 : n - E + (n - C) = A := by omega
    have e2 : C - E + E = C := by omega
    have e3 : B + (D - B) = D := by omega
    have e4 : m - D + (m - B) = F := by omega
    simp only [e1, e2, e3, e4, e]
  · dsimp only [z]
    simp only [List.filter_append, List.map_append, filter_snd_repT, filter_snd_repF,
      filter_nsnd_repT, filter_nsnd_repF, map_fst_repT, map_fst_repF,
      List.append_nil, List.nil_append, List.append_assoc, rep_add, rep_add_cons]
    have e1 : D - B + (m - D) = m - B := by omega
    have e2 : n - C + (C - E) = n - E := by omega
    simp only [e1, e2]

private lemma shuf_sq_c3 (d : Fin 2) (A B C D E F n m : ℕ)
    (hA : A + C + E = 2 * n) (hB : B + D + F = 2 * m)
    (hnA : n ≤ A) (hmF : m ≤ F) :
    IsShuffleSquare (
      List.replicate A d ++ List.replicate B (flip2 d) ++
      List.replicate C d ++ List.replicate D (flip2 d) ++
      List.replicate E d ++ List.replicate F (flip2 d)) := by
  let e := flip2 d
  let z :=
    repT n d ++ repF (A - n) d ++
    repT B e ++ repF C d ++ repT D e ++ repF E d ++
    repT (F - m) e ++ repF m e
  refine shuf_sq_of_tags z _ ?_ ?_
  · dsimp only [z]
    simp only [List.map_append, map_fst_repT, map_fst_repF, List.append_assoc, rep_add, rep_add_cons]
    have e1 : n + (A - n) = A := by omega
    have e2 : F - m + m = F := by omega
    simp only [e1, e2, e]
  · dsimp only [z]
    simp only [List.filter_append, List.map_append, filter_snd_repT, filter_snd_repF,
      filter_nsnd_repT, filter_nsnd_repF, map_fst_repT, map_fst_repF,
      List.append_nil, List.nil_append, List.append_assoc, rep_add, rep_add_cons]
    have e1 : B + (D + (F - m)) = m := by omega
    have e2 : A - n + (C + E) = n := by omega
    simp only [e1, e2]

private lemma split_count_eq (d : Fin 2) :
    ∀ (s : List (Fin 2)) (j : ℕ), j ≤ s.count d →
      ∃ x y : List (Fin 2), s = x ++ y ∧ x.count d = j
  | [], 0, _ => ⟨[], [], rfl, rfl⟩
  | [], j + 1, h => by simp at h
  | a :: s, 0, _ => ⟨[], a :: s, rfl, rfl⟩
  | a :: s, j + 1, h => by
    by_cases ha : a = d
    · subst ha
      have hj : j ≤ s.count a := by
        simpa [List.count_cons_self] using h
      obtain ⟨x, y, hs, hx⟩ := split_count_eq a s j hj
      exact ⟨a :: x, y, by simp [hs], by simp [List.count_cons_self, hx]⟩
    · have hj : j + 1 ≤ s.count d := by
        simpa [List.count_cons, ha] using h
      obtain ⟨x, y, hs, hx⟩ := split_count_eq d s (j + 1) hj
      exact ⟨a :: x, y, by simp [hs], by simp [List.count_cons, ha, hx]⟩

private lemma filter_tag_eq (d : Fin 2) (s : List (Fin 2)) :
    ((s.map (fun e => (e, decide (e = d)))).filter Prod.snd).map Prod.fst =
      List.replicate (s.count d) d := by
  induction s with
  | nil => simp
  | cons a s ih =>
    by_cases ha : a = d
    · subst ha
      simp [List.count_cons_self, List.replicate_succ, ih]
    · simp [List.count_cons, ha, ih]

private lemma filter_tag_ne (d : Fin 2) (s : List (Fin 2)) :
    ((s.map (fun e => (e, decide (e = d)))).filter (fun p => !p.2)).map Prod.fst =
      List.replicate (s.count (flip2 d)) (flip2 d) := by
  induction s with
  | nil => simp
  | cons a s ih =>
    rcases fin2_eq_or_flip d a with rfl | rfl
    · simp [List.count_cons, (flip2_ne a).symm, ih]
    · simp [List.count_cons_self, List.replicate_succ, flip2_ne, ih]

private lemma half_B_zero {w l r : List (Fin 2)} {k : ℕ}
    (he0 : Even (w.count 0)) (he1 : Even (w.count 1))
    (hw : w = l ++ List.replicate k 0 ++ r)
    (hle : w.count 0 ≤ 2 * k) : CutSS w := by
  obtain ⟨n, hn⟩ := he0
  obtain ⟨m, hm⟩ := he1
  have hw0 : w.count 0 = l.count 0 + k + r.count 0 := by
    rw [hw]; simp [List.count_append, List.count_replicate, Nat.add_assoc]
  have hw1 : w.count 1 = l.count 1 + r.count 1 := by
    rw [hw]; simp [List.count_append, List.count_replicate]
  let s := r ++ l
  have hs0 : s.count 0 = l.count 0 + r.count 0 := by simp [s, List.count_append, Nat.add_comm]
  have hs1 : s.count 1 = 2 * m := by
    simp only [s, List.count_append]
    omega
  obtain ⟨x, y, hsxy, hx1⟩ := split_count_eq 1 s m (by omega)
  have hy1 : y.count 1 = m := by
    have : s.count 1 = x.count 1 + y.count 1 := by rw [hsxy, List.count_append]
    omega
  have hxy0 : x.count 0 + y.count 0 = s.count 0 := by rw [hsxy, List.count_append]
  have hx0_le : x.count 0 ≤ k := by omega
  have hpar : (k - (x.count 0 + y.count 0)) % 2 = 0 := by omega
  let d := (k - (x.count 0 + y.count 0)) / 2
  have hk_eq : k = x.count 0 + y.count 0 + 2 * d := by omega
  let a := l ++ List.replicate (k - x.count 0) 0
  let b := List.replicate (x.count 0) 0 ++ r
  refine ⟨a, b, [], ?_, Or.inl ?_⟩
  · dsimp only [a, b]
    rw [hw]
    simp only [List.append_nil, List.append_assoc]
    congr 1
    rw [← List.append_assoc, rep_add]
    have : k - x.count 0 + x.count 0 = k := by omega
    rw [this]
  · have hba : b ++ a ++ [] =
        List.replicate (x.count 0) 0 ++ x ++ y ++ List.replicate (y.count 0 + 2 * d) 0 := by
      dsimp only [a, b]
      have hsub : k - x.count 0 = y.count 0 + 2 * d := by omega
      rw [hsub]
      simp only [List.append_nil, List.append_assoc]
      congr 1
      have : r ++ l = x ++ y := hsxy
      simpa [List.append_assoc] using congrArg (fun t => t ++ List.replicate (y.count 0 + 2 * d) 0) this
    rw [hba]
    let z :=
      repT (x.count 0) 0 ++
      x.map (fun e => (e, decide (e = 1))) ++
      y.map (fun e => (e, decide (e = 0))) ++
      repT d 0 ++ repF (y.count 0 + d) 0
    refine shuf_sq_of_tags z _ ?_ ?_
    · dsimp only [z]
      simp only [List.map_append, map_fst_repT, map_fst_repF, List.map_map,
        Function.comp_def, List.map_id', rep_add, List.append_assoc]
      have : d + (y.count 0 + d) = y.count 0 + 2 * d := by omega
      rw [this]
    · dsimp only [z]
      simp only [List.filter_append, List.map_append, filter_snd_repT, filter_snd_repF,
        filter_nsnd_repT, filter_nsnd_repF, map_fst_repT, map_fst_repF,
        List.append_nil, List.nil_append,
        filter_tag_eq, filter_tag_ne, show flip2 1 = 0 by rfl, show flip2 0 = 1 by rfl,
        hx1, hy1, rep_add, List.append_assoc]

private lemma half_B {w l r : List (Fin 2)} {d : Fin 2} {k : ℕ}
    (he : ∀ c, Even (w.count c))
    (hw : w = l ++ List.replicate k d ++ r)
    (hle : w.count d ≤ 2 * k) : CutSS w := by
  fin_cases d
  · exact half_B_zero (he 0) (he 1) hw hle
  · apply cutSS_map_flip
    have hw' : w.map flip2 = l.map flip2 ++ List.replicate k 0 ++ r.map flip2 := by
      rw [hw]
      simp [List.map_append, List.map_replicate, flip2]
    have hle' : (w.map flip2).count 0 ≤ 2 * k := by
      have := count_map_flip w 1
      simpa [flip2] using this.le.trans hle
    have he0' : Even ((w.map flip2).count 0) := by
      have := count_map_flip w 1
      simpa [flip2] using this.symm ▸ he 1
    have he1' : Even ((w.map flip2).count 1) := by
      have := count_map_flip w 0
      simpa [flip2] using this.symm ▸ he 0
    exact half_B_zero he0' he1' hw' hle'

private def alt8 (a0 b0 a1 b1 a2 b2 a3 b3 : ℕ) : List (Fin 2) :=
  List.replicate a0 0 ++ List.replicate b0 1 ++
  List.replicate a1 0 ++ List.replicate b1 1 ++
  List.replicate a2 0 ++ List.replicate b2 1 ++
  List.replicate a3 0 ++ List.replicate b3 1

private lemma alt8_count0 (a0 b0 a1 b1 a2 b2 a3 b3 : ℕ) :
    (alt8 a0 b0 a1 b1 a2 b2 a3 b3).count 0 = a0 + a1 + a2 + a3 := by
  simp [alt8, List.count_append, List.count_replicate]
  omega

private lemma alt8_count1 (a0 b0 a1 b1 a2 b2 a3 b3 : ℕ) :
    (alt8 a0 b0 a1 b1 a2 b2 a3 b3).count 1 = b0 + b1 + b2 + b3 := by
  simp [alt8, List.count_append, List.count_replicate]
  omega

private lemma cutSS_alt8_le {a0 b0 a1 b1 a2 b2 a3 b3 n m : ℕ}
    (ha_sum : a0 + a1 + a2 + a3 = 2 * n)
    (hb_sum : b0 + b1 + b2 + b3 = 2 * m)
    (_ha0 : a0 ≤ n) (ha1 : a1 ≤ n) (ha2 : a2 ≤ n) (ha3 : a3 ≤ n)
    (hb0 : b0 ≤ m) (hb1 : b1 ≤ m) (hb2 : b2 ≤ m) (_hb3 : b3 ≤ m) :
    CutSS (alt8 a0 b0 a1 b1 a2 b2 a3 b3) := by
  let R (k : ℕ) (d : Fin 2) := List.replicate k d
  by_cases hB30 : b3 + b0 ≤ m
  · by_cases hBmax1 : b1 ≤ b3 + b0 ∧ b2 ≤ b3 + b0
    · by_cases hA31 : a3 ≤ a1
      · -- cba(1,5): [b2, a3, b3+b0, a1, b1, a2+a0]
        refine ⟨R a0 0, R b0 1 ++ R a1 0 ++ R b1 1 ++ R a2 0, R b2 1 ++ R a3 0 ++ R b3 1,
          by simp [alt8, R, List.append_assoc], Or.inr (Or.inr ?_)⟩
        have hs := shuf_sq_c1 1 b2 a3 (b3 + b0) a1 b1 (a2 + a0) m n (by omega) (by omega)
          hBmax1.1 hB30 hA31 ha1
        simpa [R, flip2, List.append_assoc, rep_add, rep_add_cons] using hs
      · -- acb(1,4): [a0+a2, b2, a3, b3+b0, a1, b1]
        refine ⟨R a0 0, R b0 1 ++ R a1 0 ++ R b1 1, R a2 0 ++ R b2 1 ++ R a3 0 ++ R b3 1,
          by simp [alt8, R, List.append_assoc], Or.inr (Or.inl ?_)⟩
        have hs := shuf_sq_c1 0 (a0 + a2) b2 a3 (b3 + b0) a1 b1 n m (by omega) (by omega)
          (by omega) ha3 hBmax1.2 hB30
        simpa [R, flip2, List.append_assoc, rep_add, rep_add_cons] using hs
    · by_cases hBmax2 : b1 ≤ b2 ∧ b3 + b0 ≤ b2
      · by_cases hA32 : a3 ≤ a2
        · -- acb(1,2): [a0+a1, b1, a2, b2, a3, b3+b0]
          refine ⟨R a0 0, R b0 1, R a1 0 ++ R b1 1 ++ R a2 0 ++ R b2 1 ++ R a3 0 ++ R b3 1,
            by simp [alt8, R, List.append_assoc], Or.inr (Or.inl ?_)⟩
          have hs := shuf_sq_c1 0 (a0 + a1) b1 a2 b2 a3 (b3 + b0) n m (by omega) (by omega)
            hA32 ha2 hBmax2.1 hb2
          simpa [R, flip2, List.append_assoc, rep_add, rep_add_cons] using hs
        · -- cba(1,3): [b1, a2, b2, a3, b3+b0, a1+a0]
          refine ⟨R a0 0, R b0 1 ++ R a1 0, R b1 1 ++ R a2 0 ++ R b2 1 ++ R a3 0 ++ R b3 1,
            by simp [alt8, R, List.append_assoc], Or.inr (Or.inr ?_)⟩
          have hs := shuf_sq_c1 1 b1 a2 b2 a3 (b3 + b0) (a1 + a0) m n (by omega) (by omega)
            hBmax2.2 hb2 (by omega) ha3
          simpa [R, flip2, List.append_assoc, rep_add, rep_add_cons] using hs
      · have hBmax3 : b0 ≤ b1 ∧ b2 ≤ b1 := by omega
        by_cases hA21 : a2 ≤ a1
        · -- bac(6,7): [a3+a0, b0, a1, b1, a2, b2+b3]
          refine ⟨R a0 0 ++ R b0 1 ++ R a1 0 ++ R b1 1 ++ R a2 0 ++ R b2 1, R a3 0, R b3 1,
            by simp [alt8, R, List.append_assoc], Or.inl ?_⟩
          have hs := shuf_sq_c1 0 (a3 + a0) b0 a1 b1 a2 (b2 + b3) n m (by omega) (by omega)
            hA21 ha1 hBmax3.1 hb1
          simpa [R, flip2, List.append_assoc, rep_add, rep_add_cons] using hs
        · -- cba(1,7): [b3+b0, a1, b1, a2, b2, a3+a0]
          refine ⟨R a0 0, R b0 1 ++ R a1 0 ++ R b1 1 ++ R a2 0 ++ R b2 1 ++ R a3 0, R b3 1,
            by simp [alt8, R, List.append_assoc], Or.inr (Or.inr ?_)⟩
          have hs := shuf_sq_c1 1 (b3 + b0) a1 b1 a2 b2 (a3 + a0) m n (by omega) (by omega)
            hBmax3.2 hb1 (by omega) ha2
          simpa [R, flip2, List.append_assoc, rep_add, rep_add_cons] using hs
  · by_cases hA30 : a3 + a0 ≤ n
    · by_cases hAmax1 : a1 ≤ a3 + a0 ∧ a2 ≤ a3 + a0
      · by_cases hB20 : b2 ≤ b0
        · -- bac(4,7): [a2, b2, a3+a0, b0, a1, b1+b3]
          refine ⟨R a0 0 ++ R b0 1 ++ R a1 0 ++ R b1 1, R a2 0 ++ R b2 1 ++ R a3 0, R b3 1,
            by simp [alt8, R, List.append_assoc], Or.inl ?_⟩
          have hs := shuf_sq_c1 0 a2 b2 (a3 + a0) b0 a1 (b1 + b3) n m (by omega) (by omega)
            hAmax1.1 hA30 hB20 hb0
          simpa [R, flip2, List.append_assoc, rep_add, rep_add_cons] using hs
        · -- cba(3,7): [b3+b1, a2, b2, a3+a0, b0, a1]
          refine ⟨R a0 0 ++ R b0 1 ++ R a1 0, R b1 1 ++ R a2 0 ++ R b2 1 ++ R a3 0, R b3 1,
            by simp [alt8, R, List.append_assoc], Or.inr (Or.inr ?_)⟩
          have hs := shuf_sq_c1 1 (b3 + b1) a2 b2 (a3 + a0) b0 a1 m n (by omega) (by omega)
            (by omega) hb2 hAmax1.2 hA30
          simpa [R, flip2, List.append_assoc, rep_add, rep_add_cons] using hs
      · by_cases hAmax2 : a1 ≤ a2 ∧ a3 + a0 ≤ a2
        · by_cases hB12 : b1 ≤ b2
          · -- bac(2,7): [a1, b1, a2, b2, a3+a0, b0+b3]
            refine ⟨R a0 0 ++ R b0 1, R a1 0 ++ R b1 1 ++ R a2 0 ++ R b2 1 ++ R a3 0, R b3 1,
              by simp [alt8, R, List.append_assoc], Or.inl ?_⟩
            have hs := shuf_sq_c1 0 a1 b1 a2 b2 (a3 + a0) (b0 + b3) n m (by omega) (by omega)
              hAmax2.2 ha2 hB12 hb2
            simpa [R, flip2, List.append_assoc, rep_add, rep_add_cons] using hs
          · -- cba(1,7): [b3+b0, a1, b1, a2, b2, a3+a0]
            refine ⟨R a0 0, R b0 1 ++ R a1 0 ++ R b1 1 ++ R a2 0 ++ R b2 1 ++ R a3 0, R b3 1,
              by simp [alt8, R, List.append_assoc], Or.inr (Or.inr ?_)⟩
            have hs := shuf_sq_c1 1 (b3 + b0) a1 b1 a2 b2 (a3 + a0) m n (by omega) (by omega)
              (by omega) hb1 hAmax2.1 ha2
            simpa [R, flip2, List.append_assoc, rep_add, rep_add_cons] using hs
        · have hAmax3 : a3 + a0 ≤ a1 ∧ a2 ≤ a1 := by omega
          by_cases hB10 : b1 ≤ b0
          · -- cba(5,7): [b3+b2, a3+a0, b0, a1, b1, a2]
            refine ⟨R a0 0 ++ R b0 1 ++ R a1 0 ++ R b1 1 ++ R a2 0, R b2 1 ++ R a3 0, R b3 1,
              by simp [alt8, R, List.append_assoc], Or.inr (Or.inr ?_)⟩
            have hs := shuf_sq_c1 1 (b3 + b2) (a3 + a0) b0 a1 b1 a2 m n (by omega) (by omega)
              hB10 hb0 hAmax3.1 ha1
            simpa [R, flip2, List.append_assoc, rep_add, rep_add_cons] using hs
          · -- bac(6,7): [a3+a0, b0, a1, b1, a2, b2+b3]
            refine ⟨R a0 0 ++ R b0 1 ++ R a1 0 ++ R b1 1 ++ R a2 0 ++ R b2 1, R a3 0, R b3 1,
              by simp [alt8, R, List.append_assoc], Or.inl ?_⟩
            have hs := shuf_sq_c1 0 (a3 + a0) b0 a1 b1 a2 (b2 + b3) n m (by omega) (by omega)
              hAmax3.2 ha1 (by omega) hb1
            simpa [R, flip2, List.append_assoc, rep_add, rep_add_cons] using hs
    · -- Q1: a3+a0 >= n and b3+b0 >= m => cba(1,7):c3
      refine ⟨R a0 0, R b0 1 ++ R a1 0 ++ R b1 1 ++ R a2 0 ++ R b2 1 ++ R a3 0, R b3 1,
        by simp [alt8, R, List.append_assoc], Or.inr (Or.inr ?_)⟩
      have hs := shuf_sq_c3 1 (b3 + b0) a1 b1 a2 b2 (a3 + a0) m n (by omega) (by omega)
        (by omega) (by omega)
      simpa [R, flip2, List.append_assoc, rep_add, rep_add_cons] using hs

private lemma cutSS_alt8 {a0 b0 a1 b1 a2 b2 a3 b3 : ℕ}
    (he : ∀ c, Even ((alt8 a0 b0 a1 b1 a2 b2 a3 b3).count c)) :
    CutSS (alt8 a0 b0 a1 b1 a2 b2 a3 b3) := by
  obtain ⟨n, hn⟩ := he 0
  obtain ⟨m, hm⟩ := he 1
  have ha_sum : a0 + a1 + a2 + a3 = 2 * n := by rw [← alt8_count0 a0 b0 a1 b1 a2 b2 a3 b3]; omega
  have hb_sum : b0 + b1 + b2 + b3 = 2 * m := by rw [← alt8_count1 a0 b0 a1 b1 a2 b2 a3 b3]; omega
  by_cases ha0 : n < a0
  · exact half_B he (l := [])
      (r := List.replicate b0 1 ++ List.replicate a1 0 ++ List.replicate b1 1 ++
            List.replicate a2 0 ++ List.replicate b2 1 ++ List.replicate a3 0 ++ List.replicate b3 1)
      (d := 0) (k := a0) (by simp [alt8, List.append_assoc]) (by rw [alt8_count0]; omega)
  by_cases ha1 : n < a1
  · exact half_B he (l := List.replicate a0 0 ++ List.replicate b0 1)
      (r := List.replicate b1 1 ++ List.replicate a2 0 ++ List.replicate b2 1 ++
            List.replicate a3 0 ++ List.replicate b3 1)
      (d := 0) (k := a1) (by simp [alt8, List.append_assoc]) (by rw [alt8_count0]; omega)
  by_cases ha2 : n < a2
  · exact half_B he
      (l := List.replicate a0 0 ++ List.replicate b0 1 ++ List.replicate a1 0 ++ List.replicate b1 1)
      (r := List.replicate b2 1 ++ List.replicate a3 0 ++ List.replicate b3 1)
      (d := 0) (k := a2) (by simp [alt8, List.append_assoc]) (by rw [alt8_count0]; omega)
  by_cases ha3 : n < a3
  · exact half_B he
      (l := List.replicate a0 0 ++ List.replicate b0 1 ++ List.replicate a1 0 ++ List.replicate b1 1 ++
            List.replicate a2 0 ++ List.replicate b2 1)
      (r := List.replicate b3 1)
      (d := 0) (k := a3) (by simp [alt8, List.append_assoc]) (by rw [alt8_count0]; omega)
  by_cases hb0 : m < b0
  · exact half_B he (l := List.replicate a0 0)
      (r := List.replicate a1 0 ++ List.replicate b1 1 ++ List.replicate a2 0 ++
            List.replicate b2 1 ++ List.replicate a3 0 ++ List.replicate b3 1)
      (d := 1) (k := b0) (by simp [alt8, List.append_assoc]) (by rw [alt8_count1]; omega)
  by_cases hb1 : m < b1
  · exact half_B he (l := List.replicate a0 0 ++ List.replicate b0 1 ++ List.replicate a1 0)
      (r := List.replicate a2 0 ++ List.replicate b2 1 ++ List.replicate a3 0 ++ List.replicate b3 1)
      (d := 1) (k := b1) (by simp [alt8, List.append_assoc]) (by rw [alt8_count1]; omega)
  by_cases hb2 : m < b2
  · exact half_B he
      (l := List.replicate a0 0 ++ List.replicate b0 1 ++ List.replicate a1 0 ++ List.replicate b1 1 ++
            List.replicate a2 0)
      (r := List.replicate a3 0 ++ List.replicate b3 1)
      (d := 1) (k := b2) (by simp [alt8, List.append_assoc]) (by rw [alt8_count1]; omega)
  by_cases hb3 : m < b3
  · exact half_B he
      (l := List.replicate a0 0 ++ List.replicate b0 1 ++ List.replicate a1 0 ++ List.replicate b1 1 ++
            List.replicate a2 0 ++ List.replicate b2 1 ++ List.replicate a3 0)
      (r := [])
      (d := 1) (k := b3) (by simp [alt8, List.append_assoc]) (by rw [alt8_count1]; omega)
  exact cutSS_alt8_le ha_sum hb_sum (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)

private def evalRuns (ps : List (Fin 2 × ℕ)) : List (Fin 2) :=
  ps.flatMap fun p => List.replicate p.2 p.1

private def pushRun (p : Fin 2 × ℕ) : List (Fin 2 × ℕ) → List (Fin 2 × ℕ)
  | [] => if p.2 = 0 then [] else [p]
  | q :: qs =>
    if p.2 = 0 then q :: qs
    else if p.1 = q.1 then (p.1, p.2 + q.2) :: qs
    else p :: q :: qs

private lemma evalRuns_pushRun (p : Fin 2 × ℕ) (qs : List (Fin 2 × ℕ)) :
    evalRuns (pushRun p qs) = List.replicate p.2 p.1 ++ evalRuns qs := by
  cases qs with
  | nil =>
    dsimp [pushRun, evalRuns]
    split_ifs with h <;> simp [h]
  | cons q qs =>
    dsimp [pushRun]
    split_ifs with h1 h2
    · simp [h1]
    · simp only [evalRuns, h2, List.flatMap_cons, List.replicate_add, List.append_assoc]
    · simp only [evalRuns, List.flatMap_cons]

private lemma length_pushRun (p : Fin 2 × ℕ) (qs : List (Fin 2 × ℕ)) :
    (pushRun p qs).length ≤ qs.length + 1 := by
  cases qs with
  | nil => dsimp [pushRun]; split_ifs <;> simp
  | cons q qs => dsimp [pushRun]; split_ifs <;> simp

private lemma pushRun_alt (p : Fin 2 × ℕ) (qs : List (Fin 2 × ℕ))
    (hqs : qs.IsChain (fun x y => x.1 ≠ y.1)) :
    (pushRun p qs).IsChain (fun x y => x.1 ≠ y.1) := by
  cases qs with
  | nil => dsimp [pushRun]; split_ifs <;> simp
  | cons q qs =>
    dsimp [pushRun]
    split_ifs with h1 h2
    · exact hqs
    · cases qs with
      | nil => simp
      | cons r rs =>
        simp only [List.isChain_cons_cons] at hqs ⊢
        exact ⟨by rw [h2]; exact hqs.1, hqs.2⟩
    · exact List.isChain_cons_cons.mpr ⟨h2, hqs⟩

private def collapse (ps : List (Fin 2 × ℕ)) : List (Fin 2 × ℕ) :=
  ps.foldr pushRun []

private lemma evalRuns_collapse (ps : List (Fin 2 × ℕ)) :
    evalRuns (collapse ps) = evalRuns ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change evalRuns (pushRun p (collapse ps)) = List.replicate p.2 p.1 ++ evalRuns ps
    rw [evalRuns_pushRun, ih]

private lemma length_collapse_le (ps : List (Fin 2 × ℕ)) :
    (collapse ps).length ≤ ps.length := by
  induction ps with
  | nil => simp [collapse]
  | cons p ps ih =>
    simp only [collapse, List.foldr_cons, List.length_cons]
    exact (length_pushRun p _).trans (Nat.succ_le_succ ih)

private lemma collapse_isChain (ps : List (Fin 2 × ℕ)) :
    (collapse ps).IsChain (fun x y => x.1 ≠ y.1) := by
  induction ps with
  | nil => simp [collapse]
  | cons p ps ih => exact pushRun_alt p _ ih

private lemma mono_to_evalRuns (rs : List (List (Fin 2)))
    (hm : ∀ r ∈ rs, ∃ d : Fin 2, ∀ e ∈ r, e = d) :
    ∃ ps : List (Fin 2 × ℕ), ps.length = rs.length ∧ evalRuns ps = rs.flatMap id := by
  induction rs with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons r rs ih =>
    obtain ⟨d, hd⟩ := hm r List.mem_cons_self
    have hrep : r = List.replicate r.length d := List.eq_replicate_iff.mpr ⟨rfl, hd⟩
    obtain ⟨ps, hlen, hev⟩ := ih (fun x hx => hm x (List.mem_cons_of_mem _ hx))
    refine ⟨(d, r.length) :: ps, by simp [hlen], ?_⟩
    change List.replicate r.length d ++ evalRuns ps = r ++ rs.flatMap id
    rw [hev, ← hrep]

private lemma cutSS_alt8_or_flip {w : List (Fin 2)} (he : ∀ c, Even (w.count c))
    (h : ∃ a0 b0 a1 b1 a2 b2 a3 b3 : ℕ,
      w = alt8 a0 b0 a1 b1 a2 b2 a3 b3 ∨
      w.map flip2 = alt8 a0 b0 a1 b1 a2 b2 a3 b3) : CutSS w := by
  obtain ⟨a0, b0, a1, b1, a2, b2, a3, b3, h1 | h2⟩ := h
  · rw [h1] at he ⊢; exact cutSS_alt8 he
  · apply cutSS_map_flip
    rw [h2]
    apply cutSS_alt8
    intro c
    rw [← h2]
    fin_cases c
    · simpa [flip2] using (count_map_flip w 1).symm ▸ he 1
    · simpa [flip2] using (count_map_flip w 0).symm ▸ he 0

private lemma eq_flip_of_ne {a b : Fin 2} (h : a ≠ b) : b = flip2 a := by
  fin_cases a <;> fin_cases b <;> simp_all [flip2]

private lemma alt_list_to_alt8 (ps : List (Fin 2 × ℕ))
    (hlen : ps.length ≤ 8)
    (hch : ps.IsChain (fun x y => x.1 ≠ y.1)) :
    ∃ a0 b0 a1 b1 a2 b2 a3 b3 : ℕ,
      evalRuns ps = alt8 a0 b0 a1 b1 a2 b2 a3 b3 ∨
      (evalRuns ps).map flip2 = alt8 a0 b0 a1 b1 a2 b2 a3 b3 := by
  have helper : ∀ (c0 : Fin 2) (k0 k1 k2 k3 k4 k5 k6 k7 : ℕ),
      ∃ a0 b0 a1 b1 a2 b2 a3 b3 : ℕ,
        (List.replicate k0 c0 ++ List.replicate k1 (flip2 c0) ++
         List.replicate k2 c0 ++ List.replicate k3 (flip2 c0) ++
         List.replicate k4 c0 ++ List.replicate k5 (flip2 c0) ++
         List.replicate k6 c0 ++ List.replicate k7 (flip2 c0)) = alt8 a0 b0 a1 b1 a2 b2 a3 b3 ∨
        (List.replicate k0 c0 ++ List.replicate k1 (flip2 c0) ++
         List.replicate k2 c0 ++ List.replicate k3 (flip2 c0) ++
         List.replicate k4 c0 ++ List.replicate k5 (flip2 c0) ++
         List.replicate k6 c0 ++ List.replicate k7 (flip2 c0)).map flip2 =
           alt8 a0 b0 a1 b1 a2 b2 a3 b3 := by
    intro c0 k0 k1 k2 k3 k4 k5 k6 k7
    refine ⟨k0, k1, k2, k3, k4, k5, k6, k7, ?_⟩
    fin_cases c0
    · left; simp [alt8, flip2]
    · right; simp [alt8, flip2]
  match ps with
  | [] => exact ⟨0, 0, 0, 0, 0, 0, 0, 0, Or.inl (by simp [evalRuns, alt8])⟩
  | [(c0, k0)] =>
    simpa [evalRuns, List.append_assoc] using helper c0 k0 0 0 0 0 0 0 0
  | [(c0, k0), (c1, k1)] =>
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hch
    have h1 : c1 = flip2 c0 := eq_flip_of_ne hch
    simpa [evalRuns, h1, List.append_assoc] using helper c0 k0 k1 0 0 0 0 0 0
  | [(c0, k0), (c1, k1), (c2, k2)] =>
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hch
    have h1 : c1 = flip2 c0 := eq_flip_of_ne hch.1
    have h2 : c2 = c0 := by rw [eq_flip_of_ne hch.2, h1, flip2_invol]
    simpa [evalRuns, h1, h2, List.append_assoc] using helper c0 k0 k1 k2 0 0 0 0 0
  | [(c0, k0), (c1, k1), (c2, k2), (c3, k3)] =>
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hch
    have h1 : c1 = flip2 c0 := eq_flip_of_ne hch.1
    have h2 : c2 = c0 := by rw [eq_flip_of_ne hch.2.1, h1, flip2_invol]
    have h3 : c3 = flip2 c0 := by rw [eq_flip_of_ne hch.2.2, h2]
    simpa [evalRuns, h1, h2, h3, List.append_assoc] using helper c0 k0 k1 k2 k3 0 0 0 0
  | [(c0, k0), (c1, k1), (c2, k2), (c3, k3), (c4, k4)] =>
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hch
    have h1 : c1 = flip2 c0 := eq_flip_of_ne hch.1
    have h2 : c2 = c0 := by rw [eq_flip_of_ne hch.2.1, h1, flip2_invol]
    have h3 : c3 = flip2 c0 := by rw [eq_flip_of_ne hch.2.2.1, h2]
    have h4 : c4 = c0 := by rw [eq_flip_of_ne hch.2.2.2, h3, flip2_invol]
    simpa [evalRuns, h1, h2, h3, h4, List.append_assoc] using helper c0 k0 k1 k2 k3 k4 0 0 0
  | [(c0, k0), (c1, k1), (c2, k2), (c3, k3), (c4, k4), (c5, k5)] =>
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hch
    have h1 : c1 = flip2 c0 := eq_flip_of_ne hch.1
    have h2 : c2 = c0 := by rw [eq_flip_of_ne hch.2.1, h1, flip2_invol]
    have h3 : c3 = flip2 c0 := by rw [eq_flip_of_ne hch.2.2.1, h2]
    have h4 : c4 = c0 := by rw [eq_flip_of_ne hch.2.2.2.1, h3, flip2_invol]
    have h5 : c5 = flip2 c0 := by rw [eq_flip_of_ne hch.2.2.2.2, h4]
    simpa [evalRuns, h1, h2, h3, h4, h5, List.append_assoc] using helper c0 k0 k1 k2 k3 k4 k5 0 0
  | [(c0, k0), (c1, k1), (c2, k2), (c3, k3), (c4, k4), (c5, k5), (c6, k6)] =>
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hch
    have h1 : c1 = flip2 c0 := eq_flip_of_ne hch.1
    have h2 : c2 = c0 := by rw [eq_flip_of_ne hch.2.1, h1, flip2_invol]
    have h3 : c3 = flip2 c0 := by rw [eq_flip_of_ne hch.2.2.1, h2]
    have h4 : c4 = c0 := by rw [eq_flip_of_ne hch.2.2.2.1, h3, flip2_invol]
    have h5 : c5 = flip2 c0 := by rw [eq_flip_of_ne hch.2.2.2.2.1, h4]
    have h6 : c6 = c0 := by rw [eq_flip_of_ne hch.2.2.2.2.2, h5, flip2_invol]
    simpa [evalRuns, h1, h2, h3, h4, h5, h6, List.append_assoc] using helper c0 k0 k1 k2 k3 k4 k5 k6 0
  | [(c0, k0), (c1, k1), (c2, k2), (c3, k3), (c4, k4), (c5, k5), (c6, k6), (c7, k7)] =>
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hch
    have h1 : c1 = flip2 c0 := eq_flip_of_ne hch.1
    have h2 : c2 = c0 := by rw [eq_flip_of_ne hch.2.1, h1, flip2_invol]
    have h3 : c3 = flip2 c0 := by rw [eq_flip_of_ne hch.2.2.1, h2]
    have h4 : c4 = c0 := by rw [eq_flip_of_ne hch.2.2.2.1, h3, flip2_invol]
    have h5 : c5 = flip2 c0 := by rw [eq_flip_of_ne hch.2.2.2.2.1, h4]
    have h6 : c6 = c0 := by rw [eq_flip_of_ne hch.2.2.2.2.2.1, h5, flip2_invol]
    have h7 : c7 = flip2 c0 := by rw [eq_flip_of_ne hch.2.2.2.2.2.2, h6]
    simpa [evalRuns, h1, h2, h3, h4, h5, h6, h7, List.append_assoc] using helper c0 k0 k1 k2 k3 k4 k5 k6 k7
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp only [List.length_cons] at hlen; omega

end OMA.P_shuffle_square_two_cuts_R1_H1

theorem OMA.solution : OMA.R_shuffle_square_two_cuts_R1.H1 := by
  intro w he hs
  apply OMA.P_shuffle_square_two_cuts_R1_H1.cutSS_to_goal
  rcases hs with ⟨rs, hlen, hflat, hmono⟩ | ⟨l, r, d, k, hw, _, hle⟩
  · obtain ⟨ps, hplen, hpev⟩ := OMA.P_shuffle_square_two_cuts_R1_H1.mono_to_evalRuns rs hmono
    have hq_len : (OMA.P_shuffle_square_two_cuts_R1_H1.collapse ps).length ≤ 8 :=
      (OMA.P_shuffle_square_two_cuts_R1_H1.length_collapse_le ps).trans (by omega)
    have hq_ev : OMA.P_shuffle_square_two_cuts_R1_H1.evalRuns
        (OMA.P_shuffle_square_two_cuts_R1_H1.collapse ps) = w :=
      (OMA.P_shuffle_square_two_cuts_R1_H1.evalRuns_collapse ps).trans (hpev.trans hflat)
    apply OMA.P_shuffle_square_two_cuts_R1_H1.cutSS_alt8_or_flip he
    simpa [hq_ev] using OMA.P_shuffle_square_two_cuts_R1_H1.alt_list_to_alt8
      (OMA.P_shuffle_square_two_cuts_R1_H1.collapse ps) hq_len
      (OMA.P_shuffle_square_two_cuts_R1_H1.collapse_isChain ps)
  · exact OMA.P_shuffle_square_two_cuts_R1_H1.half_B he hw hle
