-- Credit: @longvvy
import OMAReductions.R_oeis_a025142_R1_H2_R1
import Mathlib

namespace A025142Aux
open OMA.S_oeis_a025142

def E (xs : List ℕ) : List ℕ := expand 1 (expand 2 xs)

def Fs : ℕ → List ℕ
  | 0 => [1, 1]
  | k + 1 => E (Fs k)

def Pf (n : ℕ) : List ℕ := (List.range n).map (fun i => a (i+1))

theorem len_expand (s : ℕ) (l : List ℕ) : (expand s l).length = l.sum := by
  induction l generalizing s with
  | nil => simp [expand]
  | cons r rs ih => simp [expand, ih]

theorem expand_mem (s : ℕ) (hs : s = 1 ∨ s = 2) (l : List ℕ) :
    ∀ y ∈ expand s l, y = 1 ∨ y = 2 := by
  induction l generalizing s with
  | nil => simp [expand]
  | cons r rs ih =>
    intro y hy
    simp only [expand, List.mem_append, List.mem_replicate] at hy
    rcases hy with ⟨_, rfl⟩ | hy
    · exact hs
    · exact ih (3 - s) (by omega) y hy

theorem expand_prefix (s : ℕ) {l1 l2 : List ℕ} (h : l1 <+: l2) :
    expand s l1 <+: expand s l2 := by
  induction l1 generalizing s l2 with
  | nil => simp [expand]
  | cons r rs ih =>
    obtain ⟨t, rfl⟩ := h
    simp only [List.cons_append, expand]
    exact (List.prefix_append_right_inj _).2 (ih (3 - s) (List.prefix_append _ _))

theorem E_prefix {xs ys : List ℕ} (h : xs <+: ys) : E xs <+: E ys :=
  expand_prefix 1 (expand_prefix 2 h)

theorem E_binary (xs : List ℕ) : ∀ y ∈ E xs, y = 1 ∨ y = 2 :=
  expand_mem 1 (Or.inl rfl) _

theorem len_le_sum (l : List ℕ) (h : ∀ x ∈ l, 1 ≤ x) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons y l ih =>
    have h1 := h y List.mem_cons_self
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons, List.sum_cons]
    omega

theorem len_succ_le_sum (l : List ℕ) (h : ∀ x ∈ l, 1 ≤ x) (x : ℕ) (hx : x ∈ l) (h2 : 2 ≤ x) :
    l.length + 1 ≤ l.sum := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    have hy := h y List.mem_cons_self
    have hl := len_le_sum l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons, List.sum_cons]
    rcases List.mem_cons.1 hx with hxy | hx'
    · omega
    · have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) hx'
      omega

theorem expand2_pos (xs : List ℕ) : ∀ y ∈ expand 2 xs, 1 ≤ y := fun y hy => by
  rcases expand_mem 2 (Or.inr rfl) xs y hy with h | h <;> omega

theorem len_E_ge (xs : List ℕ) (h : ∀ x ∈ xs, 1 ≤ x) : xs.length ≤ (E xs).length := by
  have a1 := len_le_sum xs h
  have a2 := len_le_sum _ (expand2_pos xs)
  have b := len_expand 2 xs
  have c := len_expand 1 (expand 2 xs)
  unfold E
  omega

theorem len_E_succ (xs : List ℕ) (hne : xs ≠ []) (h : ∀ x ∈ xs, x = 1 ∨ x = 2) :
    xs.length + 1 ≤ (E xs).length := by
  have h1 : ∀ x ∈ xs, 1 ≤ x := fun x hx => by rcases h x hx with h | h <;> omega
  have a1 := len_le_sum xs h1
  have two : 2 ∈ expand 2 xs := by
    obtain ⟨r, rs, rfl⟩ := List.exists_cons_of_ne_nil hne
    have hr := h1 r List.mem_cons_self
    simp only [expand, List.mem_append, List.mem_replicate]
    left
    refine ⟨by omega, ?_⟩
    first | rfl | trivial
  have a2 := len_succ_le_sum _ (expand2_pos xs) 2 two le_rfl
  have b := len_expand 2 xs
  have c := len_expand 1 (expand 2 xs)
  unfold E
  omega

theorem take_eq_of_prefix {l1 l2 : List ℕ} (h : l1 <+: l2) (b : ℕ) (hb : b ≤ l1.length) :
    l1.take b = l2.take b := by
  obtain ⟨t, rfl⟩ := h
  rw [List.take_append_of_le_length hb]

theorem E_take (b : ℕ) (xs : List ℕ) (h : ∀ x ∈ xs, x = 1 ∨ x = 2) :
    (E (xs.take b)).take b = (E xs).take b := by
  by_cases hb : xs.length ≤ b
  · rw [List.take_of_length_le hb]
  · replace hb := Nat.lt_of_not_ge hb
    have hp : E (xs.take b) <+: E xs := E_prefix (List.take_prefix _ _)
    have hl := len_E_ge (xs.take b) (fun x hx => by
      rcases h x (List.mem_of_mem_take hx) with h | h <;> omega)
    rw [List.length_take] at hl
    exact take_eq_of_prefix hp b (by omega)

theorem Fs_binary (k : ℕ) : ∀ x ∈ Fs k, x = 1 ∨ x = 2 := by
  induction k with
  | zero => intro x hx; simp [Fs] at hx; omega
  | succ k ih => exact E_binary _

theorem Fs_len (k : ℕ) : k + 2 ≤ (Fs k).length := by
  induction k with
  | zero => simp [Fs]
  | succ k ih =>
    have hne : Fs k ≠ [] := by
      intro h; rw [h] at ih; simp at ih
    have := len_E_succ (Fs k) hne (Fs_binary k)
    show k + 1 + 2 ≤ (E (Fs k)).length
    omega

theorem Fs_prefix_succ (k : ℕ) : Fs k <+: Fs (k+1) := by
  induction k with
  | zero => exact ⟨[2], by simp [Fs, E, expand]⟩
  | succ k ih => exact E_prefix ih

theorem Fs_prefix {j k : ℕ} (h : j ≤ k) : Fs j <+: Fs k := by
  induction k, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ k hk ih => exact ih.trans (Fs_prefix_succ k)

theorem aPrefix_eq (b k : ℕ) : aPrefix b (k+1) = (Fs (k+1)).take b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show (expand 1 (expand 2 (aPrefix b (k+1)))).take b = (E (Fs (k+1))).take b
    rw [ih]
    exact E_take b _ (Fs_binary _)

theorem a_eq (i : ℕ) : a (i+1) = (Fs (i+1)).getD i 0 := by
  have h : a (i+1) = (aPrefix (i+1) (i+1)).getD i 0 := by simp [a]
  rw [h, aPrefix_eq]
  simp [List.getD_eq_getElem?_getD, List.getElem?_take]

theorem getD_of_prefix {l1 l2 : List ℕ} (h : l1 <+: l2) (i : ℕ) (hi : i < l1.length) :
    l1.getD i 0 = l2.getD i 0 := by
  obtain ⟨t, rfl⟩ := h
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem a_bin (i : ℕ) : a (i+1) = 1 ∨ a (i+1) = 2 := by
  rw [a_eq]
  have hl := Fs_len (i+1)
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact Fs_binary _ _ (List.getElem_mem _)

theorem Pf_eq (j k : ℕ) (h : j ≤ k) : Pf j = (Fs k).take j := by
  have hl := Fs_len k
  apply List.ext_getElem
  · simp only [Pf, List.length_map, List.length_range, List.length_take]
    omega
  · intro i h1 h2
    have hij : i < j := by simpa [Pf] using h1
    have hik : i < (Fs k).length := by omega
    calc (Pf j)[i] = a (i+1) := by simp [Pf]
      _ = (Fs (i+1)).getD i 0 := a_eq i
      _ = (Fs k).getD i 0 :=
          getD_of_prefix (Fs_prefix (by omega)) i (by have := Fs_len (i+1); omega)
      _ = ((Fs k).take j)[i] := by
          rw [List.getElem_take]
          simp [List.getD_eq_getElem?_getD, hik]

theorem Pf_bin (m : ℕ) : ∀ x ∈ Pf m, x = 1 ∨ x = 2 := by
  intro x hx
  simp only [Pf, List.mem_map, List.mem_range] at hx
  obtain ⟨i, _, rfl⟩ := hx
  exact a_bin i

theorem Pf_succ (m : ℕ) : Pf (m+1) = Pf m ++ [a (m+1)] := by
  simp [Pf, List.range_succ]

theorem Pf_length (m : ℕ) : (Pf m).length = m := by simp [Pf]

theorem expand_snoc (s : ℕ) (hs : s = 1 ∨ s = 2) (l : List ℕ) (x : ℕ) :
    ∃ t, (t = 1 ∨ t = 2) ∧ expand s (l ++ [x]) = expand s l ++ List.replicate x t := by
  induction l generalizing s with
  | nil => exact ⟨s, hs, by simp [expand]⟩
  | cons r rs ih =>
    obtain ⟨t, ht, e⟩ := ih (3 - s) (by omega)
    exact ⟨t, ht, by simp [expand, e]⟩

theorem len_E_snoc (xs : List ℕ) (x : ℕ) (hx : x = 1 ∨ x = 2) :
    (E (xs ++ [x])).length ≤ (E xs).length + 4 := by
  obtain ⟨t, ht, e1⟩ := expand_snoc 2 (Or.inr rfl) xs x
  unfold E
  rw [len_expand, len_expand, e1, List.sum_append, List.sum_replicate, smul_eq_mul]
  rcases hx with rfl | rfl <;> rcases ht with rfl | rfl <;> omega

theorem h2_main : OMA.R_oeis_a025142_R1_H2_R1.H2 := by
  show ∀ n : ℕ, ∃ m : ℕ, m ≤ n ∧ n ≤ 4*m+4 ∧ (∀ x ∈ Pf m, x = 1 ∨ x = 2) ∧
    ∃ tail : List ℕ, tail.length ≤ 4 ∧ Pf n = expand 1 (expand 2 (Pf m)) ++ tail
  intro n
  have hinc : ∀ m, (E (Pf (m+1))).length ≤ (E (Pf m)).length + 4 := by
    intro m
    rw [Pf_succ]
    exact len_E_snoc _ _ (a_bin m)
  have hge : ∀ m, m ≤ (E (Pf m)).length := by
    intro m
    have := len_E_ge (Pf m) (fun x hx => by rcases Pf_bin m x hx with h | h <;> omega)
    rwa [Pf_length] at this
  have hle : ∀ m, (E (Pf m)).length ≤ 4 * m := by
    intro m
    induction m with
    | zero => simp [Pf, E, expand]
    | succ m ih => have := hinc m; omega
  have h0 : (E (Pf 0)).length ≤ n := by simp [Pf, E, expand]
  set m := Nat.findGreatest (fun m => (E (Pf m)).length ≤ n) n with hmdef
  have hm1 : m ≤ n := Nat.findGreatest_le n
  have hm2 : (E (Pf m)).length ≤ n :=
    Nat.findGreatest_spec (P := fun m => (E (Pf m)).length ≤ n) (Nat.zero_le n) h0
  have hm3 : ∀ k, m < k → k ≤ n → ¬ (E (Pf k)).length ≤ n :=
    fun k h1 h2 => Nat.findGreatest_is_greatest (P := fun m => (E (Pf m)).length ≤ n) h1 h2
  have hpn : Pf n = (Fs (n+1)).take n := Pf_eq n (n+1) (by omega)
  have hpm : Pf m = (Fs n).take m := Pf_eq m n hm1
  have hFs : Fs (n+1) = E (Fs n) := rfl
  have hpre : E (Pf m) <+: Fs (n+1) := by
    rw [hpm, hFs]
    exact E_prefix (List.take_prefix _ _)
  obtain ⟨t, ht⟩ := hpre
  have hgap : n ≤ 4 * m + 4 ∧ n - (E (Pf m)).length ≤ 4 := by
    by_cases hmn : m = n
    · have := hge m
      omega
    · have h5 := hm3 (m+1) (by omega) (by omega)
      have h6 := hinc m
      have h7 := hle m
      omega
  refine ⟨m, hm1, hgap.1, Pf_bin m, t.take (n - (E (Pf m)).length), ?_, ?_⟩
  · exact (List.length_take_le _ _).trans hgap.2
  · have key : Pf n = E (Pf m) ++ t.take (n - (E (Pf m)).length) := by
      rw [hpn, ← ht, List.take_append, List.take_of_length_le hm2]
    exact key

end A025142Aux

theorem OMA.solution : OMA.R_oeis_a025142_R1_H2_R1.H2 := A025142Aux.h2_main
