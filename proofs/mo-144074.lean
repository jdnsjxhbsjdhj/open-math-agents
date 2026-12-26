import OMAStatements.S_mo_144074
import Mathlib

namespace OMA.P_mo_144074

open OMA.S_mo_144074

private lemma bitSign_sq {n : ℕ} (s : Fin n → Bool) (i : Fin n) :
    bitSign s i * bitSign s i = 1 := by
  unfold bitSign; cases s i <;> norm_num

private lemma bitSign_not {n : ℕ} (s : Fin n → Bool) (i : Fin n) :
    bitSign (Function.update s i (!s i)) i = -bitSign s i := by
  unfold bitSign; simp; cases s i <;> norm_num

private lemma bitSign_update_ne {n : ℕ} (s : Fin n → Bool) {i j : Fin n} (h : j ≠ i) :
    bitSign (Function.update s i (!s i)) j = bitSign s j := by
  unfold bitSign; simp [h]

private lemma star_bitSign {n : ℕ} (s : Fin n → Bool) (i : Fin n) :
    star (bitSign s i) = bitSign s i := by
  unfold bitSign; cases s i <;> simp

private lemma totalSign_sq {n : ℕ} (s : Fin n → Bool) :
    totalSign s * totalSign s = 1 := by
  unfold totalSign; rw [← Finset.prod_mul_distrib]; simp [bitSign_sq]

private lemma totalSign_update {n : ℕ} (s : Fin n → Bool) (k : Fin n) :
    totalSign (Function.update s k (!s k)) = -totalSign s := by
  unfold totalSign
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase _ (fun i => bitSign s i) (Finset.mem_univ k),
      bitSign_not]
  have hrest : ∏ x ∈ Finset.univ.erase k, bitSign (Function.update s k (!s k)) x =
      ∏ x ∈ Finset.univ.erase k, bitSign s x :=
    Finset.prod_congr rfl fun j hj => bitSign_update_ne s (Finset.ne_of_mem_erase hj)
  rw [hrest, neg_mul]

private def prefixSign {n : ℕ} (k : Fin n) (s : Fin n → Bool) : ℂ :=
  ∏ j : Fin n, if j.1 < k.1 then bitSign s j else 1

private def phaseSign {n : ℕ} (a : Fin (2 * n)) (s : Fin n → Bool) : ℂ :=
  if a.1 % 2 = 0 then 1 else if s ⟨a.1 / 2, by omega⟩ then -Complex.I else Complex.I

private lemma gammaMat_eq (n : ℕ) (a : Fin (2 * n)) (r s : Fin n → Bool) :
    gammaMat n a r s =
      if r = Function.update s ⟨a.1 / 2, by omega⟩ (!s ⟨a.1 / 2, by omega⟩) then
        prefixSign ⟨a.1 / 2, by omega⟩ s * phaseSign a s
      else 0 := rfl

private lemma prefixSign_sq {n : ℕ} (k : Fin n) (s : Fin n → Bool) :
    prefixSign k s * prefixSign k s = 1 := by
  unfold prefixSign; rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one; intro j _
  split_ifs <;> simp [bitSign_sq]

private lemma star_prefixSign {n : ℕ} (k : Fin n) (s : Fin n → Bool) :
    star (prefixSign k s) = prefixSign k s := by
  unfold prefixSign; rw [star_prod]
  apply Finset.prod_congr rfl; intro j _
  split_ifs <;> simp [star_bitSign]

private lemma prefixSign_update {n : ℕ} (k m : Fin n) (s : Fin n → Bool) :
    prefixSign k (Function.update s m (!s m)) =
      (if m.1 < k.1 then -1 else 1) * prefixSign k s := by
  unfold prefixSign
  by_cases hmk : m.1 < k.1
  · rw [if_pos hmk, ← Finset.mul_prod_erase _ _ (Finset.mem_univ m),
        ← Finset.mul_prod_erase _ (fun j : Fin n => if j.1 < k.1 then bitSign s j else 1) (Finset.mem_univ m)]
    simp only [if_pos hmk, bitSign_not]
    have hr : ∏ j ∈ Finset.univ.erase m, (if j.1 < k.1 then bitSign (Function.update s m (!s m)) j else 1) =
        ∏ j ∈ Finset.univ.erase m, (if j.1 < k.1 then bitSign s j else 1) :=
      Finset.prod_congr rfl fun j hj => by split_ifs <;> simp [bitSign_update_ne s (Finset.ne_of_mem_erase hj)]
    rw [hr]; ring
  · rw [if_neg hmk, one_mul]
    apply Finset.prod_congr rfl; intro j _
    split_ifs with hjk
    · exact bitSign_update_ne s (fun he => hmk (he ▸ hjk))
    · rfl

private lemma phaseSign_update_ne {n : ℕ} (a : Fin (2 * n)) (m : Fin n) (s : Fin n → Bool)
    (h : m.1 ≠ a.1 / 2) :
    phaseSign a (Function.update s m (!s m)) = phaseSign a s := by
  unfold phaseSign
  have hne : (⟨a.1 / 2, by omega⟩ : Fin n) ≠ m := fun he => h (congrArg Fin.val he).symm
  simp [hne]

private lemma phaseSign_mul_same {n : ℕ} (a : Fin (2 * n)) (s : Fin n → Bool) :
    phaseSign a (Function.update s ⟨a.1 / 2, by omega⟩ (!s ⟨a.1 / 2, by omega⟩)) * phaseSign a s = 1 := by
  unfold phaseSign; simp only [Function.update_self]
  by_cases h : a.1 % 2 = 0
  · simp [h]
  · simp [h]; cases s ⟨a.1 / 2, by omega⟩ <;> simp [Complex.I_mul_I]

private lemma phaseSign_pair_anticomm {n : ℕ} (a b : Fin (2 * n)) (s : Fin n → Bool)
    (hk : a.1 / 2 = b.1 / 2) (hab : a ≠ b) :
    phaseSign a (Function.update s ⟨b.1 / 2, by omega⟩ (!s ⟨b.1 / 2, by omega⟩)) * phaseSign b s +
    phaseSign b (Function.update s ⟨a.1 / 2, by omega⟩ (!s ⟨a.1 / 2, by omega⟩)) * phaseSign a s = 0 := by
  have hfin : (⟨b.1 / 2, by omega⟩ : Fin n) = ⟨a.1 / 2, by omega⟩ := Fin.ext hk.symm
  rw [hfin]
  have hpar : (a.1 % 2 = 0 ∧ b.1 % 2 = 1) ∨ (a.1 % 2 = 1 ∧ b.1 % 2 = 0) := by
    have : a.1 ≠ b.1 := fun h => hab (Fin.ext h); omega
  unfold phaseSign
  rcases hpar with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · simp only [ha, hb, if_true, (by norm_num : (1 : ℕ) ≠ 0), if_false, one_mul, mul_one,
      Function.update_self, hfin]
    cases s ⟨a.1 / 2, by omega⟩ <;> simp
  · simp only [ha, hb, if_true, (by norm_num : (1 : ℕ) ≠ 0), if_false, one_mul, mul_one,
      Function.update_self, hfin]
    cases s ⟨a.1 / 2, by omega⟩ <;> simp

private lemma update_flip_self {n : ℕ} (s : Fin n → Bool) (k : Fin n) :
    Function.update (Function.update s k (!s k)) k (!(Function.update s k (!s k) k)) = s := by
  funext i; by_cases h : i = k <;> simp [h]

private lemma update_flip_comm {n : ℕ} (s : Fin n → Bool) {k m : Fin n} (h : k ≠ m) :
    Function.update (Function.update s m (!s m)) k (!(Function.update s m (!s m) k)) =
    Function.update (Function.update s k (!s k)) m (!(Function.update s k (!s k) m)) := by
  funext i; by_cases hi : i = k
  · subst hi; simp [h]
  · by_cases hm : i = m
    · subst hm; simp [hi]
    · simp [hi, hm]

private lemma gammaMat_mul_apply (n : ℕ) (a b : Fin (2 * n)) (r s : Fin n → Bool) :
    (gammaMat n a * gammaMat n b) r s =
      if r = Function.update (Function.update s ⟨b.1 / 2, by omega⟩ (!s ⟨b.1 / 2, by omega⟩))
          ⟨a.1 / 2, by omega⟩ (!(Function.update s ⟨b.1 / 2, by omega⟩ (!s ⟨b.1 / 2, by omega⟩) ⟨a.1 / 2, by omega⟩)) then
        prefixSign ⟨a.1 / 2, by omega⟩ (Function.update s ⟨b.1 / 2, by omega⟩ (!s ⟨b.1 / 2, by omega⟩)) *
          phaseSign a (Function.update s ⟨b.1 / 2, by omega⟩ (!s ⟨b.1 / 2, by omega⟩)) *
          (prefixSign ⟨b.1 / 2, by omega⟩ s * phaseSign b s)
      else 0 := by
  rw [Matrix.mul_apply]
  set m := Function.update s ⟨b.1 / 2, by omega⟩ (!s ⟨b.1 / 2, by omega⟩)
  rw [Finset.sum_eq_single m]
  · simp only [gammaMat_eq, m, if_true, mul_ite, mul_zero]
    by_cases hr : r = Function.update m ⟨a.1 / 2, by omega⟩ (!(m ⟨a.1 / 2, by omega⟩))
    · rw [if_pos hr, if_pos hr]
    · rw [if_neg hr, if_neg hr]
      by_cases hr' : r = Function.update m ⟨a.1 / 2, by omega⟩ (!(m ⟨a.1 / 2, by omega⟩))
      · exact (hr hr').elim
      · ring
  · intro t _ ht; simp [gammaMat_eq, m, ht]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma gammaMat_anticomm (n : ℕ) (a b : Fin (2 * n)) :
    gammaMat n a * gammaMat n b + gammaMat n b * gammaMat n a = if a = b then (2 : ℂ) • 1 else 0 := by
  apply Matrix.ext; intro r s
  rw [Matrix.add_apply, gammaMat_mul_apply, gammaMat_mul_apply]
  set ka : Fin n := ⟨a.1 / 2, by omega⟩
  set kb : Fin n := ⟨b.1 / 2, by omega⟩
  by_cases hk : ka = kb
  · have hkv : a.1 / 2 = b.1 / 2 := congrArg Fin.val hk
    have hupd_a : Function.update (Function.update s kb (!s kb)) ka (!(Function.update s kb (!s kb) ka)) = s := by
      rw [← hk]; exact update_flip_self s ka
    have hupd_b : Function.update (Function.update s ka (!s ka)) kb (!(Function.update s ka (!s ka) kb)) = s := by
      rw [← hk]; exact update_flip_self s ka
    rw [hupd_a, hupd_b]
    by_cases hab : a = b
    · subst hab
      simp only [if_true, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hrs : r = s
      · subst hrs
        rw [if_pos rfl, if_pos rfl, ← hk, prefixSign_update, if_neg (lt_irrefl _), one_mul]
        have hps := prefixSign_sq ka r
        have hph := phaseSign_mul_same a r
        calc prefixSign ka r * phaseSign a (Function.update r ka (!r ka)) *
                (prefixSign ka r * phaseSign a r) +
              prefixSign ka r * phaseSign a (Function.update r ka (!r ka)) *
                (prefixSign ka r * phaseSign a r)
            = 2 * ((prefixSign ka r * prefixSign ka r) *
                (phaseSign a (Function.update r ka (!r ka)) * phaseSign a r)) := by ring
          _ = 2 * 1 := by rw [hps, hph, one_mul]
      · simp [hrs]
    · rw [if_neg hab, Matrix.zero_apply]
      by_cases hrs : r = s
      · subst hrs
        rw [if_pos rfl, if_pos rfl, prefixSign_update, prefixSign_update]
        have hlt1 : ¬(kb.1 < ka.1) := by omega
        have hlt2 : ¬(ka.1 < kb.1) := by omega
        simp only [hlt1, hlt2, if_false, one_mul]
        have hps : prefixSign kb r = prefixSign ka r := by rw [hk]
        rw [hps]
        have hpair := phaseSign_pair_anticomm a b r hkv hab
        calc prefixSign ka r * phaseSign a (Function.update r kb (!r kb)) *
                (prefixSign ka r * phaseSign b r) +
              prefixSign ka r * phaseSign b (Function.update r ka (!r ka)) *
                (prefixSign ka r * phaseSign a r)
            = (prefixSign ka r * prefixSign ka r) *
                (phaseSign a (Function.update r kb (!r kb)) * phaseSign b r +
                 phaseSign b (Function.update r ka (!r ka)) * phaseSign a r) := by ring
          _ = 0 := by rw [hpair, mul_zero]
      · simp [hrs]
  · have hab_ne : a ≠ b := fun he => hk (by
      have hv : a.1 = b.1 := congrArg Fin.val he
      exact Fin.ext (by simp only [ka, kb, hv]))
    rw [if_neg hab_ne, Matrix.zero_apply]
    have hcomm := update_flip_comm s hk
    rw [hcomm]
    by_cases hrs : r = Function.update (Function.update s ka (!s ka)) kb (!(Function.update s ka (!s ka) kb))
    · rw [if_pos hrs, if_pos hrs]
      rw [prefixSign_update ka kb s, prefixSign_update kb ka s,
          phaseSign_update_ne a kb s (fun he => hk (Fin.ext he.symm)),
          phaseSign_update_ne b ka s (fun he => hk (Fin.ext he))]
      have hord : (kb.1 < ka.1 ∧ ¬(ka.1 < kb.1)) ∨ (ka.1 < kb.1 ∧ ¬(kb.1 < ka.1)) := by
        have : ka.1 ≠ kb.1 := fun h => hk (Fin.ext h); omega
      rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2] <;> ring
    · rw [if_neg hrs, if_neg hrs, add_zero]

private lemma gammaMat_herm (n : ℕ) (a : Fin (2 * n)) :
    (gammaMat n a).conjTranspose = gammaMat n a := by
  apply Matrix.ext; intro r s
  rw [Matrix.conjTranspose_apply, gammaMat_eq, gammaMat_eq]
  set k : Fin n := ⟨a.1 / 2, by omega⟩
  have hiff : (s = Function.update r k (!r k)) ↔ (r = Function.update s k (!s k)) := by
    constructor <;> intro h <;> (rw [h]; exact (update_flip_self _ k).symm)
  by_cases h : r = Function.update s k (!s k)
  · rw [if_pos h, if_pos (hiff.mpr h)]
    rw [h, star_mul, star_prefixSign, prefixSign_update, if_neg (lt_irrefl _), one_mul]
    have hph : star (phaseSign a (Function.update s k (!s k))) = phaseSign a s := by
      unfold phaseSign
      have hk_eq : (⟨a.1 / 2, by omega⟩ : Fin n) = k := rfl
      by_cases hp : a.1 % 2 = 0
      · simp [hp]
      · simp only [hp, if_false, hk_eq, Function.update_self]
        cases s k <;> simp
    rw [hph, mul_comm]
  · rw [if_neg h, if_neg (mt hiff.mp h), star_zero]

private lemma gammaMat_sq (n : ℕ) (a : Fin (2 * n)) :
    gammaMat n a * gammaMat n a = 1 := by
  have h := gammaMat_anticomm n a a
  simp only [if_true] at h
  have h2 : (2 : ℂ) • (gammaMat n a * gammaMat n a) = (2 : ℂ) • 1 := by
    rw [two_smul]; exact h
  exact smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) h2

private lemma gammaMat_pair_eq (n : ℕ) (k : Fin n) :
    gammaMat n ⟨2 * k.1, by omega⟩ * gammaMat n ⟨2 * k.1 + 1, by omega⟩ =
      Matrix.diagonal (fun s : Fin n → Bool => Complex.I * bitSign s k) := by
  apply Matrix.ext; intro r s
  rw [gammaMat_mul_apply, Matrix.diagonal_apply]
  have hdiv0 : (2 * k.1) / 2 = k.1 := by omega
  have hdiv1 : (2 * k.1 + 1) / 2 = k.1 := by omega
  have hf0 : (⟨(2 * k.1) / 2, by omega⟩ : Fin n) = k := Fin.ext hdiv0
  have hf1 : (⟨(2 * k.1 + 1) / 2, by omega⟩ : Fin n) = k := Fin.ext hdiv1
  rw [hf0, hf1, update_flip_self]
  by_cases hrs : r = s
  · subst hrs
    rw [if_pos rfl, if_pos rfl, prefixSign_update, if_neg (lt_irrefl _), one_mul]
    have hps := prefixSign_sq k r
    have hph0 : phaseSign ⟨2 * k.1, by omega⟩ (Function.update r k (!r k)) = 1 := by
      unfold phaseSign; simp
    have hph1 : phaseSign ⟨2 * k.1 + 1, by omega⟩ r = Complex.I * bitSign r k := by
      unfold phaseSign bitSign
      have hm : (2 * k.1 + 1) % 2 ≠ 0 := by omega
      simp only [hm, if_false, hf1]
      cases r k <;> simp
    rw [hph0, hph1, mul_one]
    calc prefixSign k r * (prefixSign k r * (Complex.I * bitSign r k))
        = (prefixSign k r * prefixSign k r) * (Complex.I * bitSign r k) := by ring
      _ = Complex.I * bitSign r k := by rw [hps, one_mul]
  · rw [if_neg hrs, if_neg hrs]

private lemma foldl_mul_acc {n : ℕ} (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (l : List (Fin (2 * n))) :
    l.foldl (fun acc a => acc * gammaMat n a) M =
      M * l.foldl (fun acc a => acc * gammaMat n a) 1 := by
  induction l generalizing M with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, one_mul]
    rw [ih (M * gammaMat n x), ih (gammaMat n x), mul_assoc]

private lemma sort_univ_eq (n : ℕ) :
    (Finset.univ : Finset (Fin (2 * n))).sort (· ≤ ·) = List.finRange (2 * n) := by
  have hperm : ((Finset.univ : Finset (Fin (2 * n))).sort (· ≤ ·)).Perm (List.finRange (2 * n)) :=
    (Finset.sort_perm_toList _ _).trans (by
      apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange _)).mpr
      intro x; simp [List.mem_finRange])
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    (Finset.pairwise_sort _ _) ((List.pairwise_lt_finRange (2 * n)).imp le_of_lt)

private lemma cliffProd_univ_eq (n : ℕ) :
    cliffProd n Finset.univ =
      Matrix.diagonal (fun s : Fin n → Bool => Complex.I ^ n * totalSign s) := by
  have hlist : ∀ m (hm : m ≤ n),
      ((List.finRange (2 * m)).map (fun i : Fin (2 * m) => (⟨i.1, by omega⟩ : Fin (2 * n)))).foldl
        (fun acc a => acc * gammaMat n a) 1 =
      Matrix.diagonal (fun s : Fin n → Bool => Complex.I ^ m * ∏ j : Fin n, if j.1 < m then bitSign s j else 1) := by
    intro m hm
    induction m with
    | zero =>
      simp only [Nat.mul_zero, List.finRange_zero, List.map_nil, List.foldl_nil, pow_zero,
        Nat.not_lt_zero, if_false, Finset.prod_const_one, mul_one]
      exact Matrix.diagonal_one.symm
    | succ r ih =>
      have hsplit : (List.finRange (2 * (r + 1))).map (fun i : Fin (2 * (r + 1)) => (⟨i.1, by omega⟩ : Fin (2 * n))) =
          (List.finRange (2 * r)).map (fun i : Fin (2 * r) => (⟨i.1, by omega⟩ : Fin (2 * n))) ++
            [⟨2 * r, by omega⟩, ⟨2 * r + 1, by omega⟩] := by
        apply List.ext_getElem
        · simp; omega
        · intro i h1 h2
          simp only [List.length_map, List.length_finRange, List.length_append, List.length_cons,
            List.length_nil] at h1 h2
          simp only [List.getElem_map, List.getElem_finRange]
          by_cases hlt : i < 2 * r
          · rw [List.getElem_append_left (by simp; omega)]; simp
          · rw [List.getElem_append_right (by simp; omega)]
            have hi : i - 2 * r = 0 ∨ i - 2 * r = 1 := by omega
            rcases hi with h0 | h1'
            · simp only [List.length_map, List.length_finRange, h0, List.getElem_cons_zero]
              exact Fin.ext (by change i = 2 * r; omega)
            · simp only [List.length_map, List.length_finRange, h1', List.getElem_cons_succ,
                List.getElem_cons_zero]
              exact Fin.ext (by change i = 2 * r + 1; omega)
      rw [hsplit, List.foldl_append, ih (by omega)]
      simp only [List.foldl_cons, List.foldl_nil, mul_assoc]
      rw [gammaMat_pair_eq n ⟨r, by omega⟩, Matrix.diagonal_mul_diagonal]
      congr 1; funext s
      rw [← Finset.mul_prod_erase _ (fun j : Fin n => if j.1 < r + 1 then bitSign s j else 1) (Finset.mem_univ ⟨r, by omega⟩),
          ← Finset.mul_prod_erase _ (fun j : Fin n => if j.1 < r then bitSign s j else 1) (Finset.mem_univ ⟨r, by omega⟩)]
      simp only [Nat.lt_add_one, if_true, lt_irrefl, if_false, one_mul]
      have hr : ∏ j ∈ Finset.univ.erase ⟨r, by omega⟩, (if j.1 < r + 1 then bitSign s j else 1) =
          ∏ j ∈ Finset.univ.erase ⟨r, by omega⟩, (if j.1 < r then bitSign s j else 1) :=
        Finset.prod_congr rfl fun j hj => by
          have hne : j.1 ≠ r := fun e => (Finset.ne_of_mem_erase hj) (Fin.ext e)
          have hiff : j.1 < r + 1 ↔ j.1 < r := by omega
          simp [hiff]
      rw [hr, pow_succ]; ring
  unfold cliffProd; rw [sort_univ_eq]
  have heq : (List.finRange (2 * n)).map (fun i : Fin (2 * n) => (⟨i.1, i.isLt⟩ : Fin (2 * n))) = List.finRange (2 * n) := by simp
  have h := hlist n (le_refl n); rw [heq] at h; rw [h]
  congr 1; funext s; congr 1; unfold totalSign
  apply Finset.prod_congr rfl; intro j _; simp [j.isLt]

private lemma cliffProd_conj_gamma (n : ℕ) (S : Finset (Fin (2 * n))) (a : Fin (2 * n)) :
    gammaMat n a * cliffProd n S =
      (if a ∈ S then (if Even (S.card - 1) then (1 : ℂ) else -1)
       else (if Even S.card then (1 : ℂ) else -1)) • (cliffProd n S * gammaMat n a) := by
  have hfold : ∀ (l : List (Fin (2 * n))), l.Nodup →
      gammaMat n a * l.foldl (fun acc b => acc * gammaMat n b) 1 =
        (if a ∈ l then (if Even (l.length - 1) then (1 : ℂ) else -1)
         else (if Even l.length then (1 : ℂ) else -1)) •
          (l.foldl (fun acc b => acc * gammaMat n b) 1 * gammaMat n a) := by
    intro l hnd
    induction l with
    | nil => simp
    | cons x xs ih =>
      rw [List.nodup_cons] at hnd
      rw [List.foldl_cons, one_mul, foldl_mul_acc, ← mul_assoc]
      have hcomm : gammaMat n a * gammaMat n x = (if a = x then (1 : ℂ) else -1) • (gammaMat n x * gammaMat n a) := by
        by_cases hax : a = x
        · subst hax; simp
        · simp only [if_neg hax, neg_one_smul]
          have := gammaMat_anticomm n a x; rw [if_neg hax] at this
          exact eq_neg_of_add_eq_zero_left this
      rw [hcomm, smul_mul_assoc, mul_assoc, ih hnd.2, mul_smul_comm, smul_smul, ← mul_assoc]
      congr 1
      by_cases hax : a = x
      · subst hax
        simp only [if_true, List.mem_cons, true_or, hnd.1, if_false, List.length_cons,
          Nat.add_sub_cancel, one_mul]
      · simp only [if_neg hax, List.mem_cons, false_or, List.length_cons]
        by_cases hmem : a ∈ xs
        · have hpos : 1 ≤ xs.length := List.length_pos_of_mem hmem
          simp only [if_pos hmem, Nat.add_sub_cancel]
          have hpar : Even xs.length ↔ ¬Even (xs.length - 1) := by
            rw [Nat.even_iff, Nat.even_iff]; omega
          by_cases he : Even xs.length
          · have hno : ¬Even (xs.length - 1) := hpar.mp he
            simp [hax, hmem, he, hno]
          · have hyo : Even (xs.length - 1) := by_contra fun hn => he (hpar.mpr hn)
            simp [hax, hmem, he, hyo]
        · simp only [if_neg hmem]
          have hpar : Even (xs.length + 1) ↔ ¬Even xs.length := by
            rw [Nat.even_iff, Nat.even_iff]; omega
          by_cases he : Even xs.length
          · have hno : ¬Even (xs.length + 1) := fun h => hpar.mp h he
            simp [hax, hmem, he, hno]
          · have hyo : Even (xs.length + 1) := hpar.mpr he
            simp [hax, hmem, he, hyo]
  unfold cliffProd
  have hlen : (S.sort (· ≤ ·)).length = S.card := Finset.length_sort _
  have hmem : a ∈ S.sort (· ≤ ·) ↔ a ∈ S := Finset.mem_sort _
  simpa [hlen, hmem] using hfold (S.sort (· ≤ ·)) (Finset.sort_nodup _ _)

private lemma trace_cliffProd (n : ℕ) (S : Finset (Fin (2 * n))) :
    (cliffProd n S).trace = if S = ∅ then (2 : ℂ) ^ n else 0 := by
  by_cases hS : S = ∅
  · subst hS
    simp only [cliffProd, Finset.sort_empty, List.foldl_nil, if_true, Matrix.trace_one,
      Fintype.card_pi, Finset.prod_const, Finset.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  · rw [if_neg hS]
    by_cases heven : Even S.card
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      have hconj := cliffProd_conj_gamma n S a
      have hodd : ¬Even (S.card - 1) := by
        have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨a, ha⟩
        rw [Nat.even_iff] at heven ⊢; omega
      simp only [if_pos ha, if_neg hodd, neg_one_smul] at hconj
      have htr : (cliffProd n S).trace = -(cliffProd n S).trace := by
        calc (cliffProd n S).trace
            = (gammaMat n a * (gammaMat n a * cliffProd n S)).trace := by
              rw [← mul_assoc, gammaMat_sq, one_mul]
          _ = (-(gammaMat n a * (cliffProd n S * gammaMat n a))).trace := by rw [hconj, mul_neg]
          _ = -((cliffProd n S * gammaMat n a) * gammaMat n a).trace := by
              rw [Matrix.trace_neg, Matrix.trace_mul_comm]
          _ = -(cliffProd n S).trace := by rw [mul_assoc, gammaMat_sq, mul_one]
      linear_combination (1 / 2 : ℂ) * htr
    · have hflip : ∀ (l : List (Fin (2 * n))) (r s : Fin n → Bool),
          (l.foldl (fun acc a => acc * gammaMat n a)
            (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) r s ≠ 0 →
          ∀ k : Fin n, (r k != s k) = ((l.filter (fun a => a.1 / 2 = k.1)).length % 2 == 1) := by
        intro l
        induction l using List.reverseRecOn with
        | nil =>
          intro r s hne k
          simp only [List.foldl_nil, Matrix.one_apply] at hne
          have hrs : r = s := by by_contra h; exact hne (if_neg h)
          subst hrs; simp
        | append_singleton xs a ih =>
          intro r s hne k
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil, Matrix.mul_apply] at hne
          set m := Function.update s ⟨a.1 / 2, by omega⟩ (!s ⟨a.1 / 2, by omega⟩)
          rw [Finset.sum_eq_single m] at hne
          · have hleft : (xs.foldl (fun acc b => acc * gammaMat n b)
                (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) r m ≠ 0 := left_ne_zero_of_mul hne
            have hih := ih r m hleft k
            rw [List.filter_append]
            by_cases hk : a.1 / 2 = k.1
            · have hm : m k = !s k := by
                have hf : (⟨a.1 / 2, by omega⟩ : Fin n) = k := Fin.ext hk
                simp [m, hf]
              simp only [List.filter_singleton, hk, decide_true, List.length_append, List.length_singleton]
              rw [hm] at hih
              have hmod_cases : (xs.filter (fun b => decide (b.1 / 2 = k.1))).length % 2 = 0 ∨
                  (xs.filter (fun b => decide (b.1 / 2 = k.1))).length % 2 = 1 := by omega
              have h1 : ((xs.filter (fun b => decide (b.1 / 2 = k.1))).length + 1) % 2 =
                  ((xs.filter (fun b => decide (b.1 / 2 = k.1))).length % 2 + 1) % 2 := by omega
              rcases hmod_cases with hc | hc <;>
                cases hrk : r k <;> cases hsk : s k <;>
                simp [hrk, hsk, hc, h1] at hih ⊢
            · have hm : m k = s k := by
                have hf : (⟨a.1 / 2, by omega⟩ : Fin n) ≠ k := fun e => hk (congrArg Fin.val e)
                simp [m, hf.symm]
              simp only [List.filter_singleton, hk, decide_false, List.length_append, List.length_nil, add_zero]
              rw [hm] at hih; exact hih
          · intro t _ ht; simp [gammaMat_eq, m, ht]
          · intro h; exact (h (Finset.mem_univ _)).elim
      have hexk : ∃ k : Fin n, ((S.sort (· ≤ ·)).filter (fun a => a.1 / 2 = k.1)).length % 2 = 1 := by
        by_contra hall; push Not at hall
        have hsum : ∑ k : Fin n, ((S.sort (· ≤ ·)).filter (fun a => a.1 / 2 = k.1)).length = S.card := by
          rw [← Finset.length_sort (s := S) (r := (· ≤ ·))]
          have h1 : ∀ l : List (Fin (2 * n)),
              ∑ k : Fin n, (l.filter (fun a => a.1 / 2 = k.1)).length = l.length := fun l => by
            induction l with
            | nil => simp
            | cons x xs ih =>
              simp only [List.filter_cons, List.length_cons]
              rw [← ih]
              have hsplit : ∑ k : Fin n, ((if decide (x.1 / 2 = k.1) then x :: xs.filter (fun a => a.1 / 2 = k.1)
                  else xs.filter (fun a => a.1 / 2 = k.1)).length) =
                  ∑ k : Fin n, ((if x.1 / 2 = k.1 then 1 else 0) + (xs.filter (fun a => a.1 / 2 = k.1)).length) :=
                Finset.sum_congr rfl fun k _ => by
                  by_cases hk : x.1 / 2 = k.1 <;> simp [hk, add_comm]
              simp only [decide_eq_true_eq] at hsplit ⊢
              rw [hsplit]
              simp only [Finset.sum_add_distrib, Finset.sum_ite_eq]
              have hmem_k : (⟨x.1 / 2, by omega⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
              have hsum1 : ∑ k : Fin n, (if x.1 / 2 = k.1 then 1 else 0) = 1 := by
                rw [Finset.sum_eq_single ⟨x.1 / 2, by omega⟩]
                · simp
                · intro k _ hk; rw [if_neg (fun h => hk (Fin.ext h.symm))]
                · intro h; exact (h hmem_k).elim
              rw [hsum1]; omega
          exact h1 _
        have h2d : 2 ∣ S.card := by
          rw [← hsum]; apply Finset.dvd_sum; intro k _; have := hall k; omega
        exact heven (even_iff_two_dvd.mpr h2d)
      obtain ⟨k, hk⟩ := hexk
      unfold Matrix.trace Matrix.diag
      apply Finset.sum_eq_zero; intro s _
      by_contra hne
      have hf := hflip (S.sort (· ≤ ·)) s s hne k
      simp [hk] at hf

private lemma list_mul_gamma_comm (n : ℕ) (b : Fin (2 * n)) (zs : List (Fin (2 * n))) (hz : b ∉ zs) :
    zs.foldl (fun acc y => acc * gammaMat n y) 1 * gammaMat n b =
      ((-1 : ℂ) ^ zs.length) • (gammaMat n b * zs.foldl (fun acc y => acc * gammaMat n y) 1) := by
  induction zs with
  | nil => simp
  | cons z ws ihw =>
    rw [List.mem_cons, not_or] at hz
    rw [List.foldl_cons, one_mul, foldl_mul_acc, mul_assoc, ihw hz.2, mul_smul_comm, ← mul_assoc]
    have hb_z : gammaMat n z * gammaMat n b = -(gammaMat n b * gammaMat n z) := by
      have := gammaMat_anticomm n z b
      rw [if_neg (Ne.symm hz.1)] at this
      exact eq_neg_of_add_eq_zero_left this
    rw [hb_z, neg_mul, smul_neg, ← mul_assoc, List.length_cons, pow_succ]
    simp [mul_assoc, neg_one_smul, smul_smul]

private lemma cliffProd_mul_eq_smul_symmDiff (n : ℕ) (S T : Finset (Fin (2 * n))) :
    ∃ c : ℂ, c ≠ 0 ∧ cliffProd n S * cliffProd n T = c • cliffProd n (symmDiff S T) := by
  have hins : ∀ (U : Finset (Fin (2 * n))) (b : Fin (2 * n)), b ∉ U →
      ∃ d : ℂ, d ≠ 0 ∧ cliffProd n U * gammaMat n b = d • cliffProd n (insert b U) := by
    intro U b hb
    have hsort_ins : ∀ (l : List (Fin (2 * n))), l.Pairwise (· ≤ ·) → l.Nodup → b ∉ l →
        ∃ d : ℂ, d ≠ 0 ∧
          l.foldl (fun acc x => acc * gammaMat n x) 1 * gammaMat n b =
            d • (l.orderedInsert (· ≤ ·) b).foldl (fun acc x => acc * gammaMat n x) 1 := by
      intro l
      induction l with
      | nil => intro _ _ _; exact ⟨1, one_ne_zero, by simp⟩
      | cons x ys ihs =>
        intro hpw hnd hnot
        rw [List.nodup_cons] at hnd
        rw [List.mem_cons, not_or] at hnot
        rw [List.pairwise_cons] at hpw
        simp only [List.orderedInsert_cons]
        by_cases hbx : b ≤ x
        · rw [if_pos hbx]
          have h := list_mul_gamma_comm n b (x :: ys) (by
            rintro hm; rcases List.mem_cons.mp hm with rfl | hm'
            · exact hnot.1 rfl
            · exact hnot.2 hm')
          refine ⟨(-1 : ℂ) ^ (x :: ys).length, pow_ne_zero _ (by norm_num), ?_⟩
          conv_lhs => rw [List.foldl_cons, one_mul, foldl_mul_acc]
          conv_rhs => rw [List.foldl_cons, one_mul, foldl_mul_acc]
          conv_rhs => rw [List.foldl_cons, one_mul, foldl_mul_acc]
          rw [List.foldl_cons, one_mul, foldl_mul_acc] at h
          exact h
        · rw [if_neg hbx, List.foldl_cons, one_mul, foldl_mul_acc, mul_assoc]
          obtain ⟨d, hd, hdeq⟩ := ihs hpw.2 hnd.2 hnot.2
          refine ⟨d, hd, ?_⟩
          rw [hdeq, mul_smul_comm]
          conv_rhs => rw [List.foldl_cons, one_mul, foldl_mul_acc]
    have hsorted : (insert b U).sort (· ≤ ·) = (U.sort (· ≤ ·)).orderedInsert (· ≤ ·) b := by
      have hperm : ((insert b U).sort (· ≤ ·)).Perm ((U.sort (· ≤ ·)).orderedInsert (· ≤ ·) b) :=
        (Finset.sort_perm_toList _ _).trans (by
          have hnd_ins : ((U.sort (· ≤ ·)).orderedInsert (· ≤ ·) b).Nodup :=
            (List.perm_orderedInsert (· ≤ ·) b (U.sort (· ≤ ·))).nodup_iff.mpr
              (List.nodup_cons.mpr ⟨by simp [hb], Finset.sort_nodup _ _⟩)
          apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hnd_ins).mpr
          intro x; simp [List.mem_orderedInsert])
      have hpw_ins : ∀ (l : List (Fin (2 * n))), l.Pairwise (· ≤ ·) →
          (l.orderedInsert (· ≤ ·) b).Pairwise (· ≤ ·) := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons x xs ih =>
          intro hpw
          rw [List.pairwise_cons] at hpw
          simp only [List.orderedInsert_cons]
          by_cases hbx : b ≤ x
          · simp only [if_pos hbx, List.pairwise_cons]
            refine ⟨fun y hy => ?_, hpw.1, hpw.2⟩
            rw [List.mem_cons] at hy
            rcases hy with rfl | hy
            · exact hbx
            · exact le_trans hbx (hpw.1 y hy)
          · simp only [if_neg hbx, List.pairwise_cons]
            refine ⟨fun y hy => ?_, ih hpw.2⟩
            rw [List.mem_orderedInsert] at hy
            rcases hy with rfl | hy
            · exact le_of_not_ge hbx
            · exact hpw.1 y hy
      exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
        (Finset.pairwise_sort _ _)
        (hpw_ins _ (Finset.pairwise_sort _ _))
    unfold cliffProd; rw [hsorted]
    exact hsort_ins _ (Finset.pairwise_sort _ _) (Finset.sort_nodup _ _) (by simp [hb])
  have hfold_mul : ∀ (l : List (Fin (2 * n))) (S : Finset (Fin (2 * n))),
      ∃ c : ℂ, c ≠ 0 ∧
        cliffProd n S * l.foldl (fun acc a => acc * gammaMat n a) 1 =
          c • cliffProd n (l.foldl (fun acc a => symmDiff acc {a}) S) := by
    intro l
    induction l with
    | nil => intro S; exact ⟨1, one_ne_zero, by simp⟩
    | cons a xs ih =>
      intro S
      rw [List.foldl_cons, one_mul, foldl_mul_acc, ← mul_assoc, List.foldl_cons]
      have hstep : ∃ d : ℂ, d ≠ 0 ∧ cliffProd n S * gammaMat n a = d • cliffProd n (symmDiff S {a}) := by
        by_cases ha : a ∈ S
        · have hsd : symmDiff S {a} = S.erase a := by
            ext x; simp [Finset.mem_symmDiff, ha]; by_cases hx : x = a <;> simp [hx, ha]
          rw [hsd]
          obtain ⟨d, hd, hdeq⟩ := hins (S.erase a) a (Finset.notMem_erase a S)
          rw [Finset.insert_erase ha] at hdeq
          refine ⟨d⁻¹, inv_ne_zero hd, ?_⟩
          have h1 := congrArg (· * gammaMat n a) hdeq
          rw [mul_assoc, gammaMat_sq, mul_one, smul_mul_assoc] at h1
          have h2 := congrArg (d⁻¹ • ·) h1
          rw [smul_smul, inv_mul_cancel₀ hd, one_smul] at h2
          exact h2.symm
        · have hsd : symmDiff S {a} = insert a S := by
            ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
            by_cases hxa : x = a <;> by_cases hxS : x ∈ S <;> simp [hxa, hxS, ha]
          rw [hsd]
          exact hins S a ha
      obtain ⟨d, hd, hdeq⟩ := hstep
      obtain ⟨e, he, heeq⟩ := ih (symmDiff S {a})
      refine ⟨d * e, mul_ne_zero hd he, ?_⟩
      rw [hdeq, smul_mul_assoc, heeq, smul_smul]
  obtain ⟨c, hc, hceq⟩ := hfold_mul (T.sort (· ≤ ·)) S
  have hsd : (T.sort (· ≤ ·)).foldl (fun acc a => symmDiff acc {a}) S = symmDiff S T := by
    have h1 : ∀ (l : List (Fin (2 * n))) (A : Finset (Fin (2 * n))), l.Nodup →
        l.foldl (fun acc a => symmDiff acc {a}) A = symmDiff A l.toFinset := by
      intro l; induction l with
      | nil => intro A _; ext y; simp [Finset.mem_symmDiff]
      | cons x xs ih =>
        intro A hnd
        rw [List.nodup_cons] at hnd
        rw [List.foldl_cons, ih _ hnd.2, List.toFinset_cons]
        ext y; simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset]
        by_cases h1 : y ∈ A <;> by_cases h2 : y = x <;> by_cases h3 : y ∈ xs <;> simp_all
    rw [h1 _ _ (Finset.sort_nodup _ _)]
    have htf : (T.sort (· ≤ ·)).toFinset = T := by ext x; simp
    rw [htf]
  exact ⟨c, hc, by rwa [hsd] at hceq⟩

private lemma cliffProd_herm_mul (n : ℕ) (S : Finset (Fin (2 * n))) :
    (cliffProd n S).conjTranspose * cliffProd n S = 1 := by
  have hfold : ∀ (l : List (Fin (2 * n))),
      (l.foldl (fun acc a => acc * gammaMat n a) 1).conjTranspose *
        l.foldl (fun acc a => acc * gammaMat n a) 1 = 1 := by
    intro l
    induction l with
    | nil => simp
    | cons a xs ih =>
      rw [List.foldl_cons, one_mul, foldl_mul_acc, Matrix.conjTranspose_mul,
          gammaMat_herm, mul_assoc, ← mul_assoc (gammaMat n a) (gammaMat n a),
          gammaMat_sq, one_mul, ih]
  exact hfold (S.sort (· ≤ ·))

private lemma cliffProd_conj_eq_smul (n : ℕ) (S : Finset (Fin (2 * n))) :
    ∃ c : ℂ, c ≠ 0 ∧ (cliffProd n S).conjTranspose = c • cliffProd n S := by
  have hfold : ∀ (l : List (Fin (2 * n))), l.Nodup →
      ∃ c : ℂ, c ≠ 0 ∧
        (l.foldl (fun acc a => acc * gammaMat n a) 1).conjTranspose =
          c • l.foldl (fun acc a => acc * gammaMat n a) 1 := by
    intro l
    induction l with
    | nil => intro _; exact ⟨1, one_ne_zero, by simp⟩
    | cons a xs ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      obtain ⟨c, hc, hceq⟩ := ih hnd.2
      refine ⟨c * (-1 : ℂ) ^ xs.length, mul_ne_zero hc (pow_ne_zero _ (by norm_num)), ?_⟩
      rw [List.foldl_cons, one_mul, foldl_mul_acc, Matrix.conjTranspose_mul,
          gammaMat_herm, hceq, smul_mul_assoc, list_mul_gamma_comm n a xs hnd.1, smul_smul]
  exact hfold (S.sort (· ≤ ·)) (Finset.sort_nodup _ _)

private lemma chirality_eq (n : ℕ) :
    chirality n = (-Complex.I) ^ n • cliffProd n Finset.univ := by
  rw [cliffProd_univ_eq]
  apply Matrix.ext; intro r s
  simp only [chirality, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  by_cases h : r = s
  · subst h; simp only [if_true]
    rw [← mul_assoc, ← mul_pow, show (-Complex.I) * Complex.I = 1 by simp [Complex.I_mul_I],
      one_pow, one_mul]
  · simp [h]

private lemma chirality_conj_gamma (n : ℕ) (a : Fin (2 * n)) :
    chirality n * gammaMat n a = -(gammaMat n a * chirality n) := by
  apply Matrix.ext; intro r s
  simp only [chirality, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.neg_apply]
  rw [Finset.sum_eq_single r (fun t _ ht => by simp [Ne.symm ht]) (fun h => (h (Finset.mem_univ _)).elim),
      Finset.sum_eq_single s (fun t _ ht => by simp [ht]) (fun h => (h (Finset.mem_univ _)).elim)]
  simp only [if_true, gammaMat_eq]
  set k : Fin n := ⟨a.1 / 2, by omega⟩
  by_cases h : r = Function.update s k (!s k)
  · rw [if_pos h, h, totalSign_update]; ring
  · rw [if_neg h]; ring

end OMA.P_mo_144074

open OMA.P_mo_144074 OMA.S_mo_144074 in
theorem OMA.solution : type_of% @OMA.S_mo_144074.main := by
  intro n
  have hGamma_sq : chirality n * chirality n = 1 := by
    unfold chirality; rw [Matrix.diagonal_mul_diagonal]
    have : (fun s : Fin n → Bool => totalSign s * totalSign s) = 1 := funext totalSign_sq
    rw [this]; exact Matrix.diagonal_one
  have hGamma_herm : (chirality n).conjTranspose = chirality n := by
    apply Matrix.ext; intro r s
    simp only [chirality, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : r = s
    · subst h; simp only [if_true]
      unfold totalSign; rw [star_prod]; exact Finset.prod_congr rfl fun i _ => star_bitSign r i
    · simp [h, Ne.symm h]
  have hstr_odd : ∀ A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ,
      chirality n * A = -(A * chirality n) → supertrace n A = 0 := by
    intro A hA
    unfold supertrace
    have htr : (chirality n * A).trace = -(chirality n * A).trace := by
      calc (chirality n * A).trace
          = (chirality n * (chirality n * A) * chirality n).trace := by
            rw [Matrix.trace_mul_comm, ← mul_assoc, hGamma_sq, one_mul]
        _ = (chirality n * (-(A * chirality n)) * chirality n).trace := by rw [hA]
        _ = -(chirality n * A * (chirality n * chirality n)).trace := by
            simp only [mul_neg, neg_mul, Matrix.trace_neg, mul_assoc]
        _ = -(chirality n * A).trace := by rw [hGamma_sq, mul_one]
    linear_combination (1 / 2 : ℂ) * htr
  refine ⟨gammaMat_anticomm n,
    fun a => ⟨gammaMat_herm n a, gammaMat_sq n a⟩,
    ⟨hGamma_sq, hGamma_herm, chirality_conj_gamma n⟩,
    hstr_odd, ?_, chirality_eq n, ?_, ?_⟩
  · intro A B pA pB hA hB
    unfold supertrace
    cases pA <;> cases pB
    · simp only [Bool.false_eq_true, if_false, Bool.false_and, one_smul] at hA hB ⊢
      rw [mul_sub, Matrix.trace_sub]
      have : (chirality n * (A * B)).trace = (chirality n * (B * A)).trace := by
        calc (chirality n * (A * B)).trace
            = ((chirality n * A) * B).trace := by rw [mul_assoc]
          _ = ((A * chirality n) * B).trace := by rw [hA]
          _ = (A * (chirality n * B)).trace := by rw [mul_assoc]
          _ = ((chirality n * B) * A).trace := Matrix.trace_mul_comm _ _
          _ = (chirality n * (B * A)).trace := by rw [mul_assoc]
      rw [this, sub_self]
    · simp only [Bool.false_eq_true, if_false, if_true, Bool.false_and, one_smul, neg_one_smul] at hA hB ⊢
      apply hstr_odd
      calc chirality n * (A * B - B * A)
          = (chirality n * A) * B - (chirality n * B) * A := by simp [mul_sub, mul_assoc]
        _ = A * (chirality n * B) + B * (chirality n * A) := by
            conv_lhs => rw [hA, hB]
            simp [mul_assoc, neg_mul, sub_eq_add_neg]
        _ = -((A * B - B * A) * chirality n) := by
            rw [hB, hA]; simp [mul_neg, neg_mul, sub_mul, mul_assoc]; abel
    · simp only [Bool.false_eq_true, if_false, if_true, Bool.true_and, one_smul, neg_one_smul] at hA hB ⊢
      apply hstr_odd
      calc chirality n * (A * B - B * A)
          = (chirality n * A) * B - (chirality n * B) * A := by simp [mul_sub, mul_assoc]
        _ = -(A * (chirality n * B)) - B * (chirality n * A) := by
            conv_lhs => rw [hA, hB]
            simp [mul_assoc, neg_mul]
        _ = -((A * B - B * A) * chirality n) := by
            rw [hB, hA]; simp [mul_neg, neg_mul, sub_mul, mul_assoc]; abel
    · simp only [if_true, Bool.true_and, neg_one_smul, sub_neg_eq_add] at hA hB ⊢
      rw [mul_add, Matrix.trace_add]
      have hcyc : (chirality n * (A * B)).trace = -(chirality n * (B * A)).trace := by
        calc (chirality n * (A * B)).trace
            = (B * (chirality n * A)).trace := by rw [← mul_assoc, Matrix.trace_mul_comm]
          _ = (B * (-(A * chirality n))).trace := by rw [hA]
          _ = -((B * A) * chirality n).trace := by simp [mul_neg, Matrix.trace_neg, mul_assoc]
          _ = -(chirality n * (B * A)).trace := by rw [Matrix.trace_mul_comm]
      rw [hcyc, neg_add_cancel]
  · intro S
    unfold supertrace
    by_cases hU : S = Finset.univ
    · subst hU
      rw [if_pos rfl,
          show cliffProd n Finset.univ = Complex.I ^ n • chirality n by
            rw [chirality_eq, smul_smul, ← mul_pow,
                show Complex.I * (-Complex.I) = 1 by simp [Complex.I_mul_I], one_pow, one_smul],
          mul_smul_comm, hGamma_sq, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one,
          Fintype.card_pi, Finset.prod_const, Finset.card_fin, Fintype.card_bool,
          Nat.cast_pow, Nat.cast_ofNat]
    · rw [if_neg hU, chirality_eq, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
      obtain ⟨c, _, hceq⟩ := cliffProd_mul_eq_smul_symmDiff n Finset.univ S
      rw [hceq, Matrix.trace_smul, smul_eq_mul, trace_cliffProd]
      have hne : symmDiff Finset.univ S ≠ ∅ := fun h0 => hU (symmDiff_eq_bot.mp h0).symm
      rw [if_neg hne, mul_zero, mul_zero]
  · rw [Fintype.linearIndependent_iff]
    intro α hsum T
    have hmul := congrArg (fun M => ((cliffProd n T).conjTranspose * M).trace) hsum
    simp only [Matrix.mul_zero, Matrix.trace_zero, Finset.mul_sum, Matrix.trace_sum] at hmul
    rw [Finset.sum_eq_single T] at hmul
    · rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, cliffProd_herm_mul, Matrix.trace_one,
          Fintype.card_pi, Finset.prod_const, Finset.card_fin, Fintype.card_bool,
          Nat.cast_pow, Nat.cast_ofNat] at hmul
      exact (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero _ (by norm_num))
    · intro S _ hST
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      obtain ⟨c1, _, hc1⟩ := cliffProd_conj_eq_smul n T
      obtain ⟨c2, _, hc2⟩ := cliffProd_mul_eq_smul_symmDiff n T S
      rw [hc1, smul_mul_assoc, hc2, smul_smul, Matrix.trace_smul, smul_eq_mul, trace_cliffProd]
      have hne : symmDiff T S ≠ ∅ := fun h0 => hST (symmDiff_eq_bot.mp h0).symm
      rw [if_neg hne, mul_zero, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
