import OMAReductions.R_Andrica_andrica_conjecture_R1_H1_R2_H1_R1

-- Step Andrica.andrica_conjecture.R1.H1.R2.H1.R1.H1: hypothesis H1 of reduction Andrica.andrica_conjecture.R1.H1.R2.H1.R1
-- Credit: @chrisneeley

private def noOddDiv : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel + 1, y, d, x =>
    if d ≥ x then true
    else if y % d == 0 then false
    else noOddDiv fuel y (d + 2) x

private lemma noOddDiv_sound (fuel y d x : ℕ) (hodd : d % 2 = 1)
    (h : noOddDiv fuel y d x = true) :
    ∀ q : ℕ, d ≤ q → q < x → q % 2 = 1 → ¬ q ∣ y := by
  induction fuel generalizing d with
  | zero => simp [noOddDiv] at h
  | succ fuel ih =>
    simp only [noOddDiv] at h
    split_ifs at h with h1 h2
    · intro q hq1 hq2 _
      omega
    · intro q hq1 hq2 hqodd
      rcases eq_or_lt_of_le hq1 with rfl | hlt
      · intro hdvd
        have hmod : y % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
        simp [hmod] at h2
      · exact ih (d + 2) (by omega) h q (by omega) hq2 hqodd

private def checkWitness (x y : ℕ) : Bool :=
  decide (x * (x - 1) < y ∧ y < x ^ 2 ∧ (y % 6 = 1 ∨ y % 6 = 5)) &&
  noOddDiv 200 y 5 x

private lemma checkWitness_sound (x y : ℕ) (h : checkWitness x y = true) :
    ∃ y' ∈ Finset.Ioo (x * (x - 1)) (x ^ 2),
      (y' % 6 = 1 ∨ y' % 6 = 5) ∧ ∀ q : ℕ, q.Prime → 5 ≤ q → q < x → ¬ q ∣ y' := by
  simp only [checkWitness, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hlo, hhi, hmod6⟩, hnodiv⟩
  refine ⟨y, Finset.mem_Ioo.mpr ⟨hlo, hhi⟩, hmod6, fun q hqp hq5 hqx => ?_⟩
  have hqodd : q % 2 = 1 := by
    have hne2 : q ≠ 2 := by omega
    have := hqp.eq_two_or_odd
    omega
  exact noOddDiv_sound 200 y 5 x (by omega) hnodiv q hq5 hqx hqodd

private def witnesses : Array ℕ := #[
  1123, 1277, 1409, 1567, 1723, 1901, 2081, 2267, 2459, 2657, 2879, 3083, 3307, 3541, 3793, 4049, 4297, 4561, 4831, 5113, 5407, 5701, 6007, 6323, 6653, 6977, 7321, 7669, 8011, 8377, 8747, 9127, 9511, 9901, 10303, 10723, 11131, 11579, 12007, 12433, 12889, 13367, 13807, 14281, 14767, 15259, 15761, 16267, 16787, 17293, 17827, 18367, 18911, 19463, 20023, 20593, 21179, 21757, 22367, 22961, 23563, 24181, 24809, 25447, 26083, 26737, 27397, 28057, 28751, 29423, 30103, 30803, 31511, 32233, 32957, 33679, 34421, 35159, 35911, 36677, 37447, 38231, 39019, 39821, 40609, 41413, 42239, 43063, 43891, 44741, 45587, 46441, 47309, 48187, 49069, 49957, 50857, 51767, 52673, 53593, 54539, 55469, 56417, 57367, 58337, 59333, 60271, 61261, 62273, 63277, 64271, 65287, 66337, 67343, 68389, 69439, 70501, 71563, 72643, 73721, 74821, 75913, 77017, 78121, 79259, 80387, 81517, 82657, 83813, 84977, 86143, 87323, 88513, 89753, 90907, 92119, 93337, 94559, 95791, 97039, 98297, 99551, 100811, 102101, 103387, 104659, 105953, 107269, 108571, 109897, 111227
]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private lemma all_ok :
    (List.range 151).all (fun i => checkWitness (34 + 2 * i) (witnesses.getD i 0)) = true := by
  decide

theorem OMA.solution : OMA.R_Andrica_andrica_conjecture_R1_H1_R2_H1_R1.H1 := by
  intro x hlo hhi heven
  have h := List.all_eq_true.mp all_ok ((x - 34) / 2) (List.mem_range.mpr (by omega))
  rw [show 34 + 2 * ((x - 34) / 2) = x by omega] at h
  exact checkWitness_sound x _ h
