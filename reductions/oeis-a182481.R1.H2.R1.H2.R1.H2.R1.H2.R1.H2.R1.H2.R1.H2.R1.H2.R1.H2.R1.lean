import OMAReductions.R_oeis_a182481_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a182481.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 4050 (cases in [3901, 4050]). -/

namespace OMA.R_oeis_a182481_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_3901 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3901 - 1) ∧ Nat.Prime (6 * k * 3901 + 1) :=
  ⟨58, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3902 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3902 - 1) ∧ Nat.Prime (6 * k * 3902 + 1) :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3903 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3903 - 1) ∧ Nat.Prime (6 * k * 3903 + 1) :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3904 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3904 - 1) ∧ Nat.Prime (6 * k * 3904 + 1) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3905 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3905 - 1) ∧ Nat.Prime (6 * k * 3905 + 1) :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3906 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3906 - 1) ∧ Nat.Prime (6 * k * 3906 + 1) :=
  ⟨60, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3907 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3907 - 1) ∧ Nat.Prime (6 * k * 3907 + 1) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3908 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3908 - 1) ∧ Nat.Prime (6 * k * 3908 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3909 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3909 - 1) ∧ Nat.Prime (6 * k * 3909 + 1) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3910 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3910 - 1) ∧ Nat.Prime (6 * k * 3910 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3911 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3911 - 1) ∧ Nat.Prime (6 * k * 3911 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3912 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3912 - 1) ∧ Nat.Prime (6 * k * 3912 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3913 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3913 - 1) ∧ Nat.Prime (6 * k * 3913 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3914 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3914 - 1) ∧ Nat.Prime (6 * k * 3914 + 1) :=
  ⟨35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3915 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3915 - 1) ∧ Nat.Prime (6 * k * 3915 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3916 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3916 - 1) ∧ Nat.Prime (6 * k * 3916 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3917 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3917 - 1) ∧ Nat.Prime (6 * k * 3917 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3918 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3918 - 1) ∧ Nat.Prime (6 * k * 3918 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3919 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3919 - 1) ∧ Nat.Prime (6 * k * 3919 + 1) :=
  ⟨32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3920 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3920 - 1) ∧ Nat.Prime (6 * k * 3920 + 1) :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3921 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3921 - 1) ∧ Nat.Prime (6 * k * 3921 + 1) :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3922 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3922 - 1) ∧ Nat.Prime (6 * k * 3922 + 1) :=
  ⟨35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3923 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3923 - 1) ∧ Nat.Prime (6 * k * 3923 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3924 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3924 - 1) ∧ Nat.Prime (6 * k * 3924 + 1) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3925 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3925 - 1) ∧ Nat.Prime (6 * k * 3925 + 1) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3926 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3926 - 1) ∧ Nat.Prime (6 * k * 3926 + 1) :=
  ⟨45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3927 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3927 - 1) ∧ Nat.Prime (6 * k * 3927 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3928 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3928 - 1) ∧ Nat.Prime (6 * k * 3928 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3929 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3929 - 1) ∧ Nat.Prime (6 * k * 3929 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3930 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3930 - 1) ∧ Nat.Prime (6 * k * 3930 + 1) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3931 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3931 - 1) ∧ Nat.Prime (6 * k * 3931 + 1) :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3932 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3932 - 1) ∧ Nat.Prime (6 * k * 3932 + 1) :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3933 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3933 - 1) ∧ Nat.Prime (6 * k * 3933 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3934 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3934 - 1) ∧ Nat.Prime (6 * k * 3934 + 1) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3935 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3935 - 1) ∧ Nat.Prime (6 * k * 3935 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3936 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3936 - 1) ∧ Nat.Prime (6 * k * 3936 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3937 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3937 - 1) ∧ Nat.Prime (6 * k * 3937 + 1) :=
  ⟨39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3938 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3938 - 1) ∧ Nat.Prime (6 * k * 3938 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3939 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3939 - 1) ∧ Nat.Prime (6 * k * 3939 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3940 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3940 - 1) ∧ Nat.Prime (6 * k * 3940 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3941 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3941 - 1) ∧ Nat.Prime (6 * k * 3941 + 1) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3942 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3942 - 1) ∧ Nat.Prime (6 * k * 3942 + 1) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3943 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3943 - 1) ∧ Nat.Prime (6 * k * 3943 + 1) :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3944 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3944 - 1) ∧ Nat.Prime (6 * k * 3944 + 1) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3945 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3945 - 1) ∧ Nat.Prime (6 * k * 3945 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3946 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3946 - 1) ∧ Nat.Prime (6 * k * 3946 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3947 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3947 - 1) ∧ Nat.Prime (6 * k * 3947 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3948 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3948 - 1) ∧ Nat.Prime (6 * k * 3948 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3949 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3949 - 1) ∧ Nat.Prime (6 * k * 3949 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3950 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3950 - 1) ∧ Nat.Prime (6 * k * 3950 + 1) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3951 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3951 - 1) ∧ Nat.Prime (6 * k * 3951 + 1) :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3952 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3952 - 1) ∧ Nat.Prime (6 * k * 3952 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3953 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3953 - 1) ∧ Nat.Prime (6 * k * 3953 + 1) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3954 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3954 - 1) ∧ Nat.Prime (6 * k * 3954 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3955 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3955 - 1) ∧ Nat.Prime (6 * k * 3955 + 1) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3956 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3956 - 1) ∧ Nat.Prime (6 * k * 3956 + 1) :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3957 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3957 - 1) ∧ Nat.Prime (6 * k * 3957 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3958 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3958 - 1) ∧ Nat.Prime (6 * k * 3958 + 1) :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3959 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3959 - 1) ∧ Nat.Prime (6 * k * 3959 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3960 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3960 - 1) ∧ Nat.Prime (6 * k * 3960 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3961 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3961 - 1) ∧ Nat.Prime (6 * k * 3961 + 1) :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3962 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3962 - 1) ∧ Nat.Prime (6 * k * 3962 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3963 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3963 - 1) ∧ Nat.Prime (6 * k * 3963 + 1) :=
  ⟨26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3964 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3964 - 1) ∧ Nat.Prime (6 * k * 3964 + 1) :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3965 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3965 - 1) ∧ Nat.Prime (6 * k * 3965 + 1) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3966 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3966 - 1) ∧ Nat.Prime (6 * k * 3966 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3967 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3967 - 1) ∧ Nat.Prime (6 * k * 3967 + 1) :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3968 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3968 - 1) ∧ Nat.Prime (6 * k * 3968 + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3969 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3969 - 1) ∧ Nat.Prime (6 * k * 3969 + 1) :=
  ⟨38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3970 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3970 - 1) ∧ Nat.Prime (6 * k * 3970 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3971 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3971 - 1) ∧ Nat.Prime (6 * k * 3971 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3972 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3972 - 1) ∧ Nat.Prime (6 * k * 3972 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3973 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3973 - 1) ∧ Nat.Prime (6 * k * 3973 + 1) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3974 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3974 - 1) ∧ Nat.Prime (6 * k * 3974 + 1) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3975 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3975 - 1) ∧ Nat.Prime (6 * k * 3975 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3976 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3976 - 1) ∧ Nat.Prime (6 * k * 3976 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3977 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3977 - 1) ∧ Nat.Prime (6 * k * 3977 + 1) :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3978 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3978 - 1) ∧ Nat.Prime (6 * k * 3978 + 1) :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3979 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3979 - 1) ∧ Nat.Prime (6 * k * 3979 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3980 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3980 - 1) ∧ Nat.Prime (6 * k * 3980 + 1) :=
  ⟨22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3981 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3981 - 1) ∧ Nat.Prime (6 * k * 3981 + 1) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3982 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3982 - 1) ∧ Nat.Prime (6 * k * 3982 + 1) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3983 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3983 - 1) ∧ Nat.Prime (6 * k * 3983 + 1) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3984 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3984 - 1) ∧ Nat.Prime (6 * k * 3984 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3985 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3985 - 1) ∧ Nat.Prime (6 * k * 3985 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3986 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3986 - 1) ∧ Nat.Prime (6 * k * 3986 + 1) :=
  ⟨25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3987 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3987 - 1) ∧ Nat.Prime (6 * k * 3987 + 1) :=
  ⟨25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3988 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3988 - 1) ∧ Nat.Prime (6 * k * 3988 + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3989 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3989 - 1) ∧ Nat.Prime (6 * k * 3989 + 1) :=
  ⟨102, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3990 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3990 - 1) ∧ Nat.Prime (6 * k * 3990 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3991 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3991 - 1) ∧ Nat.Prime (6 * k * 3991 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3992 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3992 - 1) ∧ Nat.Prime (6 * k * 3992 + 1) :=
  ⟨55, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3993 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3993 - 1) ∧ Nat.Prime (6 * k * 3993 + 1) :=
  ⟨29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3994 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3994 - 1) ∧ Nat.Prime (6 * k * 3994 + 1) :=
  ⟨22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3995 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3995 - 1) ∧ Nat.Prime (6 * k * 3995 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3996 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3996 - 1) ∧ Nat.Prime (6 * k * 3996 + 1) :=
  ⟨38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3997 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3997 - 1) ∧ Nat.Prime (6 * k * 3997 + 1) :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3998 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3998 - 1) ∧ Nat.Prime (6 * k * 3998 + 1) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3999 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 3999 - 1) ∧ Nat.Prime (6 * k * 3999 + 1) :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4000 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4000 - 1) ∧ Nat.Prime (6 * k * 4000 + 1) :=
  ⟨53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4001 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4001 - 1) ∧ Nat.Prime (6 * k * 4001 + 1) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4002 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4002 - 1) ∧ Nat.Prime (6 * k * 4002 + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4003 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4003 - 1) ∧ Nat.Prime (6 * k * 4003 + 1) :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4004 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4004 - 1) ∧ Nat.Prime (6 * k * 4004 + 1) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4005 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4005 - 1) ∧ Nat.Prime (6 * k * 4005 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4006 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4006 - 1) ∧ Nat.Prime (6 * k * 4006 + 1) :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4007 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4007 - 1) ∧ Nat.Prime (6 * k * 4007 + 1) :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4008 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4008 - 1) ∧ Nat.Prime (6 * k * 4008 + 1) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4009 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4009 - 1) ∧ Nat.Prime (6 * k * 4009 + 1) :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4010 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4010 - 1) ∧ Nat.Prime (6 * k * 4010 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4011 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4011 - 1) ∧ Nat.Prime (6 * k * 4011 + 1) :=
  ⟨32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4012 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4012 - 1) ∧ Nat.Prime (6 * k * 4012 + 1) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4013 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4013 - 1) ∧ Nat.Prime (6 * k * 4013 + 1) :=
  ⟨29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4014 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4014 - 1) ∧ Nat.Prime (6 * k * 4014 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4015 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4015 - 1) ∧ Nat.Prime (6 * k * 4015 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4016 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4016 - 1) ∧ Nat.Prime (6 * k * 4016 + 1) :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4017 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4017 - 1) ∧ Nat.Prime (6 * k * 4017 + 1) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4018 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4018 - 1) ∧ Nat.Prime (6 * k * 4018 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4019 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4019 - 1) ∧ Nat.Prime (6 * k * 4019 + 1) :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4020 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4020 - 1) ∧ Nat.Prime (6 * k * 4020 + 1) :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4021 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4021 - 1) ∧ Nat.Prime (6 * k * 4021 + 1) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4022 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4022 - 1) ∧ Nat.Prime (6 * k * 4022 + 1) :=
  ⟨31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4023 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4023 - 1) ∧ Nat.Prime (6 * k * 4023 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4024 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4024 - 1) ∧ Nat.Prime (6 * k * 4024 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4025 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4025 - 1) ∧ Nat.Prime (6 * k * 4025 + 1) :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4026 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4026 - 1) ∧ Nat.Prime (6 * k * 4026 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4027 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4027 - 1) ∧ Nat.Prime (6 * k * 4027 + 1) :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4028 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4028 - 1) ∧ Nat.Prime (6 * k * 4028 + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4029 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4029 - 1) ∧ Nat.Prime (6 * k * 4029 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4030 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4030 - 1) ∧ Nat.Prime (6 * k * 4030 + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4031 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4031 - 1) ∧ Nat.Prime (6 * k * 4031 + 1) :=
  ⟨25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4032 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4032 - 1) ∧ Nat.Prime (6 * k * 4032 + 1) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4033 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4033 - 1) ∧ Nat.Prime (6 * k * 4033 + 1) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4034 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4034 - 1) ∧ Nat.Prime (6 * k * 4034 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4035 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4035 - 1) ∧ Nat.Prime (6 * k * 4035 + 1) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4036 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4036 - 1) ∧ Nat.Prime (6 * k * 4036 + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4037 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4037 - 1) ∧ Nat.Prime (6 * k * 4037 + 1) :=
  ⟨64, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4038 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4038 - 1) ∧ Nat.Prime (6 * k * 4038 + 1) :=
  ⟨26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4039 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4039 - 1) ∧ Nat.Prime (6 * k * 4039 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4040 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4040 - 1) ∧ Nat.Prime (6 * k * 4040 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4041 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4041 - 1) ∧ Nat.Prime (6 * k * 4041 + 1) :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4042 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4042 - 1) ∧ Nat.Prime (6 * k * 4042 + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4043 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4043 - 1) ∧ Nat.Prime (6 * k * 4043 + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4044 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4044 - 1) ∧ Nat.Prime (6 * k * 4044 + 1) :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4045 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4045 - 1) ∧ Nat.Prime (6 * k * 4045 + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4046 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4046 - 1) ∧ Nat.Prime (6 * k * 4046 + 1) :=
  ⟨37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4047 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4047 - 1) ∧ Nat.Prime (6 * k * 4047 + 1) :=
  ⟨40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4048 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4048 - 1) ∧ Nat.Prime (6 * k * 4048 + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4049 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4049 - 1) ∧ Nat.Prime (6 * k * 4049 + 1) :=
  ⟨55, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4050 : ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * 4050 - 1) ∧ Nat.Prime (6 * k * 4050 + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩

private theorem block_3901_3925 (n : ℕ) (hlo : 3901 ≤ n) (hhi : n ≤ 3925) :
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1) := by
  interval_cases n
  · exact exists_3901
  · exact exists_3902
  · exact exists_3903
  · exact exists_3904
  · exact exists_3905
  · exact exists_3906
  · exact exists_3907
  · exact exists_3908
  · exact exists_3909
  · exact exists_3910
  · exact exists_3911
  · exact exists_3912
  · exact exists_3913
  · exact exists_3914
  · exact exists_3915
  · exact exists_3916
  · exact exists_3917
  · exact exists_3918
  · exact exists_3919
  · exact exists_3920
  · exact exists_3921
  · exact exists_3922
  · exact exists_3923
  · exact exists_3924
  · exact exists_3925
private theorem block_3926_3950 (n : ℕ) (hlo : 3926 ≤ n) (hhi : n ≤ 3950) :
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1) := by
  interval_cases n
  · exact exists_3926
  · exact exists_3927
  · exact exists_3928
  · exact exists_3929
  · exact exists_3930
  · exact exists_3931
  · exact exists_3932
  · exact exists_3933
  · exact exists_3934
  · exact exists_3935
  · exact exists_3936
  · exact exists_3937
  · exact exists_3938
  · exact exists_3939
  · exact exists_3940
  · exact exists_3941
  · exact exists_3942
  · exact exists_3943
  · exact exists_3944
  · exact exists_3945
  · exact exists_3946
  · exact exists_3947
  · exact exists_3948
  · exact exists_3949
  · exact exists_3950
private theorem block_3951_3975 (n : ℕ) (hlo : 3951 ≤ n) (hhi : n ≤ 3975) :
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1) := by
  interval_cases n
  · exact exists_3951
  · exact exists_3952
  · exact exists_3953
  · exact exists_3954
  · exact exists_3955
  · exact exists_3956
  · exact exists_3957
  · exact exists_3958
  · exact exists_3959
  · exact exists_3960
  · exact exists_3961
  · exact exists_3962
  · exact exists_3963
  · exact exists_3964
  · exact exists_3965
  · exact exists_3966
  · exact exists_3967
  · exact exists_3968
  · exact exists_3969
  · exact exists_3970
  · exact exists_3971
  · exact exists_3972
  · exact exists_3973
  · exact exists_3974
  · exact exists_3975
private theorem block_3976_4000 (n : ℕ) (hlo : 3976 ≤ n) (hhi : n ≤ 4000) :
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1) := by
  interval_cases n
  · exact exists_3976
  · exact exists_3977
  · exact exists_3978
  · exact exists_3979
  · exact exists_3980
  · exact exists_3981
  · exact exists_3982
  · exact exists_3983
  · exact exists_3984
  · exact exists_3985
  · exact exists_3986
  · exact exists_3987
  · exact exists_3988
  · exact exists_3989
  · exact exists_3990
  · exact exists_3991
  · exact exists_3992
  · exact exists_3993
  · exact exists_3994
  · exact exists_3995
  · exact exists_3996
  · exact exists_3997
  · exact exists_3998
  · exact exists_3999
  · exact exists_4000
private theorem block_4001_4025 (n : ℕ) (hlo : 4001 ≤ n) (hhi : n ≤ 4025) :
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1) := by
  interval_cases n
  · exact exists_4001
  · exact exists_4002
  · exact exists_4003
  · exact exists_4004
  · exact exists_4005
  · exact exists_4006
  · exact exists_4007
  · exact exists_4008
  · exact exists_4009
  · exact exists_4010
  · exact exists_4011
  · exact exists_4012
  · exact exists_4013
  · exact exists_4014
  · exact exists_4015
  · exact exists_4016
  · exact exists_4017
  · exact exists_4018
  · exact exists_4019
  · exact exists_4020
  · exact exists_4021
  · exact exists_4022
  · exact exists_4023
  · exact exists_4024
  · exact exists_4025
private theorem block_4026_4050 (n : ℕ) (hlo : 4026 ≤ n) (hhi : n ≤ 4050) :
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1) := by
  interval_cases n
  · exact exists_4026
  · exact exists_4027
  · exact exists_4028
  · exact exists_4029
  · exact exists_4030
  · exact exists_4031
  · exact exists_4032
  · exact exists_4033
  · exact exists_4034
  · exact exists_4035
  · exact exists_4036
  · exact exists_4037
  · exact exists_4038
  · exact exists_4039
  · exact exists_4040
  · exact exists_4041
  · exact exists_4042
  · exact exists_4043
  · exact exists_4044
  · exact exists_4045
  · exact exists_4046
  · exact exists_4047
  · exact exists_4048
  · exact exists_4049
  · exact exists_4050

private theorem of_range (n : ℕ) (hlo : 3901 ≤ n) (hN : n ≤ 4050) :
    ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1) := by
  rcases Nat.lt_or_ge n 3926 with h3926 | h3926
  · exact block_3901_3925 n hlo (Nat.lt_succ_iff.mp h3926)
  rcases Nat.lt_or_ge n 3951 with h3951 | h3951
  · exact block_3926_3950 n h3926 (Nat.lt_succ_iff.mp h3951)
  rcases Nat.lt_or_ge n 3976 with h3976 | h3976
  · exact block_3951_3975 n h3951 (Nat.lt_succ_iff.mp h3976)
  rcases Nat.lt_or_ge n 4001 with h4001 | h4001
  · exact block_3976_4000 n h3976 (Nat.lt_succ_iff.mp h4001)
  rcases Nat.lt_or_ge n 4026 with h4026 | h4026
  · exact block_4001_4025 n h4001 (Nat.lt_succ_iff.mp h4026)
  exact block_4026_4050 n h4026 hN

def H1 : Prop := ∀ n : ℕ, 3900 < n → n ≤ 4050 → ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1)

def H2 : Prop := ∀ n : ℕ, 4050 < n → ∃ k : ℕ, 0 < k ∧ Nat.Prime (6 * k * n - 1) ∧ Nat.Prime (6 * k * n + 1)

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 3901 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a182481_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 4050
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a182481_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
