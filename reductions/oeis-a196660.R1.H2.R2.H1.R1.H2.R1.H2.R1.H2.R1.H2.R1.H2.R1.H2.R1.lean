import OMAReductions.R_oeis_a196660_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a196660.R1.H2.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 2071 (cases in [1922, 2071]). -/

namespace OMA.R_oeis_a196660_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private lemma pow_bits (p a n : ℕ) :
    ((n.bits.foldr (fun b v => (if b then v * v * a else v * v) % p) 1 : ℕ) : ZMod p) = (a : ZMod p) ^ n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n hb ih =>
    rw [Nat.bits_append_bit n b hb, List.foldr_cons, ZMod.natCast_mod]
    cases b <;> simp [Nat.bit_val, Nat.cast_mul, ih, two_mul, pow_add]

private lemma lucas_prime (p a : ℕ) (factors : List ℕ) (h1 : 1 < p) (hf : factors.prod = p - 1)
    (hp : ∀ q ∈ factors, q.Prime)
    (hc : let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
      v (p - 1) = 1 ∧ factors.all (fun q => decide (v ((p - 1) / q) ≠ 1)) = true) : p.Prime := by
  let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
  change v (p - 1) = 1 ∧ factors.all (fun q => decide (v ((p - 1) / q) ≠ 1)) = true at hc
  have hpow (n : ℕ) : (v n : ZMod p) = (a : ZMod p) ^ n := pow_bits p a n
  have hlt (n : ℕ) : v n < p := by
    cases hb : n.bits with
    | nil => dsimp only [v]; rw [hb]; exact h1
    | cons b bs =>
      dsimp only [v]; rw [hb, List.foldr_cons]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · rw [← hpow, hc.1, Nat.cast_one]
  · intro q hq hd
    have hmem : q ∈ factors := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
      (fun b hb => Nat.prime_iff.mp (hp b hb)) (hf ▸ hd)
    have hv : v ((p - 1) / q) ≠ 1 := of_decide_eq_true (List.all_eq_true.mp hc.2 q hmem)
    rw [← hpow]
    intro heq
    haveI : Fact (1 < p) := ⟨h1⟩
    have := congr_arg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (hlt _), ZMod.val_one] at this
    exact hv this

private theorem exists_1922 (ho : Odd 1922) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1922) ∣ p + 1 ∧ p < 1922 * 1922 :=
  by exact absurd ho (by decide)
private theorem exists_1923 (ho : Odd 1923) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1923) ∣ p + 1 ∧ p < 1923 * 1923 :=
  ⟨7691, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1924 (ho : Odd 1924) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1924) ∣ p + 1 ∧ p < 1924 * 1924 :=
  by exact absurd ho (by decide)
private theorem exists_1925 (ho : Odd 1925) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1925) ∣ p + 1 ∧ p < 1925 * 1925 :=
  ⟨7699, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1926 (ho : Odd 1926) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1926) ∣ p + 1 ∧ p < 1926 * 1926 :=
  by exact absurd ho (by decide)
private theorem exists_1927 (ho : Odd 1927) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1927) ∣ p + 1 ∧ p < 1927 * 1927 :=
  ⟨3853, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1928 (ho : Odd 1928) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1928) ∣ p + 1 ∧ p < 1928 * 1928 :=
  by exact absurd ho (by decide)
private theorem exists_1929 (ho : Odd 1929) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1929) ∣ p + 1 ∧ p < 1929 * 1929 :=
  ⟨19289, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1930 (ho : Odd 1930) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1930) ∣ p + 1 ∧ p < 1930 * 1930 :=
  by exact absurd ho (by decide)
private theorem exists_1931 (ho : Odd 1931) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1931) ∣ p + 1 ∧ p < 1931 * 1931 :=
  ⟨7723, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1932 (ho : Odd 1932) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1932) ∣ p + 1 ∧ p < 1932 * 1932 :=
  by exact absurd ho (by decide)
private theorem exists_1933 (ho : Odd 1933) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1933) ∣ p + 1 ∧ p < 1933 * 1933 :=
  ⟨11597, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1934 (ho : Odd 1934) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1934) ∣ p + 1 ∧ p < 1934 * 1934 :=
  by exact absurd ho (by decide)
private theorem exists_1935 (ho : Odd 1935) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1935) ∣ p + 1 ∧ p < 1935 * 1935 :=
  ⟨38699, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1936 (ho : Odd 1936) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1936) ∣ p + 1 ∧ p < 1936 * 1936 :=
  by exact absurd ho (by decide)
private theorem exists_1937 (ho : Odd 1937) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1937) ∣ p + 1 ∧ p < 1937 * 1937 :=
  ⟨11621, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1938 (ho : Odd 1938) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1938) ∣ p + 1 ∧ p < 1938 * 1938 :=
  by exact absurd ho (by decide)
private theorem exists_1939 (ho : Odd 1939) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1939) ∣ p + 1 ∧ p < 1939 * 1939 :=
  ⟨3877, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1940 (ho : Odd 1940) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1940) ∣ p + 1 ∧ p < 1940 * 1940 :=
  by exact absurd ho (by decide)
private theorem exists_1941 (ho : Odd 1941) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1941) ∣ p + 1 ∧ p < 1941 * 1941 :=
  ⟨3881, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1942 (ho : Odd 1942) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1942) ∣ p + 1 ∧ p < 1942 * 1942 :=
  by exact absurd ho (by decide)
private theorem exists_1943 (ho : Odd 1943) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1943) ∣ p + 1 ∧ p < 1943 * 1943 :=
  ⟨11657, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1944 (ho : Odd 1944) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1944) ∣ p + 1 ∧ p < 1944 * 1944 :=
  by exact absurd ho (by decide)
private theorem exists_1945 (ho : Odd 1945) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1945) ∣ p + 1 ∧ p < 1945 * 1945 :=
  ⟨3889, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1946 (ho : Odd 1946) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1946) ∣ p + 1 ∧ p < 1946 * 1946 :=
  by exact absurd ho (by decide)
private theorem exists_1947 (ho : Odd 1947) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1947) ∣ p + 1 ∧ p < 1947 * 1947 :=
  ⟨11681, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1948 (ho : Odd 1948) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1948) ∣ p + 1 ∧ p < 1948 * 1948 :=
  by exact absurd ho (by decide)
private theorem exists_1949 (ho : Odd 1949) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1949) ∣ p + 1 ∧ p < 1949 * 1949 :=
  ⟨19489, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1950 (ho : Odd 1950) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1950) ∣ p + 1 ∧ p < 1950 * 1950 :=
  by exact absurd ho (by decide)
private theorem exists_1951 (ho : Odd 1951) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1951) ∣ p + 1 ∧ p < 1951 * 1951 :=
  ⟨15607, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1952 (ho : Odd 1952) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1952) ∣ p + 1 ∧ p < 1952 * 1952 :=
  by exact absurd ho (by decide)
private theorem exists_1953 (ho : Odd 1953) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1953) ∣ p + 1 ∧ p < 1953 * 1953 :=
  ⟨11717, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1954 (ho : Odd 1954) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1954) ∣ p + 1 ∧ p < 1954 * 1954 :=
  by exact absurd ho (by decide)
private theorem exists_1955 (ho : Odd 1955) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1955) ∣ p + 1 ∧ p < 1955 * 1955 :=
  ⟨23459, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1956 (ho : Odd 1956) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1956) ∣ p + 1 ∧ p < 1956 * 1956 :=
  by exact absurd ho (by decide)
private theorem exists_1957 (ho : Odd 1957) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1957) ∣ p + 1 ∧ p < 1957 * 1957 :=
  ⟨27397, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1958 (ho : Odd 1958) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1958) ∣ p + 1 ∧ p < 1958 * 1958 :=
  by exact absurd ho (by decide)
private theorem exists_1959 (ho : Odd 1959) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1959) ∣ p + 1 ∧ p < 1959 * 1959 :=
  ⟨3917, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1960 (ho : Odd 1960) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1960) ∣ p + 1 ∧ p < 1960 * 1960 :=
  by exact absurd ho (by decide)
private theorem exists_1961 (ho : Odd 1961) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1961) ∣ p + 1 ∧ p < 1961 * 1961 :=
  ⟨19609, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1962 (ho : Odd 1962) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1962) ∣ p + 1 ∧ p < 1962 * 1962 :=
  by exact absurd ho (by decide)
private theorem exists_1963 (ho : Odd 1963) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1963) ∣ p + 1 ∧ p < 1963 * 1963 :=
  ⟨11777, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1964 (ho : Odd 1964) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1964) ∣ p + 1 ∧ p < 1964 * 1964 :=
  by exact absurd ho (by decide)
private theorem exists_1965 (ho : Odd 1965) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1965) ∣ p + 1 ∧ p < 1965 * 1965 :=
  ⟨3929, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1966 (ho : Odd 1966) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1966) ∣ p + 1 ∧ p < 1966 * 1966 :=
  by exact absurd ho (by decide)
private theorem exists_1967 (ho : Odd 1967) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1967) ∣ p + 1 ∧ p < 1967 * 1967 :=
  ⟨7867, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1968 (ho : Odd 1968) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1968) ∣ p + 1 ∧ p < 1968 * 1968 :=
  by exact absurd ho (by decide)
private theorem exists_1969 (ho : Odd 1969) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1969) ∣ p + 1 ∧ p < 1969 * 1969 :=
  ⟨11813, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1970 (ho : Odd 1970) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1970) ∣ p + 1 ∧ p < 1970 * 1970 :=
  by exact absurd ho (by decide)
private theorem exists_1971 (ho : Odd 1971) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1971) ∣ p + 1 ∧ p < 1971 * 1971 :=
  ⟨7883, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1972 (ho : Odd 1972) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1972) ∣ p + 1 ∧ p < 1972 * 1972 :=
  by exact absurd ho (by decide)
private theorem exists_1973 (ho : Odd 1973) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1973) ∣ p + 1 ∧ p < 1973 * 1973 :=
  ⟨31567, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1974 (ho : Odd 1974) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1974) ∣ p + 1 ∧ p < 1974 * 1974 :=
  by exact absurd ho (by decide)
private theorem exists_1975 (ho : Odd 1975) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1975) ∣ p + 1 ∧ p < 1975 * 1975 :=
  ⟨39499, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1976 (ho : Odd 1976) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1976) ∣ p + 1 ∧ p < 1976 * 1976 :=
  by exact absurd ho (by decide)
private theorem exists_1977 (ho : Odd 1977) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1977) ∣ p + 1 ∧ p < 1977 * 1977 :=
  ⟨7907, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1978 (ho : Odd 1978) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1978) ∣ p + 1 ∧ p < 1978 * 1978 :=
  by exact absurd ho (by decide)
private theorem exists_1979 (ho : Odd 1979) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1979) ∣ p + 1 ∧ p < 1979 * 1979 :=
  ⟨23747, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1980 (ho : Odd 1980) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1980) ∣ p + 1 ∧ p < 1980 * 1980 :=
  by exact absurd ho (by decide)
private theorem exists_1981 (ho : Odd 1981) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1981) ∣ p + 1 ∧ p < 1981 * 1981 :=
  ⟨27733, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1982 (ho : Odd 1982) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1982) ∣ p + 1 ∧ p < 1982 * 1982 :=
  by exact absurd ho (by decide)
private theorem exists_1983 (ho : Odd 1983) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1983) ∣ p + 1 ∧ p < 1983 * 1983 :=
  ⟨11897, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1984 (ho : Odd 1984) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1984) ∣ p + 1 ∧ p < 1984 * 1984 :=
  by exact absurd ho (by decide)
private theorem exists_1985 (ho : Odd 1985) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1985) ∣ p + 1 ∧ p < 1985 * 1985 :=
  ⟨11909, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1986 (ho : Odd 1986) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1986) ∣ p + 1 ∧ p < 1986 * 1986 :=
  by exact absurd ho (by decide)
private theorem exists_1987 (ho : Odd 1987) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1987) ∣ p + 1 ∧ p < 1987 * 1987 :=
  ⟨27817, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1988 (ho : Odd 1988) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1988) ∣ p + 1 ∧ p < 1988 * 1988 :=
  by exact absurd ho (by decide)
private theorem exists_1989 (ho : Odd 1989) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1989) ∣ p + 1 ∧ p < 1989 * 1989 :=
  ⟨11933, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1990 (ho : Odd 1990) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1990) ∣ p + 1 ∧ p < 1990 * 1990 :=
  by exact absurd ho (by decide)
private theorem exists_1991 (ho : Odd 1991) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1991) ∣ p + 1 ∧ p < 1991 * 1991 :=
  ⟨7963, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1992 (ho : Odd 1992) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1992) ∣ p + 1 ∧ p < 1992 * 1992 :=
  by exact absurd ho (by decide)
private theorem exists_1993 (ho : Odd 1993) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1993) ∣ p + 1 ∧ p < 1993 * 1993 :=
  ⟨27901, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1994 (ho : Odd 1994) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1994) ∣ p + 1 ∧ p < 1994 * 1994 :=
  by exact absurd ho (by decide)
private theorem exists_1995 (ho : Odd 1995) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1995) ∣ p + 1 ∧ p < 1995 * 1995 :=
  ⟨3989, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1996 (ho : Odd 1996) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1996) ∣ p + 1 ∧ p < 1996 * 1996 :=
  by exact absurd ho (by decide)
private theorem exists_1997 (ho : Odd 1997) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1997) ∣ p + 1 ∧ p < 1997 * 1997 :=
  ⟨11981, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1998 (ho : Odd 1998) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1998) ∣ p + 1 ∧ p < 1998 * 1998 :=
  by exact absurd ho (by decide)
private theorem exists_1999 (ho : Odd 1999) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1999) ∣ p + 1 ∧ p < 1999 * 1999 :=
  ⟨15991, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2000 (ho : Odd 2000) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2000) ∣ p + 1 ∧ p < 2000 * 2000 :=
  by exact absurd ho (by decide)
private theorem exists_2001 (ho : Odd 2001) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2001) ∣ p + 1 ∧ p < 2001 * 2001 :=
  ⟨4001, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2002 (ho : Odd 2002) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2002) ∣ p + 1 ∧ p < 2002 * 2002 :=
  by exact absurd ho (by decide)
private theorem exists_2003 (ho : Odd 2003) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2003) ∣ p + 1 ∧ p < 2003 * 2003 :=
  ⟨8011, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2004 (ho : Odd 2004) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2004) ∣ p + 1 ∧ p < 2004 * 2004 :=
  by exact absurd ho (by decide)
private theorem exists_2005 (ho : Odd 2005) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2005) ∣ p + 1 ∧ p < 2005 * 2005 :=
  ⟨28069, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2006 (ho : Odd 2006) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2006) ∣ p + 1 ∧ p < 2006 * 2006 :=
  by exact absurd ho (by decide)
private theorem exists_2007 (ho : Odd 2007) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2007) ∣ p + 1 ∧ p < 2007 * 2007 :=
  ⟨4013, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2008 (ho : Odd 2008) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2008) ∣ p + 1 ∧ p < 2008 * 2008 :=
  by exact absurd ho (by decide)
private theorem exists_2009 (ho : Odd 2009) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2009) ∣ p + 1 ∧ p < 2009 * 2009 :=
  ⟨20089, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2010 (ho : Odd 2010) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2010) ∣ p + 1 ∧ p < 2010 * 2010 :=
  by exact absurd ho (by decide)
private theorem exists_2011 (ho : Odd 2011) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2011) ∣ p + 1 ∧ p < 2011 * 2011 :=
  ⟨4021, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2012 (ho : Odd 2012) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2012) ∣ p + 1 ∧ p < 2012 * 2012 :=
  by exact absurd ho (by decide)
private theorem exists_2013 (ho : Odd 2013) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2013) ∣ p + 1 ∧ p < 2013 * 2013 :=
  ⟨16103, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2014 (ho : Odd 2014) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2014) ∣ p + 1 ∧ p < 2014 * 2014 :=
  by exact absurd ho (by decide)
private theorem exists_2015 (ho : Odd 2015) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2015) ∣ p + 1 ∧ p < 2015 * 2015 :=
  ⟨8059, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2016 (ho : Odd 2016) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2016) ∣ p + 1 ∧ p < 2016 * 2016 :=
  by exact absurd ho (by decide)
private theorem exists_2017 (ho : Odd 2017) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2017) ∣ p + 1 ∧ p < 2017 * 2017 :=
  ⟨12101, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2018 (ho : Odd 2018) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2018) ∣ p + 1 ∧ p < 2018 * 2018 :=
  by exact absurd ho (by decide)
private theorem exists_2019 (ho : Odd 2019) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2019) ∣ p + 1 ∧ p < 2019 * 2019 :=
  ⟨12113, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2020 (ho : Odd 2020) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2020) ∣ p + 1 ∧ p < 2020 * 2020 :=
  by exact absurd ho (by decide)
private theorem exists_2021 (ho : Odd 2021) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2021) ∣ p + 1 ∧ p < 2021 * 2021 :=
  ⟨24251, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2022 (ho : Odd 2022) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2022) ∣ p + 1 ∧ p < 2022 * 2022 :=
  by exact absurd ho (by decide)
private theorem exists_2023 (ho : Odd 2023) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2023) ∣ p + 1 ∧ p < 2023 * 2023 :=
  ⟨16183, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2024 (ho : Odd 2024) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2024) ∣ p + 1 ∧ p < 2024 * 2024 :=
  by exact absurd ho (by decide)
private theorem exists_2025 (ho : Odd 2025) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2025) ∣ p + 1 ∧ p < 2025 * 2025 :=
  ⟨4049, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2026 (ho : Odd 2026) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2026) ∣ p + 1 ∧ p < 2026 * 2026 :=
  by exact absurd ho (by decide)
private theorem exists_2027 (ho : Odd 2027) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2027) ∣ p + 1 ∧ p < 2027 * 2027 :=
  ⟨12161, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2028 (ho : Odd 2028) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2028) ∣ p + 1 ∧ p < 2028 * 2028 :=
  by exact absurd ho (by decide)
private theorem exists_2029 (ho : Odd 2029) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2029) ∣ p + 1 ∧ p < 2029 * 2029 :=
  ⟨4057, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2030 (ho : Odd 2030) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2030) ∣ p + 1 ∧ p < 2030 * 2030 :=
  by exact absurd ho (by decide)
private theorem exists_2031 (ho : Odd 2031) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2031) ∣ p + 1 ∧ p < 2031 * 2031 :=
  ⟨8123, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2032 (ho : Odd 2032) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2032) ∣ p + 1 ∧ p < 2032 * 2032 :=
  by exact absurd ho (by decide)
private theorem exists_2033 (ho : Odd 2033) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2033) ∣ p + 1 ∧ p < 2033 * 2033 :=
  ⟨12197, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2034 (ho : Odd 2034) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2034) ∣ p + 1 ∧ p < 2034 * 2034 :=
  by exact absurd ho (by decide)
private theorem exists_2035 (ho : Odd 2035) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2035) ∣ p + 1 ∧ p < 2035 * 2035 :=
  ⟨24419, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2036 (ho : Odd 2036) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2036) ∣ p + 1 ∧ p < 2036 * 2036 :=
  by exact absurd ho (by decide)
private theorem exists_2037 (ho : Odd 2037) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2037) ∣ p + 1 ∧ p < 2037 * 2037 :=
  ⟨4073, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2038 (ho : Odd 2038) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2038) ∣ p + 1 ∧ p < 2038 * 2038 :=
  by exact absurd ho (by decide)
private theorem exists_2039 (ho : Odd 2039) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2039) ∣ p + 1 ∧ p < 2039 * 2039 :=
  ⟨20389, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2040 (ho : Odd 2040) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2040) ∣ p + 1 ∧ p < 2040 * 2040 :=
  by exact absurd ho (by decide)
private theorem exists_2041 (ho : Odd 2041) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2041) ∣ p + 1 ∧ p < 2041 * 2041 :=
  ⟨28573, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2042 (ho : Odd 2042) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2042) ∣ p + 1 ∧ p < 2042 * 2042 :=
  by exact absurd ho (by decide)
private theorem exists_2043 (ho : Odd 2043) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2043) ∣ p + 1 ∧ p < 2043 * 2043 :=
  ⟨8171, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2044 (ho : Odd 2044) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2044) ∣ p + 1 ∧ p < 2044 * 2044 :=
  by exact absurd ho (by decide)
private theorem exists_2045 (ho : Odd 2045) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2045) ∣ p + 1 ∧ p < 2045 * 2045 :=
  ⟨8179, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2046 (ho : Odd 2046) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2046) ∣ p + 1 ∧ p < 2046 * 2046 :=
  by exact absurd ho (by decide)
private theorem exists_2047 (ho : Odd 2047) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2047) ∣ p + 1 ∧ p < 2047 * 2047 :=
  ⟨4093, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2048 (ho : Odd 2048) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2048) ∣ p + 1 ∧ p < 2048 * 2048 :=
  by exact absurd ho (by decide)
private theorem exists_2049 (ho : Odd 2049) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2049) ∣ p + 1 ∧ p < 2049 * 2049 :=
  ⟨32783, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2050 (ho : Odd 2050) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2050) ∣ p + 1 ∧ p < 2050 * 2050 :=
  by exact absurd ho (by decide)
private theorem exists_2051 (ho : Odd 2051) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2051) ∣ p + 1 ∧ p < 2051 * 2051 :=
  ⟨20509, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2052 (ho : Odd 2052) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2052) ∣ p + 1 ∧ p < 2052 * 2052 :=
  by exact absurd ho (by decide)
private theorem exists_2053 (ho : Odd 2053) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2053) ∣ p + 1 ∧ p < 2053 * 2053 :=
  ⟨53377, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2054 (ho : Odd 2054) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2054) ∣ p + 1 ∧ p < 2054 * 2054 :=
  by exact absurd ho (by decide)
private theorem exists_2055 (ho : Odd 2055) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2055) ∣ p + 1 ∧ p < 2055 * 2055 :=
  ⟨8219, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2056 (ho : Odd 2056) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2056) ∣ p + 1 ∧ p < 2056 * 2056 :=
  by exact absurd ho (by decide)
private theorem exists_2057 (ho : Odd 2057) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2057) ∣ p + 1 ∧ p < 2057 * 2057 :=
  ⟨24683, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2058 (ho : Odd 2058) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2058) ∣ p + 1 ∧ p < 2058 * 2058 :=
  by exact absurd ho (by decide)
private theorem exists_2059 (ho : Odd 2059) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2059) ∣ p + 1 ∧ p < 2059 * 2059 :=
  ⟨37061, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2060 (ho : Odd 2060) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2060) ∣ p + 1 ∧ p < 2060 * 2060 :=
  by exact absurd ho (by decide)
private theorem exists_2061 (ho : Odd 2061) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2061) ∣ p + 1 ∧ p < 2061 * 2061 :=
  ⟨8243, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2062 (ho : Odd 2062) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2062) ∣ p + 1 ∧ p < 2062 * 2062 :=
  by exact absurd ho (by decide)
private theorem exists_2063 (ho : Odd 2063) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2063) ∣ p + 1 ∧ p < 2063 * 2063 :=
  ⟨12377, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2064 (ho : Odd 2064) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2064) ∣ p + 1 ∧ p < 2064 * 2064 :=
  by exact absurd ho (by decide)
private theorem exists_2065 (ho : Odd 2065) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2065) ∣ p + 1 ∧ p < 2065 * 2065 :=
  ⟨4129, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2066 (ho : Odd 2066) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2066) ∣ p + 1 ∧ p < 2066 * 2066 :=
  by exact absurd ho (by decide)
private theorem exists_2067 (ho : Odd 2067) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2067) ∣ p + 1 ∧ p < 2067 * 2067 :=
  ⟨4133, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2068 (ho : Odd 2068) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2068) ∣ p + 1 ∧ p < 2068 * 2068 :=
  by exact absurd ho (by decide)
private theorem exists_2069 (ho : Odd 2069) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2069) ∣ p + 1 ∧ p < 2069 * 2069 :=
  ⟨12413, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_2070 (ho : Odd 2070) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2070) ∣ p + 1 ∧ p < 2070 * 2070 :=
  by exact absurd ho (by decide)
private theorem exists_2071 (ho : Odd 2071) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 2071) ∣ p + 1 ∧ p < 2071 * 2071 :=
  ⟨16567, (by norm_num), by norm_num, by norm_num⟩

private theorem block_1922_1946 (n : ℕ) (hlo : 1922 ≤ n) (hhi : n ≤ 1946) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_1922 h0
  · exact exists_1923 h0
  · exact exists_1924 h0
  · exact exists_1925 h0
  · exact exists_1926 h0
  · exact exists_1927 h0
  · exact exists_1928 h0
  · exact exists_1929 h0
  · exact exists_1930 h0
  · exact exists_1931 h0
  · exact exists_1932 h0
  · exact exists_1933 h0
  · exact exists_1934 h0
  · exact exists_1935 h0
  · exact exists_1936 h0
  · exact exists_1937 h0
  · exact exists_1938 h0
  · exact exists_1939 h0
  · exact exists_1940 h0
  · exact exists_1941 h0
  · exact exists_1942 h0
  · exact exists_1943 h0
  · exact exists_1944 h0
  · exact exists_1945 h0
  · exact exists_1946 h0
private theorem block_1947_1971 (n : ℕ) (hlo : 1947 ≤ n) (hhi : n ≤ 1971) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_1947 h0
  · exact exists_1948 h0
  · exact exists_1949 h0
  · exact exists_1950 h0
  · exact exists_1951 h0
  · exact exists_1952 h0
  · exact exists_1953 h0
  · exact exists_1954 h0
  · exact exists_1955 h0
  · exact exists_1956 h0
  · exact exists_1957 h0
  · exact exists_1958 h0
  · exact exists_1959 h0
  · exact exists_1960 h0
  · exact exists_1961 h0
  · exact exists_1962 h0
  · exact exists_1963 h0
  · exact exists_1964 h0
  · exact exists_1965 h0
  · exact exists_1966 h0
  · exact exists_1967 h0
  · exact exists_1968 h0
  · exact exists_1969 h0
  · exact exists_1970 h0
  · exact exists_1971 h0
private theorem block_1972_1996 (n : ℕ) (hlo : 1972 ≤ n) (hhi : n ≤ 1996) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_1972 h0
  · exact exists_1973 h0
  · exact exists_1974 h0
  · exact exists_1975 h0
  · exact exists_1976 h0
  · exact exists_1977 h0
  · exact exists_1978 h0
  · exact exists_1979 h0
  · exact exists_1980 h0
  · exact exists_1981 h0
  · exact exists_1982 h0
  · exact exists_1983 h0
  · exact exists_1984 h0
  · exact exists_1985 h0
  · exact exists_1986 h0
  · exact exists_1987 h0
  · exact exists_1988 h0
  · exact exists_1989 h0
  · exact exists_1990 h0
  · exact exists_1991 h0
  · exact exists_1992 h0
  · exact exists_1993 h0
  · exact exists_1994 h0
  · exact exists_1995 h0
  · exact exists_1996 h0
private theorem block_1997_2021 (n : ℕ) (hlo : 1997 ≤ n) (hhi : n ≤ 2021) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_1997 h0
  · exact exists_1998 h0
  · exact exists_1999 h0
  · exact exists_2000 h0
  · exact exists_2001 h0
  · exact exists_2002 h0
  · exact exists_2003 h0
  · exact exists_2004 h0
  · exact exists_2005 h0
  · exact exists_2006 h0
  · exact exists_2007 h0
  · exact exists_2008 h0
  · exact exists_2009 h0
  · exact exists_2010 h0
  · exact exists_2011 h0
  · exact exists_2012 h0
  · exact exists_2013 h0
  · exact exists_2014 h0
  · exact exists_2015 h0
  · exact exists_2016 h0
  · exact exists_2017 h0
  · exact exists_2018 h0
  · exact exists_2019 h0
  · exact exists_2020 h0
  · exact exists_2021 h0
private theorem block_2022_2046 (n : ℕ) (hlo : 2022 ≤ n) (hhi : n ≤ 2046) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_2022 h0
  · exact exists_2023 h0
  · exact exists_2024 h0
  · exact exists_2025 h0
  · exact exists_2026 h0
  · exact exists_2027 h0
  · exact exists_2028 h0
  · exact exists_2029 h0
  · exact exists_2030 h0
  · exact exists_2031 h0
  · exact exists_2032 h0
  · exact exists_2033 h0
  · exact exists_2034 h0
  · exact exists_2035 h0
  · exact exists_2036 h0
  · exact exists_2037 h0
  · exact exists_2038 h0
  · exact exists_2039 h0
  · exact exists_2040 h0
  · exact exists_2041 h0
  · exact exists_2042 h0
  · exact exists_2043 h0
  · exact exists_2044 h0
  · exact exists_2045 h0
  · exact exists_2046 h0
private theorem block_2047_2071 (n : ℕ) (hlo : 2047 ≤ n) (hhi : n ≤ 2071) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_2047 h0
  · exact exists_2048 h0
  · exact exists_2049 h0
  · exact exists_2050 h0
  · exact exists_2051 h0
  · exact exists_2052 h0
  · exact exists_2053 h0
  · exact exists_2054 h0
  · exact exists_2055 h0
  · exact exists_2056 h0
  · exact exists_2057 h0
  · exact exists_2058 h0
  · exact exists_2059 h0
  · exact exists_2060 h0
  · exact exists_2061 h0
  · exact exists_2062 h0
  · exact exists_2063 h0
  · exact exists_2064 h0
  · exact exists_2065 h0
  · exact exists_2066 h0
  · exact exists_2067 h0
  · exact exists_2068 h0
  · exact exists_2069 h0
  · exact exists_2070 h0
  · exact exists_2071 h0

private theorem of_range (n : ℕ) (hlo : 1922 ≤ n) (hN : n ≤ 2071) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  rcases Nat.lt_or_ge n 1947 with h1947 | h1947
  · exact block_1922_1946 n hlo (Nat.lt_succ_iff.mp h1947) h0
  rcases Nat.lt_or_ge n 1972 with h1972 | h1972
  · exact block_1947_1971 n h1947 (Nat.lt_succ_iff.mp h1972) h0
  rcases Nat.lt_or_ge n 1997 with h1997 | h1997
  · exact block_1972_1996 n h1972 (Nat.lt_succ_iff.mp h1997) h0
  rcases Nat.lt_or_ge n 2022 with h2022 | h2022
  · exact block_1997_2021 n h1997 (Nat.lt_succ_iff.mp h2022) h0
  rcases Nat.lt_or_ge n 2047 with h2047 | h2047
  · exact block_2022_2046 n h2022 (Nat.lt_succ_iff.mp h2047) h0
  exact block_2047_2071 n h2047 hN h0

def H1 : Prop := ∀ n : ℕ, 1921 < n → n ≤ 2071 → Odd n → ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n

def H2 : Prop := ∀ n : ℕ, 2071 < n → Odd n → ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1922 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a196660_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 2071
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a196660_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
