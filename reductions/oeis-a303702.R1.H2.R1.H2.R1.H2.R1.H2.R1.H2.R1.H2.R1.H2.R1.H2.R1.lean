import OMAReductions.R_oeis_a303702_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a303702.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 2071 (cases in [1922, 2071]). -/

namespace OMA.R_oeis_a303702_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1922 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1922 :=
  ⟨3833, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1923 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1923 :=
  ⟨1657, 1, 7, by norm_num, by norm_num⟩
private theorem exists_1924 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1924 :=
  ⟨1657, 2, 7, by norm_num, by norm_num⟩
private theorem exists_1925 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1925 :=
  ⟨3847, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1926 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1926 :=
  ⟨3847, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1927 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1927 :=
  ⟨3851, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1928 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1928 :=
  ⟨3853, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1929 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1929 :=
  ⟨3853, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1930 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1930 :=
  ⟨3853, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1931 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1931 :=
  ⟨3851, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1932 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1932 :=
  ⟨3853, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1933 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1933 :=
  ⟨3863, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1934 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1934 :=
  ⟨3863, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1935 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1935 :=
  ⟨3863, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1936 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1936 :=
  ⟨3863, 3, 0, by norm_num, by norm_num⟩
private theorem exists_1937 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1937 :=
  ⟨3863, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1938 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1938 :=
  ⟨3847, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1939 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1939 :=
  ⟨3847, 2, 3, by norm_num, by norm_num⟩
private theorem exists_1940 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1940 :=
  ⟨3877, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1941 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1941 :=
  ⟨3877, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1942 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1942 :=
  ⟨3881, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1943 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1943 :=
  ⟨3881, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1944 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1944 :=
  ⟨3877, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1945 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1945 :=
  ⟨3877, 2, 2, by norm_num, by norm_num⟩
private theorem exists_1946 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1946 :=
  ⟨3889, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1947 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1947 :=
  ⟨3889, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1948 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1948 :=
  ⟨3889, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1949 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1949 :=
  ⟨3167, 1, 6, by norm_num, by norm_num⟩
private theorem exists_1950 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1950 :=
  ⟨3889, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1951 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1951 :=
  ⟨3889, 2, 2, by norm_num, by norm_num⟩
private theorem exists_1952 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1952 :=
  ⟨3821, 1, 4, by norm_num, by norm_num⟩
private theorem exists_1953 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1953 :=
  ⟨3877, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1954 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1954 :=
  ⟨3877, 2, 3, by norm_num, by norm_num⟩
private theorem exists_1955 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1955 :=
  ⟨3907, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1956 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1956 :=
  ⟨3907, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1957 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1957 :=
  ⟨3911, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1958 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1958 :=
  ⟨3911, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1959 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1959 :=
  ⟨3907, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1960 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1960 :=
  ⟨3917, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1961 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1961 :=
  ⟨3919, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1962 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1962 :=
  ⟨3919, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1963 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1963 :=
  ⟨3923, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1964 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1964 :=
  ⟨3923, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1965 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1965 :=
  ⟨3919, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1966 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1966 :=
  ⟨3929, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1967 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1967 :=
  ⟨3931, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1968 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1968 :=
  ⟨3931, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1969 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1969 :=
  ⟨3931, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1970 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1970 :=
  ⟨3929, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1971 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1971 :=
  ⟨3931, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1972 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1972 :=
  ⟨3931, 2, 2, by norm_num, by norm_num⟩
private theorem exists_1973 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1973 :=
  ⟨3943, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1974 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1974 :=
  ⟨3943, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1975 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1975 :=
  ⟨3947, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1976 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1976 :=
  ⟨3947, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1977 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1977 :=
  ⟨3943, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1978 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1978 :=
  ⟨3943, 2, 2, by norm_num, by norm_num⟩
private theorem exists_1979 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1979 :=
  ⟨3947, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1980 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1980 :=
  ⟨3931, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1981 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1981 :=
  ⟨3931, 2, 3, by norm_num, by norm_num⟩
private theorem exists_1982 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1982 :=
  ⟨3881, 1, 4, by norm_num, by norm_num⟩
private theorem exists_1983 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1983 :=
  ⟨1777, 1, 7, by norm_num, by norm_num⟩
private theorem exists_1984 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1984 :=
  ⟨1777, 2, 7, by norm_num, by norm_num⟩
private theorem exists_1985 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1985 :=
  ⟨3967, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1986 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1986 :=
  ⟨3967, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1987 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1987 :=
  ⟨3967, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1988 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1988 :=
  ⟨3947, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1989 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1989 :=
  ⟨3967, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1990 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1990 :=
  ⟨3967, 2, 2, by norm_num, by norm_num⟩
private theorem exists_1991 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1991 :=
  ⟨3251, 1, 6, by norm_num, by norm_num⟩
private theorem exists_1992 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1992 :=
  ⟨3739, 1, 5, by norm_num, by norm_num⟩
private theorem exists_1993 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1993 :=
  ⟨3739, 2, 5, by norm_num, by norm_num⟩
private theorem exists_1994 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1994 :=
  ⟨3257, 1, 6, by norm_num, by norm_num⟩
private theorem exists_1995 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1995 :=
  ⟨3907, 1, 4, by norm_num, by norm_num⟩
private theorem exists_1996 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1996 :=
  ⟨3989, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1997 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1997 :=
  ⟨3989, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1998 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1998 :=
  ⟨3967, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1999 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1999 :=
  ⟨3967, 2, 3, by norm_num, by norm_num⟩
private theorem exists_2000 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2000 :=
  ⟨3989, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2001 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2001 :=
  ⟨3919, 1, 4, by norm_num, by norm_num⟩
private theorem exists_2002 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2002 :=
  ⟨4001, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2003 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2003 :=
  ⟨4003, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2004 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2004 :=
  ⟨4003, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2005 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2005 :=
  ⟨4007, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2006 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2006 :=
  ⟨4007, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2007 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2007 :=
  ⟨4003, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2008 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2008 :=
  ⟨4013, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2009 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2009 :=
  ⟨4013, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2010 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2010 :=
  ⟨1831, 1, 7, by norm_num, by norm_num⟩
private theorem exists_2011 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2011 :=
  ⟨4019, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2012 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2012 :=
  ⟨4021, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2013 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2013 :=
  ⟨4021, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2014 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2014 :=
  ⟨4021, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2015 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2015 :=
  ⟨4027, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2016 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2016 :=
  ⟨4027, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2017 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2017 :=
  ⟨4027, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2018 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2018 :=
  ⟨4007, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2019 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2019 :=
  ⟨4027, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2020 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2020 :=
  ⟨4027, 2, 2, by norm_num, by norm_num⟩
private theorem exists_2021 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2021 :=
  ⟨4013, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2022 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2022 :=
  ⟨3313, 1, 6, by norm_num, by norm_num⟩
private theorem exists_2023 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2023 :=
  ⟨3313, 2, 6, by norm_num, by norm_num⟩
private theorem exists_2024 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2024 :=
  ⟨4019, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2025 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2025 :=
  ⟨4021, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2026 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2026 :=
  ⟨4049, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2027 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2027 :=
  ⟨4051, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2028 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2028 :=
  ⟨4051, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2029 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2029 :=
  ⟨4051, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2030 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2030 :=
  ⟨4057, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2031 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2031 :=
  ⟨4057, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2032 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2032 :=
  ⟨4057, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2033 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2033 :=
  ⟨3821, 1, 5, by norm_num, by norm_num⟩
private theorem exists_2034 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2034 :=
  ⟨4057, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2035 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2035 :=
  ⟨4057, 2, 2, by norm_num, by norm_num⟩
private theorem exists_2036 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2036 :=
  ⟨3989, 1, 4, by norm_num, by norm_num⟩
private theorem exists_2037 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2037 :=
  ⟨3343, 1, 6, by norm_num, by norm_num⟩
private theorem exists_2038 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2038 :=
  ⟨4073, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2039 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2039 :=
  ⟨4073, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2040 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2040 :=
  ⟨4051, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2041 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2041 :=
  ⟨4079, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2042 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2042 :=
  ⟨4079, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2043 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2043 :=
  ⟨4057, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2044 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2044 :=
  ⟨4057, 2, 3, by norm_num, by norm_num⟩
private theorem exists_2045 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2045 :=
  ⟨4079, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2046 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2046 :=
  ⟨3847, 1, 5, by norm_num, by norm_num⟩
private theorem exists_2047 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2047 :=
  ⟨4091, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2048 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2048 :=
  ⟨4093, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2049 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2049 :=
  ⟨4093, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2050 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2050 :=
  ⟨4093, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2051 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2051 :=
  ⟨4099, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2052 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2052 :=
  ⟨4099, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2053 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2053 :=
  ⟨4099, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2054 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2054 :=
  ⟨4079, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2055 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2055 :=
  ⟨4099, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2056 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2056 :=
  ⟨4099, 2, 2, by norm_num, by norm_num⟩
private theorem exists_2057 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2057 :=
  ⟨4111, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2058 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2058 :=
  ⟨4111, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2059 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2059 :=
  ⟨4111, 2, 1, by norm_num, by norm_num⟩
private theorem exists_2060 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2060 :=
  ⟨4091, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2061 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2061 :=
  ⟨4111, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2062 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2062 :=
  ⟨4111, 2, 2, by norm_num, by norm_num⟩
private theorem exists_2063 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2063 :=
  ⟨3881, 1, 5, by norm_num, by norm_num⟩
private theorem exists_2064 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2064 :=
  ⟨4099, 1, 3, by norm_num, by norm_num⟩
private theorem exists_2065 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2065 :=
  ⟨4127, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2066 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2066 :=
  ⟨4129, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2067 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2067 :=
  ⟨4129, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2068 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2068 :=
  ⟨4133, 1, 0, by norm_num, by norm_num⟩
private theorem exists_2069 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2069 :=
  ⟨4133, 1, 1, by norm_num, by norm_num⟩
private theorem exists_2070 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2070 :=
  ⟨4129, 1, 2, by norm_num, by norm_num⟩
private theorem exists_2071 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 2071 :=
  ⟨4139, 1, 0, by norm_num, by norm_num⟩

private theorem block_1922_1946 (n : ℕ) (hlo : 1922 ≤ n) (hhi : n ≤ 1946) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
  · exact exists_1922
  · exact exists_1923
  · exact exists_1924
  · exact exists_1925
  · exact exists_1926
  · exact exists_1927
  · exact exists_1928
  · exact exists_1929
  · exact exists_1930
  · exact exists_1931
  · exact exists_1932
  · exact exists_1933
  · exact exists_1934
  · exact exists_1935
  · exact exists_1936
  · exact exists_1937
  · exact exists_1938
  · exact exists_1939
  · exact exists_1940
  · exact exists_1941
  · exact exists_1942
  · exact exists_1943
  · exact exists_1944
  · exact exists_1945
  · exact exists_1946
private theorem block_1947_1971 (n : ℕ) (hlo : 1947 ≤ n) (hhi : n ≤ 1971) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
  · exact exists_1947
  · exact exists_1948
  · exact exists_1949
  · exact exists_1950
  · exact exists_1951
  · exact exists_1952
  · exact exists_1953
  · exact exists_1954
  · exact exists_1955
  · exact exists_1956
  · exact exists_1957
  · exact exists_1958
  · exact exists_1959
  · exact exists_1960
  · exact exists_1961
  · exact exists_1962
  · exact exists_1963
  · exact exists_1964
  · exact exists_1965
  · exact exists_1966
  · exact exists_1967
  · exact exists_1968
  · exact exists_1969
  · exact exists_1970
  · exact exists_1971
private theorem block_1972_1996 (n : ℕ) (hlo : 1972 ≤ n) (hhi : n ≤ 1996) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
  · exact exists_1972
  · exact exists_1973
  · exact exists_1974
  · exact exists_1975
  · exact exists_1976
  · exact exists_1977
  · exact exists_1978
  · exact exists_1979
  · exact exists_1980
  · exact exists_1981
  · exact exists_1982
  · exact exists_1983
  · exact exists_1984
  · exact exists_1985
  · exact exists_1986
  · exact exists_1987
  · exact exists_1988
  · exact exists_1989
  · exact exists_1990
  · exact exists_1991
  · exact exists_1992
  · exact exists_1993
  · exact exists_1994
  · exact exists_1995
  · exact exists_1996
private theorem block_1997_2021 (n : ℕ) (hlo : 1997 ≤ n) (hhi : n ≤ 2021) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
  · exact exists_1997
  · exact exists_1998
  · exact exists_1999
  · exact exists_2000
  · exact exists_2001
  · exact exists_2002
  · exact exists_2003
  · exact exists_2004
  · exact exists_2005
  · exact exists_2006
  · exact exists_2007
  · exact exists_2008
  · exact exists_2009
  · exact exists_2010
  · exact exists_2011
  · exact exists_2012
  · exact exists_2013
  · exact exists_2014
  · exact exists_2015
  · exact exists_2016
  · exact exists_2017
  · exact exists_2018
  · exact exists_2019
  · exact exists_2020
  · exact exists_2021
private theorem block_2022_2046 (n : ℕ) (hlo : 2022 ≤ n) (hhi : n ≤ 2046) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
  · exact exists_2022
  · exact exists_2023
  · exact exists_2024
  · exact exists_2025
  · exact exists_2026
  · exact exists_2027
  · exact exists_2028
  · exact exists_2029
  · exact exists_2030
  · exact exists_2031
  · exact exists_2032
  · exact exists_2033
  · exact exists_2034
  · exact exists_2035
  · exact exists_2036
  · exact exists_2037
  · exact exists_2038
  · exact exists_2039
  · exact exists_2040
  · exact exists_2041
  · exact exists_2042
  · exact exists_2043
  · exact exists_2044
  · exact exists_2045
  · exact exists_2046
private theorem block_2047_2071 (n : ℕ) (hlo : 2047 ≤ n) (hhi : n ≤ 2071) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
  · exact exists_2047
  · exact exists_2048
  · exact exists_2049
  · exact exists_2050
  · exact exists_2051
  · exact exists_2052
  · exact exists_2053
  · exact exists_2054
  · exact exists_2055
  · exact exists_2056
  · exact exists_2057
  · exact exists_2058
  · exact exists_2059
  · exact exists_2060
  · exact exists_2061
  · exact exists_2062
  · exact exists_2063
  · exact exists_2064
  · exact exists_2065
  · exact exists_2066
  · exact exists_2067
  · exact exists_2068
  · exact exists_2069
  · exact exists_2070
  · exact exists_2071

private theorem of_range (n : ℕ) (hlo : 1922 ≤ n) (hN : n ≤ 2071) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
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

def H1 : Prop := ∀ n : ℕ, 1921 < n → n ≤ 2071 → 1 < n → ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n

def H2 : Prop := ∀ n : ℕ, 2071 < n → 1 < n → ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1922 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a303702_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 2071
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a303702_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
