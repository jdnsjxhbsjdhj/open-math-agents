import OMAReductions.R_oeis_a353313_R1_H4_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a353313.R1.H4.R1.H1.R1.H2.R1.H2.R1 at n = 2050 (cases in [1901, 2050]). -/

namespace OMA.R_oeis_a353313_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a353313

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private lemma mk_cycle {n t p y : ℕ} (hp : 0 < p) (h3 : 3 ∣ y)
    (ht : step^[t] n = y) (hper : step^[p] y = y) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n :=
  ⟨t, p, hp, ht ▸ h3, by rw [ht, hper]⟩

private theorem exists_1901 (hr : 1901 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1901 ∧ step^[p] (step^[t] 1901) = step^[t] 1901 :=
  absurd hr (by decide)
private theorem exists_1902 (hr : 1902 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1902 ∧ step^[p] (step^[t] 1902) = step^[t] 1902 :=
  absurd hr (by decide)
private theorem exists_1903 (hr : 1903 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1903 ∧ step^[p] (step^[t] 1903) = step^[t] 1903 :=
  absurd hr (by decide)
private theorem exists_1904 (hr : 1904 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1904 ∧ step^[p] (step^[t] 1904) = step^[t] 1904 :=
  absurd hr (by decide)
private theorem exists_1905 (hr : 1905 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1905 ∧ step^[p] (step^[t] 1905) = step^[t] 1905 :=
  absurd hr (by decide)
private theorem exists_1906 (hr : 1906 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1906 ∧ step^[p] (step^[t] 1906) = step^[t] 1906 :=
  absurd hr (by decide)
private theorem exists_1907 (hr : 1907 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1907 ∧ step^[p] (step^[t] 1907) = step^[t] 1907 :=
  absurd hr (by decide)
private theorem exists_1908 (hr : 1908 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1908 ∧ step^[p] (step^[t] 1908) = step^[t] 1908 :=
  absurd hr (by decide)
private theorem exists_1909 (hr : 1909 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1909 ∧ step^[p] (step^[t] 1909) = step^[t] 1909 :=
  absurd hr (by decide)
private theorem exists_1910 (hr : 1910 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1910 ∧ step^[p] (step^[t] 1910) = step^[t] 1910 :=
  absurd hr (by decide)
private theorem exists_1911 (hr : 1911 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1911 ∧ step^[p] (step^[t] 1911) = step^[t] 1911 :=
  absurd hr (by decide)
private theorem exists_1912 (hr : 1912 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1912 ∧ step^[p] (step^[t] 1912) = step^[t] 1912 :=
  absurd hr (by decide)
private theorem exists_1913 (hr : 1913 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1913 ∧ step^[p] (step^[t] 1913) = step^[t] 1913 :=
  absurd hr (by decide)
private theorem exists_1914 (hr : 1914 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1914 ∧ step^[p] (step^[t] 1914) = step^[t] 1914 :=
  absurd hr (by decide)
private theorem exists_1915 (hr : 1915 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1915 ∧ step^[p] (step^[t] 1915) = step^[t] 1915 :=
  absurd hr (by decide)
private theorem exists_1916 (hr : 1916 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1916 ∧ step^[p] (step^[t] 1916) = step^[t] 1916 :=
  absurd hr (by decide)
private theorem exists_1917 (hr : 1917 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1917 ∧ step^[p] (step^[t] 1917) = step^[t] 1917 :=
  absurd hr (by decide)
private theorem exists_1918 (hr : 1918 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1918 ∧ step^[p] (step^[t] 1918) = step^[t] 1918 :=
  absurd hr (by decide)
private theorem exists_1919 (hr : 1919 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1919 ∧ step^[p] (step^[t] 1919) = step^[t] 1919 :=
  absurd hr (by decide)
private theorem exists_1920 (hr : 1920 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1920 ∧ step^[p] (step^[t] 1920) = step^[t] 1920 :=
  absurd hr (by decide)
private theorem exists_1921 (hr : 1921 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1921 ∧ step^[p] (step^[t] 1921) = step^[t] 1921 :=
  absurd hr (by decide)
private theorem exists_1922 (hr : 1922 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1922 ∧ step^[p] (step^[t] 1922) = step^[t] 1922 :=
  absurd hr (by decide)
private theorem exists_1923 (hr : 1923 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1923 ∧ step^[p] (step^[t] 1923) = step^[t] 1923 :=
  absurd hr (by decide)
private theorem exists_1924 (hr : 1924 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1924 ∧ step^[p] (step^[t] 1924) = step^[t] 1924 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 1924 = 32894) (by decide : step^[15] 32894 = 22410)) (step_trans (by decide : step^[15] 22410 = 3069) (by decide : step^[15] 3069 = 2159))) (step_trans (step_trans (by decide : step^[15] 2159 = 310) (by decide : step^[15] 310 = 284)) (by decide : step^[6] 284 = 6144))) (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (step_trans (by decide : step^[15] 1785900 = 48710) (by decide : step^[15] 48710 = 165775))) (step_trans (step_trans (by decide : step^[15] 165775 = 4519) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144)))
private theorem exists_1925 (hr : 1925 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1925 ∧ step^[p] (step^[t] 1925) = step^[t] 1925 :=
  absurd hr (by decide)
private theorem exists_1926 (hr : 1926 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1926 ∧ step^[p] (step^[t] 1926) = step^[t] 1926 :=
  absurd hr (by decide)
private theorem exists_1927 (hr : 1927 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1927 ∧ step^[p] (step^[t] 1927) = step^[t] 1927 :=
  absurd hr (by decide)
private theorem exists_1928 (hr : 1928 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1928 ∧ step^[p] (step^[t] 1928) = step^[t] 1928 :=
  absurd hr (by decide)
private theorem exists_1929 (hr : 1929 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1929 ∧ step^[p] (step^[t] 1929) = step^[t] 1929 :=
  absurd hr (by decide)
private theorem exists_1930 (hr : 1930 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1930 ∧ step^[p] (step^[t] 1930) = step^[t] 1930 :=
  absurd hr (by decide)
private theorem exists_1931 (hr : 1931 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1931 ∧ step^[p] (step^[t] 1931) = step^[t] 1931 :=
  absurd hr (by decide)
private theorem exists_1932 (hr : 1932 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1932 ∧ step^[p] (step^[t] 1932) = step^[t] 1932 :=
  absurd hr (by decide)
private theorem exists_1933 (hr : 1933 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1933 ∧ step^[p] (step^[t] 1933) = step^[t] 1933 :=
  absurd hr (by decide)
private theorem exists_1934 (hr : 1934 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1934 ∧ step^[p] (step^[t] 1934) = step^[t] 1934 :=
  absurd hr (by decide)
private theorem exists_1935 (hr : 1935 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1935 ∧ step^[p] (step^[t] 1935) = step^[t] 1935 :=
  absurd hr (by decide)
private theorem exists_1936 (hr : 1936 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1936 ∧ step^[p] (step^[t] 1936) = step^[t] 1936 :=
  absurd hr (by decide)
private theorem exists_1937 (hr : 1937 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1937 ∧ step^[p] (step^[t] 1937) = step^[t] 1937 :=
  absurd hr (by decide)
private theorem exists_1938 (hr : 1938 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1938 ∧ step^[p] (step^[t] 1938) = step^[t] 1938 :=
  absurd hr (by decide)
private theorem exists_1939 (hr : 1939 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1939 ∧ step^[p] (step^[t] 1939) = step^[t] 1939 :=
  absurd hr (by decide)
private theorem exists_1940 (hr : 1940 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1940 ∧ step^[p] (step^[t] 1940) = step^[t] 1940 :=
  absurd hr (by decide)
private theorem exists_1941 (hr : 1941 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1941 ∧ step^[p] (step^[t] 1941) = step^[t] 1941 :=
  absurd hr (by decide)
private theorem exists_1942 (hr : 1942 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1942 ∧ step^[p] (step^[t] 1942) = step^[t] 1942 :=
  absurd hr (by decide)
private theorem exists_1943 (hr : 1943 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1943 ∧ step^[p] (step^[t] 1943) = step^[t] 1943 :=
  absurd hr (by decide)
private theorem exists_1944 (hr : 1944 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1944 ∧ step^[p] (step^[t] 1944) = step^[t] 1944 :=
  absurd hr (by decide)
private theorem exists_1945 (hr : 1945 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1945 ∧ step^[p] (step^[t] 1945) = step^[t] 1945 :=
  absurd hr (by decide)
private theorem exists_1946 (hr : 1946 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1946 ∧ step^[p] (step^[t] 1946) = step^[t] 1946 :=
  absurd hr (by decide)
private theorem exists_1947 (hr : 1947 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1947 ∧ step^[p] (step^[t] 1947) = step^[t] 1947 :=
  absurd hr (by decide)
private theorem exists_1948 (hr : 1948 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1948 ∧ step^[p] (step^[t] 1948) = step^[t] 1948 :=
  absurd hr (by decide)
private theorem exists_1949 (hr : 1949 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1949 ∧ step^[p] (step^[t] 1949) = step^[t] 1949 :=
  absurd hr (by decide)
private theorem exists_1950 (hr : 1950 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1950 ∧ step^[p] (step^[t] 1950) = step^[t] 1950 :=
  absurd hr (by decide)
private theorem exists_1951 (hr : 1951 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1951 ∧ step^[p] (step^[t] 1951) = step^[t] 1951 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 1951 = 1335) (by decide : step^[15] 1335 = 37)) (by decide : step^[13] 37 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_1952 (hr : 1952 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1952 ∧ step^[p] (step^[t] 1952) = step^[t] 1952 :=
  absurd hr (by decide)
private theorem exists_1953 (hr : 1953 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1953 ∧ step^[p] (step^[t] 1953) = step^[t] 1953 :=
  absurd hr (by decide)
private theorem exists_1954 (hr : 1954 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1954 ∧ step^[p] (step^[t] 1954) = step^[t] 1954 :=
  absurd hr (by decide)
private theorem exists_1955 (hr : 1955 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1955 ∧ step^[p] (step^[t] 1955) = step^[t] 1955 :=
  absurd hr (by decide)
private theorem exists_1956 (hr : 1956 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1956 ∧ step^[p] (step^[t] 1956) = step^[t] 1956 :=
  absurd hr (by decide)
private theorem exists_1957 (hr : 1957 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1957 ∧ step^[p] (step^[t] 1957) = step^[t] 1957 :=
  absurd hr (by decide)
private theorem exists_1958 (hr : 1958 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1958 ∧ step^[p] (step^[t] 1958) = step^[t] 1958 :=
  absurd hr (by decide)
private theorem exists_1959 (hr : 1959 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1959 ∧ step^[p] (step^[t] 1959) = step^[t] 1959 :=
  absurd hr (by decide)
private theorem exists_1960 (hr : 1960 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1960 ∧ step^[p] (step^[t] 1960) = step^[t] 1960 :=
  absurd hr (by decide)
private theorem exists_1961 (hr : 1961 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1961 ∧ step^[p] (step^[t] 1961) = step^[t] 1961 :=
  absurd hr (by decide)
private theorem exists_1962 (hr : 1962 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1962 ∧ step^[p] (step^[t] 1962) = step^[t] 1962 :=
  absurd hr (by decide)
private theorem exists_1963 (hr : 1963 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1963 ∧ step^[p] (step^[t] 1963) = step^[t] 1963 :=
  absurd hr (by decide)
private theorem exists_1964 (hr : 1964 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1964 ∧ step^[p] (step^[t] 1964) = step^[t] 1964 :=
  absurd hr (by decide)
private theorem exists_1965 (hr : 1965 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1965 ∧ step^[p] (step^[t] 1965) = step^[t] 1965 :=
  absurd hr (by decide)
private theorem exists_1966 (hr : 1966 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1966 ∧ step^[p] (step^[t] 1966) = step^[t] 1966 :=
  absurd hr (by decide)
private theorem exists_1967 (hr : 1967 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1967 ∧ step^[p] (step^[t] 1967) = step^[t] 1967 :=
  absurd hr (by decide)
private theorem exists_1968 (hr : 1968 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1968 ∧ step^[p] (step^[t] 1968) = step^[t] 1968 :=
  absurd hr (by decide)
private theorem exists_1969 (hr : 1969 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1969 ∧ step^[p] (step^[t] 1969) = step^[t] 1969 :=
  absurd hr (by decide)
private theorem exists_1970 (hr : 1970 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1970 ∧ step^[p] (step^[t] 1970) = step^[t] 1970 :=
  absurd hr (by decide)
private theorem exists_1971 (hr : 1971 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1971 ∧ step^[p] (step^[t] 1971) = step^[t] 1971 :=
  absurd hr (by decide)
private theorem exists_1972 (hr : 1972 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1972 ∧ step^[p] (step^[t] 1972) = step^[t] 1972 :=
  absurd hr (by decide)
private theorem exists_1973 (hr : 1973 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1973 ∧ step^[p] (step^[t] 1973) = step^[t] 1973 :=
  absurd hr (by decide)
private theorem exists_1974 (hr : 1974 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1974 ∧ step^[p] (step^[t] 1974) = step^[t] 1974 :=
  absurd hr (by decide)
private theorem exists_1975 (hr : 1975 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1975 ∧ step^[p] (step^[t] 1975) = step^[t] 1975 :=
  absurd hr (by decide)
private theorem exists_1976 (hr : 1976 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1976 ∧ step^[p] (step^[t] 1976) = step^[t] 1976 :=
  absurd hr (by decide)
private theorem exists_1977 (hr : 1977 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1977 ∧ step^[p] (step^[t] 1977) = step^[t] 1977 :=
  absurd hr (by decide)
private theorem exists_1978 (hr : 1978 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1978 ∧ step^[p] (step^[t] 1978) = step^[t] 1978 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1978 = 33710) (by decide : step^[15] 33710 = 2868269)) (step_trans (by decide : step^[15] 2868269 = 48802445) (by decide : step^[15] 48802445 = 33214145))) (step_trans (step_trans (by decide : step^[15] 33214145 = 2825623978) (by decide : step^[15] 2825623978 = 1923072208)) (step_trans (by decide : step^[15] 1923072208 = 1308810644) (by decide : step^[15] 1308810644 = 4453772709)))) (step_trans (step_trans (step_trans (by decide : step^[15] 4453772709 = 15155814450) (by decide : step^[15] 15155814450 = 2062958535)) (step_trans (by decide : step^[15] 2062958535 = 1404014973) (by decide : step^[15] 1404014973 = 4777745044))) (step_trans (step_trans (by decide : step^[15] 4777745044 = 3251653010) (by decide : step^[15] 3251653010 = 2213020428)) (step_trans (by decide : step^[15] 2213020428 = 7530722669) (by decide : step^[15] 7530722669 = 25626416570))))) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 25626416570 = 87204542665) (by decide : step^[15] 87204542665 = 296749732350)) (step_trans (by decide : step^[15] 296749732350 = 201962881570) (by decide : step^[15] 201962881570 = 5498101748))) (step_trans (step_trans (by decide : step^[15] 5498101748 = 18709578353) (by decide : step^[15] 18709578353 = 101867398)) (step_trans (by decide : step^[15] 101867398 = 43330775950) (by decide : step^[15] 43330775950 = 147450990169)))) (step_trans (step_trans (step_trans (by decide : step^[15] 147450990169 = 2508816657575) (by decide : step^[15] 2508816657575 = 341491692320)) (step_trans (by decide : step^[15] 341491692320 = 46482701553) (by decide : step^[15] 46482701553 = 31635345775))) (step_trans (step_trans (by decide : step^[15] 31635345775 = 861219395) (by decide : step^[15] 861219395 = 2930657284)) (step_trans (by decide : step^[15] 2930657284 = 398911223) (by decide : step^[15] 398911223 = 10859695)))))) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 10859695 = 36954650) (by decide : step^[15] 36954650 = 25150724)) (step_trans (by decide : step^[15] 25150724 = 17117174) (by decide : step^[15] 17117174 = 465990))) (step_trans (step_trans (by decide : step^[15] 465990 = 1585935) (by decide : step^[15] 1585935 = 8640)) (step_trans (by decide : step^[15] 8640 = 244) (by decide : step^[15] 244 = 935)))) (step_trans (step_trans (by decide : step^[15] 935 = 16023) (by decide : step^[15] 16023 = 54684)) (by decide : step^[15] 54684 = 60)))) (by decide : step^[3] 60 = 60)
private theorem exists_1979 (hr : 1979 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1979 ∧ step^[p] (step^[t] 1979) = step^[t] 1979 :=
  absurd hr (by decide)
private theorem exists_1980 (hr : 1980 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1980 ∧ step^[p] (step^[t] 1980) = step^[t] 1980 :=
  absurd hr (by decide)
private theorem exists_1981 (hr : 1981 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1981 ∧ step^[p] (step^[t] 1981) = step^[t] 1981 :=
  absurd hr (by decide)
private theorem exists_1982 (hr : 1982 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1982 ∧ step^[p] (step^[t] 1982) = step^[t] 1982 :=
  absurd hr (by decide)
private theorem exists_1983 (hr : 1983 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1983 ∧ step^[p] (step^[t] 1983) = step^[t] 1983 :=
  absurd hr (by decide)
private theorem exists_1984 (hr : 1984 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1984 ∧ step^[p] (step^[t] 1984) = step^[t] 1984 :=
  absurd hr (by decide)
private theorem exists_1985 (hr : 1985 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1985 ∧ step^[p] (step^[t] 1985) = step^[t] 1985 :=
  absurd hr (by decide)
private theorem exists_1986 (hr : 1986 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1986 ∧ step^[p] (step^[t] 1986) = step^[t] 1986 :=
  absurd hr (by decide)
private theorem exists_1987 (hr : 1987 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1987 ∧ step^[p] (step^[t] 1987) = step^[t] 1987 :=
  absurd hr (by decide)
private theorem exists_1988 (hr : 1988 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1988 ∧ step^[p] (step^[t] 1988) = step^[t] 1988 :=
  absurd hr (by decide)
private theorem exists_1989 (hr : 1989 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1989 ∧ step^[p] (step^[t] 1989) = step^[t] 1989 :=
  absurd hr (by decide)
private theorem exists_1990 (hr : 1990 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1990 ∧ step^[p] (step^[t] 1990) = step^[t] 1990 :=
  absurd hr (by decide)
private theorem exists_1991 (hr : 1991 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1991 ∧ step^[p] (step^[t] 1991) = step^[t] 1991 :=
  absurd hr (by decide)
private theorem exists_1992 (hr : 1992 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1992 ∧ step^[p] (step^[t] 1992) = step^[t] 1992 :=
  absurd hr (by decide)
private theorem exists_1993 (hr : 1993 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1993 ∧ step^[p] (step^[t] 1993) = step^[t] 1993 :=
  absurd hr (by decide)
private theorem exists_1994 (hr : 1994 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1994 ∧ step^[p] (step^[t] 1994) = step^[t] 1994 :=
  absurd hr (by decide)
private theorem exists_1995 (hr : 1995 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1995 ∧ step^[p] (step^[t] 1995) = step^[t] 1995 :=
  absurd hr (by decide)
private theorem exists_1996 (hr : 1996 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1996 ∧ step^[p] (step^[t] 1996) = step^[t] 1996 :=
  absurd hr (by decide)
private theorem exists_1997 (hr : 1997 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1997 ∧ step^[p] (step^[t] 1997) = step^[t] 1997 :=
  absurd hr (by decide)
private theorem exists_1998 (hr : 1998 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1998 ∧ step^[p] (step^[t] 1998) = step^[t] 1998 :=
  absurd hr (by decide)
private theorem exists_1999 (hr : 1999 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1999 ∧ step^[p] (step^[t] 1999) = step^[t] 1999 :=
  absurd hr (by decide)
private theorem exists_2000 (hr : 2000 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2000 ∧ step^[p] (step^[t] 2000) = step^[t] 2000 :=
  absurd hr (by decide)
private theorem exists_2001 (hr : 2001 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2001 ∧ step^[p] (step^[t] 2001) = step^[t] 2001 :=
  absurd hr (by decide)
private theorem exists_2002 (hr : 2002 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2002 ∧ step^[p] (step^[t] 2002) = step^[t] 2002 :=
  absurd hr (by decide)
private theorem exists_2003 (hr : 2003 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2003 ∧ step^[p] (step^[t] 2003) = step^[t] 2003 :=
  absurd hr (by decide)
private theorem exists_2004 (hr : 2004 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2004 ∧ step^[p] (step^[t] 2004) = step^[t] 2004 :=
  absurd hr (by decide)
private theorem exists_2005 (hr : 2005 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2005 ∧ step^[p] (step^[t] 2005) = step^[t] 2005 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 2005 = 6848) (by decide : step^[15] 6848 = 935)) (step_trans (by decide : step^[15] 935 = 16023) (by decide : step^[15] 16023 = 54684))) (by decide : step^[15] 54684 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_2006 (hr : 2006 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2006 ∧ step^[p] (step^[t] 2006) = step^[t] 2006 :=
  absurd hr (by decide)
private theorem exists_2007 (hr : 2007 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2007 ∧ step^[p] (step^[t] 2007) = step^[t] 2007 :=
  absurd hr (by decide)
private theorem exists_2008 (hr : 2008 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2008 ∧ step^[p] (step^[t] 2008) = step^[t] 2008 :=
  absurd hr (by decide)
private theorem exists_2009 (hr : 2009 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2009 ∧ step^[p] (step^[t] 2009) = step^[t] 2009 :=
  absurd hr (by decide)
private theorem exists_2010 (hr : 2010 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2010 ∧ step^[p] (step^[t] 2010) = step^[t] 2010 :=
  absurd hr (by decide)
private theorem exists_2011 (hr : 2011 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2011 ∧ step^[p] (step^[t] 2011) = step^[t] 2011 :=
  absurd hr (by decide)
private theorem exists_2012 (hr : 2012 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2012 ∧ step^[p] (step^[t] 2012) = step^[t] 2012 :=
  absurd hr (by decide)
private theorem exists_2013 (hr : 2013 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2013 ∧ step^[p] (step^[t] 2013) = step^[t] 2013 :=
  absurd hr (by decide)
private theorem exists_2014 (hr : 2014 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2014 ∧ step^[p] (step^[t] 2014) = step^[t] 2014 :=
  absurd hr (by decide)
private theorem exists_2015 (hr : 2015 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2015 ∧ step^[p] (step^[t] 2015) = step^[t] 2015 :=
  absurd hr (by decide)
private theorem exists_2016 (hr : 2016 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2016 ∧ step^[p] (step^[t] 2016) = step^[t] 2016 :=
  absurd hr (by decide)
private theorem exists_2017 (hr : 2017 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2017 ∧ step^[p] (step^[t] 2017) = step^[t] 2017 :=
  absurd hr (by decide)
private theorem exists_2018 (hr : 2018 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2018 ∧ step^[p] (step^[t] 2018) = step^[t] 2018 :=
  absurd hr (by decide)
private theorem exists_2019 (hr : 2019 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2019 ∧ step^[p] (step^[t] 2019) = step^[t] 2019 :=
  absurd hr (by decide)
private theorem exists_2020 (hr : 2020 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2020 ∧ step^[p] (step^[t] 2020) = step^[t] 2020 :=
  absurd hr (by decide)
private theorem exists_2021 (hr : 2021 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2021 ∧ step^[p] (step^[t] 2021) = step^[t] 2021 :=
  absurd hr (by decide)
private theorem exists_2022 (hr : 2022 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2022 ∧ step^[p] (step^[t] 2022) = step^[t] 2022 :=
  absurd hr (by decide)
private theorem exists_2023 (hr : 2023 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2023 ∧ step^[p] (step^[t] 2023) = step^[t] 2023 :=
  absurd hr (by decide)
private theorem exists_2024 (hr : 2024 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2024 ∧ step^[p] (step^[t] 2024) = step^[t] 2024 :=
  absurd hr (by decide)
private theorem exists_2025 (hr : 2025 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2025 ∧ step^[p] (step^[t] 2025) = step^[t] 2025 :=
  absurd hr (by decide)
private theorem exists_2026 (hr : 2026 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2026 ∧ step^[p] (step^[t] 2026) = step^[t] 2026 :=
  absurd hr (by decide)
private theorem exists_2027 (hr : 2027 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2027 ∧ step^[p] (step^[t] 2027) = step^[t] 2027 :=
  absurd hr (by decide)
private theorem exists_2028 (hr : 2028 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2028 ∧ step^[p] (step^[t] 2028) = step^[t] 2028 :=
  absurd hr (by decide)
private theorem exists_2029 (hr : 2029 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2029 ∧ step^[p] (step^[t] 2029) = step^[t] 2029 :=
  absurd hr (by decide)
private theorem exists_2030 (hr : 2030 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2030 ∧ step^[p] (step^[t] 2030) = step^[t] 2030 :=
  absurd hr (by decide)
private theorem exists_2031 (hr : 2031 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2031 ∧ step^[p] (step^[t] 2031) = step^[t] 2031 :=
  absurd hr (by decide)
private theorem exists_2032 (hr : 2032 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2032 ∧ step^[p] (step^[t] 2032) = step^[t] 2032 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 2032 = 173169) (by decide : step^[15] 173169 = 950)) (step_trans (by decide : step^[15] 950 = 81185) (by decide : step^[2] 81185 = 225519))) (step_trans (step_trans (step_trans (by decide : step^[15] 225519 = 153499) (by decide : step^[15] 153499 = 20934)) (step_trans (by decide : step^[15] 20934 = 34) (by decide : step^[15] 34 = 3165))) (step_trans (step_trans (by decide : step^[15] 3165 = 1349825) (by decide : step^[15] 1349825 = 36747)) (by decide : step^[13] 36747 = 225519)))
private theorem exists_2033 (hr : 2033 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2033 ∧ step^[p] (step^[t] 2033) = step^[t] 2033 :=
  absurd hr (by decide)
private theorem exists_2034 (hr : 2034 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2034 ∧ step^[p] (step^[t] 2034) = step^[t] 2034 :=
  absurd hr (by decide)
private theorem exists_2035 (hr : 2035 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2035 ∧ step^[p] (step^[t] 2035) = step^[t] 2035 :=
  absurd hr (by decide)
private theorem exists_2036 (hr : 2036 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2036 ∧ step^[p] (step^[t] 2036) = step^[t] 2036 :=
  absurd hr (by decide)
private theorem exists_2037 (hr : 2037 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2037 ∧ step^[p] (step^[t] 2037) = step^[t] 2037 :=
  absurd hr (by decide)
private theorem exists_2038 (hr : 2038 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2038 ∧ step^[p] (step^[t] 2038) = step^[t] 2038 :=
  absurd hr (by decide)
private theorem exists_2039 (hr : 2039 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2039 ∧ step^[p] (step^[t] 2039) = step^[t] 2039 :=
  absurd hr (by decide)
private theorem exists_2040 (hr : 2040 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2040 ∧ step^[p] (step^[t] 2040) = step^[t] 2040 :=
  absurd hr (by decide)
private theorem exists_2041 (hr : 2041 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2041 ∧ step^[p] (step^[t] 2041) = step^[t] 2041 :=
  absurd hr (by decide)
private theorem exists_2042 (hr : 2042 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2042 ∧ step^[p] (step^[t] 2042) = step^[t] 2042 :=
  absurd hr (by decide)
private theorem exists_2043 (hr : 2043 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2043 ∧ step^[p] (step^[t] 2043) = step^[t] 2043 :=
  absurd hr (by decide)
private theorem exists_2044 (hr : 2044 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2044 ∧ step^[p] (step^[t] 2044) = step^[t] 2044 :=
  absurd hr (by decide)
private theorem exists_2045 (hr : 2045 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2045 ∧ step^[p] (step^[t] 2045) = step^[t] 2045 :=
  absurd hr (by decide)
private theorem exists_2046 (hr : 2046 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2046 ∧ step^[p] (step^[t] 2046) = step^[t] 2046 :=
  absurd hr (by decide)
private theorem exists_2047 (hr : 2047 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2047 ∧ step^[p] (step^[t] 2047) = step^[t] 2047 :=
  absurd hr (by decide)
private theorem exists_2048 (hr : 2048 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2048 ∧ step^[p] (step^[t] 2048) = step^[t] 2048 :=
  absurd hr (by decide)
private theorem exists_2049 (hr : 2049 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2049 ∧ step^[p] (step^[t] 2049) = step^[t] 2049 :=
  absurd hr (by decide)
private theorem exists_2050 (hr : 2050 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 2050 ∧ step^[p] (step^[t] 2050) = step^[t] 2050 :=
  absurd hr (by decide)

private theorem block_1901_1925 (n : ℕ) (hlo : 1901 ≤ n) (hhi : n ≤ 1925) (h0 : n % 27 = 7) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_1901 h0
  · exact exists_1902 h0
  · exact exists_1903 h0
  · exact exists_1904 h0
  · exact exists_1905 h0
  · exact exists_1906 h0
  · exact exists_1907 h0
  · exact exists_1908 h0
  · exact exists_1909 h0
  · exact exists_1910 h0
  · exact exists_1911 h0
  · exact exists_1912 h0
  · exact exists_1913 h0
  · exact exists_1914 h0
  · exact exists_1915 h0
  · exact exists_1916 h0
  · exact exists_1917 h0
  · exact exists_1918 h0
  · exact exists_1919 h0
  · exact exists_1920 h0
  · exact exists_1921 h0
  · exact exists_1922 h0
  · exact exists_1923 h0
  · exact exists_1924 h0
  · exact exists_1925 h0
private theorem block_1926_1950 (n : ℕ) (hlo : 1926 ≤ n) (hhi : n ≤ 1950) (h0 : n % 27 = 7) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
  · exact exists_1947 h0
  · exact exists_1948 h0
  · exact exists_1949 h0
  · exact exists_1950 h0
private theorem block_1951_1975 (n : ℕ) (hlo : 1951 ≤ n) (hhi : n ≤ 1975) (h0 : n % 27 = 7) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
  · exact exists_1972 h0
  · exact exists_1973 h0
  · exact exists_1974 h0
  · exact exists_1975 h0
private theorem block_1976_2000 (n : ℕ) (hlo : 1976 ≤ n) (hhi : n ≤ 2000) (h0 : n % 27 = 7) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
  · exact exists_1997 h0
  · exact exists_1998 h0
  · exact exists_1999 h0
  · exact exists_2000 h0
private theorem block_2001_2025 (n : ℕ) (hlo : 2001 ≤ n) (hhi : n ≤ 2025) (h0 : n % 27 = 7) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
  · exact exists_2022 h0
  · exact exists_2023 h0
  · exact exists_2024 h0
  · exact exists_2025 h0
private theorem block_2026_2050 (n : ℕ) (hlo : 2026 ≤ n) (hhi : n ≤ 2050) (h0 : n % 27 = 7) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
  · exact exists_2047 h0
  · exact exists_2048 h0
  · exact exists_2049 h0
  · exact exists_2050 h0

private theorem of_range (n : ℕ) (hlo : 1901 ≤ n) (hN : n ≤ 2050) (h0 : n % 27 = 7) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  rcases Nat.lt_or_ge n 1926 with h1926 | h1926
  · exact block_1901_1925 n hlo (Nat.lt_succ_iff.mp h1926) h0
  rcases Nat.lt_or_ge n 1951 with h1951 | h1951
  · exact block_1926_1950 n h1926 (Nat.lt_succ_iff.mp h1951) h0
  rcases Nat.lt_or_ge n 1976 with h1976 | h1976
  · exact block_1951_1975 n h1951 (Nat.lt_succ_iff.mp h1976) h0
  rcases Nat.lt_or_ge n 2001 with h2001 | h2001
  · exact block_1976_2000 n h1976 (Nat.lt_succ_iff.mp h2001) h0
  rcases Nat.lt_or_ge n 2026 with h2026 | h2026
  · exact block_2001_2025 n h2001 (Nat.lt_succ_iff.mp h2026) h0
  exact block_2026_2050 n h2026 hN h0

def H1 : Prop := ∀ n : ℕ, 1900 < n → n ≤ 2050 → n % 27 = 7 → ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

def H2 : Prop := ∀ n : ℕ, 2050 < n → n % 27 = 7 → ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1901 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a353313_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 2050
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a353313_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
