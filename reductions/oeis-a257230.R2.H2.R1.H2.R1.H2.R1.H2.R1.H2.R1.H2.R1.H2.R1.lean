import OMAReductions.R_oeis_a257230_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a257230.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at k = 2050 (cases in [1901, 2050]). -/

namespace OMA.R_oeis_a257230_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1901 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1901*(1901+1) ∧ 1901*(1901+1) < q ∧ q-p < 1901 :=
  ⟨3613811, 3615709, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1902 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1902*(1902+1) ∧ 1902*(1902+1) < q ∧ q-p < 1902 :=
  ⟨3617609, 3619507, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1903 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1903*(1903+1) ∧ 1903*(1903+1) < q ∧ q-p < 1903 :=
  ⟨3621461, 3623353, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1904 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1904*(1904+1) ∧ 1904*(1904+1) < q ∧ q-p < 1904 :=
  ⟨3625243, 3627139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1905 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1905*(1905+1) ∧ 1905*(1905+1) < q ∧ q-p < 1905 :=
  ⟨3629039, 3630943, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1906 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1906*(1906+1) ∧ 1906*(1906+1) < q ∧ q-p < 1906 :=
  ⟨3632879, 3634777, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1907 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1907*(1907+1) ∧ 1907*(1907+1) < q ∧ q-p < 1907 :=
  ⟨3636667, 3638573, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1908 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1908*(1908+1) ∧ 1908*(1908+1) < q ∧ q-p < 1908 :=
  ⟨3640471, 3642377, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1909 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1909*(1909+1) ∧ 1909*(1909+1) < q ∧ q-p < 1909 :=
  ⟨3644317, 3646219, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1910 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1910*(1910+1) ∧ 1910*(1910+1) < q ∧ q-p < 1910 :=
  ⟨3648167, 3650051, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1911 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1911*(1911+1) ∧ 1911*(1911+1) < q ∧ q-p < 1911 :=
  ⟨3651943, 3653851, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1912 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1912*(1912+1) ∧ 1912*(1912+1) < q ∧ q-p < 1912 :=
  ⟨3655783, 3657677, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1913 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1913*(1913+1) ∧ 1913*(1913+1) < q ∧ q-p < 1913 :=
  ⟨3659587, 3661499, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1914 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1914*(1914+1) ∧ 1914*(1914+1) < q ∧ q-p < 1914 :=
  ⟨3663419, 3665317, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1915 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1915*(1915+1) ∧ 1915*(1915+1) < q ∧ q-p < 1915 :=
  ⟨3667249, 3669163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1916 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1916*(1916+1) ∧ 1916*(1916+1) < q ∧ q-p < 1916 :=
  ⟨3671089, 3672997, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1917 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1917*(1917+1) ∧ 1917*(1917+1) < q ∧ q-p < 1917 :=
  ⟨3674911, 3676819, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1918 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1918*(1918+1) ∧ 1918*(1918+1) < q ∧ q-p < 1918 :=
  ⟨3678743, 3680647, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1919 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1919*(1919+1) ∧ 1919*(1919+1) < q ∧ q-p < 1919 :=
  ⟨3682571, 3684487, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1920 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1920*(1920+1) ∧ 1920*(1920+1) < q ∧ q-p < 1920 :=
  ⟨3686447, 3688331, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1921 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1921*(1921+1) ∧ 1921*(1921+1) < q ∧ q-p < 1921 :=
  ⟨3690257, 3692177, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1922 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1922*(1922+1) ∧ 1922*(1922+1) < q ∧ q-p < 1922 :=
  ⟨3694109, 3696019, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1923 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1923*(1923+1) ∧ 1923*(1923+1) < q ∧ q-p < 1923 :=
  ⟨3697933, 3699853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1924 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1924*(1924+1) ∧ 1924*(1924+1) < q ∧ q-p < 1924 :=
  ⟨3701783, 3703703, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1925 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1925*(1925+1) ∧ 1925*(1925+1) < q ∧ q-p < 1925 :=
  ⟨3705659, 3707573, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1926 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1926*(1926+1) ∧ 1926*(1926+1) < q ∧ q-p < 1926 :=
  ⟨3709499, 3711419, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1927 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1927*(1927+1) ∧ 1927*(1927+1) < q ∧ q-p < 1927 :=
  ⟨3713387, 3715307, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1928 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1928*(1928+1) ∧ 1928*(1928+1) < q ∧ q-p < 1928 :=
  ⟨3717209, 3719119, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1929 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1929*(1929+1) ∧ 1929*(1929+1) < q ∧ q-p < 1929 :=
  ⟨3721087, 3723001, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1930 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1930*(1930+1) ∧ 1930*(1930+1) < q ∧ q-p < 1930 :=
  ⟨3724913, 3726839, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1931 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1931*(1931+1) ∧ 1931*(1931+1) < q ∧ q-p < 1931 :=
  ⟨3728779, 3730693, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1932 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1932*(1932+1) ∧ 1932*(1932+1) < q ∧ q-p < 1932 :=
  ⟨3732629, 3734557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1933 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1933*(1933+1) ∧ 1933*(1933+1) < q ∧ q-p < 1933 :=
  ⟨3736501, 3738431, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1934 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1934*(1934+1) ∧ 1934*(1934+1) < q ∧ q-p < 1934 :=
  ⟨3740371, 3742301, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1935 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1935*(1935+1) ∧ 1935*(1935+1) < q ∧ q-p < 1935 :=
  ⟨3744253, 3746167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1936 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1936*(1936+1) ∧ 1936*(1936+1) < q ∧ q-p < 1936 :=
  ⟨3748123, 3750037, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1937 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1937*(1937+1) ∧ 1937*(1937+1) < q ∧ q-p < 1937 :=
  ⟨3752009, 3753913, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1938 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1938*(1938+1) ∧ 1938*(1938+1) < q ∧ q-p < 1938 :=
  ⟨3755879, 3757807, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1939 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1939*(1939+1) ∧ 1939*(1939+1) < q ∧ q-p < 1939 :=
  ⟨3759751, 3761669, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1940 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1940*(1940+1) ∧ 1940*(1940+1) < q ∧ q-p < 1940 :=
  ⟨3763609, 3765547, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1941 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1941*(1941+1) ∧ 1941*(1941+1) < q ∧ q-p < 1941 :=
  ⟨3767497, 3769433, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1942 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1942*(1942+1) ∧ 1942*(1942+1) < q ∧ q-p < 1942 :=
  ⟨3771377, 3773317, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1943 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1943*(1943+1) ∧ 1943*(1943+1) < q ∧ q-p < 1943 :=
  ⟨3775297, 3777197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1944 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1944*(1944+1) ∧ 1944*(1944+1) < q ∧ q-p < 1944 :=
  ⟨3779159, 3781087, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1945 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1945*(1945+1) ∧ 1945*(1945+1) < q ∧ q-p < 1945 :=
  ⟨3783041, 3784973, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1946 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1946*(1946+1) ∧ 1946*(1946+1) < q ∧ q-p < 1946 :=
  ⟨3786989, 3788903, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1947 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1947*(1947+1) ∧ 1947*(1947+1) < q ∧ q-p < 1947 :=
  ⟨3790889, 3792773, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1948 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1948*(1948+1) ∧ 1948*(1948+1) < q ∧ q-p < 1948 :=
  ⟨3794729, 3796673, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1949 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1949*(1949+1) ∧ 1949*(1949+1) < q ∧ q-p < 1949 :=
  ⟨3798631, 3800579, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1950 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1950*(1950+1) ∧ 1950*(1950+1) < q ∧ q-p < 1950 :=
  ⟨3802511, 3804457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1951 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1951*(1951+1) ∧ 1951*(1951+1) < q ∧ q-p < 1951 :=
  ⟨3806447, 3808397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1952 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1952*(1952+1) ∧ 1952*(1952+1) < q ∧ q-p < 1952 :=
  ⟨3810319, 3812257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1953 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1953*(1953+1) ∧ 1953*(1953+1) < q ∧ q-p < 1953 :=
  ⟨3814253, 3816167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1954 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1954*(1954+1) ∧ 1954*(1954+1) < q ∧ q-p < 1954 :=
  ⟨3818179, 3820097, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1955 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1955*(1955+1) ∧ 1955*(1955+1) < q ∧ q-p < 1955 :=
  ⟨3822037, 3823991, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1956 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1956*(1956+1) ∧ 1956*(1956+1) < q ∧ q-p < 1956 :=
  ⟨3825947, 3827893, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1957 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1957*(1957+1) ∧ 1957*(1957+1) < q ∧ q-p < 1957 :=
  ⟨3829873, 3831811, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1958 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1958*(1958+1) ∧ 1958*(1958+1) < q ∧ q-p < 1958 :=
  ⟨3833833, 3835747, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1959 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1959*(1959+1) ∧ 1959*(1959+1) < q ∧ q-p < 1959 :=
  ⟨3837703, 3839651, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1960 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1960*(1960+1) ∧ 1960*(1960+1) < q ∧ q-p < 1960 :=
  ⟨3841619, 3843571, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1961 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1961*(1961+1) ∧ 1961*(1961+1) < q ∧ q-p < 1961 :=
  ⟨3845537, 3847489, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1962 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1962*(1962+1) ∧ 1962*(1962+1) < q ∧ q-p < 1962 :=
  ⟨3849467, 3851413, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1963 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1963*(1963+1) ∧ 1963*(1963+1) < q ∧ q-p < 1963 :=
  ⟨3853403, 3855359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1964 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1964*(1964+1) ∧ 1964*(1964+1) < q ∧ q-p < 1964 :=
  ⟨3857327, 3859277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1965 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1965*(1965+1) ∧ 1965*(1965+1) < q ∧ q-p < 1965 :=
  ⟨3861241, 3863201, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1966 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1966*(1966+1) ∧ 1966*(1966+1) < q ∧ q-p < 1966 :=
  ⟨3865187, 3867131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1967 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1967*(1967+1) ∧ 1967*(1967+1) < q ∧ q-p < 1967 :=
  ⟨3869111, 3871073, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1968 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1968*(1968+1) ∧ 1968*(1968+1) < q ∧ q-p < 1968 :=
  ⟨3873091, 3875041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1969 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1969*(1969+1) ∧ 1969*(1969+1) < q ∧ q-p < 1969 :=
  ⟨3876979, 3878947, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1970 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1970*(1970+1) ∧ 1970*(1970+1) < q ∧ q-p < 1970 :=
  ⟨3880907, 3882871, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1971 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1971*(1971+1) ∧ 1971*(1971+1) < q ∧ q-p < 1971 :=
  ⟨3884893, 3886819, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1972 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1972*(1972+1) ∧ 1972*(1972+1) < q ∧ q-p < 1972 :=
  ⟨3888823, 3890759, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1973 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1973*(1973+1) ∧ 1973*(1973+1) < q ∧ q-p < 1973 :=
  ⟨3892741, 3894703, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1974 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1974*(1974+1) ∧ 1974*(1974+1) < q ∧ q-p < 1974 :=
  ⟨3896699, 3898651, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1975 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1975*(1975+1) ∧ 1975*(1975+1) < q ∧ q-p < 1975 :=
  ⟨3900649, 3902609, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1976 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1976*(1976+1) ∧ 1976*(1976+1) < q ∧ q-p < 1976 :=
  ⟨3904591, 3906557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1977 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1977*(1977+1) ∧ 1977*(1977+1) < q ∧ q-p < 1977 :=
  ⟨3908537, 3910507, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1978 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1978*(1978+1) ∧ 1978*(1978+1) < q ∧ q-p < 1978 :=
  ⟨3912497, 3914467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1979 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1979*(1979+1) ∧ 1979*(1979+1) < q ∧ q-p < 1979 :=
  ⟨3916469, 3918443, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1980 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1980*(1980+1) ∧ 1980*(1980+1) < q ∧ q-p < 1980 :=
  ⟨3920429, 3922403, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1981 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1981*(1981+1) ∧ 1981*(1981+1) < q ∧ q-p < 1981 :=
  ⟨3924409, 3926347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1982 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1982*(1982+1) ∧ 1982*(1982+1) < q ∧ q-p < 1982 :=
  ⟨3928361, 3930307, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1983 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1983*(1983+1) ∧ 1983*(1983+1) < q ∧ q-p < 1983 :=
  ⟨3932309, 3934289, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1984 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1984*(1984+1) ∧ 1984*(1984+1) < q ∧ q-p < 1984 :=
  ⟨3936271, 3938251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1985 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1985*(1985+1) ∧ 1985*(1985+1) < q ∧ q-p < 1985 :=
  ⟨3940247, 3942217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1986 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1986*(1986+1) ∧ 1986*(1986+1) < q ∧ q-p < 1986 :=
  ⟨3944219, 3946183, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1987 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1987*(1987+1) ∧ 1987*(1987+1) < q ∧ q-p < 1987 :=
  ⟨3948173, 3950159, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1988 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1988*(1988+1) ∧ 1988*(1988+1) < q ∧ q-p < 1988 :=
  ⟨3952217, 3954199, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1989 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1989*(1989+1) ∧ 1989*(1989+1) < q ∧ q-p < 1989 :=
  ⟨3956159, 3958147, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1990 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1990*(1990+1) ∧ 1990*(1990+1) < q ∧ q-p < 1990 :=
  ⟨3960137, 3962093, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1991 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1991*(1991+1) ∧ 1991*(1991+1) < q ∧ q-p < 1991 :=
  ⟨3964117, 3966089, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1992 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1992*(1992+1) ∧ 1992*(1992+1) < q ∧ q-p < 1992 :=
  ⟨3968113, 3970073, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1993 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1993*(1993+1) ∧ 1993*(1993+1) < q ∧ q-p < 1993 :=
  ⟨3972071, 3974053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1994 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1994*(1994+1) ∧ 1994*(1994+1) < q ∧ q-p < 1994 :=
  ⟨3976043, 3978031, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1995 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1995*(1995+1) ∧ 1995*(1995+1) < q ∧ q-p < 1995 :=
  ⟨3980051, 3982031, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1996 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1996*(1996+1) ∧ 1996*(1996+1) < q ∧ q-p < 1996 :=
  ⟨3984047, 3986033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1997 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1997*(1997+1) ∧ 1997*(1997+1) < q ∧ q-p < 1997 :=
  ⟨3988021, 3990011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1998 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1998*(1998+1) ∧ 1998*(1998+1) < q ∧ q-p < 1998 :=
  ⟨3992011, 3994007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1999 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1999*(1999+1) ∧ 1999*(1999+1) < q ∧ q-p < 1999 :=
  ⟨3996007, 3998003, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2000 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2000*(2000+1) ∧ 2000*(2000+1) < q ∧ q-p < 2000 :=
  ⟨4000037, 4002001, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2001 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2001*(2001+1) ∧ 2001*(2001+1) < q ∧ q-p < 2001 :=
  ⟨4004009, 4006007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2002 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2002*(2002+1) ∧ 2002*(2002+1) < q ∧ q-p < 2002 :=
  ⟨4008023, 4010021, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2003 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2003*(2003+1) ∧ 2003*(2003+1) < q ∧ q-p < 2003 :=
  ⟨4012067, 4014047, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2004 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2004*(2004+1) ∧ 2004*(2004+1) < q ∧ q-p < 2004 :=
  ⟨4016039, 4018039, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2005 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2005*(2005+1) ∧ 2005*(2005+1) < q ∧ q-p < 2005 :=
  ⟨4020119, 4022041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2006 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2006*(2006+1) ∧ 2006*(2006+1) < q ∧ q-p < 2006 :=
  ⟨4024049, 4026053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2007 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2007*(2007+1) ∧ 2007*(2007+1) < q ∧ q-p < 2007 :=
  ⟨4028069, 4030063, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2008 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2008*(2008+1) ∧ 2008*(2008+1) < q ∧ q-p < 2008 :=
  ⟨4032071, 4034077, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2009 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2009*(2009+1) ∧ 2009*(2009+1) < q ∧ q-p < 2009 :=
  ⟨4036117, 4038113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2010 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2010*(2010+1) ∧ 2010*(2010+1) < q ∧ q-p < 2010 :=
  ⟨4040119, 4042111, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2011 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2011*(2011+1) ∧ 2011*(2011+1) < q ∧ q-p < 2011 :=
  ⟨4044179, 4046173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2012 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2012*(2012+1) ∧ 2012*(2012+1) < q ∧ q-p < 2012 :=
  ⟨4048171, 4050161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2013 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2013*(2013+1) ∧ 2013*(2013+1) < q ∧ q-p < 2013 :=
  ⟨4052201, 4054207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2014 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2014*(2014+1) ∧ 2014*(2014+1) < q ∧ q-p < 2014 :=
  ⟨4056229, 4058227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2015 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2015*(2015+1) ∧ 2015*(2015+1) < q ∧ q-p < 2015 :=
  ⟨4060237, 4062241, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2016 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2016*(2016+1) ∧ 2016*(2016+1) < q ∧ q-p < 2016 :=
  ⟨4064299, 4066273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2017 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2017*(2017+1) ∧ 2017*(2017+1) < q ∧ q-p < 2017 :=
  ⟨4068301, 4070309, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2018 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2018*(2018+1) ∧ 2018*(2018+1) < q ∧ q-p < 2018 :=
  ⟨4072337, 4074347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2019 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2019*(2019+1) ∧ 2019*(2019+1) < q ∧ q-p < 2019 :=
  ⟨4076377, 4078387, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2020 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2020*(2020+1) ∧ 2020*(2020+1) < q ∧ q-p < 2020 :=
  ⟨4080409, 4082423, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2021 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2021*(2021+1) ∧ 2021*(2021+1) < q ∧ q-p < 2021 :=
  ⟨4084517, 4086473, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2022 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2022*(2022+1) ∧ 2022*(2022+1) < q ∧ q-p < 2022 :=
  ⟨4088521, 4090507, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2023 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2023*(2023+1) ∧ 2023*(2023+1) < q ∧ q-p < 2023 :=
  ⟨4092547, 4094561, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2024 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2024*(2024+1) ∧ 2024*(2024+1) < q ∧ q-p < 2024 :=
  ⟨4096607, 4098607, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2025 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2025*(2025+1) ∧ 2025*(2025+1) < q ∧ q-p < 2025 :=
  ⟨4100641, 4102663, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2026 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2026*(2026+1) ∧ 2026*(2026+1) < q ∧ q-p < 2026 :=
  ⟨4104707, 4106723, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2027 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2027*(2027+1) ∧ 2027*(2027+1) < q ∧ q-p < 2027 :=
  ⟨4108757, 4110781, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2028 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2028*(2028+1) ∧ 2028*(2028+1) < q ∧ q-p < 2028 :=
  ⟨4112807, 4114819, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2029 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2029*(2029+1) ∧ 2029*(2029+1) < q ∧ q-p < 2029 :=
  ⟨4116887, 4118893, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2030 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2030*(2030+1) ∧ 2030*(2030+1) < q ∧ q-p < 2030 :=
  ⟨4120931, 4122941, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2031 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2031*(2031+1) ∧ 2031*(2031+1) < q ∧ q-p < 2031 :=
  ⟨4124993, 4127003, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2032 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2032*(2032+1) ∧ 2032*(2032+1) < q ∧ q-p < 2032 :=
  ⟨4129031, 4131059, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2033 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2033*(2033+1) ∧ 2033*(2033+1) < q ∧ q-p < 2033 :=
  ⟨4133113, 4135123, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2034 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2034*(2034+1) ∧ 2034*(2034+1) < q ∧ q-p < 2034 :=
  ⟨4137173, 4139203, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2035 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2035*(2035+1) ∧ 2035*(2035+1) < q ∧ q-p < 2035 :=
  ⟨4141273, 4143281, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2036 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2036*(2036+1) ∧ 2036*(2036+1) < q ∧ q-p < 2036 :=
  ⟨4145333, 4147357, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2037 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2037*(2037+1) ∧ 2037*(2037+1) < q ∧ q-p < 2037 :=
  ⟨4149389, 4151423, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2038 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2038*(2038+1) ∧ 2038*(2038+1) < q ∧ q-p < 2038 :=
  ⟨4153477, 4155511, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2039 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2039*(2039+1) ∧ 2039*(2039+1) < q ∧ q-p < 2039 :=
  ⟨4157563, 4159583, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2040 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2040*(2040+1) ∧ 2040*(2040+1) < q ∧ q-p < 2040 :=
  ⟨4161629, 4163651, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2041 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2041*(2041+1) ∧ 2041*(2041+1) < q ∧ q-p < 2041 :=
  ⟨4165699, 4167731, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2042 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2042*(2042+1) ∧ 2042*(2042+1) < q ∧ q-p < 2042 :=
  ⟨4169783, 4171813, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2043 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2043*(2043+1) ∧ 2043*(2043+1) < q ∧ q-p < 2043 :=
  ⟨4173853, 4175893, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2044 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2044*(2044+1) ∧ 2044*(2044+1) < q ∧ q-p < 2044 :=
  ⟨4178021, 4180051, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2045 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2045*(2045+1) ∧ 2045*(2045+1) < q ∧ q-p < 2045 :=
  ⟨4182043, 4184087, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2046 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2046*(2046+1) ∧ 2046*(2046+1) < q ∧ q-p < 2046 :=
  ⟨4186151, 4188187, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2047 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2047*(2047+1) ∧ 2047*(2047+1) < q ∧ q-p < 2047 :=
  ⟨4190231, 4192261, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2048 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2048*(2048+1) ∧ 2048*(2048+1) < q ∧ q-p < 2048 :=
  ⟨4194319, 4196363, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2049 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2049*(2049+1) ∧ 2049*(2049+1) < q ∧ q-p < 2049 :=
  ⟨4198409, 4200451, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2050 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 2050*(2050+1) ∧ 2050*(2050+1) < q ∧ q-p < 2050 :=
  ⟨4202521, 4204553, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_1901_1925 (k : ℕ) (hlo : 1901 ≤ k) (hhi : k ≤ 1925) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
  interval_cases k
  · exact exists_1901
  · exact exists_1902
  · exact exists_1903
  · exact exists_1904
  · exact exists_1905
  · exact exists_1906
  · exact exists_1907
  · exact exists_1908
  · exact exists_1909
  · exact exists_1910
  · exact exists_1911
  · exact exists_1912
  · exact exists_1913
  · exact exists_1914
  · exact exists_1915
  · exact exists_1916
  · exact exists_1917
  · exact exists_1918
  · exact exists_1919
  · exact exists_1920
  · exact exists_1921
  · exact exists_1922
  · exact exists_1923
  · exact exists_1924
  · exact exists_1925
private theorem block_1926_1950 (k : ℕ) (hlo : 1926 ≤ k) (hhi : k ≤ 1950) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
  interval_cases k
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
  · exact exists_1947
  · exact exists_1948
  · exact exists_1949
  · exact exists_1950
private theorem block_1951_1975 (k : ℕ) (hlo : 1951 ≤ k) (hhi : k ≤ 1975) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
  interval_cases k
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
  · exact exists_1972
  · exact exists_1973
  · exact exists_1974
  · exact exists_1975
private theorem block_1976_2000 (k : ℕ) (hlo : 1976 ≤ k) (hhi : k ≤ 2000) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
  interval_cases k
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
  · exact exists_1997
  · exact exists_1998
  · exact exists_1999
  · exact exists_2000
private theorem block_2001_2025 (k : ℕ) (hlo : 2001 ≤ k) (hhi : k ≤ 2025) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
  interval_cases k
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
  · exact exists_2022
  · exact exists_2023
  · exact exists_2024
  · exact exists_2025
private theorem block_2026_2050 (k : ℕ) (hlo : 2026 ≤ k) (hhi : k ≤ 2050) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
  interval_cases k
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
  · exact exists_2047
  · exact exists_2048
  · exact exists_2049
  · exact exists_2050

private theorem of_range (k : ℕ) (hlo : 1901 ≤ k) (hN : k ≤ 2050) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
  rcases Nat.lt_or_ge k 1926 with h1926 | h1926
  · exact block_1901_1925 k hlo (Nat.lt_succ_iff.mp h1926)
  rcases Nat.lt_or_ge k 1951 with h1951 | h1951
  · exact block_1926_1950 k h1926 (Nat.lt_succ_iff.mp h1951)
  rcases Nat.lt_or_ge k 1976 with h1976 | h1976
  · exact block_1951_1975 k h1951 (Nat.lt_succ_iff.mp h1976)
  rcases Nat.lt_or_ge k 2001 with h2001 | h2001
  · exact block_1976_2000 k h1976 (Nat.lt_succ_iff.mp h2001)
  rcases Nat.lt_or_ge k 2026 with h2026 | h2026
  · exact block_2001_2025 k h2001 (Nat.lt_succ_iff.mp h2026)
  exact block_2026_2050 k h2026 hN

def H1 : Prop := ∀ k : ℕ, 1900 < k → k ≤ 2050 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k

def H2 : Prop := ∀ k : ℕ, 2050 < k → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k

theorem H1_holds : H1 := by
  intro k hlo hhi
  have hl : 1901 ≤ k := by omega
  exact of_range k hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a257230_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 2050
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a257230_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
