import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum.Prime
import Target

private theorem center_mod_six {n : Nat} (hn : 5 < n)
    (lo : (n - 1).Prime) (hi : (n + 1).Prime) : n % 6 = 0 := by
  have hpar := lo.eq_two_or_odd.resolve_left (by omega)
  have hlo : (n - 1) % 3 ≠ 0 := by
    intro hz
    rcases lo.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hz) with h | h <;> omega
  have hhi : (n + 1) % 3 ≠ 0 := by
    intro hz
    rcases hi.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hz) with h | h <;> omega
  have heven : n % 2 = 0 := by omega
  have hthree : n % 3 = 0 := by
    have residues : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases residues with h | h | h <;> omega
  exact Nat.mod_eq_zero_of_dvd (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 3) (Nat.dvd_of_mod_eq_zero heven) (Nat.dvd_of_mod_eq_zero hthree))

private def listedWidths : List Nat :=
  [5, 11, 13, 19, 25, 29, 31, 35, 41, 49, 55, 59, 61, 65, 71, 79, 85, 89, 91,
    95, 101, 109, 115, 119, 121, 125, 131, 139, 145, 149, 151, 155, 161, 169, 175,
    179, 181, 185, 191, 199, 205, 209, 211, 215, 221, 229, 235, 239, 241, 245]

private theorem prime_avoids_five {p : Nat} (hp : p.Prime) (large : 5 < p) :
    p % 5 ≠ 0 := by
  intro hz
  rcases hp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero hz) with h | h <;> omega

private theorem good_residue_of_large_center {k n m : Nat} (hk : 5 ≤ k)
    (hgap : 5 < n - k) (eye : strictDoubleTwinPrimeEye k n m) :
    k % 5 ≠ 2 ∧ k % 5 ≠ 3 := by
  rcases eye with ⟨_, offsets, lo, hi, nk, pk, ml, mh, mk, qk⟩
  have rn : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  have hlo := prime_avoids_five lo (by omega)
  have hhi := prime_avoids_five hi (by omega)
  have hnk := prime_avoids_five nk hgap
  have hpk := prime_avoids_five pk (by omega)
  have hml := prime_avoids_five ml (by rcases offsets with h | h <;> omega)
  have hmh := prime_avoids_five mh (by rcases offsets with h | h <;> omega)
  have hmk := prime_avoids_five mk (by rcases offsets with h | h <;> omega)
  have hqk := prime_avoids_five qk (by rcases offsets with h | h <;> omega)
  constructor <;> intro rk <;>
    rcases offsets with off | off <;>
    rcases rn with r | r | r | r | r <;> omega

-- Check the admissible residue classes against each width in a finite interval.
private def residueCheck (start length : Nat) : Bool :=
  (List.range' start length).all fun k =>
    !(decide ((k % 6 = 1 ∨ k % 6 = 5) ∧ k % 5 ≠ 2 ∧ k % 5 ≠ 3)) ||
      listedWidths.contains k

private theorem residueBlock {start length k : Nat}
    (check : residueCheck start length = true) (lo : start ≤ k) (hi : k < start + length)
    (h6 : k % 6 = 1 ∨ k % 6 = 5) (h5 : k % 5 ≠ 2 ∧ k % 5 ≠ 3) :
    k ∈ listedWidths := by
  have value := List.all_eq_true.mp check k (List.mem_range'_1.mpr ⟨lo, hi⟩)
  have residues : decide ((k % 6 = 1 ∨ k % 6 = 5) ∧ k % 5 ≠ 2 ∧ k % 5 ≠ 3) = true :=
    decide_eq_true ⟨h6, h5⟩
  simpa only [residues, Bool.not_true, Bool.false_or, List.contains_iff_mem] using value

private theorem residue_is_listed {k : Nat} (lo : 5 ≤ k) (hi : k ≤ 245)
    (h6 : k % 6 = 1 ∨ k % 6 = 5) (h5 : k % 5 ≠ 2 ∧ k % 5 ≠ 3) :
    k ∈ listedWidths := by
  by_cases inside : k < 29
  · exact residueBlock (start := 5) (length := 24) (by rfl) (by omega) inside h6 h5
  by_cases inside : k < 53
  · exact residueBlock (start := 29) (length := 24) (by rfl) (by omega) inside h6 h5
  by_cases inside : k < 77
  · exact residueBlock (start := 53) (length := 24) (by rfl) (by omega) inside h6 h5
  by_cases inside : k < 101
  · exact residueBlock (start := 77) (length := 24) (by rfl) (by omega) inside h6 h5
  by_cases inside : k < 125
  · exact residueBlock (start := 101) (length := 24) (by rfl) (by omega) inside h6 h5
  by_cases inside : k < 149
  · exact residueBlock (start := 125) (length := 24) (by rfl) (by omega) inside h6 h5
  by_cases inside : k < 173
  · exact residueBlock (start := 149) (length := 24) (by rfl) (by omega) inside h6 h5
  by_cases inside : k < 197
  · exact residueBlock (start := 173) (length := 24) (by rfl) (by omega) inside h6 h5
  by_cases inside : k < 221
  · exact residueBlock (start := 197) (length := 24) (by rfl) (by omega) inside h6 h5
  by_cases inside : k < 245
  · exact residueBlock (start := 221) (length := 24) (by rfl) (by omega) inside h6 h5
  exact residueBlock (start := 245) (length := 1) (by rfl) (by omega) (by omega) h6 h5

private theorem width_is_listed {k n m : Nat} (lo : 5 ≤ k) (hi : k ≤ 245)
    (eye : strictDoubleTwinPrimeEye k n m) : k ∈ listedWidths := by
  rcases eye with ⟨gt, offsets, lower, upper, nk, pk, ml, mh, mk, qk⟩
  have hn : n % 6 = 0 := center_mod_six (by omega) lower upper
  have hm : m % 6 = 0 := center_mod_six (by rcases offsets with h | h <;> omega) ml mh
  have hkmod : k % 6 = 1 ∨ k % 6 = 5 := by
    rcases offsets with off | off <;> omega
  by_cases clean : k % 5 ≠ 2 ∧ k % 5 ≠ 3
  · exact residue_is_listed lo hi hkmod clean
  -- When the modulo-five obstruction fails, its multiple of five must be five itself.
  have gap : n - k ≤ 5 := by
    by_contra! h
    exact clean (good_residue_of_large_center lo h
      ⟨gt, offsets, lower, upper, nk, pk, ml, mh, mk, qk⟩)
  have atLeastTwo := nk.two_le
  have edge : n - k = 5 ∧ k % 6 = 1 := by rcases hkmod with h | h <;> omega
  have down : m + 1 = n + k := by rcases offsets with h | h <;> omega
  have hqk := prime_avoids_five qk (by omega)
  have kres : k % 5 = 3 := by
    have bad : k % 5 = 2 ∨ k % 5 = 3 := by simpa only [not_and_or, not_not] using clean
    rcases bad with h | h <;> omega
  have exc : k = 13 ∨ k = 43 ∨ k = 73 ∨ k = 103 ∨ k = 133 ∨
      k = 163 ∨ k = 193 ∨ k = 223 := by omega
  rcases exc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · have e : n + 1 = 49 := by omega
    rw [e] at upper
    norm_num at upper
  · have e : n - 1 = 77 := by omega
    rw [e] at lower
    norm_num at lower
  · have e : m - 1 = 209 := by omega
    rw [e] at ml
    norm_num at ml
  · have e : m + 133 = 403 := by omega
    rw [e] at qk
    norm_num at qk
  · have e : n + 1 = 169 := by omega
    rw [e] at upper
    norm_num at upper
  · have e : m + 193 = 583 := by omega
    rw [e] at qk
    norm_num at qk
  · have e : n + 223 = 451 := by omega
    rw [e] at pk
    norm_num at pk

private theorem eyes_of_listed {k : Nat} (hk : k ∈ listedWidths) :
    ∃ n m : Nat, n < 100000 ∧ strictDoubleTwinPrimeEye k n m := by
  simp only [listedWidths, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl
  · exact ⟨12, 18, by norm_num [strictDoubleTwinPrimeEye]⟩
  · exact ⟨18, 30, by norm_num [strictDoubleTwinPrimeEye]⟩
  · exact ⟨18, 30, by norm_num [strictDoubleTwinPrimeEye]⟩
  · exact ⟨42, 60, by norm_num [strictDoubleTwinPrimeEye]⟩
  · exact ⟨2088, 2112, by norm_num [strictDoubleTwinPrimeEye]⟩
  · exact ⟨42, 72, by norm_num [strictDoubleTwinPrimeEye]⟩
  · exact ⟨42, 72, by norm_num [strictDoubleTwinPrimeEye]⟩
  · exact ⟨102, 138, by norm_num [strictDoubleTwinPrimeEye]⟩
  · exact ⟨108, 150, by norm_num [strictDoubleTwinPrimeEye]⟩
  · exact ⟨60, 108, by norm_num [strictDoubleTwinPrimeEye]⟩
  · exact ⟨228, 282, by norm_num [strictDoubleTwinPrimeEye]⟩
  · exact ⟨138, 198, by norm_num [strictDoubleTwinPrimeEye]⟩
  · exact ⟨1032, 1092, by norm_num [strictDoubleTwinPrimeEye]⟩
  · exact ⟨1932, 1998, by norm_num [strictDoubleTwinPrimeEye]⟩
  · exact ⟨108, 180, by norm_num [strictDoubleTwinPrimeEye]⟩
  · exact ⟨150, 228, by norm_num [strictDoubleTwinPrimeEye]⟩
  · exact ⟨108, 192, by norm_num [strictDoubleTwinPrimeEye]⟩
  · exact ⟨102, 192, by norm_num [strictDoubleTwinPrimeEye]⟩
  · exact ⟨102, 192, by norm_num [strictDoubleTwinPrimeEye]⟩
  · exact ⟨102, 198, by norm_num [strictDoubleTwinPrimeEye]⟩
  · exact ⟨180, 282, by norm_num [strictDoubleTwinPrimeEye]⟩
  · exact ⟨240, 348, by norm_num [strictDoubleTwinPrimeEye]⟩
  · exact ⟨348, 462, by norm_num [strictDoubleTwinPrimeEye]⟩
  · exact ⟨150, 270, by norm_num [strictDoubleTwinPrimeEye]⟩
  · exact ⟨192, 312, by norm_num [strictDoubleTwinPrimeEye]⟩
  · exact ⟨2142, 2268, by norm_num [strictDoubleTwinPrimeEye]⟩
  · exact ⟨138, 270, by norm_num [strictDoubleTwinPrimeEye]⟩
  · exact ⟨432, 570, by norm_num [strictDoubleTwinPrimeEye]⟩
  · exact ⟨4788, 4932, by norm_num [strictDoubleTwinPrimeEye]⟩
  · exact ⟨420, 570, by norm_num [strictDoubleTwinPrimeEye]⟩
  · exact ⟨198, 348, by norm_num [strictDoubleTwinPrimeEye]⟩
  · exact ⟨192, 348, by norm_num [strictDoubleTwinPrimeEye]⟩
  · exact ⟨270, 432, by norm_num [strictDoubleTwinPrimeEye]⟩
  · exact ⟨432, 600, by norm_num [strictDoubleTwinPrimeEye]⟩
  · exact ⟨1278, 1452, by norm_num [strictDoubleTwinPrimeEye]⟩
  · exact ⟨240, 420, by norm_num [strictDoubleTwinPrimeEye]⟩
  · exact ⟨240, 420, by norm_num [strictDoubleTwinPrimeEye]⟩
  · exact ⟨642, 828, by norm_num [strictDoubleTwinPrimeEye]⟩
  · exact ⟨270, 462, by norm_num [strictDoubleTwinPrimeEye]⟩
  · exact ⟨462, 660, by norm_num [strictDoubleTwinPrimeEye]⟩
  · exact ⟨51768, 51972, by norm_num [strictDoubleTwinPrimeEye]⟩
  · exact ⟨810, 1020, by norm_num [strictDoubleTwinPrimeEye]⟩
  · exact ⟨312, 522, by norm_num [strictDoubleTwinPrimeEye]⟩
  · exact ⟨90402, 90618, by norm_num [strictDoubleTwinPrimeEye]⟩
  · exact ⟨240, 462, by norm_num [strictDoubleTwinPrimeEye]⟩
  · exact ⟨822, 1050, by norm_num [strictDoubleTwinPrimeEye]⟩
  · exact ⟨828, 1062, by norm_num [strictDoubleTwinPrimeEye]⟩
  · exact ⟨282, 522, by norm_num [strictDoubleTwinPrimeEye]⟩
  · exact ⟨642, 882, by norm_num [strictDoubleTwinPrimeEye]⟩
  · exact ⟨1032, 1278, by norm_num [strictDoubleTwinPrimeEye]⟩

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨?_, ?_⟩
  · intro k lo hi
    change (∃ n m, n < 100000 ∧ strictDoubleTwinPrimeEye k n m) ↔ k ∈ listedWidths
    exact ⟨fun ⟨_, _, _, eye⟩ => width_is_listed lo hi eye, eyes_of_listed⟩
  · norm_num [strictDoubleTwinPrimeEye]
