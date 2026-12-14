module

public import Spectrum.Task4.Dyadic

@[expose] public section

namespace Spectrum.Work4
open Finset

/-- A sorted list in (b, 2a) works for every m in [a,b]. -/
private def check (u : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, p :: l => decide (b < p ∧ p < u ∧ 2 ≤ p ∧ p.minFac = p) && check u p l

private lemma sound {u b : ℕ} {l : List ℕ} (ok : check u b l) :
    l.Nodup ∧ ∀ p ∈ l, b < p ∧ p < u ∧ p.Prime := by
  induction l generalizing b with
  | nil => simp
  | cons p l ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨bp, pu, pp⟩, rest⟩ := ok
    obtain ⟨nd, all⟩ := ih rest
    refine ⟨List.nodup_cons.mpr ⟨fun h => (lt_irrefl p) (all p h).1,nd⟩, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨bp,pu,Nat.prime_def_minFac.mpr pp⟩
    · exact ⟨bp.trans (all r hr).1,(all r hr).2⟩

private theorem block (a b : ℕ) (l : List ℕ) (ok : check (2*a) b l)
    (cnt : 3 ≤ l.length ∧ (15 ≤ b → 4 ≤ l.length))
    (big : 2^b * (2*b)^3 < l.prod^3) {m : ℕ} (lo : a ≤ m) (hi : m ≤ b) :
    Abundant m := by
  obtain ⟨nd, all⟩ := sound ok
  have sub : l.toFinset ⊆ band m := by
    intro p hp
    obtain ⟨x,y,z⟩ := all p (List.mem_toFinset.mp hp)
    exact mem_band.mpr ⟨by omega,by omega,z⟩
  have card := card_le_card sub
  rw [List.toFinset_card_of_nodup nd] at card
  have prod : l.prod ≤ ∏ p ∈ band m, p := by
    have := prod_le_prod_of_subset_of_one_le (f := id) sub
      (fun p hp _ => (mem_band.mp hp).2.2.pos)
    rw [List.prod_toFinset id nd] at this
    simpa using this
  refine ⟨cnt.1.trans card, fun h => (cnt.2 (h.trans hi)).trans card, ?_⟩
  exact lt_of_le_of_lt (by gcongr : 2^m * (2*m)^3 ≤ 2^b * (2*b)^3)
    (big.trans_le (Nat.pow_le_pow_left prod _))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem abundant {m : ℕ} (hm : 9 ≤ m) : Abundant m := by
  by_cases large : 4096 ≤ m
  · exact large_abundant large
  by_cases h10 : m ≤ 10
  · exact block 9 10
      [11, 13, 17]
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  by_cases h12 : m ≤ 12
  · exact block 11 12
      [13, 17, 19]
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  by_cases h14 : m ≤ 14
  · exact block 13 14
      [17, 19, 23]
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  by_cases h16 : m ≤ 16
  · exact block 15 16
      [17, 19, 23, 29]
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  by_cases h18 : m ≤ 18
  · exact block 17 18
      [19, 23, 29, 31]
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  by_cases h22 : m ≤ 22
  · exact block 19 22
      [23, 29, 31, 37]
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  by_cases h30 : m ≤ 30
  · exact block 23 30
      [31, 37, 41, 43]
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  by_cases h46 : m ≤ 46
  · exact block 31 46
      [47, 53, 59, 61]
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  by_cases h70 : m ≤ 70
  · exact block 47 70
      [71, 73, 79, 83, 89]
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  by_cases h106 : m ≤ 106
  · exact block 71 106
      [107, 109, 113, 127, 131, 137, 139]
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  by_cases h166 : m ≤ 166
  · exact block 107 166
      [167, 173, 179, 181, 191, 193, 197, 199, 211]
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  by_cases h262 : m ≤ 262
  · exact block 167 262
      [263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331]
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  by_cases h423 : m ≤ 423
  · exact block 263 423
      [431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523]
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  by_cases h672 : m ≤ 672
  · exact block 424 672
      [673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797,
       809, 811, 821, 823, 827, 829, 839]
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  by_cases h1086 : m ≤ 1086
  · exact block 673 1086
      [1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187,
       1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291,
       1297, 1301, 1303, 1307, 1319, 1321, 1327]
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  by_cases h1746 : m ≤ 1746
  · exact block 1087 1746
      [1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871,
       1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993,
       1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089,
       2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161]
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  by_cases h2796 : m ≤ 2796
  · exact block 1747 2796
      [2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909,
       2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041,
       3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187,
       3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313,
       3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433,
       3449, 3457, 3461, 3463, 3467, 3469, 3491]
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  exact block 2797 4095
      [4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229,
       4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349,
       4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483,
       4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621,
       4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733,
       4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889,
       4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999,
       5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113,
       5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273,
       5279, 5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413,
       5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519,
       5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591]
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by omega) (by omega)

/-- The lower bound survives deleting any one prime from the band. -/
theorem product_erase {m : ℕ} (hm : 9 ≤ m) (r : ℕ) :
    2^m < (∏ p ∈ (band m).erase r, p)^3 := by
  have le : (∏ p ∈ band m, p) ≤ (∏ p ∈ (band m).erase r, p)*(2*m) := by
    by_cases h : r ∈ band m
    · exact (prod_erase_mul _ (fun p => p) h).symm.le.trans
        (Nat.mul_le_mul_left _ (mem_band.mp h).2.1.le)
    · rw [erase_eq_of_notMem h]
      exact Nat.le_mul_of_pos_right _ (by omega)
  have big := (abundant hm).2.2.trans_le (Nat.pow_le_pow_left le 3)
  rw [mul_pow _ (2*m)] at big
  exact Nat.lt_of_mul_lt_mul_right big

end Spectrum.Work4
