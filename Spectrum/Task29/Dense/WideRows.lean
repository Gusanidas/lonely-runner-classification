module

public import Spectrum.Task29.Dense.Rows
public import Spectrum.Task29.Dense.WideCover
public import Spectrum.Task29.Dense.WidePartner
public import Spectrum.Task29.Dense.WideWeights

@[expose] public section

namespace Spectrum.Work29.Dense
open Reduction Finset Work3

variable {M a u i : ℕ} {V H : Finset ℕ} {K : ℕ → ℕ} {E : ℝ}

theorem RegularRows.wide_restricted (r : RegularRows M V H K E)
    (ha : a ∈ group H K 2) (maximal : a = largest H K 2)
    (reach : (u-1)*a < M) (S : Finset ℕ) (subI : S ⊆ Reduction.units M a)
    (span : ∀ F ∈ S, 2*(F-a) < M-a ∧ F < M-a)
    (cop : ∀ F ∈ S, ∀ l, 2 ≤ l → l < u → F.Coprime l)
    (higher : ∀ F ∈ S, 3 < u → 100*F < 40*M)
    (num : H.card+i+1 = (insertions M V).card) :
    ∑ F ∈ S, Reduction.weight (K a*a) F ≤
      (8/7)*(((M-a : ℕ) : ℝ)/M)*((group H K u).card+(i : ℝ)+1) := by
  obtain ⟨mem,tk⟩ := mem_filter.mp ha
  obtain ⟨ap,am,_⟩ := r.hole _ mem
  obtain ⟨hk,ab,_⟩ := preliminary_bounds (r.bound _ mem)
  obtain ⟨B,sub,count,out⟩ := r.blockers u
  have upper := half_cost M a (K a) V B S r.input (r.hole _ mem) hk (by omega) sub subI
    (fun F hF => (span F hF).1) ?_ (fun w hw => r.center mem (sub hw))
  · have eq : (B.card : ℝ) = ((group H K u).card : ℝ)+i+1 := by
      exact_mod_cast (show B.card = (group H K u).card+i+1 by omega)
    rwa [eq] at upper
  intro v hv free F h p hp x hx xf
  have af := (mem_Ico.mp (mem_filter.mp (subI h)).1).1
  have kp : (0 : ℝ) < K a := by exact_mod_cast (show 0 < K a by omega)
  have xp : 0 ≤ x := le_trans (by positivity) hx
  by_cases small : v < M
  · exact retained_good ap am af hp (r.input.valid.1 v hv) small
      (fun d => by
        have := r.center mem hv d
        have := Nat.mul_le_mul_right (M-a) hk
        omega) xp xf
  obtain ⟨e,he,lu,rfl⟩ := out _ hv free (by omega)
  have be := r.bound _ he
  have hl := (preliminary_bounds be).1
  have ea : e ≤ a := by
    rw [maximal]
    exact le_largest (mem_filter.mpr ⟨he,hl⟩)
  apply wide_partner_window ap (r.hole _ he).1 ab be
    ((Nat.mul_le_mul_right _ (by omega : K e ≤ u-1)).trans_lt reach) af ea (span F h).2
    (fun large => higher F h (by omega)) (cop _ h _ hl lu) hp xp xf
  intro dvd
  have vc : (K a : ℝ)*↑(M-a) ≤ ↑(K e*(M-e)) := by exact_mod_cast r.center mem hv dvd
  have := (div_le_iff₀ kp).mp hx
  nlinarith only [mul_le_mul_of_nonneg_right vc xp,
    mul_le_mul_of_nonneg_right this (Nat.cast_nonneg (α := ℝ) (M-a))]

theorem lower_weight {a k : ℕ} {b d E c : ℝ} {S : Finset ℕ} (ap : 0 < a) (hk : 2 ≤ k)
    (bp : b = 1 ∨ b = 1/4) (den : 0 ≤ d) (err : 0 ≤ E)
    (mem : ∀ F ∈ S, (a : ℝ) ≤ (F : ℝ) ∧ (F : ℝ) < a*(1+b))
    (initialSegments : ∀ j : ℕ, j < 128 → d*((a : ℝ)*b*((j : ℝ)+1)/128)-E ≤
      ((S.filter (fun (F : ℕ) => (F : ℝ) < a*(1+b*((j : ℝ)+1)/128))).card : ℝ))
    (constant : (b = 1 → c = 19/100) ∧ (b = 1/4 → c = 19/200)) :
    d*c*a-E/2 ≤ ∑ F ∈ S, Reduction.weight (k*a) F := by
  have ar : (0 : ℝ) < a := by exact_mod_cast ap
  have bpos : 0 < b := by rcases bp with rfl | rfl <;> norm_num
  have b1 : b ≤ 1 := by rcases bp with rfl | rfl <;> norm_num
  have low := layered_weight ar bpos b1 den err mem initialSegments
  have c_le : c ≤ (b/128)*(∑ j ∈ range 128, layers b j) := by
    rcases bp with eq | eq
    · rw [constant.1 eq,eq]
      linarith only [layer_constants.1]
    · rw [constant.2 eq,eq]
      linarith only [layer_constants.2]
  have step : d*c*a-E/2 ≤ d*((a : ℝ)*b/128)*(∑ j ∈ range 128, layers b j)-E/2 := by
    nlinarith only [mul_le_mul_of_nonneg_left c_le (mul_nonneg den ar.le)]
  apply (step.trans low).trans
  apply sum_le_sum
  intro F hF
  have af := (mem F hF).1
  have fp := ar.trans_le af
  have kk : (2 : ℝ) ≤ k := by exact_mod_cast hk
  unfold Reduction.weight
  apply le_max_of_le_right
  rw [le_min_iff]
  constructor
  · have := (div_le_one fp).mpr af
    linarith
  · have le := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right kk ar.le) fp.le
    rw [mul_div_assoc] at le
    linarith

noncomputable def doubledTrials (M a : ℕ) (n : ℝ) : Finset ℕ := by
  classical
  exact (Ico a M).filter (fun (F : ℕ) => F.Coprime (2*(M-a)) ∧ (F : ℝ) < a+n)

theorem doubled_count {M a : ℕ} (am : a < M) {H : ℝ} (_hp : 0 ≤ H) (hq : H ≤ (↑(M-a) : ℝ)) :
    H/ratioA (2*(M-a)) - 2^(2*(M-a)).primeFactors.card ≤
      ((doubledTrials M a H).card : ℝ) := by
  classical
  let q := 2*(M-a)
  let m := ⌈H⌉₊
  have qp : 0 < q := by unfold q; omega
  have hm : m ≤ M-a := Nat.ceil_le.mpr hq
  have eq : doubledTrials M a H = (Ico a (a+m)).filter (fun F => F.Coprime q) := by
    ext F
    simp only [doubledTrials,mem_filter,mem_Ico]
    constructor
    · rintro ⟨⟨af,_⟩,cop,lt⟩
      have hh : (↑(F-a) : ℝ) < H := by rw [Nat.cast_sub af]; linarith
      have := Nat.lt_ceil.mpr hh
      exact ⟨⟨af,by omega⟩,cop⟩
    · rintro ⟨⟨af,lt⟩,cop⟩
      have hh := Nat.lt_ceil.mp (show F-a < m by omega)
      rw [Nat.cast_sub af] at hh
      exact ⟨⟨af,by omega⟩,cop,by linarith⟩
  rw [eq]
  change H/ratioA q - 2^q.primeFactors.card ≤ _
  apply le_trans _ (card_coprime_Ico_ge q a m qp)
  have qt : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr qp
  rw [ratioA,div_div_eq_mul_div]
  exact sub_le_sub_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.le_ceil H) qt.le) (by positivity)) _

private theorem nth_eq {i p : ℕ} (hp : p.Prime) (hc : Nat.count Nat.Prime p = i) :
    Nat.nth Nat.Prime i = p := by rw [← hc]; exact Nat.nth_count hp

private theorem prim_eight : Work1.prim 8 = 2*cutoff29 := by
  have n5 : Nat.nth Nat.Prime 5 = 13 := nth_eq (by norm_num) (by decide +kernel)
  have n6 : Nat.nth Nat.Prime 6 = 17 := nth_eq (by norm_num) (by decide +kernel)
  have n7 : Nat.nth Nat.Prime 7 = 19 := nth_eq (by norm_num) (by decide +kernel)
  norm_num [Work1.prim,prod_range_succ,n5,n6,n7,cutoff29]

theorem doubled_error {M a : ℕ} (big : cutoff29 ≤ M) (am : a < M) :
    (2^(2*(M-a)).primeFactors.card : ℝ) < 53*(M : ℝ)/10^6 := by
  let q := 2*(M-a)
  have qp : 0 < q := by unfold q; omega
  have bound : cutoff29*2^q.primeFactors.card ≤ 256*M := by
    by_cases few : q.primeFactors.card ≤ 8
    · have t : 2^q.primeFactors.card ≤ 256 :=
        Nat.pow_le_pow_right (by decide : 0 < 2) few
      nlinarith only [Nat.mul_le_mul big t]
    have hle (k : ℕ) : 2*cutoff29*2^k ≤ Work1.prim (8+k) := by
      induction k with
      | zero => simp [prim_eight]
      | succ k ih =>
        rw [show 8+(k+1) = (8+k)+1 by omega,Work1.prim,prod_range_succ,pow_succ,← mul_assoc]
        exact Nat.mul_le_mul ih (Nat.prime_nth_prime _).two_le
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 8 ≤ q.primeFactors.card by omega)
    have h : 2*cutoff29*2^k ≤ q := (hle k).trans (hk ▸ Work1.prim_le qp)
    have qM : q ≤ 2*M := by unfold q; omega
    rw [hk,pow_add]
    nlinarith only [h,qM]
  have h : (cutoff29 : ℝ)*2^q.primeFactors.card ≤ 256*(M : ℝ) := by exact_mod_cast bound
  change (2^q.primeFactors.card : ℝ) < _
  norm_num [cutoff29] at h
  linarith [show (0:ℝ) < M by exact_mod_cast (show 0 < M by omega)]

end Spectrum.Work29.Dense
