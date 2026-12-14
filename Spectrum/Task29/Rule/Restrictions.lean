module

public import Spectrum.Task29.Contracts
public import Spectrum.Task4.Restrictions

@[expose] public section

namespace Spectrum.Work29.Rule
open Reduction Finset Work4

variable {M a e F : ℕ} {V : Speeds} {K : ℕ → ℕ}
variable {p : ℕ}

theorem two_row_size (valid : Valid29 M V) (pair : Paired M V K) (ch : 2 ≤ K 1)
    (r : Row M K a) (s : Row M K e) (ne : a ≠ e) : 86 ≤ M := by
  have mem (i : ℕ) (im : i < M) (ki : 2 ≤ K (i+1)) : M-i ∈ holes (M+1) V := by
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
    have ret := pair.retained (i+1) (by omega) (by omega)
    rw [show M+1-(i+1) = M-i by omega] at ret
    exact mt ret.mp (by omega)
  obtain ⟨ha,am,hk⟩ := r
  obtain ⟨he,em,hl⟩ := s
  have count : 2 < (holes (M+1) V).card := two_lt_card.mpr
    ⟨_,mem 0 (by omega) ch,_,mem a am hk,_,mem e em hl,by omega,by omega,by omega⟩
  rw [card_holes V valid.1 (by simpa using valid.2.1)] at count
  have := valid.2.2
  omega

/-- The two surviving primes are distinct, giving both linear factors
needed to absorb the rounding in the square estimate. -/
theorem square_bound (hm : 86 ≤ M) (pair : Paired M V K) (low : Low M V)
    (r : Row M K a) (ap : 2 ≤ a) : (K (a+1)*a)^2 + 4*(K (a+1)*a) < 4*M := by
  let u := K (a+1)*a
  let m := u/2
  change u^2 + 4*u < 4*M
  by_cases h : u ≤ 17
  · have u16 : u ≤ 16 := by
      by_contra! h16
      have eq : u = 17 := by omega
      have dvd : K (a+1) ∣ 17 := ⟨a, eq.symm⟩
      rcases (Nat.dvd_prime (by decide : Nat.Prime 17)).mp dvd with one | big
      · have := r.2.2
        omega
      · dsimp [u] at eq
        rw [big] at eq
        omega
    nlinarith [Nat.mul_le_mul u16 u16]
  obtain ⟨b,cover⟩ := prime_cover (by omega : 31 ≤ M) pair low
  have card := (abundant (by omega : 9 ≤ m)).1
  have cnt : 1 < ((band m).erase b).card := by
    by_cases hb : b ∈ band m
    · rw [card_erase_of_mem hb]; omega
    · rw [erase_eq_of_notMem hb]; omega
  obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp cnt
  have properties (x : ℕ) (hx : x ∈ (band m).erase b) :
      m < x ∧ x.Prime ∧ x ∣ M-a := by
    obtain ⟨nb,hx⟩ := mem_erase.mp hx
    obtain ⟨lo,hi,pp⟩ := mem_band.mp hx
    have := Nat.mul_le_mul_right a r.2.2
    exact ⟨lo,pp,cover a r x pp (by omega) (by omega) nb⟩
  obtain ⟨lp,pp,dp⟩ := properties _ hp
  obtain ⟨lq,pq,dq⟩ := properties _ hq
  have le := Nat.le_of_dvd (Nat.sub_pos_of_lt r.2.1)
    (((Nat.coprime_primes pp pq).mpr ne).mul_dvd_of_dvd_of_dvd dp dq)
  have cap : (m+1)*(m+2) ≤ M := by
    refine le_trans ?_ (le.trans (Nat.sub_le _ _))
    rcases lt_or_gt_of_ne ne with h | h
    · exact Nat.mul_le_mul lp (by omega)
    · rw [mul_comm p q]
      exact Nat.mul_le_mul lq (by omega)
  have : u ≤ 2*m+1 := by omega
  nlinarith

theorem cross_bound (hm : 31 ≤ M) (valid : Valid29 M V) (pair : Paired M V K)
    (low : Low M V) (ch : 2 ≤ K 1) (r : Row M K a) (s : Row M K e) :
    K (e+1)*a + K (a+1)*a ≤ M := by
  by_cases ne : a = e
  · subst e
    nlinarith [(row_bound pair r).1]
  have big := two_row_size valid pair ch r s ne
  have ep := adjacent_excluded hm pair low ch s
  let u := max (K (a+1)*a) (K (e+1)*e)
  have h : u^2+4*u < 4*M := by
    unfold u
    rcases max_choice (K (a+1)*a) (K (e+1)*e) with eq | eq <;> rw [eq]
    · exact Rule.square_bound big pair low r (adjacent_excluded hm pair low ch r)
    · exact Rule.square_bound big pair low s ep
  have ka : K (a+1)*a ≤ u := le_max_left _ _
  have ha := (Nat.mul_le_mul_right a r.2.2).trans ka
  have hl : K (e+1)*2 ≤ u := (Nat.mul_le_mul_left (K (e+1)) ep).trans (le_max_right (K (a+1)*a) _)
  nlinarith only [h,ka,Nat.mul_le_mul hl ha]
theorem changed_prime (hm : 31 ≤ M) (valid : Valid29 M V) (pair : Paired M V K)
    (low : Low M V) (ch : 2 ≤ K 1) (r : Row M K a) (prime : p.Prime)
    (pk : p ≤ K (a+1)) : p ∣ M-a := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    by_contra miss
    have ha := adjacent_excluded hm pair low ch r
    obtain ⟨i,lo,hi⟩ := LonelyRunner.power_in_window r.1 prime.one_lt
    have cap := hi.le.trans (Nat.mul_le_mul_right a pk)
    have prior (e : ℕ) (s : Row M K e) (ea : e < a) (le : p ≤ K (e+1)) :=
      ih e ea s le
    have dvd := power_top pair low r lo cap prime miss prior
    let F := p^i
    have fp : 0 < F := by omega
    let w := (F : ℝ)/((K 1 : ℝ)*M)
    have wp : 0 ≤ w := by unfold w; positivity
    have eq : (K 1 : ℝ)*M*w = F := by unfold w; field_simp
    have wa : (M : ℝ)*w ≤ a := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < (K 1 : ℝ))
      rw [← mul_assoc,eq]
      exact_mod_cast Nat.le_of_dvd (by positivity : 0 < K 1*a) dvd
    have room (e : ℕ) (s : e = 0 ∨ Row M K e) :
        (K (e+1)*(M-e) : ℕ) * w + F ≤ (M : ℝ) + (K (e+1) : ℝ)*e := by
      rcases s with rfl | s
      · simp only [zero_add,Nat.sub_zero,Nat.cast_mul,eq,Nat.cast_zero,mul_zero,add_zero]
        have b := (row_bound pair r).1
        exact_mod_cast (show F+F ≤ M by unfold F; nlinarith)
      have b : (K (e+1) : ℝ)*a + F ≤ M := by
        exact_mod_cast (show K (e+1)*a + F ≤ M by
          have := cross_bound hm valid pair low ch r s; omega)
      rw [Nat.cast_mul,Nat.cast_sub s.2.1.le]
      nlinarith only [b,mul_le_mul_of_nonneg_left wa (Nat.cast_nonneg (α := ℝ) (K (e+1))),
        show 0 ≤ (K (e+1) : ℝ)*e*w by positivity,show 0 ≤ (K (e+1) : ℝ)*e by positivity]
    obtain ⟨e,re,ea,ed,lt⟩ := endpoint_failure pair low r lo cap
      ((prime.coprime_iff_not_dvd.mpr miss).pow_left i) w wp wa (fun e h => Or.inl (room e h))
    rcases re with rfl | re
    · change |(K 1 : ℝ)*(0 : ℕ) - ↑(K 1*(M-0) : ℕ)*w| < F at lt
      simp [eq] at lt
    have ep := adjacent_excluded hm pair low ch re
    have ek := re.2.2
    have cost : F*K 1 + K (e+1)*F ≤ K (e+1)*e*K 1 := by
      rcases ea.eq_or_lt with rfl | ea
      · exact target_margin ha r.2.2 ch prime pk lo hi dvd
      have pe : p ∣ K (e+1) := by
        by_contra h
        have d := ((prime.coprime_iff_not_dvd.mpr h).pow_left i).dvd_of_dvd_mul_left ed
        have := Nat.le_of_dvd (Nat.sub_pos_of_lt ea) d
        omega
      have nd : ¬ p ∣ a-e := by
        intro d
        apply miss
        rw [show M-a = (M-e)-(a-e) by omega]
        exact Nat.dvd_sub (prior e re ea (Nat.le_of_dvd (by omega) pe)) d
      have fl := Nat.le_of_dvd (show 0 < K (e+1) by omega)
        (((prime.coprime_iff_not_dvd.mpr nd).pow_left i).dvd_of_dvd_mul_right ed)
      have fc := early_cap pair low r re ea ep lo fl prime dvd
      have aux := Nat.mul_le_mul_right (K 1) (Nat.mul_le_mul_left (K (e+1)) ep)
      unfold F
      nlinarith only [aux,Nat.mul_le_mul_right (K 1) fl,Nat.mul_le_mul_left (K (e+1)) fc]
    have cr : (F : ℝ)*K 1 + (K (e+1) : ℝ)*F ≤ (K (e+1) : ℝ)*e*K 1 := by exact_mod_cast cost
    apply (abs_lt.mp lt).2.not_ge
    rw [Nat.cast_mul,Nat.cast_sub re.2.1.le]
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (K 1 : ℝ))
    change (F : ℝ)*K 1 ≤ _
    nlinarith only [cr,congrArg (fun x : ℝ => (K (e+1) : ℝ)*x) eq,
      show 0 ≤ (K (e+1) : ℝ)*e*w*K 1 by positivity]

end Spectrum.Work29.Rule
