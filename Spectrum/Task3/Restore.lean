module

public import Spectrum.Task3.Units
public import Density

@[expose] public section

namespace Spectrum.Work3
open Reduction Finset

variable {M a e k l F p : ℕ} {V : Speeds} {K : ℕ → ℕ}

theorem Rows.edit_count (rows : Rows M V K) (S : Finset ℕ)
    (edits : ∀ e ∈ S, e < M ∧ 2 ≤ K e) : 32*S.card ≤ M+1 := by
  apply le_trans _ rows.input.valid.2.2
  apply Nat.mul_le_mul_left
  apply card_le_card_of_injOn (fun e => K e * (M-e))
  · intro e he
    obtain ⟨hem,hk⟩ := edits _ he
    refine mem_filter.mpr ⟨rows.mem _ hem, ?_⟩
    have hh := rows.short hem
    dsimp only
    rw [Nat.mul_sub]
    have := Nat.mul_le_mul_right M hk
    omega
  · intro a ha e he eq
    exact rows.distinct (edits _ ha).1 (edits _ he).1 eq

def Earlier (M a : ℕ) (K : ℕ → ℕ) : Prop :=
  ∀ e, 0 < e → e < a → 2 ≤ K e → 2*K e*(e+1) ≤ M

theorem Rows.safe_small (rows : Rows M V K) (ha : 0 < a) (ham : a < M) (hk : 2 ≤ K a)
    (earlier : Earlier M a K) (u : TestUnit M a (K a) F)
    (s : (63 ≤ M → Unblocked M a F 1) ∨ (2 ≤ K 0 ∧ (95 ≤ M → Unblocked M a F 2))) :
    Safe M a F K := by
  intro e he hem hl
  by_cases same : e = a
  · subst e; exact safe_target u
  have b := rows.bound _ he hem hl
  have old := fun lt => earlier e he lt hl
  rcases s with s | ⟨top,s⟩
  · have count := rows.edit_count {e,a} (by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact ⟨by omega,by omega⟩)
    rw [card_pair same] at count
    exact s (by omega) e _ he hem same b old
  · have count := rows.edit_count {0,e,a} (by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact ⟨by omega,by omega⟩)
    rw [card_insert_of_notMem (by simp [he.ne,ha.ne]),card_pair same] at count
    exact s (by omega) e _ (rows.no_adjacent top he hem hl) hem same b old

theorem offender_bounds (ha : 0 < a) (hk : 2 ≤ k) (bad : M < 2*k*(a+1)) :
    M < 4*(k*a) ∧ 2*a ≤ k*a := by
  have := Nat.le_mul_of_pos_right k ha
  rw [mul_add,mul_one,mul_assoc] at bad
  exact ⟨by omega,Nat.mul_le_mul_right a hk⟩

private theorem small_offender (supply : SmallPrimeGoal) (rows : Rows M V K)
    (ha : 0 < a) (ham : a < M) (hk : 2 ≤ K a) (bad : M < 2*K a*(a+1))
    (earlier : Earlier M a K) (small : M < 500) : False := by
  let j := max 2 (M / (2*(a+1)) + 1)
  have hj : 2 ≤ j := le_max_left _ _
  have jk : j ≤ K a := by
    apply max_le hk
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*(a+1))).mpr
    nlinarith only [bad]
  have b := rows.bound a ha ham hk
  have bj : PreliminaryBound M a j := by
    by_cases two : j = 2
    · exact Or.inl ⟨two,(preliminary_bounds b).2.1⟩
    right
    rcases b with ⟨eq,_⟩ | ⟨_,lt⟩
    · omega
    exact ⟨by omega,lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ jk)) lt⟩
  have lift {F : ℕ} (u : TestUnit M a j F) : TestUnit M a (K a) F :=
    ⟨u.1,u.2.1,u.2.2.1.trans_le (Nat.mul_le_mul_right _ jk),u.2.2.2⟩
  obtain ⟨⟨p,hp,up,sp⟩,pair⟩ := supply M a rows.input.size small ha ham bj
  have pos := rows.pos 0 (by omega)
  by_cases top : 2 ≤ K 0
  · have count := rows.edit_count {0,a} (by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact ⟨by omega,by omega⟩)
    rw [card_pair ha.ne] at count
    obtain ⟨q,F,hq,uq,uf,lt,cp,s⟩ := pair (by omega)
    exact rows.two_units ha ham hk hq (lift uq) (lift uf) lt cp
      (rows.safe_small ha ham hk earlier (lift uq) (.inr ⟨top,fun h => (s h).1⟩))
      (rows.safe_small ha ham hk earlier (lift uf) (.inr ⟨top,fun h => (s h).2⟩))
  have d := rows.prime_dvd ha ham hk hp (lift up)
    (rows.safe_small ha ham hk earlier (lift up) (.inl sp))
  exact top (hp.two_le.trans (Nat.le_of_dvd pos d))

/-- Earlier rows have already been restored. A later double would force
the wrap quotient to equal one, which puts F beyond the trial interval. -/
theorem safe_interval (rows : Rows M V K) (ha : 0 < a) (ham : a < M) (hk : 2 ≤ K a)
    (earlier : Earlier M a K) (hp : F.Prime) (u : TestUnit M a (K a) F)
    (cap : 100*F ≤ max (100*a) (6*M) + 6*M) : Safe M a F K := by
  have bound := (preliminary_bounds (rows.bound _ ha ham hk)).2.1
  intro e he hem hl
  by_cases eq : e = a
  · subst e; exact safe_target u
  refine ⟨safe_prime_integral hp ha u.1 he (by omega) eq,fun cong => ?_⟩
  by_cases old : e < a
  · have := earlier e he old hl
    rw [mul_add,mul_one,mul_assoc] at this
    omega
  rcases rows.bound _ he hem hl with ⟨two,small⟩ | ⟨large,small⟩
  · rw [two] at cong ⊢
    by_contra! hit
    obtain ⟨j,hj⟩ := (Nat.modEq_iff_exists_eq_add (by omega : 2*e ≤ M-a+2*a)).mp cong.symm
    rw [mul_comm F] at hj
    have := (LowSpectrum.double_quotient (M := M) (j := j) u.1.le (.inl hit)
      (by omega) (by omega)).2
    omega
  rw [mul_assoc] at small
  have := Nat.mul_le_mul_right e large
  omega

theorem interval_square (hm : 500 ≤ M) (low : 6*M < 100*p) : M < p*p := by
  nlinarith [show 30 < p by omega]

private theorem interval_offender (rows : Rows M V K) (ha : 0 < a) (ham : a < M)
    (hk : 2 ≤ K a) (bad : M < 2*K a*(a+1)) (earlier : Earlier M a K)
    (hm : 500 ≤ M) (supply : ThreePrimes M a) : False := by
  obtain ⟨p,q,r,hp,hq,hr,lo,pq,qr,hi⟩ := supply
  apply rows.three_primes ha ham hk hp hq hr pq qr (interval_square hm (by omega))
  intro F hf fp fr cp
  have ab := (preliminary_bounds (rows.bound _ ha ham hk)).2.1
  obtain ⟨b1,b2⟩ := offender_bounds ha hk bad
  have u : TestUnit M a (K a) F := ⟨by omega,by omega,by omega,cp⟩
  exact ⟨u,safe_interval rows ha ham hk earlier hf u (by omega)⟩

theorem restore : PrimeGoal → RestoreGoal := by
  intro supply M V h sm partners
  obtain ⟨K,rows,_⟩ := choose_rows h (fun _ _ => True) (by
    intro a ha
    obtain ⟨k,hk,_,mem,b,_⟩ := partners a ha
    exact ⟨k,hk,mem,b,trivial⟩)
  apply rows.paired
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro ha ham hk
    by_contra! bad
    have earlier : Earlier M a K := fun e he ea hl => ih e ea he (ea.trans ham) hl
    rcases lt_or_ge M 500 with small | large
    · exact small_offender supply.1 rows ha ham hk bad earlier small
    exact interval_offender rows ha ham hk bad earlier large
      (supply.2 M a large sm (preliminary_bounds (rows.bound _ ha ham hk)).2.1)

end Spectrum.Work3
