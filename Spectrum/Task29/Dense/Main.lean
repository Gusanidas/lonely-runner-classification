module

public import Spectrum.Task29.Dense.WideRows

@[expose] public section

namespace Spectrum.Work29.Dense
open Reduction Finset Work3

variable {M a u i : ℕ} {V H : Finset ℕ} {K : ℕ → ℕ} {E : ℝ}

theorem RegularRows.wide_small (r : RegularRows M V H K E)
    (ha : a ∈ group H K 2) (maximal : a = largest H K 2)
    (small : (a : ℝ) < M/5) (um : u ≤ 33) (reach : (u-1)*a < M)
    (num : H.card+i+1 = (insertions M V).card) :
    (19/100)*(a : ℝ) ≤ 15*((group H K u).card+(i : ℝ)+1+E/2) := by
  classical
  obtain ⟨hm,hk⟩ := mem_filter.mp ha
  obtain ⟨ap,am,_⟩ := r.hole _ hm
  let S := trials M a a
  have sub : S ⊆ Reduction.units M a := fun _ h => (trial_mem h).1
  have ar : (0 : ℝ) < a := by exact_mod_cast ap
  have qeq : (↑(M-a) : ℝ) = M-a := Nat.cast_sub am.le
  have ends (F : ℕ) (hf : F ∈ S) : (a : ℝ) ≤ F ∧ (F : ℝ) < a*(1+1) := by
    obtain ⟨mem,lt,_⟩ := trial_mem hf
    exact ⟨by exact_mod_cast (mem_Ico.mp (mem_filter.mp mem).1).1,by linarith⟩
  have span (F : ℕ) (hf : F ∈ S) : 2*(F-a) < M-a ∧ F < M-a := by
    obtain ⟨lo,hi⟩ := ends F hf
    have hAF : a ≤ F := by exact_mod_cast lo
    constructor
    · have c : 2*(↑(F-a) : ℝ) < ↑(M-a) := by
        rw [Nat.cast_sub hAF,qeq]
        linarith
      exact_mod_cast c
    · have c : (F : ℝ) < ↑(M-a) := by rw [qeq]; linarith
      exact_mod_cast c
  have cover := r.wide_restricted ha maximal reach S sub span
    (fun _ h l ll lu => (trial_mem h).2.2 l ll (by omega))
    (fun F h _ => by
      have c : 100*(F : ℝ) < 40*M := by linarith [(ends F h).2]
      exact_mod_cast c) num
  have weighted := lower_weight (S := S) (k := K a) (b := 1) (d := 1/13)
    (E := E) (c := 19/100) ap hk (Or.inl rfl) (by norm_num) r.nonneg ends ?_
    ⟨fun _ => rfl,by norm_num⟩
  · have bound : ((↑(M-a) : ℝ)/M) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast (show 0 < M by omega))]
      exact_mod_cast Nat.sub_le M a
    have c := mul_le_mul_of_nonneg_right bound
      (show 0 ≤ (8/7 : ℝ)*((group H K u).card+(i : ℝ)+1) by positivity)
    linarith only [weighted.trans cover,c,r.nonneg,
      Nat.cast_nonneg (α := ℝ) (group H K u).card,Nat.cast_nonneg (α := ℝ) i]
  · intro j hj
    let s := (a : ℝ)*((j : ℝ)+1)/128
    have jR : (j : ℝ)+1 ≤ 128 := by exact_mod_cast (show j+1 ≤ 128 by omega)
    have sa : s ≤ a := (div_le_iff₀ (by norm_num : (0:ℝ) < 128)).mpr
      (mul_le_mul_of_nonneg_left jR ar.le)
    have nonneg : 0 ≤ s := by unfold s; positivity
    have nested : S.filter (fun (F : ℕ) => (F : ℝ) < a*(1+1*((j : ℝ)+1)/128)) =
        trials M a s := by
      ext F
      simp only [S,trials,mem_filter]
      have eq : a*(1+1*((j : ℝ)+1)/128) = a+s := by unfold s; ring
      rw [eq]
      constructor
      · rintro ⟨⟨mem,_,cp⟩,lt⟩
        exact ⟨mem,lt,cp⟩
      · rintro ⟨mem,lt,cp⟩
        exact ⟨⟨mem,by linarith,cp⟩,lt⟩
    rw [nested]
    have est := r.units _ hm s nonneg (by rw [qeq]; linarith)
    convert est using 1
    unfold s
    ring

theorem RegularRows.wide_double (r : RegularRows M V H K E)
    (ha : a ∈ group H K 2) (maximal : a = largest H K 2)
    (big : cutoff29 ≤ M) (reg : Regular29 (M-a))
    {b c : ℝ} (bp : b = 1 ∨ b = 1/4)
    (constant : (b = 1 → c = 19/100) ∧ (b = 1/4 → c = 19/200))
    (width : 2*(a : ℝ)*b ≤ ↑(M-a : ℕ)) (endpt : (a : ℝ)*(1+b) ≤ ↑(M-a : ℕ))
    (num : H.card+i+1 = (insertions M V).card) :
    c*(a : ℝ) ≤ (139/25)*((8/7)*(1-(a : ℝ)/M)*((group H K 3).card+(i : ℝ)+1+E/2)
      +53*(M : ℝ)/(2*10^6)) := by
  classical
  obtain ⟨hm,hk⟩ := mem_filter.mp ha
  obtain ⟨ap,am,_⟩ := r.hole _ hm
  have ab := (preliminary_bounds (r.bound _ hm)).2.1
  have qeq : (↑(M-a) : ℝ) = M-a := Nat.cast_sub am.le
  have ar : (0 : ℝ) < a := by exact_mod_cast ap
  have mr : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have qpos : (0 : ℝ) < ↑(M-a : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt am
  have bp0 : 0 ≤ b := by rcases bp with rfl | rfl <;> norm_num
  let S := doubledTrials M a (a*b)
  have ends (F : ℕ) (hf : F ∈ S) : (a : ℝ) ≤ F ∧ (F : ℝ) < a*(1+b) := by
    obtain ⟨mem,_,lt⟩ := mem_filter.mp hf
    constructor
    · exact_mod_cast (mem_Ico.mp mem).1
    · linarith
  have sub : S ⊆ Reduction.units M a := by
    intro F hF
    obtain ⟨mem,cp,_⟩ := mem_filter.mp hF
    exact mem_filter.mpr ⟨mem,cp.coprime_mul_left_right⟩
  have span (F : ℕ) (hf : F ∈ S) : 2*(F-a) < M-a ∧ F < M-a := by
    obtain ⟨lo,hi⟩ := ends F hf
    have hAF : a ≤ F := by exact_mod_cast lo
    constructor
    · have c : 2*(↑(F-a) : ℝ) < ↑(M-a) := by
        rw [Nat.cast_sub hAF]
        linarith
      exact_mod_cast c
    · exact_mod_cast hi.trans_le endpt
  have cover := r.wide_restricted (u := 3) ha maximal (by omega) S sub span
    (fun F h l l2 l3 => by
      have eq : l = 2 := by omega
      subst l
      exact (mem_filter.mp h).2.1.coprime_mul_right_right)
    (by omega) num
  have weighted := lower_weight (S := S) (k := K a) (b := b) (d := 25/139)
    (E := 53*(M : ℝ)/10^6) ap hk bp (by norm_num) (by positivity) ends ?_ constant
  · have fraction : (↑(M-a : ℕ) : ℝ)/M = 1-(a : ℝ)/M := by
      rw [qeq, sub_div, div_self mr.ne']
    rw [fraction] at cover
    have e0 := r.nonneg
    have extra := mul_nonneg (show 0 ≤ (8/7 : ℝ)*(1-(a : ℝ)/M) by rw [← fraction]; positivity)
      (show 0 ≤ E/2 by positivity)
    linarith only [weighted.trans cover,extra]
  · intro j hj
    let s := (a : ℝ)*b*((j : ℝ)+1)/128
    have jR : (j : ℝ)+1 ≤ 128 := by exact_mod_cast (show j+1 ≤ 128 by omega)
    have sa : s ≤ a*b := (div_le_iff₀ (by norm_num : (0:ℝ) < 128)).mpr
      (mul_le_mul_of_nonneg_left jR (by positivity))
    have nonneg : 0 ≤ s := by unfold s; positivity
    have nested : S.filter (fun (F : ℕ) => (F : ℝ) < a*(1+b*((j : ℝ)+1)/128)) =
        doubledTrials M a s := by
      ext F
      simp only [S,doubledTrials,mem_filter]
      have eq : (a : ℝ)*(1+b*((j : ℝ)+1)/128) = a+s := by unfold s; ring
      rw [eq]
      constructor
      · rintro ⟨⟨mem,cop,_⟩,lt⟩
        exact ⟨mem,cop,lt⟩
      · rintro ⟨mem,cop,lt⟩
        exact ⟨⟨mem,cop,by linarith⟩,lt⟩
    rw [nested]
    have est := doubled_count am nonneg (by linarith : s ≤ (↑(M-a) : ℝ))
    have power := doubled_error big am
    have rat : (25/139 : ℝ) ≤ 1/ratioA (2*(M-a)) := by
      convert one_div_le_one_div_of_le (ratioA_pos (by omega : 0 < 2*(M-a))) reg.1 using 1
      norm_num
    have srat := mul_le_mul_of_nonneg_right rat nonneg
    rw [one_div_mul_eq_div] at srat
    change (25/139 : ℝ)*s - 53*M/10^6 ≤ _
    linarith only [est,power,srat]

theorem result : LocalGoal29 → ExceptionalGoal29 → UnitsGoal29 → DenseGoal29 := by
  intro localPartners exceptional units M V input big
  obtain ⟨H,K,i,r,regular,num,small⟩ := choose_regular localPartners exceptional units input big
  let E := unitError29 M
  let β : ℝ := (i : ℝ)+1+E/2
  let T : ℕ → ℝ := fun t => (group H K t).card
  let A : ℕ → ℝ := fun t => largest H K t
  have mp : 0 < M := by have := input.size; omega
  have mpR : (0 : ℝ) < M := by exact_mod_cast mp
  have en : 0 ≤ E := r.nonneg
  have bn : 0 ≤ β := by unfold β; positivity
  refine ⟨β,T,A,⟨bn,small,r.counts num,fun t _ => by dsimp [T,A]; exact_mod_cast r.class_size t,
    by dsimp [A]; exact_mod_cast r.double_size mp,
    fun t ht => by dsimp [A]; exact_mod_cast r.higher_size mp t ht,
    ?_,?_,?_,?_⟩⟩
  · intro t u ht hu h149 reach
    have lo := r.narrow_step num ht hu h149 reach
    simpa [β,T,add_assoc] using lo
  · intro sm u ulo umax reach
    rcases largest_cases H K 2 with zero | h
    · change (19/100 : ℝ)*(↑(largest H K 2) : ℝ) ≤ _
      rw [zero,Nat.cast_zero,mul_zero]
      exact mul_nonneg (by norm_num) (add_nonneg (Nat.cast_nonneg _) bn)
    have reach' : (u-1)*largest H K 2 < M := by
      have h : (↑(u-1) : ℝ)*largest H K 2 < M := by
        rwa [Nat.cast_sub (by omega : 1 ≤ u),Nat.cast_one]
      exact_mod_cast h
    have bd := r.wide_small h rfl sm umax reach' num
    simpa [β,T,A,add_assoc] using bd
  · intro lo hi
    let a := largest H K 2
    have am : a < M := by have := r.double_size mp; omega
    have sub : (↑(M-a) : ℝ) = M-a := Nat.cast_sub am.le
    have ha : a ∈ group H K 2 := by
      rcases largest_cases H K 2 with empty | mem
      · change (M : ℝ)/5 ≤ (a : ℝ) at lo
        have ae : a = 0 := empty
        rw [ae,Nat.cast_zero] at lo
        linarith
      · exact mem
    have bound := r.wide_double ha rfl big (regular _ (mem_filter.mp ha).1) (b := 1)
      (c := 19/100) (Or.inl rfl) ⟨fun _ => rfl,by norm_num⟩
      (by rw [sub]; change (a : ℝ) ≤ M/3 at hi; linarith)
      (by rw [sub]; change (a : ℝ) ≤ M/3 at hi; linarith) num
    simpa [β,T,A,a,add_assoc] using bound
  · intro lo
    let a := largest H K 2
    have db : (100 : ℝ)*a < 44*M := by exact_mod_cast r.double_size mp
    have am : a < M := by have := r.double_size mp; omega
    have sub : (↑(M-a) : ℝ) = M-a := Nat.cast_sub am.le
    have ha : a ∈ group H K 2 := by
      rcases largest_cases H K 2 with empty | mem
      · change (M : ℝ)/3 < (a : ℝ) at lo
        have ae : a = 0 := empty
        rw [ae,Nat.cast_zero] at lo
        linarith
      · exact mem
    have bound := r.wide_double ha rfl big (regular _ (mem_filter.mp ha).1) (b := 1/4)
      (c := 19/200) (Or.inr rfl) ⟨by norm_num,fun _ => rfl⟩
      (by rw [sub]; linarith)
      (by rw [sub]; linarith) num
    simpa [β,T,A,a,add_assoc] using bound

end Spectrum.Work29.Dense
