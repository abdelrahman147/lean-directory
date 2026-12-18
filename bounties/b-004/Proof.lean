import LeanMultisig.Model.StateMachine

namespace B004H

open LeanMultisig.Model

theorem step (s s1 : SpendingLimit) (amt now : Nat)
    (h : spendingLimitUse s amt now = .ok s1) :
    s.lastReset ≤ s1.lastReset ∧
      (s1.lastReset = s.lastReset → amt + s1.remainingAmount = s.remainingAmount) := by
  unfold spendingLimitUse at h
  by_cases hc : (s.periodSeconds > 0 && now > s.lastReset
      && now - s.lastReset > s.periodSeconds) = true
  · simp only [hc, ite_true] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hp, hn⟩, hd⟩ := hc
    split at h
    · cases h
    · cases h
      have hq : 1 ≤ (now - s.lastReset) / s.periodSeconds :=
        (Nat.le_div_iff_mul_le hp).mpr (by omega)
      have hm : s.periodSeconds ≤ (now - s.lastReset) / s.periodSeconds * s.periodSeconds := by
        have := Nat.mul_le_mul_right s.periodSeconds hq
        omega
      refine ⟨Nat.le_add_right _ _, ?_⟩
      intro he
      simp at he
      omega
  · simp only [hc] at h
    simp only [Bool.false_eq_true, ite_false] at h
    split at h
    · cases h
    · cases h
      refine ⟨by simp, ?_⟩
      intro _
      simp
      omega

theorem fold_mono (uses : List (Nat × Nat)) :
    ∀ (s s' : SpendingLimit),
      uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) s = .ok s' →
      s.lastReset ≤ s'.lastReset := by
  induction uses with
  | nil =>
    intro s s' h
    simp [List.foldlM_nil] at h
    cases h
    exact Nat.le_refl _
  | cons u rest ih =>
    intro s s' h
    rw [List.foldlM_cons] at h
    cases hs : spendingLimitUse s u.1 u.2 with
    | error e =>
      rw [hs] at h
      cases h
    | ok s1 =>
      rw [hs] at h
      have h2 := ih s1 s' h
      have h1 := (step s s1 u.1 u.2 hs).1
      omega

end B004H

theorem LeanMultisig.Model.spendingLimitUse_total_within_period (sl sl' : SpendingLimit)
    (uses : List (Nat × Nat))
    (h : uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl')
    (hsame : sl'.lastReset = sl.lastReset) :
    (uses.map Prod.fst).sum ≤ sl.remainingAmount := by
  induction uses generalizing sl with
  | nil => exact Nat.zero_le _
  | cons u rest ih =>
    rw [List.foldlM_cons] at h
    cases hs : spendingLimitUse sl u.1 u.2 with
    | error e =>
      rw [hs] at h
      cases h
    | ok s1 =>
      rw [hs] at h
      have h2 := B004H.fold_mono rest s1 sl' h
      have h1 := B004H.step sl s1 u.1 u.2 hs
      have he : s1.lastReset = sl.lastReset := by omega
      have h3 := ih s1 h (by omega)
      have h4 := h1.2 he
      simp only [List.map_cons, List.sum_cons]
      omega
