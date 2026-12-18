import Postbasis.Policy

namespace B005H
open Postbasis.Policy

theorem auth_amount_le (s : State) (a : Action) (f : Facts)
    (h : checkAuthorized s a f = 0) (hop : a.op = 1) : a.amount ≤ s.balance := by
  by_cases hle : a.amount ≤ s.balance
  · exact hle
  · exfalso
    have hgt : s.balance < a.amount := by
      rw [UInt64.lt_iff_toNat_lt]; rw [UInt64.le_iff_toNat_le] at hle; omega
    unfold checkAuthorized at h
    cases hd : f.domain <;> cases hsg : f.signature <;> cases hfl : f.fields <;>
      cases hde : f.destination <;>
      by_cases hv : a.version = s.version <;> by_cases hn : a.nonce = s.nonce <;>
      by_cases he : (a.expires < a.slot ∨ expiryLimit a.slot < a.expires) <;>
      by_cases hpe : s.pending = 1 <;>
      simp [hd, hsg, hv, hn, he, hop, hgt, hfl, hde, hpe] at h

theorem check_auth (s : State) (a : Action) (f : Facts)
    (h : check s a f = 0) (h6 : ¬a.op = 6) : checkAuthorized s a f = 0 := by
  unfold check at h
  have h6' : (a.op == 6) = false := by simp [h6]
  simp only [h6'] at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · simp only [Bool.false_eq_true, ite_false] at h
        exact h

theorem step_bal (t : State) (a : Action) (f : Facts) :
    (step t a f).state.balance.toNat
      + (if (step t a f).code = 0 ∧ a.op = 1 then a.amount.toNat else 0) = t.balance.toNat := by
  unfold step
  by_cases hc : check t a f = 0
  · simp only [hc, beq_self_eq_true, ite_true]
    by_cases hop : a.op = 1
    · have hle := auth_amount_le t a f (check_auth t a f hc (by simp [hop])) hop
      simp [commit, hop, UInt64.toNat_sub_of_le _ _ hle]
      rw [UInt64.le_iff_toNat_le] at hle
      omega
    · simp [commit, hop]
  · have : (check t a f == 0) = false := by simp [hc]
    simp [this, hc]

theorem fold_bal (tr : List (Action × Facts)) : ∀ (s : State) (n : Nat),
    let r := tr.foldl (fun (acc : State × Nat) af =>
      let res := step acc.1 af.1 af.2
      (res.state, acc.2 + (if res.code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0))) (s, n)
    r.1.balance.toNat + r.2 = s.balance.toNat + n := by
  induction tr with
  | nil => intro s n; simp
  | cons x xs ih =>
    intro s n
    simp only [List.foldl_cons]
    have := ih (step s x.1 x.2).state
      (n + (if (step s x.1 x.2).code = 0 ∧ x.1.op = 1 then x.1.amount.toNat else 0))
    simp only at this ⊢
    rw [this]
    have := step_bal s x.1 x.2
    omega

theorem pause (t : State) (a : Action) (f : Facts) (hp : t.pending = 1)
    (h : (step t a f).code = 0) : a.op = 4 ∨ a.op = 6 := by
  by_cases h6 : a.op = 6
  · exact Or.inr h6
  · left
    by_cases h4 : a.op = 4
    · exact h4
    · exfalso
      unfold step at h
      by_cases hc : check t a f = 0
      · have hc := check_auth t a f hc h6
        unfold checkAuthorized at hc
        cases hd : f.domain <;> cases hsg : f.signature <;>
          by_cases hv : a.version = t.version <;> by_cases hn : a.nonce = t.nonce <;>
          by_cases he : (a.expires < a.slot ∨ expiryLimit a.slot < a.expires) <;>
          simp [hd, hsg, hv, hn, he, hp, h4] at hc
      · have : (check t a f == 0) = false := by simp [hc]
        simp [this] at h
        exact hc h

end B005H

theorem Postbasis.Policy.withdrawals_paused_and_balance_accounted (s : State)
    (tr : List (Action × Facts)) :
    let r := tr.foldl (fun (acc : State × Nat) af =>
      let res := step acc.1 af.1 af.2
      (res.state, acc.2 + (if res.code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0))) (s, 0)
    r.1.balance.toNat + r.2 = s.balance.toNat ∧
      ∀ (t : State) (a : Action) (f : Facts), t.pending = 1 → (step t a f).code = 0 →
        a.op = 4 ∨ a.op = 6 := by
  intro r
  exact ⟨B005H.fold_bal tr s 0, fun t a f hp h => B005H.pause t a f hp h⟩
