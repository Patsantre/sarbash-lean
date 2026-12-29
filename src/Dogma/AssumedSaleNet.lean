import Dogma.AssumedSaleCap


set_option autoImplicit false
namespace Dogma.Assumption.Defence.Price.Net
open Obligations.ReciprocalPerformance
open Obligations.Surety (saleDispute)
abbrev Sale := Exchange Person Nat
abbrev Due := Obligations.Surety.Debt Key Person
abbrev Hearing := Obligations.Surety.Hearing Key Person

def net (s : Sale) (j : Journal) (day : Nat) :=
  s.value .provider (supplied s j .provider day) - supplied s j .customer day

def limit (s : Sale) (t : Terms) (j : Journal) (day : Nat) (b : Bool) (overdue : Nat) :
    Except Issue Nat := do
  if b then
    let p ← protection s t j .customer .suspend none day (some overdue)
    pure p.qty
  else pure 0

theorem once (d stopped rest : Nat) :
    d-max stopped (d-rest)=min (d-stopped) rest := by omega

theorem quotation (s : Sale) (k : Key) (t : Terms) (j : Journal) (day : Nat)
    (b : Bool) (d : Due) (a : Hearing)
    (h : saleDispute s k t j day b=.ok (d,a))
    (ordinary : t.courtWithoutOwnPerformance .provider=false) :
    ∃ m,limit s t j day b d.overduePrincipal=.ok m ∧
        d.overduePrincipal-a.suspendedPrice=min (d.overduePrincipal-m) (net s j day) := by
  unfold saleDispute at h
  generalize ((t.deadline .customer).period s j .customer t.calendar day).mapError
      Issue.deadlineCondition=z at h
  cases z with
  | error e => cases h
  | ok w =>
    let overdue := match w with
      | .determined a => if a.last < day then remaining s j .customer day else 0
      | _ => 0
    have e : (do
       let m ← limit s t j day b overdue
       if t.relation != .exchange then throw Issue.creditorDelayRules
       pure ((⟨k,s.customer,s.provider,overdue,{},{}⟩ : Due),
         ({secured:=k,suspendedPrice:=max m (if t.courtWithoutOwnPerformance .provider then 0
            else overdue - net s j day)} : Hearing)))=Except.ok (d,a) := by
              cases b
              · exact h
              cases v : protection s t j .customer .suspend none day (some overdue) <;>
                cases w <;> dsimp only [overdue] at v <;>
                simp only [limit,bind,Except.bind,pure,Except.pure,overdue,net,if_true,v] at h ⊢ <;> exact h
    cases p : limit s t j day b overdue with
    | error f => simp [p,bind,Except.bind] at e
    | ok m =>
      simp only [p,bind,Except.bind,ordinary,Bool.false_eq_true,if_false,pure,Except.pure] at e
      split at e
      · cases e
      cases e
      exact ⟨m,p,once ..⟩

theorem reduced (s : Sale) (k : Key) (t : Terms) (j : Journal) (day : Nat) (b : Bool) (d : Due) (a : Hearing) (h : saleDispute s k t j day b=.ok (d,a))
    (ordinary : t.courtWithoutOwnPerformance .provider=false) :
    d.overduePrincipal-a.suspendedPrice≤net s j day ∧
    (b=false → d.overduePrincipal-a.suspendedPrice=min d.overduePrincipal (net s j day)) := by
  obtain ⟨m,p,q⟩ := quotation _ _ _ _ _ _ _ _ h ordinary
  rw [q]
  refine ⟨Nat.min_le_right ..,?_⟩
  rintro rfl
  change Except.ok 0 = (_ : Except Issue Nat) at p
  cases p
  rfl
end Dogma.Assumption.Defence.Price.Net
