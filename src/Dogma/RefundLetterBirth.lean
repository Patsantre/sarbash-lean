import Dogma.RefundLetterRule



set_option autoImplicit false
namespace Dogma.Deposit.Returned.Registration.Direct.Crossing.Birth
open Mercy.Notice Ledger


namespace Former
def posted (j : Journal) (t : Moment) (m : Forgiveness.File) (k : Nat) :=
  if check j.f j.d j.xs t==some (.out .buyer) && plain j t && listed j t m k then
    issue .throughEnd .final (detail (file j m k)) t t
  else none

def balance (j : Journal) (t : Moment) (v : Early) (s : Service) : Option Sheet :=
  match s with
  | .unknown => none
  | .noLetter => calculate j t .noLetter
  | .notDelivered m k =>
    if m.delivery.isNone then
      (posted j t m k).bind (fun r => disposition j t v r.1 r.2)
    else none
  | .delivered m k =>
    if m.delivery.isSome then
      (posted j t m k).bind (fun r => disposition j t v r.1 r.2)
    else none

def ask (j : Journal) (t : Moment) (v : Early) (s : Service) := do
  let z ← balance j t v s
  if (strict j.f j.d j.xs t j.sale j.obstacle).any Balance.canDemand &&
      decide (0<z.stillDue) then some z.stillDue else none

end Former

def within (j : Journal) (t : Moment) (v : Early) : Service → Bool
  | .noLetter | .unknown => true
  | .notDelivered m _ => born j m
  | .delivered m _ => born j m && supportedEntry j t v m

theorem entry (j t m k) : posted j t m k =
    if born j m then Former.posted j t m k else none := by
  cases e : born j m <;> simp [posted,logged,e,Former.posted]

theorem record (j t v s) : balance j t v s =
    if within j t v s then Former.balance j t v s else none := by
  cases s with
  | unknown | noLetter => rfl
  | notDelivered m k =>
    cases p : born j m <;> cases q : m.delivery <;>
        simp [balance,within,p,entry,q,Former.balance]
  | delivered m k =>
    cases z : supportedEntry j t v m <;> cases p : born j m <;> cases q : m.delivery <;>
        simp [balance,within,p,entry,q,Former.balance,z]

theorem correction (j t v s) : ask j t v s =
    if within j t v s then Former.ask j t v s else none := by
  cases e : within j t v s <;> simp [ask,record,Former.ask,e]

theorem changed_iff (j t v s) : ask j t v s ≠ Former.ask j t v s ↔
    within j t v s = false ∧ ∃ n, Former.ask j t v s = some n := by
  rw [correction]
  cases within j t v s <;> cases Former.ask j t v s <;> simp

theorem early {j : Journal} {m : Forgiveness.File}
    (early : j.f.context.visit.claim.born.through m.message.time = false) (t v k) :
    ask j t v (.delivered m k) = none ∧ ask j t v (.notDelivered m k) = none ∧
    balance j t v (.delivered m k) = none ∧ balance j t v (.notDelivered m k) = none ∧
    ∀ taken block change a, a ∉ possible j.f j.d j.xs t m taken block change := by
  simp only [correction,record,within,born,early,possible_iff]
  simp

theorem older {j : Journal} {m : Forgiveness.File} {t taken block change a}
    (h : a ∈ possible j.f j.d j.xs t m taken block change) (v k) :
    ask j t v (.delivered m k) = Former.ask j t v (.delivered m k) ∧
    ask j t v (.notDelivered m k) = Former.ask j t v (.notDelivered m k) := by
  have u := ((possible_iff ..).mp h).2.1
  have ok : supportedEntry j t v m = true := by
    apply (supportedEntry_iff ..).mpr
    intro _ stamp good
    obtain ⟨_,_,p,g,_,r,b,q,l,_⟩ := (possible_iff ..).mp h
    rw [good] at r
    cases r
    have hb : b = true := q
    subst b
    simpa [aliveAtEntry,((discharge ..).mp good).2.1,Option.any] using l
  simp [correction,within,born,u,ok]

end Dogma.Deposit.Returned.Registration.Direct.Crossing.Birth
