import Dogma.LaterRefusalTests
import Dogma.ConditionScopeTests
set_option autoImplicit false
namespace Dogma.Bilateral.History.Papers.Later.Series.TrialCases
open Receipt Trial Checks Later.Tests

theorem reasons :
    result .ongoing .after lost (deny 2 .explain) f=some (40,true,true,true) ∧
    result .atReceipt .after lost (deny 2 .explain) f=some (40,true,true,true) ∧
    result .ongoing .after lost (deny 2 .explain) ifAsked=some (40,true,true,false) ∧
    result .atReceipt .after lost (deny 2 .explain) ifAsked=some (40,false,false,false) ∧
    result .ongoing .after lost (deny 4 .explain) ifAsked=some (40,true,true,true) ∧
    result .ongoing .after {lost with answer:=some (receipt 40 5)} (deny 2 .issue) f=
      some (40,true,true,false) ∧
    result .ongoing .after {lost with answer:=some (receipt 40 5)} (deny 2 .explain) f=
      some (40,true,true,true) ∧
    result .ongoing .after {lost with answer:=some {receipt 40 5 with lossMark:=true}}
        (deny 2 .explain) f=some (40,false,false,false) := by
  repeat' first | apply And.intro | rfl

end Dogma.Bilateral.History.Papers.Later.Series.TrialCases

namespace Dogma.Conditions.Scope
open Unilateral

theorem will (b l k t) (h : endLease b l k t=true) :
    l.notice.what.fromParty=b.clause.q.c.first.id ∧
    l.notice.what.toParty=b.clause.q.c.second.id ∧
    l.notice.what.fromParty≠l.notice.what.toParty ∧
    (l.notice.what.fromParty,b.clause) ∈ b.signed ∧
    (l.notice.what.toParty,b.clause) ∈ b.signed := by
  obtain ⟨_,_,⟨s,_,_,different,_,_,sent_,_⟩,_⟩ := (finished ..).mp h
  rw [sent_]
  exact ⟨rfl,rfl,different,s.2.1,s.2.2⟩

open Trials in
theorem individual :
    endLease approved endNow 8 ⟨7,0⟩=true ∧
    assumption approved endNow 8 ⟨7,0⟩ question=true ∧
    endLease approved {endNow with notice:={sent with what:=⟨20,10,.leave⟩}} 8 ⟨7,0⟩=false := by
  repeat' first | apply And.intro | rfl
end Dogma.Conditions.Scope
