import Dogma.RenewalDeadline
set_option autoImplicit false
set_option maxHeartbeats 3300000
namespace Dogma.Renewal.Security
open Rent

theorem bothStatements (v r p c x) (h : effectAt v r p c x=.linked) :
    p.fromDebtor.second=p.second ∧ p.fromCreditor.second=p.second := by
  have w := ((follows ..).mp h).1.2.2.2.1
  have u := contents _ _ _ w
  exact ⟨u.2.1,u.2.2.2.1⟩

theorem exactWork (r p c x a)
    (h : effectAt .signatories r p c x=.linked)
    (o : x.otherRule=.ordinary) (other : p.first.b.debtor≠x.item.relation.provider)
    (one : x.consents=[a]) :
    a.replacement=p.second ∧ a.effective=p.effective ∧
    a.method=x.item.relation.method ∧ a.limit=x.item.limit := by
  obtain ⟨_,y,m,j,u,k,l,_⟩ := matchesSecurity _ _ _ _ h o other
  simp [one] at m
  subst y
  exact ⟨j,u,k,l⟩

namespace Tests
def swap (deal unit : Nat) (t := Moment.mk 19 0) : Pact :=
  {x with second:={x.second with due:=t,b:={x.second.b with deal:=deal,object:=.work unit}}}
def both (p : Pact) : Pact :=
  {p with fromDebtor:={p.fromDebtor with second:=p.second},
          fromCreditor:={p.fromCreditor with second:=p.second}}
def audit (p : Pact) (d := deed) (v := Parties.signatories) :=
  effectAt v .strict p due (file p [d])
def exactAmount := {deed with anyRemainder:=false}

theorem subject :
    audit x=.linked ∧
    audit (swap 18 38)=.unchanged ∧ audit (swap 17 179)=.unchanged ∧
    audit (swap 17 38 ⟨20,0⟩)=.unchanged ∧
    audit {swap 18 38 with fromCreditor:=(both (swap 18 38)).fromCreditor}=.unchanged ∧
    audit (both (swap 18 38))=.released ∧ audit (both (swap 17 179))=.released ∧
    audit (both (swap 17 38 ⟨20,0⟩))=.released ∧
    audit (both (swap 17 179)) deed .pairAlone=.linked ∧
    audit (both (swap 17 179)) {deed with replacement:=(swap 17 179).second}=.linked ∧
    audit (both (swap 18 38)) {deed with replacement:=(swap 18 38).second}=.linked ∧
    audit x {deed with limit:=50001}=.released ∧
    audit x {deed with method:=.pledge}=.released ∧
    audit x {deed with effective:=⟨10,1⟩}=.released ∧
    audit x exactAmount=.released ∧
    audit x {exactAmount with original:=x.first}=.linked ∧
    audit (lease 100000 true true) exactAmount=.linked ∧
    audit (lease 80000 true true) deed=.linked ∧
    audit x {deed with original:={deed.original with due:=⟨50,0⟩}}=.released := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.Renewal.Security
