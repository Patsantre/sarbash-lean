import Dogma.CessionCopiesTests
set_option autoImplicit false
namespace Dogma.Cession.Materials
theorem relates (r m p n t) (h : Row.delivers r m p n t=true) :
    r.transfer.deal=m.deal ∧ r.transfer.debtor=m.debtor ∧
    r.transfer.key=m.key ∧ r.transfer.date=m.date ∧ r.transfer.next=m.next := by
  rw [((adequate ..).mp h).1]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem unavailable (q : Row) (a b p s n i v t)
    (x : q.delivers a p n i=true) (y : q.delivers b s v t=true) : a=b :=
  ((adequate ..).mp x).1.symm.trans ((adequate ..).mp y).1

namespace Form.Tests
open Cession.Trials (m claim)
open Mail.Trials (endDay)
def different := {m with deal:=18,debtor:=9}
def givenElsewhere (xs : List Row) :=
  let r := claim 100
  listAt {r with b:={r.b with deal:=18,debtor:=9}} different ⟨3,6,true,true,100⟩
    endDay true true bothSigns [doc,info] xs

theorem distinct :
    givenElsewhere [sheet 0,dataRow]=some [doc,info] ∧
    givenElsewhere [{sheet 0 with transfer:=different},dataRow]=some [info] ∧
    givenElsewhere [{sheet 3 with transfer:=different},{dataRow with transfer:=different}]=some [doc] ∧
    givenElsewhere [{sheet 0 with transfer:=different},{dataRow with transfer:=different}]=some [] ∧
    ask bothSigns [sheet 3,{dataRow with transfer:={m with deal:=18}}]=some [info] ∧
    ask bothSigns [sheet 3,{dataRow with transfer:={m with debtor:=9}}]=some [info] ∧
    ask bothSigns [sheet 3,{dataRow with transfer:={m with date:=⟨5,2⟩}}]=some [info] ∧
    ask bothSigns [sheet 3,{dataRow with received:=some ⟨4,1⟩}]=some [] ∧
    pending .textual m .transaction ⟨4,2⟩ [info] [{dataRow with received:=some ⟨4,1⟩}]=none ∧
    ask bothSigns [sheet 3,{dataRow with received:=some ⟨12,5⟩}]=some [info] := by
  repeat' first | apply And.intro | rfl
end Form.Tests
end Dogma.Cession.Materials
