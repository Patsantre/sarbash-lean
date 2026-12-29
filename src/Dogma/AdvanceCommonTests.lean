import Dogma.AdvanceCommon
import Dogma.PostOrderQuoteTests


set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 15000000
namespace Dogma.Cession.Cost.Advance.World.Examples
open PostOrder.Tests (sample q after cut sent day later request order)
open Bank.Price.Test (a)
open Advance.Tests (cash)
def last := cash {a with uid:=87,time:=⟨10,1⟩,what:={a.what with units:=20}} 51
def file := sample after [request,PostOrder.Tests.payment,last]
def first : Question := ⟨.proposal,.wire,cut,q 70⟩
def bank (t : Moment) (c : Ask) : Question := ⟨.proposal,.wire,t,c⟩
def due (p n : Nat) := bank day {later n with targets:=[p]}
def mail : Question := ⟨.proposal,.other,PostOrder.Tests.payment.time,q 5⟩
def both := variants file .unknown .yes .yes
def broad : World := ⟨.spending,file⟩
def short : World := ⟨.instruction,file⟩
def amount (b : Option Balance) := b.map fun z => (z.base,z.offset,z.openSum,z.excess)
def read (t : Moment) := view broad .proposal .wire t

theorem replay :
    Advance.answer both [first] = some .no ∧
    Advance.answer [broad] [first] = some .no ∧
    question short first = some false ∧ question broad first = some true ∧
    answer [short] [first] = some .no ∧ answer [broad] [first] = some .yes ∧
    answer both [first] = some .unknown ∧
    answer both [first,due 3 20,due 6 20,mail] = some .unknown ∧
    answer [broad] [first,due 3 20,due 6 20,mail] = some .yes ∧
    answer both [due 3 20,due 6 20] = some .yes ∧
    answer both [first,due 3 21] = some .no ∧
    answer both [{first with reading:=.paragraph}] = some .no := by
  repeat' first | apply And.intro | rfl

theorem delivery :
    (read sent).estimate = none ∧ (read cut).estimate.isSome = true ∧
    Advance.filed .proposal .spending file .wire day request (q 70) = false ∧
    filing broad first day request = true ∧ filing short first day request = false ∧
    filing broad {first with time:=PostOrder.Tests.payment.time} day request = false ∧
    filing broad first day PostOrder.Tests.payment = false ∧
    amount (read cut).advance = some (70,0,70,0) ∧
    amount (read PostOrder.Tests.payment.time).advance = some (70,60,10,0) ∧
    (read day).advance = none ∧ amount (read day).incurred = some (80,60,20,0) ∧
    amount (read last.time).incurred = some (80,80,0,0) ∧
    question broad (bank last.time {later 1 with targets:=[3]}) = some false ∧
    question broad (bank last.time {later 1 with targets:=[6]}) = some false := by
  repeat' first | apply And.intro | rfl

def other := {first with ask:={q 70 with targets:=[3]}}
def lateMail := sample cut [request,PostOrder.Tests.payment,last]
def worlds := variants lateMail .unknown .yes .yes

theorem coherent :
    answer both [other] = some .unknown ∧ answer both [first] = some .unknown ∧
    models both [(first,true),(other,false)] = some [] ∧
    models both [(first,false),(other,true)] = some [] ∧
    ((models both [(first,true),(other,true)]).map List.length) = some 1 ∧
    ((models both [(first,false),(other,false)]).map List.length) = some 1 ∧
    answer worlds [first] = none ∧ models worlds [(first,true)] = none ∧
    answer [] [first] = some .conflict ∧
    answer (variants file .yes .unknown .yes) [first] = some .unknown ∧
    answer (variants file .yes .no .yes) [first] = some .no ∧
    answer (variants file .yes .no .yes) [due 3 20,due 6 20] = some .yes := by
  repeat' first | apply And.intro | rfl



theorem distinct (h : World) (t e r)
    (ok : InOrder h .wire t) (m : e ∈ visible h.file t) (n : r ∈ visible h.file t)
    (same : e.uid=r.uid) (paid : 0 < contribution (facts h.file) (item h .wire).key t e) :
    contribution (facts h.file) (item h .other).key t r = 0 :=
  noSharedReceipt h.file t e r ((audit_iff ..).mpr ok.1) m n same paid

end Dogma.Cession.Cost.Advance.World.Examples
