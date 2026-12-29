import Dogma.HandBackTests
set_option autoImplicit false
namespace Dogma.Sale.Signed.HandBack.OneThing
open Tests

def extra := {give with uid:=98,time:=⟨2,3⟩}
def before (xs : List (Item Delivery)) : File :=
  let f := HandBack.Tests.file 5
  {f with record:={f.record with sale:={f.record.sale with events:=xs}}}
def again (x : Item Delivery) := decideFile (before [give,pay,x])
def returnedOnce := some (Exit.mk 10 none true, AtReturn.impaired)

theorem duplicates :
    (run (before [give,pay,extra]).record.sale).map (·.article.extra)=some 1 ∧
    again extra=none ∧
    again {extra with deal:=8}=none ∧
    again {extra with what:={extra.what with forKey:=9}}=none ∧
    again {extra with what:={extra.what with recipient:=21}}=none ∧
    decideFile (before [{give with what:={give.what with units:=2}},pay])=none ∧
    decideFile (before [pay])=none ∧
    again {extra with what:={extra.what with object:=.thing 7}}=returnedOnce ∧
    again {extra with what:=pay.what}=returnedOnce ∧
    decideFile (before [give,pay])=returnedOnce := by
  repeat' first | apply And.intro | rfl
end Dogma.Sale.Signed.HandBack.OneThing
