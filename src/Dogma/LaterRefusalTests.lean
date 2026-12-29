import Dogma.LaterRefusal
import Dogma.ReceiptLaterTests

set_option autoImplicit false
namespace Dogma.Bilateral.History.Papers.Later.Series.TrialCases
open Receipt Trial Checks Later.Tests

def deny (j : Nat) (a := Action.issue) : Denial := ⟨⟨8,2,20,10,⟨1,j⟩⟩,a⟩
def result (v g e d) (a := Checks.f) :=
  (examine v g a e d).map fun p =>
    (p.1.left,p.1.confirm,Active.reciprocalNow .allDuties p.1,p.2)
def daily (d : Nat) := result .ongoing .after later40 (deny d)

theorem moments :
    result .atReceipt .after later40 (deny 4)=some (40,false,false,false) ∧
    result .ongoing .after later40 (deny 4) {f with cut:=⟨1,2⟩}=some (40,false,false,false) ∧
    result .ongoing .after later40 (deny 4) {f with cut:=⟨1,3⟩}=some (40,true,true,false) ∧
    daily 2=some (40,true,true,false) ∧ daily 3=some (40,true,true,false) ∧
    result .ongoing .same later40 (deny 3)=some (40,true,true,true) ∧
    daily 4=some (40,true,true,true) ∧ daily 7=some (40,true,true,false) ∧
    result .ongoing .after later40 {deny 4 with address:={(deny 4).address with event:=3}}=
      some (40,true,true,false) ∧
    result .ongoing .after {later40 with paid:=pay 2 80 2} (deny 4)=some (0,true,false,true) ∧
    result .ongoing .after {later40 with answer:=some (receipt 40 5)} (deny 4)=
      some (40,false,false,false) ∧
    result .ongoing .after {later40 with answer:=some (receipt 41 5)} (deny 4)=
      some (40,true,true,true) ∧
    result .ongoing .after {lost with answer:=some (receipt 40 5)} (deny 4 .explain) ifAsked=
      some (40,true,true,true) ∧
    result .ongoing .after {lost with answer:=some {receipt 40 5 with lossMark:=true}} (deny 4 .explain) ifAsked=
      some (40,false,false,false) := by
  repeat' first | apply And.intro | rfl

def listCheck (v : When) (es : List Entry) :=
  (inspectAt v f es).map (fun s => (s.left,s.confirm))
def more : Entry := ⟨pay 3 40 4,⟨some (ask 3 5),none,true⟩,none⟩

theorem history :
    listCheck .ongoing [later40, instead 10 40 5]=some (0,true) ∧
    listCheck .atReceipt [later40, instead 10 40 5]=some (0,false) ∧
    listCheck .ongoing [first40,more]=some (0,true) ∧
    listCheck .atReceipt [first40,more]=some (0,false) ∧
    listCheck .ongoing [first40, last40]=none ∧
    listCheck .ongoing [first40, instead 10 40 5]=some (0,false) ∧
    listCheck .ongoing [first40, instead 10 39 5]=some (0,true) := by
  repeat' first | apply And.intro | rfl

end Dogma.Bilateral.History.Papers.Later.Series.TrialCases
