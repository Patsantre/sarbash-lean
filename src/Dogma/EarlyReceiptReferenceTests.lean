import Dogma.EarlyReceiptReferenceDomain
import Dogma.OriginalOrderedTests



set_option autoImplicit false
namespace Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.ByPosition.EarlyReceiptReference
open Receipt Later

namespace Tests
open Ordered.Trials

set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

def cited6 : Citations := [(3,6)]
def laterPaid : Entry := {entry 3 63 9 with papers := ⟨some (askAt 3 5),some six,true⟩}
def journal (back := 7) (last := laterPaid) (cut := 10) : Ledger :=
  pair (togetherAt back) last cut
def view (a : Ledger) (u := Relation.earlier) (cs := cited6) (v := When.atReceipt) :=
  (inspect u cs v a).map fun p => (p.1.left,p.1.confirm,p.2)
def prior (a : Ledger) (u := Relation.earlier) :=
  (Copies.inspect u .atReceipt a).map fun p => (p.1.left,p.1.confirm,p.2)
def blank := Need.mk false false false
def sign := Need.mk true false false
def open63 := some (0,true,0,100,[blank,sign])
def closed := some (0,false,0,100,[blank,blank])
def asAsked (q : Address) := {laterPaid with papers := {laterPaid.papers with request := some q}}
def askedAt (n : Nat) := asAsked (askAt 3 n)
def payAtTime (j : Nat) := {laterPaid with paid := payAt 3 63 j}
def answered (r : Reply) := {laterPaid with answer := some r}
def direct63 :=
  (History.review .exactAmount ⟨(loanFile 10).deal,[a37.paid],laterPaid.paid,tm 10⟩
    laterPaid.papers (loanFile 10).mode).map fun z =>
    (z.state.after.openAmount,z.need.signed,z.additional.isSome)


theorem beforePayment :
    direct63 = some (0,true,true) ∧ prior (journal 10) = open63 ∧
    prior (journal 9) = none ∧ prior (journal 9) .referenceFirst = open63 ∧
    prior (journal 7) = none ∧ prior (journal 7) .referenceFirst = none ∧
    prior (journal 7 {laterPaid with papers := {laterPaid.papers with original := none}}) =
      open63 := by
  repeat' first | apply And.intro | rfl

theorem admitted :
    view (journal 7) = open63 ∧ view (journal 7) .referenceFirst = open63 ∧
    view (journal 7) .earlier cited6 .ongoing = open63 ∧
    ((audit .earlier cited6 (journal 7)).map fun x =>
      x.reports.map fun r => (r.mentioned,r.delivered,r.duty.additional.isSome)) =
        some [(some 6,some 6,true),(some 6,none,true)] ∧
    view (bookAt 7 [togetherAt 7]) = some (63,false,0,37,[blank]) ∧
    view (journal 7 laterPaid 8) = none ∧
    view (journal 7 laterPaid 9) = open63 := by
  repeat' first | apply And.intro | rfl



theorem clocks :
    view (journal 7 (askedAt 8)) = none ∧
    view (journal 7 (askedAt 7)) = none ∧
    view (journal 7 (askedAt 7)) .referenceFirst = open63 ∧
    view (journal 7 (askedAt 6)) = open63 ∧
    view (journal 4) .referenceFirst = none ∧
    view (journal 5) = none ∧ view (journal 5) .referenceFirst = open63 ∧
    view (journal 6) = open63 ∧ view (journal 9) = open63 ∧
    view (journal 10) .earlier [] = open63 ∧
    view (journal 7 (payAtTime 6)) .earlier [] = open63 ∧
    view (journal 7 (payAtTime 7)) .earlier [] = none ∧
    view (journal 7 (payAtTime 7)) = open63 ∧
    view (journal 7 (askedAt 10)) .earlier cited6 .ongoing = none := by
  repeat' first | apply And.intro | rfl

def withAddress (q : Address) := view (journal 7 (asAsked q))
def q5 := askAt 3 5

theorem oneField :
    withAddress q5 = open63 ∧
    withAddress {q5 with sender := 11} = none ∧
    withAddress {q5 with recipient := 21} = none ∧
    withAddress {q5 with debt := 9} = none ∧
    withAddress {q5 with event := 2} = none ∧
    withAddress {q5 with whenAt := tm 0} = none ∧
    view (journal 7 {laterPaid with papers := {laterPaid.papers with request := none}}) = none ∧
    view (journal 7 {laterPaid with papers := {laterPaid.papers with available := false}}) = none ∧
    view (journal 7) .earlier [] = none ∧
    view (journal 7) .earlier [(2,6)] = none ∧
    view (journal 7) .earlier [(3,7)] = none ∧
    view (journal 7) .earlier [(2,6),(3,7)] = none := by
  repeat' first | apply And.intro | rfl


theorem fallback :
    view (journal 10 (asAsked {q5 with sender := 11})) = closed ∧
    view (journal 10 (asAsked {q5 with sender := 11})) .earlier [] = closed ∧
    view (journal 10 (askedAt 10)) = closed ∧
    view (journal 10 (askedAt 10)) .earlier cited6 .ongoing = open63 ∧
    view (journal 7 {laterPaid with paid := payAt 3 64 9}) = none ∧
    view (journal 7 {laterPaid with paid := payAt 3 62 9}) = some (1,true,0,99,[blank,sign]) := by
  repeat' first | apply And.intro | rfl

def withDoc (e : Entry) (d : DebtPaper) := {e with papers := {e.papers with original := some d}}
def replaceBoth (d : DebtPaper) := pair (withDoc (togetherAt 7) d) (withDoc (askedAt 1) d) 10



theorem identity :
    view (replaceBoth six) = open63 ∧
    view (replaceBoth {six with atTime := tm 2}) = none ∧
    view (journal 7 (withDoc laterPaid {six with atTime := tm 2})) = none ∧
    view (journal 7 (withDoc laterPaid {six with madeBy := 11})) = none ∧
    view (journal 7 (withDoc laterPaid {six with issuedTo := 21})) = none ∧
    view (journal 7 (withDoc laterPaid {six with debt := 9})) = none := by
  repeat' first | apply And.intro | rfl

def both := some (0,true,0,100,[sign,sign])
def firstWith (r : Reply) := pair {a37 with answer := some r} laterPaid 10
def paper37 := {receiptAt 2 37 7 with returned := some ⟨6,true,none⟩}
def raw63 := receiptAt 3 63 10



theorem signatures :
    view (firstWith (backAt 2 7 none)) = both ∧
    view (firstWith (backAt 2 7 (some 37))) = open63 ∧
    view (firstWith (backAt 2 7 (some 63))) = both ∧
    view (firstWith {paper37 with address := fromK 3 7}) = both ∧
    view (firstWith {paper37 with address := {fromK 2 7 with sender := 21}}) =
      some (0,true,0,100,[sign,⟨true,true,false⟩]) ∧
    view (firstWith {paper37 with returned := some ⟨6,false,none⟩}) =
      some (0,true,0,100,[blank,⟨true,true,false⟩]) ∧
    view (journal 7 (answered raw63)) = closed ∧
    view (journal 7 (answered {raw63 with separate := some 62})) = open63 ∧
    view (journal 7 (answered {raw63 with address := fromK 3 8})) = open63 ∧
    view (journal 7 (answered {raw63 with address := fromK 3 11})) = open63 ∧
    view (journal 7 (answered {raw63 with address := fromK 2 10})) = open63 ∧
    view (journal 7 (answered {raw63 with address := {fromK 3 10 with sender := 21}})) =
      open63 := by
  repeat' first | apply And.intro | rfl

def again := backAt 3 10 (some 63)
def repeated (r : Reply) := journal 7 (answered r)



theorem attack :
    view (repeated again) = none ∧ view (repeated again) .referenceFirst = none ∧
    view (repeated {again with address := {again.address with sender := 21}}) = none ∧
    view (repeated {again with address := {again.address with event := 2}}) = none ∧
    view (journal 10 (answered (backAt 3 9 (some 63)))) = none ∧
    view (journal 10 (answered again)) .referenceFirst = none ∧
    view (journal 7 (answered again) 9) = open63 ∧
    view (repeated {again with returned := some ⟨6,false,some 63⟩}) = open63 := by
  repeat' first | apply And.intro | rfl

def piece (n : Nat) : Sheet := ⟨n,7,8,20,10,tm 8,37,[⟨2,37,some 6⟩]⟩
def allPaid : Sheet := ⟨83,7,8,20,10,tm 10,100,[⟨2,37,some 6⟩,⟨3,63,some 6⟩]⟩
def pack (ss : List Sheet) := {journal 7 with sheets := ss}
def twins := [piece 81,piece 82]
def plus (s : Sheet) := pack (s::twins)
def missing := some (0,true,37,63,[blank,sign])
def complete := some (0,false,100,0,[blank,blank])

theorem sheets :
    view (pack [piece 81]) = missing ∧ view (pack twins) = missing ∧
    view (pack [piece 82,piece 81]) .referenceFirst = missing ∧
    view (plus allPaid) = complete ∧
    ((audit .earlier cited6 (plus allPaid)).map fun x =>
      faces (eligibleSheets (plus allPaid) x.base)) = some 174 ∧
    view (plus {allPaid with sender := 21}) = missing ∧
    view (plus {allPaid with recipient := 11}) = missing ∧
    view (plus {allPaid with face := 99}) = missing ∧
    view (plus {allPaid with time := tm 8}) = missing ∧
    view (plus {allPaid with time := tm 11}) = missing ∧
    view (plus {allPaid with lines := [⟨2,37,some 6⟩,⟨3,63,some 7⟩]}) = missing ∧
    view (pack [piece 81,piece 81]) = none ∧
    view (pack [piece 6]) = none ∧
    view {repeated again with sheets := [allPaid]} = none := by
  repeat' first | apply And.intro | rfl



def laterPart (id amount time ask : Nat) : Entry :=
  {entry id amount time with papers := ⟨some (askAt id ask),some six,true⟩}
def longBook (pos : Nat) : Ledger := bookAt 12
  [⟨payAt 5 10 2,⟨none,none,true⟩,none⟩,
   {entry 2 27 3 with answer := some (backAt 2 7 (some 27))},
   laterPart 3 43 9 5, laterPart 4 20 11 pos]

theorem allPairs :
    view (longBook 6) .earlier [(3,6),(4,6)] = some (0,true,0,100,[blank,blank,sign,sign]) ∧
    view (longBook 6) .earlier [(3,6)] = none ∧
    view (longBook 6) .earlier [(4,6)] = none ∧
    view (longBook 8) .earlier [(3,6),(4,6)] = none ∧
    view (longBook 7) .referenceFirst [(3,6),(4,6)] =
      some (0,true,0,100,[blank,blank,sign,sign]) := by
  repeat' first | apply And.intro | rfl




def swapped := journal 7 (withDoc laterPaid {six with number := 7})
def forSix (a : Ledger) :=
  (inspectFor six .earlier cited6 .atReceipt a).map fun p => (p.1.left,p.1.confirm,p.2)
theorem singlePaper :
    forSix (journal 7) = open63 ∧ forSix (plus allPaid) = complete ∧
    forSix (repeated again) = none ∧ forSix swapped = none ∧
    view swapped = some (0,true,0,100,[blank,⟨true,true,false⟩]) ∧
    prior swapped = some (0,true,0,100,[blank,⟨true,true,false⟩]) ∧
    forSix (repeated {again with returned := some ⟨7,true,some 63⟩}) = none := by
  repeat' first | apply And.intro | rfl

end Tests
end Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.ByPosition.EarlyReceiptReference
