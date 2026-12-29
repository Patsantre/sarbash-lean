import Dogma.ReceiptDelay

set_option autoImplicit false
namespace Dogma.Receipt.Trials

def free : Instalments.Policy :=
  {separable:=true,together:=false,inconvenience:=true,provisions:=[]}

def exchange (n : Nat) (accepted : Bool) : Scene :=
  ⟨{Archive.claim with units:=100}, { Archive.remitted with what:={Archive.remitted.what with units:=n}},
   accepted, ⟨15,5⟩, some ⟨17,5,10,20,⟨14,8⟩⟩, some Archive.original,true,free⟩
def a : Mode := ⟨.each,.always⟩
def b : Mode := ⟨.last,.onRequest⟩
def p := exchange 40 true
def lost := {exchange 100 true with canReturn:=false}
def response : Address := ⟨17,5,20,10,⟨15,1⟩⟩
def written : Reply := ⟨response,none,false,some ⟨40,true,some 40⟩⟩
def note : Reply := ⟨response,some 40,false,none⟩

theorem variants :
    external .bank .instruction = false ∧ external .bank .executed = true ∧
    external .carriage .waybill = true ∧ external .land .title = true ∧
    due p a = some ⟨true,true,false⟩ ∧ due p b = some ⟨true,false,false⟩ ∧
    due {p with ask:=none,paper:=none} a = some ⟨false,false,false⟩ ∧
    due {p with ask:=none} a = some ⟨false,true,false⟩ ∧
    due {p with ask:=some ⟨17,5,10,20,⟨15,1⟩⟩} a = some ⟨false,true,false⟩ ∧
    due {p with ask:=some ⟨17,4,10,20,⟨14,9⟩⟩} a = some ⟨false,true,false⟩ ∧
    due {p with ask:=some ⟨17,5,20,10,⟨14,9⟩⟩} a = some ⟨false,true,false⟩ ∧
    due {p with accepted:=false} a = none ∧ due (exchange 101 true) a = none ∧
    due lost a = some ⟨true,false,true⟩ ∧ due lost b = some ⟨true,false,true⟩ ∧
    due {lost with ask:=none} a = some ⟨true,false,true⟩ ∧
    due {lost with ask:=none} b = some ⟨false,false,false⟩ := by
  repeat' first | apply And.intro | rfl

theorem returned_forms :
    fulfilled p written = ⟨true,true,false⟩ ∧
    fulfilled p {written with returned:=some ⟨41,true,some 40⟩} = ⟨false,false,false⟩ ∧
    fulfilled p {written with returned:=some ⟨40,false,some 40⟩} = ⟨false,false,false⟩ ∧
    fulfilled p {written with returned:=some ⟨40,true,some 100⟩} = ⟨false,true,false⟩ ∧
    fulfilled p note = ⟨true,false,false⟩ ∧
    fulfilled p {note with separate:=some 100} = ⟨false,false,false⟩ ∧
    fulfilled p {note with address:={response with debt:=18}} = ⟨false,false,false⟩ ∧
    fulfilled p {note with address:={response with sender:=21}} = ⟨false,false,false⟩ ∧
    fulfilled p {note with address:={response with whenAt:=⟨15,6⟩}} = ⟨false,false,false⟩ ∧
    fulfilled lost {note with separate:=some 100} = ⟨true,false,false⟩ ∧
    fulfilled lost {note with separate:=some 100,lossMark:=true} = ⟨true,false,true⟩ ∧
    (after p).openAmount = 60 := by
  repeat' first | apply And.intro | rfl

def flat (s : Scene) (act : Action) : Facts := ⟨s,true,some ⟨response,act⟩,none,⟨s.b,[],[⟨.term,1⟩],1,true,none⟩⟩
def pending := flat (exchange 40 false) .issue
def forPart (n : Nat) := {pending with scene:={pending.scene with
    policy:={free with provisions:=[⟨.terms,17,some 15,some n⟩]}}}
def authorised := forPart 40
def unable := {authorised with ready:=false}

theorem distinct :
    hold pending a = none ∧ late pending a .general = false ∧ late pending a .special = false ∧
    hold authorised a = some 40 ∧
    hold (forPart 39) a = none ∧
    late (flat p .issue) a .general = true ∧ (after p).openAmount = 60 := by
  repeat' first | apply And.intro | rfl

theorem before_after :
    hold authorised a = some 40 ∧ late authorised a .general = true ∧
    (after authorised.scene).openAmount = 100 ∧
    hold {authorised with reply:=some written} a = none ∧
    hold {authorised with statement:=none} a = none ∧
    hold {authorised with statement:=some ⟨{response with event:=4},.issue⟩} a = none ∧
    hold unable a = none ∧ late unable a .special = true ∧ late unable a .general = false ∧
    hold (flat p .issue) a = none ∧ late (flat p .issue) a .special = true ∧
    refused (flat p .handBack) a = true ∧ refused (flat p .handBack) b = false ∧
    refused (flat lost .explain) b = true ∧ hold (flat lost .explain) b = none ∧
    (after lost).openAmount = 0 := by
  repeat' first | apply And.intro | rfl

end Dogma.Receipt.Trials
