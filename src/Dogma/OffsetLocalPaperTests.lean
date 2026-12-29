import Dogma.OffsetLocalMoneyTests
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Dogma.Offset.Register.Audit.Catalog
set_option maxRecDepth 46000
namespace Trial
def otherKey := act (debt 201 43 true 8) b 22
def substitute := act (debt 204 43 true 8) b 22
def original (f : Hearing.File) := ask (source q f) [received q]
def wrong (i : Issue) : Except Fault (List Report) := .error (.paper [(42,i)])
def late := {debt 201 43 true 7 6 with permittedEarly:=true}
def lf := act late b 22
def dated (cert : Option (Bond × Term)) :=
  ask {source lf lf with entries:=[{lot late with statute:=cert},lot b]} [received lf]
def wrongTitle (w : Problem) : Except Fault (List Report) :=
  .ok [((false,false),some (some (42,.recorded w),[none,none]))]
def defect (w : Dates.Defect) : Except Fault (List Report) := .error (.hearing (.statements [(42,w)]))
def via (w : Entry) := ask {source q q with entries:=[lot a,w]} [received q]
def advance := {b with term:=.on ⟨7,1⟩,permittedEarly:=true}
def again := {act a advance 22 with canPrepay:=true}

theorem documents :
    original q=part ∧ original r=wrong (.wrongText 132) ∧ original lf=wrong (.wrongText 132) ∧
    original (act a {b with b:={b.b with debtor:=8}} 22)=wrong (.wrongText 132) ∧
    original (act {a with b:={a.b with object:=.money 5}} b 22)=wrong (.wrongText 132) ∧
    original (act a {b with term:=.on ⟨3,1⟩} 22)=wrong (.wrongText 132) ∧
    ask (source otherKey substitute) [received otherKey]=wrong (.wrongText 132) ∧
    ask {source q q with copies:=fun _ => some ⟨32,r.d.notice.what⟩} [received q]=wrong (.wrongText 132) ∧
    ask {source q q with sheets:=fun _ => none} [received q]=wrong (.absent 132) ∧
    ask (source q q) [received q 42 1 145]=wrong (.absent 145) ∧
    ask {source q q with sheets:=fun _ => some {Mandate.expected q with sent:=⟨1,1⟩}}
      [received q]=wrong (.wrongTime 132) ∧
    ask (source q q) [{received q with deal:=201}]=wrongTitle (.altered 132) ∧
    ask (source q q) [{received q with what:=.delivery 132 3}]=no ∧
    simple {q with availableRight:=.unknown}=wrongTitle .unresolved ∧
    via (lot {b with term:=.on ⟨3,1⟩})=wrongTitle (.title (serial b.b)) := by
  repeat' first | apply And.intro | rfl

theorem accrual :
    simple lf=part ∧ simple (act {late with permittedEarly:=false} b 22)=no ∧
    dated none=defect .active ∧
    dated (some (late.b,late.term))=part ∧
    dated (some (late.b,a.term))=defect .active ∧
    dated (some ({late.b with deal:=202},late.term))=defect .active ∧
    dated (some ({late.b with creditor:=8},late.term))=defect .active ∧
    simple (act a {advance with permittedEarly:=false} 22)=no ∧
    simple (act a advance 22)=defect .mismatch ∧ simple again=part ∧
    via {lot b with setting:=none}=part ∧
    via {lot b with setting:=(lot a).setting}=defect .anotherDebt ∧
    via (lot b false true)=defect .passive := by
  repeat' first | apply And.intro | rfl

def barred (w : Bar) := ask {source q q with bar:=w} [received q]
def blocked : Except Fault (List Report) := .ok [((false,true),some (none,[some (0,0,43),some (0,0,37)]))]
def allowedCase : Except Fault (List Report) := .ok [((false,true),some (none,[some (0,22,21),some (0,22,15)]))]
def life (v : Veto.Social) := ask {source q q with entries:=[{lot a with kind:=.life},lot b]}
    [received q] [id a.b,id b.b] v
def mandate (b : Bool) := free (LocalKey.Either.Tests.commissioned b)
def third (x y : Bool) :=
  balances (source (mandate x) (mandate y)) {} .either [received (mandate x) 52 1 132 10] ⟨11,0⟩ [(19,7),(17,7)]
theorem parties :
    barred {agreement:=.yes,byParty:=some 1}=blocked ∧
    barred {agreement:=.yes,byParty:=some 2}=allowedCase ∧
    barred {agreement:=.yes,onClaim:=some (201,7)}=blocked ∧
    barred {agreement:=.yes,onClaim:=some (202,7)}=blocked ∧
    barred {agreement:=.yes,onClaim:=some (203,7)}=allowedCase ∧
    barred {agreement:=.yes,above:=22}=allowedCase ∧
    barred {agreement:=.yes,above:=21}=blocked ∧
    barred {agreement:=.unknown,onClaim:=some (201,7)}=
      .ok [((false,false),some (none,[some (0,22,21),some (0,22,15)])),
        ((false,true),some (none,[some (0,0,43),some (0,0,37)]))] ∧
    life .either=no ∧ life .recipient=part ∧
    third true true=answered (0,60,0) (0,60,40) ∧
    third false false=answered (0,0,60) (0,0,100) ∧
    third true false=.error (.paper [(52,.wrongRoute 132)]) := by
  repeat' first | apply And.intro | rfl
end Trial
end Dogma.Offset.Register.Audit.Catalog
