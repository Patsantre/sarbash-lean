import Dogma.EndLawAnswer
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Dogma.EndConsequences.Reach
open EndScope
namespace Examples

def goods (j s o : Nat) : Part :=
  ⟨⟨⟨j,101,s,.agreement,42,31,.doAct,.thing o,4⟩,1,true,false,.changed⟩,
    ⟨1,3⟩,⟨false,false⟩⟩
def price (key ref : Nat) : Bond := ⟨key,101,ref,.agreement,31,42,.doAct,.money 7,60⟩
def left : Line := ⟨goods 201 301 90,price 202 302⟩
def right : Line := ⟨goods 211 311 91,price 212 312⟩
def p : Payment := ⟨401,101,⟨7,1⟩,⟨202,31,42,.money 7,30⟩⟩
def q : Payment := ⟨402,101,⟨7,4⟩,⟨212,31,42,.money 7,20⟩⟩
def cut : Moment := ⟨7,5⟩
def first : Scope := {subject:=some (.thing 90)}
def any : Scope := {}
def rule (s := first) (r := Rule.mk .direct 51 true) : Library :=
  ⟨[(s,r)],[(any,.direct),(any,.inferred),(any,.nature)],true,some false,some false⟩
def dossier (l := rule first) (w := some false) : Record :=
  ⟨⟨31,42,true,true,cut,[line left.part,line right.part w]⟩,cut,[p,q],[left,right],l⟩
def book := dossier (rule first)
def payment (n : Nat) : Option Return := some ⟨42,31,n⟩
def answers (d : Record) (t : Line) := (applyTo d t).map Result.alternatives
def sides (d : Record) := ordinary d left right

theorem separated :
    sides book=some (payment 30,none) ∧
    answers book left=some [⟨true,[.rule .direct 51],[]⟩] ∧
    answers book right=some [⟨false,[.agreement],[]⟩] ∧
    (applyTo book right).map (·.report.absent)=some [.direct,.inferred,.nature] ∧
    (pair book left right).map (fun (a,b) => (a.payments,b.payments,a.remaining,b.remaining))=
      some ([p],[q],2,2) ∧
    ordinary book right left=some (none,payment 30) ∧ ordinary book left left=none := by
  repeat' first | apply And.intro | rfl

def revised := dossier (rule any)
def unchecked := dossier {(rule first) with examined:=[(any,.direct),(first,.inferred),(any,.nature)]}
theorem questions :
    answers revised right=some [] ∧ sides revised=none ∧
    answers unchecked left=answers book left ∧
    answers unchecked right=some [⟨false,[.agreement],[.coverage .inferred]⟩] ∧
    sides unchecked=none ∧
    answers (dossier (rule first) none) right=some [⟨false,[],[]⟩,⟨true,[],[]⟩] ∧
    sides (dossier (rule first) none)=none ∧
    answers (dossier {(rule any) with lawBar:=some true}) right=
      some [⟨true,[.rule .direct 51],[]⟩] ∧
    sides (dossier {(rule any) with lawBar:=some true})=some (payment 30,payment 20) := by
  repeat' first | apply And.intro | rfl

def ruleAt (s : Scope) := sides (dossier (rule s))
theorem dates :
    ruleAt {first with first:=some cut,untilTime:=some ⟨7,6⟩}=sides book ∧
    ruleAt {first with first:=some ⟨7,6⟩}=none ∧ ruleAt {first with untilTime:=some cut}=none ∧
    ruleAt {first with origin:=some .injury}=none ∧ ruleAt {first with deal:=some 102}=none ∧
    ruleAt {minimum:=30}=some (payment 30,none) ∧ ruleAt {minimum:=31}=none ∧
    ruleAt {minimum:=20}=none ∧
    answers (dossier (rule first ⟨.inferred,52,true⟩)) left=
      some [⟨true,[.rule .inferred 52],[]⟩] ∧
    answers (dossier (rule first ⟨.nature,53,true⟩)) left=
      some [⟨true,[.rule .nature 53],[]⟩] := by
  repeat' first | apply And.intro | rfl

def wrong := {left with price:=price 202 999}
def half (n : Nat) := {p with what:={p.what with units:=n}}
theorem actualMoney :
    evaluate (file book wrong) (inquiry (file book wrong) book.law)=applyTo book left ∧
    applyTo book wrong=none ∧
    sides {book with register:=[left,right,wrong]}=none ∧
    sides {book with register:=[left,right,left]}=none ∧
    sides {book with register:=[left,{right with price:=left.price}]}=none ∧
    sides {book with history:=[p,{q with uid:=401}]}=none ∧
    sides {book with history:=[p,{q with time:=cut}]}=none ∧
    sides {book with history:=[half 29,q]}=some (payment 29,none) ∧
    sides {book with history:=[half 29,{half 1 with uid:=405,time:=⟨7,2⟩},q]}=
      some (payment 30,none) := by
  repeat' first | apply And.intro | rfl

end Examples
end Dogma.EndConsequences.Reach
