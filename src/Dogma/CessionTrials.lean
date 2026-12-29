import Dogma.CessionGrounds
set_option autoImplicit false
namespace Dogma.Cession.Trials
open Archive

def claim (n : Nat) (kind := Kind.ordinary) : Right :=
  ⟨⟨7,17,21,.agreement,2,3,.doAct,.money 1,n⟩,kind,⟨⟨20,1⟩,some 11,some 12⟩⟩

def m : Move := ⟨11,17,7,2,3,6,⟨5,1⟩⟩
def cut : Moment := ⟨5,3⟩
def deal (a b : Bool) (n := 100) : Basis := .agreement ⟨3,6,a,b,n⟩
def pay (n : Nat) : Receipt := ⟨11,⟨14,17,m.date,⟨7,6,3,.money 1,n⟩⟩,n⟩
def event (c : Basis) := Event.mk m c (some m.date)
def who (r : Right) (e : Event) (t : Moment) (allowed := true) :=
  match change r e t allowed with
  | none => (r.b.creditor,0,r.b.units)
  | some z => (z.acquired.b.creditor,z.acquired.b.units,z.prior.b.units)

def inheritance (day sign accepted paid : Nat) :=
  let r := claim (100-paid)
  let k := (who r (event (deal (sign==1) (accepted==1))) ⟨day,3⟩).1
  let n := (who r (event (.inheritance 6 (accepted==1))) ⟨day,3⟩).1
  [k,n,r.b.units,(k==n).toNat]

def personal (code paid key : Nat) :=
  let kind := match code with
    | 0 => Kind.ordinary
    | 1 => .maintenance
    | 2 => .bodily
    | _ => .otherInseparable
  let r := claim (100-paid) kind
  let v := if key = 1 then m else {m with key:=8}
  let n := (who r ⟨v,deal true true,some v.date⟩ cut).1
  let mark := match inspect r v cut with
    | .pass => 1
    | .personal => 2
    | .noDebt => 3
    | _ => 4
  [mark,n,r.b.units]

theorem contrast :
    inheritance 5 0 1 30 = [3,6,70,0] ∧ inheritance 5 1 1 30 = [6,6,70,1] ∧
    inheritance 4 1 1 30 = [3,3,70,1] ∧ inheritance 5 1 1 100 = [3,3,0,1] ∧
    personal 0 20 1 = [1,6,80] ∧ personal 2 20 1 = [2,3,80] ∧
    personal 2 100 1 = [3,3,0] ∧ personal 2 20 0 = [4,3,80] ∧
    who (claim 100) (event (deal true false)) cut = (3,0,100) ∧
    who (claim 100) (event (deal false true)) cut = (3,0,100) ∧
    who (claim 100) (event (deal true true)) cut (assent false false false) = (6,100,0) ∧
    who (claim 100) (event (deal true true)) cut (assent true false false) = (3,0,100) ∧
    who (claim 100 .maintenance) (event (deal true true)) cut (assent true false true) = (3,0,100) ∧
    who (claim 100 .maintenance) (event (.inheritance 6 true)) cut = (3,0,100) := by decide

def linked (b : Basis) := who (claim 100) (event b) cut

theorem succession :
    linked (.inheritance 6 true) = (6,100,0) ∧ linked (.inheritance 9 true) = (3,0,100) ∧
    linked (.reorganization 6 true 7) = (6,100,0) ∧ linked (.reorganization 6 true 8) = (3,0,100) ∧
    linked (.court true true 6 7) = (6,100,0) ∧ linked (.court false true 6 7) = (3,0,100) ∧
    linked (.court true false 6 7) = (3,0,100) ∧ linked (.court true true 6 8) = (3,0,100) ∧
    linked (.statute false true 6 90) = (3,0,100) ∧ linked (.statute true true 6 90) = (6,90,10) ∧
    linked (.expense (.surety (claim 100).b 6) (pay 100)) = (6,100,0) ∧
    linked (.expense (.surety (claim 100).b 6) (pay 0)) = (3,0,100) ∧
    linked (.expense (.pledger (claim 100).b 6) (pay 60)) = (6,60,40) ∧
    linked (.expense (.pledger (claim 100).b 2) (pay 60)) = (3,0,100) ∧
    linked (.expense (.third true) (pay 60)) = (6,60,40) ∧
    linked (.expense (.third false) (pay 60)) = (3,0,100) := by decide

def insured (n : Nat) (principal := 100) (loss := 12) (d := 2) :=
  Funding.insurance 12 ⟨loss,(claim principal).b,(pay n).delivery⟩ d

def insurer (n : Nat) (k := 7) (loss := 12) (d := 2) (principal := 100) : Basis :=
  .expense (insured n principal loss d) {pay n with delivery:=⟨14,17,m.date,⟨k,6,3,.money 1,n⟩⟩}

def delayed (x : Nat) : Event := ⟨m,insurer x 7 12 2 80,some ⟨6,1⟩⟩
theorem liability :
    linked (insurer 60) = (6,60,40) ∧ linked (insurer 60 7 12 9) = (3,0,100) ∧
    linked (insurer 60 7 13) = (3,0,100) ∧ linked (insurer 60 8) = (3,0,100) ∧
    linked (insurer 0) = (3,0,100) ∧
    linked (.expense (insured 60) {pay 60 with attributed:=61}) = (3,0,100) ∧
    linked (.expense (insured 60) {pay 60 with basis:=50}) = (3,0,100) ∧
    linked (.expense (insured 60) {pay 60 with delivery:=⟨14,17,m.date,⟨7,6,4,.money 1,60⟩⟩}) =
      (3,0,100) ∧
    explain (claim 80) (delayed 90) cut (some true) = .undetermined ∧
    explain (claim 80) (delayed 90) ⟨6,2⟩ none = .undetermined ∧
    explain (claim 80) (delayed 90) ⟨6,2⟩ (some false) = .restricted ∧
    explain (claim 80) (delayed 90) ⟨6,2⟩ (some true) = .shifted (splitAt (claim 80) m 80) ∧
    (splitAt (claim 80) m 80).atDate = ⟨5,1⟩ := by decide

theorem exactLoss :
    linked (.expense (insured 60) {pay 60 with attributed:=1}) = (3,0,100) ∧
    linked (.expense (insured 60) (pay 59)) = (3,0,100) ∧
    linked (.expense (insured 60) {pay 60 with delivery:={(pay 60).delivery with uid:=15}}) = (3,0,100) ∧
    linked (.expense (insured 60 80) (pay 60)) = (3,0,100) ∧
    who (claim 40) (event (insurer 60 7 12 2 40)) cut = (6,40,0) ∧
    who {claim 100 with b:={(claim 100).b with conduct:=.abstain}} (event (insurer 60)) cut = (3,0,100) ∧
    who {claim 100 with b:={(claim 100).b with conduct:=.abstain}}
      (event (.expense (.third true) (pay 60))) cut = (3,0,100) ∧
    linked (.expense (.third true) {pay 60 with attributed:=1}) = (3,0,100) ∧
    linked (insurer 60) = (6,60,40) := by decide

def former (n : Nat) : Bond := ⟨8,17,21,.agreement,3,2,.doAct,.thing 22,n⟩
theorem ownDebt :
    portfolio [(claim 100).b,former 1] (claim 100).b .creditor 6 =
      some [replace (claim 100).b .creditor 6,former 1] ∧
    replace (claim 100).b .debtor 6 ≠ replace (claim 100).b .creditor 6 ∧
    (replace (claim 100).b .debtor 6).creditor = 3 ∧
    (replace (claim 100).b .creditor 6).debtor = 2 := by decide

end Dogma.Cession.Trials
