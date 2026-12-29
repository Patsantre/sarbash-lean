import Dogma.CaptionScopeAsk


set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 13000000
namespace Dogma.Personal.Routes.JointPrincipal.Caption.Scope.Examples
def accountBond (n : Nat) : Bond := ⟨31,83,11,.agreement,12,10,.doAct,.money 5,n⟩
def deed (lim : Nat) : Instrument :=
  { id:=47, debtor:=12, creditor:=10, surety:=13, formation:=.writtenAgreement,
    scope:=.specified 31, effectiveFrom:=2, activeOn:=fun d => decide (d≤9),
    route:=.solidary, totalPaymentLimit:=some lim }
def opening : Moment := ⟨4,3⟩
def t : Moment := ⟨9,9⟩
def packet (n : Nat) : Choice.Packet :=
  ⟨⟨⟨accountBond n,⟨1,1⟩,some ⟨4,2⟩⟩,accountBond n,5,n,.principal⟩,⟨4,2⟩,opening,none,none⟩
def contractCase (n a : Nat) (i : Instrument) : Case :=
  ⟨⟨i,.document 83,[accountBond n],[83],⟨2,1⟩,0⟩,packet n,a,.no⟩
def row (day : Nat) (d : Doc) : Row := ⟨100+day,83,⟨day,1⟩,d⟩
def wd (n : Nat) : Tape.Writ := ⟨10,12,31,5,n⟩
def wp (n : Nat) : Tape.Writ := ⟨10,13,47,5,n⟩
def askD (x : Parts) := Doc.ask .debtor (wd x.total) x
def askP (x : Parts) := Doc.ask .surety (wp x.total) x
def joint (x y : Parts) := Doc.both (wd x.total) x (wp y.total) y
def payD (r : Key) (x : Parts) := Doc.pay .debtor r ⟨31,12,10,.money 5,x.total⟩ x
def payP (r : Key) (x : Parts) := Doc.pay .surety r ⟨47,13,10,.money 5,x.total⟩ x
def loss (n a : Nat) (on : Bool) : Caption.File :=
  let i := {deed (n+a) with covers:=fun k => k == .principal || (on && k == .damages)}
  {Caption.standard (contractCase n a i) with component:=.damages}

def bare := loss 70 30 false
def onlyLoss := {bare with cover:={bare.cover with guaranty:={bare.cover.guaranty with
  covers:=fun (k : Obligations.Surety.Component) => k == Obligations.Surety.Component.damages, totalPaymentLimit:=some 30}}}
def cap (n : Nat) := {bare with cover:={bare.cover with guaranty:={bare.cover.guaranty with
  totalPaymentLimit:=some n}}}
def run (f : Caption.File) (es : List Row) := evaluate f t (named .damages es)
def full : Parts := ⟨70,30⟩
def capital : Parts := ⟨70,0⟩
def harms : Parts := ⟨0,30⟩
def z : State := ⟨startAt 70,startAt 30⟩
def onBoth := row 5 (joint full capital)
def first := row 6 (payD 1010 ⟨20,0⟩)
def second := row 7 (payP 1011 ⟨50,0⟩)
def third := row 8 (payD 1012 harms)
def history := [onBoth,first,second,third]
def inspect (f : File) (u : Nat) (es := history) :=
  (evaluate f ⟨u,2⟩ (named .damages es)).map fun v =>
    (limit f v .debtor,limit f v .surety,credited f.columns v .debtor,credited f.columns v .surety)
def question (u : Nat) (s : Side) (x : Parts) :=
  ask bare ⟨u,2⟩ (named .damages history) s x

theorem replay :
    Caption.evaluate bare t (named .damages [onBoth]) = none ∧
    Choice.written bare.cover bare.packet .uncovered .no=some [(.regular,some 70)] ∧
    Choice.written bare.cover bare.supplement .uncovered .no=some [(.regular,none)] ∧
    run bare [] = some z ∧ run bare [row 5 (joint capital capital)]=some z ∧
    run bare [onBoth]=some z ∧ run bare [row 5 (joint harms capital)]=some z ∧
    run bare [row 5 (askD full),row 6 (askP capital)] = some z ∧
    run bare [row 5 (askP capital),row 6 (askD full)] = some z ∧
    run bare [row 5 (askP harms)] = none ∧ run bare [row 5 (askD full)] = some z ∧
    run bare [row 5 (joint capital harms)] = none ∧
    run bare [onBoth,first,row 7 (askP ⟨50,0⟩)] = run bare [onBoth,first] ∧
    run bare [onBoth,first,row 7 (askP ⟨51,0⟩)] = none := by
  repeat' first | apply And.intro | rfl

theorem spentOnce :
    inspect bare 5 = some (full,capital,⟨0,0⟩,⟨0,0⟩) ∧
    inspect bare 6 = some (⟨50,30⟩,⟨50,0⟩,⟨20,0⟩,⟨0,0⟩) ∧
    question 6 .surety ⟨50,0⟩ = some true ∧ question 6 .surety ⟨51,0⟩ = some false ∧
    question 6 .surety ⟨49,1⟩ = some false ∧ question 6 .debtor ⟨50,30⟩ = some true ∧
    inspect bare 7 = some (harms,⟨0,0⟩,⟨20,0⟩,⟨50,0⟩) ∧
    question 7 .surety ⟨1,0⟩ = some false ∧ question 7 .debtor harms = some true ∧
    inspect bare 8 = some (⟨0,0⟩,⟨0,0⟩,⟨20,30⟩,⟨50,0⟩) ∧
    question 8 .debtor ⟨0,1⟩ = some false ∧ question 10 .surety ⟨1,0⟩ = none := by
  repeat' first | apply And.intro | rfl

theorem limits :
    run onlyLoss [row 5 (joint full harms)] = some z ∧ run onlyLoss [onBoth] = none ∧
    (bond onlyLoss .surety).units = 30 ∧ (bond bare .surety).units = 70 ∧
    run (cap 70) [onBoth] = some z ∧ run (cap 69) [] = none ∧
    run {cap 70 with cover:={(cap 70).cover with spent:=1}} [] = none ∧
    run bare [row 5 (payP 1015 harms)] = none ∧
    run bare [first,row 7 (payP 1010 ⟨50,0⟩)] = none ∧
    run bare [first,{second with uid:=first.uid}] = none ∧
    run bare [first,{second with time:=first.time}] = none ∧
    evaluate bare t (named .interest history) = none ∧
    run (loss 70 30 true) [row 5 (joint full full)] = some z := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.Routes.JointPrincipal.Caption.Scope.Examples
