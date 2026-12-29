import Dogma.Currency



set_option autoImplicit false
namespace Dogma.Currency
inductive Illustration where
  | spousesOrCloseKin | bankAccount | purchaseAtBank | dutyFree
  deriving Repr, DecidableEq

def sample (v : Illustration) : Nat := match v with
  | .spousesOrCloseKin => 2
  | .bankAccount => 3
  | .purchaseAtBank => 4
  | .dutyFree => 5

def base (a : ClauseKind) (n day : Nat) : Case :=
  ⟨7,7,20,10,31,⟨day,1⟩,n,a,⟨.law,.currency,0,31,.yes,.yes,.yes⟩⟩

def entry (currency n day : Nat) : Item Delivery :=
  ⟨31,7,⟨day,1⟩,⟨7,20,10,.money currency,n⟩⟩

def x : Unit := .foreign 0
def price (f : Fixing) : Option Scale :=
  if f.unit == x then
    if f.source == .official then some ⟨f.day,1⟩ else some ⟨7,1⟩
  else none

def due (a : Clause) (v := Interpretation.fields) :=
  calculate .inRussia v price (base (.equivalent x {} a) 10 9)

def native := base (.effective 0 .currency) 10 9
def within (e : Evidence) : Case :=
  {native with permit:={native.permit with situation:=e}}
def doc : Case := {native with clause:=.effective 0 .document}
def viaLaw : Case := {doc with permit:={doc.permit with kind:=.document,source:=.underLaw}}

theorem permission_case :
    calculate .inRussia .fields price (within .no) = .restricted .no ∧
    calculate .clauseOnly .fields price (within .no) = .effective 0 .currency 10 ∧
    calculate .inRussia .fields price (within .unknown) = .restricted .unknown ∧
    calculate .inRussia .fields price native = .effective 0 .currency 10 ∧
    calculate .inRussia .fields price doc = .restricted .unknown ∧
    calculate .inRussia .fields price viaLaw = .effective 0 .document 10 ∧
    calculate .inRussia .fields price {native with ticket:=32} = .restricted .unknown ∧
    calculate .inRussia .fields price {native with permit:={native.permit with procedure:=.no}} =
      .restricted .no ∧
    calculate .inRussia .fields price {native with permit:={native.permit with conditions:=.no}} =
      .restricted .no ∧
    calculate .inRussia .fields price {native with permit:={native.permit with conditions:=.conflict}} =
      .restricted .conflict := by decide

theorem defaults :
    due {} = .indexed ⟨x,.official,9⟩ ⟨9,1⟩ 90 ∧
    due {day:=some 8} = .indexed ⟨x,.official,8⟩ ⟨8,1⟩ 80 ∧
    due {day:=some 8} .pair = .quotationMissing ∧
    due {source:=some (.special 1)} = .indexed ⟨x,.special 1,9⟩ ⟨7,1⟩ 70 ∧
    due {source:=some (.special 1)} .pair = .quotationMissing ∧
    due ⟨some (.special 1),some 8⟩ .pair = .indexed ⟨x,.special 1,8⟩ ⟨7,1⟩ 70 ∧
    fixing .fields x 9 {day:=some 8} {day:=some 7} = none ∧
    fixing .pair x 9 {day:=some 8} {source:=some (.special 1)} =
      some ⟨x,.special 1,8⟩ ∧
    quote .fields (.account 0) 9 10 {} {} price = none ∧
    quote .fields (.account 0) 9 10 {} {} (fun _ => some ⟨3,2⟩) =
      some (⟨.account 0,.official,9⟩,⟨3,2⟩,15) ∧
    quote .fields x 9 11 {} {} (fun _ => some ⟨3,2⟩) = none ∧
    quote .fields x 9 11 {} {} (fun _ => some ⟨3,0⟩) = none ∧
    quote .fields x 9 11 {} {} (fun _ => some ⟨0,1⟩) = none := by decide

def nominal := base (.equivalent x {} {}) 10 9

theorem payment :
    settlement .fields price native (entry 1 10 9) = none ∧
    settlement .fields price native (entry 2 10 9) = some (settle 10 10) ∧
    settlement .fields price nominal (entry 2 10 9) = none ∧
    settlement .fields price nominal (entry 1 90 9) = some (settle 90 90) ∧
    settlement .fields price nominal (entry 1 80 8) = none ∧
    settlement .fields price (within .no) (entry 2 10 9) = none ∧
    settlement .fields (fun _ => some ⟨1,1⟩) nominal (entry 2 10 9) = none ∧
    settlement .fields (fun _ => some ⟨1,1⟩) nominal (entry 1 10 9) = some (settle 10 10) := by
  repeat' first | apply And.intro | rfl

namespace Archive

def p43 (paid day outside : Nat) :=
  let c := base .domestic 100 day
  let amt := (amount (calculate .inRussia .fields (fun _ => some ⟨outside,1⟩) c)).getD 0
  (settle amt paid).openAmount

theorem no_other_fx (paid day outside : Nat) : p43 paid day outside = 100-paid := by rfl

def p44 (day published fixed privateSource : Nat) :=
  let a : Clause :=
    ⟨if privateSource == 1 then some (.special 4) else none,if fixed == 1 then some 8 else none⟩
  let t : Table := fun f =>
    match f.source with
    | .special k => some ⟨k,1⟩
    | .official => if published == 1 then some ⟨f.day-6,1⟩ else none
  amount (calculate .inRussia .fields t (base (.equivalent x {} a) 30 day))

def p45 (status n : Nat) :=
  let e := if status == 1 then Evidence.yes else if status == 2 then .no else .unknown
  let c := within e
  calculate .inRussia .fields price {c with n:=n,time:=⟨8,1⟩}



def legacy45 (later status n : Nat) :=
  match p45 status n with
  | .effective .. => some 2
  | .restricted .no =>
    if later == 1 && status == 2 then some 1 else none
  | _ => none

theorem contrast :
    p44 9 1 0 0 = some 90 ∧ p44 9 1 1 0 = some 60 ∧
    p44 9 0 1 0 = none ∧ p44 9 0 0 1 = some 120 ∧
    p45 0 30 = .restricted .unknown ∧ p45 2 30 = .restricted .no ∧
    p45 1 0 = .closed ∧ legacy45 0 2 30 = none ∧ legacy45 1 2 30 = some 1 ∧
    legacy45 1 1 30 = some 2 ∧ legacy45 1 2 0 = none := by decide

end Archive
end Dogma.Currency
