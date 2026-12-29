import Dogma.Solidarity




set_option autoImplicit false
namespace Dogma.Plural.JointDuty

structure Management where
  agent : Person
  company : Person
  loss : Key
  badFaith : Bool
  unreasonable : Bool
  causal : Bool
  deriving Repr, DecidableEq

def offending (f : File) (p : Person) (m : Management) :=
  m.agent == p && f.group.holders.ids == [m.company] && m.loss == f.key &&
    (m.badFaith || m.unreasonable) && m.causal

def director (f : File) (s : SideKind) (mts : List Management) :=
  s == .payers && f.basis == .corporate && f.group.payers.ids.length == 2 &&
    f.group.payers.ids.all (fun p => mts.any (offending f p))

theorem director_iff (f : File) (s : SideKind) (mts : List Management) :
    director f s mts = true ↔ s = .payers ∧ f.basis = .corporate ∧
      f.group.payers.ids.length = 2 ∧ ∀ p ∈ f.group.payers.ids,
      ∃ m ∈ mts, m.agent = p ∧ f.group.holders.ids = [m.company] ∧ m.loss = f.key ∧
        (m.badFaith = true ∨ m.unreasonable = true) ∧ m.causal = true := by
  simp [director,offending,List.any_eq_true,List.all_eq_true,and_assoc]

structure Lease where
  finance : Bool
  lessor : Person
  renter : Person
  supplier : Person
  deal : Deal
  qualityLoss : Option Key
  deriving Repr, DecidableEq

def buyer (f : File) (s : SideKind) (l : Lease) :=
  s == .holders && l.finance && l.deal == f.deal && l.qualityLoss == some f.key &&
    f.group.payers.ids == [l.supplier] && l.lessor != l.renter &&
    f.group.holders.ids.length == 2 && f.group.holders.member l.lessor &&
    f.group.holders.member l.renter

theorem buyer_iff (f : File) (s : SideKind) (l : Lease) :
    buyer f s l = true ↔ s = .holders ∧ l.finance = true ∧ l.deal = f.deal ∧
      l.qualityLoss = some f.key ∧ f.group.payers.ids = [l.supplier] ∧
      l.lessor ≠ l.renter ∧ f.group.holders.ids.length = 2 ∧
      l.lessor ∈ f.group.holders.ids ∧ l.renter ∈ f.group.holders.ids := by
  simp [buyer,Parties.member_iff,and_assoc]

def van (f : File) := f.object == .thing 9
def vehicle : File := {bothSides with object:=.thing 9,face:=1}
def part : File := {vehicle with object:=.right 9,face:=100}
def camper (f : File) (s : SideKind) := determined f s {indivisible:=van f}

theorem whole :
    camper vehicle .payers = true ∧ camper vehicle .holders = true ∧
    camper part .payers = false ∧ camper part .holders = false ∧
    camper {vehicle with group:=house.group} .holders = false ∧
    tryPart {indivisible:=true} 100 100 80 = false ∧
    tryPart {indivisible:=true} 100 100 100 = true := by decide

def brothers : File := money Parties.borrowers
def interest : File := {brothers with key:=8,face:=10}
def offer (b : Bool) : Clause := ⟨17,[7,8],.payers,b⟩
def loan (f : File) (a : Clause) := determined f .payers {agreed:=binds f .payers [a]}

theorem consent :
    loan brothers (offer false) = false ∧ loan interest (offer false) = false ∧
    loan brothers (offer true) = true ∧ loan interest (offer true) = true ∧
    loan interest {offer true with debts:=[7]} = false ∧
    loan brothers {offer true with side:=.holders} = false ∧
    loan brothers {offer true with deal:=16} = false ∧
    limit .externalBasis house .payers {} none 11 = some 50 ∧
    limit .externalBasis house .payers {} (some (Farm.tenant (.rights true))) 11 = some 30 ∧
    limit .externalBasis house .payers {agreed:=true} none 11 = some 100 ∧
    limit .externalBasis house .payers {agreed:=true} none 20 = none := by decide

def loss := {house with basis:=Ground.corporate}
def one : Management := ⟨10,20,7,false,true,true⟩
def other : Management := ⟨11,20,7,true,false,true⟩
def managers (ms : List Management) := determined loss .payers {statutory:=director loss .payers ms}
def finance : Lease := ⟨true,20,21,10,17,some 7⟩
def quality (l : Lease) := determined tractor .holders {statutory:=buyer tractor .holders l}

theorem legislation :
    managers [one,other] = true ∧ managers [one,one] = false ∧
    managers [one,{other with causal:=false}] = false ∧
    managers [one,{other with badFaith:=false}] = false ∧
    managers [one,{other with loss:=8}] = false ∧ quality finance = true ∧
    quality {finance with finance:=false} = false ∧ quality {finance with qualityLoss:=none} = false ∧
    quality {finance with supplier:=11} = false ∧ buyer tractor .payers finance = false := by decide

def assess (f : File) (s : SideKind) (v : Link) (ps : List Person) (except : Bool) :=
  determined f s {enterprise:=business v f s ps,displaced:=except}

theorem commercial :
    assess house .payers .transaction [20] false = true ∧
    assess house .payers .members [20] false = false ∧
    assess house .payers .transaction [20] true = false ∧
    assess house .payers .members [10,11] false = true ∧
    assess tractor .holders .transaction [10] false = true ∧
    assess tractor .holders .members [10] false = false ∧
    assess tractor .holders .members [20,21] false = true ∧
    assess tractor .holders .members [20,21] true = false ∧
    unresolved tractor .holders {enterprise:=true} .unknown = [true,false] ∧
    unresolved tractor .holders {enterprise:=true,statutory:=true} .unknown = [true,true] ∧
    unresolved tractor .holders {enterprise:=true} .conflict = [] := by decide

end Dogma.Plural.JointDuty
