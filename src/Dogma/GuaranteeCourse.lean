import Dogma.GuaranteeRegister




set_option autoImplicit false
namespace Dogma.Guarantee.Course
open Guarantee.Call Guarantee.Pause Guarantee.Ledger
open Obligations.IndependentGuarantee

def document : Undertaking := {bank400 with last:=10}
def halt : Suspension := ⟨⟨9,2⟩,1,none,[⟨.trigger,false,⟨9,1⟩,some true,some false⟩]⟩
def time (m : Time) : Moment := ⟨m.day,m.withinDay⟩
def inspection (f : Request) (p : Rule) (cut : Moment) :=
  match Call.book p 10 f cut.day with
  | .ok (.complete filed received) =>
    let x := time filed
    let first := time received
    if first.earlier halt.start && x.through first && first.through cut &&
        x.through cut && paperwork document p f && f.main.demand==8 && f.requested==100 &&
        granted .enumerated .now halt then some (x,first)
    else none
  | _ => none



def safe (k : Key) (whenFiled cut : Moment) (xs : History) :=
  xs.all (fun e => !applyTo bank k cut e || whenFiled.through e.time)
theorem safe_iff (k d t xs) : safe k d t xs=true ↔
    ∀ e ∈ xs, applyTo bank k t e=true → d.through e.time=true := by
  simp [safe,List.all_eq_true]
  constructor
  · intro h e m a
    simpa [a] using h e m
  · intro h e m
    cases u : applyTo bank k t e
    · exact Or.inl rfl
    · exact Or.inr (h e m u)



def collect (v : Effect) (p : Rule) (f : Request) (cut : Moment) (xs : History) : Option Result := do
  let (d,arrival) ← inspection f p cut
  if !(safe 8 d cut xs) then none else
    let z ← Register.discharge document p 400 f [] cut xs
    let fileCase := EndCase.mk ⟨false,false,⟨10,9⟩,d⟩ ⟨arrival.day+5,9⟩ arrival
      (resume halt) z.onDemand 0
    if !halt.start.through cut then none else some (after fileCase cut v .discovered)

def run (v : Effect) (t : Moment) (xs : History) := collect v receive (arrive 9 1) t xs
def first := money 1 11 2 8 40
def second := money 2 11 3 8 60

theorem sequence :
    run .submitted ⟨10,1⟩ [first,second]=some .wait ∧
    run .submitted ⟨11,0⟩ [first,second]=some (.pay 100) ∧
    run .submitted ⟨11,2⟩ [first,second]=some (.pay 60) ∧
    run .submitted ⟨11,3⟩ [first,second]=some .paid ∧
    run .extinguished ⟨11,0⟩ [first,second]=some .ceased ∧
    run .submitted ⟨11,2⟩ [{first with what:={first.what with received:=false}}]=some (.pay 100) ∧
    run .submitted ⟨11,2⟩ [{first with what:={first.what with beneficiary:=9}}]=some (.pay 100) ∧
    run .submitted ⟨11,2⟩ [{first with what:={first.what with call:=9}}]=none ∧
    run .submitted ⟨11,2⟩ [first,first]=none ∧
    run .submitted ⟨11,2⟩ [money 1 9 0 8 40]=none ∧
    run .submitted ⟨11,2⟩ [money 1 9 3 8 40]=some (.pay 60) ∧
    collect .submitted receive file ⟨11,2⟩ [first]=none ∧
    run .submitted ⟨11,3⟩ [money 1 8 1 7 360,second]=none ∧
    run .submitted ⟨11,2⟩ [money 1 8 1 7 360,second]=none := by
  repeat' first | apply And.intro | rfl
def separate : Request := {file with requested:=360,main:={sheet with demand:=7,sent:=⟨8,0⟩,delivery:=.received ⟨8,1⟩}}
def earlier := money 10 8 2 7 360
def account (others : List Request) (xs : History) :=
  Register.discharge document receive 400 (arrive 9 1) others ⟨11,3⟩ xs
theorem multiple :
    Register.discharge document receive 400 {arrive 9 1 with requested:=401} [] ⟨11,3⟩ []=none ∧
    Register.discharge document receive 400 {arrive 9 1 with requested:=400} [] ⟨11,3⟩ []=some ⟨400,400,400⟩ ∧
    account [{separate with requested:=401}] [earlier]=none ∧
    Ledger.balance document 8 400 100 ⟨11,3⟩ [earlier]=some ⟨400,40,40⟩ ∧
    account [] [earlier]=none ∧ account [separate] [earlier]=some ⟨400,40,40⟩ ∧
    account [separate] [{earlier with time:=⟨8,0⟩}]=none ∧
    account [separate] [{earlier with time:=⟨8,1⟩}]=none ∧
    account [separate] [earlier,first]=some ⟨400,0,0⟩ ∧
    account [separate] [earlier,second]=none ∧
    account [separate] [earlier,{first with uid:=10}]=none ∧
    account [separate,separate] [earlier]=none ∧
    account [{separate with requested:=359}] [earlier]=none ∧
    account [{separate with subject:=.bonds 1}] [earlier]=none ∧
    account [{separate with main:={separate.main with fromParty:=2}}] [earlier]=none ∧
    account [separate] [{earlier with what:={earlier.what with beneficiary:=7}}]=some ⟨400,400,100⟩ ∧
    account [] [first,second]=some ⟨400,300,0⟩ ∧
    account [] [first,{second with what:={second.what with units:=61}}]=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Guarantee.Course
