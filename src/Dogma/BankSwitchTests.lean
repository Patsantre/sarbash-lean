import Dogma.BankPosting

set_option autoImplicit false
namespace Dogma.Venue.Bank.Checks
open Maintenance.Periods (visible Wire)

def beside := {b with site:=33}
def moved := {move with following:=via [beside], newSite:=33}
def switchTo (x : Service) := {papers with opened:={papers.opened with what:=x}}
def bill := extra 10 10
def nowAt : Moment := ⟨10,0⟩

theorem sameStreet :
    changed .quote moved nowAt=false ∧
    risk .quote moved nowAt bill=none ∧
    cost .quote moved nowAt bill=none ∧
    documented moved nowAt bill failure (switchTo beside)=true ∧
    expense moved nowAt bill failure (switchTo beside)=some (20,10,10) ∧
    expense moved nowAt bill {failure with noRefund:=false,insolventCause:=false}
      (switchTo beside)=some (20,10,10) ∧
    documented moved nowAt bill {failure with noRefund:=false} (switchTo beside)=false ∧
    documented moved nowAt bill {failure with insolventCause:=false} (switchTo beside)=false ∧
    documented moved nowAt (extra 10 0) failure (switchTo beside)=true ∧
    expense moved nowAt (extra 10 0) failure (switchTo beside)=none := by
  repeat' first | apply And.intro | rfl

def misdirect (p : Posting) :=
  documented moved nowAt bill {failure with record:={failure.record with what:=p}} (switchTo beside)

theorem instructions :
    misdirect failure.record.what=true ∧ misdirect posting=false ∧
    misdirect {failure.record.what with payer:=11}=false ∧
    misdirect {failure.record.what with beneficiary:=21}=false ∧
    misdirect {failure.record.what with claim:=8}=false ∧
    misdirect {failure.record.what with toBank:=200}=false ∧
    misdirect {failure.record.what with amount:=0}=false ∧
    documented moved nowAt bill {failure with knows:=true} (switchTo beside)=false ∧
    expense moved nowAt bill {failure with knows:=true} (switchTo beside)=none ∧
    documented moved ⟨9,0⟩ bill failure (switchTo beside)=false ∧
    documented move nowAt bill failure papers=true ∧
    documented {move with following:=via [{a with site:=34,clientAccount:=121}]} nowAt
      bill failure (switchTo {a with site:=34,clientAccount:=121})=false := by
  repeat' first | apply And.intro | rfl

def event : Wire := ⟨posting,⟨3,1⟩,⟨4,1⟩,120⟩
def clash := {a with bankAccount:=120}
def wrong := {event with book:={posting with toAccount:=120}}
def time : Moment := ⟨3,1⟩

theorem separate :
    visible .bankEntry h a event time=some 100 ∧ visible .clientEntry h a event time=some 0 ∧
    visible .clientEntry h a event ⟨4,1⟩=some 100 ∧
    visible .bankEntry h a {event with bankTime:=⟨2,0⟩} time=none ∧
    visible .bankEntry (via [clash]) clash wrong time=none ∧
    visible .clientEntry (via [clash]) clash wrong time=none ∧
    bankBook (via [clash]) clash wrong.book=false ∧ byChoice (via [clash]) clash wrong.book=none ∧
    byChoice (via [a,{a with clientAccount:=110,bankAccount:=111}]) a posting=none ∧
    byChoice (via [a,{b with clientAccount:=110}]) a posting=some 20 := by
  repeat' first | apply And.intro | rfl

def deny (x : Case) := {x with claim:={x.claim with conduct:=.abstain}}
def stopped := {move with before:=deny h,following:=deny move.following}
def cashStop : Move := ⟨deny pay,deny (setAddress pay 22),21,22,⟨8,1⟩,20,none⟩

theorem noTransfer :
    place (deny pay)=[] ∧ place (deny h)=[] ∧
    place {deny h with category:=.residual}=[11] ∧
    byChoice (deny h) a posting=none ∧ visible .bankEntry (deny h) a event time=none ∧
    documented stopped nowAt bill failure papers=false ∧
    expense stopped nowAt bill failure papers=none ∧
    risk .quote cashStop nowAt bill=none ∧ cost .quote cashStop nowAt bill=none ∧
    place (deny delivered)=[] := by
  repeat' first | apply And.intro | rfl

def recycled := {a with bankAccount:=120,clientAccount:=125}
def withNew := {moved with following:=via [beside,recycled]}
def otherBank := {beside with bankAccount:=120}
def stillOk := {moved with following:=via [otherBank]}
def attempt (id bankNum : Nat) : Item Wire :=
  ⟨id,17,⟨9,2⟩,⟨{posting with toBank:=bankNum,toAccount:=120},⟨9,2⟩,⟨9,3⟩,if bankNum=100 then 125 else 220⟩⟩
def surfaced (id : Nat) (v : Maintenance.Periods.Point) (cut : Moment) :=
  posted v stillOk cut bill failure (switchTo otherBank) otherBank (attempt id 200)

theorem differentRecords :
    byChoice withNew.following recycled failure.record.what=some 20 ∧
    visible .bankEntry withNew.following recycled (attempt 55 100).what nowAt=some 100 ∧
    stable withNew=false ∧ documented withNew nowAt bill failure (switchTo beside)=false ∧
    expense withNew nowAt bill failure (switchTo beside)=none ∧
    posted .bankEntry withNew nowAt bill failure (switchTo beside) recycled (attempt 56 100)=none ∧
    documented stillOk nowAt bill failure (switchTo otherBank)=true ∧
    surfaced 55 .bankEntry nowAt=none ∧ surfaced 56 .bankEntry ⟨9,2⟩=some 100 ∧
    surfaced 56 .clientEntry ⟨9,2⟩=some 0 ∧ surfaced 56 .clientEntry ⟨9,3⟩=some 100 ∧
    posted .bankEntry stillOk nowAt bill failure (switchTo otherBank) otherBank
      {attempt 56 200 with deal:=18}=none ∧
    posted .bankEntry stillOk nowAt bill failure (switchTo otherBank) otherBank
      {attempt 56 200 with time:=⟨9,1⟩}=none := by
  repeat' first | apply And.intro | rfl

def parallel := {otherBank with clientAccount:=221}
def branches := {moved with following:=via [otherBank,parallel]}
def choose (b : Service) (client : Nat) :=
  let p := attempt 56 200
  posted .clientEntry branches nowAt bill failure (switchTo otherBank) b
    {p with what:={p.what with clientAccount:=client}}

theorem twoAccounts :
    choose otherBank 220=some 100 ∧ choose parallel 220=none ∧
    choose otherBank 221=none ∧ choose parallel 221=some 100 ∧
    choose parallel 120=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Venue.Bank.Checks
