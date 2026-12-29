import Dogma.AfterClaimCourt
import Dogma.GuaranteeDefaultTests





set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 32000

namespace Dogma.Guarantee.AfterClaim.Tests
open BankNegative (Book Entry received spent quota paidElsewhere timelyPaid)
open Ceiling.Delay.Trial (x seal)
open Ledger (money)

def due : Review.Dates := ⟨12,16⟩
def last : Moment := ⟨16,9⟩
def late : Moment := ⟨17,1⟩
def pay : Moment := ⟨18,1⟩
def deny : Moment := ⟨18,2⟩
def plus : Moment := ⟨18,3⟩
def force : Moment := ⟨18,4⟩
def old : Entry :=
  ⟨{x.request with main:={x.request.main with demand:=9},requested:=60},
   x.stamps.map (fun a => {a with demand:=9}), ⟨5,9,3,⟨14,1⟩,true⟩⟩
def first := money 101 15 2 9 60
def part (n : Nat) := money 102 18 1 8 n
def post (n : Nat) := money 103 18 3 8 n
def book (ok : Bool) (d : Moment) (es : Ledger.History) : Book :=
  ⟨{x with request:={x.request with requested:=40},chosen:=⟨5,8,3,d,ok⟩,
           paid:=first::es},some old⟩
def file (n : Nat) := book false deny [part 38,post n]
def write (b : Book) (q : Price) : Book :=
  {b with x:={b.x with d:={b.x.d with text:={b.x.d.text with quantity:=q}}}}
def sum : Price := .add (.fixed 60) (.fixed 40)
def formula (b : Book) : Book := {b with x:=seal (write b sum).x}
def series (n : Nat) := formula (file n)
def main := series 1
def ask (m : Moment) (n : Nat) : Ceiling.Delay.Demand := ⟨m,5,8,1,3,.money 1,n⟩
def sue (b : Book) (t : Moment) (r : Reading := .arrears) :=
  claim b t .different .common r
def check (b : Book) (t : Moment) := inspect b t .different .common
def act : Ceiling.Delay.Judgment := ⟨ask pay 2,plus,.yes,2⟩
def enforce (b : Book) (t : Moment) (q := act) := collect b t .different .common .arrears q



theorem previous :
    BankNegative.register (file 1) pay=some ⟨100,2,2⟩ ∧
    BankNegative.After.claim (file 1) pay .different=none ∧
    BankNegative.After.claim (file 1) deny .different=some (ask deny 2) ∧
    BankNegative.register main deny=none ∧
    BankNegative.After.claim main deny .different=none ∧
    sue (file 1) pay=some (ask pay 2) ∧
    sue main pay=some (ask pay 2) := by
  repeat' first | apply And.intro | rfl

theorem original :
    (Ceiling.Delay.paper main.x).text.quantity=some sum ∧
    Settlement.resolve silent 18 main.x.d.text.quantity=some 100 ∧
    Review.arrived main.x.request=some ⟨11,1⟩ ∧
    examine main.x pay .different=some due ∧
    received main.x pay=38 ∧ paidElsewhere main pay=60 ∧
    spent main.x pay=98 ∧ quota main=40 ∧ timelyPaid main pay due=0 ∧
    debit main pay .different=some (due,2) ∧
    debit (BankNegative.reverse main.x old) pay .different=some (due,0) := by
  repeat' first | apply And.intro | rfl

theorem facts : Facts main pay .different due 2 := (debit_iff ..).mp rfl

theorem actual :
    Certificate.Verified (Ceiling.Delay.paper main.x) 3 main.x.marks .yes ∧
    (∀ f d, Settlement.amount f d main.x.d.text.quantity=100) ∧
    spent main.x pay+2+0≤100 :=
  ⟨(certified facts).1,(certified facts).2.2,
    combined (x:=main.x) (p:=old) facts
      ((debit_iff (BankNegative.reverse main.x old) pay .different due 0).mp rfl)⟩

theorem course :
    check main last=some ⟨due,40,false,false⟩ ∧ sue main last=none ∧
    check main late=some ⟨due,40,false,true⟩ ∧ sue main late=some (ask late 40) ∧
    sue main ⟨18,0⟩=some (ask ⟨18,0⟩ 40) ∧
    seen main pay false=false ∧ seen main pay true=false ∧
    check main pay=some ⟨due,2,false,true⟩ ∧ sue main pay=some (ask pay 2) ∧
    seen main deny false=true ∧ check main deny=some ⟨due,2,true,true⟩ ∧
    sue main deny=some (ask deny 2) ∧ sue main plus=some (ask plus 1) := by
  repeat' first | apply And.intro | rfl


theorem exactAction (p : Ceiling.Delay.Demand) :
    Action main pay .different .common .arrears p ↔ p=ask pay 2 := by
  rw [←claim_iff]
  have h : claim main pay .different .common .arrears=some (ask pay 2) := rfl
  rw [h,Option.some.injEq,eq_comm]


theorem noDecisionNeeded :
    ¬ (∀ (b : Book) (t : Moment) (p : Ceiling.Delay.Demand),
      Action b t .different .common .arrears p → ∃ yes, Seen b t yes) := by
  intro bad
  obtain ⟨yes,h⟩ := bad main pay (ask pay 2) ((exactAction _).mpr rfl)
  have k : main.x.chosen.made.through pay=false := rfl
  exact Bool.noConfusion (k.symm.trans h.2.2.2.2.1)



theorem anyDecision (d : Review.Parcel.Decision) :
    sue {main with x:={main.x with chosen:=d}} pay=some (ask pay 2) :=
  (independent main pay .different .common d).trans ((claim_iff ..).mpr ((exactAction _).mpr rfl))

def early (yes : Bool) := formula (book yes ⟨15,3⟩ [])

theorem alternatives :
    sue main pay .either=some (ask pay 2) ∧ sue main pay .requireDenial=none ∧
    sue main deny .requireDenial=some (ask deny 2) ∧ sue main deny .approved=none ∧
    sue (early true) late .approved=some (ask late 40) ∧
    sue (early true) late .requireDenial=none ∧ sue (early true) late=some (ask late 40) ∧
    check (early false) last=some ⟨due,40,true,false⟩ ∧
    sue (early false) last=none ∧ sue (early false) last .either=some (ask last 40) ∧
    inspect main pay .different .reviewOnly=none ∧
    claim main pay .different .reviewOnly .arrears=none := by
  repeat' first | apply And.intro | rfl



def addOne (n : Nat) := book false deny [part n,post 1]
theorem changed :
    sue (file 1) pay=some (ask pay 2) ∧
    sue (addOne 39) pay=some (ask pay 1) ∧
    BankNegative.After.claim (addOne 39) pay .different=none ∧
    BankNegative.After.claim (addOne 39) deny .different=some (ask deny 1) ∧
    sue (formula (addOne 39)) pay=some (ask pay 1) ∧
    sue (formula (addOne 39)) deny=some (ask deny 1) ∧
    check (formula (addOne 39)) plus=some ⟨due,0,true,true⟩ ∧
    sue (formula (addOne 39)) plus=none := by
  repeat' first | apply And.intro | rfl

def settled (t : Moment) :=
  formula (book false deny [{part 40 with time:=t}])
def timely := formula (book true ⟨15,3⟩ [{part 40 with time:=last}])

theorem limits :
    check (settled last) deny=some ⟨due,0,false,false⟩ ∧
    check (settled late) deny=some ⟨due,0,false,true⟩ ∧
    check (settled pay) pay=some ⟨due,0,false,true⟩ ∧
    seen (settled pay) deny false=true ∧ check (settled pay) deny=some ⟨due,0,false,true⟩ ∧
    sue (settled pay) deny .either=none ∧
    spent timely.x deny=100 ∧ check timely deny=some ⟨due,0,false,false⟩ ∧
    check (BankNegative.reverse timely.x old) deny=some ⟨due,0,false,false⟩ := by
  repeat' first | apply And.intro | rfl

theorem timelyPair (d : BankNegative.Terms) :
    (check timely deny).bind (fun s => BankNegative.extra timely deny s d)=some BankNegative.zero ∧
    (check (BankNegative.reverse timely.x old) deny).bind
      (fun s => BankNegative.extra (BankNegative.reverse timely.x old) deny s d)=some BankNegative.zero := by
  constructor <;> rfl

theorem atCourt :
    BankNegative.After.execution (file 1) force .different act=none ∧
    enforce main deny=none ∧ enforce main plus=some 1 ∧ enforce main force=some 1 ∧
    enforce (series 2) plus=some 0 ∧ sue (series 2) plus=none ∧
    sue (series 3) deny=some (ask deny 2) ∧ check (series 3) plus=none ∧
    enforce (series 3) plus=none ∧
    enforce main force {act with suit:={act.suit with respondent:=2}}=none ∧
    enforce main force {act with suit:={act.suit with original:=9}}=none ∧
    enforce main force {act with awarded:=3}=none ∧
    enforce main force {act with inForce:=.unknown}=none := by
  repeat' first | apply And.intro | rfl

theorem once :
    1+spent main.x plus≤100 ∧ 1+received main.x plus=40 ∧
    1+(received main.x plus-received main.x pay)=2 ∧ 1≤2 := by
  have h : collect main plus .different .common .arrears act=some 1 := rfl
  exact recovers h



def edit (f : Ceiling.Delay.Case → Ceiling.Delay.Case) : Book := {main with x:=f main.x}
def unconfirmed := write (file 1) sum
def variableSum : Book :=
  let b := write (file 1) (.fromDay 19 sum (.fixed 120))
  {b with x:=seal b.x}
def tampered (e : Item Ledger.Payment) := edit fun y => {y with paid:=[first,e,post 1]}
def collision := edit fun y => {y with chosen:={y.chosen with made:=pay}}
def foreignDecision := edit fun y => {y with chosen:={y.chosen with demand:=9}}
def shifted := edit fun y => seal {y with days:=some 8}
def over := edit fun y => {y with request:={y.request with requested:=100}}
def renamed (k : Key) := tampered {part 38 with what:={(part 38).what with call:=k}}

theorem tryToBreak :
    Settlement.resolve silent 18 unconfirmed.x.d.text.quantity=some 100 ∧
    check unconfirmed pay=none ∧ check (edit fun y => {y with marks:=[]}) pay=none ∧
    Ceiling.Delay.active variableSum.x pay=true ∧ check variableSum pay=none ∧
    check (edit fun y => {y with face:=101}) pay=none ∧
    check (edit fun y => {y with stamps:=[Review.old]}) pay=none ∧
    check (edit fun y => {y with noPause:=.unknown}) pay=none ∧
    check (edit fun y => {y with closed:=.unknown}) pay=none ∧
    check (edit fun y => {y with linked:=12}) pay=none ∧
    check (edit fun y => {y with request:={y.request with form:=.oral}}) pay=none ∧
    check main ⟨21,1⟩=none ∧
    check shifted pay=some ⟨⟨12,19⟩,2,false,false⟩ ∧ sue shifted pay=none := by
  repeat' first | apply And.intro | rfl

theorem cashTests :
    sue (tampered {part 38 with what:={(part 38).what with beneficiary:=2}}) pay=some (ask pay 40) ∧
    sue (tampered {part 38 with what:={(part 38).what with received:=false}}) pay=some (ask pay 40) ∧
    check (renamed 9) pay=none ∧ check (renamed 77) pay=none ∧
    check (tampered {part 38 with uid:=101}) pay=none ∧
    check (tampered {part 38 with time:=⟨11,1⟩}) pay=none ∧
    check (edit fun y => {y with paid:=[first,post 1,part 38]}) plus=none ∧
    quota over=40 ∧ sue over pay=some (ask pay 2) ∧
    check (edit fun y => {y with request:={y.request with requested:=101}}) pay=none ∧
    check (edit fun y => {y with paid:=[first,part 38,{post 1 with uid:=102}]}) pay=
      some ⟨due,2,false,true⟩ ∧
    check (edit fun y => {y with paid:=[first,part 38,{post 1 with uid:=102}]}) plus=none := by
  repeat' first | apply And.intro | rfl

theorem separateEvents :
    seen foreignDecision deny false=false ∧ sue foreignDecision deny=some (ask deny 2) ∧
    sue foreignDecision deny .requireDenial=none ∧
    seen collision pay false=true ∧ ordered collision pay false=false ∧
    sue collision pay .requireDenial=none ∧ sue collision pay=some (ask pay 2) ∧
    BankNegative.After.claim (file 1) deny .different=sue (file 1) deny .either := by
  repeat' first | apply And.intro | rfl


def short := tampered {part 38 with time:=last}

theorem underpaid :
    timelyPaid short late due=38 ∧
    check short last=some ⟨due,2,false,false⟩ ∧ check short late=some ⟨due,2,false,true⟩ ∧
    sue short last=none ∧ sue short late=some (ask late 2) ∧
    seen short late false=false := by
  repeat' first | apply And.intro | rfl

end Dogma.Guarantee.AfterClaim.Tests
