import Dogma.OffsetLocalPayment
import Dogma.OffsetOriginalTests
import Dogma.OffsetEitherTests
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Dogma.Offset.Register.Audit.Catalog
set_option maxRecDepth 42000
namespace Trial
open Hearing.Examples
def debt (d n : Nat) (side : Bool) (k := 7) (day := 3) :=
  let c := money k n side day
  {c with b:={c.b with deal:=d}}
def a := debt 201 43 true
def b := debt 202 37 false
def c := debt 203 25 true
def free (f : Hearing.File) :=
  {f with d:={f.d with notice:={f.d.notice with what:={f.d.notice.what with received:=none}}}}
def act (l r : Claim) (n : Nat) (i := 32) :=
  free (LocalKey.Either.file l r ⟨1,0⟩ ⟨5,0⟩ i n)
def lot (u : Claim) (lawful := false) (early := false) : Entry where
  right:=Dates.Roles.title u
  born:=⟨1,0⟩
  statute:= if lawful then some (u.b,u.term) else none
  setting:=some {claim:=u.b,debtorBusiness:= !early,creditorBusiness:= !early,rules:=[],interestFreeLoan:=false}

def source (f : Hearing.File) (paper : Hearing.File) (extra : List Entry := []) : Source where
  entries := [lot f.d.active f.d.active.permittedEarly,lot f.d.passive false f.d.passive.permittedEarly]++extra
  acts := fun i => if i=f.d.notice.uid then some f else none
  copies := fun k => if k=132 then some ⟨f.d.notice.uid,f.d.notice.what⟩ else none
  sheets := fun k => if k=132 then some (Mandate.expected paper) else none

def received (f : Hearing.File) (n := 42) (pos := 1) (k := 132) (day := 5) : Event :=
  ⟨n,f.d.passive.b.deal,⟨day,pos⟩,.delivery k f.d.passive.b.creditor⟩

def sent (q : Bond) (n : Nat) (i := 41) (pos := 0) : Event :=
  ⟨i,q.deal,⟨5,pos⟩,.payment ⟨q.key,q.debtor,q.creditor,q.object,n⟩⟩

def ask (s : Source) (es : List Event) (ns := [id a.b,id b.b]) (v : Veto.Social := .either) :=
  balances s {} v es ⟨6,0⟩ ns
def simple (f : Hearing.File) (before : List Event := []) (after : List Event := []) :=
  ask (source f f) (before++[received f]++after)
def answered (m n : Amount) : Except Fault (List Report) :=
  .ok [((false,false),some (none,[some m,some n]))]
def q := act a b 22
def r := act a b 70
def flip := act b a 22
def no := answered (0,0,43) (0,0,37)
def part := answered (0,22,21) (0,22,15)
def full := answered (0,37,6) (0,37,0)

def refused (i : Key) (claim : Name) : Except Fault (List Report) :=
  .ok [((false,false),some (some (i,.recorded (.payment (number claim))),[none,none]))]
def actions (s : Source) (es : List Event) :=
  (review s {} .either es ⟨6,0⟩).map fun rows =>
    rows.map fun y => y.2.map fun z => z.1.lines.map Line.action

theorem payFirst :
    simple q=part ∧ simple flip=part ∧ simple r=full ∧ simple (act b a 70)=full ∧
    simple r [sent a.b 13]=answered (13,30,0) (0,30,7) ∧
    simple r [sent b.b 13]=answered (0,24,19) (13,24,0) ∧
    simple (act b a 70) [sent b.b 13]=answered (0,24,19) (13,24,0) ∧
    simple q [] [sent a.b 13 43 2]=answered (13,22,8) (0,22,15) ∧
    simple q [sent a.b 23]=answered (23,20,0) (0,20,17) ∧
    simple q [] [sent a.b 23 43 2]=refused 43 (201,7) ∧
    simple q [sent c.b 10]=refused 41 (203,7) ∧
    simple q [sent {a.b with debtor:=5} 2]=refused 41 (201,7) ∧
    simple q [sent {a.b with creditor:=9} 2]=refused 41 (201,7) ∧
    simple q [sent {a.b with object:=.money 5} 2]=refused 41 (201,7) ∧
    ask (source q q [lot c]) [sent c.b 4,received q] [id a.b,id b.b,id c.b]=
      .ok [((false,false),some (none,[some (0,22,21),some (0,22,15),some (4,0,21)]))] := by
  repeat' first | apply And.intro | rfl

def several (f g : Hearing.File) : Source :=
  let s := source f f
  let t := source g g
  {s with acts:=fun i => if i=f.d.notice.uid then s.acts i else t.acts i,
          copies:=fun i => if i=133 then t.copies 132 else s.copies i,
          sheets:=fun i => if i=133 then t.sheets 132 else s.sheets i}

def other := act b a 31 33
def joint := several q other
def andAgain := [received q,received q 43 2,received other 44 3 133]

theorem ordering :
    simple (act a a 1)=.error .duplicateName ∧
    ask (source q q [lot b]) [received q]=.error .duplicateName ∧
    ask (source q q) [received q,sent a.b 13 43 1]=.error .order ∧
    ask (source q q) [received q,sent a.b 13 43 0]=.error .order ∧
    simple q [] [received q 43 2]=part ∧
    ask joint andAgain=full ∧
    actions joint andAgain=.ok [some [.net 32 (serial a.b) (serial b.b) 22,.duplicate,
      .net 33 (serial b.b) (serial a.b) 15]] ∧
    ask joint (sent b.b 8 :: andAgain)=answered (0,29,14) (8,29,0) ∧
    balances joint {} .either andAgain ⟨5,2⟩ [(201,7),(202,7)]=part := by
  repeat' first | apply And.intro | rfl
end Trial
end Dogma.Offset.Register.Audit.Catalog
