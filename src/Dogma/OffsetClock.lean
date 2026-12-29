import Dogma.OffsetFiles
import Dogma.OffsetDetailed
import EqBLedger
set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Dogma.Offset.Clock
open Revision Integrated Register



def fromLife (e : Life.Event) : Moment := ⟨e.day,e.order+1⟩
def paper (x : Moment) : Obligations.Surety.Moment := ⟨x.day,x.pos⟩

theorem sameInstant (e) : paper (fromLife e)=Compare.A.atEvent e := rfl
theorem sameOrder (e f) : (fromLife e).earlier (fromLife f)=Life.before e f := by
  apply Bool.eq_iff_iff.mpr
  rw [Moment.before_iff]
  simp [fromLife,Life.before,Nat.succ_lt_succ_iff]

theorem throughEvent (x e) :
    x.through (fromLife e)=true ↔ (Compare.A.atEvent e).before (paper x)=false := by
  rw [←sameInstant,Moment.through_iff]
  simp [paper,Obligations.Surety.Moment.before]
  omega

structure Terms where
  debt : Nat := 2
  face : Nat := 2
  asks : Nat := 2
  amount : Nat := 1
  posted : Nat := 1
  receipt : Moment
  sent : Moment := ⟨1,2⟩
  available : Moment := ⟨1,1⟩
  known : Moment := ⟨1,2⟩
  cashDay : Nat := 2
  cashOrder : Nat := 1
  postDay : Nat := 3
  postOrder : Nat := 2
  deriving Repr,DecidableEq

def start : Life.Event := ⟨1,17,1,1,.opened⟩
def payment (t : Terms) : Life.Event := ⟨2,17,t.cashDay,t.cashOrder,.paid 2 1 2 t.amount⟩
def booking (t : Terms) : Life.Event := ⟨3,17,t.postDay,t.postOrder,.offsetApplied 2 t.posted⟩

def docs (t : Terms) : Notice.File :=
  {titles:=fun k => if k=18 then some ⟨2,t.face,paper t.available⟩ else none
   statements:=fun k => if k=8 then some ⟨18,2,t.asks,some (paper t.receipt),paper t.known,
     some true,some true,some true,some true,some true⟩ else none
   ref:=fun k => if k=3 then some 8 else none}

def history (t : Terms) (day : Nat) : Life.Model.Input :=
  ⟨⟨⟨17,1,2,3,4,t.debt,true⟩,day,[start,payment t,booking t]⟩,some day,Notice.Tests.rules⟩

def old (t : Terms) (day : Nat) := Public.Exhibits.entry (history t day) (docs t)

def oldDay (t : Terms) (day : Nat) :=
  (Integrated.evaluate (old t day) journal).toOption.map fun z =>
    let b := z.answer.principal.book
    (b.remaining,b.cash,b.offset,b.excess)

def notified (t : Terms) : Hearing.File :=
  let a := {Hearing.Examples.money 18 t.face false 1 with term:=.demand}
  let b := {Hearing.Examples.money 17 t.debt true 1 with term:=.demand}
  {d:=⟨b,a,⟨8,17,t.sent,⟨2,1,18,17,t.asks,none⟩⟩,none⟩
   bornActive:=t.available,bornPassive:=fromLife start}

def registry (t : Terms) : Registry :=
  let f := notified t
  {rights:=fun k => if k=17 then some f.d.passive else if k=18 then some f.d.active else none
   born:=fun k => if k=17 then some f.bornPassive else if k=18 then some f.bornActive else none
   acts:=fun k => if k=8 then some f else none
   copies:=fun k => if k=108 then some ⟨8,f.d.notice.what⟩ else none}

def delivery (t : Terms) : Event := ⟨3,17,t.receipt,.delivery 108 1⟩
def transfer (t : Terms) : Event :=
  ⟨2,17,fromLife (payment t),.payment ⟨17,2,1,.money 9,t.amount⟩⟩

def tape (t : Terms) :=
  if t.receipt.earlier (fromLife (payment t)) then [delivery t,transfer t]
  else [transfer t,delivery t]

def cabinet (t : Terms) := Audit.Copies.grounded (fun _ => some (Audit.Mandate.expected (notified t)))

def now (t : Terms) (d : Moment) :=
  Audit.explainAll (cabinet t) (registry t) {} (tape t) d

def on (t : Terms) (d : Moment) :=
  (now t d).map fun z => (room z.ledger (notified t).d.passive,z.ledger.money 17,
    z.ledger.offset 17,z.ledger.offset 18,z.failure)

def lastPos (t : Terms) :=
  max t.receipt.pos (max (fromLife (payment t)).pos (fromLife (booking t)).pos)
def evening (t : Terms) (day : Nat) : Moment := ⟨day,lastPos t⟩

theorem evening_iff (t day x) (le : Moment.pos x≤lastPos t) :
    x.through (evening t day)=true ↔ x.day≤day := by
  rw [Moment.through_iff];simp [evening,le];omega
end Dogma.Offset.Clock
