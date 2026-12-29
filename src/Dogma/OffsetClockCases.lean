import Dogma.OffsetClockReport
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 37000
namespace Dogma.Offset.Clock.Days
open Revision Integrated Register

def t1 (d n : Nat) : Terms := {receipt:=⟨d,n⟩}
def prior (t : Terms) := [1,2,3].map (oldDay t)
def immediate (t : Terms) := [1,2,3].map fun d => on t (evening t d)
def original (d n : Nat) := {t1 d n with cashOrder:=2,postOrder:=3}

def high := {t1 2 1 with debt:=3,posted:=2,postDay:=2}
def missing := {t1 3 3 with known:=⟨3,4⟩}
def lateTitle := {t1 2 3 with available:=⟨3,2⟩}
def late := {t1 2 1 with postDay:=2}
def sameDay := {t1 2 3 with postDay:=2,postOrder:=3}
def chart (d n : Nat) := Clock.compare (t1 d n)

def usual : List (Option (Nat × Nat × Nat × Nat)) :=
  [some (2,0,0,0),some (1,1,0,0),some (0,1,1,0)]

theorem entries :
    prior (t1 1 3)=usual ∧ prior (t1 2 3)=usual ∧ prior (t1 3 3)=usual ∧
    prior (t1 4 3)=[some (2,0,0,0),some (1,1,0,0),none] ∧
    prior lateTitle=usual ∧
    immediate (t1 1 3)=[some (0,0,2,2,none),
      some (0,0,2,2,some (2,.recorded (.payment 17))),some (0,0,2,2,some (2,.recorded (.payment 17)))] ∧
    immediate (t1 2 3)=[some (2,0,0,0,none),some (0,1,1,1,none),some (0,1,1,1,none)] ∧
    immediate (t1 3 3)=[some (2,0,0,0,none),some (1,1,0,0,none),some (0,1,1,1,none)] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem when :
    chart 1 1=.outside [.receivedBeforeSent] ∧ chart 1 3=.differs ∧
    chart 2 1=.differs ∧ chart 2 2=.collision ∧ chart 2 3=.differs ∧
    chart 3 2=.sameDays ∧ chart 3 3=.sameInstants ∧ chart 3 4=.undemonstrated [3] ∧
    Clock.compare high=.sameDays ∧ Clock.compare late=.differs ∧ Clock.compare sameDay=.sameDays ∧
    Clock.compare missing=.undemonstrated [3] ∧ Clock.compare lateTitle=.outside [.rightUnavailable] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem slots :
    Clock.compare (original 1 3)=.differs ∧ Clock.compare (original 2 3)=.collision ∧
    Clock.compare (original 3 3)=.sameDays ∧ Clock.compare (original 3 4)=.sameInstants ∧
    on high ⟨2,1⟩=some (1,0,2,2,none) ∧ on high ⟨2,2⟩=some (0,1,2,2,none) ∧
    postedAt high ⟨2,1⟩=(3,0,0,0,none) ∧ postedAt high ⟨2,2⟩=(2,1,0,0,none) ∧
    on (t1 2 2) ⟨2,2⟩=none := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem realize : Regular high ∧ Shared high ∧ ¬Sync high ∧
    Regular (t1 3 3) ∧ Shared (t1 3 3) ∧ Sync (t1 3 3) := by
  have a : Regular high := (applies _).mp rfl
  have b : Regular (t1 3 3) := (applies _).mp rfl
  exact ⟨a,(copied _ a).mp rfl,by unfold Sync;decide,b,(copied _ b).mp rfl,rfl⟩

theorem notEmpty (d n) (v : (t1 d n).receipt=⟨3,3⟩) :
    Complete (t1 d n) ∧ Regular (t1 d n) := by
  change (Moment.mk d n)=⟨3,3⟩ at v
  cases v
  exact ⟨(settled _).mp rfl,(applies _).mp rfl⟩
end Dogma.Offset.Clock.Days
