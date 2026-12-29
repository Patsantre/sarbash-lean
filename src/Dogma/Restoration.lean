import Dogma.DepositExit
import Dogma.NoticeCut

set_option autoImplicit false
namespace Dogma.Deposit
open Forgiveness
open Mercy.Notice

def gives : Forgiveness.Finding → Evidence
  | .pending _ => .unknown
  | .discharged _ => .yes
  | _ => .no

def jointKeys (d : Contribution) (xs : Tape) (letter : Forgiveness.File) :=
  movements d xs ++ (letter.message.uid :: letter.mailed.map Item.uid)



def aliveAtEntry (f : Deposit.File) (letter : Forgiveness.File) (ends : Bool) :=
  !ends || letter.delivery.any (fun arrived => f.date.earlier arrived)

theorem aliveAtEntry_iff (f letter ends) :
    aliveAtEntry f letter ends=true ↔
      ends=false ∨ ∃ arrived, letter.delivery=some arrived ∧ f.date.earlier arrived=true := by
  cases h : letter.delivery <;> simp [aliveAtEntry,h,Option.any]

def possible (f : Deposit.File) (d : Contribution) (xs : Tape) (t : Moment)
    (letter : Forgiveness.File) (received blocked : Bool) (changed : Option Nat) :=
  if EventKeys.distinct (jointKeys d xs letter) &&
      f.context.visit.claim.born.through letter.message.time then
  match check f d xs t, readAt .throughEnd f.debt letter t with
  | some p,some v => ((gives v).options.filter (aliveAtEntry f letter)).map (fun b => after f p false b received blocked changed)
  | _,_ => []
  else []

theorem possible_iff (f : Deposit.File) (d : Contribution) (xs : Tape) (t : Moment)
    (letter : Forgiveness.File) (received blocked : Bool) (changed : Option Nat) (a : Balance) :
    a ∈ possible f d xs t letter received blocked changed ↔
      EventKeys.Unique (jointKeys d xs letter) ∧
      f.context.visit.claim.born.through letter.message.time = true ∧
      ∃ p v, Accounted f d xs t p ∧ readAt .throughEnd f.debt letter t = some v ∧
       ∃ b, (gives v).allows b = true ∧ aliveAtEntry f letter b=true ∧
          after f p false b received blocked changed = a := by
  simp only [possible,← check_iff,← EventKeys.distinct_iff]
  split
  case inr h =>
    rw [Bool.and_eq_true] at h
    simp only [List.not_mem_nil, false_iff]
    exact fun k => h ⟨k.1,k.2.1⟩
  next h =>
  rw [Bool.and_eq_true] at h
  rw [and_iff_right h.1,and_iff_right h.2]
  cases check f d xs t <;> cases readAt .throughEnd f.debt letter t <;>
    simp [List.mem_map,List.mem_filter,Evidence.option_iff,and_assoc]

structure ReturnLink where
  refusal : Key
  withdrawal : Key
  sameBasis : Bool

def following (f : Deposit.File) (d : Contribution) (xs : Tape) (t : Moment)
    (s : Sale) (l : ReturnLink) :=
  apartmentBalance f d xs t s == some ⟨.left,0,false⟩ && l.sameBasis &&
    s.refusal.any (fun r => r.uid==l.refusal && (payments (part xs t)).any
      (fun e => e.uid==l.withdrawal && r.time.earlier e.time))

theorem following_iff (f d xs t s l) : following f d xs t s l=true ↔
    EventKeys.Unique (currentKeys d xs t s) ∧ Accounted f d xs t (.out .buyer) ∧ Left f xs t s ∧
    l.sameBasis=true ∧ ∃ r, s.refusal=some r ∧ r.uid=l.refusal ∧
      ∃ e ∈ payments (part xs t), e.uid=l.withdrawal ∧ r.time.earlier e.time=true := by
  have key (q : Option (Item Exchange.Exit)) (p : Item Exchange.Exit → Bool) :
      q.any p=true ↔ ∃ r, q=some r ∧ p r=true := by cases q <;> simp [Option.any]
  simp only [following,Bool.and_eq_true,beq_iff_eq,refusal_iff,key,List.any_eq_true,and_assoc]

def byRequest (f : Deposit.File) (d : Contribution) (xs : Tape) (t : Moment) :=
  (check f d xs t).map (fun p =>
    if (part xs t).any (fun e => asked e.what.move) then 0 else settled f p)

namespace Trials
def cancellation (toWhom : Person) (day pos : Nat) : Item Exchange.Exit :=
  ⟨30,17,⟨day,pos⟩,⟨10,toWhom,7⟩⟩

def contract (excluded : Bool) (cancel : Option (Item Exchange.Exit)) : Deposit.Sale :=
  ⟨80,⟨7,3⟩,excluded,cancel⟩
def refunded := [sent realty,demandAt realty,disburse realty .buyer]
def apartmentDue (excluded : Bool) (cancel : Option (Item Exchange.Exit)) :=
  apartmentBalance realty (tender realty) refunded (endDay 8) (contract excluded cancel)

theorem outcomes :
    defaultRight realty refunded (contract false none) ⟨7,3⟩ = false ∧
    defaultRight realty refunded (contract false none) ⟨7,4⟩ = true ∧
    apartmentDue false none = some ⟨.refunded,100,false⟩ ∧
    apartmentDue false (some (cancellation 20 7 4)) = some ⟨.left,0,false⟩ ∧
    apartmentDue true (some (cancellation 20 7 4)) = some ⟨.refunded,100,false⟩ ∧
    apartmentDue false (some (cancellation 40 7 4)) = some ⟨.refunded,100,false⟩ ∧
    apartmentDue false (some (cancellation 20 7 3)) = some ⟨.refunded,100,false⟩ ∧
    defaultRight realty [title 80] (contract false none) (endDay 8) = false := by decide

theorem identity :
    let ancient := {contract false (some (cancellation 20 0 2)) with deadline:=⟨0,1⟩}
    let other := {contract false none with land:=81}
    let showAt := fun s => apartmentBalance realty (tender realty) refunded (endDay 8) s
    left realty refunded (endDay 8) ancient=false ∧ showAt ancient=none ∧
    showAt other=none ∧
    showAt (contract false (some (cancellation 20 7 4)))=some ⟨.left,0,false⟩ ∧
    showAt (contract false (some (cancellation 20 7 3)))=some ⟨.refunded,100,false⟩ ∧
    apartmentBalance realty (tender realty) (apartment 81 .buyer) (endDay 8) (contract false none)
      =some ⟨.refunded,100,false⟩ := by decide

def earlierReturn := [advise money,sent money,demandAt money,disburse money .buyer 2,
  act money 6 8 3 .arrives]
def pendingReturn := [advise money,sent money,demandAt money,act money 6 8 3 .arrives]
theorem request_not_return :
    value money pendingReturn ⟨8,3⟩ = some 100 ∧
    byRequest money (tender money) pendingReturn ⟨8,3⟩ = some 0 ∧
    value money earlierReturn ⟨8,3⟩ = some 0 ∧
    value money [advise money,here money] ⟨8,3⟩ = some 100 := by decide

def noticeOf (debt : Key) (delivery : Option Moment) (harm : Bool)
    (mailed : List (Item Rejection)) : Forgiveness.File :=
  ⟨⟨41,17,⟨8,4⟩,⟨debt,20,10,harm⟩⟩,delivery,⟨10,2⟩,mailed⟩
def sentBack (pos : Nat) (who := 10) : Item Rejection :=
  ⟨42,17,⟨10,pos⟩,⟨41,who,20⟩⟩
def arrived : Option Moment := some ⟨8,5⟩
def normal := noticeOf 7 arrived false []
def effectOnPrice (x : Forgiveness.File) (t : Moment) (blocked := false) (n : Option Nat := none) :=
  possible money (tender money) (path 0 1) t x true blocked n

theorem objection :
    review money.debt normal ⟨8,4⟩ = some .unreceived ∧
    review money.debt normal ⟨10,2⟩ = some (.pending ⟨8,5⟩) ∧
    review money.debt normal ⟨10,3⟩ = some (.discharged ⟨8,5⟩) ∧
    review money.debt (noticeOf 7 arrived false [sentBack 2]) ⟨10,3⟩ = some .objected ∧
    review money.debt (noticeOf 7 arrived false [sentBack 3]) ⟨10,3⟩ = some (.discharged ⟨8,5⟩) ∧
    review money.debt (noticeOf 7 arrived false [sentBack 2 11]) ⟨10,3⟩ = some (.discharged ⟨8,5⟩) ∧
    review money.debt (noticeOf 7 arrived true []) ⟨10,3⟩ = some .rightsHarmed ∧
    review money.debt (noticeOf 9 arrived false []) ⟨10,3⟩ = none := by decide

theorem refund :
    effectOnPrice normal ⟨8,4⟩ = [⟨.refunded,100,true⟩] ∧
    effectOnPrice normal ⟨10,1⟩ = [⟨.refunded,100,true⟩,⟨.released,0,false⟩] ∧
    readAt .atBoundary money.debt normal ⟨10,2⟩=some (.pending ⟨8,5⟩) ∧
    readAt .throughEnd money.debt normal ⟨10,2⟩=some (.discharged ⟨8,5⟩) ∧
    effectOnPrice normal ⟨10,2⟩ = [⟨.released,0,false⟩] ∧
    effectOnPrice (noticeOf 7 arrived false [sentBack 2]) ⟨10,2⟩ = [⟨.refunded,100,true⟩] ∧
    effectOnPrice normal ⟨10,3⟩ = [⟨.released,0,false⟩] ∧
    effectOnPrice (noticeOf 7 none false []) ⟨10,3⟩ = [⟨.refunded,100,true⟩] ∧
    effectOnPrice (noticeOf 7 arrived false [sentBack 2]) ⟨10,3⟩ = [⟨.refunded,100,true⟩] ∧
    effectOnPrice (noticeOf 7 arrived true []) ⟨10,3⟩ true = [⟨.refunded,100,false⟩] ∧
    effectOnPrice (noticeOf 7 none false []) ⟨10,3⟩ false (some 60) = [⟨.refunded,60,true⟩] := by decide

def unborn := {normal with message:={normal.message with time:=⟨0,1⟩}, delivery:=some ⟨0,2⟩,limit:=⟨0,3⟩}

theorem oneFile :
    money.context.visit.claim.born = ⟨2,1⟩ ∧
    effectOnPrice unborn ⟨10,2⟩ = [] ∧
    effectOnPrice {normal with message:={normal.message with uid:=8}} ⟨10,2⟩ = [] ∧
    effectOnPrice {normal with mailed:=[{sentBack 2 with uid:=8}]} ⟨10,2⟩ = [] ∧
    effectOnPrice {normal with message:={normal.message with uid:=1}} ⟨10,2⟩ = [] ∧
    apartmentDue false (some {cancellation 20 7 4 with uid:=8}) = none ∧
    apartmentDue false (some {cancellation 20 7 4 with uid:=1}) = none ∧
    apartmentDue false (some {cancellation 20 7 4 with uid:=18}) = some ⟨.left,0,false⟩ ∧
    effectOnPrice normal ⟨10,2⟩ = [⟨.released,0,false⟩] := by decide

def bygone :=
  {normal with message:={normal.message with time:=⟨2,2⟩},delivery:=some ⟨3,1⟩,limit:=⟨4,1⟩}

theorem alive :
    let objection := {sentBack 1 with time:=⟨4,1⟩}
    let retraced := {bygone with mailed:=[objection]}
    effectOnPrice bygone ⟨5,1⟩ = [] ∧ effectOnPrice bygone ⟨8,2⟩ = [] ∧
    effectOnPrice bygone ⟨10,2⟩ = [] ∧
    effectOnPrice retraced ⟨5,1⟩ = [⟨.credited,0,false⟩] ∧
    effectOnPrice retraced ⟨10,2⟩ = [⟨.refunded,100,true⟩] ∧
    effectOnPrice {bygone with delivery:=some ⟨5,1⟩,limit:=⟨6,0⟩} ⟨10,2⟩ = [] ∧
    effectOnPrice normal ⟨10,2⟩ = [⟨.released,0,false⟩] := by decide

theorem directionOfReturn :
    let follows := fun (d i : Nat) (l : ReturnLink) =>
      following realty (tender realty) refunded (endDay 8)
        (contract false (some (cancellation 20 d i))) l
    apartmentDue false (some (cancellation 20 8 4)) = some ⟨.left,0,false⟩ ∧
    follows 7 4 ⟨30,8,true⟩=true ∧ follows 7 4 ⟨30,8,false⟩=false ∧
    follows 8 3 ⟨30,8,true⟩=false ∧ follows 8 4 ⟨30,8,true⟩=false ∧
    follows 7 4 ⟨30,7,true⟩=false := by decide


def previous (day k waiver : Nat) (pos := 5) :=
  let t := endDay day
  (view money (path k 1) t).map (fun p =>
    after money p false (waiver == 1 && Moment.through ⟨8,pos⟩ t) true false none)

theorem earlier_waiver :
    previous 8 0 1 1 = some ⟨.released,0,false⟩ ∧
    previous 8 0 1 5 = some ⟨.released,0,false⟩ ∧ previous 8 0 0 = some ⟨.refunded,100,true⟩ ∧
    (effectOnPrice normal ⟨10,3⟩).head? = previous 8 0 1 5 := by decide
end Trials
end Dogma.Deposit
