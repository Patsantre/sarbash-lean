import Dogma.MeansQuotaTests
set_option autoImplicit false
set_option maxHeartbeats 8500000
namespace Dogma.Secondary.Means.Instant.Add
open Offset



def unused (a : Docket) (id : Key) :=
  (a.papers id).isNone && fresh a.history id &&
  a.entries.all (fun e => e.uid != id && match e.what with
    | .delivery j _ => j != id
    | _ => true)

def fits (a : Docket) (t : Moment) (id receipt : Key) :=
  id != receipt && unused a id && unused a receipt &&
  a.entries.all (fun e => e.time.earlier t)

def proposed (a : Docket) (t : Moment) (id receipt n : Nat) :=
  let b := a.facts.opposite.b
  let k := a.facts.principal.b
  let p : Item Statement := ⟨id,b.deal,t,⟨k.creditor,b.creditor,k.key,b.key,n,none⟩⟩
  let e : Register.Event := ⟨receipt,b.deal,t,.delivery id b.creditor⟩
  {a with papers:=fun j => if j=id then some p else a.papers j,entries:=a.entries ++ [e]}

def here (v : View) (a : Docket) (t : Moment) (c : Choice) := do
  guard (decide (c ∈ choices a))
  let n ← hear a t
  let .found r := opinion v a t n c | none
  return r

theorem oneReading (v a t c r) :
    here v a t c = some r ↔ Known a c ∧ ∃ n, HearingAt a t n ∧ opinion v a t n c = .found r := by
  cases h : hear a t with
  | none => simp [here,h,←choices_iff,←hear_iff,guard]
  | some n =>
    cases k : opinion v a t n c <;>
      simp [here,h,k,←choices_iff,←hear_iff,guard]

def witness (v : View) (a : Docket) (t : Moment) (c : Choice) (id receipt : Key) := do
  guard (fits a t id receipt)
  let r ← here v a t c
  guard (decide (0 < r.canOffset))
  let s ← here v (proposed a t id receipt r.canOffset) t c
  guard (s.booked.net == r.booked.net + r.canOffset &&
         s.booked.principalLeft + r.canOffset == r.booked.principalLeft &&
         s.booked.oppositeLeft + r.canOffset == r.booked.oppositeLeft &&
         s.booked.cash == r.booked.cash)
  return (r,s)

theorem attested (v a t c id receipt r s) :
    witness v a t c id receipt = some (r,s) ↔
      fits a t id receipt = true ∧ here v a t c = some r ∧ 0 < r.canOffset ∧
      here v (proposed a t id receipt r.canOffset) t c = some s ∧
      s.booked.net = r.booked.net + r.canOffset ∧
      s.booked.principalLeft + r.canOffset = r.booked.principalLeft ∧
      s.booked.oppositeLeft + r.canOffset = r.booked.oppositeLeft ∧ s.booked.cash = r.booked.cash := by
  simp [witness,Option.bind_eq_some,guard,and_assoc]
  intro _
  constructor
  · rintro ⟨x,a1,p,y,a2,e,g,i,k,rfl,rfl⟩
    exact ⟨a1,Nat.pos_of_ne_zero p,a2,e,g,i,k⟩
  · rintro ⟨a1,p,a2,e,g,i,k⟩
    exact ⟨_,a1,Nat.ne_of_gt p,_,a2,e,g,i,k,rfl,rfl⟩
end Dogma.Secondary.Means.Instant.Add
