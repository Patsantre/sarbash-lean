import Dogma.BatchCourt
import Dogma.EventKeys
set_option autoImplicit false
namespace Dogma.Exchange.Batch

structure Hold where
  delivery : Item Exit
  amount : Nat
  deriving Repr, DecidableEq

def limitAt (o : Order) (xs : Entries) (t : Moment) :=
  match view .author .suspend o xs t with
  | some (.fixed n) => some n
  | _ => none




def supplyLimit (o : Order) (z : Totals) (t : Moment) :=
  let k := z.paid/o.unitPrice
  if o.sequence==Sequence.advance && divisible o && o.due.earlier t &&
      (!o.awaitWhole || z.paid==o.cash.units) && k * o.unitPrice == z.paid then
    some (if z.paid==o.cash.units then 0
      else min (o.lot.units-z.taken) (ceiling o.rules.suspend (o.lot.units-k)))
  else none

theorem supply_iff (o : Order) (z : Totals) (t : Moment) (n : Nat) :
    supplyLimit o z t=some n ↔ o.sequence=.advance ∧ divisible o=true ∧
      o.due.earlier t=true ∧ (o.awaitWhole=false ∨ z.paid=o.cash.units) ∧
      z.paid/o.unitPrice * o.unitPrice = z.paid ∧
      (if z.paid=o.cash.units then 0
       else min (o.lot.units-z.taken) (ceiling o.rules.suspend (o.lot.units-z.paid/o.unitPrice))) = n := by
  simp [supplyLimit,and_assoc]

theorem supply_balance (o z t n) (h : supplyLimit o z t=some n)
    (law : o.rules={}) (short : z.paid ≠ o.cash.units)
    (inside : z.paid/o.unitPrice ≤ o.lot.units) :
    o.lot.units-z.taken-n = z.paid/o.unitPrice-z.taken := by
  have rem := ((supply_iff ..).mp h).2.2.2.2.2
  simp [short,law,ceiling] at rem
  omega

def sideLimit (o : Order) (xs : Entries) (t : Moment) : Side → Option Nat
  | .seller => limitAt o xs t
  | .buyer => (totals o xs t).bind (fun z => supplyLimit o z t)

def distinctNotice (xs : Entries) (t : Moment) (h : Hold) :=
  (seen xs t).all (fun x => h.delivery.uid != x.uid && h.delivery.time != x.time)

def reserved (o : Order) (xs : Entries) (t : Moment) (s : Side) (h : Option Hold) :=
  match h with
  | none => some 0
  | some e =>
    if !e.delivery.time.through t then some 0
    else if distinctNotice xs t e && directed (sued o s) e.delivery t then do
      let before ← sideLimit o xs e.delivery.time s
      let current ← sideLimit o xs t s
      if 0 < e.amount ∧ e.amount ≤ before then some (min e.amount current) else none
    else none

theorem reserved_iff (o : Order) (xs : Entries) (t : Moment) (s : Side) (e : Hold)
    (k : Nat) (h : e.delivery.time.through t = true) :
    reserved o xs t s (some e) = some k ↔ distinctNotice xs t e = true ∧
      directed (sued o s) e.delivery t = true ∧
      ∃ a b, sideLimit o xs e.delivery.time s = some a ∧ sideLimit o xs t s = some b ∧
        0 < e.amount ∧ e.amount ≤ a ∧ min e.amount b = k := by
  simp only [reserved,h,Bool.not_true,if_false,Bool.and_eq_true,beq_iff_eq]
  cases sideLimit o xs e.delivery.time s <;> cases sideLimit o xs t s <;>
    simp [bind,Option.bind,and_assoc] <;>
    repeat' first | split | simp_all [and_assoc] | omega

def trialKeys (xs : Entries) (e : EvidenceAtTrial) (h : Option Hold) (t : Moment) :=
  (seen xs t).map Item.uid ++ EventKeys.opt (e.pending.filter (fun x => x.time.through t)) ++
    EventKeys.opt ((h.map Hold.delivery).filter (fun x => x.time.through t))

def coveredClaim (o : Order) (xs : Entries) (t : Moment) (x : Claim) :=
  divisible o || (x.amount == (sued o x.side).units && (seen xs t).all (fun m =>
    m.what.units == (if o.cash.direct m then o.cash.units else o.lot.units)))

theorem claim_iff (o xs t x) :
    coveredClaim o xs t x=true ↔
      (o.supply.separable=true ∧ o.supply.together=false ∧ o.divisiblePrice=true) ∨
        (x.amount=(sued o x.side).units ∧ ∀ m ∈ xs, m.time.through t=true →
          m.what.units = (if o.cash.direct m then o.cash.units else o.lot.units)) := by
  simp [coveredClaim,divisible,seen,List.all_eq_true,List.mem_filter,and_imp,and_assoc]

def sue (v : Barrier) (o : Order) (r : Rule) (xs : Entries)
    (t : Moment) (e : EvidenceAtTrial) (x : Claim) (h : Option Hold) := do
  if !EventKeys.distinct (trialKeys xs e h t) || !coveredClaim o xs t x then none else
  let z ← totals o xs t
  let n ← reserved o xs t x.side h
  some (decideClaim v o r xs z t e x n)

theorem sue_iff (v : Barrier) (o : Order) (r : Rule) (xs : Entries)
    (t : Moment) (e : EvidenceAtTrial) (x : Claim) (h : Option Hold) :
    sue v o r xs t e x h = some .pass ↔
    EventKeys.Unique (trialKeys xs e h t) ∧ coveredClaim o xs t x = true ∧
    ∃ z : Totals, (Compatible o xs t ∧ Received o.lot t xs z.taken ∧ Received o.cash t xs z.paid) ∧
    ∃ n, reserved o xs t x.side h = some n ∧ Passes v o r xs z t e x n := by
  rw [← EventKeys.distinct_iff]
  cases g : EventKeys.distinct (trialKeys xs e h t) <;> cases r₀ : coveredClaim o xs t x <;>
    simp [sue,g,r₀,bind,Option.bind_eq_some,totals_iff,pass_iff]

def priceClaim (o : Order) (n : Nat) : Claim :=
  ⟨.seller,o.cash.creditor,o.cash.debtor,o.cash.key,o.cash.deal,n⟩
def goodsClaim (o : Order) (n : Nat) : Claim :=
  ⟨.buyer,o.lot.creditor,o.lot.debtor,o.lot.key,o.lot.deal,n⟩




theorem bought (o xs z t n)
    (h : totals o xs t = some z) (seq : o.sequence=.advance) (div : divisible o=true) :
    sue .accepted o {} xs t {} (goodsClaim o n) none = some .pass ↔
      EventKeys.Unique (trialKeys xs {} none t) ∧
      0 < n ∧ o.due.earlier t=true ∧ 0 < z.paid ∧ (o.awaitWhole=false ∨ z.paid=o.cash.units) ∧
        z.taken+n ≤ o.lot.units ∧ (z.taken+n)*o.unitPrice ≤ z.paid := by
  have units := (received_iff ..).mpr ((totals_iff ..).mp h).2.1
  have law := (author_rule o xs z t {} n).2
  simp only [sue_iff,← totals_iff,h,Option.some.injEq]
  simp [coveredClaim,div,reserved,Passes,goodsClaim,sued,basedOnAcceptance,payFirst _ _ _ seq,units,law,and_assoc]

def dueByCall (o : Order) (terms : DemandTime.Terms) (cut : Moment)
    (calls : List (Item DemandTime.Call)) (xs : Entries) (n : Nat) :=
  if EventKeys.distinct (calls.map Item.uid ++ xs.map Item.uid) then
  (DemandTime.deadlines o.cash .receipt terms cut calls).map fun d =>
    let ord := {o with due:=⟨d,0⟩}
    if d < cut.day then sue .accepted ord {} xs cut {} (priceClaim o n) none else some .early
  else []

theorem singleResponse (o terms cut calls xs n) :
    (dueByCall o terms cut calls xs n).length ≤ 1 := by
  unfold dueByCall
  split
  · rw [List.length_map]
    exact DemandTime.atMostOne ..
  · simp

theorem after_grace (o : Order) (terms : DemandTime.Terms) (cut : Moment)
    (calls : List (Item DemandTime.Call)) (xs : Entries) (n : Nat) :
    some Answer.pass ∈ dueByCall o terms cut calls xs n ↔
      EventKeys.Unique (calls.map Item.uid ++ xs.map Item.uid) ∧
      ∃ m, DemandTime.Begun o.cash .receipt terms cut calls m ∧
      m.day + DemandTime.grace terms < cut.day ∧
      sue .accepted {o with due:=⟨m.day + DemandTime.grace terms,0⟩} {} xs cut {}
        (priceClaim o n) none = some .pass := by
  rw [← EventKeys.distinct_iff]
  by_cases ok : EventKeys.distinct (calls.map Item.uid ++ xs.map Item.uid)=true
  case neg => simp [dueByCall,ok]
  simp only [dueByCall,ok,if_true,true_and,List.mem_map,DemandTime.deadlines_iff]
  constructor
  · rintro ⟨d,⟨m,b,rfl⟩,r⟩
    split at r
    · next available => exact ⟨m,b,available,r⟩
    · contradiction
  · rintro ⟨m,b,h,r⟩
    exact ⟨_,⟨m,b,rfl⟩,by simp [h,r]⟩
end Dogma.Exchange.Batch
