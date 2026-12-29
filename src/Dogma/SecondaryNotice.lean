import Dogma.SecondaryReturn



set_option autoImplicit false
namespace Dogma.Secondary.Triangle.Notice
open Warning
abbrev Suit := Item Means.Instant.Presentation.Demand

structure File where
  suit : Option Suit
  letters : List DeliveryRecord
  joins : List DeliveryRecord
  complete : Dogma.Evidence

def seen (a : File) (c : Moment) : File :=
  ⟨a.suit.filter (fun e => e.time.through c),a.letters.filter (fun e => e.time.through c),
   a.joins.filter (fun e => e.time.through c),a.complete⟩

def relation (x : Claim) (a : File) :=
  process x (a.suit.map (fun e => (e.uid,e.time)))

def added (a : File) := EventKeys.opt a.suit ++ a.letters.map Item.uid ++ a.joins.map Item.uid
def moments (a : File) :=
  (a.suit.map Item.time).toList ++ a.letters.map Item.time ++ a.joins.map Item.time

def fits (x : Claim) (a : File) :=
  a.suit.all (fun z => z.deal==x.demand.deal && z.what==x.demand &&
    x.demand.time.earlier z.time) &&
  (moments a).all x.demand.time.earlier && Many.distinct (moments a) &&
  Many.distinct (added a) &&
  (added a).all (fun i => decide (i∉oldIds x) && (x.file.papers i).isNone)

def Attributed (x : Claim) (a : File) :=
  (∀ z,a.suit=some z → z.deal=x.demand.deal ∧ z.what=x.demand ∧
    x.demand.time.earlier z.time=true) ∧
  (∀ t∈moments a,x.demand.time.earlier t=true) ∧ Many.Distinct (moments a) ∧
  Many.Distinct (added a) ∧ (∀ i∈added a,i∉oldIds x ∧ x.file.papers i=none)

theorem linked (x a) : fits x a=true ↔ Attributed x a := by
  have m (z : Option (Item Offset.Statement)) : z.isNone=true ↔ z=none := by
    cases z <;> simp
  cases e : a.suit <;> simp [fits,Attributed,m,e,Many.distinct_iff,List.all_eq_true,
    Option.all,and_assoc]

def apart (p : Payment) (a : File) :=
  let ts := p.actual.time::p.before.map Item.time
  (moments a).all (fun t => decide (t∉ts)) &&
  (added a).all (fun i => decide (i∉newIds p))

theorem noReuse (p a) : apart p a=true ↔
    (∀ t∈moments a,t≠p.actual.time ∧ t∉p.before.map Item.time) ∧
    (∀ i∈added a,i∉newIds p) := by simp [apart,List.all_eq_true]



structure At where
  notified : Bool
  suitFiled : Bool
  joinedIfNeeded : Bool
  deriving Repr, DecidableEq

def progress (x : Claim) (a : File) (c : Moment) : Option At :=
  let u := seen a c
  let p := relation x u
  if x.demand.time.through c && u.complete==.yes && fits x u && (hearClaim x).isSome then
    some ⟨informed p ⟨c.day,c.pos+1⟩ u.letters,p.suit.isSome,joined p ⟨c.day,c.pos+1⟩ u.joins⟩
  else none

theorem pending (x a c z) : progress x a c=some z ↔
    let u := seen a c
    let p := relation x u
    x.demand.time.through c=true ∧ u.complete=.yes ∧ Attributed x u ∧
    (∃ r,Reviewed x r) ∧
    z=⟨informed p ⟨c.day,c.pos+1⟩ u.letters,p.suit.isSome,joined p ⟨c.day,c.pos+1⟩ u.joins⟩ := by
  cases g : hearClaim x <;> simp [progress,g,←hearing,←linked,and_assoc] <;>
    intro _ _ _ <;> exact eq_comm

def completed (v : Horizon) (p : Payment) (a : File) :=
  let u := seen a p.cut
  if u.complete==.yes && fits p.x u && apart p u && Triangle.admissible p && (hearClaim p.x).isSome then
    observed v (relation p.x u) p.actual.time p.cut u.letters u.joins
  else none

theorem exactRecord (v p a b) : completed v p a=some b ↔
    let u := seen a p.cut
    u.complete=.yes ∧ Attributed p.x u ∧ apart p u=true ∧ Triangle.Proper p ∧
    (∃ r, Reviewed p.x r) ∧
    observed v (relation p.x u) p.actual.time p.cut u.letters u.joins=some b := by
  cases g : hearClaim p.x <;>
    simp [completed,g,←hearing,←linked,←Triangle.paid,and_assoc]
  split
  · rename_i h; simp [h.1,h.2.1,h.2.2.1,h.2.2.2]
  · rename_i h; exact ⟨fun b => by contradiction,fun b => (h ⟨b.1,b.2.1,b.2.2.1,b.2.2.2.1⟩).elim⟩

theorem dutiesAt {p a b} (ok : completed .paid p a=some b) :
    let u := seen a p.cut
    let r := relation p.x u
    (b=true ↔
      (∃ e∈u.letters, Warning.Proper r e r.callId r.called p.actual.time) ∧
      ∀ i t,r.suit=some (i,t) → t.earlier p.actual.time=true →
        ∃ e∈u.joins, Warning.Proper r e i t p.actual.time) := by
  obtain ⟨_,_,_,_,_,k⟩ := (exactRecord ..).mp ok
  rw [← ((Warning.prior ..).mp k).2.2]
  exact duties_iff ..

end Dogma.Secondary.Triangle.Notice
