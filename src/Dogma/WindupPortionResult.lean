import Dogma.WindupPortionPaths
set_option autoImplicit false
namespace Dogma.Windup.Portions
open Cession Cession.Mail

def sum {α : Type} (size : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => size x + sum size xs

def cash (us : List Ticket) := sum (fun u => u.cash.what.units) us

theorem once (f us zs) (ok : Correct f us zs) :
    sum Line.kept zs + sum Line.bought zs + sum Line.misdirected zs = cash us := by
  unfold cash
  induction ok with
  | nil => rfl
  | cons p _ ih =>
    have eq := p.2.2.2.2.2
    simp only [sum]
    omega

structure Answer where
  initial : Share
  entries : List Line
  old : Account
  buyer : Account
  deriving Repr, DecidableEq

def extinguished (r : Answer) := r.old.openAmount
def keptAlive (r : Answer) := r.buyer.openAmount


def live (r : Answer) :=
  if keptAlive r = 0 then none
  else some {r.initial.acquired with b := {r.initial.acquired.b with units := keptAlive r}}

def unused (f : File) (r : Answer) :=
  (atClose f.first).extra + sum Line.misdirected r.entries + r.old.extra + r.buyer.extra

def received (f : File) (r : Answer) :=
  (atClose f.first).credited + r.old.credited + r.buyer.credited

def attach (s : Share) (xs : List Line) : Answer :=
  ⟨s,xs,settle s.prior.b.units (sum Line.kept xs),settle s.acquired.b.units (sum Line.bought xs)⟩

def inspect (f : File) : Option (List Answer) := do
  guard (consistent f)
  let s ← runs f
  return (paths f f.later).map (attach s)




def Allowed (f : File) (r : Answer) :=
  Checked f ∧ Early f r.initial ∧ Correct f f.later r.entries ∧
  Balances r.initial.prior.b.units (sum Line.kept r.entries) r.old ∧
  Balances r.initial.acquired.b.units (sum Line.bought r.entries) r.buyer

theorem possible (f r) :
    (∃ ys, inspect f = some ys ∧ r ∈ ys) ↔ Allowed f r := by
  have openAt (ys) : inspect f = some ys ↔
      Checked f ∧ ∃ s, Early f s ∧ (paths f f.later).map (attach s) = ys := by
    cases h : consistent f <;> simp [inspect,guard,h,← consistent_iff,Option.bind_eq_some,early_iff]
  constructor
  · rintro ⟨ys,e,m⟩
    obtain ⟨c,s,h,rfl⟩ := (openAt _).mp e
    obtain ⟨xs,a,rfl⟩ := List.mem_map.mp m
    exact ⟨c,h,(paths_iff ..).mp a,(settle_iff ..).mp rfl,(settle_iff ..).mp rfl⟩
  rintro ⟨c,h,a,p,q⟩
  refine ⟨_,(openAt _).mpr ⟨c,r.initial,h,rfl⟩,List.mem_map.mpr ⟨r.entries,(paths_iff ..).mpr a,?_⟩⟩
  simp only [attach,(settle_iff ..).mpr p,(settle_iff ..).mpr q]

theorem exists_iff (f) :
    (∃ r, Allowed f r) ↔ Checked f ∧ ∃ s, Early f s := by
  constructor
  · exact fun ⟨r,c,h,_⟩ => ⟨c,r.initial,h⟩
  rintro ⟨c,s,h⟩
  obtain ⟨xs,t⟩ := inhabited f f.later c.2.2.2.2.2.2.2
  exact ⟨attach s xs,c,h,t,(settle_iff ..).mp rfl,(settle_iff ..).mp rfl⟩

theorem counted (f r) (h : Allowed f r) :
    let money := volume f.first.obligation f.first.entry.when f.first.settled + cash f.later
    received f r + unused f r = money ∧
    received f r + extinguished r + keptAlive r = f.first.obligation.units ∧
    r.entries.map Line.original = f.later.map Ticket.cash ∧
    Trace.Admissible (f.first.settled ++ r.entries.map Line.original) ∧
    r.initial.acquired.b.creditor = f.sale.move.next ∧
    r.initial.acquired.b.creditor ≠ f.first.entry.entity ∧
    r.initial.acquired.b.debtor = f.first.obligation.debtor := by
  obtain ⟨c,e,p,⟨a,b,_⟩,d,g,_⟩ := h
  obtain ⟨count,deb,cr,diff⟩ := survivor _ _ _ _ _ _ _ ((early_iff ..).mpr e)
  have amount : (atClose f.first).credited + (atClose f.first).extra =
      volume f.first.obligation f.first.entry.when f.first.settled :=
    ((settle_iff ..).mp rfl).2.1
  have whole := once _ _ _ p
  have record := identified _ _ _ p
  refine ⟨?_,?_,record,by rw [record]; exact c.2.2.2.1,cr,diff,deb⟩
  · unfold received unused
    omega
  unfold received extinguished keptAlive
  omega

theorem standing (f r y) (h : Allowed f r) : live r = some y ↔
    0 < keptAlive r ∧
    y = {r.initial.acquired with b := {r.initial.acquired.b with units := keptAlive r}} ∧
    y.b.creditor = f.sale.move.next ∧ y.b.creditor ≠ f.first.entry.entity ∧
    y.b.debtor = f.first.obligation.debtor := by
  have parties := (counted f r h).2.2.2.2
  unfold live
  split
  · next eq => simp [eq]
  · next ne =>
    simp only [Option.some.injEq]
    exact ⟨by rintro rfl; exact ⟨Nat.pos_of_ne_zero ne,rfl,parties⟩,fun k => k.2.1.symm⟩

theorem allResults (f ys) (h : inspect f = some ys) :
    ys ≠ [] ∧ ∀ r, r ∈ ys ↔ Allowed f r := by
  have valid : Checked f ∧ ∃ s, Early f s := by
    cases c : consistent f <;> cases d : runs f <;> simp [inspect,c,d,guard] at h
    exact ⟨(consistent_iff _).mp c,_,(early_iff ..).mp d⟩
  have exactResult (r) : r ∈ ys ↔ Allowed f r := by
    simp only [← possible,h,Option.some.injEq,exists_eq_left']
  obtain ⟨r,ok⟩ := (exists_iff _).mpr valid
  refine ⟨?_,exactResult⟩
  intro e
  have m := (exactResult r).mpr ok
  rw [e] at m
  cases m

end Dogma.Windup.Portions
