import Dogma.PrincipalPactFile
import Dogma.Performance





set_option autoImplicit false
namespace Dogma.Guarantee.Revision.Pact.Books
open Redraft
abbrev Row := Item Dogma.Delivery

structure Conditions where
  ceiling : Nat
  fee : Nat
  back : Nat
  deriving DecidableEq, Repr

structure Totals where
  actual : Nat
  recourse : Nat
  price : Nat
  credit : Nat
  deriving DecidableEq, Repr




def instrument (g : Undertaking) (currency : Key) : Bond :=
  ⟨g.id,g.id,g.id,.agreement,g.parties.guarantor,g.parties.named,.doAct,.money currency,0⟩

def debit (g : Undertaking) (deal : Deal) (currency k n : Nat) : Bond :=
  ⟨k,deal,g.id,.agreement,g.parties.principal,g.parties.guarantor,.doAct,.money currency,n⟩

def reverse (g : Undertaking) (deal : Deal) (currency n : Nat) : Bond :=
  ⟨3,deal,g.id,.agreement,g.parties.guarantor,g.parties.principal,.doAct,.money currency,n⟩

theorem opposed (g deal c x y) (h : three g.parties=true) :
    (debit g deal c 2 x).debtor=(reverse g deal c y).creditor ∧
    (debit g deal c 2 x).creditor=(reverse g deal c y).debtor ∧
    (debit g deal c 2 x).debtor≠(debit g deal c 2 x).creditor := by
  simp [three] at h
  simp [debit,reverse,h.1.2]

def amount (a : Conditions) (gross : Nat) := min a.ceiling gross
def ledger (g : Undertaking) (deal : Deal) (c : Key) (gross : Nat) (cut : Moment)
    (rows : List Row) (a : Conditions) : Totals :=
  ⟨gross, amount a gross - volume (debit g deal c 1 (amount a gross)) cut rows,
    a.fee - volume (debit g deal c 2 a.fee) cut rows,
    a.back - volume (reverse g deal c a.back) cut rows⟩

theorem entries (g deal c gross cut rows a z) :
    ledger g deal c gross cut rows a=z ↔
    ∃ n p q, Received (debit g deal c 1 (amount a gross)) cut rows n ∧
      Received (debit g deal c 2 a.fee) cut rows p ∧
      Received (reverse g deal c a.back) cut rows q ∧
      z=⟨gross,amount a gross-n,a.fee-p,a.back-q⟩ := by
  simp [← received_iff,ledger]
  exact eq_comm

structure Frame where
  deal : Deal
  currency : Key
  wire : Row
  paid : List Row

def proper (x : File Conditions) (f : Frame) (cut : Moment) (z : Edition) : Bool :=
  let g := x.trail.d.text
  f.deal != g.id && g.object==.money f.currency &&
    (date x).earlier f.wire.time && f.wire.time.through cut &&
    (instrument g f.currency).direct f.wire && Trace.ordered (f.wire::f.paid) &&
    match z.content.quantity with
    | .fixed due => decide (f.wire.what.units ≤ due)
    | _ => false

def account (x : File Conditions) (f : Frame) (cut : Moment) (v : Reach) : Option Totals :=
  (run x cut v).bind fun q =>
    if proper x f cut q.1 then
      q.2.map (ledger x.trail.d.text f.deal f.currency f.wire.what.units cut f.paid)
    else none

theorem charge_iff (x f cut v u) : account x f cut v=some u ↔
    ∃ z i, run x cut v=some (z,some i) ∧ proper x f cut z=true ∧
      ledger x.trail.d.text f.deal f.currency f.wire.what.units cut f.paid i=u := by
  simp only [account,Option.bind_eq_some]
  constructor
  · rintro ⟨⟨z,j⟩,r,b⟩
    dsimp only at b
    split at b
    · rename_i p
      obtain ⟨i,s,d⟩ := Option.map_eq_some.mp b
      exact ⟨z,i,s ▸ r,p,d⟩
    contradiction
  · rintro ⟨z,i,r,p,e⟩
    exact ⟨_,r,by simp [p,e]⟩

theorem caps (x f cut v u) (a : account x f cut v=some u) :
    u.actual=f.wire.what.units ∧ u.recourse≤u.actual ∧
    ∃ i, (i=x.internal.before ∨ i=x.internal.after) ∧
      u.recourse≤i.ceiling ∧ u.price≤i.fee ∧ u.credit≤i.back := by
  obtain ⟨z,i,r,_,e⟩ := (charge_iff ..).mp a
  have h : i=x.internal.before ∨ i=x.internal.after := by
    rcases ((run_iff ..).mp r).2.2 with ⟨_,eq⟩|⟨_,_,_,eq⟩
    · exact Or.inr eq
    exact Or.inl eq
  subst u
  refine ⟨rfl,?_,i,h,?_,Nat.sub_le ..,Nat.sub_le ..⟩
  · exact Nat.le_trans (Nat.sub_le ..) (Nat.min_le_right ..)
  exact Nat.le_trans (Nat.sub_le ..) (Nat.min_le_left ..)

theorem retained (x f cut v z) (a : Applied x cut z) (p : proper x f cut z=true)
    (h : x.record.inventory=.complete) (s : shield v (Relay.path x.trail)=true)
    (n : ¬ Changed x.internal (date x) cut x.record) :
    account x f cut v=some
      (ledger x.trail.d.text f.deal f.currency f.wire.what.units cut f.paid x.internal.before) := by
  exact (charge_iff ..).mpr ⟨z,_,without _ _ _ _ a h s n,p,rfl⟩

end Dogma.Guarantee.Revision.Pact.Books
