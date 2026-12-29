import Dogma.ReceiptCases
import Dogma.BankRecognition
import Dogma.Carriage




set_option autoImplicit false
namespace Dogma.Receipt.Independent
open Venue

structure CopyOf (α : Type) where
  issued : Moment
  issuer : Key
  kind : RecordOf
  about : Item α
  genuine : Evidence
  deriving Repr, DecidableEq

variable {α : Type} [DecidableEq α]

def valid (s : Transaction) (who : Key) (r : Item α) (t : Moment) (d : CopyOf α) :=
  external s d.kind && d.issuer==who && d.about==r && d.genuine==.yes &&
    r.time.through d.issued && d.issued.through t

def Confirms (s : Transaction) (who : Key) (r : Item α) (t : Moment) (d : CopyOf α) :=
  ((s=.bank ∧ d.kind=.executed) ∨ (s=.carriage ∧ d.kind=.waybill) ∨
    (s=.land ∧ d.kind=.title)) ∧ d.issuer=who ∧ d.about=r ∧ d.genuine=.yes ∧
    r.time.through d.issued=true ∧ d.issued.through t=true

theorem authentic (s who r t) (d : CopyOf α) : valid s who r t d=true ↔
    Confirms s who r t d := by simp [valid,Confirms,external_iff,and_assoc]

open Bank.Path

def transfer (f : File) (t : Moment) (d : CopyOf Row) :=
  (inspect f t).any fun z => (last z).any fun e => valid .bank f.order.what.destination.institution e t d

theorem bank (f t d) : transfer f t d=true ↔
    ∃ z e, (sound f t=true ∧ Chain f.order.what.destination (atDate f t) z) ∧
    last z=some e ∧ Confirms .bank f.order.what.destination.institution e t d := by
  simp only [transfer,←ledger,←authentic]
  cases _h : inspect f t with
  | none => simp [Option.any]
  | some z => cases k : last z <;> simp [Option.any,k]

theorem personal (f t d) (h : transfer f t d=true) :
    d.about ∈ atDate f t ∧ Records f.order d.about ∧
    d.about.what.entry.toAccount=f.order.what.destination.clientAccount := by
  obtain ⟨z,e,⟨i,j⟩,k,u⟩ := (bank ..).mp h
  obtain ⟨_,_,_,_,_,_,_,m,_,_,_,all⟩ := (Bank.Path.valid ..).mp i
  have y := (atClient _ _ _ j m.1.1 e).mp k
  rw [u.2.2.1]
  exact ⟨y.1,all e y.1,(beq_iff_eq ..).mp ((Bool.and_eq_true ..).mp y.2).2⟩

def shipment (w : Carriage.Terms) (k : Bool) (xs : Carriage.Log)
    (t : Moment) (d : CopyOf Carriage.Leg) :=
  (Carriage.point w k xs).any fun r =>
    r.what.transporter != w.claim.creditor && r.what.transporter != w.claim.debtor &&
    valid .carriage r.what.transporter r t d

theorem ship (w k xs t d) : shipment w k xs t d=true ↔
    ∃ r, Carriage.First w k xs r ∧ r.what.transporter≠w.claim.creditor ∧
      r.what.transporter≠w.claim.debtor ∧ Confirms .carriage r.what.transporter r t d := by
  simp only [shipment,←Carriage.first_iff,←authentic]
  cases _h : Carriage.point w k xs <;> simp [Option.any,and_assoc]

structure Registration where
  debt : Key
  source : Key
  seller : Person
  buyer : Person
  parcel : Key
  recorded : Evidence
  deriving Repr, DecidableEq

def transition (b : Bond) (office : Key) (r : Item Registration)
    (t : Moment) (d : CopyOf Registration) :=
  b.key==r.what.debt && b.source==r.what.source && r.uid != b.source && b.units==1 &&
    b.conduct==.doAct && b.object==.right r.what.parcel && b.deal==r.deal &&
    b.debtor==r.what.seller && b.creditor==r.what.buyer && b.debtor != b.creditor &&
    r.what.recorded==.yes && valid .land office r t d

theorem registered (b office r t d) : transition b office r t d=true ↔
    b.key=r.what.debt ∧ b.source=r.what.source ∧ r.uid≠b.source ∧ b.units=1 ∧
    b.conduct=.doAct ∧ b.object=.right r.what.parcel ∧ b.deal=r.deal ∧
    b.debtor=r.what.seller ∧ b.creditor=r.what.buyer ∧ b.debtor≠b.creditor ∧
    r.what.recorded=.yes ∧ Confirms .land office r t d := by
  simp [transition,authentic,and_assoc]

end Dogma.Receipt.Independent
