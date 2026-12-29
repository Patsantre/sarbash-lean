import Dogma.PartialExchange




set_option autoImplicit false
namespace Dogma.PartialExchange
open Exchange Exchange.Batch Redress Redress.ExchangeFile

def deadline (d : Ledger) : Side → Moment
  | .buyer => d.supplyDue
  | .seller => d.o.due

def gap (d : Ledger) (z : Totals) : Side → Nat
  | .buyer => d.o.lot.units - z.taken
  | .seller => earned d z

def Short (d : Ledger) (z : Totals) : Side → Prop
  | .buyer => z.taken < d.o.lot.units
  | .seller => z.paid < z.taken * d.o.unitPrice

theorem short_iff (d z s) : 0 < gap d z s ↔ Short d z s := by
  cases s <;> simp [gap,Short,earned,acceptedValue] <;> omega



def missed (d : Ledger) (s : Side) (f : Fault.File) (t : Moment) :=
  let m := f.breach.event
  (read d t).isSome && f.breach.debt == sued d.o s && f.breach.kind == .missing &&
    (deadline d s).earlier m && m.through t &&
    (read d m).any (fun z => decide (0 < gap d z s))

def Missed (d : Ledger) (s : Side) (f : Fault.File) (t : Moment) :=
  (∃ u, Facts d t u) ∧ f.breach.debt = sued d.o s ∧ f.breach.kind = .missing ∧
  (deadline d s).earlier f.breach.event = true ∧ f.breach.event.through t = true ∧
  ∃ z, Facts d f.breach.event z ∧ Short d z s

theorem missed_iff (d s f t) : missed d s f t = true ↔ Missed d s f t := by
  cases h : read d f.breach.event <;>
    simp [missed,Missed,Option.isSome_iff_exists,←read_iff,h,Option.any,short_iff,and_assoc]



def separate (d : Ledger) (x : Loss) :=
  x.id != d.o.lot.key && x.id != d.o.cash.key && d.o.cash.object == .money x.currency

def Separate (d : Ledger) (x : Loss) :=
  x.id ≠ d.o.lot.key ∧ x.id ≠ d.o.cash.key ∧ d.o.cash.object = .money x.currency

theorem separate_iff (d x) : separate d x = true ↔ Separate d x := by
  simp [separate,Separate,and_assoc]



def payment (d : Ledger) (f : Fault.File) (x : Loss) (t : Moment) := do
  let b ← Fault.award .business .text f t x
  if Recovery.creditable (seen d.rows t) b x then
    some (b,balance b t (seen d.rows t))
  else none

def DueLoss (d : Ledger) (f : Fault.File) (x : Loss) (t : Moment) (b : Bond) (r : Account) :=
  Fault.liable (Fault.resolve .business .text f t) = .yes ∧
  Interest f.breach t x ∧ x.id ≠ f.breach.debt.key ∧ newDuty f.breach x = b ∧
  Recovery.AfterLoss (seen d.rows t) b x ∧
  ∃ n, Received b t (seen d.rows t) n ∧ Balances b.units n r

theorem payment_iff (d f x t b r) : payment d f x t = some (b,r) ↔ DueLoss d f x t b r := by
  have j : payment d f x t = some (b,r) ↔
      Fault.award .business .text f t x = some b ∧
      Recovery.creditable (seen d.rows t) b x = true ∧ balance b t (seen d.rows t) = r := by
    cases h : Fault.award .business .text f t x <;>
      simp [payment,h,bind,Option.bind]
    constructor
    · rintro ⟨c,rfl,k⟩; exact ⟨rfl,c,k⟩
    · rintro ⟨rfl,c,k⟩; exact ⟨c,rfl,k⟩
  simp only [j,Fault.attach,Recovery.after_iff,balance_iff,DueLoss,and_assoc]

def general (d : Ledger) (s : Side) (f : Fault.File) (x : Loss) (t : Moment) :=
  if missed d s f t && separate d x then payment d f x t else none

def Entitled (d : Ledger) (s : Side) (f : Fault.File) (x : Loss) (t : Moment)
    (b : Bond) (r : Account) :=
  Missed d s f t ∧ Separate d x ∧ DueLoss d f x t b r

theorem general_iff (d s f x t b r) :
    general d s f x t = some (b,r) ↔ Entitled d s f x t b r := by
  simp only [general,Entitled,←missed_iff,←separate_iff,←payment_iff]
  cases missed d s f t <;> cases separate d x <;> simp

theorem residual (d s f x t b r) (ok : Entitled d s f x t b r) :
    b.debtor = (sued d.o s).debtor ∧ b.creditor = (sued d.o s).creditor ∧
    b.source = (sued d.o s).key ∧ b.key ≠ d.o.lot.key ∧ b.key ≠ d.o.cash.key ∧
    b.key = x.id ∧ r.credited + r.openAmount = x.units := by
  obtain ⟨m,⟨u,v,_⟩,_,_,_,rfl,_,_,_,k⟩ := ok
  rw [←m.2.1]
  exact ⟨rfl,rfl,rfl,u,v,rfl,k.1⟩



def face (d : Ledger) : Side → Exchange.Case
  | .buyer => d.sale
  | .seller => ⟨⟨d.o.cash,d.o.lot,d.interlocked⟩,d.o.due,d.rows,d.o.rules⟩

theorem faceLinked (d t z) (h : Facts d t z) (s) : Linked (face d s).p := by
  have l := connected d t z h
  cases s with
  | buyer => exact l
  | seller =>
    obtain ⟨k,p,u,v,w,i⟩ := l
    exact ⟨Ne.symm k,p.symm,by
      change d.sale.p.second.debtor ≠ d.sale.p.second.creditor
      rw [←v,←w];exact Ne.symm u,w.symm,v.symm,i⟩

theorem visibleVolume (b : Bond) (xs : Entries) (m t : Moment) (le : m.through t = true) :
    volume b m (seen xs t) = volume b m xs := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    unfold seen at *
    simp only [List.filter]
    split
    · simp only [volume,ih]
    · rename_i late
      have after : e.time.through m ≠ true := by
        intro early
        rw [←Bool.not_eq_true] at late
        rw [Moment.through_iff] at le late early
        omega
      simp [volume,ih,after]

theorem oldMissed (d s f x t) (h : Missed d s f t) (k : Separate d x) :
    Recovery.Missed (face d s) f x t ↔ Received (sued d.o s) f.breach.event d.rows 0 := by
  obtain ⟨⟨z,g⟩,debt,kind,due,le,_⟩ := h
  have fst : (face d s).p.first = sued d.o s := by cases s <;> rfl
  have tm : (face d s).due = deadline d s := by cases s <;> rfl
  have sh : shown (face d s) t = seen d.rows t := by cases s <;> rfl
  have pos : 0 < (sued d.o s).units := by
    have a := g.2.2.1.1
    cases s with
    | buyer => exact a.2.2.1
    | seller =>
      change 0 < d.o.cash.units
      rw [a.2.2.2.2.2]
      exact Nat.mul_pos a.2.2.1 a.2.1
  have other : x.id ≠ (face d s).p.second.key := by
    cases s
    · exact k.1
    · exact k.2.1
  have v := visibleVolume (sued d.o s) d.rows f.breach.event t le
  simp only [Recovery.Missed,faceLinked d t z g s,fst,tm,sh,g.2.1,pos,other,
    debt,kind,due,le,←received_iff,v,true_and,and_true]
  exact ⟨And.left, fun u => ⟨u,other⟩⟩



theorem recovery_iff (d s f x t b r) (h : Missed d s f t) (k : Separate d x) :
    Recovery.compensation (face d s) f x t = some (b,r) ↔
      Received (sued d.o s) f.breach.event d.rows 0 ∧ general d s f x t = some (b,r) := by
  have sh : shown (face d s) t = seen d.rows t := by cases s <;> rfl
  simp only [Recovery.claim,oldMissed _ _ _ _ _ h k,sh,general_iff,Entitled,h,k,DueLoss,true_and]



theorem second (d f x t b r) (ready : Facts d f.breach.event ⟨d.o.lot.units,0⟩)
    (cut : ∃ z, Facts d t z) (k : Separate d x) :
    general d .seller f x t = some (b,r) ↔
      Recovery.compensation (face d .seller) f x t = some (b,r) := by
  have short : Short d ⟨d.o.lot.units,0⟩ .seller :=
    Nat.mul_pos ready.2.2.1.1.2.2.1 ready.2.2.1.1.2.1
  constructor
  · intro ok
    have m := ((general_iff ..).mp ok).1
    exact (recovery_iff _ _ _ _ _ _ _ m k).mpr ⟨ready.2.2.2.2,ok⟩
  · intro ok
    obtain ⟨⟨_,a,g,u,v,_⟩,_⟩ := (Recovery.claim ..).mp ok
    have m : Missed d .seller f t := ⟨cut,a,g,u,v,_,ready,short⟩
    exact ((recovery_iff _ _ _ _ _ _ _ m k).mp ok).2

end Dogma.PartialExchange
