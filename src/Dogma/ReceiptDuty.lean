import Dogma.Presumption
import Dogma.Instalments



set_option autoImplicit false
namespace Dogma.Receipt

inductive Transaction where | bank | carriage | land
  deriving DecidableEq, Repr
inductive RecordOf where | instruction | executed | waybill | title
  deriving DecidableEq, Repr

def external (t : Transaction) (k : RecordOf) :=
  match t, k with
  | .bank, .executed | .carriage, .waybill | .land, .title => true
  | _, _ => false

theorem external_iff (t : Transaction) (k : RecordOf) :
    external t k = true ↔ (t = .bank ∧ k = .executed) ∨
      (t = .carriage ∧ k = .waybill) ∨ (t = .land ∧ k = .title) := by
  cases t <;> cases k <;> decide

structure Address where
  debt : Key
  event : Key
  sender : Person
  recipient : Person
  whenAt : Moment
  deriving DecidableEq, Repr

structure Scene where
  b : Bond
  transfer : Item Delivery
  accepted : Bool
  cut : Moment
  ask : Option Address
  paper : Option DebtPaper
  canReturn : Bool
  policy : Instalments.Policy
  deriving DecidableEq, Repr

def Scene.proper (s : Scene) :=
  s.b.direct s.transfer && s.b.debtor != s.b.creditor &&
  decide (s.transfer.what.units ≤ s.b.units) && s.transfer.time.through s.cut

def Fit (s : Scene) :=
  Qualifies s.b s.transfer ∧ s.b.debtor ≠ s.b.creditor ∧
    s.transfer.what.units ≤ s.b.units ∧ s.transfer.time.through s.cut = true

theorem proper_iff (s : Scene) : s.proper = true ↔ Fit s := by
  simp [Scene.proper,Fit,direct_iff,and_assoc]

def Scene.request (s : Scene) := s.ask.any fun a =>
  a.debt == s.b.key && a.event == s.transfer.uid && a.sender == s.b.debtor &&
    a.recipient == s.b.creditor && a.whenAt.through s.transfer.time

def Asked (s : Scene) := ∃ a, s.ask = some a ∧ a.debt = s.b.key ∧
  a.event = s.transfer.uid ∧ a.sender = s.b.debtor ∧ a.recipient = s.b.creditor ∧
    a.whenAt.through s.transfer.time = true

theorem request_iff (s : Scene) : s.request = true ↔ Asked s := by
  unfold Scene.request Asked
  cases s.ask <;> simp [Option.any,and_assoc]

inductive Part where | each | last
  deriving DecidableEq, Repr
inductive Loss where | always | onRequest
  deriving DecidableEq, Repr
structure Mode where
  part : Part
  loss : Loss
  deriving DecidableEq, Repr

def Scene.related (s : Scene) (m : Mode) :=
  s.paper.any (fun p => relates s.b p s.transfer.time) &&
    (m.part == .each || s.transfer.what.units == s.b.units)

def Applies (s : Scene) (m : Mode) :=
  (∃ p, s.paper = some p ∧ Issued s.b p s.transfer.time) ∧
  (m.part = .each ∨ s.transfer.what.units = s.b.units)

theorem related_iff (s : Scene) (m : Mode) : s.related m = true ↔ Applies s m := by
  unfold Scene.related Applies
  cases s.paper <;> simp [Option.any,issued_iff]

structure Need where
  signed : Bool
  original : Bool
  lossMark : Bool
  deriving DecidableEq, Repr

def expect (s : Scene) (m : Mode) : Need :=
  let mark := s.related m && !s.canReturn && (m.loss == .always || s.request)
  ⟨s.request || mark, s.related m && s.canReturn, mark⟩

def possible (s : Scene) := Instalments.admissible (s.policy.forDebt s.b) s.transfer

def Possible (s : Scene) :=
  (Qualifies s.b s.transfer ∧ s.transfer.what.units = s.b.units) ∨
    Instalments.Divisible (s.policy.forDebt s.b) s.transfer

theorem possible_iff (s) : possible s = true ↔ Possible s := by
  simp [possible,Possible,Instalments.admissible_iff,Instalments.Policy.forDebt]

def due (s : Scene) (m : Mode) :=
  if s.proper && s.accepted && possible s then some (expect s m) else none

def Mark (s : Scene) (m : Mode) :=
  Applies s m ∧ s.canReturn = false ∧ (m.loss = .always ∨ Asked s)

def Required (s : Scene) (m : Mode) (n : Need) :=
  Fit s ∧ s.accepted = true ∧ Possible s ∧
    (n.signed = true ↔ Asked s ∨ Mark s m) ∧
    (n.original = true ↔ Applies s m ∧ s.canReturn = true) ∧
    (n.lossMark = true ↔ Mark s m)

theorem due_iff (s : Scene) (m : Mode) (n : Need) :
    due s m = some n ↔ Required s m n := by
  cases n with
  | mk a b c =>
    simp only [due,Required,Mark,← possible_iff,← proper_iff,← related_iff,← request_iff,expect]
    split
    · next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨p,q⟩,r⟩ := h
      simp [p,q,r,and_assoc]
      cases a <;> cases b <;> cases c <;> simp [and_assoc]
    · next h =>
      simp only [Bool.and_eq_true] at h
      exact ⟨(fun u => by cases u),fun z => False.elim (h ⟨⟨z.1,z.2.1⟩,z.2.2.1⟩)⟩

structure Return where
  number : Key
  original : Bool
  written : Option Nat
  deriving DecidableEq, Repr

structure Reply where
  address : Address
  separate : Option Nat
  lossMark : Bool
  returned : Option Return
  deriving DecidableEq, Repr

def addressed (s : Scene) (a : Address) :=
  a.debt == s.b.key && a.event == s.transfer.uid && a.sender == s.b.creditor &&
  a.recipient == s.b.debtor && a.whenAt.inside s.transfer.time s.cut

def returned (s : Scene) (r : Reply) :=
  s.canReturn && s.paper.any fun p => relates s.b p s.transfer.time &&
    r.returned.any fun z => z.original && z.number == p.number

def fulfilled (s : Scene) (r : Reply) : Need :=
  let ok := addressed s r.address
  let back := returned s r
  let own := r.separate == some s.transfer.what.units
  let endorsed := back && r.returned.any (fun z => z.written == some s.transfer.what.units)
  ⟨ok && (own || endorsed),ok && back, ok && !s.canReturn && own && r.lossMark⟩

def Directed (s : Scene) (a : Address) :=
  a.debt = s.b.key ∧ a.event = s.transfer.uid ∧ a.sender = s.b.creditor ∧
  a.recipient = s.b.debtor ∧ s.transfer.time.through a.whenAt = true ∧ a.whenAt.through s.cut = true

def Returned (s : Scene) (r : Reply) :=
  s.canReturn = true ∧ ∃ p, s.paper = some p ∧ Issued s.b p s.transfer.time ∧
    ∃ z, r.returned = some z ∧ z.original = true ∧ z.number = p.number

theorem addressed_iff (s : Scene) (a : Address) : addressed s a = true ↔ Directed s a := by
  simp [addressed,Directed,Moment.inside,and_assoc]

theorem returned_iff (s : Scene) (r : Reply) : returned s r = true ↔ Returned s r := by
  unfold Returned returned
  cases s.paper <;> cases r.returned <;> simp [Option.any,issued_iff,and_assoc]

theorem signed_iff (s : Scene) (r : Reply) :
    (fulfilled s r).signed = true ↔ Directed s r.address ∧
      (r.separate = some s.transfer.what.units ∨
        Returned s r ∧ ∃ z, r.returned = some z ∧ z.written = some s.transfer.what.units) := by
  simp only [fulfilled,← returned_iff,← addressed_iff]
  cases r.returned <;> simp [Option.any]

theorem mark_iff (s : Scene) (r : Reply) :
    (fulfilled s r).lossMark = true ↔ Directed s r.address ∧ s.canReturn = false ∧
      r.separate = some s.transfer.what.units ∧ r.lossMark = true := by
  simp [fulfilled,addressed_iff,and_assoc]

theorem original_iff (s : Scene) (r : Reply) :
    (fulfilled s r).original = true ↔ Directed s r.address ∧ Returned s r := by
  simp [fulfilled,addressed_iff,returned_iff]



def physical (s : Scene) (a : Reply) :=
  a.address.sender == s.b.creditor && a.address.recipient == s.b.debtor &&
    a.address.whenAt.inside s.transfer.time s.cut && returned s a

theorem physical_iff (s a) : physical s a=true ↔
    a.address.sender=s.b.creditor ∧ a.address.recipient=s.b.debtor ∧
    s.transfer.time.through a.address.whenAt=true ∧ a.address.whenAt.through s.cut=true ∧
    Returned s a := by
  simp [physical,Moment.inside,returned_iff,and_assoc]

end Dogma.Receipt
