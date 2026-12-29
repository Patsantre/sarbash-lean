import Dogma.Coalitions

set_option autoImplicit false
namespace Dogma.Cession.Votes.PactQuorum.Coalitions

open Plural.Active (FileAt Tape debtor)

def transfer (d : Dossier) (a : Option Pact) (t : Moment) :=
  PartnerPact.project d.x.right d.x.move (bargain d.x d.marks) d.xs
    ((evaluate d a t).getD false)

def Moved (d : Dossier) (a : Option Pact) (t : Moment) :=
  PartnerPact.Full d.x.right d.x.move (bargain d.x d.marks) ∧ Admitted d a t

theorem transfer_iff (d a t f) :
    transfer d a t = some f ↔ Moved d a t ∧ f = afterFile d := by
  rw [transfer,PartnerPact.project_iff,PartnerPact.getD_iff,passed]
  simp only [Moved,afterFile,and_assoc]


theorem witness (d a t) :
    Moved d a t ↔ Valid d a ∧ ∃ c∈options d.x a, PactQuorum.Moved d c t := by
  constructor
  · rintro ⟨f,v,r,c,m,g⟩
    exact ⟨v,c,m,f,v.2 c m,r,g⟩
  · rintro ⟨v,c,m,f,_,r,g⟩
    exact ⟨f,v,r,c,m,g⟩

theorem sameFile {d a t} (h : Moved d a t) {c} (h' : PactQuorum.Moved d c t) :
    transfer d a t=PactQuorum.transfer d c t :=
  ((transfer_iff ..).mpr ⟨h,rfl⟩).trans ((PactQuorum.transfer_iff ..).mpr ⟨h',rfl⟩).symm

open Plural.Active

def view (d : Dossier) (a : Option Pact) (u : Plural.Active.Effect) (v : Priority)
    (q : Tape) (t : Moment) (p : Person) := do
  let f ← transfer d a t
  guard (Outsider.clearTape d.x.move q t)
  Balance.check u v f q t p

def History (d : Dossier) (a : Option Pact) (u : Plural.Active.Effect) (v : Priority)
    (q : Tape) (t : Moment) (z : Plural.Passive.Book) :=
  let f := afterFile d
  let events := scope f q t
  Moved d a t ∧ Outsider.clearTape d.x.move q t = true ∧ Coherent f events ∧
    Moves u v f events.demands (start f) events.handovers z

theorem view_check (d a u v q t p y) :
    view d a u v q t p = some y ↔ Moved d a t ∧ Outsider.clearTape d.x.move q t = true ∧
      Balance.check u v (afterFile d) q t p = some y := by
  unfold view
  simp only [bind,Option.bind_eq_some,transfer_iff]
  cases h : Outsider.clearTape d.x.move q t <;> simp [guard,h,and_assoc]

theorem view_iff (d a u v q t p y) :
    view d a u v q t p = some y ↔ Holder d p ∧ ∃ z, History d a u v q t z ∧
      Balance.response (afterFile d) v q t p z.due = y := by
  rw [view_check,Balance.result,holders]
  constructor
  · rintro ⟨m,c,i,z,r,w,e⟩
    exact ⟨i,z,⟨m,c,r,w⟩,e⟩
  · rintro ⟨i,z,⟨m,c,r,w⟩,e⟩
    exact ⟨m,c,i,z,r,w,e⟩

theorem conserved {d a u v q t z} (h : History d a u v q t z) :
    z.due + Plural.sum z.credits = d.x.right.b.units := by
  exact (Plural.Active.conserved h.2.2.2).1

theorem closed_iff (d a u v q t p) :
    view d a u v q t p = some .closed ↔ Holder d p ∧
      ∃ z, History d a u v q t z ∧ Plural.sum z.credits = d.x.right.b.units := by
  rw [view_check,Balance.closed_iff,holders]
  simp only [Plural.Active.evaluate_iff]
  constructor
  · rintro ⟨m,c,i,z,⟨r,w⟩,e⟩
    have h : History d a u v q t z := ⟨m,c,r,w⟩
    exact ⟨i,z,h,by simpa [e] using conserved h⟩
  · rintro ⟨i,z,h,e⟩
    have k := conserved h
    exact ⟨h.1,h.2.1,i,z,h.2.2,by omega⟩

theorem all_closed {d a u v q t p} (h : view d a u v q t p = some .closed) (k) :
    view d a u v q t k = some .closed ↔ Holder d k := by
  rw [closed_iff,and_iff_left ((closed_iff ..).mp h).2]



theorem jointHistory (d a u v q t z) :
    History d a u v q t z ↔
      Valid d a ∧ ∃ c∈options d.x a, PactQuorum.History d c u v q t z := by
  constructor
  · rintro ⟨m,k⟩
    obtain ⟨p,c,b,r⟩ := (witness ..).mp m
    exact ⟨p,c,b,r,k⟩
  · rintro ⟨p,c,b,r,k⟩
    exact ⟨(witness ..).mpr ⟨p,c,b,r⟩,k⟩

theorem payment_iff (d a u v t l w p y) (h : Presented d l w t) :
    view d a u v ⟨[l],[w]⟩ t p = some y ↔
      Moved d a t ∧ Holder d p ∧
      y = (if d.x.right.b.units ≤ w.what.units then .closed else
        .ready (d.x.right.b.units - w.what.units) (l.what.creditor == p)
          (.only l.what.creditor)) := by
  constructor
  · intro i
    have m := ((view_check ..).mp i).1
    obtain ⟨_,c,_,k⟩ := (witness ..).mp m
    unfold view at i
    rw [sameFile m k] at i
    exact ⟨m,((PactQuorum.payment_iff _ c u v t l w p y h).mp i).2⟩
  · rintro ⟨m,r⟩
    obtain ⟨_,c,_,k⟩ := (witness ..).mp m
    unfold view
    rw [sameFile m k]
    exact (PactQuorum.payment_iff _ c u v t l w p y h).mpr ⟨k,r⟩

end Dogma.Cession.Votes.PactQuorum.Coalitions
