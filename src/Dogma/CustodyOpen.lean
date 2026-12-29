import Dogma.CustodyCite

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.During.Custody
open Receipt Later Redress Redress.Cooperate ByPosition
open ByPosition.EarlyReceiptReference


def before (u : Relation) (cs : Citations) (v : When) (i : Input) : Option Book := do
  let x ← Copies.audit u i.ledger
  if i.offer.all (fun o => retained i.ledger x o || Denials.second v i x o || admitAt u cs v i x o)
    then some x else none

def Open (u : Relation) (cs : Citations) (v : When) (i : Input) (x : Book) :=
  Copies.RecordedAt u i.ledger x ∧
  ∀ o,i.offer=some o → (Unspent i.ledger x o ∨ Denials.Separate v i x o) ∨ CiteAt u cs v i x o

theorem before_iff (u cs v i x) : before u cs v i=some x ↔ Open u cs v i x := by
  simp only [before,Open,bind,Option.bind_eq_some,Defects.if_result,Option.some.injEq,
    Copies.audit_iff]
  cases i.offer <;> simp [Option.all,retained_iff,Denials.second_iff,cite]

theorem old {u v i x} (cs) (h : Past.inspect u v i=some x) : before u cs v i=some x := by
  obtain ⟨a,b⟩ := (Past.inspect_iff ..).mp h
  exact (before_iff ..).mpr ⟨a,fun o m => .inl (b o m)⟩

theorem gap {u cs v i x} (h : before u cs v i=some x) (k : Past.inspect u v i=none) :
    ∃ o,i.offer=some o ∧ CiteAt u cs v i x o := by
  obtain ⟨a,b⟩ := (before_iff ..).mp h
  have z : ¬ Past.Course u v i x := by rw [←Past.inspect_iff,k];simp
  cases g : i.offer with
  | none => exact False.elim (z ⟨a,by simp [g]⟩)
  | some o =>
    rcases b o g with p|p
    · exact False.elim (z ⟨a,by simpa [g] using p⟩)
    exact ⟨o,rfl,p⟩

def view (u : Relation) (cs : Citations) (w : Past.Sequence) (clock : Window)
    (v : When) (scope : Scope) (c : Cause) (i : Input) :=
  (before u cs v i).map fun x =>
    (Past.history w v i x,decideOn clock v scope c (Past.screened w v i x) x)

theorem view_iff (u cs w clock v scope c i h r) :
    view u cs w clock v scope c i=some (h,r) ↔
      ∃ x,Open u cs v i x ∧ Past.history w v i x=h ∧
        decideOn clock v scope c (Past.screened w v i x) x=r := by
  rw [view,Option.map_eq_some']
  simp only [before_iff,Prod.mk.injEq]

theorem preserve {u w clock v scope c i h r} (cs)
    (j : Past.read u w clock v scope c i=some (h,r)) :
    view u cs w clock v scope c i=some (h,r) := by
  obtain ⟨x,k,f,y⟩ := (Past.read_iff ..).mp j
  exact (view_iff ..).mpr ⟨x,(before_iff ..).mp (old cs ((Past.inspect_iff ..).mpr k)),f,y⟩

theorem range (u cs w clock v scope c i z) :
    (view u cs w clock v scope c i).bind (fun y => y.2.protectedPart)=some z ↔
      ∃ x,Open u cs v i x ∧ Covered clock v scope (Past.screened w v i x) x z := by
  simp only [view,←before_iff,←During.allowed_iff]
  cases before u cs v i <;> simp [decideOn,Option.map,Option.bind]

theorem money {u cs w clock v scope c i h r} (k : view u cs w clock v scope c i=some (h,r)) :
    Received r.account.original i.ledger.file.cut (i.ledger.entries.map Entry.paid)
      (total i.ledger.entries) ∧
    total i.ledger.entries + r.account.left=r.account.original.units := by
  obtain ⟨x,f,_,rfl⟩ := (view_iff ..).mp k
  exact Copies.money f.1 v
end Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.During.Custody
