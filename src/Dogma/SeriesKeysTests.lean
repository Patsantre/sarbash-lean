import Dogma.SeriesExtensionTrials
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 52000
namespace Dogma.Repeat.Slice.Resolution.Next
open Life Life.Ledger Revision Integrated Common Series Series.Dates

theorem freshPayment (q b z) (ok : Public.tryRepayment q b=.ok z)
    (x) (paid : x ∈ b.transfers) :
    Unused q.atDays x.id ∧
      ∀ h : Integrated.Report, h.history=Calendar.ledger q.atDays →
        x.id ∉ Pathway.reserved q.atDays.source h := by
  obtain ⟨_,_,ok',_⟩ := positive _ _ _ ok
  have facts := (ok'.2.2.2.2 x paid).2.2.2
  exact ⟨facts.1,fun h eq => sharedReservation _ _ h eq facts.1 (fun e m => (facts.2 e m).1)⟩

namespace Check
def note (p : Path) (link : Option Model.Link) (marks : List Model.Recourse := []) :=
  let q := one 1 none p
  let i := q.atDays.source
  let s := i.base.story
  let r := {s.rules with link:=link,reimbursements:=marks}
  let src := {i with base:={i.base with story:={s with rules:=r}}}
  {q with atDays:={q.atDays with source:=src}}
def probe (p : Path) (k : Nat) :=
  let docs := [note p (some ⟨6,5,2,some 3⟩),note p (some ⟨6,2,2,some 5⟩),
               note p none [⟨6,5,p⟩],note p (some ⟨5,2,2,some 3⟩),
               note p (some ⟨6,2,5,some 3⟩)]
  docs.map fun q => step q ⟨1,[cash k 4 p]⟩

def rejects := [Outcome.bad,.bad,.bad,.bad,.yes 1]
def accepts := List.replicate 5 (Outcome.yes 1)

theorem neitherPath :
    probe .refund 5=rejects ∧ probe .repeatRegress 5=rejects ∧
    probe .refund 7=accepts ∧ probe .repeatRegress 7=accepts :=
  ⟨rfl,rfl,rfl,rfl⟩

end Check
end Dogma.Repeat.Slice.Resolution.Next
