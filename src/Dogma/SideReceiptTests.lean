import Dogma.SideReceiptAccount
import Dogma.SurplusMapTests
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 8000000
namespace Dogma.Repeat.ReturnBeforeExpense.SurplusMap.Apart
open Life Life.Ledger Mixed Revision Integrated Common Immediate Immediate.SeriesLink
open ReimbursementCost (Dossier actual comparison expense distinct Unique)
open Inbox.Bases
open TwoReturns (main priorMarks Interpretation)

namespace Tests
open Inbox.Bases.SecondLook.Trials (build pay debit demand packet askQ)
def file (d : Dossier) (g : Option Bool) : Dossier :=
  let old := d.prior.base.facts
  let f := {old with grounds:=fun j => if j=11 then some ⟨1,0,{refund:=g,surety:=some true}⟩ else old.grounds j}
  {d with prior:={d.prior with base:={d.prior.base with facts:=f}}}

def report (g) := examine (Trials.ask (file Trials.direct g))
def owned (r : Report) := r.original.strictAnswers.map (fun y => (y.own,y.entries))
def receipt (r : Report) := r.obstacle.map (fun u => (u.label,u.source,u.receipt,u.reason))
def connected := TwoReturns.Tests.connected
def row11 (s : E.Status) := some (debit 28 11 .refund,pay 11 2 1 6,pay 28 1 2 6,s)

theorem twoCauses :
    (report none).events=(report (some true)).events ∧
    (report (some false)).events=(report none).events ∧
    (report none).events.map Life.Event.id=[1,2,10,11,20,28,52,55] ∧
    receipt (report none)=row11 E.Status.unknown ∧
    receipt (report (some false))=row11 E.Status.excluded ∧
    receipt (report (some true))=none ∧
    owned (report none)=[] ∧ owned (report (some false))=[] ∧
    owned (report (some true))=[(Trials.second,[connected])] := by
  repeat' first | apply And.intro | rfl

theorem onlyOther :
    (report none).separateAmounts=[[connected]] ∧
    (report (some false)).separateAmounts=[[connected]] ∧
    (report (some true)).separateAmounts=[] ∧
    connected.charged=100 ∧ connected.received=100 ∧
    connected.returned=31 ∧ connected.decision=.due 2 1 100 69 ∧
    ((report none).original.checked).toOption.isSome=false ∧
    ((report (some false)).original.checked).toOption.isSome=false := by
  repeat' first | apply And.intro | rfl

def attempt (d : Dossier) := (examine (Trials.ask (file d none))).separateAmounts
def probe (j n : Nat) (rs : List Cash := [Trials.p55])
    (moves : List Model.Recourse := []) :=
  attempt (Trials.file j Trials.personalBook (rs:=rs) (own:=n) (extra:=moves))

theorem falsify :
    probe 11 6=[[connected]] ∧
    probe 11 7=[] ∧ probe 20 6=[] ∧
    probe 11 6 (moves:=[debit 28 20 .refund])=[] ∧
    probe 11 6 (moves:=[debit 28 11 .refund])=[] ∧
    probe 11 6 [{Trials.p55 with id:=28}]=[] ∧
    probe 11 6 [{Trials.p55 with source:=11}]=[] ∧
    attempt Trials.via11=[] := by
  repeat' first | apply And.intro | rfl

theorem oneReading :
    let i := Trials.ask (file Trials.direct none)
    ∃ u : Side, ∃ z v, u.reason=E.Status.unknown ∧ Admissible i u z v ∧
      ∃ x ∈ (v.result (portion i u.label.payment).file).items,
        x.event.source=20 ∧ Right (portion i u.label.payment).file v x 2 1 100 69 := by
  intro i
  let u : Side := ⟨debit 28 11 .refund,pay 11 2 1 6,pay 28 1 2 6,.unknown⟩
  have cut : (examine i).separateAmounts=[[connected]] := onlyOther.1
  have event : (examine i).obstacle=some u := rfl
  have line : [connected] ∈ (examine i).separateAmounts := by
    rw [cut]; exact List.mem_cons_self ..
  have k := (claim_iff i u 20 2 1 100 69).mp
    ⟨event,[connected],line,connected,List.mem_cons_self ..,rfl,rfl⟩
  obtain ⟨z,v,f,q⟩ := k
  exact ⟨u,z,v,rfl,f,q⟩

end Tests
end Dogma.Repeat.ReturnBeforeExpense.SurplusMap.Apart
