import Dogma.PlacedNotice
import Dogma.ImmediateCut
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Dogma.Repeat.Immediate
open Life Life.Ledger Mixed Revision Integrated

structure Link where
  discharge : EventId
  repeatAt : EventId
  preventable : Dogma.Evidence
  noDemand : Bool

def Stamp.step (s : Stamp) := Step.made ⟨s.time.day,s.time.pos⟩ s.prompt

def Link.join (x : Link) (a b : Step) : Supplement :=
  ⟨x.discharge,x.repeatAt,a,b,x.preventable,x.noDemand⟩



def channel (x : Link) (s : Packet) : Except Fault Supplement :=
  if s.sent.exhaustive≠.yes ∨ s.delivered.exhaustive≠.yes then .error .partialRecord
  else match known s.asOf s.mail with
    | [] => .ok (x.join .absent .absent)
    | [m] => .ok (x.join m.sent.step (((arrival s.asOf m).map Stamp.step).getD .absent))
    | _ => .error .several

def Channel (x : Link) (s : Packet) (a : Supplement) :=
  s.sent.exhaustive=.yes ∧ s.delivered.exhaustive=.yes ∧
  ((known s.asOf s.mail=[] ∧ a=x.join .absent .absent) ∨
   ∃ m, known s.asOf s.mail=[m] ∧
     a=x.join m.sent.step (((arrival s.asOf m).map Stamp.step).getD .absent))

theorem channel_iff (x s a) : channel x s=.ok a ↔ Channel x s a := by
  unfold channel Channel
  split
  · rename_i h
    rcases h with h|h <;> simp [h]
  rename_i h
  simp [not_or] at h
  cases known s.asOf s.mail with
  | nil => simp [h,eq_comm]
  | cons m ms => cases ms <;> simp [h,eq_comm]

private def dayResult (i : Integrated.Request) (x : Link) (s : Packet) (r : Reading) :
    Except Fault (Answer × Observation) := do
  let u ← docket i x.discharge s
  let a ← channel x s
  match Repeat.inspect i strict a r with
  | .error e => .error (.history e)
  | .ok (.error k) => .error (.noRepeat k)
  | .ok (.ok o) =>
    if o.episode.obligation≠u.duty ∨ o.possible=[] then .error .clash
    else .ok (u,o)

private theorem dayResult_iff (i x s r u o) :
    dayResult i x s r=.ok (u,o) ↔
    docket i x.discharge s=.ok u ∧ (∃ a, Channel x s a ∧
      Repeat.inspect i strict a r=.ok (.ok o)) ∧ o.episode.obligation=u.duty ∧ o.possible≠[] := by
  simp only [dayResult,bind,Except.bind,←channel_iff]
  cases docket i x.discharge s with
  | error => simp
  | ok a =>
    cases channel x s with
    | error => simp
    | ok b =>
      simp only [Except.ok.injEq,exists_eq_left']
      cases e : Repeat.inspect i strict b r with
      | error => simp
      | ok c =>
        cases c with
        | error => simp
        | ok d =>
          by_cases g : d.episode.obligation≠a.duty ∨ d.possible=[]
          · simp only [if_pos g,Except.ok.injEq]
            exact iff_of_false (by simp) (by
              rintro ⟨rfl,rfl,y,z⟩
              exact g.elim (fun bad => bad y) z)
          simp only [if_neg g,Except.ok.injEq,Prod.mk.injEq]
          simp [not_or] at g
          exact ⟨fun ⟨h,j⟩ => ⟨h,j,h ▸ j ▸ g⟩,fun a => ⟨a.1,a.2.1⟩⟩




def combine (i : Integrated.Request) (x : Link) (s : Packet) (r : Reading) :
    Except Fault (Answer × Observation) :=
  if simultaneous i s then dayResult i x s r else .error .notCurrent

theorem together_iff (i x s r u o) :
    combine i x s r=.ok (u,o) ↔ OneCut i s ∧
    docket i x.discharge s=.ok u ∧ (∃ a, Channel x s a ∧
      Repeat.inspect i strict a r=.ok (.ok o)) ∧ o.episode.obligation=u.duty ∧ o.possible≠[] := by
  simp only [combine,←dayResult_iff,←simultaneous_iff]
  cases simultaneous i s <;> simp

end Dogma.Repeat.Immediate
