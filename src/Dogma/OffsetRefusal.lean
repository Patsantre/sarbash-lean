import Dogma.OffsetPrefix
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Dogma.Offset.Register.Audit
open Portions



inductive Refusal where
  | ineligible | exhausted | zero | excess
  deriving Repr, DecidableEq

def stamped (f : Hearing.File) (c : Copy) (e : Event) :=
  {f with d:=changeNotice f.d {c.text with received:=some e.time}}

def volume (p : Policy) (s : Ledger) (c : Copy) (f : Hearing.File) :=
  decideOn p.volume (room s f.d.active) (room s f.d.passive) c.text.amount

def refusal (p : Policy) (s : Ledger) (e : Event) (c : Copy) (f : Hearing.File) :
    Option Refusal :=
  match Hearing.verdict p.law (stamped f c e) e.time with
  | .no => some (if c.text.amount=0 then .zero else .ineligible)
  | .unknown | .conflict => none
  | .yes =>
    match volume p s c f with
    | .unspent => some .exhausted
    | .zero => some .zero
    | .tooMuch => some .excess
    | _ => none

def Served (p : Policy) (s : Ledger) (e : Event) (c : Copy) (who : Person) (f : Hearing.File) :=
  c.act=f.d.notice.uid ∧ c.text=f.d.notice.what ∧ e.deal=f.d.notice.deal ∧
  f.d.notice.what.received=none ∧ f.d.notice.time.through e.time=true ∧
  who=c.text.toParty ∧ s.seen c.act=false ∧ p.law.view.early=.whenReceived

def Basis (p : Policy) (s : Ledger) (e : Event) (c : Copy) (f : Hearing.File) (why : Refusal) : Prop :=
  let v := Hearing.verdict p.law (stamped f c e) e.time
  let m := min (room s f.d.active) (room s f.d.passive)
  match why with
  | .ineligible => v=Evidence.no ∧ c.text.amount≠0
  | .exhausted => v=Evidence.yes ∧ m=0
  | .zero => v=Evidence.no ∧ c.text.amount=0 ∨ v=Evidence.yes ∧ 0<m ∧ c.text.amount=0
  | .excess => v=Evidence.yes ∧ 0<m ∧ p.volume=Portions.Reading.exact ∧ m<c.text.amount

theorem stops (v : Portions.Reading) (a b n : Nat) :
    (decideOn v a b n=.unspent ↔ min a b=0) ∧
    (decideOn v a b n=.zero ↔ 0<min a b ∧ n=0) ∧
    (decideOn v a b n=.tooMuch ↔ 0<min a b ∧ v=.exact ∧ min a b<n) := by
  cases v <;> simp [decideOn] <;> (repeat' split) <;> simp <;> omega

theorem refusal_iff (p s e c f w) : refusal p s e c f=some w ↔ Basis p s e c f w := by
  have z := stops p.volume (room s f.d.active) (room s f.d.passive) c.text.amount
  change (volume p s c f=.unspent ↔ _) ∧ (volume p s c f=.zero ↔ _) ∧ (volume p s c f=.tooMuch ↔ _) at z
  cases t : Hearing.verdict p.law (stamped f c e) e.time <;>
    cases w <;> simp [refusal,Basis,t,←z.1,←z.2.1,←z.2.2] <;>
    cases volume p s c f <;> first | solve | simp | split <;> simp_all

theorem whyStop (p s e c who f i) :
    decideAct p s e c who f=some (.stop i) ↔
    i=c.act ∧ Served p s e c who f ∧ ∃ w, Basis p s e c f w := by
  simp only [← refusal_iff,Served,decideAct]
  split
  · rename_i h
    simp only [ne_eq] at h
    constructor
    · intro a; contradiction
    · rintro ⟨_,⟨a,b,d,g,k,_⟩,_⟩; simp [a,b,d,g,k] at h
  rename_i ok
  simp at ok
  obtain ⟨a,b,d,g,k⟩ := ok
  simp only [and_iff_right a,and_iff_right b,and_iff_right d,and_iff_right g,and_iff_right k]
  by_cases w : who=c.text.toParty
  · cases v : s.seen c.act
    · by_cases r : p.law.view.early=.whenReceived
      · cases z : Hearing.verdict p.law (stamped f c e) e.time <;>
          cases l : volume p s c f <;>
          unfold stamped at z <;> unfold volume at l <;>
          simp [refusal,stamped,volume,w,v,r,z,l,eq_comm]
      · simp [r,w,v]
    · simp [v,w]
  · simp [w]

end Dogma.Offset.Register.Audit
