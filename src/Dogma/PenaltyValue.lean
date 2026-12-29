import Dogma.ForfeitSource



set_option autoImplicit false
namespace Dogma.Forfeit.Value
open Redress
def token (a : Title) := {a with countervalue:=.money 0}
def circumstances (a : Title) (d : Day) (s : Moment) :=
  let i := d.file.breach
  a.obligation=i.debt ∧ i.event.inside a.effective s=true ∧
    (∀ t, a.expires=some t → i.event.earlier t=true) ∧ Kind a.cause i.kind d.late
theorem shape (u v a d s) : status u v a d s=.yes ↔
    circumstances a d s ∧ Fault.liable (Fault.resolve u v d.file s)=.yes ∧
    ∃ c, a.countervalue=.money c := by
  rw [right]
  simp only [Covered,circumstances,and_assoc,and_left_comm,and_comm]

def idea (u v) (a : Title) (d : Day) (s : Moment) (value : Evidence) :=
  if Foreign.money a.countervalue then none
  else if status u v (token a) d s=.yes then some value else none
theorem condition (u v a d s value w) : idea u v a d s value=some w ↔
    (¬∃ c, a.countervalue=.money c) ∧ circumstances a d s ∧
    Fault.liable (Fault.resolve u v d.file s)=.yes ∧ value=w := by
  have h : status u v (token a) d s=.yes ↔ circumstances a d s ∧
      Fault.liable (Fault.resolve u v d.file s)=.yes := by
    rw [shape]
    exact ⟨fun p => ⟨p.1,p.2.1⟩, fun p => ⟨p.1,p.2,0,rfl⟩⟩
  unfold idea
  by_cases e : Foreign.money a.countervalue=true
  · simp [e,(Foreign.money_iff _).mp e]
  · have i := mt (Foreign.money_iff _).mpr e
    simp [e,i,h,and_assoc]
theorem exclusive (u v a d s value w) (h : idea u v a d s value=some w) :
    status u v a d s=.no := by
  have k := mt (Foreign.money_iff _).mp ((condition ..).mp h).1
  cases g : Foreign.money a.countervalue
  · simp [status,applies,g]
  exact False.elim (k g)
theorem possible (u v a d s) (h : status u v a d s=.yes)
    (o : Object) (k : ¬∃ c, o=.money c) :
    idea u v {a with countervalue:=o} d s .yes=some .yes ∧
    status u v {a with countervalue:=o} d s=.no := by
  obtain ⟨b,p,_⟩ := (shape ..).mp h
  have i : idea u v {a with countervalue:=o} d s .yes=some .yes :=
    (condition ..).mpr ⟨k,b,p,rfl⟩
  exact ⟨i,exclusive _ _ _ _ _ _ _ i⟩




structure Appraisal where
  asset : Object
  quantity : Nat
  coin : Key
  worth : Nat
  evidence : Evidence
def compared (u v) (a : Title) (d : Day) (s : Moment) (k : Evidence)
    (q : Appraisal) (currency : Key) :=
  if idea u v a d s k=some .yes ∧ q.asset=a.countervalue ∧ 0<q.quantity ∧
      q.coin=currency ∧ q.evidence=.yes ∧ 0<q.worth then some q.worth else none
theorem parallel (u v a d s k q c n) : compared u v a d s k q c=some n ↔
    (¬∃ r, a.countervalue=.money r) ∧ circumstances a d s ∧
    Fault.liable (Fault.resolve u v d.file s)=.yes ∧ k=.yes ∧
    q.asset=a.countervalue ∧ 0<q.quantity ∧ q.coin=c ∧ q.evidence=.yes ∧
    0<q.worth ∧ q.worth=n := by
  simp [compared,condition,and_assoc]
end Dogma.Forfeit.Value
