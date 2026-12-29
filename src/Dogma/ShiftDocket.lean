import Dogma.ShiftNecessary
set_option autoImplicit false
namespace Dogma.Injury.Preparation.Shift
open Production (Pact Asset Slot accessible use)
open Plant (Order Link record)

open Production.Supply (atDate)




def assess (f : Case) (p : Order) (ls : List Link) (fs : List Finding) :=
  if inspect f p ls fs && review f && decide (p.duty=f.debt) &&
    decide (f.project=.plant p.job) && p.seen==f.cut &&
    p.due.through f.untilTime then some (received f,atDate p) else none

def Complete (f : Case) (p : Order) (ls : List Link) (fs : List Finding) :=
  Linked f p ls fs ∧ Reviewed f ∧ p.duty=f.debt ∧ f.project=.plant p.job ∧
  p.seen=f.cut ∧ p.due.through f.untilTime=true

theorem assess_iff (f p ls fs ns cost) :
    assess f p ls fs=some (ns,cost) ↔ Complete f p ls fs ∧ received f=ns ∧ atDate p=cost := by
  simp [assess,Complete,Defects.if_result,inspect_iff,review_iff,and_assoc]

def Examined (f : Case) (p : Order) (ls : List Link) (fs : List Finding)
    (ns : List Note) (d : Pact) :=
  ∃ l ∈ ls, l.deed=d ∧ ∃ a ∈ fs, a.deed=d ∧ a.note ∈ ns ∧
    a.note.action=record p d l.id ∧ a.note.reasons≠[] ∧
    d.signed.through f.untilTime=true ∧ d.known.through a.note.time=true

theorem notice_iff (f p ls fs ns cost d) (ok : assess f p ls fs=some (ns,cost)) :
    Supports p d ↔ Examined f p ls fs ns d := by
  obtain ⟨⟨⟨_,_,_,all,each,out⟩,k,_⟩,rfl,_⟩ := (assess_iff ..).mp ok
  constructor
  · intro support
    obtain ⟨l,m,rfl⟩ := all _ support
    obtain ⟨a,u,z,h⟩ := (each l m).2
    have v := (out a u).1
    obtain ⟨⟨b,_⟩,known,why⟩ := k.2.2.2 a.note ((notes_iff ..).mp v)
    rw [h] at b known
    exact ⟨l,m,rfl,a,u,z,v,h,why,b.2.2.2.2.1,known⟩
  · rintro ⟨l,m,rfl,_⟩
    exact (each _ m).1

theorem indispensable (f p ls fs ns n d i) (ok : assess f p ls fs=some (ns,some n))
    (mode : p.missing=.material i) (lost : atDate (without p d)≠some n) :
    Examined f p ls fs ns d := by
  exact (notice_iff _ _ _ _ _ _ _ ok).mp
    (necessary p d i n mode ((assess_iff ..).mp ok).2.2 lost)

theorem tooEarly (f : Case) (p : Order) (ls fs ns n) (d : Pact) (i) (mode : p.missing=.material i)
    (lost : atDate (without p d)≠some n) (early : d.signed.through f.untilTime=false) :
    assess f p ls fs≠some (ns,some n) := by
  intro ok
  obtain ⟨_,_,_,_,_,_,_,_,_,past,_⟩ := indispensable _ _ _ _ _ _ _ _ ok mode lost
  simp [early] at past



theorem allActions (f p ls fs ns cost a) (ok : assess f p ls fs=some (ns,cost)) :
    (∃ n ∈ ns, n.action=a) ↔ Scope f a ∧ a.aimed=.yes := by
  obtain ⟨⟨_,k,_⟩,rfl,_⟩ := (assess_iff ..).mp ok
  exact considers f ((review_iff ..).mpr k) a
end Dogma.Injury.Preparation.Shift
