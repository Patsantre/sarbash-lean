import Dogma.TakeoverConduct
import Dogma.RestraintDuty




set_option autoImplicit false
namespace Dogma.Assumption.Takeover.Conduct.Joined
open RestraintDuty

structure Case where
  scope : Scope
  text : Text
  signatures : List Signature
  term : Window
  transferable : Evidence
  events : RestraintDuty.Record

def original (i : Case) := i.text.subject
def incoming (i : Case) := {original i with debtor:=i.text.ref.incoming}
def second (i : Case) (d : Moment) :=
  {i.term with starts:=Cession.Prospect.maxTime i.term.starts d}

theorem overlap (i d t) :
    (second i d).starts.through t=true ↔ i.term.starts.through t=true ∧ d.through t=true := by
  simp only [second,Cession.Prospect.maxTime]
  split <;> simp only [Moment.through_iff,Moment.before_iff] at * <;> omega

def beginAt (i : Case) (w : Word.View) :=
  (findings i.scope i.text i.signatures i.events.seen i.transferable w).bind
    (fun a => if Word.Status.both ∈ a.2 then some a.1 else none)

def Both (i : Case) (d : Moment) :=
  i.transferable=.yes ∧ Made i.scope i.text i.signatures i.events.seen d ∧
    (i.text.clause=.ordinary ∨ i.text.clause=.solidary)

theorem begin_iff (i w d) : beginAt i w=some d ↔ Both i d := by
  change _ ↔ i.transferable=.yes ∧ Made i.scope i.text i.signatures i.events.seen d ∧ _
  rw [←both (w:=w)]
  unfold beginAt Admits
  cases findings i.scope i.text i.signatures i.events.seen i.transferable w with
  | none => simp
  | some a =>
    obtain ⟨t,ps⟩ := a
    simp [Option.bind]
    constructor
    · rintro ⟨m,k⟩; exact ⟨_,⟨k,rfl⟩,m⟩
    · rintro ⟨_,⟨k,rfl⟩,m⟩; exact ⟨m,k⟩

def assess (i : Case) (w : Word.View) := do
  let d ← beginAt i w
  let a ← RestraintDuty.assess (original i) i.term i.events
  let b ← RestraintDuty.assess (incoming i) (second i d) i.events
  some (d,a,b)

def Evaluated (i : Case) (d : Moment) (a b : Shop.State) :=
  Both i d ∧ Defined (original i) i.term ∧ Defined (incoming i) (second i d) ∧
  Trace.Admissible i.events.acts ∧ Finding (original i) i.term i.events a ∧
  Finding (incoming i) (second i d) i.events b

theorem verdict (i w d a b) : assess i w=some (d,a,b) ↔ Evaluated i d a b := by
  have path : assess i w=some (d,a,b) ↔ beginAt i w=some d ∧
      RestraintDuty.assess (original i) i.term i.events=some a ∧
      RestraintDuty.assess (incoming i) (second i d) i.events=some b := by
    simp [assess,Option.bind_eq_some,and_assoc]
    constructor
    · rintro ⟨_,k,_,l,_,m,rfl,rfl,rfl⟩; exact ⟨k,l,m⟩
    · rintro ⟨k,l,m⟩; exact ⟨_,k,_,l,_,m,rfl,rfl,rfl⟩
  rw [path,begin_iff,assess_iff,assess_iff]
  exact ⟨fun ⟨h,⟨u,t,p⟩,v,_,q⟩ => ⟨h,u,v,t,p,q⟩,
    fun ⟨h,u,v,t,p,q⟩ => ⟨h,⟨u,t,p⟩,v,t,q⟩⟩

theorem origin {i w d a b} (h : assess i w=some (d,a,b)) :
    (original i).debtor=i.text.ref.original ∧
    (incoming i).debtor=i.text.ref.incoming ∧
    (original i).creditor=i.text.ref.creditor ∧ (incoming i).creditor=i.text.ref.creditor ∧
    (original i).object=(incoming i).object ∧ (incoming i).conduct=.abstain ∧
    (∀ p,p=i.text.ref.creditor ∨ p=i.text.ref.incoming →
       ∃ x∈i.signatures,x.text=i.text ∧ x.time.through d=true ∧ x.who=p) := by
  have z := (verdict ..).mp h
  have m := z.1.2.1
  exact ⟨m.1.2.2.2.1,rfl,m.1.2.2.1,m.1.2.2.1,rfl,z.2.2.1.1,
    (partiesAt _ _ _ _ _ m).2.2.2.1⟩

theorem ownAct {i w d a} (h : assess i w=some (d,a,.violation)) :
    ∃ x∈i.events.acts,x.what.actor=i.text.ref.incoming ∧ x.what.object=i.text.subject.object ∧
      x.what.place=i.term.place ∧ i.term.starts.through x.time=true ∧
      d.through x.time=true ∧ x.time.through i.term.ends=true ∧ x.time.through i.events.seen=true := by
  have k := ((verdict ..).mp h).2.2.2.2.2
  obtain ⟨x,m,g,o,p,l,u,z⟩ := k
  exact ⟨x,m,g,o,p,((overlap ..).mp l).1,((overlap ..).mp l).2,u,z⟩

end Dogma.Assumption.Takeover.Conduct.Joined
