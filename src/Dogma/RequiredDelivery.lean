import Dogma.RequiredConduct
set_option autoImplicit false
namespace Dogma.SingleConform.Instruction
open Standard Standard.Conform Quality




def lower (opened first : Moment) :=
  if opened.earlier first then first else ⟨opened.day,opened.pos+1⟩

theorem lower_iff (opened first t) : (lower opened first).through t=true ↔
    opened.earlier t=true ∧ first.through t=true := by
  unfold lower
  split <;> simp only [Moment.through_iff,Moment.before_iff] at * <;> omega

def StandardAct (v : Fallback) (o : Order) (opened first : Moment) (e : Event) :=
  Qualifies o.claim e.act ∧ e.act.what.units=o.claim.units ∧
    opened.earlier e.act.time=true ∧ first.through e.act.time=true ∧
    e.act.time.through o.due=true ∧ Site v o.atPlace e.place

theorem standard_iff (v o opened first e) :
    check v o (lower opened first) e=.yes ↔ StandardAct v o opened first e := by
  rw [check_yes,lower_iff]
  simp only [StandardAct,and_assoc]

theorem standard_meets (v o opened first e) :
    Meets v (questions o (lower opened first)) e ↔ StandardAct v o opened first e := by
  rw [←standard_iff,check,yes_iff]

def consistency (v : Fallback) (o : Order) (opened first : Moment) :=
  if o.claim.debtor==o.claim.creditor then Evidence.conflict
  else compatible v o (lower opened first)

theorem consistency_iff (v o opened first) :
    consistency v o opened first=.yes ↔
    o.claim.debtor≠o.claim.creditor ∧ ∃ e, StandardAct v o opened first e := by
  simp only [consistency,←standard_iff,←compatible_iff,beq_iff_eq]
  split <;> simp_all

structure Content where
  parties : Demand
  start : Moment
  due : Moment
  places : List Rule
  deriving Repr, DecidableEq

def prescribes (v : Fallback) (o : Order) (opened first : Moment) : Option Content :=
  if consistency v o opened first == .yes then
    some ⟨o.claim.answer,lower opened first,o.due,o.atPlace⟩
  else none

def Describes (o : Order) (opened first : Moment) (c : Content) :=
  Owes o.claim c.parties.against c.parties.byWhom c.parties.conduct c.parties.object
    c.parties.quantity ∧ c.start=lower opened first ∧ c.due=o.due ∧ c.places=o.atPlace

theorem prescribes_iff (v o opened first c) :
    prescribes v o opened first=some c ↔
    o.claim.debtor≠o.claim.creditor ∧ (∃ e, StandardAct v o opened first e) ∧
    Describes o opened first c := by
  obtain ⟨d,f,l,s⟩ := c
  simp only [prescribes,beq_iff_eq,consistency_iff,Describes,←demand_iff,exact_request]
  split <;> rename_i h <;> simp only [beq_iff_eq,consistency_iff] at h
  · rw [and_iff_right h.1,and_iff_right h.2,Option.some.injEq,Content.mk.injEq]
    simp [eq_comm]
  · constructor
    · intro bad; cases bad
    · intro e; exact (h ⟨e.1,e.2.1⟩).elim



theorem mandatory {v o opened first c} (h : prescribes v o opened first=some c)
    (p : Event → Prop) :
    Required v (questions o (lower opened first)) p ↔
      ∀ e, StandardAct v o opened first e → p e := by
  obtain ⟨_,w,_⟩ := (prescribes_iff ..).mp h
  simp only [Required,standard_meets,and_iff_right w]

def proposed (o : Order) (t : Moment) (n : Nat) : Event :=
  let b := o.claim
  ⟨⟨0,b.deal,t,⟨b.key,b.debtor,b.creditor,b.object,b.units⟩⟩,n,false⟩

theorem propose {v o opened first c} (h : prescribes v o opened first=some c)
    (t : Moment) (n : Nat) :
    StandardAct v o opened first (proposed o t n) ↔
      c.start.through t=true ∧ t.through c.due=true ∧ Site v c.places n := by
  obtain ⟨_,⟨e,j,w,_⟩,_,s,d,g⟩ := (prescribes_iff ..).mp h
  have a := j.2.2.1.2.2.1
  have b : 0<o.claim.units := w ▸ j.2.2.2
  simp [StandardAct,proposed,Qualifies,Owes,a,b,s,d,g,lower_iff,and_assoc]

theorem window {v o opened first c} (h : prescribes v o opened first=some c)
    (t : Moment) (n : Nat) :
    (∃ e, StandardAct v o opened first e ∧ e.act.time=t ∧ e.place=n) ↔
      c.start.through t=true ∧ t.through c.due=true ∧ Site v c.places n := by
  constructor
  · rintro ⟨e,⟨_,_,l,r,w,j⟩,rfl,rfl⟩
    obtain ⟨_,s,d,g⟩ := ((prescribes_iff ..).mp h).2.2
    rw [s,d,g,lower_iff]
    exact ⟨⟨l,r⟩,w,j⟩
  intro p
  exact ⟨proposed o t n,(propose h t n).mpr p,rfl,rfl⟩

theorem place {v o opened first c} (h : prescribes v o opened first=some c) (n : Nat) :
    Required v (questions o (lower opened first)) (fun e => e.place=n) ↔
      ∀ m, Site v o.atPlace m → m=n := by
  rw [mandatory h]
  refine ⟨?_,fun H e i => H e.place i.2.2.2.2.2⟩
  obtain ⟨_,⟨e,i⟩,_,s,d,g⟩ := (prescribes_iff ..).mp h
  intro H m j
  apply H (proposed o e.act.time m)
  rw [propose h,s,d,g,lower_iff]
  exact ⟨⟨i.2.2.1,i.2.2.2.1⟩,i.2.2.2.2.1,j⟩

end Dogma.SingleConform.Instruction
