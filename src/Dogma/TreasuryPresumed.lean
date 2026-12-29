import Dogma.TreasuryIndex




set_option autoImplicit false
namespace Dogma.Edict.Treasury.Public
open Revival

def party (g : Order) (p : Person) :=
  p==g.target.debtor || p==g.target.creditor

def publication (g : Order) (t : Moment) :=
  valid g && g.issued.through t

def appliesTo (g : Order) (extra : List Person) (p : Person) (t : Moment) :=
  publication g t && (party g p || decide (p ∈ extra))



def effective (g : Order) (t : Moment) (e : Record.Decision) :=
  e.act == g && e.confirmed == .yes && lifted g e.lifting t &&
    e.lifting.since.through e.known && e.known.through t

def Effective (g : Order) (t : Moment) (e : Record.Decision) :=
  e.act=g ∧ e.confirmed=.yes ∧ g.id=e.lifting.order ∧
  g.starts.earlier e.lifting.since=true ∧ e.lifting.since.through t=true ∧
  e.lifting.regular=true ∧ e.lifting.since.through e.known=true ∧ e.known.through t=true

theorem effect (g t e) : effective g t e=true ↔ Effective g t e := by
  simp [effective,Effective,lifting,and_assoc]

structure ReadingAt where
  presumed : Bool
  mandatory : Bool
  deriving Repr, DecidableEq

def view (g : Order) (extra : List Person) (decisions : List Record.Decision)
    (p : Person) (t : Moment) : Option ReadingAt :=
  if appliesTo g extra p t then
    some ⟨!(decisions.any fun z => effective g t z && z.lifting.result==.invalidity),
      g.starts.through t && !(decisions.any (effective g t))⟩
  else none

def Affected (g : Order) (xs : List Person) (p : Person) (t : Moment) :=
  valid g=true ∧ g.issued.through t=true ∧
    (p=g.target.debtor ∨ p=g.target.creditor ∨ p ∈ xs)

theorem address (g xs p t) : appliesTo g xs p t=true ↔ Affected g xs p t := by
  simp [appliesTo,publication,Affected,party,and_assoc,or_assoc]

theorem defaultRule (g xs es p t w) :
    view g xs es p t=some w ↔ Affected g xs p t ∧
      (w.presumed=true ↔ ¬∃ z ∈ es, Effective g t z ∧ z.lifting.result=.invalidity) ∧
      (w.mandatory=true ↔ g.starts.through t=true ∧ ¬∃ z ∈ es, Effective g t z) := by
  have invert (a : Bool) : (!a)=true ↔ ¬a=true := by cases a <;> decide
  cases w with
  | mk l m =>
    cases h : appliesTo g xs p t <;>
      simp only [view,h,←address,Bool.false_eq_true,if_false,if_true,
        Option.some.injEq,ReadingAt.mk.injEq,and_self,false_and,true_and]
    apply and_congr
    · rw [eq_comm,Bool.eq_iff_iff]
      simp only [invert,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,effect]
    · rw [eq_comm,Bool.eq_iff_iff]
      simp only [Bool.and_eq_true,invert,List.any_eq_true,effect]

theorem allAffected (g xs p t) (h : Affected g xs p t) :
    view g xs [] p t=some ⟨true,g.starts.through t⟩ := by
  simp [view,(address ..).mpr h]

theorem complaint (g xs p t b) :
    view {g with challenged:=b} xs [] p t = view g xs [] p t := by
  simp [view,appliesTo,publication,valid,party]

theorem bindingGiven (g xs p t b) :
    view {g with binding:=b} xs [] p t = view g xs [] p t := by
  simp [view,appliesTo,publication,valid,party]

def mayFile (g : Order) (t : Moment) (p : Person) (infringed : Evidence) :=
  Evidence.conclude infringed.options fun k => publication g t && party g p && k

theorem standing (g t p e) :
    (mayFile g t p e).allows true=true ↔
    valid g=true ∧ g.issued.through t=true ∧
      (p=g.target.debtor ∨ p=g.target.creditor) ∧ e.allows true=true := by
  simp only [mayFile,Evidence.conclude_iff,Evidence.option_iff,publication,party,
    Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨k,o,⟨⟨a,b⟩,c⟩,rfl⟩
    exact ⟨a,b,c,o⟩
  · rintro ⟨a,b,c,o⟩
    exact ⟨true,o,⟨⟨a,b⟩,c⟩,rfl⟩



theorem crossing {g xs p t w} (h : view g xs [] p t=some w) (b ways) (yes : g.binding=true) :
    reaches .inForce b g ways t=true ↔ w.mandatory=true ∧ g.target=b ∧ noExit b g ways=true := by
  obtain ⟨a,_,m⟩ := (defaultRule ..).mp h
  simp [reaches,yes,a.1,m,and_assoc,and_left_comm,and_comm]

end Dogma.Edict.Treasury.Public
