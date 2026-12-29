import Dogma.GuaranteeEffect
import Dogma.GuaranteeEndTime



set_option autoImplicit false
namespace Dogma.Guarantee.End.Accord.Closing
open Guarantee.Review (point)
open Ledger (allowed Payment History)
structure Waiver where
  word : Letter
  arrives : Moment

structure File where
  source : Accord.Case
  clause : Option Deal
  letter : Option Waiver

def said (x : File) (a : Waiver) (t : Moment) :=
  let g := text x.source
  isWord g a.word g.parties.named g.parties.guarantor &&
    (atIssue x.source).through (point a.word.made) &&
    (point a.word.made).through a.arrives && a.arrives.through t

def Renounced (x : File) (t : Moment) :=
  let g := text x.source
  ∃ a, x.letter=some a ∧ Speaks g a.word g.parties.named g.parties.guarantor ∧
    (atIssue x.source).through (point a.word.made)=true ∧
    (point a.word.made).through a.arrives=true ∧ a.arrives.through t=true

theorem waiver_iff (x t) : x.letter.any (fun a => said x a t)=true ↔ Renounced x t := by
  cases h : x.letter <;> simp [Option.any,Renounced,h,said,words,and_assoc]




def priorClause (x : File) (c : Deal) :=
  let s := point c.received
  let k := c.wording.offer.text
  x.letter.all (fun a => s.earlier a.arrives && k != a.word.text) &&
    x.source.assent.all (fun a => s.earlier (point a.received) && k != a.wording.offer.text)

def consistent (x : File) :=
  (x.letter.isNone || x.source.assent.isNone) && x.clause.all (priorClause x)
def required (x : File) (t : Moment) :=
  x.source.needs || x.clause.any (formed (text x.source) (atIssue x.source) t)
def Condition (x : File) (t : Moment) :=
  x.source.needs=true ∨ ∃ c, x.clause=some c ∧ Mutual (text x.source) (atIssue x.source) t c

theorem clause_iff (x t) : required x t=true ↔ Condition x t := by
  cases h : x.clause <;> simp [required,Condition,h,Option.any,formed_iff]

def voluntary (r : Reading) (x : File) (t : Moment) :=
  let y := {x.source with cut:=t}
  (x.letter.any (fun a => said x a t) || agreement y) &&
    (returned y || (r==.term && !required x t))

def ByChoice (r : Reading) (x : File) (t : Moment) :=
  let y := {x.source with cut:=t}
  (Renounced x t ∨ Agreed y) ∧ (Back y ∨ (r=.term ∧ ¬Condition x t))

theorem choice_iff (r x t) : voluntary r x t=true ↔ ByChoice r x t := by
  have c : required x t=false ↔ ¬Condition x t := by simp [←clause_iff]
  simp only [voluntary,ByChoice,Bool.and_eq_true,Bool.or_eq_true,waiver_iff,exchange,
    returned,Back,List.any_eq_true,Bool.not_eq_true',c,beq_iff_eq]

def movements (x : File) := x.source.history.filter (fun e => decide (0<e.what.units))
def aside (r : Reading) (x : File) (e : Item Payment) :=
  allowed (text x.source) x.source.cut e &&
    (decide ((text x.source).last<e.time.day) || voluntary r x e.time)
def audit (r : Reading) (x : File) := (movements x).filter (aside r x)
def used (r : Reading) (x : File) : Accord.Case :=
  {x.source with assent:=none,history:=(movements x).filter (fun e => !aside r x e)}

theorem classified (r x e) : e ∈ audit r x ↔
    e ∈ x.source.history ∧ 0<e.what.units ∧ allowed (text x.source) x.source.cut e=true ∧
      ((text x.source).last<e.time.day ∨ ByChoice r x e.time) := by
  simp [audit,movements,aside,List.mem_filter,choice_iff,and_assoc]

theorem remainder (r x e) : e ∈ (used r x).history ↔ e ∈ movements x ∧ e ∉ audit r x := by
  by_cases h : e ∈ movements x <;> simp [used,audit,List.mem_filter,h]


def globalKeys (x : File) := (money x.source).all fun e =>
  !allowed (text x.source) x.source.cut e || x.source.requests.all (fun f => e.uid != f.main.demand)

def valid (r : Reading) (x : File) :=
  consistent x && Guarantee.Register.keys x.source.requests && Trace.ordered (money x.source) && admitted (used r x)
def Fit (r : Reading) (x : File) :=
  consistent x=true ∧ Guarantee.Register.Separate x.source.requests ∧ Trace.Admissible (money x.source) ∧ Original (used r x)
theorem fit_iff (r x) : valid r x=true ↔ Fit r x := by
  simp only [valid,Fit,Bool.and_eq_true,Guarantee.Register.keys_iff,Trace.ordered_iff,admission,and_assoc]

def reasons (r : Reading) (x : File) (t : Moment) :=
  let v := {used r x with cut:=t}
  paid v==x.source.limit || decide ((text x.source).last<t.day) || voluntary r x t
def Ended (r : Reading) (x : File) (t : Moment) :=
  paid {used r x with cut:=t}=x.source.limit ∨ (text x.source).last<t.day ∨ ByChoice r x t
theorem reasons_iff (r x t) : reasons r x t=true ↔ Ended r x t := by
  simp [reasons,Ended,choice_iff,or_assoc]

def report (r : Reading) (x : File) :=
  if valid r x then some (reasons r x x.source.cut,paid (used r x),audit r x) else none

theorem complete (r x y n hs) : report r x=some (y,n,hs) ↔
    Fit r x ∧ (y=true ↔ Ended r x x.source.cut) ∧ n=paid (used r x) ∧ hs=audit r x := by
  have z : reasons r x x.source.cut=y ↔ (y=true ↔ Ended r x x.source.cut) := by
    rw [←reasons_iff]; cases reasons r x x.source.cut <;> cases y <;> simp
  simp [report,fit_iff,z,eq_comm (a:=n),eq_comm (a:=hs)]

theorem paidEnds {r x y n hs} (h : report r x=some (y,n,hs))
    (full : n=x.source.limit) : y=true := by
  obtain ⟨_,e,m,_⟩ := (complete ..).mp h
  exact e.mpr (Or.inl (m.symm.trans full))

theorem behind {r x y n hs} (h : report r x=some (y,n,hs))
    (e : Item Payment) (m : e ∈ money (used r x))
    (a : allowed (text x.source) x.source.cut e=true) :
    ∃ f ∈ x.source.requests, Guarantee.Register.Proper (text x.source) x.source.dispatch.filing
      x.source.limit x.source.cut (money (used r x)) f ∧
      f.main.demand=e.what.call ∧
      (∃ t, Review.arrived f=some t ∧ (point t).earlier e.time=true) ∧
      (∀ g ∈ x.source.requests, g.main.demand=e.what.call → g=f) := by
  have good := ((complete ..).mp h).1.2.2.2.2.2.2.2.2.2.1
  obtain ⟨f,mf,op⟩ := good.2.2.2.2 e m a
  obtain ⟨d,t⟩ := (Guarantee.Register.open_iff ..).mp op
  exact ⟨f,mf,good.2.2.1 f mf,d,t,fun g mg k =>
    Guarantee.Register.identity good.2.1 mg mf (k.trans d.symm)⟩
end Dogma.Guarantee.End.Accord.Closing
