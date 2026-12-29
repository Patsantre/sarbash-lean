import Dogma.CessionMailBridge
set_option autoImplicit false
namespace Dogma.Cession.Judgment
inductive Scope where | passage | previous
  deriving DecidableEq
structure Pledge where
  id : Key
  asset : Bond
  holder : Person
  since : Moment
  throughDate : Option Moment
  method : Bool
structure Decree where
  transfer : Move
  pledge : Key
  award : Bond
  winner : Person
  enforcement : Bool
  petition : Bool
  effective : Bool
  known : Option Moment
structure Case where
  r : Right
  cover : Pledge
  order : Decree
  statute : Evidence
  objects : Bool




def matchesFile (v : Scope) (c : Case) :=
  let g := c.cover
  let o := c.order
  let m := o.transfer
  g.id==o.pledge && m.id != g.id && g.holder==o.winner &&
    {g.asset with units:=c.r.b.units}==c.r.b && decide (c.r.b.units≤g.asset.units) &&
    o.award==c.r.b && g.since.through m.date &&
    !g.throughDate.any (·.earlier m.date) && o.enforcement &&
    (v==Scope.passage || (g.method && o.petition))

def Covers (v : Scope) (c : Case) :=
  let g := c.cover
  let o := c.order
  let m := o.transfer
  g.id=o.pledge ∧ m.id≠g.id ∧ g.holder=o.winner ∧
    {g.asset with units:=c.r.b.units}=c.r.b ∧ c.r.b.units≤g.asset.units ∧
    o.award=c.r.b ∧ g.since.through m.date=true ∧
    (∀ d, g.throughDate=some d → d.earlier m.date=false) ∧ o.enforcement=true ∧
    (v=.passage ∨ g.method=true ∧ o.petition=true)

theorem covers_iff (v c) : matchesFile v c=true ↔ Covers v c := by
  cases h : c.cover.throughDate <;> simp [matchesFile,Covers,Option.any,h,and_assoc]

def decision (c : Case) : Event :=
  let o := c.order
  ⟨o.transfer,.court (c.statute==.yes) o.effective o.winner o.award.key,o.known⟩

def assess (v : Scope) (c : Case) (t : Moment) :=
  if c.statute=.unknown ∨ c.statute=.conflict then Result.undetermined
  else explain c.r (decision c) t (some (matchesFile v c))

theorem granted (v c t s) : assess v c t=.shifted s ↔
    c.statute=.yes ∧ Covers v c ∧ Change c.r (decision c) t true s := by
  have req (g : Change c.r (decision c) t true s) : c.statute=.yes := by
    have k : (c.statute==.yes)=true := g.2.2.2.2.2.1.1
    exact (beq_iff_eq ..).mp k
  unfold assess
  split
  · next w =>
      apply iff_of_false (by intro k;cases k)
      rintro ⟨a,_⟩;simp [a] at w
  · rw [explain_iff,←covers_iff,Option.some.injEq]
    exact ⟨fun h => ⟨req h.2,h⟩,fun h => h.2⟩

theorem withoutAssent (v c t b) : assess v {c with objects:=b} t=assess v c t := rfl

theorem holder {v c t s} (h : assess v c t=.shifted s) :
    s.acquired.b={c.r.b with creditor:=c.cover.holder} ∧ s.prior.b.units=0 ∧
    s.atDate=c.order.transfer.date ∧ c.order.effective=true ∧
    ∃ d, c.order.known=some d ∧ c.order.transfer.date.through d=true ∧ d.through t=true := by
  obtain ⟨_,⟨_,_,e,_⟩,x⟩ := (granted ..).mp h
  obtain ⟨k,_,_,_,_,⟨_,u,w,_⟩,_,_,p,a,_,j⟩ := x
  have y : c.cover.holder=c.order.transfer.next := e.trans w
  refine ⟨?_,?_,j,u,k⟩
  · rw [a,y];rfl
  rw [p]
  exact Nat.sub_self _
end Dogma.Cession.Judgment
