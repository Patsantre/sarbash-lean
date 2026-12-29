import Dogma.LateAccident
set_option autoImplicit false
namespace Dogma.Redress.Cooperate

inductive Source where | law | contract | practice | nature deriving Repr, DecidableEq
def source : DemandTime.Source → Option Source
  | .terms => some .contract
  | .law => some .law
  | .habit => some .practice
  | .nature => some .nature
  | .act => none



def eligible (v : Bool) (c : DefaultTime.Case) : DefaultTime.Conduct → Bool
  | .omission s _ => v && c.noOtherWay && (source s).isSome
  | .refusal _ _ => true
  | .ignored => false

def current (withOmission : Bool) (c : DefaultTime.Case) (g : DefaultTime.Block) :=
  DefaultTime.openDebt c && c.readyWithHelp && DefaultTime.active c.claim c.cut g &&
  DefaultTime.violation c g && eligible withOmission c g.response
def ordinary (v : Bool) (c : DefaultTime.Case) := c.blocked.any (current v c)

theorem omission_iff (c : DefaultTime.Case) (g : DefaultTime.Block) (s necessary)
    (kind : g.response=.omission s necessary) :
    current true c g=true ↔ DefaultTime.Open c ∧ c.readyWithHelp=true ∧
      DefaultTime.Current c.claim c.cut g ∧ c.noOtherWay=true ∧ necessary=true ∧
      (s=.terms ∨ s=.law ∨ s=.habit ∨ s=.nature) := by
  cases s <;> simp [current,DefaultTime.open_iff,DefaultTime.active_iff,DefaultTime.violation,
    DefaultTime.independent,DefaultTime.breach,eligible,kind,source,and_assoc,and_left_comm,and_comm]

theorem ordinary_iff (v c) : ordinary v c=true ↔
    DefaultTime.Open c ∧ c.readyWithHelp=true ∧
    ∃ x ∈ c.blocked, DefaultTime.Current c.claim c.cut x ∧ DefaultTime.Violation c x ∧
      eligible v c x.response=true := by
  simp [ordinary,current,DefaultTime.open_iff,DefaultTime.active_iff,DefaultTime.violation_iff,
    List.any_eq_true,and_assoc]
  constructor
  · rintro ⟨x,m,o,r,g⟩; exact ⟨o,r,x,m,g⟩
  rintro ⟨o,r,x,m,g⟩; exact ⟨x,m,o,r,g⟩
theorem ready (v c) (h : ordinary v c=true) : DefaultTime.Mora c := by
  obtain ⟨o,r,x,m,g,z,_⟩ := (ordinary_iff ..).mp h
  exact ⟨o,r,x,m,g,z⟩

def rightToCompel (c : DefaultTime.Case) (special : Bool) := ordinary true c && special

theorem exceptional (c s) : rightToCompel c s=true ↔ ordinary true c=true ∧ s=true := by
  simp [rightToCompel]



def stillOpen (c : DefaultTime.Case) (p : Delay.Part) :=
  p.fits c.claim.units && decide (volume c.claim c.cut c.paid ≤ p.lo)

theorem unpaid (c : DefaultTime.Case) (p : Delay.Part) :
    stillOpen c p=true ↔ p.lo<p.hi ∧ p.hi≤c.claim.units ∧ volume c.claim c.cut c.paid ≤ p.lo := by
  simp [stillOpen,Delay.Part.fits,and_assoc]


def interval (v : Bool) (c : DefaultTime.Case) (g : DefaultTime.Block) (p : Delay.Part)
    (stop : Moment) :=
  if current v c g && decide (g ∈ c.blocked) && stillOpen c p && c.cut.earlier stop &&
      g.cured.all (stop.through ·) then
    some (Delay.Span.mk c.claim p c.cut stop c.noOtherWay false)
  else none
theorem attached (v c g p stop s) : interval v c g p stop=some s ↔
    current v c g=true ∧ g ∈ c.blocked ∧ stillOpen c p=true ∧ c.cut.earlier stop=true ∧
    g.cured.all (stop.through ·)=true ∧ Delay.Span.mk c.claim p c.cut stop c.noOtherWay false=s := by
  unfold interval
  rw [Defects.if_result]
  simp [and_assoc]



def corrected (f : Receipt.Facts) (r : Receipt.Reply) :=
  let s := {f.scene with cut:=r.address.whenAt}
  f.statement.any fun d => Receipt.curedBy s r d.act

def persists (f : Receipt.Facts) (stop : Moment) :=
  f.trail.cured.all (stop.through ·) &&
    f.reply.all (fun r => !corrected f r || stop.through r.address.whenAt)

theorem persists_iff (f t) : persists f t=true ↔
    (∀ u, f.trail.cured=some u → t.through u=true) ∧
    (∀ r, f.reply=some r → corrected f r=true → t.through r.address.whenAt=true) := by
  cases h : f.trail.cured <;> cases a : f.reply <;> simp [persists,h,a,Option.all]
  all_goals next r => cases corrected f r <;> simp

def originalPart (f : Receipt.Facts) : Delay.Part :=
  ⟨Receipt.prior f,Receipt.prior f + f.scene.transfer.what.units⟩



def document (f : Receipt.Facts) (m : Receipt.Mode) (v : Receipt.Cause)
    (obstructed : Bool) (stop : Moment) :=
  if Receipt.late f m v && !f.scene.accepted && f.scene.cut.earlier stop && persists f stop then
    some (Delay.Span.mk f.trail.debt (originalPart f) f.scene.cut stop obstructed (Receipt.hold f m).isSome)
  else none

theorem paper (f m v h t z) : document f m v h t=some z ↔
    Receipt.Denied f m ∧ (v=.special ∨ f.ready=true ∨ f.scene.accepted=true) ∧
    f.scene.accepted=false ∧ f.scene.cut.earlier t=true ∧ persists f t=true ∧
    Delay.Span.mk f.trail.debt (originalPart f) f.scene.cut t h
      (Receipt.hold f m).isSome=z := by
  unfold document
  rw [Defects.if_result]
  simp [Receipt.late_iff,and_assoc]

theorem paperFits (f m v h t z) (ok : document f m v h t=some z) :
    z.debt=f.trail.debt ∧ z.part=originalPart f ∧ z.part.fits f.trail.debt.units=true := by
  obtain ⟨⟨⟨q,_,n,_⟩,_,⟨_,_,g,_⟩,_⟩,_,_,_,_,rfl⟩ := (paper ..).mp ok
  have pos := q.2.2.2
  rw [g] at n
  dsimp only at n
  refine ⟨rfl,rfl,?_⟩
  simp only [originalPart,Delay.Part.fits,decide_eq_true_eq]
  omega

theorem covered (f m v h t z) (ok : document f m v h t=some z) (n : Nat) :
    Delay.affects f.trail.debt n z=true ↔
      Receipt.prior f ≤ n ∧ n < Receipt.prior f + f.scene.transfer.what.units := by
  obtain ⟨b,k,i⟩ := paperFits _ _ _ _ _ _ ok
  obtain ⟨_,_,_,e,_,rfl⟩ := (paper ..).mp ok
  simp only [Delay.affects,i,e,beq_self_eq_true,Bool.and_true,Bool.true_and]
  simp [originalPart,Delay.Part.covers]

namespace Trials
open DefaultTime
def change (x : DefaultTime.Conduct) := {base with blocked:=[{missing with response:=x}]}
theorem orders :
    ordinary true noOrder=true ∧ ordinary false noOrder=false ∧
    ordinary true unable=false ∧ ordinary true {noOrder with noOtherWay:=false}=false ∧
    ordinary true (change (.omission .terms false))=false ∧
    ordinary true (change (.omission .law true))=true ∧
    ordinary true (change (.omission .nature true))=true ∧
    ordinary true (change (.omission .habit true))=true ∧
    ordinary true (change (.omission .act true))=false ∧
    ordinary false (change (.refusal offered true))=true ∧
    ordinary true (change (.refusal {offered with place:=2} true))=false ∧
    ordinary true (change (.refusal offered false))=false ∧
    rightToCompel noOrder false=false ∧
    rightToCompel (change (.refusal offered true)) true=true ∧
    (interval true noOrder missing ⟨0,10⟩ ⟨10,0⟩).isSome=true ∧
    interval true unable missing ⟨0,10⟩ ⟨10,0⟩=none ∧
    interval true noOrder missing ⟨0,101⟩ ⟨10,0⟩=none := by
  repeat' first | apply And.intro | rfl

open Receipt.Trials
def pendingBlock (h : Bool) : Delay.Span := ⟨pending.scene.b,⟨0,40⟩,pending.scene.cut,⟨17,0⟩,h,true⟩
theorem receipt :
    document pending a .general true ⟨17,0⟩=none ∧
    document authorised a .general false ⟨17,0⟩=some (pendingBlock false) ∧
    document authorised a .general true ⟨17,0⟩=some (pendingBlock true) ∧
    document Receipt.Trials.unable a .general false ⟨17,0⟩=none ∧
    (document Receipt.Trials.unable a .special false ⟨17,0⟩).isSome=true ∧
    Receipt.late (flat lost .explain) Receipt.Trials.b .general=true ∧
    document (flat lost .explain) Receipt.Trials.b .general false ⟨17,0⟩=none ∧
    (document (flat {lost with accepted:=false} .explain) a .general false ⟨17,0⟩).isSome=true := by
  repeat' first | apply And.intro | rfl
end Trials
end Dogma.Redress.Cooperate
