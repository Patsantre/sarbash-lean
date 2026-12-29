import Dogma.ReplacementTerms
import Dogma.ChattelRollTests
import Dogma.NaturePersonal
import Dogma.Defects



set_option autoImplicit false
namespace Dogma.Redress.Replacement.Action
open Chattel

theorem intersection (s) : under397 s=true ∧ under398 s=true ↔
    ∃ n r m, s=.give n r true m ∧ (r=.rent ∨ m=true ∧ real r=true) := by
  constructor
  · rintro ⟨h,k⟩
    obtain ⟨n,r,m,rfl,o⟩ := (transfer ..).mp k
    exact ⟨n,r,m,rfl,by cases r <;> simp_all [real,under397]⟩
  rintro ⟨n,r,m,rfl,o⟩
  cases r <;> simp_all [under397,under398,real]



def pressure (w : Nature.Labor) (s : Subject) (x : Nature.Suit)
    (t : Moment) (m : Nature.Means) :=
  target s==some x.obligation.object && secondGroup true s &&
    x.obligation.debtor != x.obligation.creditor && decide (0<x.obligation.units) &&
    Nature.admits ⟨.openRule,.general⟩ x t && m==.money &&
    (w==.general || (w==.lastResort && !x.alternative))

theorem limited (w s x t m) : pressure w s x t m=true ↔
    target s=some x.obligation.object ∧ Second true s ∧
    x.obligation.debtor≠x.obligation.creditor ∧ 0<x.obligation.units ∧
    Nature.Eligible ⟨.openRule,.general⟩ x t ∧ m=.money ∧
    (w=.general ∨ w=.lastResort ∧ x.alternative=false) := by
  simp [pressure,second_iff,Nature.admits_iff,and_assoc]

theorem force (w s x t) :
    pressure w s x t .force=false ∧ pressure .barred s x t .money=false ∧
    pressure w s x t .seizure=false := by simp [pressure]

structure Supply where
  item : Key
  under : Title
  individual : Bool
  manufacture : Bool
  debt : Bond
  terms : Key
  deriving Repr,DecidableEq

def subject (s : Supply) := Subject.give s.item s.under s.individual s.manufacture

structure Completion where
  key : Key
  source : Key
  supplier : Person
  product : Key
  finished : Bool
  deriving Repr,DecidableEq

def completed (s : Supply) (x : Claim) (t : Moment) (e : Item Completion) :=
  e.deal==s.debt.deal && e.what.key==s.debt.key && e.what.source==s.debt.source &&
  e.what.supplier==s.debt.debtor && e.what.product==s.item &&
  e.what.finished && e.time.inside x.high t

def present (s : Supply) (x : Claim) (t : Moment) (e : Option (Item Completion)) :=
  !s.manufacture || e.any (completed s x t)

def matched (s : Supply) (x : Claim) :=
  s.debt==x.debt && s.terms==x.terms && s.item==x.thing &&
  s.under==x.title && s.individual==x.individual

inductive Mode where
  | generalBan | makeBan | property
  deriving Repr, DecidableEq

def allows (m : Mode) (s : Supply) :=
  m==.property || !secondGroup (m==.generalBan) (subject s)

def get (m : Mode) (s : Supply) (f : Chattel.File) (xs : List Claim) (x : Claim)
    (r : Request) (k : ProofState) (h : Holding) (e : Option (Item Completion)) :=
  if matched s x && x.filed.isSome && present s x f.cut e && allows m s
  then order .direct k f xs x h r else none

def Same (s : Supply) (x : Claim) :=
  s.debt=x.debt ∧ s.terms=x.terms ∧ s.item=x.thing ∧
    s.under=x.title ∧ s.individual=x.individual

theorem conditions (m s f xs x r k h e w) :
    get m s f xs x r k h e=some w ↔
    Same s x ∧ (∃ u,x.filed=some u) ∧
    (s.manufacture=false ∨ ∃ b,e=some b ∧ completed s x f.cut b=true) ∧
    (m=.property ∨ ¬Second (m==.generalBan) (subject s)) ∧
    order .direct k f xs x h r=some w := by
  unfold get
  rw [Defects.if_result]
  cases a : x.filed <;> cases b : e <;>
    simp [Same,matched,a,b,present,Option.any,allows,←second_iff,and_assoc]

theorem existsNow (m s f xs x r k h e w)
    (a : get m s f xs x r k h e=some w) :
    under398 (subject s)=true ∧ h=.debtor ∧ r.safeguarded=true ∧ r.terms=s.terms ∧
    (s.manufacture=true → ∃ b,e=some b ∧ b.what.finished=true ∧
      b.what.product=s.item ∧ b.what.supplier=s.debt.debtor ∧ b.time.through f.cut=true) := by
  obtain ⟨⟨_,i,t,u,j⟩,_,done,_,p⟩ := (conditions ..).mp a
  obtain ⟨_,_,_,_,z,v,_,d,_,_,l,_⟩ := (order_iff .direct k f xs x h r w).mp p
  have g : h=.debtor := by
    cases h <;> simp [reachable] at z ⊢
  have b : live f x=true := (live_iff ..).mpr l
  simp only [live,Bool.and_eq_true] at b
  refine ⟨?_,g,v,d.trans i.symm,?_⟩
  · simp only [subject,t,u,j,under398];exact b.1.2
  intro made
  rcases done with q|⟨y,m',n⟩
  · rw [made] at q; contradiction
  simp only [completed,Bool.and_eq_true,Moment.inside,beq_iff_eq,and_assoc] at n
  obtain ⟨_,_,_,o,c,p,_,q⟩ := n
  exact ⟨y,m',p,c,o,q⟩

theorem conflict (s f xs x r k h e w)
    (a : get .property s f xs x r k h e=some w) :
    get .generalBan s f xs x r k h e=none ↔ Second true (subject s) := by
  obtain ⟨b,c,d,_,v⟩ := (conditions ..).mp a
  have j : matched s x=true := by simpa [matched,Same,and_assoc] using b
  have l : x.filed.isSome=true := by obtain ⟨u,q⟩ := c; simp [q]
  have p : present s x f.cut e=true := by
    cases g : e <;> simp [g,present,Option.any] at d ⊢ <;> exact d
  simp [get,j,l,p,allows,v,second_iff]
end Dogma.Redress.Replacement.Action
