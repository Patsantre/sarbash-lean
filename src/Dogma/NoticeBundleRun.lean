import Dogma.NoticeBundle
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace Dogma.Repeat.Immediate.Bundle
open Life Life.Ledger Mixed Revision Integrated

def fitsTimes (t k : Moment) (ys : List Rated) (w : Facts) :=
  w.sent==occurred t k .dispatch ys && w.delivered==occurred t k .delivery ys &&
  w.timelySend==prompt t k .dispatch ys && w.timelyDelivery==prompt t k .delivery ys

def OfLetters (t k : Moment) (ys : List Rated) (w : Facts) :=
  w.sent=occurred t k .dispatch ys ∧ w.delivered=occurred t k .delivery ys ∧
  w.timelySend=prompt t k .dispatch ys ∧ w.timelyDelivery=prompt t k .delivery ys

theorem dates (t k ys w) : fitsTimes t k ys w=true ↔ OfLetters t k ys w := by
  simp [fitsTimes,OfLetters,and_assoc]

structure View where
  letters : List Rated
  facts : Facts
  rights : Rights
  deriving DecidableEq, Repr

def possibilities (e : Episode) (s : Packet) (r : Reading) :=
  (versions s.asOf (known s.asOf s.mail)).bind fun ys =>
    ((worlds e.file).filter (fitsTimes s.asOf (atEvent e.second) ys)).map fun w =>
      View.mk ys w (decideRights r w)

def Account (e : Episode) (s : Packet) (r : Reading) (v : View) :=
  Aligned s.asOf (known s.asOf s.mail) v.letters ∧ Extends e.file v.facts ∧
  OfLetters s.asOf (atEvent e.second) v.letters v.facts ∧ MayClaim r v.facts v.rights

theorem exactView (e s r v) : v ∈ possibilities e s r ↔ Account e s r v := by
  simp only [possibilities,Joint.collect,aligned_iff,List.mem_map,List.mem_filter,
    worlds_iff,dates,Account,←rights_iff]
  constructor
  · rintro ⟨ys,a,w,⟨h,g⟩,rfl⟩
    exact ⟨a,h,g,rfl⟩
  · obtain ⟨ys,w,p⟩ := v
    simp only
    rintro ⟨a,h,g,rfl⟩
    exact ⟨ys,a,w,⟨h,g⟩,rfl⟩

def inquiry (i : Integrated.Request) (x : Link) (s : Packet) (r : Reading) :
    Except Fault (Answer × Episode × List View) := do
  if !(simultaneous i s) then throw .notCurrent
  if s.sent.exhaustive≠.yes ∨ s.delivered.exhaustive≠.yes then throw .partialRecord
  let u ← docket i x.discharge s
  let z ← (Integrated.evaluate i strict).mapError Fault.history
  let e ← (extract z (x.join .unknown .unknown)).mapError Fault.noRepeat
  return (u,e,possibilities e s r)

def Admits (i : Integrated.Request) (x : Link) (s : Packet) (u : Answer) (e : Episode) :=
  OneCut i s ∧ s.sent.exhaustive=.yes ∧ s.delivered.exhaustive=.yes ∧
  docket i x.discharge s=.ok u ∧ ∃ z, (Integrated.Recorded i z ∧ z.passes strict=true) ∧
    extract z (x.join .unknown .unknown)=.ok e

theorem inquiry_iff (i x s r u e vs) : inquiry i x s r=.ok (u,e,vs) ↔
    Admits i x s u e ∧ vs=possibilities e s r := by
  simp only [inquiry,Admits,bind,Except.bind,throw,MonadExceptOf.throw,pure,Except.pure,
    ←simultaneous_iff,←Integrated.graph]
  cases h : simultaneous i s
  · simp [h]
  by_cases part : s.sent.exhaustive≠.yes ∨ s.delivered.exhaustive≠.yes
  · rcases part with k|k <;> simp [k]
  simp [not_or] at part
  simp only [part.1,part.2,ne_eq,not_true_eq_false,or_self,Bool.not_true,Bool.false_eq_true,
    if_false,ite_false,true_and]
  cases docket i x.discharge s with
  | error => simp
  | ok a =>
    cases Integrated.evaluate i strict with
    | error => simp [Except.mapError]
    | ok z =>
      simp only [Except.ok.injEq,exists_eq_left',Except.mapError]
      cases extract z (x.join .unknown .unknown) with
      | error => simp [Except.mapError]
      | ok o =>
        simp [Except.mapError,eq_comm (a:=vs),and_assoc]
        intro _ h;rw [h]

theorem joint {i x s r u e vs} (h : inquiry i x s r=.ok (u,e,vs)) :
    ∃ z, Integrated.Recorded i z ∧ z.passes strict=true ∧
      Required z x.discharge u.duty ∧ Relevant i x.discharge u.duty s ∧
      extract z (x.join .unknown .unknown)=.ok e ∧
      (∀ v, v ∈ vs ↔ Aligned s.asOf (known s.asOf s.mail) v.letters ∧
        Public.Realizable z (x.join .unknown .unknown) e v.facts ∧
        OfLetters s.asOf (atEvent e.second) v.letters v.facts ∧ MayClaim r v.facts v.rights) := by
  obtain ⟨⟨_,_,_,o,z,⟨f,p⟩,q⟩,rfl⟩ := (inquiry_iff ..).mp h
  obtain ⟨z',d,g,k,u',w,rfl⟩ := (checked ..).mp ((records ..).mp o)
  have e1 : Integrated.evaluate i strict=.ok z' := Integrated.graph.mpr ⟨g,k⟩
  have e2 : Integrated.evaluate i strict=.ok z := Integrated.graph.mpr ⟨f,p⟩
  have e3 := Except.ok.inj (e1.symm.trans e2)
  subst z'
  refine ⟨z,f,p,u',w,q,?_⟩
  intro v
  simp only [exactView,Account,Public.Realizable,Positions.actual _ _ _ q]

theorem letterEffect {i x s r u e vs v} (h : inquiry i x s r=.ok (u,e,vs)) (g : v ∈ vs)
    (k : r.test≠.literal) (j : v.rights.regress=true) :
    ∀ y ∈ v.letters, ∀ a, act s.asOf y.original .delivery=some a →
      a.time.earlier (atEvent e.second)=false := by
  rw [(inquiry_iff ..).mp h |>.2,exactView] at g
  have d := (g.2.2.2.2.mp j).2.2
  have b : v.facts.delivered=false := by
    cases t : r.test <;> simp only [t] at d k
    · contradiction
    · exact d.1
    · exact d.1
  rw [g.2.2.1.2.1] at b
  intro y a z c
  apply Bool.eq_false_iff.mpr
  exact fun p => Bool.false_ne_true (b.symm.trans ((action ..).mpr ⟨y,a,z,c,p⟩))

end Dogma.Repeat.Immediate.Bundle
