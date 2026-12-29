import Dogma.RecoveryTape




set_option autoImplicit false
namespace Dogma.Redress.Release.Worth
open Exchange.Batch (Entries seen sue goodsClaim Answer)

inductive Exception where
  | ordinary
  | keepByLaw (fromDate : Moment)
  | keepByPact (deal : Deal) (atDate : Moment)
  deriving Repr, DecidableEq

def validTitle (s : Study) : Exception → Bool
  | .ordinary => true
  | .keepByLaw u => u.through s.miss
  | .keepByPact d u => d==s.o.lot.deal && u.inside s.born s.miss

def rule : Exception → Rule
  | .ordinary => .usual
  | _ => .keep

structure Case where
  facts : Study
  possible : Bool
  bars : List Nature.Limit
  exception : Exception
  deriving Repr, DecidableEq

def suit (c : Case) : Nature.Suit :=
  let o := c.facts.o
  ⟨o.lot,o.due,o.lot.answer,none,none,c.bars,false,c.possible,true⟩

def file (c : Case) (ys : Entries) (t : Moment) :=
  dispute c.facts (seen ys t) (rule c.exception)

def allowed (c : Case) (ys : Entries) (t : Moment) :=
  verified c.facts t ys && validTitle c.facts c.exception &&
    Court.coherent c.facts.o ys (suit c) (file c ys t) t

def reached (c : Case) (ys : Entries) (t : Moment) :=
  let o := c.facts.o
  sue .accepted o {} (Court.exchange o ys t) t {} (goodsClaim o o.lot.units) none

def money (c : Case) (ys : Entries) (t : Moment) (a : Reading) (v : Direction) :=
  released a v (file c ys t) t (seen ys t)

structure Outcome where
  covered : Bool
  nature : Bool
  reciprocal : Answer
  canAsk : Bool
  deriving Repr, DecidableEq

def decideAll (c : Case) (ys : Entries) (t : Moment) (a : Reading) (v : Direction) :=
  if allowed c ys t then
    match reached c ys t with
    | none => []
    | some r =>
      let n := Nature.admits Nature.Trials.reading (suit c) t
      (money c ys t a v).options.map fun b => Outcome.mk b n r (!b && n && r==.pass)
  else []

theorem version (c ys t a v b) :
    (money c ys t a v).allows b=true ↔
      Permitted (file c ys t) t (seen ys t) ∧
      ∃ ok,c.facts.complete.allows ok=true ∧
       ((rule c.exception==Rule.usual && whole a v (paid c.facts ys t) && ok)=b) := by
  have d : ordinary (rule c.exception)
      ⟨first c.facts,c.facts.miss,.missing⟩ (first c.facts)=(rule c.exception==Rule.usual) := by
    cases c.exception <;> simp [rule,ordinary]
  unfold money
  rw [versions]
  have f : ordinary (file c ys t).arrangement (file c ys t).incident (file c ys t).main=
      (rule c.exception==Rule.usual) := d
  rw [f]
  exact Iff.rfl

def Admitted (c : Case) (ys : Entries) (t : Moment) :=
  Full c.facts t ys ∧ validTitle c.facts c.exception=true ∧
    Court.coherent c.facts.o ys (suit c) (file c ys t) t=true

theorem admission (c ys t) : allowed c ys t=true ↔ Admitted c ys t := by
  simp [allowed,Admitted,full,and_assoc]

theorem result (c ys t a v z) : z ∈ decideAll c ys t a v ↔
    Admitted c ys t ∧ reached c ys t=some z.reciprocal ∧
    (money c ys t a v).allows z.covered=true ∧
    (z.nature=true ↔ Nature.Eligible Nature.Trials.reading (suit c) t) ∧
    (z.canAsk=true ↔ z.covered=false ∧ z.nature=true ∧ z.reciprocal=.pass) := by
  obtain ⟨b,n,r,u⟩ := z
  cases k : allowed c ys t with
  | false => simp [decideAll,← admission,k]
  | true =>
    cases e : reached c ys t with
    | none => simp [decideAll,e,k]
    | some z =>
      simp only [decideAll,k,if_true,e,List.mem_map,Outcome.mk.injEq,Evidence.option_iff,
        ← admission,← Nature.admits_iff,true_and,Option.some.injEq]
      constructor
      · rintro ⟨_,w,rfl,rfl,rfl,rfl⟩
        exact ⟨rfl,w,Iff.rfl,by simp [and_assoc]⟩
      rintro ⟨rfl,w,k,h⟩
      have g : n=Nature.admits Nature.Trials.reading (suit c) t := by
        cases n <;> cases a : Nature.admits Nature.Trials.reading (suit c) t <;> simp_all
      refine ⟨b,w,rfl,g.symm,rfl,?_⟩
      rw [←g]
      cases u <;> simp_all [and_assoc]

theorem ask (c ys t a v) : (∃ z,z ∈ decideAll c ys t a v ∧ z.canAsk=true) ↔
    Full c.facts t ys ∧ validTitle c.facts c.exception=true ∧
      (Court.unified c.facts.o {} ys (suit c) (file c ys t) t a v).allows true=true := by
  simp only [Court.eligible,result,Admitted]
  constructor
  · rintro ⟨z,⟨⟨p,q,r⟩,m,w,n,f⟩,b⟩
    obtain ⟨h,j,u⟩ := f.mp b
    rw [h] at w
    rw [u] at m
    exact ⟨p,q,r,w,n.mp j,m⟩
  rintro ⟨p,q,r,w,n,h⟩
  exact ⟨⟨false,true,.pass,true⟩,⟨⟨p,q,r⟩,h,w,iff_of_true rfl n,iff_of_true rfl ⟨rfl,rfl,rfl⟩⟩,rfl⟩

end Dogma.Redress.Release.Worth
