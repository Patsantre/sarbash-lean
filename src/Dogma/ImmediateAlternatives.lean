import Dogma.ImmediateClause
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Dogma.Repeat.Immediate
open Life Life.Ledger Mixed Revision Integrated



inductive Proof where
  | shown | excluded | openTerm | lack | clash
  deriving Repr, DecidableEq

def condition (finding : Finding) : Proof :=
  match finding with
  | .missed => .shown
  | .performed => .excluded
  | .pending => .openTerm
  | .unknown => .lack
  | .conflict => .clash

def whenMissed (h : Finding) (opening : Bool) :=
  if opening then condition h else Proof.excluded

structure Compared where
  toPayment : Rights
  linkedRefund : Proof
  linkedRegress : Proof
  independentRefund : Bool
  deriving Repr, DecidableEq

def readingsOf (f : Finding) (p : Rights) : Compared :=
  ⟨p,whenMissed f p.refund,whenMissed f p.regress,p.refund⟩

def compareReadings (i : Integrated.Request) (x : Link) (s : Packet) (v : Trigger) :=
  (combine i x s ⟨v,.literal⟩).map fun z =>
    (z.1,z.2,z.2.possible.map (readingsOf (s.outcome v)))

theorem alternatives (i x s v u o ys) :
    compareReadings i x s v=.ok (u,o,ys) ↔
      combine i x s ⟨v,.literal⟩=.ok (u,o) ∧ ys=o.possible.map (readingsOf (s.outcome v)) := by
  cases h : combine i x s ⟨v,.literal⟩ with
  | error => simp [compareReadings,h,Except.map]
  | ok p =>
    cases p
    simp only [compareReadings,h,Except.map,Except.ok.injEq,Prod.mk.injEq]
    constructor
    · rintro ⟨rfl,rfl,rfl⟩;exact ⟨⟨rfl,rfl⟩,rfl⟩
    rintro ⟨⟨rfl,rfl⟩,rfl⟩;exact ⟨rfl,rfl,rfl⟩

theorem heard (i x s v u o ys y)
    (ok : compareReadings i x s v=.ok (u,o,ys)) (h : y ∈ ys) :
    y.toPayment ∈ o.possible ∧ y.independentRefund=y.toPayment.refund ∧
    (y.linkedRegress=.shown ↔ s.outcome v=.missed ∧ y.toPayment.refund=true) ∧
    (y.linkedRefund=.shown ↔ y.linkedRegress=.shown) := by
  obtain ⟨combined,rfl⟩ := (alternatives ..).mp ok
  obtain ⟨p,pt,rfl⟩ := List.mem_map.mp h
  refine ⟨pt,rfl,?_⟩
  have g := coincide _ _ _ _ _ _ combined
  cases m : s.outcome v with
  | missed =>
    have same := (g m p pt).1
    simp [readingsOf,whenMissed,condition,←same]
  | _ =>
    cases a : p.refund <;> cases b : p.regress <;> simp [readingsOf,whenMissed,a,b,condition]

theorem exactClause (i x s v u o ys)
    (ok : compareReadings i x s v=.ok (u,o,ys)) (no : o.episode.file.noRetention=.yes) :
    (∃ y ∈ ys, y.linkedRegress=.shown) ↔
      (s.scope v).expired=.yes ∧ (s.scope v).exhaustive=.yes ∧
      ∀ m ∈ s.mail, recorded s.asOf m=true → timely s.asOf m v=.no := by
  rw [←failure]
  constructor
  · rintro ⟨y,h,w⟩;exact ((heard _ _ _ _ _ _ _ _ ok h).2.2.1.mp w).1
  intro miss
  obtain ⟨c,e⟩ := (alternatives ..).mp ok
  have h := (exactMenu _ _ _ _ _ _ c miss no _).mpr rfl
  rw [e]
  exact ⟨_,List.mem_map.mpr ⟨_,h,rfl⟩,by simp [miss,readingsOf,whenMissed,condition]⟩

end Dogma.Repeat.Immediate
