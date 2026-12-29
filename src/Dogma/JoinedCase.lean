import Dogma.JoinedCoverReport
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 8500000

namespace Dogma.Public.Casebook
open Joined Joined.Payments
abbrev Line := Payments.Backstop.Row

structure File where
  events : Payments.File
  defences : Option Payments.Backstop.Inquiry

inductive Question where
  | previous (q : Public.Request)
  | payments (f : File)

def Response : Question → Type
  | .previous q => Public.Response q
  | .payments _ => Payments.Backstop.Report

def evaluate (q : Question) : Response q :=
  match q with
  | .previous v => Public.evaluate v
  | .payments f => Payments.Backstop.study f.events f.defences

def read (f : File) : Payments.Backstop.Report := evaluate (.payments f)

theorem allPrior (q : Public.Request) :
    evaluate (.previous q) = Public.evaluate q := rfl

theorem initial (f : Events) (x) :
    (read ⟨⟨f,[]⟩,x⟩).old = Payments.evaluate ⟨f,[]⟩ ∧
    (read ⟨⟨f,[]⟩,x⟩).rows.map (fun z => (z.plan,z.history)) =
      (Payments.evaluate ⟨f,[]⟩).decisions ∧
    Payments.previous f = evaluate (.previous (.joined f)) :=
  ⟨rfl,(Backstop.previous _ _).2,Payments.unchanged f⟩

theorem exact (f : File) (z : Line) :
    z ∈ (read f).rows ↔ Backstop.Supported f.events f.defences z :=
  Backstop.criterion _ _ _

theorem same (f : File) (z w : Line) (a : z ∈ (read f).rows)
    (b : w ∈ (read f).rows) (p : z.plan=w.plan) : z=w := by
  have i := (Backstop.sameAnswer f.events f.defences z.plan z).mpr ⟨a,rfl⟩
  have j := (Backstop.sameAnswer f.events f.defences z.plan w).mpr ⟨b,p.symm⟩
  exact Option.some.inj (i.symm.trans j)

theorem refusal (f : File) :
    (read f).old.input=f.events ∧
    ((read f).rows=[] ↔ (read f).old.refusal≠none) ∧
    ((read f).old.refusal=none ↔ Regular f.events) := by
  refine ⟨rfl,?_,Payments.explanation _⟩
  change List.map _ (Payments.run f.events).answers=[] ↔ reason f.events≠none
  rw [← Payments.refusal]
  cases (Payments.run f.events).answers <;> simp

theorem supportedPlan (f : File) (p : Plan) :
    (∃ z ∈ (read f).rows, z.plan=p) ↔
    Regular f.events ∧ f.events.original.other.noBar.allows p.noBar=true := by
  constructor
  · rintro ⟨z,h,rfl⟩
    have k := (exact f z).mp h
    exact ⟨k.1,k.2.1⟩
  · rintro ⟨h,g⟩
    let b := f.events
    have k : (p,Payments.result b p) ∈ (Payments.evaluate b).decisions :=
      (run_iff ..).mpr ⟨h,g,(result_iff b h p _).mp rfl⟩
    exact ⟨Backstop.row b.original f.defences p (Payments.result b p),
      (Backstop.included ..).mpr ⟨k,rfl⟩,rfl⟩



structure Amounts where
  setoff : Nat
  unpaid : Nat
  remainingCover : Option Nat
  protectedByClaim : Nat
  protectedInFull : Nat
  collectibleByClaim : Option Nat
  collectibleInFull : Option Nat
  deriving DecidableEq, Repr

def amounts (z : Line) : Amounts :=
  ⟨z.history.setoff.used,z.history.written,z.atClose,z.history.preserved,z.broad,
    z.withinClaim,z.entireBalance⟩

def compatible (f : File) (v : Amounts) : Bool :=
  (read f).rows.any (fun z => decide (amounts z=v))

theorem possible (f : File) (v : Amounts) :
    compatible f v = true ↔
    ∃ z, Backstop.Supported f.events f.defences z ∧ amounts z=v := by
  simp only [compatible,List.any_eq_true,decide_eq_true_eq,exact]

theorem oneCourse (f : File) (v : Amounts) (h : compatible f v=true) :
    ∃ z ∈ (read f).rows, amounts z=v ∧
      (z.history.firstPart.entries ++ z.history.secondPart.entries).map Receipt.actual =
        f.events.original.cash::f.events.more ∧
      taken z.history.firstPart.entries + v.setoff + taken z.history.secondPart.entries +
        v.unpaid = f.events.original.principal.amount ∧
      v.setoff + z.history.ended = f.events.original.other.amount ∧
      v.setoff ≤ z.history.setoff.available ∧
      (0 < v.setoff → f.events.original.letter.what.received = some f.events.original.testAt) ∧
      v.protectedByClaim ≤ v.unpaid ∧ v.protectedByClaim ≤ f.events.original.court.amount ∧
      (∀ t ∈ (read f).rows, t.plan=z.plan → t=z) := by
  obtain ⟨z,hz,rfl⟩ := (possible ..).mp h
  have m := (exact ..).mpr hz
  have a := ((Backstop.included f.events f.defences z).mp m).1
  obtain ⟨_,_,_,l,r,k,t,_,u,w⟩ := books f.events z.plan z.history a
  exact ⟨z,m,rfl,(chronology f.events z.plan z.history a).1,l,r,k,t,u,w,
    fun e j p => same _ _ _ j m p⟩
end Dogma.Public.Casebook
