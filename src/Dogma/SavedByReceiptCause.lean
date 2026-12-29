import Dogma.SavedByReceiptTests
set_option autoImplicit false
namespace Dogma.Foreign.SavedByReceipt
open Actor LeasePeril




structure Case where
  address : Address
  reply : Option Note
  cause : Evidence
  deriving Repr, DecidableEq

def Case.event (c : Case) (b : Bool) : Move := ⟨c.address,c.reply,b⟩
def consult (xs : List Input) (v : View) (c : Case) (now : Moment) :=
  c.cause.options.map fun b => (b,run xs v (c.event b) now)

private theorem outcome (xs v c now b z) :
    (b,z) ∈ consult xs v c now ↔
      c.cause.allows b=true ∧ run xs v (c.event b) now=z := by
  simp [consult,Evidence.option_iff]
  constructor
  · rintro ⟨_,h,rfl,eq⟩
    exact ⟨h,eq⟩
  · rintro ⟨h,eq⟩
    exact ⟨b,h,rfl,eq⟩

theorem consult_iff (xs v c now b z) :
    (b,some z) ∈ consult xs v c now ↔
      c.cause.allows b=true ∧ History xs v (c.event b) now z := by
  rw [outcome];simp only [←run_iff]

theorem rejected (xs v c now b) :
    (b,none) ∈ consult xs v c now ↔ c.cause.allows b=true ∧
      ¬∃ z, History xs v (c.event b) now z := by
  rw [outcome];simp only [←run_iff]
  cases run xs v (c.event b) now <;> simp

theorem fixed {xs v c now b z}
    (g : (b,some z) ∈ consult xs v c now) (u : Bool)
    (h : c.cause.allows u=true) :
    ∃ a, (u,some a) ∈ consult xs v c now ∧ a.file=z.file ∧ a.seen=z.seen ∧
      a.report.account=z.report.account ∧ a.report.received=z.report.received ∧
      a.report.effective=z.report.effective ∧ a.position=z.position := by
  have ok := (run_iff ..).mpr ((consult_iff ..).mp g).2
  simp only [run,bind,Option.bind_eq_some] at ok
  obtain ⟨x,routeX,y⟩ := ok
  split at y
  next good =>
    cases y
    refine ⟨⟨x,observe x (c.event u) now,assess x v (accepted (observe x (c.event u) now))
      (timely x v (c.event u) (observe x (c.event u) now))⟩,?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
    rw [consult_iff,←run_iff]
    refine ⟨h,?_⟩
    have same : route xs (c.event u).address=some x := routeX
    have seen : ready x (c.event u) now=true := good
    simp [run,same,seen]
  next => contradiction

theorem splitCause {xs v c now z} (h : (true,some z) ∈ consult xs v c now)
    (saved : z.report.saved=true) (unk : c.cause=.unknown) :
    ∃ a, (false,some a) ∈ consult xs v c now ∧ a.position=z.position ∧
      a.report.account=z.report.account ∧ a.report.saved=false ∧ a.report.saved≠z.report.saved := by
  obtain ⟨a,ok,_,_,acct,_,_,same⟩ := fixed h false (by rw [unk];rfl)
  have no : a.report.saved=false := by
    apply Bool.eq_false_iff.mpr
    intro k
    have pay := (saved_iff ((run_iff ..).mpr ((consult_iff ..).mp ok).2)).mp k
    cases pay.2.1
  exact ⟨a,ok,same,acct,no,by simp [no,saved]⟩

namespace Tests
def uncertain : Case := ⟨move.address,move.reply,.unknown⟩
def reportAt (c : Case) (t : Moment) :=
  (consult both view c t).map fun z => (z.1,z.2.map fun a =>
    (a.report.received,a.report.effective,a.report.saved))

theorem beforeAfter :
    reportAt uncertain ⟨8,0⟩ = [(false,some (false,false,false)),(true,some (false,false,false))] ∧
    reportAt uncertain ⟨8,1⟩ = [(false,some (true,true,false)),(true,some (true,true,true))] ∧
    reportAt {uncertain with cause:=.no} ⟨8,1⟩ = [(false,some (true,true,false))] ∧
    reportAt {uncertain with cause:=.conflict} ⟨8,1⟩ = [] := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.Foreign.SavedByReceipt
