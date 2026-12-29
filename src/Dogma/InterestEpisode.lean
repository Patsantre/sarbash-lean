import Dogma.InterestCompetition


set_option autoImplicit false
namespace Dogma.Overdue.Period.Competition.Episode
open Injury.Selection (Event Lock)
structure Link where
  event : Event
  report : GroundProof.Finding
  cause : Cause
  identified : Evidence
  deriving Repr, DecidableEq

def tied (a : File) (k : Link) :=
  check a && k.report==a.cause.fact && k.cause==a.cause.book.reason.cause &&
  k.identified==Evidence.yes && k.event.obligation==a.cause.book.reason.debt &&
  k.event.stamp==a.cause.start && k.event.kind==a.kind &&
  k.event.id != k.report.decision && k.event.id != k.report.evidence.uid &&
  a.cause.book.payments.all (fun e => e.uid != k.event.id) &&
  a.history.all (fun e => e.uid != k.event.id)

theorem relates (a k) : tied a k=true ↔ check a=true ∧ k.report=a.cause.fact ∧
    k.cause=a.cause.book.reason.cause ∧ k.identified=.yes ∧
    k.event.obligation=a.cause.book.reason.debt ∧ k.event.stamp=a.cause.start ∧
    k.event.kind=a.kind ∧ k.event.id≠k.report.decision ∧ k.event.id≠k.report.evidence.uid ∧
    (∀ e ∈ a.cause.book.payments, e.uid≠k.event.id) ∧
    (∀ e ∈ a.history, e.uid≠k.event.id) := by
  simp [tied,List.all_eq_true,and_assoc]

def initial (a : File) (k : Link) (v : Lock) :=
  Overlap.explain k.event v a.cutoff a.cause.asOf a.history a.exception a.sanction
def evaluate (a : File) (k : Link) (v : Lock) (u : Nat → Evidence)
    (p : PublicationFile.Papers) (y : Nat) (w : Nat → Nat) :=
  if tied a k then
    (initial a k v).map fun xs => xs.map fun z =>
      Row.mk z.1 z.2 (value a.sanction (bill .quotation a.cause u p y w) z.1)
  else none

theorem branch (a k v u p y w out r ks n) (h : evaluate a k v u p y w=some out) :
    Row.mk r ks n ∈ out ↔ ks=Overlap.grounds k.event v a.cutoff a.cause.asOf
      a.history a.exception a.sanction r ∧ ks≠[] ∧
      n=value a.sanction (bill .quotation a.cause u p y w) r := by
  simp only [evaluate,Defects.if_result,Option.map_eq_some'] at h
  obtain ⟨_,_,m,rfl⟩ := h
  constructor
  · intro b
    obtain ⟨⟨d,t⟩,e,z⟩ := List.mem_map.mp b
    cases z
    obtain ⟨f,g⟩ := (Overlap.exactEntry _ _ _ _ _ _ _ _ d t m).mp e
    exact ⟨f,g,rfl⟩
  rintro ⟨f,g,rfl⟩
  exact List.mem_map.mpr ⟨(r,ks),(Overlap.exactEntry _ _ _ _ _ _ _ _ r ks m).mpr ⟨f,g⟩,rfl⟩

def update (a : File) (d : GroundProof.Finding) :=
  {a with cause:={a.cause with fact:=d}}

theorem unchanged (a k d v u p y w)
    (h : tied a k=true) (r : tied (update a d) {k with report:=d}=true) :
    evaluate a k v u p y w=evaluate (update a d) {k with report:=d} v u p y w := by
  have g : ready a.cause=true := by
    have m := ((relates ..).mp h).1
    simp only [check,Bool.and_eq_true,and_assoc] at m
    exact m.1
  have l : ready (update a d).cause=true := by
    have m := ((relates ..).mp r).1
    simp only [check,Bool.and_eq_true,and_assoc] at m
    exact m.1
  simp only [evaluate,h,r,if_true,bill,g,l]
  rfl
end Dogma.Overdue.Period.Competition.Episode
