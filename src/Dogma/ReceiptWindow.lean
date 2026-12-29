import Dogma.OriginalOrdered
import Dogma.OriginalOffer




set_option autoImplicit false
namespace Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.During
open Receipt Later Redress Redress.Cooperate

inductive Window where | withTender | untilDenial
  deriving DecidableEq, Repr

def between (s : Scene) (d : Denial) :=
  !s.accepted && s.ask.any fun q =>
    q.debt == s.b.key && q.event == s.transfer.uid && q.sender == s.b.debtor &&
    q.recipient == s.b.creditor && s.transfer.time.earlier q.whenAt &&
    q.whenAt.through d.address.whenAt

def Between (s : Scene) (d : Denial) :=
  s.accepted = false ∧ ∃ q, s.ask = some q ∧ q.debt = s.b.key ∧
    q.event = s.transfer.uid ∧ q.sender = s.b.debtor ∧ q.recipient = s.b.creditor ∧
    s.transfer.time.earlier q.whenAt = true ∧ q.whenAt.through d.address.whenAt = true

theorem between_iff (s d) : between s d = true ↔ Between s d := by
  unfold between Between
  cases s.ask <;> simp [Option.any,and_assoc]

def extra (f : Facts) (m : Receipt.Mode) :=
  f.scene.proper && scope f && Receipt.linked f && f.trail.cured.all (f.scene.cut.earlier ·) &&
    f.statement.any fun z =>
      addressed f.scene z.address && between f.scene z &&
      (z.act == .issue || (z.act == .explain && f.scene.related m && !f.scene.canReturn)) &&
      !(f.reply.any (fun r => curedBy f.scene r z.act))

def Extra (f : Facts) (m : Receipt.Mode) :=
  Fit f.scene ∧ Supported f ∧ Connected f ∧
    (∀ d, f.trail.cured=some d → f.scene.cut.earlier d=true) ∧
    ∃ z, f.statement = some z ∧ Directed f.scene z.address ∧ Between f.scene z ∧
      (z.act = .issue ∨ z.act = .explain ∧ Applies f.scene m ∧ f.scene.canReturn = false) ∧
      ∀ r, f.reply = some r → curedBy f.scene r z.act = false

theorem extra_iff (f m) : extra f m = true ↔ Extra f m := by
  unfold extra Extra
  have rem : f.trail.cured.all (f.scene.cut.earlier ·)=true ↔
      ∀ d, f.trail.cured=some d → f.scene.cut.earlier d=true := by
    cases f.trail.cured <;> simp [Option.all]
  cases f.statement <;> cases f.reply <;>
    simp [proper_iff,scope_iff,Receipt.linked_iff,Option.any,addressed_iff,rem,
      between_iff,related_iff,and_assoc]

def refusal (u : Window) (f : Facts) (m : Receipt.Mode) :=
  refused f m || (u == .untilDenial && extra f m)

def Refusal (u : Window) (f : Facts) (m : Receipt.Mode) :=
  Denied f m ∨ u = .untilDenial ∧ Extra f m

theorem refusal_iff (u f m) : refusal u f m = true ↔ Refusal u f m := by
  simp [refusal,Refusal,refused_iff,extra_iff]

theorem difference (f m)
    (no : refusal .withTender f m = false) (yes : refusal .untilDenial f m = true) :
    f.scene.accepted = false ∧ ∃ d, f.statement = some d ∧ Directed f.scene d.address ∧
      Between f.scene d ∧ ∀ r, f.reply = some r → curedBy f.scene r d.act = false := by
  rcases (refusal_iff ..).mp yes with g | ⟨_,g⟩
  · have a := (refusal_iff ..).mpr (show Refusal .withTender f m from .inl g)
    rw [no] at a
    contradiction
  obtain ⟨_,_,_,_,d,h,k,z,_,j⟩ := g
  exact ⟨z.1,d,h,k,z,j⟩

def inspect (i : Input) : Option Book := do
  let x ← Ordered.check i.ledger
  if i.offer.all (retained i.ledger x) then some x else none

def CourseAt (i : Input) (x : Book) :=
  Ordered.Tracked i.ledger x ∧ ∀ o, i.offer = some o → Unspent i.ledger x o

theorem inspect_iff (i x) : inspect i = some x ↔ CourseAt i x := by
  simp only [inspect,CourseAt,bind,Option.bind_eq_some,Defects.if_result,Option.some.injEq,
    Ordered.check_iff]
  cases i.offer <;> simp [Option.all,retained_iff]


end Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.During
