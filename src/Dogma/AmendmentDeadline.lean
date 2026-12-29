import Dogma.AmendmentKindDecision


set_option autoImplicit false
namespace Dogma.Unilateral.AmendmentKind.Deadline
open TermRevision
inductive Window where
  | beforeLetter | beforeExpiry | throughExpiry
  deriving Repr, DecidableEq

structure Packet where
  body : Case
  first : Window
  second : Window
  cited : Window

def boundary (x : File) := matures x.letter.notice.time x.p.lag
def within (w : Window) (x : File) (t : Moment) :=
  match w with
  | .beforeLetter => t.earlier x.letter.notice.time
  | .beforeExpiry => t.earlier (boundary x)
  | .throughExpiry => t.through (boundary x)

def Found (w : Window) (x : File) :=
  ∀ k, x.p.current.trigger = some k →
    ∃ a ∈ x.cs, a.deal=x.q.c.deal ∧ a.what=(x.q.c.first.id,k) ∧ within w x a.time=true

def arose (w : Window) (x : File) :=
  match x.p.current.trigger with
  | none => true
  | some k => x.cs.any fun a =>
    a.deal == x.q.c.deal && a.what == (x.q.c.first.id,k) && within w x a.time
theorem arose_iff (w x) : arose w x=true ↔ Found w x := by
  cases h : x.p.current.trigger <;> simp [arose,Found,h,List.any_eq_true,and_assoc]

def available (v : View) (p : Packet) :=
  let x := p.body
  p.first==p.second && p.cited==p.first && authorized v x &&
    validLog x.file && arose p.first x.file && notified x && payment v x
def Grounds (v : View) (p : Packet) :=
  let x := p.body
  p.first=p.second ∧ p.cited=p.first ∧ Authorized v x ∧ History x.file ∧
    Found p.first x.file ∧ NoticeMet x ∧ PriceMet v.fee x.file
theorem available_iff (v p) : available v p=true ↔ Grounds v p := by
  simp only [available,Grounds,Bool.and_eq_true,beq_iff_eq,authorized_iff,validLog_iff,
    arose_iff,notified_iff,payment_iff,and_assoc]

def read (v : View) (p : Packet) :=
  if available v p then some (outcome p.body) else none
theorem read_iff (v p y) : read v p=some y ↔ Grounds v p ∧ Content p.body y := by
  simp [read,available_iff,content_iff]

theorem identified (v p y) (h : read v p=some y) (k)
    (a : p.body.file.p.current.trigger=some k) :
    p.first=p.second ∧ p.cited=p.first ∧
    ∃ e ∈ p.body.file.cs, e.deal=p.body.file.q.c.deal ∧
      e.what=(p.body.file.q.c.first.id,k) ∧ within p.cited p.body.file e.time=true := by
  obtain ⟨⟨d,r,_,_,g,_,_⟩,_⟩ := (read_iff ..).mp h
  rw [r]
  exact ⟨d,rfl,g k a⟩

def equalCopies (x : Case) (w : Window) : Packet := ⟨x,w,w,w⟩
theorem original (v x) : read v (equalCopies x .beforeLetter)=execute v x := by
  have eq : arose .beforeLetter x.file=occurred x.file := by
    unfold arose occurred
    cases x.file.p.current.trigger <;> rfl
  simp only [read,equalCopies,available,eq,execute,exerciseAt,inCase,circumstance]
  simp [Bool.and_assoc]
end Dogma.Unilateral.AmendmentKind.Deadline
