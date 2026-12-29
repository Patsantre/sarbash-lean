import Dogma.RightInstead

set_option autoImplicit false
namespace Dogma.Substitute.Receipt.Closing
open Bilateral.History (DealFile atIssue)
open Cession (Share)




def evidence (s : DealFile) (b : Bond) (f : File) :
    Option Assignment → Option (Option Share)
  | none =>
    if read b f f.trace.receipt.time == some true then some none else none
  | some a => (grant s b f a).map some

def verify (s : DealFile) (f : File) (a : Option Assignment) :
    Option (Bond × Option Share) := do
  let b ← atIssue .exactAmount s f.offer.atTime
  if Loan.separate s f && records f && assent b f.offer f.trace.receipt.time then
    let z ← evidence s b f a
    return (b,z)
  else none

def Delivered (s : DealFile) (b : Bond) (f : File) :
    Option Assignment → Option Share → Prop
  | none,none => Given b (episode f) f.trace.receipt.time
  | some a,some p => Transferred s b f a p
  | _,_ => False

def Completed (s : DealFile) (f : File) (a : Option Assignment) (b : Bond) (p : Option Share) :=
  Bilateral.History.Origin .exactAmount s f.offer.atTime b ∧ Loan.separate s f=true ∧
    records f=true ∧ Mutual b f.offer f.trace.receipt.time ∧ Delivered s b f a p

theorem complete (s f a b p) :
    verify s f a=some (b,p) ↔ Completed s f a b p := by
  have k : verify s f a=some (b,p) ↔
      atIssue .exactAmount s f.offer.atTime=some b ∧ Loan.separate s f=true ∧
      records f=true ∧ assent b f.offer f.trace.receipt.time=true ∧
      evidence s b f a=some p := by
    unfold verify
    simp only [bind,Option.bind_eq_some]
    constructor
    · rintro ⟨y,j,h⟩
      split at h
      next e =>
        simp only [Bool.and_eq_true] at e
        rw [Option.bind_eq_some] at h
        obtain ⟨z,d,g⟩ := h
        change some (y,z)=some (b,p) at g
        cases g
        exact ⟨j,e.1.1,e.1.2,e.2,d⟩
      next => cases h
    · rintro ⟨j,w,v,m,l⟩
      refine ⟨b,j,?_⟩
      simp [w,v,m,l]
  rw [k,Bilateral.History.origin_iff,mutual_iff]
  unfold Completed
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply and_congr_right; intro w
  apply and_congr_right; intro m
  cases a <;> cases p <;>
    simp [evidence,Delivered,exact,w,m,transfer_iff]

theorem order (s : DealFile) (f : File) (h : Loan.separate s f=true) (w : records f=true) :
    s.issue.time.earlier f.offer.atTime=true ∧
    f.offer.atTime.through f.trace.dispatched.time=true ∧
    f.trace.dispatched.time.through f.trace.receipt.time=true ∧
    s.issue.time.through f.trace.receipt.time=true := by
  simp only [Loan.separate,Bool.and_eq_true] at h
  simp only [records,matchesReceipt,Bool.and_eq_true] at w
  refine ⟨h.1.2,h.2,w.2.2,?_⟩
  obtain ⟨⟨_,u⟩,v⟩ := h
  have r := w.2.2
  simp only [Moment.through_iff,Moment.before_iff] at u v r ⊢
  omega

theorem previous (s : DealFile) (f : File) (b : Bond) :
    verify s f none=some (b,none) ↔ Loan.check s f f.trace.receipt.time=some (b,true) := by
  rw [complete,Loan.output,exact]
  constructor
  · rintro ⟨o,h,w,m,g⟩
    exact ⟨o,h,(order _ _ h w).2.2.2,w,m,g⟩
  · rintro ⟨o,h,_,w,m,g⟩
    exact ⟨o,h,w,m,g⟩

theorem rightOnly {s f a b p} (h : verify s f (some a)=some (b,some p)) :
    grant s b f a=some p ∧ (∀ t, read b f t=none) ∧ verify s f none=none := by
  have d : Transferred s b f a p := ((complete ..).mp h).2.2.2.2
  have r (x : Bond) (t) : read x f t=none := by
    simp [read,d.2.1.1,eligible,Priority.inKind]
  refine ⟨(transfer_iff ..).mpr d,r b,?_⟩
  unfold verify
  cases atIssue .exactAmount s f.offer.atTime <;> simp [evidence,r]



structure Answer where
  approved : Bool
  concluded : Option Moment
  loan : Option Bond
  other : Option Bond
  deriving Repr, DecidableEq

def view (f : File) (a : Option Assignment) (b : Bond) (z : Option Share) (t : Moment) :=
  let yes := f.offer.atTime.through t
  if f.trace.receipt.time.through t then
    Answer.mk yes (some f.trace.receipt.time) none (z.map (fun p => p.acquired.b))
  else
    Answer.mk yes none (some b) (a.map (fun x => x.right.b))

def inspect (s : DealFile) (f : File) (a : Option Assignment) (t : Moment) :=
  if s.issue.time.through t then (verify s f a).map (fun q => view f a q.1 q.2 t)
  else none

theorem inspect_iff (s f a t z) :
    inspect s f a t=some z ↔ s.issue.time.through t=true ∧
      ∃ b p, Completed s f a b p ∧ view f a b p t=z := by
  cases g : s.issue.time.through t <;> simp [inspect,g,Option.map_eq_some',←complete]
  constructor
  · rintro ⟨⟨b,p⟩,w,j⟩; exact ⟨b,p,w,j⟩
  · rintro ⟨b,p,w,j⟩; exact ⟨(b,p),w,j⟩

theorem real {s f a t z} (h : inspect s f a t=some z) :
    (z.approved=true ↔ f.offer.atTime.through t=true) ∧
    (z.concluded=some f.trace.receipt.time ↔ f.trace.receipt.time.through t=true) ∧
    (z.loan=none ↔ z.concluded=some f.trace.receipt.time) ∧
    (z.loan=none → z.approved=true) := by
  obtain ⟨_,b,p,c,rfl⟩ := (inspect_iff ..).mp h
  have k := c.2.2.2.1.2.2.2.2.2.1
  cases e : f.trace.receipt.time.through t <;> simp [view,e]
  simp only [Moment.through_iff] at e k ⊢
  omega

theorem previousAt {s f b} (h : verify s f none=some (b,none)) (t : Moment) :
    (∃ z, inspect s f none t=some z ∧ z.loan=none) ↔
      Loan.check s f t=some (b,true) := by
  rw [Loan.exactMoment ((previous ..).mp h)]
  have g := ((complete ..).mp h)
  have j := (order _ _ g.2.1 g.2.2.1).2.2.2
  constructor
  · rintro ⟨z,v,w⟩
    exact (real v).2.1.mp ((real v).2.2.1.mp w)
  intro u
  have k : s.issue.time.through t=true := by
    simp only [Moment.through_iff] at j u ⊢
    omega
  simp [inspect,h,k,view,u]

theorem household (s : DealFile) (f : File) (a : Option Assignment) (t : Moment) (k : Bool) :
    inspect s {f with domestic:=k} a t=inspect s f a t := by
  cases a <;> rfl

end Dogma.Substitute.Receipt.Closing
