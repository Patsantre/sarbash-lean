import Dogma.InterestLastDay




set_option autoImplicit false
namespace Dogma.Overdue.GroundOutstanding
open Period (Case)
open GroundProof (Record)
open Redress.Delay (Part)




inductive Form where
  | original
  | current
  | part (span : Part) (allocation : Evidence)
  deriving Repr, DecidableEq

def paid (c : Case) (t : Moment) := volume c.book.reason.debt t c.book.payments
def left (c : Case) := Overlap.atStart c.book c.fact.evidence.time

def pair (x : Cause) := x == .retention || x == .evasion



def confirms (c : Case) (n : Nat) :=
  pair c.book.reason.cause &&
  GroundProof.supports {c.book.reason.debt with units := n}
    c.book.reason.cause c.fact.evidence.what

def ProofOf (x : Cause) (r : Record) (n : Nat) :=
  (x = .retention ∧ ∃ k, r = .held k .no ∧ n ≤ k) ∨
  (x = .evasion ∧ r = .returnDue n .yes)

theorem confirms_iff (c n) : confirms c n = true ↔
    ProofOf c.book.reason.cause c.fact.evidence.what n := by
  cases h : c.book.reason.cause <;>
    simp [confirms,pair,h,GroundProof.supports_iff,GroundProof.Supported,ProofOf]



def frame (c : Case) :=
  c.fact.debt == c.book.reason.debt && c.fact.evidence.deal == c.fact.debt.deal &&
  c.fact.decision != c.fact.evidence.uid &&
  c.book.payments.all (fun e => e.uid != c.fact.decision && e.uid != c.fact.evidence.uid) &&
  c.fact.first == some c.start.day && begins .presumed c.book.reason == some c.start.day &&
  c.fact.evidence.time.through c.start && c.start.through c.fact.dated &&
  c.fact.dated.through c.asOf &&
  decide (c.start.day ≤ c.throughDay ∧ c.throughDay ≤ c.asOf.day ∧
    c.throughDay ≤ c.book.complete) && Trace.ordered c.book.payments &&
  decide (paid c c.start < c.book.reason.debt.units)

def Context (c : Case) :=
  c.fact.debt = c.book.reason.debt ∧ c.fact.evidence.deal = c.fact.debt.deal ∧
  c.fact.decision ≠ c.fact.evidence.uid ∧
  (∀ e ∈ c.book.payments, e.uid ≠ c.fact.decision ∧ e.uid ≠ c.fact.evidence.uid) ∧
  c.fact.first = some c.start.day ∧ begins .presumed c.book.reason = some c.start.day ∧
  c.fact.evidence.time.through c.start = true ∧ c.start.through c.fact.dated = true ∧
  c.fact.dated.through c.asOf = true ∧ c.start.day ≤ c.throughDay ∧
  c.throughDay ≤ c.asOf.day ∧ c.throughDay ≤ c.book.complete ∧
  Trace.Admissible c.book.payments ∧ paid c c.start < c.book.reason.debt.units

theorem frame_iff (c) : frame c = true ↔ Context c := by
  simp only [frame,Context,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,List.all_eq_true,
    decide_eq_true_eq,Trace.ordered_iff,and_assoc]

theorem cuts {c} (h : Context c) :
    paid c c.fact.evidence.time ≤ paid c c.start ∧
    paid c c.start < c.book.reason.debt.units ∧
    0 < Overlap.atStart c.book c.start ∧ Overlap.atStart c.book c.start ≤ left c := by
  obtain ⟨_,_,_,_,_,_,time,_,_,_,_,_,_,pos⟩ := h
  have le := cut_monotone c.book.reason.debt c.book.payments _ _ time
  unfold paid at *
  unfold left Overlap.atStart
  omega

theorem left_iff {c} (h : Context c) (n : Nat) :
    left c = n ↔ 0 < n ∧ ∃ q, Received c.book.reason.debt c.fact.evidence.time
      c.book.payments q ∧ q + n = c.book.reason.debt.units := by
  obtain ⟨le,pos,_⟩ := cuts h
  simp only [← received_iff,exists_eq_left',left,Overlap.atStart]
  unfold paid at le pos
  omega


theorem original_iff (c : Case) (target : pair c.book.reason.cause = true) :
    Period.ready c = true ↔ Context c ∧
      ProofOf c.book.reason.cause c.fact.evidence.what c.book.reason.debt.units := by
  have nt : GroundProof.triggered c.book.reason.cause = false := by
    cases k : c.book.reason.cause <;> simp [pair,k,GroundProof.triggered] at target ⊢
  have on : GroundProof.onset c.book c.fact = some c.fact.evidence.time := by
    simp [GroundProof.onset,nt]
  have support : ProofOf c.book.reason.cause c.fact.evidence.what c.book.reason.debt.units ↔
      GroundProof.Supported c.book.reason.debt c.book.reason.cause c.fact.evidence.what := by
    rw [← confirms_iff,confirms,target,Bool.true_and,GroundProof.supports_iff]
  have first (b : begins .presumed c.book.reason = some c.start.day) :
      c.book.reason.first = some c.start.day := ((grounds ..).mp b).2.2.2.2.2.2
  rw [Period.valid,support]
  constructor
  · rintro ⟨⟨a,b,d,_,e,f,_,g,u⟩,s,⟨t,k,q⟩,w,x,y,z,r,m⟩
    rw [on] at k
    cases k
    exact ⟨⟨a,b,d,u,f.trans (first s),s,q,w,e,x,y,z,r,m⟩,a ▸ g⟩
  rintro ⟨⟨a,b,d,u,f,s,q,w,e,x,y,z,r,m⟩,g⟩
  have time : c.fact.evidence.time.through c.fact.dated = true := by
    simp only [Moment.through_iff] at q w ⊢
    omega
  have stamp : c.fact.evidence.time.day ≤ c.start.day := by
    rw [Moment.through_iff] at q
    omega
  have chron : GroundProof.Chronological c.book c.fact c.start.day :=
    ⟨_,on,by simp [Moment.through],stamp,by simp [nt]⟩
  exact ⟨⟨a,b,d,time,e,f.trans (first s).symm,⟨_,f,chron,Nat.le_trans x y⟩,
    by rw [a]; exact g,u⟩,s,⟨_,on,q⟩,w,x,y,z,r,m⟩

def ready (f : Form) (c : Case) :=
  match f with
  | .original => Period.ready c
  | .current => frame c && confirms c (left c)
  | .part p allocation =>
    frame c && allocation == Evidence.yes && p.fits c.book.reason.debt.units &&
    decide (paid c c.fact.evidence.time ≤ p.lo ∧ paid c c.start < p.hi) &&
    confirms c (p.hi - p.lo)

def Whole (c : Case) :=
  Context c ∧ ∃ q n, Received c.book.reason.debt c.fact.evidence.time c.book.payments q ∧
    0 < n ∧ q + n = c.book.reason.debt.units ∧
    ProofOf c.book.reason.cause c.fact.evidence.what n

def Portion (c : Case) (p : Part) (a : Evidence) :=
  Context c ∧ a = .yes ∧ p.lo < p.hi ∧ p.hi ≤ c.book.reason.debt.units ∧
  (∃ q, Received c.book.reason.debt c.fact.evidence.time c.book.payments q ∧ q ≤ p.lo) ∧
  (∃ q, Received c.book.reason.debt c.start c.book.payments q ∧ q < p.hi) ∧
  ProofOf c.book.reason.cause c.fact.evidence.what (p.hi - p.lo)

def Accepted (f : Form) (c : Case) : Prop :=
  match f with
  | .original => Period.ready c = true
  | .current => Whole c
  | .part p a => Portion c p a

theorem current_iff (c) : ready .current c = true ↔ Whole c := by
  rw [ready,Bool.and_eq_true,frame_iff,confirms_iff,Whole]
  apply and_congr_right
  intro h
  constructor
  · intro v
    obtain ⟨pos,q,k,e⟩ := (left_iff h _).mp rfl
    exact ⟨q,_,k,pos,e,v⟩
  rintro ⟨q,n,k,pos,e,v⟩
  rw [(left_iff h n).mpr ⟨pos,q,k,e⟩]
  exact v

theorem part_iff (c p a) : ready (.part p a) c = true ↔ Portion c p a := by
  simp only [ready,Bool.and_eq_true,frame_iff,beq_iff_eq,Redress.Delay.Part.fits,
    decide_eq_true_eq,confirms_iff,Portion,← received_iff,exists_eq_left',and_assoc,paid]




theorem part_possible (c n) :
    (∃ p : Part, ready (.part p .yes) c = true ∧ p.hi - p.lo = n) ↔
      Context c ∧ 0 < n ∧ n ≤ left c ∧ ProofOf c.book.reason.cause c.fact.evidence.what n := by
  simp only [part_iff,Portion,← received_iff,exists_eq_left',left,Overlap.atStart]
  constructor
  · rintro ⟨p,⟨h,_,a,b,d,_,r⟩,rfl⟩
    exact ⟨h,by omega,by omega,r⟩
  rintro ⟨h,pos,le,r⟩
  have lt := (cuts h).2.1
  unfold paid at lt
  let p : Part := ⟨c.book.reason.debt.units - n,c.book.reason.debt.units⟩
  have size : p.hi - p.lo = n := by dsimp [p]; omega
  exact ⟨p,⟨h,True.intro,by dsimp [p]; omega,Nat.le_refl _,by dsimp [p]; omega,
    lt,by rw [size]; exact r⟩,size⟩

theorem ready_iff (f c) : ready f c = true ↔ Accepted f c := by
  cases f with
  | original => exact Iff.rfl
  | current => exact current_iff _
  | part p a => exact part_iff ..

theorem held_iff (c : Case) (k e) (r : c.fact.evidence.what = .held k e) :
    ready .current c = true ↔ Context c ∧ c.book.reason.cause = .retention ∧
      e = .no ∧ c.book.reason.debt.units ≤ paid c c.fact.evidence.time + k := by
  simp [ready,frame_iff,confirms_iff,ProofOf,r,left,Overlap.atStart,paid,and_assoc]
  intro _ _ _
  omega

theorem evaded_iff (c : Case) (k e) (r : c.fact.evidence.what = .returnDue k e) :
    ready .current c = true ↔ Context c ∧ c.book.reason.cause = .evasion ∧
      e = .yes ∧ paid c c.fact.evidence.time + k = c.book.reason.debt.units := by
  simp [ready,frame_iff,confirms_iff,ProofOf,r]
  intro h _
  obtain ⟨le,pos,_⟩ := cuts h
  unfold paid at *
  unfold left Overlap.atStart
  rw [and_comm]
  apply and_congr_right
  intro _
  omega


theorem unchanged (c : Case) (target : pair c.book.reason.cause = true)
    (zero : paid c c.fact.evidence.time = 0) : ready .current c = Period.ready c := by
  have l : left c = c.book.reason.debt.units := by
    unfold paid at zero
    simp [left,Overlap.atStart,zero]
  apply Bool.eq_iff_iff.mpr
  rw [ready,Bool.and_eq_true,frame_iff,confirms_iff,l,original_iff c target]



theorem overlap (c : Case) (target : pair c.book.reason.cause = true)
    (old : Period.ready c = true) :
    ready .current c = true ↔
      c.book.reason.cause = .retention ∨ paid c c.fact.evidence.time = 0 := by
  obtain ⟨h,s⟩ := (original_iff c target).mp old
  rcases s with ⟨k,n,r,e⟩ | ⟨k,r⟩
  · rw [held_iff c _ _ r]
    exact iff_of_true ⟨h,k,rfl,by omega⟩ (.inl k)
  rw [evaded_iff c _ _ r]
  simp [k,h]
  omega

end Dogma.Overdue.GroundOutstanding
