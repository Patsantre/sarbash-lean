import Dogma.InterestKnown


set_option autoImplicit false
namespace Dogma.Overdue.Period.Closing.Statement
structure File where
  debt : Bond
  xs : List (Item Delivery)
  complete : Nat
  observed : Moment
  deriving Repr, DecidableEq
def monetary (b : Bond) :=
  Foreign.money b.object && b.conduct==Mode.doAct && b.debtor != b.creditor
theorem form (b) : monetary b=true ↔
    (∃ k, b.object=.money k) ∧ b.conduct=.doAct ∧ b.debtor≠b.creditor := by
  simp [monetary,Foreign.money_iff,and_assoc]
def possible (f : File) := decide (0<f.debt.units) && Trace.ordered f.xs && monetary f.debt
def first (f : File) := scan f.debt f.observed f.debt.units f.xs
def read (f : File) :=
  if possible f then
    match first f with
    | none => if f.observed.day≤f.complete then Status.openDebt else .uncertain
    | some e => if e.time.day≤f.complete then .closed e else .uncertain
  else .invalid
def ofCase (c : Case) :=
  File.mk c.book.reason.debt c.book.payments c.book.complete c.asOf

theorem exact (f e) :
    read f=.closed e ↔ 0<f.debt.units ∧ Trace.Admissible f.xs ∧ monetary f.debt=true ∧
      first f=some e ∧ e.time.day≤f.complete := by
  have ok : possible f=true ↔ (0<f.debt.units ∧ Trace.Admissible f.xs) ∧ monetary f.debt=true := by
    simp [possible,Trace.ordered_iff]
  rw [← and_assoc,← and_assoc,← ok]
  cases p : possible f
  · simp [read,p]
  cases r : first f with
  | none => simp [read,p,r];split <;> simp
  | some x =>
    by_cases t : x.time.day≤f.complete
    · simp [read,p,r,t]
      intro q
      rwa [← q]
    simp [read,p,r,t]
    rintro rfl
    omega

theorem proved (f e) (h : read f=.closed e) :
    e ∈ f.xs ∧ e.time.through f.observed=true ∧ Qualifies f.debt e ∧
      before f.debt e.time f.xs<f.debt.units ∧ f.debt.units≤volume f.debt e.time f.xs := by
  obtain ⟨k,u,_,t,_⟩ := (exact ..).mp h
  exact transition _ _ _ _ _ u k t

theorem destination (f e) (h : read f=.closed e) :
    f.debt.debtor≠f.debt.creditor ∧ e.what.giver=f.debt.debtor ∧
    e.what.recipient=f.debt.creditor ∧ e.what.giver≠e.what.recipient ∧
    ∃ k, f.debt.object=.money k ∧ e.what.object=.money k := by
  obtain ⟨_,_,a,_⟩ := (exact ..).mp h
  obtain ⟨⟨k,d⟩,_,q⟩ := (form ..).mp a
  obtain ⟨_,_,⟨_,_,⟨b,c,_,j,_⟩,_⟩,_⟩ := proved _ _ h
  exact ⟨q,b.symm,c.symm,by rwa [← b,← c],k,d,j.symm.trans d⟩

theorem openDebt (f) : read f=.openDebt ↔
    possible f=true ∧ f.observed.day≤f.complete ∧ volume f.debt f.observed f.xs<f.debt.units := by
  cases h : possible f
  · simp [read,h]
  have pos : 0<f.debt.units := by simp [possible] at h; exact h.1.1
  have p : (∃ e, first f=some e) ↔ f.debt.units≤volume f.debt f.observed f.xs :=
    complete _ _ _ _ pos
  cases k : first f <;> simp [read,h,k] at p ⊢
  all_goals (repeat' split) <;> simp_all <;> omega

theorem common (c) (h : ready c=true) : read (ofCase c)=status c := by
  obtain ⟨_,i,_,_,_,_,_,xs,_⟩ := (valid ..).mp h
  obtain ⟨q,j,gt,r,_⟩ := (grounds ..).mp i
  have a : possible (ofCase c)=true := by
    simp only [possible,ofCase,Bool.and_eq_true,decide_eq_true_eq,Trace.ordered_iff]
    exact ⟨⟨gt,xs⟩,(form ..).mpr ⟨q,j,r⟩⟩
  simp only [read,status,find,h,a,if_true];rfl

theorem independent (c d : Case) (m : c.book.reason.debt=d.book.reason.debt)
    (p : c.book.payments=d.book.payments) (v : c.book.complete=d.book.complete)
    (s : c.asOf=d.asOf) : read (ofCase c)=read (ofCase d) := by
  rw [ofCase,ofCase,m,p,v,s]
end Dogma.Overdue.Period.Closing.Statement
