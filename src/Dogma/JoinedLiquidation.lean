import Dogma.JoinedCoverage
set_option autoImplicit false

namespace Dogma.Joined.Events

theorem stage (f : Events) (h : f.Admissible) :
    f.letter.time.earlier f.closing.when=true ∧
    f.principal.due.earlier f.closing.when=true ∧
    f.security.opens.through f.security.expires=true := by
  have step : f.letter.time.earlier f.closing.when=true := by
    have z := (Trace.ordered_iff _).mpr h.1.1
    simp only [history,List.append_assoc,List.cons_append,List.nil_append] at z
    rw [Trace.ordered,Bool.and_eq_true] at z
    have tail {α : Type} (xs ys : List (Item α)) (a : Trace.ordered (xs++ys)=true) :
        Trace.ordered ys=true := by
      induction xs with
      | nil => exact a
      | cons x xs ih =>
        rw [List.cons_append,Trace.ordered,Bool.and_eq_true] at a
        exact ih a.2
    have y := tail _ _ z.2
    rw [Trace.ordered,Bool.and_eq_true,List.all_eq_true] at y
    have present (a b : Item Kind) : b ∈ pair a b := by
      unfold pair
      split <;> simp
    have accepted := y.1 ⟨f.closing.id,f.principal.deal,f.closing.when,.termination⟩
      (Joint.append.mpr (Or.inr (present _ _)))
    rw [Bool.and_eq_true] at accepted
    exact accepted.2
  obtain ⟨_,openAt,toLetter,_,_,_,m,expires,_,due,_⟩ := h.1
  have e := Moment.trans toLetter step
  refine ⟨step,Moment.trans due e,?_⟩
  simp only [Moment.through_iff,Moment.before_iff] at openAt m e expires ⊢
  omega



def closingBook (f : Events) (p : Plan) : Windup.Book :=
  ⟨{f.residual.acquired.b with units:=f.remainder p},f.closing,[]⟩

def guaranty (f : Events) (p : Plan) : Personal.End.Bond :=
  ⟨f.principal.key,f.security.key,f.residual.acquired.b.creditor,f.security.provider,
   f.security.opens,f.security.expires,f.principal.due,f.cover p⟩

def ledger (f : Events) (p : Plan) : Windup.Security.Coverage :=
  ⟨f.closingBook p,f.principal.key,f.guaranty p,f.principal.currency⟩

theorem closed (f : Events) (h : f.Admissible) :
    Windup.Closed f.closing f.closing.when f.observed := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,e,g,_⟩ := h.1
  obtain ⟨_,_,_,_,_,_,_,_,_,k,_⟩ := h.2.1
  refine ⟨?_,by simp [Moment.through],e,g,h.2.2.2.1,.inl k⟩
  simp only [Moment.through_iff] at e g ⊢
  omega

theorem openByClosing (f : Events) (h : f.Admissible) :
    f.security.opens.through f.closing.when=true := by
  obtain ⟨_,opens,letter,_,_,_,arrived,_⟩ := h.1
  have last := (f.stage h).1
  simp only [Moment.through_iff,Moment.before_iff] at opens letter arrived last ⊢
  omega

theorem finish (f : Events) (h : f.Admissible) (p : Plan) :
    Windup.writeOff (f.closingBook p) .debtor f.closing.when f.observed f.noSuccessor=
      some (f.remainder p) ∧ Windup.Security.link (f.ledger p)=true := by
  have a := f.parties h
  obtain ⟨_,_,_,_,_,_,_,_,d,_⟩ := h.2.1
  constructor
  · rw [Windup.ceased]
    exact ⟨⟨Ne.symm a.2.1,.nil,(fun _ e => by cases e)⟩,d,f.closed h,h.2.2.2.2.1,
       0,.start,Nat.sub_zero _⟩
  · simp only [Windup.Security.link,Bool.and_eq_true,beq_iff_eq,bne_iff_ne]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,Ne.symm a.2.2.2.2.2.1⟩,Ne.symm a.2.2.1⟩,
      Ne.symm a.2.2.2.2.2.2.2.1⟩,rfl⟩,rfl⟩,(f.stage h).2.2⟩,f.openByClosing h⟩

def presented (f : Events) (p : Plan) :=
  Personal.End.addressed (f.guaranty p) f.answerTo &&
    Personal.End.timely {} f.closing.when f.answerTo

def InTime (f : Events) :=
  f.court.debt=f.principal.key ∧ f.court.security=f.security.key ∧
  f.court.lender=f.sale.buyer ∧ f.court.respondent=f.security.provider ∧
  f.security.opens.through f.court.filed=true ∧ f.court.filed.through f.security.expires=true ∧
  f.principal.due.earlier f.court.filed=true ∧ f.court.route≠.informalDemand ∧
  f.court.filed.earlier f.closing.when=true

theorem timely (f : Events) (p : Plan) :
    f.presented p=true ↔ f.InTime := by
  simp [presented,Personal.End.addressed,Personal.End.timely,answerTo,guaranty,InTime,and_assoc,f.residual_face.2.1]

def saved (f : Events) (p : Plan) :=
  if f.presented p then min (f.cover p) f.court.amount else 0

theorem saved_iff (f : Events) (p : Plan) (n : Nat) :
    f.saved p=n ↔
      (InTime f ∧ n≤f.cover p ∧ n≤f.court.amount ∧ (n=f.cover p ∨ n=f.court.amount)) ∨
      (¬InTime f ∧ n=0) := by
  unfold saved
  rw [←timely f p]
  cases f.presented p
  · simp [eq_comm]
  · simp only [ite_true,true_and,not_true_eq_false,false_and,or_false,Nat.min_def]
    split <;> omega

end Dogma.Joined.Events
