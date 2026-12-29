import Dogma.TakeoverSilence



set_option autoImplicit false
namespace Dogma.Assumption.Takeover.Silence
open Dogma.Assumption.Formal.Paperwork
open Cession.Archive (clock)
open Cession.Form (When registry known)
open Obligations.ClaimTransfer.Formality (Knowledge Effect)
open Obligations.DebtAssumption (Decision Problem Advance Message Withdrawal)

theorem separate (x : Folder) (r : Assumption.Record) (z z' : Index) (k k' : Option Key) :
    transfer x z k r = transfer x z' k' r := by rfl



structure Dossier where
  doc : Folder
  book : Index
  votes : List Signature
  messages : List (Message Key Person) := []
  advance : List (Advance Key Person) := []
  withdrawals : List (Withdrawal Key Person) := []
  detail : Detail := .listed
  reading : When := .required

def history (f : Dossier) : Assumption.Record :=
  {completeThrough:=clock f.doc.through,
   assents:=Takeover.signatures f.doc.draft.text f.votes,
   messages:=f.messages,advance:=f.advance,withdrawals:=f.withdrawals}

def eligible (f : Dossier) :=
  inspect f.doc && aligned f.doc (history f) && (known f.doc.origin).isSome &&
    (f.detail==.general || names f.doc.evidence.page.ref f.doc.draft.text.ref.debt)

def Eligible (f : Dossier) :=
  Checked f.doc ∧ Aligned f.doc (history f) ∧ (∃ a,known f.doc.origin=some a) ∧
  (f.detail=.general ∨ ∃ ks,f.doc.evidence.page.ref.rights=some ks ∧ f.doc.draft.text.ref.debt∈ks)

theorem eligible_iff (f) : eligible f=true ↔ Eligible f := by
  cases h : known f.doc.origin <;> cases g : f.doc.evidence.page.ref.rights <;>
    simp [eligible,Eligible,inspected,Formal.Paperwork.signatures,h,names,g,Option.any,and_assoc]

theorem voted (f : Dossier) (h : Eligible f) (p : Person) :
    (p∈f.doc.evidence.assent ↔ ∃ u∈f.votes,u.text=f.doc.draft.text ∧
       u.time.through f.doc.accepted=true ∧ u.who=p) ∧
    (p∈f.doc.evidence.assent ↔ ∃ u∈f.votes,u.text=f.doc.draft.text ∧
       u.time.through f.doc.cut=true ∧ u.who=p) := by
  rw [←matchesText,←matchesText]
  exact parties f.doc h.1 (history f) h.2.1 p



def ruling (f : Dossier) : Option (Except Problem Decision) :=
  if eligible f then some (transfer f.doc f.book none (history f)) else none

theorem ruled (f : Dossier) (k : Option Key) (v) :
    ruling f=some v ↔ Eligible f ∧ transfer f.doc f.book k (history f)=v := by
  rw [separate f.doc (history f) f.book f.book k none]
  cases h : eligible f <;> simp [ruling,h,←eligible_iff]

theorem independent (f : Dossier) (z : Index) (v : When) :
    ruling {f with book:=z,reading:=v}=ruling f := by rfl

def choose (f : Dossier) : Option (Option Key) :=
  (registry f.reading f.book.rule).bind fun k =>
    if eligible f && f.book.source==f.doc.source && f.book.complete==.yes &&
        (f.detail==.general || explicit f.doc f.book k) then some k else none

def Selected (f : Dossier) (k : Option Key) :=
  Eligible f ∧ f.book.source=f.doc.source ∧ f.book.complete=.yes ∧
  registry f.reading f.book.rule=some k ∧
  (f.detail=.general ∨ ∀ i,k=some i → ∀ e,Relevant f.doc f.book i e →
    ∃ ks,e.ref.rights=some ks ∧ f.doc.draft.text.ref.debt∈ks)

theorem selected (f k) : choose f=some k ↔ Selected f k := by
  simp only [choose,Selected,Option.bind_eq_some]
  constructor
  · rintro ⟨j,g,t⟩
    split at t
    · next h =>
      obtain rfl := Option.some.inj t
      simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,eligible_iff,identified] at h
      obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := h
      exact ⟨a,b,c,g,d.imp_right And.right⟩
    cases t
  rintro ⟨a,b,c,g,d⟩
  refine ⟨k,g,if_pos ?_⟩
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,eligible_iff,identified]
  refine ⟨⟨⟨a,b⟩,c⟩,?_⟩
  rcases d with y|y
  · exact Or.inl y
  rcases a.2.2.2 with m|m
  · exact Or.inl m
  exact Or.inr ⟨m,y⟩


def filing (f : Dossier) (b : Knowledge) :=
  (choose f).map fun k => (k,working f.doc f.book k b)


def publication (f : Dossier) (i : Person) (b : Knowledge) :=
  (choose f).map fun k => (k,office f.doc f.book k (history f) i b)

theorem filed (f b k) :
    filing f b=some (some k,.ok .registered) ↔
    Selected f (some k) ∧ NoPrior f.doc f.book k ∧ seen f.doc f.book k := by
  rw [←selected,←(process f.doc f.book k b).1]
  cases h : choose f <;> simp [filing,h]
  rintro rfl
  rfl

theorem publicAnswer (f i b k y) :
    publication f i b=some (k,y) ↔ Selected f k ∧ office f.doc f.book k (history f) i b=y := by
  rw [←selected]
  cases h : choose f <;> simp [publication,h]
  rintro rfl
  rfl

theorem effect (f i b k d y) (o : outsider f.doc i) (h : ruling f=some (.ok d)) :
    publication f i b=some (k,y) ↔ Selected f k ∧
    (if d.finding=.transferred then (working f.doc f.book k b).mapError Problem.form
      else .ok .noTransfer)=y := by
  rw [publicAnswer,action _ _ _ _ _ _ _ o ((ruled f k _).mp h).2]

theorem registered (f i b k) (o : outsider f.doc i) :
    publication f i b=some (some k,.ok .registered) ↔
    Selected f (some k) ∧ (∃ d,ruling f=some (.ok d) ∧ d.finding=.transferred) ∧
    NoPrior f.doc f.book k ∧ seen f.doc f.book k := by
  rw [publicAnswer,←(process f.doc f.book k b).1]
  simp only [ruled f (some k)]
  by_cases s : Selected f (some k)
  · simp only [s,s.1,true_and]
    cases h : transfer f.doc f.book (some k) (history f) with
    | ok d =>
      rw [action _ _ _ _ _ _ _ o h]
      cases working f.doc f.book (some k) b <;>
        by_cases p : d.finding=.transferred <;> simp [Except.mapError,p]
    | error j =>
      obtain ⟨a,c,l⟩ := o
      have t : i≠(deal f.doc.draft).ref.creditor := a
      have u : i≠(deal f.doc.draft).ref.original := c
      have v : i≠(deal f.doc.draft).ref.incoming := l
      unfold transfer at h
      simp [office,Obligations.DebtAssumption.Agreement.registration,t,u,v,bind,Except.bind,pure,Except.pure,h]
  simp [s]

theorem absent (f i b k d) (o : outsider f.doc i) (h : ruling f=some (.ok d))
    (g : d.finding=.transferred) :
    publication f i b=some (some k,.ok (missing b)) ↔
    Selected f (some k) ∧ NoPrior f.doc f.book k ∧ ¬seen f.doc f.book k := by
  rw [effect _ _ _ _ _ _ o h,if_pos g,←(process f.doc f.book k b).2.1]
  cases working f.doc f.book (some k) b <;> simp [Except.mapError]

theorem noChange (f i b k d) (o : outsider f.doc i) (h : ruling f=some (.ok d))
    (g : d.finding≠.transferred) :
    publication f i b=some (k,.ok .noTransfer) ↔ Selected f k := by
  rw [effect _ _ _ _ _ _ o h,if_neg g,and_iff_left rfl]


theorem oldPublication (f : Dossier)
    (g : f.doc.draft.text.subject.conduct=.doAct ∨ f.doc.draft.text.clause=.release)
    (i b k y) : publication f i b=some (k,y) ↔
    test f.doc f.book f.reading (history f) f.detail i b=some (k,y) := by
  rw [publicAnswer,check]
  have h : Matched f.doc ↔ Checked f.doc := by
    rw [←matched,oldGate,and_iff_left g]
  simp only [Selected,Eligible,Allowed,Ready,h,show (history f).form=none from rfl,identified]
  have someForm : (known f.doc.origin).isSome=true ↔ ∃ a,known f.doc.origin=some a := by
    cases known f.doc.origin <;> simp
  rw [someForm]
  constructor
  · rintro ⟨⟨⟨m,a,q,p⟩,s,t,u,r⟩,w⟩
    refine ⟨⟨⟨m,s,t,u⟩,a,True.intro,q,?_⟩,w⟩
    exact p.elim Or.inl fun l => r.imp_right (And.intro l)
  rintro ⟨⟨⟨m,s,t,u⟩,a,_,q,p⟩,w⟩
  exact ⟨⟨⟨m,a,q,p.imp_right And.left⟩,s,t,u,p.imp_right And.right⟩,w⟩

end Dogma.Assumption.Takeover.Silence
