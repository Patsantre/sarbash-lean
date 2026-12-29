import Dogma.TakeoverSilenceRegister




set_option autoImplicit false

namespace Dogma.Assumption.Takeover.Silence
open Dogma.Assumption.Formal.Paperwork
open Cession.Archive (clock)
open Cession.Form (known rank When)
open Obligations.DebtAssumption (Decision Agreement)

def replacement (x : Folder) (t : Moment) : Decision :=
  ⟨.transferred,.replacement,some (clock x.accepted),some (clock t),false⟩

def change (x : Folder) (d : Decision) : Option Moment :=
  d.effective.bind fun u =>
    let t : Moment := ⟨u.day,u.withinDay⟩
    if d.finding=.transferred ∧ d.mode=.replacement ∧ d.agreed=some (clock x.accepted) ∧
       d.releaseDeclined=false ∧ x.accepted.through t=true ∧ t.through x.cut=true
    then some t else none

theorem change_iff (x d t) : change x d=some t ↔
    d=replacement x t ∧ x.accepted.through t=true ∧ t.through x.cut=true := by
  simp only [change,Option.bind_eq_some]
  constructor
  · rintro ⟨u,e,g⟩
    split at g
    · next h =>
      obtain ⟨i,m,a,r,s,c⟩ := h
      obtain rfl := Option.some.inj g
      refine ⟨?_,s,c⟩
      cases d
      simp_all [replacement,clock]
    cases g
  rintro ⟨rfl,s,c⟩
  exact ⟨clock t,rfl,if_pos ⟨rfl,rfl,rfl,rfl,s,c⟩⟩

def starts (f : Dossier) : Option Moment :=
  if form f.doc .minimum=some true then
    (ruling f).bind fun r => r.toOption.bind (change f.doc)
  else none

theorem starts_iff (f t) : starts f=some t ↔
    form f.doc .minimum=some true ∧ ruling f=some (.ok (replacement f.doc t)) ∧
    f.doc.accepted.through t=true ∧ t.through f.doc.cut=true := by
  unfold starts
  split
  · next g =>
    simp only [g,true_and,Option.bind_eq_some,change_iff]
    constructor
    · rintro ⟨r,h,d,k,rfl,s,c⟩
      cases r with
      | error _ => cases k
      | ok _ => cases Option.some.inj k; exact ⟨h,s,c⟩
    rintro ⟨h,s,c⟩
    exact ⟨_,h,_,rfl,rfl,s,c⟩
  next g => simp [g]



def Effective (f : Dossier) (t : Moment) :=
  Eligible f ∧ (∃ a,known f.doc.origin=some a ∧ rank a ≤ rank (level f.doc)) ∧
  transfer f.doc f.book none (history f)=.ok (replacement f.doc t) ∧
  f.doc.accepted.through t=true ∧ t.through f.doc.cut=true

theorem effective_iff (f t) : starts f=some t ↔ Effective f t := by
  rw [starts_iff,adequateForm,ruled f none]
  simp only [Effective,true_or,and_true]
  exact ⟨fun ⟨⟨_,b⟩,⟨a,d⟩,s⟩ => ⟨a,b,d,s⟩,
    fun ⟨a,b,d,s⟩ => ⟨⟨a.1,b⟩,⟨a,d⟩,s⟩⟩

def redirect (f : Dossier) :=
  (starts f).map fun t => (t,Cession.replace f.doc.source .debtor f.doc.draft.text.ref.incoming)

theorem redirected (f t b) : redirect f=some (t,b) ↔
    Effective f t ∧ Cession.Content f.doc.source b ∧
    b.creditor=f.doc.source.creditor ∧ b.debtor=f.doc.draft.text.ref.incoming := by
  have h : redirect f=some (t,b) ↔ starts f=some t ∧
      Cession.replace f.doc.source .debtor f.doc.draft.text.ref.incoming=b := by
    cases e : starts f <;> simp [redirect,e]
  rw [h,effective_iff,Cession.replace_iff]
  simp

theorem sameDebtorDecision (f : Dossier) (z : Index) (v : When) :
    redirect {f with book:=z,reading:=v}=redirect f := by rfl



theorem afterChange (f t b i q k) (o : outsider f.doc i) (h : redirect f=some (t,b)) :
    publication f i q=some (some k,.ok .registered) ↔
    filing f q=some (some k,.ok .registered) := by
  rw [registered _ _ _ _ o,filed]
  have r := ((starts_iff ..).mp ((effective_iff ..).mpr ((redirected ..).mp h).1)).2.1
  exact ⟨fun ⟨s,_,e⟩ => ⟨s,e⟩,fun ⟨s,e⟩ => ⟨s,⟨_,r,rfl⟩,e⟩⟩

def duty (b : Bond) : Obligations.Obligation Person (Object × Nat) :=
  ⟨b.debtor,b.creditor,match b.conduct with
    | .doAct => .perform (b.object,b.units)
    | .abstain => .refrain (b.object,b.units)⟩

def duties (f : Dossier) :=
  (ruling f).map fun r => r.bind fun d => (deal f.doc.draft).duties d (duty f.doc.source)

theorem addresses (f d) (h : ruling f=some (.ok d)) :
    duties f=some (.ok
      (if d.mode.owesOriginal then some (duty f.doc.source) else none,
       if d.mode.owesIncoming then
         some (duty (Cession.replace f.doc.source .debtor f.doc.draft.text.ref.incoming))
       else none)) := by
  obtain ⟨s,_,_,c,o,_⟩ := ((ruled f none _).mp h).1.1
  rw [s] at c o
  have a : f.doc.source.creditor=(deal f.doc.draft).ref.creditor := c
  have b : f.doc.source.debtor=(deal f.doc.draft).ref.original := o
  simp only [duties,h,Option.map,Except.bind,Agreement.duties,duty,Cession.replace,bne_iff_ne,
    Bool.or_eq_true,a,b,ne_eq,not_true_eq_false,or_self,if_false,pure,Except.pure,bind]
  rfl

theorem sole (f t b) (h : redirect f=some (t,b)) : duties f=some (.ok (none,some (duty b))) := by
  obtain ⟨s,c,i,n⟩ := (redirected ..).mp h
  have eq := (Cession.replace_iff f.doc.source b .debtor _).mpr
    ⟨c,Or.inr ⟨rfl,i,n⟩⟩
  rw [←eq]
  exact addresses f _ ((starts_iff ..).mp ((effective_iff ..).mpr s)).2.1

theorem abstention (f t b) (h : redirect f=some (t,b)) (u : f.doc.source.conduct=.abstain) :
    duties f=some (.ok (none,some
      ⟨f.doc.draft.text.ref.incoming,f.doc.source.creditor,
        .refrain (f.doc.source.object,f.doc.source.units)⟩)) ∧
    ∀ q,b.matches q=true ↔ q=⟨f.doc.source.creditor,f.doc.draft.text.ref.incoming,
       .abstain,f.doc.source.object,f.doc.source.units⟩ := by
  obtain ⟨_,⟨_,_,_,_,m,o,w⟩,i,n⟩ := (redirected ..).mp h
  rw [sole _ _ _ h]
  simp only [duty,m,u,i,n,o,w,exact_request,Bond.answer]
  exact ⟨True.intro,fun _ => eq_comm⟩



namespace Flip

def bond (b : Bond) : Bond :=
  {b with conduct:=match b.conduct with | .doAct => .abstain | .abstain => .doAct}
def text (a : Text) := {a with subject:=bond a.subject}
def draft (d : Draft) := {d with text:=text d.text}
def doc (x : Folder) : Folder :=
  {x with source:=bond x.source,draft:=draft x.draft,
          evidence:={x.evidence with draft:=draft x.evidence.draft}}
def note (n : Note) := {n with draft:=draft n.draft}
def book (z : Index) := {z with source:=bond z.source,entries:=z.entries.map note}
def vote (u : Signature) := {u with text:=text u.text}
def all (f : Dossier) :=
  {f with doc:=doc f.doc,book:=book f.book,votes:=f.votes.map vote}

theorem twice (b : Bond) : bond (bond b)=b := by
  cases b with | mk _ _ _ _ _ _ m _ _ => cases m <;> rfl

private theorem textTwice (a : Text) : text (text a)=a := by simp [text,twice]
private theorem draftTwice (d : Draft) : draft (draft d)=d := by simp [draft,textTwice]
private theorem same {α : Type} [DecidableEq α] (g : α → α) (inv : ∀ a,g (g a)=a) (a b : α) :
    (g a==g b)=(a==b) := by
  rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq]
  exact ⟨fun h => by simpa only [inv] using congrArg g h,congrArg g⟩

theorem samePage (x) : inspect (doc x)=inspect x := by
  simp only [inspect,doc,same draft draftTwice,
    show ∀ a,(draft a).text.subject=bond a.text.subject from fun _ => rfl,same bond twice]
  rfl

theorem sameForm (x v) : form (doc x) v=form x v := by
  unfold form
  rw [samePage]
  rfl

theorem sameTransaction (x) : transaction (doc x)=transaction x := by rfl

private theorem votes (a : Text) (xs : List Signature) :
    Takeover.signatures (text a) (xs.map vote)=Takeover.signatures a xs := by
  induction xs with
  | nil => rfl
  | cons u us ih =>
    unfold Takeover.signatures at *
    simp only [List.map_cons,List.filter_cons,show (vote u).text=text u.text from rfl,
      same text textTwice]
    split <;> simp only [List.map_cons,ih] <;> rfl

theorem sameHistory (f) : history (all f)=history f := by
  simp only [history,all,doc,show ∀ d,(draft d).text=text d.text from fun _ => rfl,votes]

private theorem notes (d : Draft) (ns : List Note) :
    ((ns.map note).filter fun n => n.draft==draft d).map Note.act =
      (ns.filter fun n => n.draft==d).map Note.act := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    simp only [List.map_cons,List.filter_cons,show (note n).draft=draft n.draft from rfl,
      same draft draftTwice]
    split <;> simp only [List.map_cons,ih] <;> rfl

theorem sameEntries (x z) : entries (doc x) (book z)=entries x z := notes x.draft z.entries

theorem sameEligible (f) : eligible (all f)=eligible f := by
  unfold eligible
  rw [sameHistory,show (all f).doc=doc f.doc from rfl,samePage]
  rfl

theorem sameRuling (f) : ruling (all f)=ruling f := by
  unfold ruling
  rw [sameEligible,sameHistory]
  rfl

theorem sameChoice (f) : choose (all f)=choose f := by
  have ex (k) : explicit (doc f.doc) (book f.book) k=explicit f.doc f.book k := by
    simp only [explicit,record,sameEntries]
    rfl
  unfold choose
  simp only [sameEligible,show (all f).doc=doc f.doc from rfl,
    show (all f).book=book f.book from rfl,ex,
    show ∀ z,(book z).source=bond z.source from fun _ => rfl,
    show ∀ x,(doc x).source=bond x.source from fun _ => rfl,same bond twice]
  rfl

private theorem factsEq (x z k) : facts (doc x) (book z) k=facts x z k := by
  unfold facts
  rw [sameEntries]
  rfl

theorem sameFiling (f b) : filing (all f) b=filing f b := by
  unfold filing
  simp only [sameChoice,show (all f).doc=doc f.doc from rfl,
    show (all f).book=book f.book from rfl,working,factsEq]
  rfl

theorem samePublication (f i b) : publication (all f) i b=publication f i b := by
  unfold publication
  simp only [sameChoice,sameHistory,show (all f).doc=doc f.doc from rfl,
    show (all f).book=book f.book from rfl,office,assemble,factsEq]
  rfl

theorem sameStart (f) : starts (all f)=starts f := by
  unfold starts
  rw [sameRuling,show (all f).doc=doc f.doc from rfl,sameForm]
  rfl

theorem sameChange (f) :
    redirect (all f)=(redirect f).map (fun p => (p.1,bond p.2)) := by
  unfold redirect
  rw [sameStart]
  cases starts f <;> rfl

end Flip
end Dogma.Assumption.Takeover.Silence
