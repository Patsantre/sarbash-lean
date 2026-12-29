import Dogma.DebtRegistration


set_option autoImplicit false
namespace Dogma.Assumption.Formal.Paperwork
open Obligations.ClaimTransfer.Formality
open Obligations.DebtAssumption (Decision Problem Agreement)
open Cession.Archive (clock)
open Cession.Form (When registry)

inductive Detail where | general | listed deriving DecidableEq

def names (r : Reference Key Person) (id : Key) :=
  r.rights.any (fun ys => decide (id ∈ ys))

def explicit (x : Folder) (z : Index) (k : Option Key) :=
  let debt := x.draft.text.ref.debt
  names x.evidence.page.ref debt && k.all fun id =>
    (record x z id).all fun e => names e.ref debt

theorem identified (x z k) : explicit x z k=true ↔
    (∃ xs,x.evidence.page.ref.rights=some xs ∧ x.draft.text.ref.debt ∈ xs) ∧
    ∀ id,k=some id → ∀ e,Relevant x z id e →
      ∃ ys,e.ref.rights=some ys ∧ x.draft.text.ref.debt ∈ ys := by
  have m (r : Reference Key Person) (i : Key) :
      names r i=true ↔ ∃ xs,r.rights=some xs ∧ i∈xs := by
    cases e : r.rights <;> simp [names,e,Option.any]
  cases k <;> simp [explicit,m,Option.all,List.all_eq_true,related]

def assemble (x : Folder) (z : Index) (k : Option Key) (r : Record) : Record :=
  {r with form:=some ⟨x.draft.text.ref,facts x z k,fun _ => some x.evidence.assent⟩}

def transfer (x : Folder) (z k r) :=
  (deal x.draft).decide (assemble x z k r) (clock x.cut) (clock x.seen)

def office (x : Folder) (z k r) (third : Person) (b : Knowledge) :=
  (deal x.draft).registration (assemble x z k r) third (clock x.cut) (clock x.seen) b



def aligned (x : Folder) (r : Record) :=
  Wills.formed .originalParties (deal x.draft) r.assents x.cut==some x.accepted

def Aligned (x : Folder) (r : Record) :=
  let a := deal x.draft
  Wills.Ordinary a r.assents x.cut ∧
    Wills.Candidate .originalParties a r.assents x.cut x.accepted ∧
    ∀ t,Wills.Candidate .originalParties a r.assents x.cut t → x.accepted.through t=true

theorem signatures (x r) : aligned x r=true ↔ Aligned x r := by
  simp [aligned,Aligned,Wills.first_iff]

def Allowed (x : Folder) (z : Index) (v : When) (k : Option Key) (r : Record) (m : Detail) :=
  Ready x z v k ∧ Aligned x r ∧ r.form=none ∧ (Cession.Form.known x.origin).isSome=true ∧
    (m=.general ∨ explicit x z k=true)

def test (x : Folder) (z : Index) (v : When) (r : Record) (m : Detail) (third : Person) (b : Knowledge) :=
  (registry v z.rule).bind fun k =>
    if matchPage x && z.source==x.source && z.complete==.yes && aligned x r && r.form.isNone &&
      (Cession.Form.known x.origin).isSome && (m==.general || explicit x z k) then
      some (k,office x z k r third b)
    else none

theorem check (x z v r m third b k y) :
    test x z v r m third b=some (k,y) ↔ Allowed x z v k r m ∧ office x z k r third b=y := by
  cases g : registry v z.rule with
  | none => simp [test,Allowed,Ready,g]
  | some val =>
    have h : (matchPage x && z.source==x.source && z.complete==.yes && aligned x r && r.form.isNone &&
      (Cession.Form.known x.origin).isSome && (m==.general || explicit x z val))=true ↔
      Allowed x z v val r m := by
      cases e : r.form <;> simp [Allowed,Ready,matched,signatures,e,g,and_assoc]
    simp only [test,g,Option.bind,h]
    split
    · next a =>
      have a' := h.mp a
      simp [Allowed,Ready,g] at a' ⊢
      constructor
      · rintro ⟨rfl,w⟩
        exact ⟨by simpa using a',w⟩
      rintro ⟨⟨⟨_,_,_,rfl⟩,_⟩,w⟩
      exact ⟨rfl,w⟩
    next a =>
      constructor
      · intro w; cases w
      rintro ⟨q,_⟩
      obtain rfl := Option.some.inj (g.symm.trans q.1.2.2.2)
      exact (a (h.mpr q)).elim

def outsider (x : Folder) (i : Person) :=
  let r := x.draft.text.ref
  i≠r.creditor ∧ i≠r.original ∧ i≠r.incoming

theorem action (x z k r i b d) (g : outsider x i) (h : transfer x z k r=.ok d) :
    office x z k r i b =
      if d.finding=.transferred then (working x z k b).mapError Problem.form else .ok .noTransfer := by
  obtain ⟨a,c,l⟩ := g
  have out (g1 : i≠(deal x.draft).ref.creditor) (g2 : i≠(deal x.draft).ref.original)
      (g3 : i≠(deal x.draft).ref.incoming) :
      ¬(i=(deal x.draft).ref.creditor ∨ i=(deal x.draft).ref.original ∨ i=(deal x.draft).ref.incoming) := by
    simp [g1,g2,g3]
  have n:=out a c l
  unfold office Agreement.registration
  unfold transfer at h
  simp only [Bool.or_eq_true,beq_iff_eq,or_assoc,n,Bool.false_eq_true,if_false,bind,Except.bind,pure,Except.pure,h,bne_iff_ne]
  by_cases found : d.finding=.transferred
  · simp only [found,ne_eq,not_true_eq_false,if_false,if_true]
    cases x with
    | mk src draft accepted through cut known origin evidence =>
      cases draft with
      | mk text parties => cases parties <;> rfl
  simp [found]
theorem publicity (x z v r m i b k) (g : outsider x i) :
    test x z v r m i b=some (some k,.ok .registered) ↔
      Allowed x z v (some k) r m ∧
      (∃ d,transfer x z (some k) r=.ok d ∧ d.finding=.transferred) ∧
      NoPrior x z k ∧ seen x z k := by
  rw [check,←(process x z k b).1]
  cases h : transfer x z (some k) r with
  | ok d =>
    rw [action _ _ _ _ _ _ _ g h]
    cases working x z (some k) b <;>
      by_cases p : d.finding=.transferred <;> simp [Except.mapError,p]
  | error j =>
    obtain ⟨a,c,l⟩ := g
    have s : i≠(deal x.draft).ref.creditor := a
    have s' : i≠(deal x.draft).ref.original := c
    have s'' : i≠(deal x.draft).ref.incoming := l
    unfold transfer at h
    simp [office,Agreement.registration,s,s',s'',bind,Except.bind,pure,Except.pure,h]

end Dogma.Assumption.Formal.Paperwork
