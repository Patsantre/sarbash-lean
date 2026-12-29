import Dogma.Takeover
import Dogma.TakeoverPhrase



set_option autoImplicit false
namespace Dogma.Assumption.Takeover.Conduct
open Obligations.DebtAssumption
open Takeover (pact signatures begins matchesText date)

def fits (a : Text) :=
  let b := a.subject
  b.key==a.ref.debt && b.deal==a.ref.contract && b.creditor==a.ref.creditor &&
    b.debtor==a.ref.original && decide (0<b.units)

def Subject (a : Text) :=
  let b := a.subject
  b.key=a.ref.debt ∧ b.deal=a.ref.contract ∧ b.creditor=a.ref.creditor ∧
    b.debtor=a.ref.original ∧ 0<b.units

theorem subject (a) : fits a=true ↔ Subject a := by simp [fits,Subject,and_assoc]

def effective (v : Scope) (a : Text) (xs : List Signature) (t : Moment) :=
  if fits a then
    ((Wills.formed v (pact a) (signatures a xs) t).map (begins a)).filter (·.through t)
  else none

def Made (v : Scope) (a : Text) (xs : List Signature) (t d : Moment) :=
  Subject a ∧ d.through t=true ∧ Wills.Ordinary (pact a) (signatures a xs) t ∧
    ∃ s,Wills.Candidate v (pact a) (signatures a xs) t s ∧
      (∀ k,Wills.Candidate v (pact a) (signatures a xs) t k → s.through k=true) ∧
      begins a s=d

theorem made (v a xs t d) : effective v a xs t=some d ↔ Made v a xs t d := by
  have prior : (∃ s,Wills.formed v (pact a) (signatures a xs) t=some s ∧ begins a s=d) ↔
      Wills.Ordinary (pact a) (signatures a xs) t ∧
        ∃ s,Wills.Candidate v (pact a) (signatures a xs) t s ∧
          (∀ k,Wills.Candidate v (pact a) (signatures a xs) t k → s.through k=true) ∧
          begins a s=d := by
    simp only [Wills.first_iff]
    exact ⟨fun ⟨s,⟨i,b,q⟩,w⟩ => ⟨i,s,b,q,w⟩,fun ⟨i,s,b,q,w⟩ => ⟨s,⟨i,b,q⟩,w⟩⟩
  rw [Made,←prior]
  cases g : fits a <;> cases h : Wills.formed v (pact a) (signatures a xs) t <;>
    simp [effective,←subject,g,h,Option.filter]
  rintro rfl
  rfl

theorem partiesAt (v a xs t d) (k : Made v a xs t d) :
    a.business.creditor=true ∧ a.business.original=true ∧
    (v=.originalParties ∨ a.business.incoming=true) ∧
    (∀ p,p=a.ref.creditor ∨ p=a.ref.incoming →
      ∃ x ∈ xs,x.text=a ∧ x.time.through d=true ∧ x.who=p) ∧
    (∀ u,a.delay=some u → u.through d=true) ∧
    ¬ Wills.Voted (pact a) (signatures a xs) t a.ref.original := by
  obtain ⟨_,_,ord,s,w,_,rfl⟩ := k
  obtain ⟨⟨u,o,_⟩,p,b⟩ := w.2.2
  obtain ⟨i,j,l⟩ := b rfl
  have same : (begins a s).through (begins a s)=true := by simp [Moment.through_iff]
  obtain ⟨q,z⟩ := (date ..).mp same
  refine ⟨i,j,l,?_,z,?_⟩
  · intro person h
    have yes := p person (by simp [pact,Agreement.participants,h])
    obtain ⟨x,e,g,y,m⟩ := (matchesText ..).mp yes
    refine ⟨x,e,g,?_,m⟩
    simp only [Moment.through_iff] at q y ⊢
    omega
  intro h
  have e := ord _ h
  simp [pact,Agreement.participants] at e u o
  exact e.elim u o

theorem preserved {a : Text} (h : a.subject.conduct=.doAct ∨ a.clause=.release) (v xs t) :
    effective v a xs t=Takeover.effective v a xs t := by
  have eq : fits a=Takeover.fits a := by
    apply Bool.eq_iff_iff.mpr
    rw [subject,Takeover.subject]
    simp only [Subject,Takeover.Subject,h,true_and]
  simp only [effective,Takeover.effective,eq]




def provision : Clause → Option Bool
  | .ordinary | .solidary => some false
  | .subsidiary => some true
  | _ => none

def findings (v : Scope) (x : Text) (xs : List Signature) (t : Moment)
    (canTransfer : Evidence) (w : Word.View) : Option (Moment × List Word.Status) := do
  if canTransfer==.yes then
    let s ← provision x.clause
    let d ← effective v x xs t
    some (d,Word.effects w s false)
  else none

def Admits (v : Scope) (x : Text) (xs : List Signature) (t : Moment)
    (canTransfer : Evidence) (w : Word.View) (d : Moment) (p : Word.Status) :=
  ∃ ps, findings v x xs t canTransfer w=some (d,ps) ∧ p∈ps

theorem outcomes (v x xs t c w d p) :
    Admits v x xs t c w d p ↔
      c=.yes ∧ Made v x xs t d ∧ ∃ s, provision x.clause=some s ∧
        Word.compatible w s false p := by
  rw [←made]
  cases c <;> cases a : provision x.clause <;> cases b : effective v x xs t <;>
    simp [Admits,findings,a,b,Word.mode_iff]
  constructor
  · rintro ⟨_,⟨rfl,rfl⟩,m⟩; exact ⟨rfl,(Word.mode_iff ..).mp m⟩
  · rintro ⟨rfl,m⟩; exact ⟨_,⟨rfl,rfl⟩,(Word.mode_iff ..).mpr m⟩

theorem both (v x xs t c w d) :
    Admits v x xs t c w d .both ↔
      c=.yes ∧ Made v x xs t d ∧ (x.clause=.ordinary ∨ x.clause=.solidary) := by
  rw [outcomes]
  cases x.clause <;> simp [provision,Word.compatible]

theorem plain (v x xs t d) (h : Made v x xs t d) (s : x.clause=.ordinary)
    (w : Word.View) :
    findings v x xs t .yes w=some (d,[.both]) := by
  have z := (made ..).mpr h
  cases w <;> simp [findings,s,provision,z,Word.effects,Word.fires]
end Dogma.Assumption.Takeover.Conduct
