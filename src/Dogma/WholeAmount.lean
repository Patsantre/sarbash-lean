import Dogma.WholeAgreement




set_option autoImplicit false
namespace Dogma.Whole.Package
open Obligations.ContractTransfer
open Assumption.Defence (Time)
abbrev CreditRow := CreditPosition String String String
abbrev DutyRow := DutyPosition String String String
def review (c : Contract) (p : Paper) (t s : Time) :=
  if scope c p && belongs c t then do
    let a ← (c.statement t s).toOption
    let d ← (c.assess t s).toOption
    if d=a.decision then return a else none
  else none

theorem reviewed (c p t s a) :
    review c p t s=some a ↔ Full c p ∧ Signers c t ∧ c.statement t s=.ok a ∧
      c.assess t s=.ok a.decision := by
  cases h : c.statement t s <;> cases j : c.assess t s <;>
    simp [review,scope_iff,names,h,j,Except.toOption,and_assoc]
  rename_i u k
  simp only [←scope_iff,←names]
  cases scope c p <;> cases belongs c t <;> simp
  by_cases e : u=a
  · subst u; by_cases q : k=a.decision <;> simp [q]
  by_cases q : k=u.decision <;> simp [q,e]

def recorded (x : DutyRow) :=
  x.credited.foldl (fun n k => n+k.2) 0

def price (p : Paper) (k : Line) (e : CreditRow) :=
  k.creditor==p.about.original && k.debtor==p.about.creditor && k.id==e.id &&
    k.item==e.item && e.remaining+e.discharged==k.unitCount &&
    e.holder==(if e.remaining=0 then none else some p.about.incoming)

def works (p : Paper) (k : Line) (e : DutyRow) :=
  k.creditor==p.about.creditor && k.debtor==p.about.original && k.id==e.id &&
    k.item==e.item && e.remaining+recorded e==k.unitCount &&
    e.mode==some .replacement && e.againstOriginal.isNone

def Price (p : Paper) (k : Line) (e : CreditRow) :=
  k.creditor=p.about.original ∧ k.debtor=p.about.creditor ∧ k.id=e.id ∧
    k.item=e.item ∧ e.remaining+e.discharged=k.unitCount ∧
    e.holder=(if e.remaining=0 then none else some p.about.incoming)

def Works (p : Paper) (k : Line) (e : DutyRow) :=
  k.creditor=p.about.creditor ∧ k.debtor=p.about.original ∧ k.id=e.id ∧
    k.item=e.item ∧ e.remaining+recorded e=k.unitCount ∧
    e.mode=some .replacement ∧ e.againstOriginal=none

theorem cost (p k e) : price p k e=true ↔ Price p k e := by
  simp [price,Price,and_assoc]

theorem duty (p k e) : works p k e=true ↔ Works p k e := by
  cases h : e.againstOriginal <;> simp [works,Works,h,and_assoc]

def exactCover (p : Paper) (a : Account) :=
  Many.distinct (a.credits.map CreditPosition.id ++ a.duties.map DutyPosition.id) &&
  p.lines.all (fun k => a.decision.moves k.id &&
    (a.credits.any (price p k) || a.duties.any (works p k))) &&
  a.credits.all (fun e => p.lines.any fun k => price p k e) &&
  a.duties.all (fun e => p.lines.any fun k => works p k e)

def Accounted (p : Paper) (a : Account) :=
  Many.Distinct (a.credits.map CreditPosition.id ++ a.duties.map DutyPosition.id) ∧
  (∀ k∈p.lines,a.decision.moves k.id=true ∧
    ((∃ e∈a.credits, Price p k e) ∨ (∃ e∈a.duties, Works p k e))) ∧
  (∀ e∈a.credits,∃ k∈p.lines,Price p k e) ∧
  (∀ e∈a.duties,∃ k∈p.lines,Works p k e)

theorem all (p a) : exactCover p a=true ↔ Accounted p a := by
  simp only [exactCover,Accounted,List.all_eq_true,List.any_eq_true,Many.distinct_iff,
    Bool.and_eq_true,Bool.or_eq_true,cost,duty,and_assoc]

def complete (c : Contract) (p : Paper) (t s : Time) : Option (Time × Account) := do
  let a ← review c p t s
  let h ← a.decision.disposition
  guard (a.decision.status==.replaced && !t.before h && exactCover p a)
  return (h,a)

def Complete (c : Contract) (p : Paper) (t s h : Time) (a : Account) :=
  Full c p ∧ Signers c t ∧ c.statement t s=.ok a ∧ c.assess t s=.ok a.decision ∧
  a.decision.disposition=some h ∧ a.decision.status=.replaced ∧
    t.before h=false ∧ Accounted p a

theorem total (c p t s h a) : complete c p t s=some (h,a) ↔ Complete c p t s h a := by
  have u : Complete c p t s h a ↔ review c p t s=some a ∧ a.decision.disposition=some h ∧
      a.decision.status=.replaced ∧ t.before h=false ∧ Accounted p a := by
    simp only [Complete,reviewed,and_assoc]
  rw [u]
  cases e : review c p t s with
  | none => simp [complete,e]
  | some b =>
    by_cases k : b=a
    · subst b
      cases d : a.decision.disposition with
      | none => simp [complete,e,d]
      | some z =>
        by_cases g : z=h <;> simp [complete,e,d,g,guard,all,and_assoc]
    cases d : b.decision.disposition <;> simp [complete,e,k,d,guard]

theorem each (c p t s h a) (yes : complete c p t s=some (h,a)) :
    ∀ k∈listed c,k∈p.lines ∧ a.decision.moves k.id=true := by
  obtain ⟨d,_,_,_,_,_,_,_,b,_⟩ := (total ..).mp yes
  intro k l
  have m := (d.2.2.2.2.2.2.2.2.2.1 k l).2
  exact ⟨m,(b k m).1⟩
end Dogma.Whole.Package
