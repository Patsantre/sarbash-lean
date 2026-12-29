import Dogma.DefencePersonalTime
set_option autoImplicit false
namespace Dogma.Plural.Defence.PersonalTime
open Passive (Step)
structure FileAt where
  suit : Suit
  old : Moment
  mark : Option Mark
  steps : List Step
  uses : List Filing
  cut : Moment
  complete : Option Moment
  deriving Repr, DecidableEq

def keys (f : FileAt) :=
  [f.suit.uid]++f.mark.toList.map Item.uid++f.steps.map Item.uid++f.uses.map Item.uid

def docket (f : FileAt) :=
  let s := f.suit
  let b := s.what.debt
  s.deal==b.file.deal && s.time.through f.cut && f.complete==some f.cut &&
    s.what.requested>0 && !b.why.indivisible && b.file.group.holders.member s.what.holder &&
    Passive.Collection.admissible b s.time f.steps && Many.distinct (keys f) &&
    f.steps.all (fun a => a.time != s.time) &&
    f.uses.all (fun a => a.time != s.time)

theorem completeCase (f) : docket f=true ↔
    f.suit.deal=f.suit.what.debt.file.deal ∧ f.suit.time.through f.cut=true ∧
    f.complete=some f.cut ∧ 0<f.suit.what.requested ∧ f.suit.what.debt.why.indivisible=false ∧
    f.suit.what.holder∈f.suit.what.debt.file.group.holders.ids ∧
    Passive.Collection.Valid f.suit.what.debt f.suit.time f.steps ∧
    Many.Distinct (keys f) ∧ (∀ a∈f.steps,a.time≠f.suit.time) ∧
      (∀ a∈f.uses,a.time≠f.suit.time) := by
  simp [docket,Parties.member_iff,Passive.Collection.admitted,Many.distinct_iff,List.all_eq_true,and_assoc]

def examine (f : FileAt) (p : Person) := do
  let s := f.suit
  let b := s.what.debt
  guard (docket f && b.file.group.payers.member p)
  let d ← boundary s f.old p f.mark
  let r ← Passive.Collection.ask b s.time f.steps s.what.holder [p] s.what.requested
  return calculate s p d f.cut f.uses r

theorem answer (f p z) :
    examine f p=some z ↔ docket f=true ∧ p∈f.suit.what.debt.file.group.payers.ids ∧
      ∃ d r, boundary f.suit f.old p f.mark=some d ∧
        Passive.Collection.ask f.suit.what.debt f.suit.time f.steps f.suit.what.holder [p]
          f.suit.what.requested=some r ∧ calculate f.suit p d f.cut f.uses r=z := by
  cases h : docket f <;> cases k : f.suit.what.debt.file.group.payers.member p <;>
    simp [examine,guard,h,k,←Parties.member_iff,Option.bind_eq_some]

theorem particular {f p z} (h : examine f p=some z) :
    z.resisted=true ↔ z.limit.through f.suit.time=true ∧
      ∃ e∈f.uses,e.deal=f.suit.deal ∧ e.what.suit=f.suit ∧
        e.what.actor=p ∧ e.what.forPerson=p ∧
        f.suit.time.earlier e.time=true ∧ e.time.through f.cut=true := by
  obtain ⟨ok,m,d,r,_,_,rfl⟩ := (answer ..).mp h
  obtain ⟨_,_,_,_,_,k,v,_⟩ := (completeCase ..).mp ok
  exact bar _ _ _ _ _ _ v.1 ((endpoints ..).mpr ⟨m,k⟩)

theorem ownTime {f p z} (h : examine f p=some z) (y : z.limit≠f.old) :
    ∃ m, f.mark=some m ∧ m.what.byWhom=p ∧ m.time.earlier f.old=true ∧
      m.time.earlier f.suit.time=true ∧ z.limit=m.what.extended := by
  obtain ⟨_,_,d,r,u,_,rfl⟩ := (answer ..).mp h
  change d≠f.old at y
  cases k : f.mark with
  | none => simp [boundary,k,Ne.symm y] at u
  | some m =>
    rw [k] at u
    obtain ⟨a,b,c,_,_,w⟩ := (changed _ _ _ _ _ y).mp u
    simp [about] at a
    exact ⟨m,rfl,a.2,c,b,w.symm⟩

theorem notBoth {f p q z w}
    (h : examine f p=some z) (k : examine f q=some w) (i : p≠q) :
    z.limit=f.old ∨ w.limit=f.old := by
  by_cases a : z.limit=f.old
  · exact .inl a
  by_cases b : w.limit=f.old
  · exact .inr b
  obtain ⟨m,l,g,_⟩ := ownTime h a
  obtain ⟨u,s,t,_⟩ := ownTime k b
  have r := Option.some.inj (l.symm.trans s)
  subst u
  exact (i (g.symm.trans t)).elim
end Dogma.Plural.Defence.PersonalTime
