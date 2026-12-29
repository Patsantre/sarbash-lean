import Dogma.CessionTermsAtExercise




set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Dogma.Cession.TermsAt.PleaSource
open Mail
variable {α : Type}

structure Entry where
  debt : Option Bond
  demand : Bond
  plea : Defence.Plea

inductive Result where
  | unknownSource | otherDebt | otherDemand | unproved | outside | available
  deriving Repr, DecidableEq

def screen (f : File) (a : Report α) (e : Entry) (ok : Bool) :=
  match e.debt with
  | none => Result.unknownSource
  | some b =>
    if b != f.initial.b then .otherDebt
    else if e.demand != a.acquired.current.b then .otherDemand
    else if !e.plea.proved || !e.plea.learned.through f.asOf then .unproved
    else if ok then .available else .outside

def inspect (f : File) (book : Book α) (r : Rules) (v : Defence.Reading) (e : Entry) := do
  let a ← decideAt f book r
  let ok ← response f book r v e.plea
  some (screen f a e ok)

theorem screen_iff (f : File) (a : Report α) (e : Entry) (ok) :
    screen f a e ok=.available ↔
      e.debt=some f.initial.b ∧ e.demand=a.acquired.current.b ∧
      e.plea.proved=true ∧ e.plea.learned.through f.asOf=true ∧ ok=true := by
  cases h : e.debt with
  | none => simp [screen,h]
  | some b =>
    by_cases g : b=f.initial.b <;> by_cases u : e.demand=a.acquired.current.b <;>
      cases p : e.plea.proved <;> cases q : e.plea.learned.through f.asOf <;> cases ok <;>
      simp [screen,h,g,u,p,q]

def Applicable (f : File) (book : Book α) (r : Rules) (v : Defence.Reading) (e : Entry) :=
  ∃ a, r.law=.no ∧ r.contract=.no ∧ Text f book a ∧
    e.debt=some f.initial.b ∧ e.demand=a.acquired.current.b ∧
    ConsistentDates f.box f.move f.asOf ∧
    (∀ x ∈ f.payments, x.time.through f.asOf=true → x.time.through f.move.date=true) ∧
    Timely f v e.plea

theorem iff_available (f : File) (book : Book α) (r v e) :
    inspect f book r v e=some .available ↔ Applicable f book r v e := by
  have spec : inspect f book r v e=some .available ↔
      ∃ a,decideAt f book r=some a ∧ e.debt=some f.initial.b ∧
      e.demand=a.acquired.current.b ∧ response f book r v e.plea=some true := by
    simp [inspect,Option.bind_eq_some,screen_iff]
    constructor
    · rintro ⟨a,i,b,k,p,q,_,_,rfl⟩
      exact ⟨a,i,p,q,k⟩
    · rintro ⟨a,i,p,q,k⟩
      have h := ((response_iff i ..).mp k).2.2
      exact ⟨a,i,true,k,p,q,h.2.2.2.1,h.1,rfl⟩
  rw [spec]
  constructor
  · rintro ⟨a,i,p,q,k⟩
    obtain ⟨l,c,t⟩ := (decide_iff ..).mp i
    exact ⟨a,l,c,t,p,q,(response_iff i ..).mp k⟩
  · rintro ⟨a,l,c,t,p,q,k⟩
    have i := (decide_iff ..).mpr ⟨l,c,t⟩
    exact ⟨a,i,p,q,(response_iff i ..).mpr k⟩

theorem follows {f : File} {book : Book α} {r v e}
    (h : inspect f book r v e=some .available) :
    e.debt=some f.initial.b ∧ e.demand.source=f.initial.b.source ∧
    e.demand.deal=f.initial.b.deal ∧ e.demand.key=f.initial.b.key ∧
    e.demand.basis=f.initial.b.basis ∧ e.demand.object=f.initial.b.object ∧
    e.demand.creditor=f.move.next ∧ e.demand.debtor=f.initial.b.debtor ∧
    e.plea.against=f.initial.b.creditor ∧ 0<e.demand.units ∧
    ∃ s z,ledger f=some (s,z) ∧ z.current.b=e.demand ∧
      e.demand.units+z.toHolder+z.toOthers=f.initial.b.units := by
  obtain ⟨a,_,_,t,p,q,_,_,k⟩ := (iff_available ..).mp h
  have h₀ := (ledger_iff ..).mpr ⟨t.facts,t.shift⟩
  obtain ⟨_,paid,_,pos,who,_,debtor,_,_,old⟩ := balanceAt h₀
  obtain ⟨first,_,eq⟩ := origin t.facts
  have owner : a.acquired.first=a.prior.first := by rw [t.shift]; rfl
  have before : e.plea.against=f.initial.b.creditor :=
    k.2.2.2.2.2.2.2.1.trans (old.symm.trans (owner.trans first))
  rw [q]
  refine ⟨p,?_,?_,?_,?_,?_,who,debtor,before,pos,_,_,h₀,rfl,paid⟩
  all_goals rw [t.shift,successor,eq] <;> rfl

theorem noBorrow {f g : File} {book : Book α} {r v e}
    (h : inspect f book r v e=some .available)
    (other : g.initial.b.source ≠ f.initial.b.source) (v' : Defence.Reading) :
    inspect g book r v' e ≠ some .available := by
  intro h'
  exact other (congrArg Bond.source (Option.some.inj ((follows h').1.symm.trans (follows h).1)))

end Dogma.Cession.TermsAt.PleaSource
