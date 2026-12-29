import Dogma.EndLawLedger
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Dogma.EndConsequences.Reach
open EndScope

structure Return where
  sender : Person
  payee : Person
  amount : Nat
  deriving Repr, DecidableEq

def claim (t : Line) (z : Result) (x : Bool) : Option Return :=
  if x then some ⟨t.price.creditor,t.price.debtor,z.paid⟩ else none



def single (t : Line) (z : Result) : Option (Option Return) :=
  match z.report.ask,z.report.answers with
  | [],[x] => some (claim t z x)
  | _,_ => none

def SoleAnswer (z : Result) (x : Bool) :=
  z.report.ask=[] ∧ z.report.answers=[x]

theorem single_iff (t z u) :
    single t z=some u ↔ ∃ x, SoleAnswer z x ∧ claim t z x=u := by
  cases h : z.report.ask with
  | cons => simp [single,h,SoleAnswer]
  | nil =>
    cases g : z.report.answers with
    | nil => simp [single,h,g,SoleAnswer]
    | cons y ys => cases ys <;> simp [single,h,g,SoleAnswer]

theorem sourced {d t z} (h : applyTo d t=some z) (x : Bool) :
    x ∈ z.report.answers ↔
      ∃ w, Sole d.pact t.part w ∧ Consistent (file d t) d.law w x := by
  obtain ⟨_,_,_,_,w,g,e⟩ := (apply_iff ..).mp h
  rw [←e,agrees]
  constructor
  · exact fun v => ⟨w,g,v⟩
  · rintro ⟨w',g',v⟩
    have : w=w' := by unfold Sole at g g'; simpa [file] using g.symm.trans g'
    subst w'; exact v

def ordinary (d : Record) (t u : Line) : Option (Option Return × Option Return) := do
  let (a,b) ← pair d t u
  let x ← single t a
  let y ← single u b
  return (x,y)

def Resolved (d : Record) (t : Line) (z : Result) (a : Option Return) :=
  ReceivedFor d t z ∧ ∃ x, SoleAnswer z x ∧ claim t z x=a

theorem ordinary_iff (d t u a b) : ordinary d t u=some (a,b) ↔
    t≠u ∧ ∃ z y, Resolved d t z a ∧ Resolved d u y b := by
  unfold ordinary
  simp only [bind,Option.bind_eq_some,Option.pure_def,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨z,y⟩,h,p,r,q,s,rfl,rfl⟩
    obtain ⟨g,k,m⟩ := (pair_iff ..).mp h
    exact ⟨g,z,y,⟨k,(single_iff ..).mp r⟩,m,(single_iff ..).mp s⟩
  · rintro ⟨g,z,y,⟨k,r⟩,m,s⟩
    exact ⟨(z,y),(pair_iff ..).mpr ⟨g,k,m⟩,a,(single_iff ..).mpr r,
      b,(single_iff ..).mpr s,rfl,rfl⟩

theorem amount {d t z r} (h : Resolved d t z (some r)) :
    r.sender=t.price.creditor ∧ r.payee=t.price.debtor ∧
    r.amount=total (entries (file d t)) ∧
    0<r.amount ∧ r.amount≤t.price.units ∧
    ∀ p ∈ z.payments, total (without p.uid z.payments) + p.what.units=r.amount := by
  obtain ⟨k,x,_,eq⟩ := h
  cases x with
  | false => contradiction
  | true =>
    have e := ((valid_iff ..).mpr k.2.2.1).2
    have v := (evaluate_iff ..).mpr k.2
    change some (Return.mk _ _ _)=some r at eq
    cases eq
    exact ⟨rfl,rfl,e.symm,k.2.2.1.2.2.2.1,k.2.2.1.2.2.2.2,
      fun p m => (once_in_result _ _ _ v p m).1⟩

theorem singleHistory {d t u a b} (h : ordinary d t u=some (a,b)) :
    ∃ z y, Resolved d t z a ∧ Resolved d u y b ∧
      ∀ e ∈ z.payments, ∀ v ∈ y.payments, e.uid≠v.uid := by
  obtain ⟨g,z,y,k,m⟩ := (ordinary_iff ..).mp h
  exact ⟨z,y,k,m,noShared ((pair_iff ..).mpr ⟨g,k.1,m.1⟩)⟩

end Dogma.EndConsequences.Reach
