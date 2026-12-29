import Dogma.TermsAcquiredQuantity



set_option autoImplicit false
namespace Dogma.Cession.TermsAcquired.Quantity
open TermsAt Mail
variable {α : Type} [DecidableEq α]

def onRoute (f : Case) (xs : Sheet α) (info : Option (Edit α)) (v : Route) :
    Option (Result α) :=
  (ledger f).bind fun pair =>
    (resolve f xs info v).map fun op =>
      ⟨pair.1,pair.2,f.move.date,⟨pair.2.current.terms.due,roll f xs op⟩⟩

structure Text (f : Case) (xs : Sheet α) (info : Option (Edit α))
    (v : Route) (a : Result α) : Prop where
  facts : Facts f a.prior
  shift : a.acquired = successor a.prior f.move
  point : a.date = f.move.date
  due : a.terms.due = f.initial.terms.due
  rows : ∃ op, Instruction f xs info v op ∧ Written f op xs a.terms.other

theorem onRoute_iff (f : Case) (xs : Sheet α) (info : Option (Edit α))
    (v : Route) (a : Result α) :
    onRoute f xs info v = some a ↔ Text f xs info v a := by
  rw [onRoute,Option.bind_eq_some]
  constructor
  · rintro ⟨⟨s,z⟩,h,k⟩
    obtain ⟨op,w,rfl⟩ := Option.map_eq_some.mp k
    obtain ⟨g,e⟩ := (ledger_iff ..).mp h
    have due := congrArg (fun r : Right => r.terms.due) (carried h).2.1
    exact ⟨g,e,rfl,due,op,(resolve_iff ..).mp w,(roll_iff ..).mp rfl⟩
  · intro t
    obtain ⟨op,w,k⟩ := t.rows
    have h := (ledger_iff ..).mpr ⟨t.facts,t.shift⟩
    refine ⟨_,h,Option.map_eq_some.mpr ⟨op,(resolve_iff ..).mpr w,?_⟩⟩
    have due : a.acquired.current.terms.due = f.initial.terms.due := by
      rw [(carried h).2.1]
    dsimp only
    rw [due,← t.due,← t.point,(roll_iff ..).mpr k]

def choose (f : Case) (xs : Sheet α) (r : Rules) (info : Option (Edit α)) :=
  match r.options with
  | [v] => (onRoute f xs info v).map (v,·)
  | _ => none

theorem choose_iff (f : Case) (xs : Sheet α) (r : Rules) (info : Option (Edit α))
    (v : Route) (a : Result α) :
    choose f xs r info = some (v,a) ↔ Established r v ∧ Text f xs info v a := by
  rw [choose,← established_iff,← onRoute_iff]
  rcases r.options with _|⟨u,_|⟨w,ws⟩⟩ <;> simp [Option.map_eq_some]
  constructor
  · rintro ⟨h,rfl⟩
    exact ⟨rfl,h⟩
  · rintro ⟨rfl,h⟩
    exact ⟨h,rfl⟩

def snapshot (f : Case) (xs : Sheet α) (r : Rules) (info : Option (Edit α)) :=
  (choose f xs r info).map fun (v,a) =>
    (v,a.prior.current.b.creditor,a.acquired.current.b.creditor,a.acquired.current.b.debtor,
     a.date,a.acquired.current.b.units,a.terms)


theorem passage (f : Case) (xs : Sheet α) (r : Rules) (i : Option (Edit α))
    (v : Route) (l c d : Person) (t : Moment) (n : Nat) (e : Terms (Roll α)) :
    snapshot f xs r i = some (v,l,c,d,t,n,e) ↔
    Established r v ∧ l=f.move.old ∧ c=f.move.next ∧ d=f.initial.b.debtor ∧ t=f.move.date ∧
    (∃ s, Facts f s ∧ 0<n ∧ n + s.toHolder + s.toOthers = f.initial.b.units) ∧
    e.due=f.initial.terms.due ∧ ∃ op, Instruction f xs i v op ∧ Written f op xs e.other := by
  erw [snapshot,Option.map_eq_some]
  constructor
  · rintro ⟨⟨w,a⟩,q,h⟩
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := h
    obtain ⟨k,g⟩ := (choose_iff ..).mp q
    obtain ⟨_,u,p,b⟩ := carried ((ledger_iff ..).mpr ⟨g.facts,g.shift⟩)
    refine ⟨k,g.facts.same.2.2.2.1,by rw [u],by rw [u],g.point,⟨_,g.facts,p,?_⟩,g.due,g.rows⟩
    rw [g.shift] at b ⊢
    exact b
  · rintro ⟨k,rfl,rfl,rfl,rfl,⟨s,g,_,h⟩,u,w⟩
    obtain ⟨_,post,_,m⟩ := carried ((ledger_iff f s (successor s f.move)).mpr ⟨g,rfl⟩)
    have eq : (successor s f.move).current.b.units = n :=
      Nat.add_right_cancel (Nat.add_right_cancel (m.trans h.symm))
    refine ⟨(v,⟨s,successor s f.move,f.move.date,e⟩),
      (choose_iff ..).mpr ⟨k,g,rfl,rfl,u,w⟩,?_⟩
    simp only [Prod.mk.injEq,g.same.2.2.2.1,eq,true_and,and_true]
    rw [post]
    exact ⟨rfl,rfl⟩

theorem moneyChoice (f : Case) (xs : Sheet α) (r : Rules) (i : Option (Edit α))
    (h : onMoney f.initial.b = true) :
    choose f xs r i = TermsAcquired.choose f xs r i := by
  simp only [choose,TermsAcquired.choose,onRoute,TermsAcquired.onRoute,money f h]
  rcases r.options with _|⟨v,_|⟨w,ws⟩⟩ <;> rfl

theorem moneyView (f : Case) (xs : Sheet α) (r : Rules) (i : Option (Edit α))
    (h : onMoney f.initial.b = true) :
    snapshot f xs r i = TermsAcquired.snapshot f xs r i := by
  simp only [snapshot,TermsAcquired.snapshot,moneyChoice f xs r i h]

end Dogma.Cession.TermsAcquired.Quantity
