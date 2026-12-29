import Dogma.NegativeAgain
set_option autoImplicit false
namespace Dogma.Injury.Restraint.Again

structure Link where
  episode : Episode
  loss : Redress.Loss
  known : Moment
  liable : Bool
  deriving DecidableEq, Repr

structure Recovery where
  episode : Episode
  loss : Redress.Loss
  known : Moment
  liable : Bool
  payments : List (Item Delivery)
  record : Link
  deriving DecidableEq, Repr

def collect (v : Rule) (x : Suit) (m : Recovery) : Option Account := do
  let e := m.episode
  let b ← award v x.terms e.lot x.filed x.heard m.loss m.liable
  if Many.distinct (x.events.map Episode.id) && decide (e ∈ x.events) && e.dutyAt==duty x.terms &&
      m.loss.atTime.through m.known && m.known.through x.heard &&
      Trace.ordered m.payments && m.payments.all (fun p => m.loss.atTime.through p.time) &&
      m.record==⟨m.episode,m.loss,m.known,m.liable⟩
    then some (balance b x.filed m.payments) else none

def answer (v r) (x : Suit) (m : Recovery) :=
  (reasons v r x,collect v x m)

theorem independent (v r w x m n) :
    (answer v r x m).1=(answer v r x n).1 ∧ (answer v r x m).2=(answer v w x m).2 :=
  ⟨rfl,rfl⟩

theorem recovery (v x m a) : collect v x m=some a ↔
    ∃ b, award v x.terms m.episode.lot x.filed x.heard m.loss m.liable=some b ∧
      Many.Distinct (x.events.map Episode.id) ∧ m.episode ∈ x.events ∧ m.episode.dutyAt=duty x.terms ∧
      m.loss.atTime.through m.known=true ∧ m.known.through x.heard=true ∧
      Trace.Admissible m.payments ∧ (∀ p ∈ m.payments, m.loss.atTime.through p.time=true) ∧
      m.record=⟨m.episode,m.loss,m.known,m.liable⟩ ∧
      ∃ n, Received b x.filed m.payments n ∧ Balances b.units n a := by
  simp [collect,bind,Option.bind_eq_some,Many.distinct_iff,List.all_eq_true,
    Trace.ordered_iff,balance_iff,and_assoc]

theorem fixed (v w x y) (m n : Recovery) (a b) (r : m.record=n.record)
    (h : collect v x m=some a) (g : collect w y n=some b) :
    m.episode=n.episode ∧ m.loss=n.loss ∧ m.known=n.known ∧ m.liable=n.liable := by
  obtain ⟨_,_,_,_,_,_,_,_,_,p,_⟩ := (recovery ..).mp h
  obtain ⟨_,_,_,_,_,_,_,_,_,q,_⟩ := (recovery ..).mp g
  have k := p.symm.trans (r.trans q)
  exact ⟨congrArg Link.episode k,congrArg Link.loss k,congrArg Link.known k,congrArg Link.liable k⟩

theorem both (v r x m e a) :
    e ∈ (answer v r x m).1 ∧ (answer v r x m).2=some a ↔
    e ∈ reasons v r x ∧ thenBreach v x m.episode=.yes ∧ collect v x m=some a := by
  constructor
  · rintro ⟨j,h⟩
    obtain ⟨b,p,_⟩ := (recovery ..).mp h
    exact ⟨j,((damages ..).mp p).2.1,h⟩
  · exact fun z => ⟨z.1,z.2.2⟩

theorem notSame (v r x m e a) (h : e ∈ (answer v r x m).1)
    (q : (answer v r x m).2=some a) (p : actual x.terms e.lot=false) :
    e.id≠m.episode.id := by
  have first := (why ..).mp h
  have second := (both ..).mp ⟨h,q⟩
  have actualH := ((sold ..).mp second.2.1).2.2.1
  obtain ⟨_,_,u,b,_⟩ := (recovery ..).mp q
  have present : e ∈ x.events := first.2.2.2.2.2.2.1
  have one (es : List Episode) (d : Many.Distinct (es.map Episode.id))
      (i : e ∈ es) (j : m.episode ∈ es) (eq : e.id=m.episode.id) : e=m.episode := by
    induction es with
    | nil => contradiction
    | cons w ws ih =>
      cases d with
      | cons z t =>
        rcases List.mem_cons.mp i with k|a <;> rcases List.mem_cons.mp j with l|b
        · exact k.trans l.symm
        · exact False.elim (z (List.mem_map.mpr ⟨_,b,eq.symm.trans (congrArg Episode.id k)⟩))
        · exact False.elim (z (List.mem_map.mpr ⟨_,a,eq.trans (congrArg Episode.id l)⟩))
        · exact ih t a b
  intro eq
  rw [one _ u present b eq,actualH] at p
  contradiction
end Dogma.Injury.Restraint.Again
