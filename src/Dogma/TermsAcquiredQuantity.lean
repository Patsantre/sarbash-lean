import Dogma.TermsAcquiredPresent




set_option autoImplicit false
namespace Dogma.Cession.TermsAcquired.Quantity
open TermsAt Mail

def ledger (f : Case) : Option (State × State) :=
  (run f.box (beginAt f.initial) (before f.payments f.move.date)).bind fun s =>
    if f.complete && f.move.date.through f.asOf && Trace.ordered (f.journal s) &&
        (f.initial.b.conduct == .doAct) && f.title.owner f.move
    then (Mail.transfer s f.move (f.cause s) f.permitted).map (s,·)
    else none

structure Facts (f : Case) (s : State) : Prop where
  prior : History f.box (beginAt f.initial) (before f.payments f.move.date) s
  complete : f.complete = true
  reached : f.move.date.through f.asOf = true
  ordered : Trace.Admissible (f.journal s)
  act : f.initial.b.conduct = .doAct
  same : Matches s.current f.move
  positive : 0 < s.current.b.units
  ordinary : s.current.char = .ordinary
  title : f.title.Valid f.move
  permit : f.permitted = true

theorem ledger_iff (f : Case) (s z : State) :
    ledger f = some (s,z) ↔ Facts f s ∧ z = TermsAt.successor s f.move := by
  rw [ledger,Option.bind_eq_some]
  constructor
  · rintro ⟨u,prev,v⟩
    split at v
    · rename_i good
      obtain ⟨w,j,e⟩ := Option.map_eq_some.mp v
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      simp only [Bool.and_eq_true,Trace.ordered_iff,beq_iff_eq] at good
      obtain ⟨⟨⟨⟨c,d⟩,l⟩,b⟩,a⟩ := good
      obtain ⟨m,p,o,g,k,q⟩ := (shift_iff ..).mp j
      exact ⟨⟨(run_iff ..).mp prev,c,d,l,b,m,p,o,(title_iff ..).mp ⟨a,g⟩,k⟩,q⟩
    · contradiction
  · rintro ⟨h,e⟩
    obtain ⟨a,g⟩ := (title_iff _ _ s.current).mpr h.title
    refine ⟨s,(run_iff ..).mpr h.prior,?_⟩
    rw [if_pos (by simp [h.complete,h.reached,Trace.ordered_iff,h.ordered,beq_iff_eq,h.act,a]),
      (shift_iff ..).mpr ⟨h.same,h.positive,h.ordinary,g,h.permit,e⟩]
    rfl


theorem money (f : Case) (h : onMoney f.initial.b = true) :
    ledger f = TermsAcquired.ledger f := by
  have p : f.initial.b.conduct = .doAct := by
    cases e : f.initial.b.object <;> simp [onMoney,e] at h <;> exact h
  simp only [ledger,TermsAcquired.ledger,h,p,beq_self_eq_true]

theorem carried {f : Case} {s z : State} (h : ledger f = some (s,z)) :
    z.history = [f.move] ∧
    z.current = {f.initial with b := {f.initial.b with
      creditor := f.move.next, units := z.current.b.units}} ∧
    0 < z.current.b.units ∧ z.current.b.units + z.toHolder + z.toOthers = f.initial.b.units := by
  obtain ⟨g,rfl⟩ := (ledger_iff ..).mp h
  obtain ⟨e,_,k⟩ := Again.keep _ _ _ _ _ g.prior
  have sum := (Mail.balance _ _ _ _ g.prior).1
  simp only [beginAt,assigned,Nat.add_zero] at sum
  refine ⟨?_,?_,g.positive,sum⟩
  · change s.history ++ [f.move] = _
    rw [k]; rfl
  · unfold successor
    rw [e]; rfl

theorem checked {f : Case} {s z : State} (h : ledger f = some (s,z)) :
    Mail.run f.box (beginAt f.initial) (f.journal s) = some z := by
  obtain ⟨g,e⟩ := (ledger_iff ..).mp h
  have last : Mail.next f.box s (f.entry s) = some z := by
    have k := (shift_iff ..).mpr ⟨g.same,g.positive,g.ordinary,
      ((title_iff _ _ s.current).mpr g.title).2,g.permit,e⟩
    simpa [Mail.next,Case.entry,g.same.1] using k
  rw [Case.journal,Again.splitAt,(Mail.run_iff ..).mpr g.prior]
  change (Mail.next f.box s (f.entry s)).bind _ = some z
  rw [last]; rfl

open Again (events subsequent)

theorem history {f s z t} (k : ledger f=some (s,z)) (time : f.move.date.through t=true)
    (u : State) : Mail.review f.initial f.box t (events f s t)=some u ↔
      Trace.Admissible (events f s t) ∧ History f.box z (subsequent f t) u := by
  rw [Mail.checked,Again.reaches time]
  dsimp only
  rw [←Mail.run_iff,←Mail.run_iff]
  unfold events
  rw [Again.splitAt,checked k]
  rfl

end Dogma.Cession.TermsAcquired.Quantity
