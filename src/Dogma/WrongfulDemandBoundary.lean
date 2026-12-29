import Dogma.WrongfulDemandLoss

set_option autoImplicit false
namespace Dogma.Cession.WrongfulDemand
open Mail


theorem sameMovement {f g t x y a b} (p : evaluate f t x = some a)
    (q : evaluate g t y = some b) (flow : f.ledger = g.ledger)
    (date : f.request.time = g.request.time) :
    a.thenState = b.thenState ∧ a.nowState = b.nowState := by
  have u := (snapshots_iff ..).mpr ((evaluate_iff ..).mp p).1
  have v := (snapshots_iff ..).mpr ((evaluate_iff ..).mp q).1
  rw [flow,date] at u
  exact Prod.mk.inj (Option.some.inj (u.symm.trans v))



theorem outside {f t x a} (h : evaluate f t x = some a)
    (no : ¬ ∃ n, Wrong f t a.thenState n) :
    a.repeated = none ∧ a.damages = none := by
  obtain ⟨_,r,d⟩ := (evaluate_iff ..).mp h
  constructor
  · cases e : a.repeated with
    | none => rfl
    | some n => exact False.elim (no ⟨n,(r n).mp e⟩)
  · cases e : a.damages with
    | none => rfl
    | some b => exact False.elim (no ((d b).mp e).1)

theorem otherParty {f t x a} (h : evaluate f t x = some a)
    (different : f.request.what.byWhom ≠ f.move.next ∨
      f.request.what.against ≠ f.move.debtor) :
    a.repeated = none ∧ a.damages = none := by
  apply outside h
  rintro ⟨n,w⟩
  obtain ⟨byWhom,against,_⟩ := boundary w ((evaluate_iff ..).mp h).1.1
  exact different.elim (· byWhom) (· against)

theorem withinBalance {f t x a} (h : evaluate f t x = some a)
    (le : f.request.what.quantity ≤ a.thenState.current.b.units) :
    a.repeated = none ∧ a.damages = none := by
  apply outside h
  rintro ⟨n,w⟩
  obtain ⟨_,_,_,_,lt,_⟩ := boundary w ((evaluate_iff ..).mp h).1.1
  exact Nat.not_lt.mpr le lt



theorem noAward_iff {f t cost a n} (h : evaluate f t cost = some a)
    (w : a.repeated = some n) :
    a.damages = none ↔ ∀ x, cost = some x → ∀ b, ¬ Caused f t a.thenState x b := by
  obtain ⟨_,part,sum⟩ := (evaluate_iff ..).mp h
  constructor
  · intro no x e b c
    have yes := (sum b).mpr ⟨⟨n,(part n).mp w⟩,x,e,c⟩
    cases no.symm.trans yes
  · intro no
    cases eq : a.damages with
    | none => rfl
    | some b =>
      obtain ⟨_,x,e,c⟩ := (sum b).mp eq
      exact False.elim (no x e b c)

theorem noIncrement {f t x a} (h : evaluate f t (some x) = some a)
    (same : x.gross.units ≤ x.without ∨ x.gross.linked = false ∨ x.replyTo ≠ f.request) :
    a.damages = none := by
  cases e : a.damages with
  | none => rfl
  | some b =>
    obtain ⟨_,_,_,m,_,_,reply,_,_,link,_,_,_,_,_,_,_,_,pos,num⟩ := parties h e
    cases m
    rcases same with le | unlinked | other
    · omega
    · cases unlinked.symm.trans link
    · exact False.elim (other reply)




theorem fixedComparison {f g t u x a d b e}
    (first : evaluate f t (some x) = some a) (later : evaluate g u (some x) = some d)
    (award : a.damages = some b) (second : d.damages = some e) :
    a.thenState.current.b.units = d.thenState.current.b.units ∧
    a.repeated = d.repeated ∧ b.units = e.units := by
  obtain ⟨_,_,_,left,n,hn,eqn,_⟩ := comparison first award
  obtain ⟨_,_,_,right,m,hm,eqm,_⟩ := comparison later second
  obtain ⟨_,_,_,hx,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,amount⟩ := parties first award
  obtain ⟨_,_,_,hy,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,size⟩ := parties later second
  cases hx
  cases hy
  have same : n = m := by omega
  exact ⟨by omega,by rw [hn,hm,same],by omega⟩

private theorem transferDates {b s xs z t} (hist : History b s xs z)
    (earlier : ∀ m ∈ s.history, m.date.through t = true)
    (all : ∀ a ∈ xs, a.time.through t = true) :
    ∀ m ∈ z.history, m.date.through t = true := by
  induction hist with
  | empty => exact earlier
  | add s v z x xs ok _ ih =>
    apply ih _ (fun a i => all a (List.mem_cons_of_mem _ i))
    have now := all x (List.mem_cons_self ..)
    unfold Mail.next at ok
    split at ok
    · contradiction
    cases e : x.what with
    | pass m reason flag =>
      simp only [e] at ok
      split at ok
      · next dates =>
        obtain ⟨_,_,_,rfl⟩ := (step_iff ..).mp ok
        intro j hj
        rcases Joint.append.mp hj with old | last
        · exact earlier j old
        · have jm : j = m := by simpa using last
          rw [jm,dates.1]
          exact now
      · contradiction
    | pay d =>
      simp only [e] at ok
      split at ok
      · contradiction
      · cases ok
        exact earlier




def plea (f : File) (a : Answer) : Defence.Plea :=
  ⟨f.key,f.request.what.against,f.request.what.byWhom,f.request.time,
    f.request.time,f.request.time,a.repeated.isSome⟩

theorem personal {f t cost a n} (run : evaluate f t cost = some a)
    (w : a.repeated = some n) :
    Defence.lodged .informed f.ledger.initial f.ledger.box f.ledger.trail
      (plea f a) f.move.next f.request.time t = some true := by
  obtain ⟨hist,part,_⟩ := (evaluate_iff ..).mp run
  have wrong := (part n).mp w
  obtain ⟨byWhom,_,_⟩ := boundary wrong hist.1
  obtain ⟨_,⟨last,letter,cr,_,_⟩,⟨key,_,_,_,db,_⟩,_⟩ := wrong
  have all := transferDates (t := f.request.time) hist.1.2 (by simp [beginAt])
    (fun _ i => (List.mem_filter.mp i).2)
  have same : f.request.time.through f.request.time = true := by simp [Moment.through_iff]
  apply (Defence.lodged_iff ..).mpr
  refine ⟨a.thenState,(read_iff ..).mpr hist.1,hist.2.2.1,same,?_⟩
  apply (Defence.inOffice_iff ..).mpr
  refine ⟨⟨key,db.symm,cr.symm,by simp [plea,w],same,same,same,all⟩,
    byWhom,f.move,last,rfl,?_,Or.inr ?_⟩
  · obtain ⟨l,_,⟨_,_,_,_,_,_,sent⟩,d,_,got,early⟩ := letter
    change f.move.date.through f.request.time = true
    simp only [Moment.through_iff,Moment.before_iff] at sent got early ⊢
    omega
  · exact (notified ..).mp (Fiction.noticed ((Fiction.prior_iff ..).mpr letter))



theorem noMora (g : OwnDelivery.File) (s : State)
    (neither : (∀ e, g.event.response ≠ .refusal e true) ∧
      (∀ k, g.event.response ≠ .omission k true)) :
    ¬ DefaultTime.Mora (OwnDelivery.scene g s) ∧
    Redress.Cooperate.ordinary true (OwnDelivery.scene g s) = false := by
  have no : ¬ DefaultTime.Mora (OwnDelivery.scene g s) := by
    rintro ⟨_,_,x,i,_,_,bad⟩
    have eq : x = g.event := by simpa [OwnDelivery.scene] using i
    subst x
    rcases bad with ⟨offer,h,_⟩ | ⟨source,h⟩
    · exact neither.1 offer h
    · exact neither.2 source h
  exact ⟨no,Bool.eq_false_iff.mpr (fun yes => no (Redress.Cooperate.ready _ _ yes))⟩



theorem oldLimit (g : OwnDelivery.File) (t raw v)
    (neither : (∀ e, g.event.response ≠ .refusal e true) ∧
      (∀ k, g.event.response ≠ .omission k true)) :
    OwnDelivery.Tender.Later.together g t raw v = none := by
  cases e : OwnDelivery.Tender.Later.together g t raw v with
  | none => rfl
  | some p =>
    obtain ⟨a,z⟩ := p
    obtain ⟨⟨s,facts,_⟩,_⟩ := (OwnDelivery.Tender.Later.exactResult ..).mp e
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,vi,_⟩ := facts
    rcases vi.2 with ⟨offer,h,_⟩ | ⟨source,h⟩
    · exact False.elim (neither.1 offer h)
    · exact False.elim (neither.2 source h)


theorem sameDebt {f t cost a} (h : evaluate f t cost = some a)
    (g : OwnDelivery.File) (ledger : f.ledger = movement g)
    (date : f.request.time = g.act.whenDue) :
    OwnDelivery.principal g = some a.thenState.current.b ∧
    review g.initial g.box t g.trail = some a.nowState := by
  obtain ⟨r,p,_⟩ := ((evaluate_iff ..).mp h).1
  rw [ledger,date] at r
  rw [ledger] at p
  have k : OwnDelivery.snapshot g = some a.thenState := (read_iff ..).mpr r
  exact ⟨by rw [OwnDelivery.principal,k]; rfl,(read_iff ..).mpr p⟩

end Dogma.Cession.WrongfulDemand
