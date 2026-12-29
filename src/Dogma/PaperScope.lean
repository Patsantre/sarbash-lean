import Dogma.PartRefusal

set_option autoImplicit false
namespace Dogma.Redress.Cooperate.Portion

structure Request where
  ask : Option Receipt.Address
  paper : Option Receipt.DebtPaper
  available : Bool
  denial : Option Receipt.Denial
  reply : Option Receipt.Reply
  deriving Repr, DecidableEq

def checked (a : Tender) (q : Request) :=
  documents a q.ask q.paper q.available q.denial q.reply

def blocked (a : Tender) (q : Request) (m : Receipt.Mode) (v : Receipt.Cause) (t : Moment) :=
  document (checked a q) m v a.prevented t

theorem direct (a q m v t z) :
    blocked a q m v t=some z ↔
    Receipt.Denied (checked a q) m ∧ (v=.special ∨ a.ready=true ∨ a.offer.received=true) ∧
    a.offer.received=false ∧ a.cut.earlier t=true ∧ persists (checked a q) t=true ∧
    Delay.Span.mk a.debt (rangeOf a) a.cut t a.prevented (Receipt.hold (checked a q) m).isSome=z :=
  paper ..

theorem offered (a q m v t z) (ok : blocked a q m v t=some z) :
    presented a=true ∧ z.debt=a.debt ∧ z.part=rangeOf a := by
  obtain ⟨⟨⟨_,_,_,seen⟩,portion,⟨ord,prior,_,where_⟩,_⟩,_,declined,_,_,rfl⟩ :=
    (direct ..).mp ok
  have x : Instalments.Due a.policy (rest a) a.offer.act := by
    simpa only [Receipt.Supported,checked,documents,Receipt.Facts.policy,declined,
      Bool.false_eq_true,if_false] using portion
  change a.offer.received=true ∨ a.correctTime=true ∧
      Standard.Allowed .alternative a.place a.offer.place at where_
  obtain ⟨clock,place⟩ := where_.resolve_left (by simp [declined])
  have clear' : clear a=true := (clear_iff ..).mpr ⟨ord,prior,x⟩
  have time : a.offer.act.time.through a.cut=true := seen
  exact ⟨by simp [presented,clear',time,clock,(Standard.correct_iff ..).mpr place],rfl,rfl⟩

theorem held (a q m v t z) (ok : blocked a q m v t=some z) (r : a.ready=true) :
    z.justifiedHold=true ∧
    hold a q.ask q.paper q.available q.denial q.reply m=some a.offer.act.what.units := by
  have g := (offered _ _ _ _ _ _ ok).1
  obtain ⟨d,_,w,_,_,rfl⟩ := (direct ..).mp ok
  have yes : Receipt.hold (checked a q) m=some a.offer.act.what.units :=
    (Receipt.hold_iff ..).mpr ⟨d,r,w,rfl⟩
  exact ⟨by simp [yes],by rw [hold,if_pos g]; exact yes⟩

theorem located (a q m v t z) (ok : blocked a q m v t=some z) (i : Nat) :
    Delay.affects a.debt i z=true ↔ paidFirst a ≤ i ∧ i < paidFirst a + a.offer.act.what.units :=
  covered _ _ _ _ _ _ ok i

theorem sameRange (a q m v t z w) (paperOk : blocked a q m v t=some z)
    (cashOk : certify a t=some w) (i : Nat) :
    Delay.affects a.debt i z=Delay.affects a.debt i w := by
  have e := (located _ _ _ _ _ _ paperOk i).trans (exactPart _ _ _ cashOk i).symm
  cases x : Delay.affects a.debt i z <;> cases y : Delay.affects a.debt i w <;> simp_all

theorem protectedPart (a q m v t z) (ok : blocked a q m v t=some z) (r : a.ready=true)
    (c : Delay.Calendar) (i : Nat) (u : Moment)
    (b : c.debt=a.debt) (p : z ∈ c.barriers) (o : Delay.ongoing z u=true)
    (inRange : paidFirst a ≤ i ∧ i < paidFirst a + a.offer.act.what.units) :
    Delay.lateDebt c i u=false ∧ (Delay.openAt c i u=true → Delay.creditor c i u=true) := by
  have g := (located _ _ _ _ _ _ ok i).mpr inRange
  have acts : Delay.affects c.debt i z=true := b.symm ▸ g
  have pause : Delay.paused c i u=true :=
    (List.any_eq_true ..).mpr ⟨z,p,by simp [acts,o,Delay.excuse,(held _ _ _ _ _ _ ok r).1]⟩
  exact ⟨by simp [Delay.lateDebt,Delay.late,pause],fun h =>
    (Bool.and_eq_true ..).mpr ⟨h,(List.any_eq_true ..).mpr ⟨z,p,by simp [acts,o]⟩⟩⟩

def restrictTo (stop : Moment) : Option Moment → Moment
  | some x => if x.earlier stop then x else stop
  | none => stop

theorem upTo (d stop : Moment) (x : Option Moment) :
    d.through (restrictTo stop x)=true ↔ d.through stop=true ∧ x.all (d.through ·)=true := by
  cases x with
  | none => simp [restrictTo,Option.all]
  | some e =>
    simp only [restrictTo,Option.all]
    split <;> simp_all only [Moment.before_iff,Moment.through_iff] <;> omega

def finishAt (f : Receipt.Facts) (stop : Moment) :=
  let z := restrictTo stop f.trail.cured
  restrictTo z (f.reply.bind fun r => if corrected f r then some r.address.whenAt else none)

theorem maximal (f stop d) :
    d.through (finishAt f stop)=true ↔ d.through stop=true ∧ persists f d=true := by
  simp only [finishAt,upTo,persists,Bool.and_eq_true,and_assoc]
  cases f.reply with
  | none => simp [Option.all]
  | some r => cases yes : corrected f r <;> simp [Option.all,yes]

theorem untilEnd (f stop) : persists f (finishAt f stop)=true :=
  ((maximal f stop (finishAt f stop)).mp (by simp [Moment.through])).2



def spanTo (a : Tender) (q : Request) (m : Receipt.Mode) (v : Receipt.Cause) (stop : Moment) :=
  blocked a q m v (finishAt (checked a q) stop)

theorem bounded (a q m v stop z) :
    spanTo a q m v stop=some z ↔
      Receipt.Denied (checked a q) m ∧ (v=.special ∨ a.ready=true ∨ a.offer.received=true) ∧
      a.offer.received=false ∧ a.cut.earlier (finishAt (checked a q) stop)=true ∧
      Delay.Span.mk a.debt (rangeOf a) a.cut (finishAt (checked a q) stop)
        a.prevented (Receipt.hold (checked a q) m).isSome=z := by
  simp only [spanTo,direct,untilEnd,true_and]

theorem wholeSpan (a q m v stop) (k : persists (checked a q) stop=true) :
    spanTo a q m v stop = blocked a q m v stop := by
  have p := (maximal (checked a q) stop stop).mpr ⟨by simp [Moment.through],k⟩
  have u := ((maximal (checked a q) stop (finishAt (checked a q) stop)).mp
    (by simp [Moment.through])).1
  have e : finishAt (checked a q) stop=stop := by
    rw [Moment.through_iff] at p u
    cases x : finishAt (checked a q) stop
    cases stop
    rw [x] at p u
    simp only [Moment.mk.injEq] at *
    omega
  simp [spanTo,e]

end Dogma.Redress.Cooperate.Portion
