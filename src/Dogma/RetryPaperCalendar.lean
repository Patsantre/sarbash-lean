import Dogma.RetryPaper
import Dogma.ForfeitLedger



set_option autoImplicit false

namespace Dogma.RetryPaper
open Redress Redress.Cooperate

def interval (f : File) (e : Pair) :=
  if registered f e && names f e then
    document (facts f e (start e)) f.mode .general false (finish f e)
  else none

def calendar (f : File) : Delay.Calendar :=
  ⟨f.debt,f.due,[(⟨0,f.paid.what.units⟩,f.paid.time)],(pairs f).filterMap (interval f)⟩

def band (f : File) (e : Pair) : Delay.Part :=
  ⟨f.paid.what.units,f.paid.what.units+e.1.act.what.units⟩

def span (f : File) (e : Pair) : Delay.Span :=
  ⟨f.debt,band f e,start e,finish f e,false,true⟩

theorem prior_eq {f e} (h : Ground f e) :
    Receipt.prior (facts f e (start e))=f.paid.what.units := by
  have pay : f.debt.direct f.paid=true := (direct_iff ..).mpr h.1.1.2.2.1.1
  have ord : Trace.Admissible [f.paid,e.1.act] := h.2.2.1.2.2.1.1
  have earlier : f.paid.time.earlier e.1.act.time=true := by
    cases ord with
    | cons _ _ _ sep => exact (Moment.before_iff ..).mpr (sep _ (.head _)).2
  change volume f.debt e.1.act.time [f.paid]=_
  simp [volume,pay,Moment.through,earlier]

theorem persists_end (f e) :
    persists (facts f e (start e)) (finish f e)=true := by
  have k := (Portion.upTo (finish f e) (untilPaper f e) f.lost).mp
    (show (finish f e).through (finish f e)=true by simp [Moment.through])
  change ((finish f e).through (untilPaper f e) && true)=true
  simp [k.1]

theorem interval_iff (f e z) :
    interval f e=some z ↔ Ground f e ∧ (start e).earlier (finish f e)=true ∧ span f e=z := by
  rw [interval,Defects.if_result,paper,persists_end, Bool.and_eq_true,registered_iff,names_iff]
  let a := facts f e (start e)
  have q : Receipt.Denied a f.mode ∧ a.ready=true ↔
      Receipt.Denied (bare f e) f.mode ∧ f.ready=true ∧ (start e).earlier (finish f e)=true := by
    change Receipt.Denied (facts f e (start e)) f.mode ∧ able f (start e)=true ↔ _
    rw [denied_iff,able_iff,finish,earlier_min]
    simp [Moment.through,and_assoc,and_left_comm,and_comm]
  have shape (h : Ground f e) (d : Receipt.Denied a f.mode) (r : a.ready=true) :
      Delay.Span.mk a.trail.debt (originalPart a) a.scene.cut (finish f e) false
        (Receipt.hold a f.mode).isSome=span f e := by
    have ok : Receipt.hold a f.mode=some e.1.act.what.units :=
      (Receipt.hold_iff ..).mpr ⟨d,r,rfl,rfl⟩
    have i : Receipt.prior a=f.paid.what.units := prior_eq h
    rw [ok,originalPart,i]
    rfl
  constructor
  · rintro ⟨⟨v,j⟩,d,h,_,_,_,rfl⟩
    have r : a.ready=true := by
      rcases h with h|h|h
      · contradiction
      · exact h
      · cases h
    obtain ⟨b,yes,x⟩ := q.mp ⟨d,r⟩
    exact ⟨⟨v,j,b,yes⟩,x,(shape ⟨v,j,b,yes⟩ d r).symm⟩
  rintro ⟨h,x,rfl⟩
  obtain ⟨d,r⟩ := q.mpr ⟨h.2.2.1,h.2.2.2,x⟩
  exact ⟨⟨h.1,h.2.1⟩,d,.inr (.inl r),rfl,x,rfl,shape h d r⟩


theorem live_iff (f e u) :
    (∃ z, interval f e=some z ∧ Delay.ongoing z u=true) ↔ Active f e u := by
  simp only [interval_iff,Active,← finish_iff]
  constructor
  · rintro ⟨_,⟨h,_,rfl⟩,on⟩
    exact ⟨h,(Bool.and_eq_true ..).mp on⟩
  rintro ⟨h,l,r⟩
  have range : (start e).earlier (finish f e)=true := by
    rw [Moment.through_iff] at l
    rw [Moment.before_iff] at r ⊢
    omega
  exact ⟨_,⟨h,range,rfl⟩,(Bool.and_eq_true ..).mpr ⟨l,r⟩⟩

theorem receipt_iff (f e u n) : held f e u=some n ↔
    (∃ z, interval f e=some z ∧ Delay.ongoing z u=true) ∧ e.1.act.what.units=n := by
  rw [held_iff,live_iff]

theorem document_ok {f e z} (ok : interval f e=some z) :
    document (facts f e (start e)) f.mode .general false (finish f e)=some z :=
  ((Defects.if_result ..).mp ok).2

def Within (f : File) (e : Pair) (i : Nat) :=
  f.paid.what.units ≤ i ∧ i < f.paid.what.units + e.1.act.what.units

theorem units_iff {f e z} (ok : interval f e=some z) (i : Nat) :
    Delay.affects f.debt i z=true ↔ Within f e i := by
  have a := covered _ _ _ _ _ _ (document_ok ok) i
  rw [prior_eq ((interval_iff ..).mp ok).1] at a
  exact a

def Shield (f : File) (i : Nat) (u : Moment) :=
  ∃ e, (e.1 ∈ f.offers ∧ e.2 ∈ f.notices) ∧ Active f e u ∧ Within f e i

theorem barriers (f z) :
    z ∈ (calendar f).barriers ↔ ∃ e ∈ pairs f, interval f e=some z :=
  Forfeit.mapped ..

theorem paused_iff (f i u) :
    Delay.paused (calendar f) i u=true ↔ Shield f i u := by
  rw [Delay.paused,List.any_eq_true]
  constructor
  · rintro ⟨z,m,k⟩
    obtain ⟨e,p,g⟩ := (barriers ..).mp m
    obtain ⟨⟨a,o⟩,_⟩ := (by simpa only [Bool.and_eq_true] using k :
      (Delay.affects f.debt i z=true ∧ Delay.ongoing z u=true) ∧ Delay.excuse z=true)
    exact ⟨e,(pairs_iff ..).mp p,(live_iff ..).mp ⟨z,g,o⟩,(units_iff g i).mp a⟩
  rintro ⟨e,m,live,y⟩
  obtain ⟨z,g,o⟩ := (live_iff ..).mpr live
  have ex : Delay.excuse z=true := by
    rw [← ((interval_iff ..).mp g).2.2]
    rfl
  exact ⟨z,(barriers ..).mpr ⟨e,(pairs_iff ..).mpr m,g⟩,
    (Bool.and_eq_true ..).mpr ⟨(Bool.and_eq_true ..).mpr ⟨(units_iff g i).mpr y,o⟩,ex⟩⟩

theorem open_paid (f i u) : Delay.openAt (calendar f) i u=true ↔
    i<f.debt.units ∧ (f.paid.what.units ≤ i ∨ u.earlier f.paid.time=true) := by
  simp [Delay.openAt,calendar,Delay.Part.covers]

theorem creditor_iff (f i u) :
    Delay.creditor (calendar f) i u=true ↔ Shield f i u := by
  rw [Delay.creditor,Bool.and_eq_true,List.any_eq_true]
  constructor
  · rintro ⟨_,z,m,k⟩
    obtain ⟨e,p,g⟩ := (barriers ..).mp m
    obtain ⟨a,o⟩ := (Bool.and_eq_true ..).mp k
    exact ⟨e,(pairs_iff ..).mp p,(live_iff ..).mp ⟨z,g,o⟩,(units_iff g i).mp a⟩
  rintro ⟨e,m,live,y⟩
  obtain ⟨z,g,o⟩ := (live_iff ..).mpr live
  have bound := (paperFits _ _ _ _ _ _ (document_ok g)).2.2
  change z.part.fits f.debt.units=true at bound
  rw [← ((interval_iff ..).mp g).2.2] at bound
  simp only [span,band,Delay.Part.fits,decide_eq_true_eq] at bound
  have hi := Nat.lt_of_lt_of_le y.2 bound.2
  exact ⟨(open_paid ..).mpr ⟨hi,.inl y.1⟩,z,(barriers ..).mpr ⟨e,(pairs_iff ..).mpr m,g⟩,
    (Bool.and_eq_true ..).mpr ⟨(units_iff g i).mpr y,o⟩⟩

theorem late_iff (f i u) : Delay.lateDebt (calendar f) i u=true ↔
    (i<f.debt.units ∧ (f.paid.what.units ≤ i ∨ u.earlier f.paid.time=true)) ∧
      f.due.earlier u=true ∧ ¬ Shield f i u := by
  simp only [Delay.lateDebt,Delay.late,beq_self_eq_true,Bool.true_and,Bool.and_eq_true,
    open_paid,Bool.not_eq_true',← Bool.not_eq_true (b:=Delay.paused (calendar f) i u),
    paused_iff,and_assoc]
  rfl

theorem no_penalty_iff (f i u) (cash : Foreign.cashBond f.debt=true)
    (owed : Delay.openAt (calendar f) i u=true) (over : f.due.earlier u=true) :
    ForcedUse.sanction (calendar f) i u true=false ↔ Shield f i u := by
  have c : Foreign.cashBond (calendar f).debt=true := cash
  have d : (calendar f).due.earlier u=true := over
  simp [ForcedUse.sanction,c,Delay.lateDebt,Delay.late,owed,d,paused_iff]

theorem protection {f i u} (k : Shield f i u) :
    Delay.creditor (calendar f) i u=true ∧ Delay.lateDebt (calendar f) i u=false ∧
    ∀ ground, ForcedUse.sanction (calendar f) i u ground=false := by
  have p := (paused_iff ..).mpr k
  exact ⟨(creditor_iff ..).mpr k,by simp [Delay.lateDebt,Delay.late,p],
    fun g => ForcedUse.hold _ _ _ g p⟩



def Whole (f : File) (u : Moment) :=
  ∀ i, f.paid.what.units ≤ i → i < f.debt.units → Shield f i u

theorem daily_iff (f : File) (u : Moment) (a : Fault.File)
    (paid : f.paid.time.through u=true) (over : f.due.earlier u=true) :
    (Forfeit.daily (calendar f) a u).late=false ↔ Whole f u := by
  rw [← Bool.not_eq_true,Forfeit.actual]
  have nt : ¬ u.earlier f.paid.time=true := by
    rw [Moment.through_iff] at paid
    rw [Moment.before_iff]
    omega
  constructor
  · intro none i lo hi
    rw [← paused_iff]
    cases h : Delay.paused (calendar f) i u with
    | true => rfl
    | false => exact False.elim (none ⟨i,(late_iff ..).mpr
        ⟨⟨hi,.inl lo⟩,over,fun g => Bool.noConfusion (h.symm.trans ((paused_iff ..).mpr g))⟩⟩)
  rintro all ⟨i,k⟩
  obtain ⟨⟨hi,l⟩,_,no⟩ := (late_iff ..).mp k
  exact no (all i (l.resolve_right nt) hi)

theorem no_day {f u} (all : Whole f u) (paid : f.paid.time.through u=true)
    (a : Fault.File) (v w) (title : Forfeit.Title) (t : Moment) :
    (Forfeit.daily (calendar f) a u).base=0 ∧
      Forfeit.status v w title (Forfeit.daily (calendar f) a u) t=.no := by
  have empty : Forfeit.units (calendar f) u=[] := by
    cases h : Forfeit.units (calendar f) u with
    | nil => rfl
    | cons i is =>
      have late := (Forfeit.units_iff (calendar f) u i).mp (by rw [h]; exact .head _)
      obtain ⟨⟨hi,l⟩,_,no⟩ := (late_iff ..).mp late
      have lo := l.resolve_right (by
        rw [Moment.through_iff] at paid
        rw [Moment.before_iff]
        omega)
      exact False.elim (no (all i lo hi))
  have skip : Forfeit.applies title (Forfeit.daily (calendar f) a u) t=false := by
    cases h : title.cause <;> simp [Forfeit.applies,Forfeit.daily,empty,Forfeit.matchesBreach,h]
  exact ⟨by simp [Forfeit.daily,empty],by simp [Forfeit.status,skip]⟩

def ledger (f : File) (title : Forfeit.Title) (v : Fault.View) (w : Fault.Strength) (a : Nat → Fault.File)
    (stamp : Nat → Moment) (d : Nat) : Forfeit.History :=
  ⟨title,d,f.cut,v,w,fun j => Forfeit.daily (calendar f) (a j) (stamp j)⟩



theorem bill_iff (f : File) (title v w a) (stamp : Nat → Moment) (d days choice n)
    (seen : ∀ j, d≤j → j<d+days → (stamp j).day=j ∧ (stamp j).through f.cut=true ∧
      f.paid.time.through (stamp j)=true ∧ Whole f (stamp j)) :
    Forfeit.bill (ledger f title v w a stamp d) choice days=some n ↔
      n=0 ∧ ∀ j, d≤j → j<d+days → choice j=false := by
  let b := ledger f title v w a stamp d
  have eq : Forfeit.Matches b choice days ↔ ∀ j, d≤j → j<d+days → choice j=false := by
    have each (j) (l : d≤j) (r : j<d+days) :
        Forfeit.status b.view b.strength b.title (b.day j) b.observe=.no := by
      obtain ⟨_,_,p,g⟩ := seen j l r
      exact (no_day g p (a j) v w title f.cut).2
    constructor
    · intro z j l r
      have k := (z j l r).2.2
      rw [each j l r,Evidence.option_iff,Evidence.allows] at k
      simpa using k
    intro z j l r
    have s := seen j l r
    exact ⟨s.1,s.2.1,by rw [each j l r,z j l r]; decide⟩
  have neg (ok : Forfeit.Matches b choice days) :
      (Forfeit.totals b choice days).occurred=false := by
    rw [← Bool.not_eq_true,Forfeit.occurred]
    rintro ⟨j,l,r,x⟩
    rw [eq.mp ok j l r] at x
    contradiction
  change Forfeit.bill b choice days=some n ↔ _
  rw [Forfeit.bill_iff,← eq]
  constructor
  · rintro ⟨ok,rfl⟩
    exact ⟨by rw [neg ok]; rfl,ok⟩
  rintro ⟨rfl,ok⟩
  exact ⟨ok,by rw [neg ok]; rfl⟩




theorem status_iff (f : File) (u : Moment) (a : Fault.File) (v w)
    (title : Forfeit.Title) (paid : f.paid.time.through u=true)
    (over : f.due.earlier u=true) (debt : title.obligation=f.debt) (delay : title.cause=.delay)
    (term : u.inside title.effective f.cut=true)
    (expiry : ∀ t, title.expires=some t → u.earlier t=true)
    (money : ∃ k, title.countervalue=.money k)
    (liability : Fault.liable (Fault.resolve v w {a with breach:=⟨f.debt,u,.missing⟩} f.cut)=.yes) :
    Forfeit.status v w title (Forfeit.daily (calendar f) a u) f.cut=.no ↔ Whole f u := by
  refine ⟨?_,fun h => (no_day h paid a v w title f.cut).2⟩
  intro none
  rw [← daily_iff f u a paid over]
  cases h : (Forfeit.daily (calendar f) a u).late with
  | false => rfl
  | true =>
    have bad : (Forfeit.daily (calendar f) a u).file =
        {a with breach:=⟨f.debt,u,.missing⟩} := by
      change ((Forfeit.units (calendar f) u).length != 0)=true at h
      simp only [Forfeit.daily,if_neg (show ¬ ((Forfeit.units (calendar f) u).length==0)=true by
        simpa using h)]
      rfl
    have yes : Forfeit.status v w title (Forfeit.daily (calendar f) a u) f.cut=.yes := by
      rw [Forfeit.right,Forfeit.Covered,bad,delay]
      exact ⟨⟨debt,term,expiry,money,rfl,h⟩,liability⟩
    rw [none] at yes
    contradiction

end Dogma.RetryPaper
