import Dogma.DelayIndexed
import Dogma.GuaranteeDeskNotice
import Dogma.GuaranteeJudgment



set_option autoImplicit false

namespace Dogma.Guarantee.Ceiling.Reply
open Review (Dates)
open Review.Parcel (ready recognized date accepted)

structure Input where
  x : Delay.Case
  cut : Moment
  span : Review.Span := .different
  clock : Review.Clock := .common
  ends : Pause.Effect := .extinguished




def desk (f : Input) : Desk.Case :=
  let x := f.x
  ⟨⟨⟨x.d,none,x.marks⟩,x.face,x.request,x.linked,x.stamps,x.paid,f.cut,0,none,[]⟩,
    f.cut,x.closed,x.cal,f.span,f.cut.pos,x.days⟩

theorem sameFile (f : Input) : Desk.base (desk f) = Delay.record f.x := rfl




def entered (f : Input) :=
  let x := f.x
  Delay.active x (Review.point x.d.step.atTime) &&
    Intake.left x.d (Review.point x.request.main.sent) &&
    Unified.monetary x.d.text.object && three x.d.text.parties &&
    x.d.text.quantity == .fixed x.face && x.noPause == Evidence.yes &&
    ready (Delay.record x) f.cut (Desk.receipt (desk f)) && Desk.resolved (desk f)



def period (f : Input) := if entered f then Desk.dates (desk f) else none

def CalendarFacts (f : Input) (w : Dates) : Prop :=
  let n := f.x.days.getD 5
  let got := Desk.lastDay (desk f)
  0<n ∧ n≤30 ∧ (f.span=.different ∨ 5≤n) ∧ w.first=got+1 ∧
    w.last=f.x.cal.lastDay (got+n)

theorem period_iff (f w) : period f=some w ↔
    Delay.active f.x (Review.point f.x.d.step.atTime)=true ∧
    Intake.left f.x.d (Review.point f.x.request.main.sent)=true ∧
    Unified.monetary f.x.d.text.object=true ∧ three f.x.d.text.parties=true ∧
    f.x.d.text.quantity=.fixed f.x.face ∧ f.x.noPause=.yes ∧
    ready (Delay.record f.x) f.cut (Desk.receipt (desk f))=true ∧
    Desk.resolved (desk f)=true ∧ CalendarFacts f w := by
  have k : Desk.dates (desk f)=some w ↔ CalendarFacts f w := Review.window_iff ..
  have h : period f=some w ↔ entered f=true ∧ Desk.dates (desk f)=some w := by
    cases a : entered f <;> simp [period,a]
  rw [h,k]
  simp only [entered,Bool.and_eq_true,beq_iff_eq,and_assoc]

theorem linkedDay (f : Input) (p : f.x.d.filing.supplements=.linked) :
    Desk.lastDay (desk f) =
      (Review.Parcel.days (Delay.record f.x) f.cut).foldr max (Desk.receipt (desk f)).day := by
  have e : (Desk.policy (desk f)).supplements=.linked := p
  unfold Desk.lastDay Desk.extra
  rw [e]
  rfl

inductive Direction where
  | pay (units : Nat)
  | refuse
  | pending
  deriving DecidableEq, Repr

def checks (f : Input) :=
  [some (Desk.matched (desk f)),Desk.audit (desk f),Desk.onTime (desk f)]

def direction (f : Input) : Direction :=
  match Desk.allKnown (checks f) with
  | some true => .pay f.x.request.requested
  | some false => .refuse
  | none => .pending

def review (f : Input) := (period f).map (fun w => (w,direction f))

def Proper (y : Desk.Case) : Prop :=
  Desk.matched y=true ∧ Desk.covered y=some true ∧ Desk.relevant y=true ∧
  (∀ r ∈ Desk.rows y, Desk.Visible y r) ∧ ∀ p ∈ Desk.packets y, Desk.timed y p=some true

theorem pay_iff (f w n) : review f=some (w,.pay n) ↔
    period f=some w ∧ Proper (desk f) ∧ f.x.request.requested=n := by
  have h : Desk.allKnown (checks f)=some true ↔ Proper (desk f) := by
    simp [checks,Desk.passes,Desk.audited,Desk.timely,Proper,and_assoc]
  unfold review direction
  rw [← h]
  cases period f <;> cases e : Desk.allKnown (checks f) with
  | none => simp
  | some b => cases b <;> simp

theorem refuse_iff (f w) : review f=some (w,.refuse) ↔ period f=some w ∧
    (Desk.matched (desk f)=false ∨ Desk.audit (desk f)=some false ∨
     Desk.onTime (desk f)=some false) := by
  have h : Desk.allKnown (checks f)=some false ↔
      Desk.matched (desk f)=false ∨ Desk.audit (desk f)=some false ∨
      Desk.onTime (desk f)=some false := by
    rw [Desk.fails]
    simp only [checks,List.mem_cons,List.not_mem_nil,or_false,Option.some.injEq]
    exact or_congr eq_comm (or_congr eq_comm eq_comm)
  rw [← h]
  unfold review direction
  cases period f <;> cases Desk.allKnown (checks f) with
  | none => simp
  | some b => cases b <;> simp

theorem pending_iff (f w) : review f=some (w,.pending) ↔
    period f=some w ∧ some false ∉ checks f ∧ none ∈ checks f := by
  have h : Desk.allKnown (checks f)=none ↔ some false ∉ checks f ∧ none ∈ checks f := by
    generalize checks f=xs
    have g : (∀ v ∈ xs, v=some true) ↔ some false ∉ xs ∧ none ∉ xs := by
      constructor
      · exact fun p => ⟨fun e => (by cases p _ e), fun e => (by cases p _ e)⟩
      · rintro ⟨a,b⟩ (_|(_|_)) m
        · exact False.elim (b m)
        · exact False.elim (a m)
        · rfl
    have a := Desk.fails xs
    have b := (Desk.passes xs).trans g
    cases e : Desk.allKnown xs with
    | none => simp [e] at a b; simp_all
    | some v => cases v <;> simp [e] at a b <;> simp_all
  rw [← h]
  unfold review direction
  cases period f <;> cases Desk.allKnown (checks f) with
  | none => simp
  | some b => cases b <;> simp

theorem reason_iff (f w) : review f=some (w,.refuse) ↔
    period f=some w ∧ ∃ r, Desk.checks (desk f) r=some false := by
  rw [refuse_iff]
  apply and_congr_right
  intro h
  have v := ((period_iff ..).mp h).2.2.2.2.2.2.2.1
  constructor
  · rintro (q|q|q)
    · exact ⟨.request,by simp [Desk.checks,v,q]⟩
    · exact ⟨.annex,by simp [Desk.checks,v,q]⟩
    · exact ⟨.late,by simp [Desk.checks,v,q]⟩
  · rintro ⟨r,q⟩
    cases r <;> simp [Desk.checks,v] at q <;> simp [q]

theorem refusal_iff (f w) (a : Desk.entry (desk f)=true) :
    review f=some (w,.refuse) ↔ period f=some w ∧ Desk.refuse (desk f) .command=true := by
  simp only [reason_iff,Desk.must,a,true_and]

theorem over (f w) (h : period f=some w) (e : f.x.face<f.x.request.requested) :
    review f=some (w,.refuse) := by
  apply (refuse_iff ..).mpr
  refine ⟨h,Or.inl ?_⟩
  cases t : Desk.matched (desk f) with
  | false => rfl
  | true =>
    obtain ⟨_,_,_,_,_,_,_,_,b⟩ := (Desk.matched_iff ..).mp t
    exact False.elim (Nat.not_le.mpr e b)

theorem limit (f w n) (h : review f=some (w,.pay n)) :
    0<n ∧ n≤f.x.face ∧ ∀ r ∈ Desk.rows (desk f), Desk.Visible (desk f) r := by
  obtain ⟨_,⟨a,_,_,v,_⟩,rfl⟩ := (pay_iff ..).mp h
  obtain ⟨_,_,_,_,_,_,_,p,b⟩ := (Desk.matched_iff ..).mp a
  exact ⟨p,b,v⟩

theorem originals (f w n) (h : review f=some (w,.pay n)) :
    Call.Bundle.Fits f.x.d.filing.required (Desk.papers (desk f)) ∧
    f.x.d.filing.required.length ≤ (Desk.papers (desk f)).length ∧
    ∀ r ∈ Desk.rows (desk f), ∃ a ∈ Desk.visible (desk f),
      r.page.kind=a.exhibit ∧ r.slot=a.slot ∧ a.dated≤r.sent ∧
      ∀ b ∈ Desk.visible (desk f), Desk.same r b=true → b=a := by
  obtain ⟨_,⟨_,u,v,e,_⟩,_⟩ := (pay_iff ..).mp h
  have g := (Desk.audited _).mpr ⟨u,v,e⟩
  have j : Desk.fit (desk f)=true := by
    unfold Desk.covered at u
    split at u
    · exact Option.some.inj u
    · split at u <;> contradiction
  have i := (Desk.complete _).mp j
  exact ⟨i,Call.Bundle.count _ _ i,fun r => Desk.numbered _ r g⟩



def answer (f : Input) : Option (Moment × Bool) :=
  if recognized (Delay.record f.x) f.cut f.x.chosen then
    some (f.x.chosen.made,f.x.chosen.positive) else none

theorem answer_iff (f t b) : answer f=some (t,b) ↔
    f.x.d.text.id=f.x.chosen.guarantee ∧ f.x.request.main.demand=f.x.chosen.demand ∧
    f.x.d.text.parties.guarantor=f.x.chosen.bank ∧
    (date (Delay.record f.x) f.cut f.x.request.main).earlier f.x.chosen.made=true ∧
    f.x.chosen.made.through f.cut=true ∧
    (∀ a ∈ f.x.request.additions, accepted (Delay.record f.x) f.cut a=true →
      (date (Delay.record f.x) f.cut a).earlier f.x.chosen.made=true) ∧
    f.x.chosen.made=t ∧ f.x.chosen.positive=b := by
  have h : answer f=some (t,b) ↔ recognized (Delay.record f.x) f.cut f.x.chosen=true ∧
      f.x.chosen.made=t ∧ f.x.chosen.positive=b := by
    cases e : recognized (Delay.record f.x) f.cut f.x.chosen <;> simp [answer,e]
  rw [h,Review.Parcel.afterAll]
  simp only [and_assoc]
  rfl

def replace (f : Input) (p : Review.Parcel.Decision) := {f with x:={f.x with chosen:=p}}
theorem unaffected (f p) : review (replace f p) = review f := rfl

end Dogma.Guarantee.Ceiling.Reply
