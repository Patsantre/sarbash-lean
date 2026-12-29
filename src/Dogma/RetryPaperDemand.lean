import Dogma.RetryPaperCalendar
import Dogma.PaperChallenge



set_option autoImplicit false
namespace Dogma.RetryPaper
open Redress Redress.Cooperate

structure Letter where
  call : Item DemandTime.Call
  amount : Nat
  cites : Option Key
  deriving Repr, DecidableEq

structure Story where
  file : File
  letters : List Letter
  deriving Repr, DecidableEq

def account (f : File) (u : Moment) := balance f.debt u [f.paid]

theorem principal {f u} (h : Admissible f) (p : f.paid.time.through u=true) :
    account f u=⟨f.paid.what.units,f.debt.units-f.paid.what.units,0⟩ := by
  have ok : f.debt.direct f.paid=true := (direct_iff ..).mpr h.2.2.1.1
  have le : f.paid.what.units ≤ f.debt.units := h.2.2.1.2.2.1
  simp [account,balance,volume,p,ok,settle,Nat.min_eq_right le,Nat.sub_eq_zero_of_le le]

def delivered (f : File) (u : Moment) (x : Letter) :=
  DemandTime.directed f.debt x.call && f.paid.time.earlier x.call.time &&
    x.call.what.received.any (·.through u) && decide (0<x.amount)

def Delivered (f : File) (u : Moment) (x : Letter) :=
  DemandTime.Directed f.debt x.call ∧ f.paid.time.earlier x.call.time=true ∧
    (∃ t, x.call.what.received=some t ∧ t.through u=true) ∧ 0<x.amount

theorem delivered_iff (f u x) : delivered f u x=true ↔ Delivered f u x := by
  cases h : x.call.what.received <;>
    simp [delivered,Delivered,DemandTime.directed_iff,h,Option.any,and_assoc]


def citesOriginal (f : File) (x : Letter) :=
  f.paper.any fun d => x.cites == some d.number && Receipt.relates f.debt d x.call.time

theorem cites_iff (f x) : citesOriginal f x=true ↔
    ∃ d, f.paper=some d ∧ x.cites=some d.number ∧ Receipt.Issued f.debt d x.call.time := by
  cases h : f.paper <;> simp [citesOriginal,h,Option.any,Receipt.issued_iff]

def arrivals (s : Story) (u : Moment) := s.letters.filter (delivered s.file u)

theorem arrivals_iff (s u x) :
    x ∈ arrivals s u ↔ x ∈ s.letters ∧ Delivered s.file u x := by
  simp [arrivals,List.mem_filter,delivered_iff]



def excess (f : File) (u : Moment) (x : Letter) := x.amount-(account f u).openAmount

def repeated (s : Story) (u : Moment) :=
  (arrivals s u).filter fun x => decide (0 < excess s.file u x)

theorem repeated_iff (s u x) :
    x ∈ repeated s u ↔ x ∈ s.letters ∧ Delivered s.file u x ∧
      (account s.file u).openAmount < x.amount := by
  simp [repeated,List.mem_filter,arrivals_iff,excess,and_assoc] <;> omega

theorem hypothetical {f u} (h : Admissible f) (p : f.paid.time.through u=true) (x : Letter) :
    excess f u x=(settle f.debt.units (f.paid.what.units+x.amount)).extra ∧
    (x.amount=f.debt.units → excess f u x=f.paid.what.units) ∧
    (x.amount≤f.debt.units → excess f u x≤f.paid.what.units) := by
  have le : f.paid.what.units ≤ f.debt.units := h.2.2.1.2.2.1
  simp only [excess,principal h p,settle]
  omega

def signed (f : File) (u : Moment) :=
  f.replies.any fun r => (Receipt.fulfilled (payment f u) r).signed

def Confirmed (f : File) (u : Moment) :=
  ∃ r ∈ f.replies, Receipt.Directed (payment f u) r.address ∧
    (r.separate=some f.paid.what.units ∨ Receipt.Returned (payment f u) r ∧
      ∃ z, r.returned=some z ∧ z.written=some f.paid.what.units)

theorem signed_iff (f u) : signed f u=true ↔ Confirmed f u := by
  simp only [signed,List.any_eq_true,Receipt.signed_iff]
  rfl

def returnedBy (f : File) (u : Moment) :=
  f.replies.any fun r => back f r && r.address.whenAt.through u

def retained (f : File) (u : Moment) :=
  f.returnable && f.paper.any (fun d => Receipt.relates f.debt d u) && !returnedBy f u

def Retained (f : File) (u : Moment) :=
  f.returnable=true ∧ (∃ d, f.paper=some d ∧ Receipt.Issued f.debt d u) ∧
    ¬ ∃ r ∈ f.replies, Handover f r ∧ r.address.whenAt.through u=true

theorem retained_iff (f u) : retained f u=true ↔ Retained f u := by
  have g : returnedBy f u=true ↔
      ∃ r ∈ f.replies, Handover f r ∧ r.address.whenAt.through u=true := by
    simp [returnedBy,List.any_eq_true,back_iff]
  unfold Retained
  rw [← g]
  cases h : f.paper <;> simp [retained,h,Option.any,Receipt.issued_iff,and_assoc]

theorem typical {f u} (h : retained f u=true) :
    ∃ d, f.paper=some d ∧
      Receipt.weight f.debt d ⟨d.number,f.debt.creditor,u,true⟩ u .unknown=.typicalUnpaid := by
  obtain ⟨_,dhd,_⟩ := (retained_iff ..).mp h
  obtain ⟨d,m,v⟩ := dhd
  exact ⟨d,m,(Receipt.Challenge.usual ..).mpr ⟨⟨v,rfl,rfl,by simp [Moment.through]⟩,rfl⟩⟩



def risk (f : File) (u : Moment) :=
  if !signed f u || retained f u then (account f u).credited else 0

theorem risk_iff {f u} (h : Admissible f) (p : f.paid.time.through u=true) :
    0 < risk f u ↔ ¬ Confirmed f u ∨ Retained f u := by
  have pos : 0<f.paid.what.units := h.2.2.1.1.2.2.2
  rw [← signed_iff,← retained_iff,risk,principal h p]
  cases signed f u <;> cases retained f u <;> simp [pos]



def historical (f : File) (e : Pair) :=
  {facts f e f.cut with ready:=able f (start e)}

def damages (f : File) (e : Pair) (x : Loss) (d : Defence) :=
  if registered f e && names f e then
    Writing.award (historical f e) f.mode .general ⟨e.2.denial,x⟩ f.cut d
  else none

theorem occurred_iff (f e x) :
    (registered f e=true ∧ names f e=true ∧
      Writing.Occurred (historical f e) f.mode .general ⟨e.2.denial,x⟩ f.cut) ↔
      interval f e=some (span f e) := by
  have atStart : Writing.atDenial (historical f e) ⟨e.2.denial,x⟩=facts f e (start e) := rfl
  rw [Writing.Occurred,atStart,denied_iff,interval_iff,registered_iff,names_iff]
  change (_ ∧ _ ∧ some e.2.denial=some e.2.denial ∧ (start e).through f.cut=true ∧
    f.cut.through f.cut=true ∧ _ ∧
      (Receipt.Cause.general=.special ∨ able f (start e)=true ∨ false=true)) ↔ _
  have self (u : Moment) : u.through u=true := by simp [Moment.through]
  have past : (start e).earlier (untilPaper f e)=true → (start e).through f.cut=true := by
    rw [untilPaper,first_iff,← Portion.Period.right,Portion.Period.left]
    exact And.left
  simp only [Ground,finish,earlier_min,able_iff,self,true_and,and_true]
  constructor
  · rintro ⟨a,b,_,⟨c,k⟩,r⟩
    have z := (r.resolve_left (by decide)).resolve_right (by decide)
    exact ⟨⟨a,b,c,z.1⟩,k,z.2⟩
  rintro ⟨⟨a,b,c,r⟩,k,l⟩
  exact ⟨a,b,past k,⟨c,k⟩,.inr (.inl ⟨r,l⟩)⟩

theorem damages_iff (f e x d b) : damages f e x d=some b ↔
    interval f e=some (span f e) ∧
    d.close.any (·.earlier (start e))=false ∧
    Interest (reverse (historical f e).scene.b (start e)) f.cut x ∧
    liable .all (historical f e).scene.b f.cut (d.atEvent (start e))=.yes ∧
    x.id≠f.debt.key ∧ newDuty (reverse (historical f e).scene.b (start e)) x=b := by
  rw [damages,Defects.if_result,Writing.award_iff,← occurred_iff (x:=x),burden]
  simp only [Bool.and_eq_true,and_assoc]
  rfl

theorem inverted {f e x d b} (h : damages f e x d=some b) :
    b.creditor=f.debt.debtor ∧ b.debtor=f.debt.creditor ∧ b.key≠f.debt.key ∧ b.units=x.units :=
  Writing.inverted _ _ _ _ _ _ _ ((Defects.if_result ..).mp h).2

structure Result where
  money : Account
  exposed : Nat
  originalHeld : Bool
  received : List Letter
  overclaims : List Letter
  creditorLate : Bool
  debtorLate : Bool
  deriving Repr, DecidableEq

def read (s : Story) (u : Moment) (i : Nat) : Option Result :=
  let f := s.file
  if valid f && u.inside f.paid.time f.cut then
    some ⟨account f u,risk f u,retained f u,arrivals s u,repeated s u,
          Delay.creditor (calendar f) i u,Delay.lateDebt (calendar f) i u⟩
  else none

theorem read_iff (s u i z) : read s u i=some z ↔
    Admissible s.file ∧ s.file.paid.time.through u=true ∧ u.through s.file.cut=true ∧
    z=⟨account s.file u,risk s.file u,retained s.file u,arrivals s u,repeated s u,
      Delay.creditor (calendar s.file) i u,Delay.lateDebt (calendar s.file) i u⟩ := by
  simp [read,valid_iff,Moment.inside,and_assoc,eq_comm (a:=z)]



def residual (f : File) (u : Moment) := {f.debt with units:=(account f u).openAmount}
def content (f : File) (x : Letter) : Demand :=
  ⟨x.call.what.byWhom,x.call.what.toWhom,f.debt.conduct,f.debt.object,x.amount⟩

theorem matches_iff {f u x} (v : Admissible f) (p : f.paid.time.through u=true)
    (a : Delivered f u x) :
    (residual f u).matches (content f x)=true ↔ x.amount=f.debt.units-f.paid.what.units := by
  simp [residual,content,Bond.matches,principal v p,a.1.2.2.1,a.1.2.2.2.1]
  exact eq_comm

theorem excessive {s u x} (h : x ∈ repeated s u) :
    (residual s.file u).matches (content s.file x)=false := by
  have gt := ((repeated_iff ..).mp h).2.2
  simp [residual,Bond.matches,content,Nat.ne_of_lt gt]


inductive Extract (p : Letter → Prop) : List Letter → List Letter → Prop
  | nil : Extract p [] []
  | keep {x xs ys} : p x → Extract p xs ys → Extract p (x::xs) (x::ys)
  | skip {x xs ys} : ¬ p x → Extract p xs ys → Extract p (x::xs) ys

theorem extract_iff (p : Letter → Prop) (g : Letter → Bool) (k : ∀ x, g x=true ↔ p x)
    (xs ys : List Letter) : Extract p xs ys ↔ ys=xs.filter g := by
  constructor
  · intro h
    induction h with
    | nil => rfl
    | keep m _ ih => simp [List.filter,(k _).mpr m,ih]
    | skip m _ ih =>
      rw [← k] at m
      simp [List.filter,m,ih]
  rintro rfl
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    cases h : g x with
    | true => simpa [List.filter,h] using Extract.keep ((k x).mp h) ih
    | false =>
      have no : ¬p x := by rw [← k,h]; decide
      simpa [List.filter,h] using Extract.skip no ih

def Findings (s : Story) (u : Moment) (i : Nat) (z : Result) :=
  let f := s.file
  Admissible f ∧ f.paid.time.through u=true ∧ u.through f.cut=true ∧
  z.money=⟨f.paid.what.units,f.debt.units-f.paid.what.units,0⟩ ∧
  ((z.exposed=f.paid.what.units ∧ (¬ Confirmed f u ∨ Retained f u)) ∨
    (z.exposed=0 ∧ Confirmed f u ∧ ¬ Retained f u)) ∧
  (z.originalHeld=true ↔ Retained f u) ∧
  Extract (Delivered f u) s.letters z.received ∧
  Extract (fun x => f.debt.units-f.paid.what.units < x.amount) z.received z.overclaims ∧
  (z.creditorLate=true ↔ Shield f i u) ∧
  (z.debtorLate=true ↔ i<f.debt.units ∧ f.paid.what.units≤i ∧ f.due.earlier u=true ∧ ¬ Shield f i u)

theorem findings_iff (s u i z) : read s u i=some z ↔ Findings s u i z := by
  rw [read_iff]
  unfold Findings
  dsimp only
  refine and_congr_right fun v => and_congr_right fun p => and_congr_right fun _ => ?_
  have nt : ¬ u.earlier s.file.paid.time=true := by
    rw [Moment.through_iff] at p
    rw [Moment.before_iff]
    omega
  have test (x : Letter) :
      decide (0 < excess s.file u x)=true ↔
        s.file.debt.units-s.file.paid.what.units < x.amount := by
    simp only [excess,principal v p,decide_eq_true_eq]
    omega
  have eq (a b : Bool) : (a=true ↔ b=true) ↔ a=b := by cases a <;> cases b <;> decide
  have expo (n : Nat) : n=risk s.file u ↔
      (n=s.file.paid.what.units ∧ (¬ Confirmed s.file u ∨ Retained s.file u)) ∨
      (n=0 ∧ Confirmed s.file u ∧ ¬ Retained s.file u) := by
    rw [risk,principal v p,← signed_iff,← retained_iff]
    cases signed s.file u <;> cases retained s.file u <;> simp
  have arrears : Delay.lateDebt (calendar s.file) i u=true ↔
      i<s.file.debt.units ∧ s.file.paid.what.units≤i ∧ s.file.due.earlier u=true ∧
        ¬ Shield s.file i u := by simp only [late_iff,nt,or_false,and_assoc]
  rw [← expo,← retained_iff,eq,extract_iff _ _ (delivered_iff s.file u),extract_iff _ _ test,
      ← arrears,← creditor_iff,eq,eq]
  cases z
  simp only [Result.mk.injEq,principal v p,arrivals,repeated]
  constructor
  · rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Dogma.RetryPaper
