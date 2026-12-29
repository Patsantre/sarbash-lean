import Dogma.IndemnityRepaid
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 3600000
namespace Dogma.Indemnify.Title

theorem acquired_iff (f w es z) (h : review f .afterFull w es=some z) :
    0<z.acquired ↔ f.wrongful=true ∧ 0<f.damage.gross ∧
      0<f.original.b.units ∧ z.covered=f.damage.gross := by
  constructor
  · intro n
    have g : f.wrongful=true := by
      cases q : f.wrongful
      · obtain ⟨a,b⟩ := noPassing _ _ _ _ _ h q
        simp [State.acquired,a,b] at n
      rfl
    obtain ⟨l,_⟩ := onlyAfterFull _ _ _ _ h n
    have u := conservation _ _ _ _ _ h
    have v : 0<f.damage.gross := by
      by_cases q : f.damage.gross=0
      · have a : z.acquired=0 := by
          obtain ⟨_,_,rfl⟩ := (accounted ..).mp h
          rw [q]
          exact zeroLimit f (seen w es) (start f) rfl
        omega
      omega
    exact ⟨g,v,by unfold State.acquired at n;omega,l⟩
  rintro ⟨g,s,n,z⟩
  exact (fulfilled _ _ _ _ h g s n).1.mpr z
where
  zeroLimit (f : File) (ys : List (Item Delivery)) (s : State) (none : s.acquired=0) :
      (ys.foldl (step f .afterFull 0) s).acquired=0 := by
    induction ys generalizing s with
    | nil => exact none
    | cons e _ys ih =>
      apply ih
      have a : moved f .afterFull 0 s e=0 := by
        by_cases k : 0<moved f .afterFull 0 s e
        · obtain ⟨_,_,_,_,_,q⟩ := (amount _ _ _ _ _ _ k).mp rfl
          simp [request,credit] at q
          omega
        omega
      unfold step
      cases addressee f 0 e <;> simp [book,State.acquired,a] at * <;> omega

theorem allPaid (f w es z) (h : review f .afterFull w es=some z) (p : 0<z.acquired) :
    z.moved+z.toProvider=f.original.b.units ∧ z.retained=0 ∧ payableToVictim f z=0 := by
  obtain ⟨a,b,d,e⟩ := (acquired_iff _ _ _ _ h).mp p
  obtain ⟨l,q,_⟩ := (fulfilled _ _ _ _ h a b d).2 e
  exact ⟨l,q,by simp [payableToVictim,q]⟩



structure Act where
  cause : Incident
  actor : Person
  victim : Person
  claim : Key
  loss : Key
  unlawful : Evidence
  deriving DecidableEq, Repr

def refers (f : File) (a : Act) :=
  a.cause==f.cause && a.actor==f.original.b.debtor && a.victim==victim f &&
  a.claim==f.original.b.key && a.loss==f.damage.id && a.unlawful==Evidence.yes && f.wrongful

def Established (f : File) (a : Act) :=
  a.cause=f.cause ∧ a.actor=f.original.b.debtor ∧ a.victim=victim f ∧
  a.claim=f.original.b.key ∧ a.loss=f.damage.id ∧ a.unlawful=.yes ∧ f.wrongful=true

theorem refers_iff (f a) : refers f a=true ↔ Established f a := by
  simp [refers,Established,and_assoc]




def transfer (f : File) (a : Act) (p : Extent) (w : Window)
    (es : List (Item Delivery)) (e : Item Delivery) : Option Cession.Share := do
  let _ ← review f p w (es++[e])
  if refers f a && e.time.through w.cut && f.cause.date.through e.time then
    let prev := (seen w es).foldl (step f p f.damage.gross) (start f)
    assign f p f.damage.gross prev e
  else none

def Justified (f : File) (a : Act) (p : Extent) (w : Window)
    (es : List (Item Delivery)) (e : Item Delivery) (z : Cession.Share) :=
  let d := f.damage.gross
  let prev := (seen w es).foldl (step f p d) (start f)
  gross f w=some d ∧ evidence f w (es++[e])=true ∧ Established f a ∧
  e.time.through w.cut=true ∧ f.cause.date.through e.time=true ∧
  sameCase f=true ∧ f.wrongful=true ∧ f.sameLoss=true ∧ Qualifies (obligation f.terms d) e ∧
  f.damage.since.through e.time=true ∧ 0<prev.retained ∧ 0<request p d prev e ∧
  Cession.Split (prior f prev) (source f p d prev e).move (min prev.retained (request p d prev e)) z

theorem transfer_iff (f a p w es e z) :
    transfer f a p w es e=some z ↔ Justified f a p w es e z := by
  simp only [transfer,bind,Option.bind_eq_some,Defects.if_result,Bool.and_eq_true,refers_iff,
    accounted,passes,Justified]
  constructor
  · rintro ⟨_,⟨d,g,_⟩,⟨⟨r,k⟩,q⟩,c⟩
    exact ⟨d,g,r,k,q,c⟩
  rintro ⟨d,g,r,k,q,c⟩
  exact ⟨_,⟨d,g,rfl⟩,⟨⟨r,k⟩,q⟩,c⟩

theorem sameTransfer (f a p w es e z) (h : transfer f a p w es e=some z) :
    let prev := (seen w es).foldl (step f p f.damage.gross) (start f)
    review f p w (es++[e])=some (step f p f.damage.gross prev e) ∧
    addressee f f.damage.gross e=.coverage ∧
    (step f p f.damage.gross prev e).moved=prev.moved+z.acquired.b.units ∧
    z.acquired.b.debtor=a.actor ∧ z.acquired.b.creditor=provider f ∧
    z.acquired.b.key=a.claim ∧ z.atDate=e.time ∧ z.source=e.uid := by
  intro prev
  obtain ⟨d,g,r,k,_,u⟩ := (transfer_iff ..).mp h
  have ok : assign f p f.damage.gross prev e=some z := (passes ..).mpr u
  obtain ⟨_,debtor,key,provider_,_,_,id,date⟩ := keeps _ _ _ _ _ _ ok
  have way := (route ..).mpr ⟨u.2.2.2.2.1,u.2.2.2.1⟩
  refine ⟨(accounted ..).mpr ⟨d,g,?_⟩,way,?_,debtor.trans r.2.1.symm,provider_,
    key.trans r.2.2.2.1.symm,date,id⟩
  · have last : ∀ ins, seen w (ins++[e])=seen w ins++[e] := by
      intro ins
      unfold seen
      induction ins with
      | nil => simp [k]
      | cons x xs ih => cases q : x.time.through w.cut <;> simp [List.filter_cons,q,ih]
    rw [last,List.foldl_append]; rfl
  · simp [step,way,book,moved,ok]

namespace Trials
open Indemnify.Trials (day window)
def act : Act := ⟨x.cause,3,2,45,15,.yes⟩
def trace (f a p es e) :=
  (transfer f a p {window with cut:=⟨16,9⟩} es e).map fun z =>
    (z.acquired.b.debtor,z.acquired.b.creditor,z.acquired.b.units,z.prior.b.units)
theorem registered :
    let done_ := fund 10 2 60
    let all_ := fund 10 1 100
    let changed := {x with cause:={x.cause with date:=day 12}}
    (assign x .afterFull 40 (start x) payment).map (·.acquired.b.units)=some 100 ∧
    trace x act .afterFull [] payment=none ∧
    trace x act .proportional [] payment=some (3,1,40,60) ∧
    trace x act .afterFull [payment] done_=some (3,1,100,0) ∧
    trace x act .afterFull [payment] payment=none ∧
    trace x act .afterFull [payment,done_] (fund 10 3 100)=none ∧
    trace x {act with actor:=4} .afterFull [] all_=none ∧
    trace x {act with victim:=1} .afterFull [] all_=none ∧
    trace x {act with claim:=46} .afterFull [] all_=none ∧
    trace x {act with loss:=14} .afterFull [] all_=none ∧
    trace x {act with unlawful:=.unknown} .afterFull [] all_=none ∧
    trace changed {act with cause:=changed.cause} .afterFull [] all_=none ∧
    trace {x with terms:={x.terms with ownValid:=false}} act .afterFull [] all_=none ∧
    trace {x with damage:={x.damage with restored:=100}} act .afterFull [] all_=none ∧
    trace {x with damage:={x.damage with related:=false}} act .afterFull [] all_=none ∧
    trace (file 100 101) act .afterFull [] all_=some (3,1,101,0) ∧
    trace (file 100 101) act .proportional [] all_=some (3,1,100,1) ∧
    final .afterFull [payment,done_,pay 11 1 1 75]=some ⟨0,25,0,75,100,0⟩ := by
  dsimp only
  repeat' first | apply And.intro | rfl
end Trials
end Dogma.Indemnify.Title
