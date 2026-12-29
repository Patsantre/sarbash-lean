import Dogma.GuaranteeCounterFile



set_option autoImplicit false
namespace Dogma.Guarantee.Autonomy.Counter.Day
structure Approval where
  reply : Assent
  agreed : Cession.Bargain
structure Debt where
  document : Certificate.Paper
  day : Moment
  passive : Nat
  due : Moment
  existsAt : Evidence

def file (x : File) (xs : List Approval) :=
  {x with consents:=(xs.filter (fun (a : Approval) => a.agreed==x.pact)).map Approval.reply}
theorem match_iff (x xs a) : a ∈ (file x xs).consents ↔
    ∃ k ∈ xs, k.agreed=x.pact ∧ k.reply=a := by
  simp [file,List.mem_map,List.mem_filter,and_assoc]

def now (x : File) :=
  let t := moment x
  Intake.left x.edition t &&
    Certificate.inspect (paper x) x.edition.text.parties.guarantor x.marks .yes
      (Intake.chronology x.edition silent t) t==some (Intake.Result.nominal x.before)
def persists (x : File) (a : Debt) :=
  a.document==paper x && a.day==moment x && a.passive==x.before &&
  a.due==x.due && a.existsAt==Evidence.yes && x.due.through a.day

inductive Rule where | lapse | earlierDebt (proof : Debt)
def remains (x : File) : Rule → Bool
  | .lapse => now x
  | .earlierDebt p => persists x p

def decideAt (v : Read) (x : File) (xs : List Approval) (c : Moment) (s : Rule) :=
  if x.notice.what.received=some (moment x) ∧ x.notice.time.through (moment x)=true ∧
     (moment x).through c=true ∧ remains x s=true
  then result v (file x xs) c
  else none

theorem link (x a) : persists x a=true ↔
    a.document=paper x ∧ a.day=moment x ∧ a.passive=x.before ∧ a.due=x.due ∧
      a.existsAt=.yes ∧ x.due.through a.day=true := by simp [persists,and_assoc]
theorem applied (v x xs c s z) : decideAt v x xs c s=some z ↔
    x.notice.what.received=some (moment x) ∧ x.notice.time.through (moment x)=true ∧
    (moment x).through c=true ∧ remains x s=true ∧
    result v (file x xs) c=some z := by
  unfold decideAt
  split <;> simp_all
theorem reason (v x xs c s z) (h : decideAt v x xs c s=some z) (k : 0<z.net) :
    remains x s=true ∧ stop v (file x xs)=false ∧
    z.cash=0 ∧ z.left+z.net=x.before ∧
    ∃ b, entryAt (file x xs) c=some b ∧ Offset.Hearing.Test {} (pair (file x xs) b) c true ∧
      z.counter+z.net+b.prior.b.units=x.own.b.units := by
  obtain ⟨_,_,_,u,q⟩ := (applied ..).mp h
  exact ⟨u,authorized _ _ _ _ q k⟩
end Dogma.Guarantee.Autonomy.Counter.Day
