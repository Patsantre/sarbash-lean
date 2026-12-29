import Dogma.OfferScaleTests



set_option autoImplicit false
namespace Dogma.OfferScale.Diary

def mark {α : Type} (x : Item α) : Item Unit := ⟨x.uid,x.deal,x.time,()⟩

def afterOffer (x : Input) :=
  let sample := mark x.sample
  let reply := mark x.reply
  if x.sample.time.through x.cut then
    if x.sample.time.earlier x.reply.time then [sample,reply] else [reply,sample]
  else [reply]

def events (x : Input) := x.paid.map mark ++ mark x.offer.act :: afterOffer x
def checked (x : Input) :=
  if x.reply.time.through x.cut && Trace.ordered (events x) then some (run x) else none

def AtCut (x : Input) :=
  x.reply.time.through x.cut=true ∧ Trace.Admissible (events x)

theorem complete (x y) : checked x=some y ↔ AtCut x ∧ run x=y := by
  simp only [checked,AtCut,←Trace.ordered_iff,←Bool.and_eq_true]
  split <;> simp_all

theorem improper (x) : checked x=none ↔ ¬AtCut x := by
  simp only [checked,AtCut,←Trace.ordered_iff,←Bool.and_eq_true]
  split <;> simp_all

theorem affirmative (x) :
    (∃ r, checked x=some r ∧ r.late=Evidence.yes) ↔ AtCut x ∧ DelayByRefusal x := by
  simp only [complete]
  constructor
  · rintro ⟨r,⟨h,rfl⟩,k⟩
    exact ⟨h,(late_iff _).mp k⟩
  exact fun ⟨h,k⟩ => ⟨_,⟨h,rfl⟩,(late_iff _).mpr k⟩

theorem clashed {x : Input} (h : x.sample.time=x.reply.time) : checked x=none := by
  apply (improper _).mpr
  rintro ⟨r,a⟩
  have n : x.reply.time.earlier x.reply.time=false := by simp [Moment.earlier]
  have p : Trace.ordered (events x)=true := (Trace.ordered_iff _).mpr a
  unfold events at p
  simp only [afterOffer,h,r,n,if_true,Bool.false_eq_true,if_false] at p
  generalize x.paid.map mark = l at p
  induction l with
  | nil => simp [Trace.ordered,mark,h,n] at p
  | cons w ws ih => exact ih (Bool.and_eq_true _ _ |>.mp p).2

open Trial
def sampleAt (t : Moment) := {good with sample:={good.sample with time:=t}}
def ask (x : Input) := (checked x).map (fun a => (a.late,a.remaining))

theorem sameMinute :
    (run (sampleAt ⟨5,4⟩)).late=Evidence.yes ∧
    ask (sampleAt ⟨5,4⟩)=none ∧
    ask (sampleAt ⟨5,3⟩)=some (.yes,10) ∧
    ask (sampleAt ⟨5,5⟩)=some (.unknown,10) ∧
    ask poor=some (.no,10) ∧ ask expired=some (.no,10) ∧
    ask {good with cut:=⟨5,3⟩}=none ∧
    ask {good with sample:={good.sample with uid:=good.reply.uid}}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.OfferScale.Diary
