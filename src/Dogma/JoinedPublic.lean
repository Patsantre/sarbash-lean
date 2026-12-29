import Dogma.JoinedStory
import Dogma.ReadingAnswers
import Dogma.MultipleLoans
set_option autoImplicit false

namespace Dogma.Joined



structure Report where
  facts : Events
  status : Events.Gate
  answers : List (Plan × Answer)

def review (f : Events) : Report := ⟨f,f.gate,f.rows⟩

theorem retained (f : Events) :
    (review f).facts=f ∧
    ((review f).answers=[] ↔ (review f).status≠.ready) :=
  ⟨rfl,f.noResult⟩

end Dogma.Joined

namespace Dogma.Public
open Revision



inductive Request where
  | prior (q : Integrated.Request) (v : Integrated.Policy)
  | pathway (q : Integrated.Request) (facts : Repeat.Supplement) (cut : Moment)
      (plan : Repeat.Common.Plan) (steps : List Repeat.Pathway.Step)
  | common (q : Integrated.Request) (v : Integrated.Policy)
      (facts : Repeat.Supplement) (plan : Repeat.Common.Plan)

  | repeated (q : Integrated.Request) (v : Integrated.Policy)
      (facts : Repeat.Supplement) (r : Repeat.Reading)
  | joined (f : Joined.Events)

def Response : Request → Type
  | .prior _ _ => Except Integrated.Error Integrated.Report
  | .pathway _ _ _ _ _ => Option Repeat.Pathway.Dossier
  | .common _ _ _ _ => Except Integrated.Error (Except Repeat.Problem Repeat.Common.Result)
  | .repeated _ _ _ _ => Except Integrated.Error (Except Repeat.Problem Repeat.Observation)
  | .joined _ => Joined.Report

def evaluate (s : Request) : Response s :=
  match s with
  | .prior q v => Integrated.evaluate q v
  | .pathway q u cut plan steps => Repeat.Pathway.examine q u cut plan steps
  | .common q v u plan => Repeat.Common.check q v u plan
  | .repeated q v u r => Repeat.inspect q v u r
  | .joined f => Joined.review f

theorem prior (q : Integrated.Request) (v : Integrated.Policy) :
    evaluate (.prior q v)=Integrated.evaluate q v := rfl

theorem sameRejection (q : Integrated.Request) (v : Integrated.Policy) (u : Integrated.Error) :
    evaluate (.prior q v)=Except.error u ↔ Integrated.evaluate q v=.error u := Iff.rfl

theorem repeats (q : Integrated.Request) (v : Integrated.Policy)
    (facts : Repeat.Supplement) (r : Repeat.Reading) :
    evaluate (.repeated q v facts r)=Repeat.inspect q v facts r := rfl

theorem newPayout (i : Integrated.Request) (s : Repeat.Supplement)
    (t : Moment) (q : Repeat.Common.Plan) (rs : List Repeat.Pathway.Step)
    (d : Repeat.Pathway.Dossier)
    (ok : evaluate (.pathway i s t q rs) = some d)
    (w : Repeat.Facts) (p : Repeat.Rights) (z : Repeat.Pathway.Book) :
    ⟨w,p,.ok z⟩ ∈ d.versions ↔ Repeat.Extends d.basis.history.e.file w ∧
      Repeat.MayClaim q.notice w p ∧
      Repeat.Pathway.Fits d.basis t q p (Repeat.Pathway.initial d.basis) rs z :=
  Repeat.Pathway.success_iff (i:=i) (s:=s) (t:=t) (q:=q) (rs:=rs) ok w p z

theorem afterOutlay (i : Integrated.Request) (s : Repeat.Supplement)
    (t : Moment) (q : Repeat.Common.Plan) (rs : List Repeat.Pathway.Step)
    (d : Repeat.Pathway.Dossier) :
    evaluate (.pathway i s t q rs)=some d ↔
      d.offered=rs ∧ Repeat.Pathway.start i s=some d.basis ∧
        (Repeat.Pathway.initial d.basis).last.through t=true ∧
        d.versions=Repeat.Pathway.runs d.basis t q rs :=
  Repeat.Pathway.inspect_iff ..

theorem oneHistory (q : Integrated.Request) (v : Integrated.Policy)
    (s : Repeat.Supplement) (p : Repeat.Common.Plan) (a : Repeat.Common.Result) :
    evaluate (.common q v s p) = Except.ok (Except.ok a) ↔
      ∃ z e, Integrated.Recorded q z ∧ z.passes v=true ∧
        Repeat.extract z s=.ok e ∧ a.history=Repeat.Common.collect z s e ∧
        a.comparison=z.filingStatus s.source ∧ a.answers=Repeat.Common.rows a.history p :=
  Repeat.Common.check_iff _ _ _ _ _

theorem complete (f : Joined.Events) (p : Joined.Plan) (a : Joined.Answer) :
    (p,a) ∈ (evaluate (.joined f) : Joined.Report).answers ↔
      f.Admissible ∧ f.other.noBar.allows p.noBar=true ∧ f.Result p a :=
  f.exact_rows p a

theorem fullPath (f : Joined.Events) (p : Joined.Plan) (a : Joined.Answer)
    (h : (p,a) ∈ (evaluate (.joined f) : Joined.Report).answers) :
    a.credited+a.used+a.terminated=f.principal.amount ∧
    a.used+a.counterLeft=f.other.amount ∧ a.used≤a.ifServed ∧
    a.principalLeft=0 ∧
    Windup.Security.covered {} (f.ledger p) [f.answerTo] f.closing.when f.observed=a.preserved ∧
    a.credited+a.used+a.preserved≤f.principal.amount :=
  (f.allChapters p a h).2

end Dogma.Public
