import Dogma.GuaranteePriceWindow
import Dogma.FirstInformationPrior




set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Dogma.Guarantee.End.Accord.Static
open Guarantee.Review (point)
open Guarantee.Ledger (History allowed total)

def accepts (sheet : Certificate.Paper) (x : Case) :=
  let g := text x
  let t := atIssue x
  Intake.left x.dispatch x.cut && t.through x.cut && decide (0<x.limit) &&
  Certificate.inspect sheet g.parties.guarantor x.marks .yes (Intake.chronology x.dispatch silent t) t==
    some (.nominal x.limit) &&
  x.requests.all (fun f => t.through (point f.main.sent) &&
    (Review.arrived f).any fun a => Review.Principal.arrival .actual g x.cut f.main.demand f.main==
      .arrived (point a)) &&
  Trace.ordered (money x) &&
  Guarantee.Register.Static.checked g x.dispatch.filing x.limit x.cut (money x) x.requests &&
  (money x).all (fun e => !allowed g x.cut e || earlyEnough x e)

def AsWritten (sheet : Certificate.Paper) (x : Case) :=
  let g := text x
  let t := atIssue x
  Intake.Left x.dispatch x.cut ∧ t.through x.cut=true ∧ 0<x.limit ∧
  Certificate.inspect sheet g.parties.guarantor x.marks .yes (Intake.chronology x.dispatch silent t) t=
    some (.nominal x.limit) ∧
  (∀ f ∈ x.requests, t.through (point f.main.sent)=true ∧
    ∃ a, Review.arrived f=some a ∧ Review.Principal.Received .actual g x.cut f.main.demand f.main (point a)) ∧
  Trace.Admissible (money x) ∧
  Guarantee.Register.Static.Supported g x.dispatch.filing x.limit x.cut (money x) x.requests ∧
  ∀ e ∈ money x, allowed g x.cut e=false ∨
    e.time.day ≤ g.last ∧ ∀ d, x.assent=some d → formed g t x.cut d=true → e.time.earlier (point d.received)=true

theorem accepts_iff (sheet x) : accepts sheet x=true ↔ AsWritten sheet x := by
  have given (f : Call.Request) :
      (Review.arrived f).any (fun a => Review.Principal.arrival .actual (text x) x.cut f.main.demand f.main==
        .arrived (point a))=true ↔ ∃ a, Review.arrived f=some a ∧
        Review.Principal.Received .actual (text x) x.cut f.main.demand f.main (point a) := by
    cases Review.arrived f <;> simp [Option.any,Review.Principal.arrival_iff]
  have u (a b : Bool) : (!a || b)=true ↔ (a=true → b=true) := by cases a <;> simp
  have ok (e) : earlyEnough x e=true ↔
      e.time.day ≤ (text x).last ∧ ∀ d, x.assent=some d → formed (text x) (atIssue x) x.cut d=true →
        e.time.earlier (point d.received)=true := by
    cases k : x.assent <;> simp only [earlyEnough,k,Option.all,Bool.and_eq_true,u,decide_eq_true_eq] <;> simp
  simp only [accepts,AsWritten,Bool.and_eq_true,Intake.left_iff,decide_eq_true_eq,beq_iff_eq,
    List.all_eq_true,given,Trace.ordered_iff,Guarantee.Register.Static.coverage,Bool.or_eq_true,Bool.not_eq_true',ok,and_assoc]


def admitted (x : Case) := accepts (page x) x
def Original (x : Case) := AsWritten (page x) x
theorem admission (x) : admitted x=true ↔ Original x := accepts_iff _ _

theorem agrees {x : Accord.Case} {k} (h : (text x).quantity=.fixed k) :
    admitted x=Accord.admitted x := by
  unfold admitted accepts Accord.admitted
  simp only [Guarantee.Register.Static.agrees h]
end Dogma.Guarantee.End.Accord.Static

namespace Dogma.Guarantee.End.Accord.Closing.Knowledge.FirstInformation.Static
open Dogma.Cession.Mail.Outcomes (retains)

def proper (r : Reading) (d : Docket) :=
  consistent d.file && Guarantee.Register.keys d.file.source.requests &&
    Trace.ordered (money d.file.source) && Accord.Static.admitted (used r d.file) &&
    coherent d && d.complete==.yes

def Proper (r : Reading) (d : Docket) :=
  consistent d.file=true ∧ Guarantee.Register.Separate d.file.source.requests ∧
    Trace.Admissible (money d.file.source) ∧ Accord.Static.Original (used r d.file) ∧
    coherent d=true ∧ d.complete=.yes

theorem proper_iff (r d) : proper r d=true ↔ Proper r d := by
  simp only [proper,Proper,Bool.and_eq_true,Guarantee.Register.keys_iff,Trace.ordered_iff,
    Accord.Static.admission,beq_iff_eq,and_assoc]

def inspect (r : Reading) (d : Docket) (v : View) (f : Limit) :=
  if proper r d then some (outcomes r d v f) else none

def Responds (r : Reading) (d : Docket) (v : View) (f : Limit) (z : Result) :=
  ∃ us, inspect r d v f=some us ∧ z∈us

theorem replies (r d v f z) :
    Responds r d v f z ↔ Proper r d ∧ ∃ w, Possible (pool r d) w ∧
      answer r d v f (first (pool r d) w)=z := by
  constructor
  · rintro ⟨us,h,m⟩
    unfold inspect at h
    split at h
    · next ok =>
      obtain rfl := Option.some.inj h
      rw [outcomes,retains,List.mem_map] at m
      obtain ⟨b,q,y⟩ := m
      obtain ⟨w,g,rfl⟩ := (complete ..).mp q
      exact ⟨(proper_iff ..).mp ok,w,g,y⟩
    · contradiction
  · rintro ⟨valid,w,g,h⟩
    refine ⟨_,if_pos ((proper_iff ..).mpr valid),?_⟩
    rw [outcomes,retains,List.mem_map]
    exact ⟨_,(complete ..).mpr ⟨w,g,rfl⟩,h⟩

theorem noAnswer (r d v f) : inspect r d v f=none ↔ ¬Proper r d := by
  simp [inspect,←proper_iff]

theorem impossible (r d v f) :
    inspect r d v f=some [] ↔ Proper r d ∧ ¬∃ w, Possible (pool r d) w := by
  constructor
  · intro k
    have a : Proper r d := by
      apply Classical.byContradiction
      intro h
      rw [(noAnswer ..).mpr h] at k
      contradiction
    refine ⟨a,?_⟩
    rintro ⟨w,g⟩
    obtain ⟨us,eq,m⟩ := (replies r d v f (answer r d v f (first (pool r d) w))).mpr
      ⟨a,w,g,rfl⟩
    have n := Option.some.inj (eq.symm.trans k)
    rw [n] at m
    contradiction
  · rintro ⟨a,b⟩
    cases h : inspect r d v f with
    | none => exact ((noAnswer ..).mp h a).elim
    | some us =>
      cases us with
      | nil => rfl
      | cons u xs =>
        obtain ⟨_,w,m,_⟩ := (replies r d v f u).mp ⟨_,h,.head _⟩
        exact (b ⟨w,m⟩).elim

theorem duty (r d v f t) :
    (∃ b a, Responds r d v f ⟨.duty t,b,a⟩) ↔
      Proper r d ∧ Ended r d.file d.file.source.cut ∧
      ∃ w, Possible (pool r d) w ∧ FirstAt r d w t := by
  simp only [replies,FirstAt,←first_iff,←reasons_iff]
  constructor
  · rintro ⟨b,a,g,w,k,m⟩
    cases e : reasons r d.file d.file.source.cut with
    | false => simp [answer,e] at m
    | true =>
      cases z : first (pool r d) w with
      | none => simp [answer,e,z] at m
      | some u =>
        simp [answer,e,z] at m
        exact ⟨g,rfl,w,k,z.trans (congrArg some m.1)⟩
  · rintro ⟨g,e,w,k,q⟩
    let deadline := (f t).filter (t.through ·)
    exact ⟨deadline,deadline.map (status r d v),g,w,k,by rw [q,answer,if_pos e]⟩

theorem decided (r d v f t b a) :
    Responds r d v f ⟨.duty t,some b,some a⟩ ↔
      Proper r d ∧ Ended r d.file d.file.source.cut ∧
      (∃ w, Possible (pool r d) w ∧ FirstAt r d w t) ∧
      f t=some b ∧ t.through b=true ∧ status r d v b=a := by
  simp only [replies,FirstAt,←first_iff,←reasons_iff]
  constructor
  · rintro ⟨g,w,k,m⟩
    cases e : reasons r d.file d.file.source.cut with
    | false => simp [answer,e] at m
    | true =>
      cases z : first (pool r d) w with
      | none => simp [answer,e,z] at m
      | some u =>
        have l : u=t := by simpa [answer,e,z] using congrArg Result.duty m
        subst u
        cases p : f t with
        | none => simp [answer,e,z,p,Option.filter] at m
        | some c =>
          cases j : t.through c <;> simp [answer,e,z,p,j,Option.filter] at m
          obtain ⟨rfl,rfl⟩ := m
          exact ⟨g,rfl,⟨w,k,z⟩,rfl,j,rfl⟩
  · rintro ⟨g,e,⟨w,k,q⟩,p,j,rfl⟩
    exact ⟨g,w,k,by simp [answer,e,q,p,Option.filter,j]⟩
theorem fact {r d v f t b z} (h : Responds r d v f ⟨.duty t,some b,some z⟩) :
    Ended r d.file t ∧ t.through d.file.source.cut=true ∧ t.through b=true := by
  obtain ⟨_,_,⟨_,_,⟨e,k,_,rfl⟩,_⟩,_,le,_⟩ := (decided ..).mp h
  obtain ⟨_,_,_,m,n⟩ := (belongs ..).mp k
  simp only [Moment.inside,Bool.and_eq_true] at m
  exact ⟨implies _ _ _ _ n,m.2,le⟩

theorem on_time (r d v f t b) :
    Responds r d v f ⟨.duty t,some b,some .onTime⟩ ↔
      Proper r d ∧ Ended r d.file d.file.source.cut ∧
      (∃ w, Possible (pool r d) w ∧ FirstAt r d w t) ∧
      f t=some b ∧ t.through b=true ∧
      ∃ m ∈ d.letters, known r d (expressed m)=true ∧
        m.recipient=(text d.file.source).parties.principal ∧
        (∀ a, m.received=some a → m.sent.through a=true) ∧
        ∃ a, time v m=some a ∧ a.through d.file.source.cut=true ∧ a.through b=true := by
  rw [decided,←rightTime]
  cases h : onTime r d v b <;> simp [status,h] <;> repeat' first | split | simp_all

theorem agrees {d : Docket} {k} (h : (text d.file.source).quantity=.fixed k) (r v f) :
    inspect r d v f=FirstInformation.inspect r d v f := by
  have a : (text (used r d.file)).quantity=.fixed k := h
  simp only [inspect,FirstInformation.inspect,proper,FirstInformation.proper,valid,
    Accord.Static.agrees a]

theorem actualPaper {r d v f z} (h : Responds r d v f z) :
    let x := d.file.source
    Certificate.inspect (page x) (text x).parties.guarantor x.marks .yes
      (Intake.chronology x.dispatch silent (atIssue x)) (atIssue x)=some (.nominal x.limit) ∧
    ∀ g t, Settlement.amount g t (text x).quantity=x.limit := by
  have ok := ((replies ..).mp h).1.2.2.2.1
  exact ⟨ok.2.2.2.1,ok.2.2.2.2.2.2.1.1.2⟩

end Dogma.Guarantee.End.Accord.Closing.Knowledge.FirstInformation.Static
