import Dogma.GuaranteeAccord
import Dogma.GuaranteeCertificate
import Dogma.GuaranteeRegister



set_option autoImplicit false
namespace Dogma.Guarantee.End.Accord
open Guarantee.Review (point)
open Guarantee.Ledger (History allowed total)

structure Case where
  dispatch : Intake.Dispatch
  needs : Bool
  marks : List Certificate.Attestation
  limit : Nat
  requests : Guarantee.Register.Docket
  history : History
  assent : Option Deal
  items : List Delivery
  cut : Moment

def text (x : Case) := x.dispatch.text
def atIssue (x : Case) := point x.dispatch.step.atTime
def page (x : Case) : Certificate.Paper :=
  ⟨{Intake.original x.dispatch with returnRequired:=x.needs},x.dispatch.since⟩
def money (x : Case) := x.history.filter fun y => y.time.through x.cut
def paid (x : Case) := total (allowed (text x) x.cut) (money x)

def agreement (x : Case) := x.assent.any (formed (text x) (atIssue x) x.cut)
def returned (x : Case) := x.items.any (restored (text x) (atIssue x) x.cut)
def earlyEnough (x : Case) (e : Item Ledger.Payment) :=
  decide (e.time.day ≤ (text x).last) &&
    x.assent.all (fun d => !formed (text x) (atIssue x) x.cut d || e.time.earlier (point d.received))

def admitted (x : Case) :=
  let g := text x
  let t := atIssue x
  Intake.left x.dispatch x.cut && t.through x.cut && decide (0<x.limit) &&
  Certificate.inspect (page x) g.parties.guarantor x.marks .yes (Intake.chronology x.dispatch silent t) t==
    some (.nominal x.limit) &&
  x.requests.all (fun f => t.through (point f.main.sent) &&
    (Review.arrived f).any fun a => Review.Principal.arrival .actual g x.cut f.main.demand f.main==
      .arrived (point a)) &&
  Trace.ordered (money x) &&
  Guarantee.Register.justified g x.dispatch.filing x.limit x.cut (money x) x.requests &&
  (money x).all (fun e => !allowed g x.cut e || earlyEnough x e)

def Original (x : Case) :=
  let g := text x
  let t := atIssue x
  Intake.Left x.dispatch x.cut ∧ t.through x.cut=true ∧ 0<x.limit ∧
  Certificate.inspect (page x) g.parties.guarantor x.marks .yes (Intake.chronology x.dispatch silent t) t=
    some (.nominal x.limit) ∧
  (∀ f ∈ x.requests, t.through (point f.main.sent)=true ∧
    ∃ a, Review.arrived f=some a ∧ Review.Principal.Received .actual g x.cut f.main.demand f.main (point a)) ∧
  Trace.Admissible (money x) ∧
  Guarantee.Register.Supported g x.dispatch.filing x.limit x.cut (money x) x.requests ∧
  ∀ e ∈ money x, allowed g x.cut e=false ∨
    e.time.day ≤ g.last ∧ ∀ d, x.assent=some d → formed g t x.cut d=true → e.time.earlier (point d.received)=true

theorem admission (x) : admitted x=true ↔ Original x := by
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
  simp only [admitted,Original,Bool.and_eq_true,Intake.left_iff,decide_eq_true_eq,beq_iff_eq,
    List.all_eq_true,given,Trace.ordered_iff,Guarantee.Register.coverage,Bool.or_eq_true,Bool.not_eq_true',ok,and_assoc]

def summary (x : Case) : File :=
  ⟨paid x==x.limit,decide ((text x).last<x.cut.day),false,agreement x,false,x.needs,returned x⟩
def assess (r : Reading) (x : Case) :=
  if admitted x then some (ended r .listed (summary x)) else none

def Agreed (x : Case) :=
  ∃ d, x.assent=some d ∧ Mutual (text x) (atIssue x) x.cut d
def Back (x : Case) :=
  ∃ y ∈ x.items, restored (text x) (atIssue x) x.cut y=true
theorem exchange (x) : agreement x=true ↔ Agreed x := by
  cases k : x.assent <;> simp [agreement,Agreed,k,Option.any,formed_iff]

theorem ends (r x) : assess r x=some true ↔
    Original x ∧ (paid x=x.limit ∨ (text x).last<x.cut.day ∨
      Agreed x ∧ (Back x ∨ (r=.term ∧ x.needs=false))) := by
  unfold assess
  split
  · rename_i h
    simp only [Option.some.injEq,listed,and_iff_right ((admission ..).mp h)]
    simp [summary,exchange,returned,Back,List.any_eq_true]
  · rename_i h
    simp [←admission,h]

theorem stays (r x) : assess r x=some false ↔
    Original x ∧ (paid x<x.limit ∧ x.cut.day≤(text x).last ∧
      (Agreed x → ¬Back x ∧ (r=.term → x.needs=true))) := by
  by_cases h : Original x
  · have a := (admission ..).mpr h
    have cap : paid x ≤ x.limit := h.2.2.2.2.2.2.1.2.2.2.1
    have z : assess r x=some false ↔ ¬assess r x=some true := by
      unfold assess;rw [if_pos a];cases ended r .listed (summary x) <;> simp
    rw [z,ends]
    have low : paid x ≠ x.limit ↔ paid x < x.limit := by omega
    simp [h,low]
  · simp [assess,admission,h]

theorem independent (r x) (h : Original x)
    (u : paid x=x.limit ∨ (text x).last<x.cut.day) (ys : List Delivery) :
    assess r {x with items:=ys}=some true := by
  exact (ends ..).mpr ⟨h,u.imp_right Or.inl⟩

end Dogma.Guarantee.End.Accord
