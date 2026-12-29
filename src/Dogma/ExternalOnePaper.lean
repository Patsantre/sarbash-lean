import Dogma.ExternalThree
import Dogma.FirstInformationStatic




set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Dogma.Guarantee.ExternalThree.OnePaper
open Review (point)
open Pause (Reason)
open Pause.Maturity (inquiry)
open Pause.Scrutiny (arrives issues)
structure Terms where
  references : List Deal
  conditions : List Key

def extra (i : File) (e : Terms) : Words :=
  ⟨e.references,e.conditions,i.current.copy.signed⟩
def sheet (i : File) (e : Terms) := paper i.current (extra i e)

def accepted (i : File) (e : Terms) :=
  checked i && End.Accord.Static.accepts (sheet i e) (book i)
def Formed (i : File) (e : Terms) :=
  Checked i ∧ End.Accord.Static.AsWritten (sheet i e) (book i)
theorem formed_iff (i e) : accepted i e=true ↔ Formed i e := by
  simp only [accepted,Formed,Bool.and_eq_true,checked_iff,End.Accord.Static.accepts_iff]

theorem certificate {i e} (h : Formed i e) :
    Signed i (extra i e) ∧
    (sheet i e).text.relatedAgreements=e.references ∧
    (sheet i e).text.requiredFacts=e.conditions ∧
    (sheet i e).text.quantity=some (text i).quantity ∧
    (∀ g t, Settlement.amount g t (text i).quantity=i.current.face) ∧
    received i ≤ i.current.face := by
  have a := h.2
  have b := (Certificate.nominal ..).mp a.2.2.2.1
  have c := a.2.2.2.2.2.2.1
  exact ⟨b.1,rfl,rfl,rfl,c.1.2,c.2.2.2.1⟩

def stop (i : File) :=
  decide (received i=i.current.face) || decide ((text i).last<i.cut.day) ||
    End.Accord.agreement (book i)
def Ceased (i : File) :=
  received i=i.current.face ∨ (text i).last<i.cut.day ∨ End.Accord.Agreed (book i)
def Live (i : File) (e : Terms) :=
  Formed i e ∧ received i<i.current.face ∧
    i.cut.day≤(text i).last ∧ ¬End.Accord.Agreed (book i)
def standing (i : File) (e : Terms) : Option (Option Bond) :=
  if accepted i e then
    if stop i then some none else some (some (obligation i (i.current.face-received i)))
  else none

theorem stopped (i) : stop i=true ↔ Ceased i := by
  simp [stop,Ceased,End.Accord.exchange,or_assoc]
theorem remains (i e) : Formed i e ∧ ¬Ceased i ↔ Live i e := by
  unfold Live Ceased
  apply and_congr_right
  intro ok
  have cap := (certificate ok).2.2.2.2.2
  simp only [not_or, Nat.not_lt]
  exact and_congr_left' (by omega)

def Stock (i : File) (e : Terms) : Option Bond → Prop
  | none => Formed i e ∧ Ceased i
  | some b => Live i e ∧ b=obligation i (i.current.face-received i)
theorem stock_iff (i e d) : standing i e=some d ↔ Stock i e d := by
  cases d <;> simp only [standing,Stock,←remains,←stopped,←formed_iff]
  all_goals cases accepted i e <;> cases stop i <;> simp [eq_comm]

def readable (i : File) (e : Terms) :=
  let x := i.current
  let f := x.request
  let d := x.copy.sent
  let g := d.text
  x.copy.laterDay.isNone && Intake.left d (point f.main.sent) &&
    Issuance.attested (sheet i e) g.parties.guarantor x.copy.signed .yes &&
    !Intake.Duration.backwards (sheet i e).text &&
    g.issued.through (point f.main.sent) && Settlement.Static.admits g.quantity x.face &&
    decide (0<x.face) && Unified.monetary g.object &&
    f.main.guarantee==g.id && f.main.toParty==g.parties.guarantor &&
    f.additions.isEmpty && Call.Bundle.known f && (Review.arrived f).isSome &&
    (point f.main.sent).through (arrives x) &&
    EventKeys.distinct (d.filing.required.map (·.kind)) &&
    f.main.annexes.all (fun a => Review.uniquePaper (inquiry x) f .demand a.kind)

def review (i : File) (e : Terms) :=
  if (arrives i.current).through i.cut && Pause.Maturity.distinct i.current i.cut && readable i e
    then some (Pause.refusal (issues i.current)) else none
def Examined (i : File) (e : Terms) (rs : List Reason) :=
  (arrives i.current).through i.cut=true ∧
  (∀ x ∈ i.current.paid, x.time.through i.cut=true → x.uid≠i.current.request.main.demand) ∧
  readable i e=true ∧ rs=Pause.refusal (issues i.current)
theorem review_iff (i e rs) : review i e=some rs ↔ Examined i e rs := by
  have imp (a b : Bool) : (!a || b)=true ↔ (a=true → b=true) := by cases a <;> simp
  simp only [review,Examined,Pause.Maturity.distinct,Bool.and_eq_true,List.all_eq_true,imp,bne_iff_ne]
  split
  · next h =>
      rw [and_iff_right h.1.1, and_iff_right h.1.2, and_iff_right h.2, Option.some.injEq,eq_comm]
  · next h =>
      exact iff_of_false (by intro k; cases k) (fun k => h ⟨⟨k.1,k.2.1⟩,k.2.2.1⟩)

end Dogma.Guarantee.ExternalThree.OnePaper
