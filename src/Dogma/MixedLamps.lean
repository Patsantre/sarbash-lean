import Dogma.MixedCredits
import Dogma.StaffAward



set_option autoImplicit false
namespace Dogma.Redress.Shared.Division.Lamps
open Actors.Tasks (Register)
open Actors.Tasks.Cause (Row)

structure Opinion where
  guarding : Incident
  lamps : Bond
  promised : Moment
  lost : Loss
  date : Moment
  causal : Bool
  blame : Evidence
  deriving DecidableEq, Repr

structure Case where
  file : Fault.File
  site : Key
  lights : Bond
  due : Moment
  loss : Loss
  jobs : Register
  patrol : List Row
  installed : Money.Payments
  findings : Opinion
  hearing : Moment

def counterpart (b : Bond) (k s : Key) :=
  Bond.mk k b.deal b.source .agreement b.creditor b.debtor .doAct (.work s) 1




def attributed (x : Case) (y : Item Delivery) :=
  decide (y.deal=x.lights.deal → y.what.forKey=x.lights.key → y.what.giver=x.lights.debtor)

theorem attributed_iff (x y) : attributed x y=true ↔
    (y.deal=x.lights.deal → y.what.forKey=x.lights.key → y.what.giver=x.lights.debtor) := by
  rw [attributed,decide_eq_true_eq]

def physical (x : Case) :=
  let i := x.file.breach
  let b := i.debt
  b.object==Object.service x.site && b.basis==Ground.agreement &&
  b.conduct==Mode.doAct && decide (0<b.units) && i.kind==Breach.defective &&
  x.lights==counterpart b x.lights.key x.site && x.lights.key != b.key &&
  x.loss.id != x.lights.key && x.loss.atTime==i.event &&
  Trace.ordered x.installed && EventKeys.disjoint (x.patrol.map Row.event) x.installed &&
  decide (volume x.lights x.hearing x.installed≤1) && x.installed.all (attributed x)

def Physical (x : Case) :=
  let i := x.file.breach
  let b := i.debt
  b.object=.service x.site ∧ b.basis=.agreement ∧ b.conduct=.doAct ∧
  0<b.units ∧ i.kind=.defective ∧ x.lights=counterpart b x.lights.key x.site ∧
  x.lights.key≠b.key ∧ x.loss.id≠x.lights.key ∧ x.loss.atTime=i.event ∧
  Trace.Admissible x.installed ∧
  (∀ r∈x.patrol,∀ u∈x.installed,r.event.uid≠u.uid) ∧
  volume x.lights x.hearing x.installed≤1 ∧
  ∀ y∈x.installed,y.deal=x.lights.deal → y.what.forKey=x.lights.key → y.what.giver=x.lights.debtor

theorem setting (x) : physical x=true ↔ Physical x := by
  simp [physical,Physical,Trace.ordered_iff,EventKeys.disjoint_iff,List.mem_map,and_assoc,List.all_eq_true,attributed_iff]

def confirmed (x : Case) :=
  let a := x.findings
  a.guarding==x.file.breach && a.lamps==x.lights && a.promised==x.due &&
    a.lost==x.loss && x.loss.atTime.through a.date && a.date.through x.hearing &&
    Fault.resolve .business .text x.file x.hearing==Fault.Result.culpable &&
    (Actors.Tasks.Cause.damages .separate x.jobs x.file x.hearing x.patrol x.loss).isSome

def Finding (x : Case) :=
  let a := x.findings
  a.guarding=x.file.breach ∧ a.lamps=x.lights ∧ a.promised=x.due ∧
    a.lost=x.loss ∧ x.loss.atTime.through a.date=true ∧ a.date.through x.hearing=true ∧
    Fault.resolve .business .text x.file x.hearing=.culpable ∧
    ∃ b,Actors.Tasks.Cause.damages .separate x.jobs x.file x.hearing x.patrol x.loss=some b

theorem examined (x) : confirmed x=true ↔ Finding x := by
  have w (o : Option Bond) : o.isSome=true ↔ ∃ b,o=some b := by cases o <;> simp
  simp [confirmed,Finding,w,and_assoc]

def absence (x : Case) :=
  x.due.earlier x.file.breach.event && volume x.lights x.file.breach.event x.installed==0
def facts (x : Case) : Facts :=
  ⟨true,absence x && x.findings.causal,x.findings.blame,false,false,false,false,true⟩
def dossier (x : Case) : Hearing :=
  ⟨x.file,x.loss,⟨x.file.breach,x.loss,x.findings.date,facts x,.no,.no,none⟩,x.hearing⟩
def rule : Policy := ⟨.objective,.corresponding⟩

def result (x : Case) :=
  if physical x && confirmed x then hear rule (dossier x) else []

theorem offer (x e q) : (e,q)∈result x ↔
    Physical x ∧ Finding x ∧ Witness (dossier x) e ∧
    powers rule (byRisk (dossier x)) (facts x) e=q := by
  cases h : physical x <;> cases a : confirmed x <;>
    simp [result,h,a,←setting,←examined,authority]
  intro _;rfl

theorem noLight (x) : absence x=true ↔
    x.due.earlier x.file.breach.event=true ∧
    ∀ y∈x.installed,y.time.through x.file.breach.event=true → ¬Qualifies x.lights y := by
  have law (b : Bond) (t : Moment) (ys : Money.Payments) :
      volume b t ys=0 ↔ ∀ y∈ys,y.time.through t=true → ¬Qualifies b y := by
    induction ys with
    | nil => simp [volume]
    | cons y ys ih =>
      have add (a b : Nat) : a+b=0 ↔ a=0 ∧ b=0 := by omega
      simp only [volume,add,ih]
      rw [show (∀ u∈y::ys,u.time.through t=true → ¬Qualifies b u) ↔
        (y.time.through t=true → ¬Qualifies b y) ∧
        ∀ u∈ys,u.time.through t=true → ¬Qualifies b u from by
          constructor
          · exact fun h => ⟨h y (List.mem_cons_self ..),fun u j => h u (List.mem_cons_of_mem _ j)⟩
          rintro ⟨g,h⟩ u m
          rcases List.mem_cons.mp m with rfl|m
          · exact g
          exact h u m]
      have pos := fun (h : Qualifies b y) => h.2.2.2
      by_cases q : y.time.through t=true ∧ Qualifies b y
      · simp [q.1,(direct_iff ..).mpr q.2,q.2,Nat.ne_of_gt (pos q.2)]
      have n : y.time.through t=true → ¬Qualifies b y := fun k v => q ⟨k,v⟩
      simp [direct_iff,q];exact fun _ => n
  simp [absence,law]

theorem jointCause (x e q) (h : (e,q)∈result x) :
    q.jointAct=.must ↔
    (x.due.earlier x.file.breach.event=true ∧
      ∀ y∈x.installed,y.time.through x.file.breach.event=true → ¬Qualifies x.lights y) ∧
    x.findings.causal=true ∧ e.breach=true := by
  obtain ⟨_,_,_,rfl⟩ := (offer ..).mp h
  simp [mixed,facts,rule,noLight,and_assoc]

end Dogma.Redress.Shared.Division.Lamps
