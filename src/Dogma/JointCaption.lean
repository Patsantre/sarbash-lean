import Dogma.JointPrincipal




set_option autoImplicit false
namespace Dogma.Personal.Routes.JointPrincipal.Caption
open Promise Choice Tape
open Obligations.Surety (Component)

structure File where
  cover : Cover
  packet : Packet
  component : Component
  additional : Nat
  special : Evidence

def File.columns (f : File) : Case := ⟨f.cover,f.packet,f.additional,f.special⟩
def File.due (f : File) := f.columns.due
def File.supplement (f : File) : Packet :=
  {f.packet with debt:={f.packet.debt with component:=f.component,due:=f.additional}}

structure Opening (f : File) : Prop where
  unique : f.component ≠ .principal
  written : contract f.cover.guaranty.formation=true
  route : f.cover.guaranty.route=.solidary
  noException : f.special=.no
  defaultAt : f.packet.debt.file.defaultAt=some f.packet.due
  capital : f.packet.debt.component=.principal
  separate : f.cover.guaranty.id≠f.packet.debt.principal.key
  positive : 0<f.packet.debt.due
  accrued : 0<f.additional
  main : Within f.cover f.packet.debt f.packet.cut
  extra : Within f.cover f.supplement.debt f.packet.cut
  funds : ∀ n, f.cover.guaranty.totalPaymentLimit=some n →
    f.cover.spent+f.due.total≤n

def ready (f : File) :=
  f.component != .principal && contract f.cover.guaranty.formation && f.cover.guaranty.route==.solidary &&
  f.special==.no && f.packet.debt.file.defaultAt==some f.packet.due &&
  f.packet.debt.component==.principal && f.cover.guaranty.id != f.packet.debt.principal.key &&
  decide (0<f.packet.debt.due) && decide (0<f.additional) &&
  eligible (prepare f.cover f.packet.debt f.packet.cut) &&
  eligible (prepare f.cover f.supplement.debt f.packet.cut) && funded f.columns

theorem ready_iff (f) : ready f=true ↔ Opening f := by
  have fuel : funded f.columns=true ↔ ∀ n, f.cover.guaranty.totalPaymentLimit=some n →
      f.cover.spent+f.due.total≤n := by
    unfold funded
    change (f.cover.guaranty.totalPaymentLimit.all fun n => decide (f.cover.spent+f.due.total≤n)) = true ↔ _
    cases h : f.cover.guaranty.totalPaymentLimit <;> simp [h,Option.all]
  simp only [ready,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq,
    within_iff,fuel,and_assoc]
  exact ⟨fun ⟨u,a,b,c,d,e,g,h,i,j,k,l⟩ => ⟨u,a,b,c,d,e,g,h,i,j,k,l⟩,
    fun ⟨u,a,b,c,d,e,g,h,i,j,k,l⟩ => ⟨u,a,b,c,d,e,g,h,i,j,k,l⟩⟩


theorem initial (f) (h : Opening f) :
    written f.cover f.packet .uncovered f.special=some [(.regular,some f.due.capital)] ∧
    written f.cover f.supplement .uncovered f.special=some [(.regular,some f.due.interest)] := by
  have enough (x : DebtBalance) (le : x.due ≤ f.due.total) :
      amount (prepare f.cover x f.packet.cut) x.due = x.due := by
    cases v : f.cover.guaranty.totalPaymentLimit with
    | none => simp [amount,prepare,v]
    | some n =>
      have u := h.funds n v
      simp [amount,prepare,v]; omega
  have pay (x : DebtBalance) (w : Within f.cover x f.packet.cut)
      (pos : 0<x.due) (le : x.due≤f.due.total) :
      dueNow .regular .uncovered f.cover {f.packet with debt:=x}=some x.due := by
    rw [first]
    change ∃ u, recover f.cover x f.packet.cut=some u ∧ u.qty=x.due
    refine ⟨_,(recover_iff ..).mpr ⟨w,?_,rfl⟩,enough x le⟩
    rwa [enough x le]
  have a := pay _ h.main h.positive (Nat.le_add_right _ _)
  have b := pay _ h.extra h.accrued (Nat.le_add_left _ _)
  have sep : f.cover.guaranty.id≠f.packet.debt.file.debt.key := by
    rw [← h.main.2.2.2.2.2.1]; exact h.separate
  have choices : f.special.options=[false] := by rw [h.noException];rfl
  change dueNow .regular .uncovered f.cover f.packet=some _ at a
  change dueNow .regular .uncovered f.cover f.supplement=some _ at b
  have good (k : Packet) (d : k.debt.file.defaultAt=some k.due)
      (e : f.cover.guaranty.id≠k.debt.file.debt.key)
      (g : f.cover.guaranty.id≠k.debt.principal.key) :
      written f.cover k .uncovered f.special=some [(.regular,dueNow .regular .uncovered f.cover k)] := by
    simp [written,choices,h.written,h.route,d,e,g,Choice.choose]
  rw [good f.packet h.defaultAt sep h.separate,good f.supplement h.defaultAt sep h.separate,a,b]
  exact ⟨rfl,rfl⟩


theorem titles (f) (h : Opening f) :
    (title f.columns .debtor).key ≠ (title f.columns .surety).key ∧
    (title f.columns .debtor).debtor ≠ (title f.columns .surety).debtor ∧
    (title f.columns .debtor).creditor = (title f.columns .surety).creditor ∧
    (title f.columns .surety).basis=.accessory ∧
    ∀ s, (title f.columns s).object=.money f.packet.debt.currency ∧ (title f.columns s).conduct=.doAct := by
  obtain ⟨fo,_,_,_,_,b,_,_,m,d,c,_⟩ := h.main
  refine ⟨Ne.symm h.separate,?_,?_,rfl,?_⟩
  · simp only [title,File.columns,Case.due,b,d]; exact fo.1
  · simp only [title,File.columns,Case.due,b,c]
  intro s
  cases s
  · simp only [title,File.columns,Case.due,b];exact ⟨(m h.capital).2.1,(m h.capital).1⟩
  exact ⟨rfl,rfl⟩


structure Named where
  second : Component
  row : Row

def seen (t : Moment) (es : List Named) := es.filter fun e => e.row.time.through t
def lines (es : List Named) := es.map Named.row

def audit (f : File) (t : Moment) (es : List Named) :=
  ready f && f.packet.cut.through t && Trace.ordered (lines es) &&
    Trace.ordered (receipts (lines es)) &&
    (lines es).all (checkRow f.columns) && es.all fun e => e.second == f.component

structure Admitted (f : File) (t : Moment) (es : List Named) : Prop where
  opening : Opening f
  cut : f.packet.cut.through t=true
  order : Trace.Admissible (lines es)
  refs : Trace.Admissible (receipts (lines es))
  rows : ∀ e∈lines es, Documented f.columns e
  kind : ∀ e∈es, e.second=f.component

theorem audit_iff (f t es) : audit f t es=true ↔ Admitted f t es := by
  have row (e) : checkRow f.columns e=true ↔ Documented f.columns e := by
    simp [checkRow,Documented,directed_iff,and_assoc]
  simp only [audit,Bool.and_eq_true,ready_iff,Trace.ordered_iff,List.all_eq_true,row,
    beq_iff_eq,and_assoc]
  exact ⟨fun ⟨a,b,c,d,e,g⟩ => ⟨a,b,c,d,e,g⟩,fun ⟨a,b,c,d,e,g⟩ => ⟨a,b,c,d,e,g⟩⟩

def evaluate (f : File) (t : Moment) (es : List Named) : Option State :=
  let xs := seen t es
  if audit f t xs then play (beginAt f.columns) (lines xs) else none

def Allowed (f : File) (t : Moment) (es : List Named) (w : State) :=
  Admitted f t (seen t es) ∧ Path (beginAt f.columns) (lines (seen t es)) w

theorem evaluate_iff (f t es w) : evaluate f t es=some w ↔ Allowed f t es w := by
  have h : Covered (beginAt f.columns) := ⟨Nat.le_refl _,Nat.le_refl _⟩
  cases a : audit f t (seen t es) <;> simp [evaluate,Allowed,← audit_iff,a,play_iff h]

theorem checked {f t es z} (h : evaluate f t es = some z) :
    f.component ≠ .principal ∧ f.cover.guaranty.covers f.component = true ∧
    (∀ e ∈ seen t es, e.second = f.component) := by
  have a := ((evaluate_iff ..).mp h).1
  exact ⟨a.opening.unique,a.opening.extra.2.2.2.2.2.2.2.1,a.kind⟩

end Dogma.Personal.Routes.JointPrincipal.Caption
