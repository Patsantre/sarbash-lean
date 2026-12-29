import Dogma.FormerPortionRecord
import Dogma.Unilateral







set_option autoImplicit false

namespace Dogma.FormerAccrual
open Personal.Amend.FormerRate Personal.Amend.FormerRate.Period
open Personal.Amend.FormerRate.Period.Portions
open Obligations.Surety (Component)




inductive Act where
  | mutual (creditor debtor : Bool)
  | single (v : Unilateral.Reading) (q : Unilateral.Question)
      (notices : List (Item Unilateral.Notice)) (lag : Nat) (reasonable : Bool)

structure Extra where
  penalty : Nat := 0
  loss : Nat := 0
  costs : Nat := 0
  deriving DecidableEq, Repr

structure File where
  terms : Agreement
  edit : Edit
  act : Act

  originalExtra : Extra := {}
  revisedExtra : Extra := {}
  otherCover : Component → Bool := fun _ => false

def File.loan (f : File) := f.terms.loan
def File.old (f : File) := (book f.terms).original
def File.new (f : File) := f.edit.text
def File.day (f : File) := f.edit.row.version.day

def tied (f : File) (q : Unilateral.Question) :=
  q.c.deal = f.loan.link.loan ∧ q.act = .alter ∧
   ((q.c.first.id = f.loan.link.creditor ∧ q.c.second.id = f.loan.link.debtor) ∨
    (q.c.first.id = f.loan.link.debtor ∧ q.c.second.id = f.loan.link.creditor))
instance (f : File) (q : Unilateral.Question) : Decidable (tied f q) := by
  unfold tied
  infer_instance

def authorises (f : File) : Bool :=
  match f.act with
  | .mutual c d => c && d
  | .single v q ns lag good =>
    decide (tied f q) && Unilateral.exercise v q
      (ns.filter (fun e => e.uid == f.edit.row.version.key)) lag good ⟨f.day,0⟩

def Authority (f : File) : Prop :=
  match f.act with
  | .mutual c d => c = true ∧ d = true
  | .single v q ns lag good =>
    tied f q ∧ (∃ g, Unilateral.Power v q g) ∧ good = true ∧
      ∃ e ∈ ns, e.uid = f.edit.row.version.key ∧ e.deal = q.c.deal ∧
        e.what = Unilateral.required q ∧
        (q.prior = false ∨ e.time.earlier ⟨f.day,0⟩ = true) ∧
        (Unilateral.matures e.time lag).through ⟨f.day,0⟩ = true

theorem authority_iff (f : File) : authorises f = true ↔ Authority f := by
  unfold authorises Authority
  cases f.act <;> simp [Unilateral.exercise_iff, List.mem_filter, and_assoc]



def Calendar (f : File) :=
  f.old.edition.day ≤ f.old.firstDay ∧ f.old.firstDay ≤ f.old.edition.price.due ∧
  f.new.firstDay ≤ f.new.edition.price.due ∧
  (f.day ≤ f.new.firstDay ∨
    (f.new.firstDay = f.old.firstDay ∧ f.day ≤ f.old.edition.price.due ∧
     f.new.edition.price.principal = f.old.edition.price.principal))

instance (f : File) : Decidable (Calendar f) := by unfold Calendar; infer_instance



def registered (f : File) :=
  Personal.Amend.Chain.initial f.loan.file && !f.loan.advance.explicit &&
    f.loan.first.key != f.edit.row.version.key &&
    valid f.loan f.loan.first.day (bare f.edit).row && decide (Calendar f)

def RecordOK (f : File) :=
  Opening f.loan ∧ f.loan.advance.explicit = false ∧
  f.loan.first.key ≠ f.edit.row.version.key ∧
  f.edit.row.link = f.loan.link ∧ f.loan.first.day < f.day ∧ f.day ≤ f.loan.cut ∧
  f.day ≤ f.new.edition.price.due ∧ 0 < f.new.edition.price.principal ∧ Calendar f

theorem registered_iff (f : File) : registered f = true ↔ RecordOK f := by
  simp [registered, opening_iff, valid_iff, Valid, bare, RecordOK, File.new,
    File.day, Edit.text, and_assoc]



def debtor (f : File) : Option Text :=
  if registered f then some (if authorises f then f.new else f.old) else none

theorem debtor_iff (f : File) (t : Text) :
    debtor f = some t ↔ RecordOK f ∧
      ((Authority f ∧ t = f.new) ∨ (¬ Authority f ∧ t = f.old)) := by
  simp only [debtor, ← registered_iff, ← authority_iff]
  cases registered f <;> cases authorises f <;> simp [eq_comm]

theorem freedom_iff (f : File) :
    debtor f = some f.new ↔ RecordOK f ∧ Authority f := by
  rw [debtor_iff]
  constructor
  · rintro ⟨r,h|h⟩
    · exact ⟨r,h.1⟩
    · exact (r.2.2.1 (congrArg (fun t : Text => t.edition.key) h.2.symm)).elim
  · exact fun h => ⟨h.1,.inl ⟨h.2,rfl⟩⟩



def past (f : File) (u : Nat) := min u f.day - f.new.firstDay
def future (f : File) (u : Nat) :=
  min u f.new.edition.price.due - max f.day f.new.firstDay

theorem days (f : File) (u : Nat) (r : RecordOK f) :
    past f u + future f u = min u f.new.edition.price.due - f.new.firstDay := by
  have h : f.day ≤ f.new.edition.price.due := r.2.2.2.2.2.2.1
  unfold past future
  omega

def daily (t : Text) := t.edition.price.principal * t.edition.price.percent
def oldAt (f : File) (u : Nat) :=
  daily f.old * (min u f.old.edition.price.due - f.old.firstDay)
def newAt (f : File) (u : Nat) :=
  daily f.old * past f u + daily f.new * future f u

def attach (t : Text) (i : Nat) (x : Extra) : Personal.Volume.Claim :=
  {t.parts with interest := i, clause := x.penalty, provenLoss := x.loss, suitCosts := x.costs}

def prior (f : File) := attach f.old f.old.parts.interest f.originalExtra
def offered (f : File) :=
  attach f.new (newAt f f.new.edition.price.due) f.revisedExtra

theorem period (f : File) (h : f.day ≤ f.new.firstDay) :
    (offered f).interest = f.new.parts.interest := by
  change daily f.old * past f _ + daily f.new * future f _ = daily f.new * f.new.days
  have z : past f f.new.edition.price.due = 0 := by unfold past; omega
  rw [z,Nat.mul_zero,Nat.zero_add]
  simp [future,Text.days,Nat.max_eq_right h]

theorem at_maturity (f : File) (u : Nat) (hold : f.old.edition.price.due ≤ u)
    (hnew : f.new.edition.price.due ≤ u) (r : RecordOK f) :
    oldAt f u = (prior f).interest ∧ newAt f u = (offered f).interest := by
  have h : f.day ≤ f.new.edition.price.due := r.2.2.2.2.2.2.1
  simp only [oldAt,prior,offered,attach,newAt,past,future,Nat.min_eq_right hold,
    Nat.min_eq_right hnew,Nat.min_eq_right h,Nat.min_eq_right (Nat.le_trans h hnew),
    Nat.min_self]
  exact ⟨rfl,trivial⟩

def covers (f : File) : Component → Bool
  | .principal => decide (f.terms.portion ≠ .interest)
  | .interest => decide (f.terms.portion ≠ .before .principal)
  | c => f.otherCover c

def before (f : File) := Personal.Volume.slice (prior f) (covers f)
def after (f : File) := Personal.Volume.slice (offered f) (covers f)



def Growth (f : File) (c : Component) :=
  price f.terms (before f c) < price f.terms (after f c)

def rises (f : File) :=
  ([Component.principal,.interest,.penalty,.damages,.courtCosts]).any
    fun c => decide (price f.terms (before f c) < price f.terms (after f c))

theorem rises_iff (f : File) : rises f = true ↔ ∃ c, Growth f c := by
  simp only [rises,List.any_eq_true,decide_eq_true_eq]
  exact ⟨fun ⟨c,_,h⟩ => ⟨c,h⟩,fun ⟨c,h⟩ => ⟨c,by cases c <;> simp,h⟩⟩

theorem interest_bridge (f : File) (h : f.day ≤ f.new.firstDay)
    (i : f.terms.portion = .interest) :
    before f .interest = accepted f.terms f.old ∧
    after f .interest = accepted f.terms f.new := by
  simp only [(interest _ f.old i).1,(interest _ f.new i).1,before,after,
    Personal.Volume.slice,Personal.Volume.net]
  have c : covers f .interest = true := by simp [covers,i]
  simp only [c,if_true,period f h]
  exact ⟨rfl,rfl⟩

end Dogma.FormerAccrual
