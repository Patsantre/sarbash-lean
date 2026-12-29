import Dogma.ConditionWindow
import Dogma.LoanCondition




set_option autoImplicit false
namespace Dogma.Conditions.Stages

inductive Stage where | regular | protective
  deriving Repr, DecidableEq




inductive Trigger where
  | invoice (sent : Bool)
  | ballot (voter : Person) (vote : Key) (cast : Bool)
  | action (actor : Person) (kind : Key) (done : Bool)
  | other (event : Key)
  | callOnLoss (event : Key)
  deriving Repr, DecidableEq

structure Subject where
  debt : Bond
  stage : Stage
  change : Change
  cause : Trigger
  deriving Repr, DecidableEq

structure Clause extends Subject where
  signed : Moment
  last : Moment
  deriving Repr, DecidableEq



structure Rule where
  article : Key
  scope : Subject
  first : Moment
  last : Moment
  deriving Repr, DecidableEq

structure File where
  text : Clause
  signatures : List (Person × Clause)
  citizen : Bool
  mortgage : Bool
  rules : List Rule

  complete : List (Clause × Moment)
  deriving Repr, DecidableEq

def fits (a : Clause) : Bool :=
  match a.cause with
  | .invoice _ => monetary a.debt
  | .ballot p _ _ | .action p _ _ => p == a.debt.debtor || p == a.debt.creditor
  | .other _ => true
  | .callOnLoss _ => monetary a.debt && a.change == .use

def Fits (a : Clause) : Prop :=
  match a.cause with
  | .invoice _ => monetary a.debt = true
  | .ballot p _ _ | .action p _ _ => p = a.debt.debtor ∨ p = a.debt.creditor
  | .other _ => True
  | .callOnLoss _ => monetary a.debt = true ∧ a.change = .use

theorem fits_iff (a) : fits a = true ↔ Fits a := by
  cases h : a.cause <;> simp [fits, Fits, h]

def signed (f : File) :=
  let a := f.text
  a.debt.basis == .agreement && a.debt.debtor != a.debt.creditor &&
    decide (0 < a.debt.units) && a.signed.through a.last && fits a &&
    decide ((a.debt.debtor,a) ∈ f.signatures) && decide ((a.debt.creditor,a) ∈ f.signatures)

def Agreed (f : File) : Prop :=
  let a := f.text
  a.debt.basis = .agreement ∧ a.debt.debtor ≠ a.debt.creditor ∧ 0 < a.debt.units ∧
    a.signed.through a.last = true ∧ Fits a ∧
    (a.debt.debtor,a) ∈ f.signatures ∧ (a.debt.creditor,a) ∈ f.signatures

theorem signed_iff (f) : signed f = true ↔ Agreed f := by
  simp [signed, Agreed, fits_iff, and_assoc]



def cite (v : Source) (c : Change) : Option Source :=
  if covered .quotation c then some .quotation
  else if covered v c then some .commentary else none

def Listed (c : Change) := c = .duty ∨ c = .use ∨ c = .alter ∨ c = .endRight

def Cited (v : Source) (c : Change) (s : Source) : Prop :=
  (s = .quotation ∧ Listed c) ∨
  (s = .commentary ∧ v = .commentary ∧ (c = .create ∨ c = .endDeal))

theorem citation (v c s) : cite v c = some s ↔ Cited v c s := by
  cases v <;> cases c <;> cases s <;> simp [cite, catalogue, Cited, Listed]

theorem silence (v c) : cite v c = none ↔
    v = .quotation ∧ (c = .create ∨ c = .endDeal) := by
  cases v <;> cases c <;> decide

inductive Bar where | art340p2 | additional (article : Key)
  deriving Repr, DecidableEq

def applies (a : Clause) (t : Moment) (r : Rule) :=
  r.scope == a.toSubject && t.inside r.first r.last

def Applies (a : Clause) (t : Moment) (r : Rule) :=
  r.scope = a.toSubject ∧ r.first.through t = true ∧ t.through r.last = true

theorem applies_iff (a t r) : applies a t r = true ↔ Applies a t r := by
  simp [applies, Applies, Moment.inside]

def onLoss : Trigger → Bool
  | .callOnLoss _ => true
  | _ => false


def mortgageBar (f : File) :=
  challenged ⟨f.citizen, f.mortgage, onLoss f.text.cause, 0, 0⟩

def Mortgage (f : File) : Prop :=
  f.citizen = true ∧ f.mortgage = true ∧ ∃ k, f.text.cause = .callOnLoss k

theorem mortgage_iff (f) : mortgageBar f = true ↔ Mortgage f := by
  cases h : f.text.cause <;> simp [mortgageBar, defect, Mortgage, h, onLoss]

def bars (f : File) (t : Moment) : List Bar :=
  (if mortgageBar f then [.art340p2] else []) ++
  (f.rules.filter (applies f.text t)).map (fun r => .additional r.article)

def Blocks (f : File) (t : Moment) (b : Bar) :=
  (b = .art340p2 ∧ Mortgage f) ∨
    ∃ r ∈ f.rules, Applies f.text t r ∧ b = .additional r.article

theorem reason (f t b) : b ∈ bars f t ↔ Blocks f t b := by
  by_cases h : Mortgage f <;>
    simp [bars, Joint.append, mortgage_iff, h, Blocks, List.mem_map, List.mem_filter, applies_iff,
      and_assoc, eq_comm (a := b)]

def restriction (f : File) (t : Moment) : Evidence :=
  if (bars f t).isEmpty then
    if (f.text,t) ∈ f.complete then .no else .unknown
  else .yes

def Clear (f : File) (t : Moment) : Prop :=
  (f.text,t) ∈ f.complete ∧ ¬ Mortgage f ∧ ∀ r ∈ f.rules, ¬ Applies f.text t r

theorem empty_iff (f t) : (bars f t).isEmpty = true ↔
    ¬ Mortgage f ∧ ∀ r ∈ f.rules, ¬ Applies f.text t r := by
  have zero (l : List Bar) : l.isEmpty = true ↔ ∀ b, b ∉ l := by
    cases l with
    | nil => simp [List.isEmpty]
    | cons a l => exact iff_of_false (by simp [List.isEmpty]) (fun h => h a (List.mem_cons_self ..))
  rw [zero]
  simp only [reason, Blocks]
  constructor
  · intro h
    exact ⟨fun m => h .art340p2 (.inl ⟨rfl,m⟩),
      fun r hr a => h _ (.inr ⟨r,hr,a,rfl⟩)⟩
  · rintro ⟨no,all⟩ _ (⟨_,m⟩ | ⟨r,hr,a,_⟩)
    · exact no m
    · exact all r hr a

theorem absent (f t) : restriction f t = .no ↔ Clear f t := by
  unfold Clear
  rw [← empty_iff]
  by_cases h : (f.text,t) ∈ f.complete <;> cases a : (bars f t).isEmpty <;>
    simp [restriction, h, a]

theorem present (f t) : restriction f t = .yes ↔ ∃ b, Blocks f t b := by
  simp only [← reason, restriction]
  cases bars f t with
  | nil => simp [List.isEmpty]; split <;> simp
  | cons b l => exact iff_of_true rfl ⟨b,List.mem_cons_self ..⟩

theorem incomplete (f t) : restriction f t = .unknown ↔
    (f.text,t) ∉ f.complete ∧ ¬ ∃ b, Blocks f t b := by
  rw [← present]
  unfold restriction
  split <;> simp_all



inductive Decision where
  | unconfirmed | barred | silent | incomplete | admitted (bySource : Source)
  deriving Repr, DecidableEq

def agree (v : Source) (f : File) : Decision :=
  if signed f then
    let limit := restriction f f.text.signed
    if limit == .yes then .barred
    else match cite v f.text.change with
      | none => .silent
      | some s => if limit == .no then .admitted s else .incomplete
  else .unconfirmed

def Admission (v : Source) (f : File) (s : Source) :=
  Agreed f ∧ Cited v f.text.change s ∧ Clear f f.text.signed

theorem agreement (v f s) : agree v f = .admitted s ↔ Admission v f s := by
  simp only [Admission, ← signed_iff, ← citation, ← absent]
  cases h : signed f <;> cases c : cite v f.text.change <;>
    cases r : restriction f f.text.signed <;> simp [agree, h, c, r]

theorem veto (v f) : agree v f = .barred ↔ Agreed f ∧ ∃ b, Blocks f f.text.signed b := by
  rw [← signed_iff, ← present]
  cases h : signed f <;> cases c : cite v f.text.change <;>
    cases r : restriction f f.text.signed <;> simp [agree, h, c, r]

theorem omitted (v f) : agree v f = .silent ↔
    Agreed f ∧ ¬ (∃ b, Blocks f f.text.signed b) ∧
      v = .quotation ∧ (f.text.change = .create ∨ f.text.change = .endDeal) := by
  rw [← signed_iff, ← present, ← silence]
  cases h : signed f <;> cases c : cite v f.text.change <;>
    cases r : restriction f f.text.signed <;> simp [agree, h, c, r]

theorem unsigned (v f) : agree v f = .unconfirmed ↔ ¬ Agreed f := by
  rw [← signed_iff]
  cases h : signed f <;> cases c : cite v f.text.change <;>
    cases r : restriction f f.text.signed <;> simp [agree, h, c, r]

theorem pending (v f) : agree v f = .incomplete ↔
    Agreed f ∧ (∃ s, Cited v f.text.change s) ∧ restriction f f.text.signed = .unknown := by
  simp only [← signed_iff, ← citation]
  have ok : restriction f f.text.signed ≠ .conflict := by
    unfold restriction
    split
    · split <;> decide
    · decide
  cases h : signed f <;> cases c : cite v f.text.change <;>
    cases r : restriction f f.text.signed <;> simp [agree, h, c, r] at ok ⊢

end Dogma.Conditions.Stages
