import Dogma.HelperBasis
import Dogma.OfferOutcome



set_option autoImplicit false
namespace Dogma.Foreign.HelperBasis
open Actor



def help (f : File) : List Assistance :=
  match f.exhibit with
  | some x@⟨_,_,.fertilizer p⟩ =>
    if unasked f x && care f.frame p then
      [⟨p.neighbour,p.buyer,p.knowsFirmIntention,care f.frame p,p.ownRisk,.unknown⟩]
    else []
  | _ => []

def dangers (f : File) (s : EndPoint) : List Threat :=
  match f.exhibit with
  | some x@⟨_,_,.securedCredit owner l⟩ =>
    if unasked f x && owner == f.frame.principal.debtor && f.due.through l.defaultAt then
      [leaseRisk l f.frame s]
    else []
  | _ => []

def tender (f : File) (s : EndPoint) : Tender :=
  {plain f with assistance := help f, threats := dangers f s}

theorem gesture (f s) :
    (∃ a ∈ (tender f s).assistance, Gesture f.frame a) ↔ Justified f s .forBuyer := by
  rw [← interest_iff]
  cases e : f.exhibit with
  | none => simp [tender, help, interest, e]
  | some x =>
    obtain ⟨b,o,story⟩ := x
    cases story with
    | fertilizer p =>
      cases u : unasked f ⟨b,o,.fertilizer p⟩ <;> cases g : care f.frame p <;>
        simp [tender, help, interest, e, u, identify, g, Gesture]
      obtain ⟨a,_,c,_,_,_,_,_,d,y⟩ := (care_iff ..).mp g
      simp [a,c,d,y]
    | housing h =>
      simp [tender, help, interest, e, identify]
      split <;> simp_all
    | securedCredit owner l =>
      simp [tender, help, interest, e, identify]
      split <;> simp_all

theorem loss (f s) :
    (∃ a ∈ (tender f s).threats, Danger f.frame a) ↔ Justified f s .keepLease := by
  rw [← interest_iff]
  cases e : f.exhibit with
  | none => simp [tender, dangers, interest, e]
  | some x =>
    obtain ⟨b,o,story⟩ := x
    cases story with
    | fertilizer p =>
      simp [tender, dangers, interest, e, identify]
      split <;> simp_all
    | housing h =>
      simp [tender, dangers, interest, e, identify]
      split <;> simp_all
    | securedCredit owner l =>
      cases u : unasked f ⟨b,o,.securedCredit owner l⟩ <;>
        cases d : f.due.through l.defaultAt <;>
        by_cases eq : owner = f.frame.principal.debtor <;>
        (try rw [eq] at u) <;>
        cases risk : leased l f.frame s <;>
        simp [tender, dangers, interest, e, u, identify, d, eq,
          ← danger_iff, source, ← leased_iff, risk]




def Grounded (v : Reading) (f : File) (s : EndPoint) : Reason → Prop
  | .order => Commissioned f.frame
  | .overdue => ¬Commissioned f.frame ∧ Arrears (plain f)
  | .loss => Justified f s .keepLease
  | .management => v = .examples ∧ Justified f s .forBuyer

theorem reason_iff (v f s a) :
    a ∈ grounds v (tender f s) ↔ Grounded v f s a := by
  rw [grounds_iff]
  cases a with
  | order | overdue => rfl
  | loss =>
    change (¬Commissioned f.frame ∧ ∃ h ∈ (tender f s).threats, Danger f.frame h) ↔ _
    rw [loss]
    exact ⟨And.right, fun h => ⟨h.2.1,h⟩⟩
  | management =>
    change (¬Commissioned f.frame ∧ v = .examples ∧
      ∃ h ∈ (tender f s).assistance, Gesture f.frame h) ↔ _
    rw [gesture]
    exact ⟨And.right, fun h => ⟨h.2.2.1,h⟩⟩

def reason : Interest → Reason
  | .forBuyer => .management
  | .keepHome => .overdue
  | .keepLease => .loss

theorem each_reason (f s k) (h : Justified f s k) :
    ¬Commissioned f.frame ∧ reason k ∈ grounds .examples (tender f s) := by
  refine ⟨h.2.1, (reason_iff ..).mpr ?_⟩
  cases k with
  | forBuyer => exact ⟨rfl,h⟩
  | keepHome => exact ⟨h.2.1,housing_delay f s h⟩
  | keepLease => exact h



def TextBasis (v : Reading) (f : File) (s : EndPoint) : Prop :=
  Commissioned f.frame ∨
  (¬Commissioned f.frame ∧ (Arrears (plain f) ∨ Justified f s .keepLease)) ∨
  (v = .examples ∧ ∃ k, Justified f s k)

theorem bases_iff (v f s) :
    (∃ a, Cause v (tender f s) a) ↔ TextBasis v f s := by
  simp only [← grounds_iff]
  constructor
  · rintro ⟨a,ha⟩
    have q := (reason_iff ..).mp ha
    cases a with
    | order => exact Or.inl q
    | overdue => exact Or.inr (Or.inl ⟨q.1,Or.inl q.2⟩)
    | loss => exact Or.inr (Or.inl ⟨q.2.1,Or.inr q⟩)
    | management => exact Or.inr (Or.inr ⟨q.1,.forBuyer,q.2⟩)
  · rintro (q|⟨n,d|r⟩|⟨rfl,k,h⟩)
    · exact ⟨.order,(reason_iff ..).mpr q⟩
    · exact ⟨.overdue,(reason_iff ..).mpr ⟨n,d⟩⟩
    · exact ⟨.loss,(reason_iff ..).mpr r⟩
    · exact ⟨reason k,(each_reason f s k h).2⟩

theorem duty_iff (v f s) (w : Within f) :
    must v (tender f s) = true ↔ f.personal = [] ∧ TextBasis v f s := by
  rw [required_iff, bases_iff]
  obtain ⟨_,_,o,d,_,_,_,u,_,a⟩ := w
  exact ⟨fun h => ⟨h.1.2.2.2.1,h.2⟩,fun h => ⟨⟨o,d,a,h.1,Or.inl u⟩,h.2⟩⟩


theorem difference_iff (f s) (w : Within f) :
    (must .examples (tender f s) = true ∧ must .listed (tender f s) = false) ↔
    f.personal = [] ∧ Justified f s .forBuyer ∧ ¬Arrears (plain f) := by
  have ne (k j) (h : Justified f s k) (q : Justified f s j) : k = j :=
    Option.some.inj (((interest_iff ..).mpr h).symm.trans ((interest_iff ..).mpr q))
  rw [← Bool.not_eq_true, duty_iff _ _ _ w, duty_iff _ _ _ w]
  constructor
  · rintro ⟨⟨p,b|v|⟨_,k,h⟩⟩,no⟩
    · exact (no ⟨p,Or.inl b⟩).elim
    · exact (no ⟨p,Or.inr (Or.inl v)⟩).elim
    · have a : ¬ Arrears (plain f) := fun x => no ⟨p,Or.inr (Or.inl ⟨h.2.1,Or.inl x⟩)⟩
      cases k with
      | forBuyer => exact ⟨p,h,a⟩
      | keepHome => exact (a (housing_delay f s h)).elim
      | keepLease => exact (no ⟨p,Or.inr (Or.inl ⟨h.2.1,Or.inr h⟩)⟩).elim
  · rintro ⟨p,h,a⟩
    refine ⟨⟨p,Or.inr (Or.inr ⟨rfl,_,h⟩)⟩,?_⟩
    rintro ⟨_,b|⟨_,u|l⟩|⟨v,_⟩⟩
    · exact h.2.1 b
    · exact a u
    · cases ne _ _ h l
    · cases v


open PersonalOffer



inductive Modality where
  | required | mayDecline | prohibited | unresolved | outside
  deriving Repr, DecidableEq

def classify : List Choice → Modality
  | [.accept] => .required
  | [.accept,.decline] => .mayDecline
  | [.decline] => .prohibited
  | _ => .unresolved

def decision (v : Reading) (f : File) (s : EndPoint) :=
  if valid f then classify (options v (tender f s)) else Modality.outside

def Meaning (v : Reading) (f : File) (s : EndPoint) : Modality → Prop
  | .required => Within f ∧ f.personal = [] ∧ TextBasis v f s
  | .mayDecline => Within f ∧ f.personal ≠ []
  | .prohibited => False
  | .unresolved => Within f ∧ f.personal = [] ∧ ¬TextBasis v f s
  | .outside => ¬Within f

theorem scope_on_file (v f s) (w : Within f) :
    scope v (tender f s) = true ↔ TextBasis v f s ∨ f.personal ≠ [] := by
  rw [scope_iff, Established, bases_iff]
  have p : (∃ a,a ∈ (tender f s).selectPerson) ↔ f.personal ≠ [] := by
    change (∃ a,a ∈ f.personal) ↔ _
    cases f.personal <;> simp [exists_or]
  obtain ⟨i,j,o,d,_,_,_,u,_,a⟩ := w
  rw [p]
  exact ⟨fun q => q.2.2.2.2.2.2, fun h => ⟨i,j,o,d,a,Or.inl u,h⟩⟩

theorem decision_iff (v f s m) : decision v f s = m ↔ Meaning v f s m := by
  by_cases w : Within f
  · have sel : (tender f s).selectPerson.isEmpty = true ↔ f.personal = [] := by
      change f.personal.isEmpty = true ↔ _
      cases f.personal <;> simp [List.isEmpty]
    by_cases p : f.personal = [] <;> by_cases q : TextBasis v f s <;> cases m <;>
      simp [decision, valid_iff, w, options, scope_on_file v f s w, sel, p, q, classify, Meaning]
  · cases m <;> simp [decision, valid_iff, w, Meaning]

theorem no_ban (v f s) : decision v f s ≠ .prohibited :=
  fun h => (decision_iff ..).mp h

theorem unresolved_iff (v f s) (w : Within f) :
    decision v f s = .unresolved ↔ f.personal = [] ∧ grounds v (tender f s) = [] := by
  rw [decision_iff, Meaning, ← bases_iff]
  simp only [← grounds_iff]
  cases grounds v (tender f s) <;> simp [w,exists_or]

theorem personal_choice (v f s) (w : Within f) (src) (h : src ∈ f.personal) :
    decision v f s = .mayDecline ∧ must v (tender f s) = false ∧
    options v (tender f s) = [.accept,.decline] ∧ decision v f s ≠ .prohibited := by
  have p : f.personal ≠ [] := by intro e; simp [e] at h
  refine ⟨(decision_iff ..).mpr ⟨w,p⟩, personal v _ src h,
    (personalOptions v (tender f s) src h).mpr ?_, no_ban v f s⟩
  obtain ⟨i,j,o,d,_,_,_,u,_,a⟩ := w
  exact ⟨i,j,o,d,a,Or.inl u⟩



theorem three (f s k) (h : Justified f s k) :
    ¬Commissioned f.frame ∧ assess f s = .excludesInStrictSense k ∧
    reason k ∈ grounds .examples (tender f s) ∧
    (decision .examples f s = .required ↔ f.personal = []) ∧
    (must .examples (tender f s) = true ↔ f.personal = []) ∧
    (decision .examples f s = .mayDecline ↔ f.personal ≠ []) := by
  have a : TextBasis .examples f s := Or.inr (Or.inr ⟨rfl,k,h⟩)
  refine ⟨h.2.1,(strict_iff ..).mpr h,(each_reason f s k h).2,?_,?_,?_⟩
  · simp [decision_iff, Meaning, h.1, a]
  · simp [duty_iff _ _ _ h.1, a]
  · simp [decision_iff, Meaning, h.1]




theorem three_iff (f s k) :
    (assess f s = .excludesInStrictSense k ∧ decision .examples f s = .required) ↔
    Within f ∧ ¬Commissioned f.frame ∧ f.personal = [] ∧
    ((k = .forBuyer ∧ ∃ p, f.exhibit = some ⟨f.frame.principal,f.frame.proposal,.fertilizer p⟩ ∧
        ForBuyer f.frame p) ∨
     (k = .keepHome ∧ ∃ h, f.exhibit = some ⟨f.frame.principal,f.frame.proposal,.housing h⟩ ∧
        ForHome f h) ∨
     (k = .keepLease ∧ ∃ l, f.exhibit = some ⟨f.frame.principal,f.frame.proposal,
        .securedCredit f.frame.principal.debtor l⟩ ∧ f.due.through l.defaultAt = true ∧
        LiveRisk l f.frame s)) := by
  have step : (assess f s = .excludesInStrictSense k ∧ decision .examples f s = .required) ↔
      Justified f s k ∧ f.personal = [] := by
    rw [strict_iff]
    exact ⟨fun ⟨h,d⟩ => ⟨h,(three f s k h).2.2.2.1.mp d⟩,
           fun ⟨h,p⟩ => ⟨h,(three f s k h).2.2.2.1.mpr p⟩⟩
  rw [step]
  constructor
  · rintro ⟨⟨w,n,⟨b,o,a⟩,e,d,t,q⟩,m⟩
    change b = f.frame.principal at d
    change o = f.frame.proposal at t
    subst b o
    refine ⟨w,n,m,?_⟩
    cases a with
    | fertilizer p => exact Or.inl ⟨q.2,p,e,q.1⟩
    | housing h => exact Or.inr (Or.inl ⟨q.2,h,e,q.1⟩)
    | securedCredit owner l =>
      have j : owner = f.frame.principal.debtor := q.1
      subst owner
      exact Or.inr (Or.inr ⟨q.2.2.2,l,e,q.2.1,q.2.2.1⟩)
  · rintro ⟨w,n,m,u⟩
    refine ⟨⟨w,n,?_⟩,m⟩
    rcases u with ⟨rfl,p,e,g⟩|⟨rfl,h,e,g⟩|⟨rfl,l,e,d,g⟩
    · exact ⟨_,e,rfl,rfl,g,rfl⟩
    · exact ⟨_,e,rfl,rfl,g,rfl⟩
    · exact ⟨_,e,rfl,rfl,rfl,d,g,rfl⟩


theorem personal_interest (f s) (ps : List Source) :
    interest {f with personal := ps} s = interest f s := by
  cases f with
  | mk r due e p d x =>
    cases x with
    | none => rfl
    | some x =>
      obtain ⟨b,o,a⟩ := x
      cases a <;> rfl

end Dogma.Foreign.HelperBasis
