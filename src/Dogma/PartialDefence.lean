import Dogma.OfferOutcome






set_option autoImplicit false

namespace Dogma.Foreign.PartialDefence
open Actor PersonalOffer

def fits (t : Tender) :=
  t.frame.principal.debtor != t.frame.principal.creditor && t.frame.intact &&
    t.frame.remote && t.frame.same &&
    (inFull t || Instalments.inside (parts t) t.frame.asDebtor)

def Within (t : Tender) : Prop :=
  t.frame.principal.debtor ≠ t.frame.principal.creditor ∧ t.frame.intact = true ∧
  Outsider t.frame ∧ Same t.frame ∧
    (t.frame.proposal.what.units = t.frame.principal.units ∨
     Instalments.Divisible (parts t) t.frame.asDebtor)

theorem fits_iff (t) : fits t = true ↔ Within t := by
  simp [fits, Within, remote_iff, same_iff, inFull, Instalments.inside_iff, and_assoc]

theorem oldWithin (v t) (e : Established v t) : Within t := by
  obtain ⟨n,i,o,s,_,q,_⟩ := e
  exact ⟨n,i,o,s,q.imp_right And.left⟩

inductive Objection where
  | personal (s : Source)
  | part
  | other
  deriving Repr, DecidableEq

def barredPart (t : Tender) :=
  Instalments.decidePart .ordinary (parts t) t.frame.asDebtor == .mayRefuse

def MissingRule (t : Tender) :=
  Instalments.Divisible (parts t) t.frame.asDebtor ∧
    ¬ ∃ p ∈ t.partRules, Instalments.Matches t.frame.asDebtor p

theorem barredPart_iff (t) : barredPart t = true ↔ MissingRule t := by
  rw [barredPart, beq_iff_eq, Instalments.denial_iff]
  rfl

def objections (t : Tender) :=
  t.selectPerson.map Objection.personal ++
    (if barredPart t then [.part] else []) ++
    (if t.elsewhereDefective then [.other] else [])

def Justifies (t : Tender) : Objection → Prop
  | .personal s => s ∈ t.selectPerson
  | .part => MissingRule t
  | .other => t.elsewhereDefective = true

theorem objection_iff (t r) : r ∈ objections t ↔ Justifies t r := by
  have one (b : Bool) (a : Objection) :
      r ∈ (if b then [a] else []) ↔ b = true ∧ r = a := by cases b <;> simp
  simp only [objections, Joint.append, List.mem_map, one, barredPart_iff]
  cases r <;> simp [Justifies]

def Excuse (t : Tender) := (∃ s, s ∈ t.selectPerson) ∨ MissingRule t ∨
    t.elsewhereDefective = true

theorem excuse_iff (t) : Excuse t ↔ ∃ r, r ∈ objections t := by
  simp only [objection_iff]
  constructor
  · rintro (⟨s,h⟩|h|h)
    · exact ⟨.personal s,h⟩
    · exact ⟨.part,h⟩
    · exact ⟨.other,h⟩
  · rintro ⟨r,h⟩
    cases r with
    | personal s => exact .inl ⟨s,h⟩
    | part => exact .inr (.inl h)
    | other => exact .inr (.inr h)

theorem proper_iff (t) (h : Within t) : Proper t ↔ ¬ Excuse t := by
  obtain ⟨_,_,o,s,size⟩ := h
  constructor
  · rintro ⟨_,_,ok,nil,q⟩ (⟨a,m⟩|⟨d,n⟩|e)
    · simp [nil] at m
    · exact n (q.resolve_left (Nat.ne_of_lt d.2.1)).2
    · simp [ok] at e
  · intro n
    refine ⟨o,s,?_,?_,?_⟩
    · exact Bool.eq_false_iff.mpr fun e => n (.inr (.inr e))
    · cases e : t.selectPerson with
      | nil => rfl
      | cons a as => exact False.elim (n (.inl ⟨a,by simp [e]⟩))
    · rcases size with full|d
      · exact .inl full
      · right
        refine ⟨d, ?_⟩
        cases p : Instalments.permits (parts t) t.frame.asDebtor with
        | true => exact (Instalments.permission_iff ..).mp p
        | false =>
          exact False.elim (n (.inr (.inl ⟨d,fun r =>
            Bool.false_ne_true (p.symm.trans ((Instalments.permission_iff ..).mpr r))⟩)))

inductive Verdict where
  | required
  | mayRefuse
  | unresolved
  deriving Repr, DecidableEq

def assess (v : Reading) (t : Tender) :=
  if must v t then Verdict.required
  else if (objections t).isEmpty then .unresolved else .mayRefuse



def Law (v : Reading) (t : Tender) : Verdict → Prop
  | .required => Proper t ∧ ∃ r, Cause v t r
  | .mayRefuse => Excuse t
  | .unresolved => ¬ Excuse t ∧ ¬ ∃ r, Cause v t r

theorem assess_iff (v t) (h : Within t) (a) :
    assess v t = a ↔ Law v t a := by
  have nil : (objections t).isEmpty = true ↔ ¬ Excuse t := by
    rw [excuse_iff]
    cases objections t <;> simp [List.isEmpty, exists_or]
  by_cases x : Excuse t
  · cases a <;> simp [assess, Law, required_iff, proper_iff t h, nil, x]
  · by_cases y : ∃ r, Cause v t r <;>
      cases a <;> simp [assess, Law, required_iff, proper_iff t h, nil, x, y]

theorem refusal_iff (v t) (h : Within t) :
    assess v t = .mayRefuse ↔ ∃ r, r ∈ objections t :=
  (assess_iff v t h .mayRefuse).trans (excuse_iff t)

theorem unknown_iff (v t) (h : Within t) :
    assess v t = .unresolved ↔ Proper t ∧ grounds v t = [] := by
  rw [assess_iff v t h, Law, proper_iff t h]
  simp only [← grounds_iff]
  cases grounds v t <;> simp [exists_or]

theorem compulsory_iff (v t) : assess v t = .required ↔ must v t = true := by
  unfold assess
  cases must v t <;> cases (objections t).isEmpty <;> decide




def mayTake (v : Reading) (t : Tender) :=
  !t.elsewhereDefective && (!(grounds v t).isEmpty || !t.selectPerson.isEmpty)

theorem mayTake_iff (v t) : mayTake v t = true ↔
    t.elsewhereDefective = false ∧ ((∃ a, Cause v t a) ∨ ∃ s, s ∈ t.selectPerson) := by
  simp only [mayTake, ← grounds_iff]
  cases grounds v t <;> cases t.selectPerson <;> simp [List.isEmpty, exists_or]

def permission (a : Verdict) (canTake : Bool) : Choice → Option Bool
  | .decline => match a with
    | .required => some false
    | .mayRefuse => some true
    | .unresolved => none
  | .accept => if canTake then some true else none

def reply (v : Reading) (t : Tender) (c : Option Choice) : Result :=
  {result v t c with authorized := c.bind (permission (assess v t) (mayTake v t))}

theorem acceptance_iff (v t) :
    (reply v t (some .accept)).authorized = some true ↔
      t.elsewhereDefective = false ∧ ((∃ a, Cause v t a) ∨ ∃ s, s ∈ t.selectPerson) := by
  rw [← mayTake_iff]
  cases m : mayTake v t <;> simp [reply, permission, m]

theorem graded (v t) (h : Within t) :
    ((reply v t (some .decline)).authorized = some true ↔ Excuse t) ∧
    ((reply v t (some .decline)).authorized = some false ↔ Proper t ∧ ∃ r, Cause v t r) ∧
    ((reply v t (some .decline)).authorized = none ↔ Proper t ∧ grounds v t = []) := by
  rw [← unknown_iff v t h]
  change (_ ↔ Law v t .mayRefuse) ∧ (_ ↔ Law v t .required) ∧ _
  rw [← assess_iff v t h, ← assess_iff v t h]
  cases a : assess v t <;> simp [reply, a, permission]

theorem oldReply (v t) (h : Established v t) (c) :
    reply v t c = result v t c := by
  have valid := (mayTake_iff v t).mpr ⟨h.2.2.2.2.1,h.2.2.2.2.2.2⟩
  have m := only v t h
  have sc := (scope_iff ..).mpr h
  have k : assess v t = if t.selectPerson.isEmpty then .required else .mayRefuse := by
    cases e : t.selectPerson with
    | nil => simp [assess, (m.mpr e), List.isEmpty]
    | cons s xs =>
      have p : s ∈ t.selectPerson := by simp [e]
      have r := (assess_iff v t (oldWithin v t h) .mayRefuse).mpr (.inl ⟨s,p⟩)
      simp [r,List.isEmpty]
  cases c with
  | none => rfl
  | some a =>
    cases a <;> cases b : t.selectPerson.isEmpty <;>
      simp [reply, result, k, valid, options, sc, b, permission]

end Dogma.Foreign.PartialDefence
