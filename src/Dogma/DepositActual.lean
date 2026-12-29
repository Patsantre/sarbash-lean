import Dogma.DepositEndLedger




set_option autoImplicit false
namespace Dogma.Deposit.Actual
open Price



inductive Case where
  | price (r : Route) (p : Option Contribution)
  | paper (f : File) (d : Contribution) (finish : Option Moment)
  deriving Repr, DecidableEq

def Case.debt : Case → Bond
  | .price r _ => r.original.atPlace.claim
  | .paper f _ _ => f.debt

def Case.finish : Case → Option Moment
  | .price r _ => r.ends
  | .paper _ _ v => v

def Case.entry : Case → Option Contribution
  | .price _ p => p
  | .paper _ d _ => some d



def applied (ys : Tape) : Payee → Bool
  | .buyer => ys.any fun a => asked a.what.move
  | .seller => has ys .arrives

def Applied (ys : Tape) (k : Payee) :=
  ∃ a ∈ ys, match k with
    | .buyer => ∃ key, a.what.move = .request key
    | .seller => a.what.move = .arrives

theorem applied_iff (ys k) : applied ys k = true ↔ Applied ys k := by
  have ask (m : Move) : asked m = true ↔ ∃ key, m = .request key := by
    cases m <;> simp [asked]
  cases k <;> simp [applied,Applied,List.any_eq_true,ask,has_iff]

def EndBy (v : Option Moment) (ys : Tape) (t : Moment) :=
  (∃ u, v = some u ∧ u.through t = true) ∨ ∃ a ∈ ys, a.what.move = .clear

def endBy (v : Option Moment) (ys : Tape) (t : Moment) :=
  v.any (·.through t) || has ys .clear

theorem endBy_iff (v ys t) : endBy v ys t = true ↔ EndBy v ys t := by
  cases v <;> simp [endBy,EndBy,Option.any,has_iff]

def EndBefore (v : Option Moment) (ys : Tape) (e : Step) :=
  (∃ u, v = some u ∧ u.earlier e.time = true) ∨
    ∃ a ∈ ys, a.time.earlier e.time = true ∧ a.what.move = .clear



def Transfer (v : Option Moment) (ys : Tape) (k : Payee) (e : Step) :=
  (∃ o n, e.what.move = .paid k o n) ∧
  (k = .buyer ∨ EndBefore v ys e) ∧ Applied (prior ys e) k

def Outcome (v : Option Moment) (ys : Tape) : Phase → Prop
  | .held => payments ys = []
  | .out k => ∃ e, payments ys = [e] ∧ Transfer v ys k e


def discharge (v : Option Moment) (ys : Tape) (e : Step) : Option Phase :=
  match e.what.move with
  | .paid k _ _ =>
    if (k == .buyer || v.any (·.earlier e.time) || has (prior ys e) .clear) &&
        applied (prior ys e) k then some (.out k) else none
  | _ => none

theorem discharge_iff (v ys e k) :
    discharge v ys e = some (.out k) ↔ Transfer v ys k e := by
  have earlier : v.any (fun u : Moment => u.earlier e.time) = true ↔
      ∃ u, v = some u ∧ u.earlier e.time = true := by
    cases v <;> simp [Option.any]
  have event : has (prior ys e) .clear = true ↔
      ∃ a ∈ ys, a.time.earlier e.time = true ∧ a.what.move = .clear := by
    simp [has_iff,prior,List.mem_filter,and_assoc]
  unfold discharge Transfer
  cases e.what.move <;> simp [Defects.if_result]
  next w _ _ =>
    by_cases hw : w = k
    · subst w
      simp [applied_iff,EndBefore,earlier,event,or_assoc]
    · simp [hw]

theorem discharge_eq (r ys e) : discharge r.ends ys e = Ending.releaseTo r ys e := by
  have sent : applied (prior ys e) .buyer = before ys e.time (fun a => asked a.what.move) := by
    rw [Bool.eq_iff_iff]
    simp [applied,prior,List.any_eq_true,List.mem_filter,before_iff,and_assoc]
  unfold discharge Ending.releaseTo
  cases e.what.move <;> try rfl
  next w _ _ =>
    cases w
    · simp [sent]
    · simp [applied]

def phase (v : Option Moment) (ys : Tape) : Option Phase :=
  match payments ys with
  | [] => some .held
  | [e] => discharge v ys e
  | _ => none

theorem phase_iff (v ys p) : phase v ys = some p ↔ Outcome v ys p := by
  have notHeld (e : Step) : discharge v ys e ≠ some .held := by
    unfold discharge
    cases e.what.move <;> simp [Defects.if_result]
  cases p <;> unfold phase Outcome <;> cases payments ys with
  | nil => simp
  | cons e es => cases es <;> simp [notHeld,discharge_iff]

theorem audit_iff (r d xs t p) : Ending.audit r d xs t = some p ↔
    Ending.Facts r d xs t ∧ Outcome r.ends (part xs t) p := by
  rw [Ending.audit,Defects.if_result,Ending.facts,← phase_iff]
  unfold phase
  cases payments (part xs t) with
  | nil => rfl
  | cons e es => cases es <;> simp [discharge_eq]



def aligned (v : Option Moment) (ys : Tape) :=
  ys.all fun a => if a.what.move = .clear then
    v.all (· == a.time) && ys.all fun b => if b.what.move = .clear then b == a else true
  else true

def Aligned (v : Option Moment) (ys : Tape) :=
  (∀ a ∈ ys, a.what.move = .clear → ∀ u, v = some u → u = a.time) ∧
  ∀ a ∈ ys, ∀ b ∈ ys, a.what.move = .clear → b.what.move = .clear → a = b

theorem aligned_iff (v ys) : aligned v ys = true ↔ Aligned v ys := by
  have eq (a : Step) : v.all (· == a.time) = true ↔ ∀ u, v = some u → u = a.time := by
    cases v <;> simp
  simp only [aligned,Aligned,List.all_eq_true]
  constructor
  · intro h
    constructor
    · intro a m c
      have w := h a m
      simp only [c,if_true,Bool.and_eq_true,eq] at w
      exact w.1
    · intro a m b n ca cb
      have w := h b n
      simp only [cb,if_true,Bool.and_eq_true,List.all_eq_true] at w
      simpa [ca] using w.2 a m
  · rintro ⟨i,j⟩ a m
    split
    · next ca =>
        rw [Bool.and_eq_true,eq,List.all_eq_true]
        refine ⟨i a m ca, fun b n => ?_⟩
        split
        · next cb => exact (beq_iff_eq ..).mpr (j b n a m cb ca)
        · rfl
    · rfl



def paperOK (f : File) (d : Contribution) (v : Option Moment) (xs : Tape) (t : Moment) :=
  f.subject == .securities && f.pact.isNone && v.all (f.date.earlier ·) &&
    aligned v (part xs t) && effect f d t && valid f d (part xs t)

def Facts (c : Case) (xs : Tape) (t : Moment) : Prop :=
  match c with
  | .price r p => ∃ d, seen p t = some d ∧ Ending.Facts r d xs t
  | .paper f d v => (∃ k, f.debt.object = .right k ∧ f.security = some k) ∧
      f.pact = none ∧ (∀ u, v = some u → f.date.earlier u = true) ∧
      Aligned v (part xs t) ∧ Effective f d t ∧ Valid f d (part xs t)

theorem paper_iff (f d v xs t) : paperOK f d v xs t = true ↔ Facts (.paper f d v) xs t := by
  have sec : f.subject = .securities ↔ ∃ k, f.debt.object = .right k ∧ f.security = some k := by
    unfold File.subject asset
    cases f.debt.object <;> simp
  have priorDate : v.all (f.date.earlier ·) = true ↔
      ∀ u, v = some u → f.date.earlier u = true := by cases v <;> simp
  have no : f.pact.isNone = true ↔ f.pact = none := by cases f.pact <;> simp
  simp [paperOK,Facts,sec,priorDate,aligned_iff,effect_iff,valid_iff,no,and_assoc]



def book (c : Case) (xs : Tape) (t : Moment) : Option State :=
  match c with
  | .price r p =>
    match seen p t with
    | none => Price.hear r p xs t
    | some d => (Ending.audit r d xs t).map State.lodged
  | .paper f d v =>
    if paperOK f d v xs t then (phase v (part xs t)).map State.lodged else none

theorem lodged_iff (c xs t p) : book c xs t = some (.lodged p) ↔
    Facts c xs t ∧ Outcome c.finish (part xs t) p := by
  cases c with
  | price r d =>
    cases s : seen d t with
    | none => simp [book,s,Price.depositedAt,Facts]
    | some a => simp [book,s,Option.map_eq_some,audit_iff,Facts,Case.finish]
  | paper f d v =>
    simp [book,Defects.if_result,paper_iff,Option.map_eq_some,phase_iff,Case.finish]

theorem direct_iff (r p xs t) : book (.price r p) xs t = some .paid ↔
    known r t = true ∧ seen p t = none ∧ part xs t = [] ∧
    directEnd r.original.atPlace.claim r.original.payment t r.original.accepted = true := by
  cases h : seen p t <;> simp [book,h,Price.ordinary,Option.map_eq_some]

theorem refused_iff (r p xs t) : book (.price r p) xs t = some .outstanding ↔
    known r t = true ∧ seen p t = none ∧ part xs t = [] ∧ r.original.accepted = false := by
  cases h : seen p t <;> simp [book,h,Price.refused,Option.map_eq_some]

theorem agreement (c xs t) (h : Facts c xs t) : Aligned c.finish (part xs t) := by
  cases c with
  | price r p =>
    obtain ⟨_,_,_,_,_,_,same,_⟩ := h
    exact (sameEnd_iff ..).mp same
  | paper _ _ _ => exact h.2.2.2.1

theorem entry_of_seen (p t d) (h : seen p t = some d) : p = some d := by
  cases p with
  | none => cases h
  | some a =>
    unfold seen at h
    cases g : a.accepted && a.receipt.time.through t <;> simp [Option.filter,g] at h
    rw [h]



theorem cash_iff (r d xs t z) :
    book (.price r (some d)) xs t = some (.lodged z) ↔ Ending.audit r d xs t = some z := by
  rw [lodged_iff,audit_iff]
  apply and_congr_left'
  constructor
  · rintro ⟨b,m,f⟩
    cases Option.some.inj (entry_of_seen _ _ _ m)
    exact f
  · exact fun h => ⟨d,h.2.1,h⟩

theorem moneyOnly (r p xs t) (h : Facts (.price r p) xs t) :
    ∃ currency, r.original.atPlace.claim.object = .money currency := by
  obtain ⟨d,_,_,_,_,_,_,eff,_⟩ := h
  have ok : (file r d).subject ≠ .other := by
    rcases eff.1 with s | m
    · rcases s.2.1.1 with a | a <;> simp [a]
    · exact m.2.1
  rcases (money_or_paper _).mp ok with a | ⟨_,_,impossible⟩
  · exact a
  · cases impossible

theorem confirmation (c xs t) (h : Facts c xs t) :
    ∃ f d, c.entry = some d ∧ f.debt = c.debt ∧ f.pact = none ∧
      Effective f d t ∧ Valid f d (part xs t) := by
  cases c with
  | price r p =>
    obtain ⟨d,s,_,_,_,_,_,e,j⟩ := h
    exact ⟨file r d,d,entry_of_seen _ _ _ s,rfl,rfl,e,j⟩
  | paper f d v => exact ⟨f,d,rfl,rfl,h.2.1,h.2.2.2.2⟩

end Dogma.Deposit.Actual
