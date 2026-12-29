import Dogma.RentBand
set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Dogma.Unilateral.RentReview.Band

structure Change where
  notice : Item Notice
  previous : Bond
  nextRent : Nat
  deriving Repr,DecidableEq

structure QuestionAt where
  law : Question
  term : PriceTerm
  letter : Change
  comparable : Sample
  earlier : Quote
  later : Quote
  lag : Nat
  reasonable : Bool
  date : Moment
  deriving Repr,DecidableEq

structure Reply where
  proposed : Bond
  market : Limit
  timeAndNotice : Bool
  deriving Repr,DecidableEq

def appraise (x : QuestionAt) (v : Reading) :=
  limit v x.letter.previous x.letter.nextRent x.comparable x.earlier x.later

def exercised (x : QuestionAt) :=
  exercise .notAll x.law [x.letter.notice] x.lag x.reasonable x.date

def consult (x : QuestionAt) (v : Reading) : Option Reply :=
  if x.law.c.first.commercialHere && x.law.c.second.commercialHere && x.term.source==.agreement then
    (propose .notAll x.law x.letter.previous x.term x.letter.nextRent .unknown).map fun p =>
      ⟨p.1,appraise x v,exercised x⟩
  else none

def Authority (x : QuestionAt) :=
  let q := x.law
  let b := x.letter.previous
  let n := x.letter.nextRent
  q.c.first.commercialHere=true ∧ q.c.second.commercialHere=true ∧ x.term.source=.agreement ∧
  b.deal=q.c.deal ∧ b.debtor=q.c.second.id ∧ b.creditor=q.c.first.id ∧
  b.basis=.agreement ∧ b.conduct=.doAct ∧ b.debtor≠b.creditor ∧
  Origin.money b.object=true ∧ 0<b.units ∧ 0<n ∧ n ≠ b.units ∧ b=x.term.original ∧
  Power .notAll q x.term.source ∧ q.act=.alter ∧ Faith.within x.term.limit n=true

theorem authority_iff (x v r) : consult x v=some r ↔
    Authority x ∧ r=⟨{x.letter.previous with units:=x.letter.nextRent},appraise x v,exercised x⟩ := by
  have step (cond : Bool) (p : Option Reply) :
      (if cond then p else none)=some r ↔ cond=true ∧ p=some r := by cases cond <;> simp
  rw [consult,step]
  simp only [Option.map_eq_some',propose_iff,Bool.and_eq_true,beq_iff_eq,Authority,and_assoc]
  simp [eq_comm (a:=r),and_assoc]

def Received (x : QuestionAt) :=
  let e := x.letter.notice
  x.reasonable=true ∧ e.deal=x.law.c.deal ∧ e.what=required x.law ∧
    (x.law.prior=false ∨ e.time.earlier x.date=true) ∧ (matures e.time x.lag).through x.date=true

theorem service (x) (h : Authority x) : exercised x=true ↔ Received x := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,p,_⟩ := h
  have ok : ∃ g, Power .notAll x.law g := ⟨_,p⟩
  simp [exercised,exercise_iff,ok,Received,and_assoc]

theorem consult_iff (x v r) : consult x v=some r ↔
    Authority x ∧
    r.proposed={x.letter.previous with units:=x.letter.nextRent} ∧
    Finding v x.letter.previous x.letter.nextRent x.comparable x.earlier x.later r.market ∧
    (r.timeAndNotice=true ↔ Received x) := by
  rw [authority_iff]
  apply and_congr_right;intro ok
  have step := service x ok
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,ne,_⟩ := ok
  rw [←limit_iff _ _ _ _ _ _ _ ne,←step,←Bool.eq_iff_iff]
  cases r; simp [appraise,eq_comm,and_assoc]



def evidence : Limit → Evidence
  | .fits => .yes
  | .exceeds => .no
  | _ => .unknown

theorem upward (x v) (g : x.letter.previous.units<x.letter.nextRent) :
    (consult x v).map (fun r => (r.proposed,evidence r.market))=
    Checked.evaluate x.law x.letter.previous x.term x.letter.nextRent x.comparable x.earlier x.later := by
  have k : evidence (appraise x v)=conclusion (compareAt x.comparable x.letter.previous
      x.letter.nextRent x.earlier x.later) := by
    have ne : ¬x.letter.nextRent<x.letter.previous.units := by omega
    unfold appraise limit compareAt
    rw [if_neg (fun h => ne h.2),if_pos g]
    split
    · rename_i h
      have h1 := (related ..).mp h
      unfold Comparable at h1
      rw [if_pos h1]
      split <;> rename_i j
      · rw [if_neg (Nat.not_lt_of_ge (of_decide_eq_true j))];rfl
      · have a : x.letter.previous.units*x.later.rate<x.letter.nextRent*x.earlier.rate := by
          simp at j; exact j
        rw [if_pos a];rfl
    · rename_i h
      have h1 := mt (related ..).mpr h
      unfold Comparable at h1
      rw [if_neg h1]; rfl
  simp only [consult,Checked.evaluate,advise,setting,decide_eq_true g,Bool.and_true]
  split
  · simp only [propose]
    split <;> simp [k]
  · rfl

theorem authorityAlone (x v r) (ok : consult x v=some r) :
    faith x.law=true ∧ Origin.Specific.perform (permits .notAll x.law x.term x.letter.nextRent)
      (target x.law x.letter.previous x.letter.nextRent)=some (.altered r.proposed) := by
  unfold consult at ok
  split at ok
  · obtain ⟨p,h,rfl⟩ := Option.map_eq_some'.mp ok
    exact ⟨(alsoDuty _ _ _ _ _ _ _ h).1,(alsoDuty _ _ _ _ _ _ _ h).2.1⟩
  contradiction

end Dogma.Unilateral.RentReview.Band
