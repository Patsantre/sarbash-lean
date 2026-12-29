import Dogma.CitizenWaitRight




set_option autoImplicit false
namespace Dogma.Verification.CitizenWait
open Company Redress.Delay
open Company.Hold (Step)

def keys (f : File) (t : Moment) :=
  f.g.document :: (Hold.visible t f.notices).map (fun n => n.entry.uid)

def compatible (f : File) (n : Nat) (t : Moment) :=
  f.calendar.debt == f.p.bond && decide (n < f.calendar.debt.units) &&
    match f.basis with
    | .document => plain f && currentFace f.g t && f.p.time.through t &&
        personKnown f.p && EventKeys.distinct (keys f t)
    | .statute => byLaw f t && f.p.time.through t

def Fits (f : File) (n : Nat) (t : Moment) :=
  f.calendar.debt = f.p.bond ∧ n < f.calendar.debt.units ∧
    ((f.basis = .document ∧ Face f t ∧ EventKeys.Unique (keys f t)) ∨
     (f.basis = .statute ∧ Statutory f t ∧ f.p.time.through t = true))

theorem compatible_iff (f n t) : compatible f n t = true ↔ Fits f n t := by
  cases h : f.basis <;>
    simp [compatible,Fits,Face,plain_iff,currentFace_iff,InTerm,known_iff,
      EventKeys.distinct_iff,law_iff,h,and_assoc]

def evaluate (f : File) (n : Nat) (t : Moment) : Option Bool :=
  if compatible f n t then
    some (lateDebt f.calendar n t && !(canDefer f t && f.p.ready))
  else none

def Overdue (c : Calendar) (n : Nat) (t : Moment) :=
  openAt c n t = true ∧ c.due.earlier t = true ∧
    ∀ g ∈ c.barriers, affects c.debt n g = true → ongoing g t = true → excuse g = false

theorem calculated (f n t z) : evaluate f n t = some z ↔
    Fits f n t ∧ (z = true ↔ Overdue f.calendar n t ∧ ¬ (Right f t ∧ f.p.ready = true)) := by
  have due : lateDebt f.calendar n t = true ↔ Overdue f.calendar n t := debtor_iff ..
  rw [←compatible_iff,←due,←canDefer_iff,evaluate]
  cases compatible f n t <;> cases lateDebt f.calendar n t <;>
    cases canDefer f t <;> cases f.p.ready <;> cases z <;> decide

theorem outside (f n t) : evaluate f n t = none ↔ ¬ Fits f n t := by
  rw [←compatible_iff,evaluate]
  cases compatible f n t <;> simp

theorem noDelay (f n t) (ok : Fits f n t) (right : Step.defer ∈ menu f t)
    (ready : f.p.ready = true) : evaluate f n t = some false := by
  rw [calculated]
  simp [ok,(defer_iff ..).mp right,ready]



theorem relief_iff (f n t) (ok : Fits f n t) (due : Overdue f.calendar n t) :
    evaluate f n t = some false ↔ Step.defer ∈ menu f t ∧ f.p.ready = true := by
  simp [calculated,ok,due,defer_iff]

theorem afterReply (f n t) (ok : Fits f n t) (h : received f t = true) :
    evaluate f n t = some (lateDebt f.calendar n t) := by
  have no : ¬ Right f t := fun v => v.2.2.2.2.2 ((reply_iff ..).mp h)
  have off := Bool.eq_false_iff.mpr (mt (canDefer_iff ..).mp no)
  simp [evaluate,(compatible_iff ..).mpr ok,off]

theorem lawRoute (f : File) (n t) (b : f.basis = .statute) :
    menu f t = [] ∧ (evaluate f n t = some true ↔
      f.calendar.debt = f.p.bond ∧ n < f.calendar.debt.units ∧ Statutory f t ∧
        f.p.time.through t = true ∧ Overdue f.calendar n t) := by
  simp [menu,canDefer_iff,calculated,Fits,Right,b,and_assoc]


def First (f : File) (r : Moment) :=
  (∃ n ∈ f.notices, Reply f r n ∧ n.entry.time = r) ∧
  ∀ n ∈ f.notices, Reply f n.entry.time n → r.through n.entry.time = true

theorem first_iff (f r t) (first : First f r) : received f t = true ↔ r.through t = true := by
  constructor
  · intro h
    obtain ⟨n,m,d,s,i,p,a,b,c,w,k,v,now⟩ := (reply_iff ..).mp h
    have early := first.2 n m ⟨d,s,i,p,a,b,c,w,k,v,by simp [Moment.through]⟩
    simp only [Moment.through_iff] at early now ⊢
    omega
  · intro h
    obtain ⟨n,m,a,_⟩ := first.1
    exact keepReply f r t f.notices h (fun _ z => z) ((reply_iff ..).mpr ⟨n,m,a⟩)



theorem interval (f n t r) (first : First f r) (ok : Fits f n t)
    (d : f.basis = .document) (l : f.p.lawException = false)
    (h : f.p.handedByPrincipal = false) (a : f.p.named ∉ f.p.agreementNames)
    (ready : f.p.ready = true) :
    (Step.defer ∈ menu f t ↔ t.earlier r = true) ∧
    evaluate f n t = some (lateDebt f.calendar n t && r.through t) := by
  have face : Face f t := by
    rcases ok.2.2 with u|u
    · exact u.2.1
    · simp [d] at u
  have rule : Right f t ↔ ¬ r.through t = true := by
    simp only [Right,←reply_iff,first_iff f r t first,d,face,l,h,a,not_false_eq_true,true_and]
  constructor
  · rw [defer_iff,rule,Moment.through_iff,Moment.before_iff]
    omega
  · simp only [evaluate,(compatible_iff ..).mpr ok,if_true,ready,Bool.and_true]
    have eq : (!canDefer f t) = r.through t := by
      apply Bool.eq_iff_iff.mpr
      rw [Bool.not_eq_true',←Bool.not_eq_true,canDefer_iff,rule]
      simp
    rw [eq]



theorem companyDelay (f : File) (org : f.g.firm = true) (doc : f.basis = .document) (n t) :
    evaluate f n t = Hold.evaluate f.g f.p f.calendar n t f.notices := by
  have same : compatible f n t = Hold.compatible f.g f.p f.calendar n t f.notices := by
    simp [compatible,doc,companyPlain f org,Hold.compatible,keys,Bool.and_assoc,
      Bool.and_left_comm,Bool.and_comm]
  have cut : canDefer f t = canDefer {f with notices := Hold.visible t f.notices} t := by
    apply Bool.eq_iff_iff.mpr
    rw [canDefer_iff,canDefer_iff,Right,Right,←reply_iff f t,
      ←reply_iff {f with notices := Hold.visible t f.notices} t,visible_iff]
    rfl
  have protection : (canDefer f t && f.p.ready) =
      wait f.g f.p t (Hold.visible t f.notices) := by
    apply Bool.eq_iff_iff.mpr
    rw [cut,Bool.and_eq_true,canDefer_iff,←defer_iff,companyMenu
      {f with notices := Hold.visible t f.notices} org doc,Hold.ready]
  rw [evaluate,Hold.evaluate,same,protection]



structure Answer where
  signature : Bool
  form : Requirement
  statutory : Bool
  written : Bool
  reply : Bool
  during : Bool
  steps : List Step
  delay : Option Bool
  deriving DecidableEq, Repr

def answers (f : File) (n : Nat) (t : Moment) : List Answer :=
  f.p.authenticSignature.options.map fun sig =>
    ⟨sig,requirement f,byLaw f t,personKnown f.p && inForce f t sig,
      received f t,withinTerm f t,menu f t,evaluate f n t⟩

def Steps (f : File) (t : Moment) (xs : List Step) :=
  (Right f t ∧ xs = [.defer,.ask .fromPrincipal,.ask .sealed]) ∨
    (¬ Right f t ∧ xs = [])

theorem steps_iff (f t xs) : menu f t = xs ↔ Steps f t xs := by
  unfold Steps menu
  rw [←canDefer_iff]
  cases canDefer f t <;> simp <;> exact eq_comm

def DelayAt (f : File) (n : Nat) (t : Moment) : Option Bool → Prop
  | none => ¬ Fits f n t
  | some z => Fits f n t ∧ (z = true ↔ Overdue f.calendar n t ∧ ¬ (Right f t ∧ f.p.ready = true))

theorem delayAt_iff (f n t v) : evaluate f n t = v ↔ DelayAt f n t v := by
  cases v
  · exact outside ..
  · exact calculated ..

theorem joint (f n t r) : r ∈ answers f n t ↔
    f.p.authenticSignature.allows r.signature = true ∧
    requirement f = r.form ∧
    (r.statutory = true ↔ Statutory f t) ∧
    (r.written = true ↔ f.p.identified = true ∧ f.p.person = f.p.named ∧ Issued f t r.signature) ∧
    (r.reply = true ↔ ∃ x ∈ f.notices, Reply f t x) ∧
    (r.during = true ↔ ∃ x ∈ f.notices, Reply f t x ∧ InTerm f.g x.entry.time) ∧
    Steps f t r.steps ∧ DelayAt f n t r.delay := by
  cases r
  have pair (x y : Bool) : (y = true ↔ x = true) ↔ x = y :=
    ⟨fun h => (Bool.eq_iff_iff.mpr h).symm,fun h => by rw [h]⟩
  rw [←within_iff]
  simp only [answers,List.mem_map,Evidence.option_iff,Answer.mk.injEq,←law_iff,
    ←force_iff,←and_assoc,←known_iff,←Bool.and_eq_true,←reply_iff,
    ←steps_iff,←delayAt_iff,pair]
  simp [and_assoc]
  constructor
  · rintro ⟨_,k,rfl,h⟩
    exact ⟨k,h⟩
  · rintro ⟨k,h⟩
    exact ⟨_,k,rfl,h⟩

theorem possible (f n t) : answers f n t ≠ [] ↔ f.p.authenticSignature ≠ .conflict := by
  unfold answers
  cases f.p.authenticSignature <;> simp [Evidence.options,Evidence.allows,List.filter]

theorem projection (f n t b) : (byDocument f t).allows b = true ↔
    ∃ r ∈ answers f n t, r.written = b := by
  simp only [byDocument,Evidence.conclude_iff,answers,List.mem_map]
  constructor
  · rintro ⟨sig,k,u⟩
    exact ⟨_,⟨sig,k,rfl⟩,u⟩
  · rintro ⟨_,⟨sig,k,rfl⟩,u⟩
    exact ⟨sig,k,u⟩



theorem sameCut (f : File) (n t) (xs : List Notice)
    (cut : Hold.visible t xs = Hold.visible t f.notices) :
    answers {f with notices := xs} n t = answers f n t := by
  let u := {f with notices := xs}
  have recd : received u t = received f t := by
    apply Bool.eq_iff_iff.mpr
    rw [←visible_iff u t,←visible_iff f t,←cut]
  have during : withinTerm u t = withinTerm f t := by
    apply Bool.eq_iff_iff.mpr
    rw [←within_visible u t,←within_visible f t,←cut]
  have ask : canDefer u t = canDefer f t := by
    apply Bool.eq_iff_iff.mpr
    rw [canDefer_iff,canDefer_iff,Right,Right,←reply_iff u t,←reply_iff f t,recd]
    rfl
  have same : compatible u n t = compatible f n t := by
    have ks : keys u t = keys f t := by simp [keys,u,cut]
    unfold compatible
    rw [ks]
    rfl
  change answers u n t = answers f n t
  unfold answers menu evaluate
  rw [ask,same,recd,during]
  rfl

end Dogma.Verification.CitizenWait
