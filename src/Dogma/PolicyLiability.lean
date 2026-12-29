import Dogma.CessionPolicy
set_option autoImplicit false
namespace Dogma.Cession.Policy.Liability





structure File where
  incident : Key
  whenItHappened : Moment
  against : Bond
  coveredBy : Bond
  responsible : Evidence

def links (d : File) (f : Claim) :=
  d.incident == f.loss && d.whenItHappened == f.incident &&
  d.against == f.right.b && d.coveredBy == f.duty &&
  (f.right.b.basis != .injury || f.right.b.source == f.loss) &&
  f.loss == f.covered && f.duty.basis == .agreement &&
  f.liable == f.right.b.debtor && f.victim == f.right.b.creditor &&
  f.insurer == f.duty.debtor && f.victim == f.duty.creditor &&
  f.duty.key != f.right.b.key && f.victim != f.liable &&
  f.victim != f.insurer && f.liable != f.insurer &&
  f.right.char == .ordinary && onMoney f.right.b &&
  f.duty.conduct == .doAct && f.right.b.object == f.duty.object

def Connected (d : File) (f : Claim) : Prop :=
  d.incident=f.loss ∧ d.whenItHappened=f.incident ∧
  d.against=f.right.b ∧ d.coveredBy=f.duty ∧
  (f.right.b.basis=.injury → f.right.b.source=f.loss) ∧
  f.loss=f.covered ∧ f.duty.basis=.agreement ∧
  f.liable=f.right.b.debtor ∧ f.victim=f.right.b.creditor ∧
  f.insurer=f.duty.debtor ∧ f.victim=f.duty.creditor ∧
  f.duty.key≠f.right.b.key ∧ f.victim≠f.liable ∧
  f.victim≠f.insurer ∧ f.liable≠f.insurer ∧
  f.right.char=.ordinary ∧ f.right.b.conduct=.doAct ∧
  (∃ c, f.right.b.object=.money c) ∧
  f.duty.conduct=.doAct ∧ f.right.b.object=f.duty.object

theorem links_iff (d f) : links d f=true ↔ Connected d f := by
  have M : onMoney f.right.b=true ↔
      f.right.b.conduct=.doAct ∧ ∃ c, f.right.b.object=.money c := by
    cases h : f.right.b.object <;> simp [onMoney,h]
  have B : (f.right.b.basis≠.injury ∨ f.right.b.source=f.loss) ↔
      (f.right.b.basis=.injury → f.right.b.source=f.loss) := by
    by_cases a : f.right.b.basis=.injury <;> simp [a]
  simp only [links,Connected,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    bne_iff_ne,M,B,and_assoc]

def linked (f : Claim) (x : Tranche) :=
  f.loss == x.event && f.duty.direct x.receipt &&
  f.incident.through x.receipt.time && x.receipt.time.through x.known

def Received (f : Claim) (x : Tranche) : Prop :=
  f.loss=x.event ∧ Qualifies f.duty x.receipt ∧
    f.incident.through x.receipt.time=true ∧ x.receipt.time.through x.known=true

theorem linked_iff (f x) : linked f x=true ↔ Received f x := by
  simp [linked,Received,direct_iff,and_assoc]

theorem separate {d f x} (a : Connected d f) (b : Received f x) :
    Qualifies f.duty x.receipt ∧ ¬ Qualifies f.right.b x.receipt := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,h,_⟩ := a
  exact ⟨b.2.1, fun q => h (b.2.1.2.1.symm.trans q.2.1)⟩

def given : List Tranche → Nat
  | [] => 0
  | x::xs => x.receipt.what.units + given xs

def codes (xs : List Tranche) :=
  xs.map Tranche.uid ++ xs.map (fun x => x.receipt.uid)

def valid (d : File) (f : Claim) (xs : List Tranche) :=
  links d f && Trace.ordered (xs.map Tranche.receipt) &&
  Many.distinct (codes xs) && decide (given xs ≤ f.duty.units) && xs.all (linked f)

def History (d : File) (f : Claim) (xs : List Tranche) : Prop :=
  Connected d f ∧ Trace.Admissible (xs.map Tranche.receipt) ∧
  Many.Distinct (codes xs) ∧ given xs ≤ f.duty.units ∧ ∀ x ∈ xs, Received f x

theorem valid_iff (d f xs) : valid d f xs=true ↔ History d f xs := by
  simp [History,valid,links_iff,Trace.ordered_iff,Many.distinct_iff,
    List.all_eq_true,linked_iff,and_assoc]



inductive Status where | invalid | disputed | pending | ready
  deriving DecidableEq, Repr

def check (d : File) (f : Claim) (xs : List Tranche) (t : Moment) :=
  if !valid d f xs then Status.invalid
  else if d.responsible == .conflict || f.applicable == .conflict then .disputed
  else if xs.all (fun x => x.known.through t) then .ready else .pending

def Complete (d : File) (f : Claim) (xs : List Tranche) (t : Moment) :=
  History d f xs ∧ d.responsible≠.conflict ∧ f.applicable≠.conflict ∧
    ∀ x ∈ xs, x.known.through t=true

theorem check_iff (d f xs t) : check d f xs t=.ready ↔ Complete d f xs t := by
  unfold check Complete
  cases a : valid d f xs <;> cases d.responsible <;> cases f.applicable <;>
    simp [←valid_iff,a,List.all_eq_true]

end Dogma.Cession.Policy.Liability
