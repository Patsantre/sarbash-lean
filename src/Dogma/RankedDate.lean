import Dogma.SuretyContract
import Dogma.Chapter01
import Dogma.DemandTime



set_option autoImplicit false
namespace Dogma.Priority.Date
open Third.Contractual DemandTime ContractRank

inductive Origin where
  | contract (papers : Dossier) (q : Layers)
  | harm (fact : Item Gain.Damage) (q : Inquiry)

def reference (b : Bond) : Origin → Bool
  | .contract d q => term d b q == some general
  | .harm f q => One.review ⟨.loss f,.time,q⟩ == some (b,general)

def Permitted (b : Bond) : Origin → Prop
  | .contract d q => Agreed d b ∧ q.question.needed=true ∧
      q.question.specific=.missing ∧ q.question.otherLaw=.missing ∧ q.contract=.missing
  | .harm f q => Gain.Repair f b ∧ Subsidiary .harm q

theorem permission (b o) : reference b o=true ↔ Permitted b o := by
  cases o with
  | contract d q => simp [reference,Permitted,rule314]
  | harm f q =>
    rw [reference,beq_iff_eq]
    exact (One.consult_iff ⟨.loss f,.time,q⟩ b).trans
      (and_congr (Gain.indemnity_iff f b) Iff.rfl)

def stamped (b : Bond) (horizon : Moment) : Origin → Bool
  | .contract d _ => d.papers.any (fun g => g.time.through d.cut &&
      g.time.through horizon && Third.guaranty d.primary g==some b)
  | .harm f _ => f.time.through horizon

def afterProof {α : Type} (b : Bond) (x : Item α) : Origin → Bool
  | .contract d _ =>
    x.uid != d.primary.uid && d.papers.any (fun g => g.time.through d.cut &&
      g.time.earlier x.time && x.uid != g.uid && Third.guaranty d.primary g==some b)
  | .harm f _ => f.time.earlier x.time && x.uid != f.uid

theorem after_iff {α : Type} (b : Bond) (x : Item α) (d q) :
    afterProof b x (.contract d q)=true ↔
      x.uid≠d.primary.uid ∧ ∃ g ∈ d.papers, g.time.through d.cut=true ∧
      g.time.earlier x.time=true ∧ x.uid≠g.uid ∧ Third.Undertook d.primary g b := by
  simp [afterProof,List.any_eq_true,Third.own_contract,and_assoc]

structure File where
  basis : Origin
  claim : Bond
  horizon : Moment
  requests : List (Item DemandTime.Call)
  places : List Standard.Rule

def visible (r : File) := r.requests.filter fun x =>
  x.time.through r.horizon && directed r.claim x

theorem visible_iff (r x) :
    x ∈ visible r ↔ x ∈ r.requests ∧ x.time.through r.horizon=true ∧ Directed r.claim x := by
  simp [visible,List.mem_filter,directed_iff]
def usable (r : File) :=
  reference r.claim r.basis && (stamped r.claim r.horizon r.basis && (r.claim.creditor != r.claim.debtor &&
    (Trace.ordered (visible r) && (visible r).all (fun x => afterProof r.claim x r.basis))))

def regular : DemandTime.Terms := {clause:=⟨.legislation,.unscheduled,none⟩}

def dates (r : File) (v : Clock) :=
  if usable r then some (deadlines r.claim v regular r.horizon (visible r)) else none

theorem reached (r : File) (v n) :
    (∃ xs, dates r v=some xs ∧ n ∈ xs) ↔
      Permitted r.claim r.basis ∧ stamped r.claim r.horizon r.basis=true ∧ r.claim.creditor≠r.claim.debtor ∧
      Trace.Admissible (visible r) ∧ (∀ a ∈ visible r, afterProof r.claim a r.basis=true) ∧
      ∃ m, Begun r.claim v regular r.horizon (visible r) m ∧ m.day+7=n := by
  have h : grace regular=7 := rfl
  rw [←permission,←Trace.ordered_iff,←List.all_eq_true]
  simp only [←bne_iff_ne,←h,←deadlines_iff,←and_assoc,←Bool.and_eq_true]
  change _ ↔ usable r=true ∧ _
  cases k : usable r <;> simp [dates,k]

theorem one_limit {r v ns} (k : dates r v=some ns) : ns.length ≤ 1 := by
  unfold dates at k
  split at k
  · cases k
    exact atMostOne ..
  · contradiction



def proposed (r : File) (v : Clock) (e : Quality.Event) :=
  match dates r v with
  | some (n::_) => some (e.act.time.through r.horizon &&
      Timing.timelyTender .together r.claim r.places (Timing.day n) e)
  | _ => none

theorem proposed_iff (r v e) :
    proposed r v e=some true ↔
      (∃ ns, dates r v=some ns ∧ e.act.time.day ∈ ns) ∧ e.act.time.through r.horizon=true ∧
      Qualifies r.claim e.act ∧ e.act.what.units=r.claim.units ∧
      Standard.Allowed .together r.places e.place := by
  unfold proposed
  cases k : dates r v with
  | none => simp
  | some ns =>
    have len := one_limit k
    cases ns with
    | nil => simp
    | cons n ns =>
      cases ns with
      | cons a xs => simp at len
      | nil =>
        simp [Timing.tender_iff,Timing.day]
        constructor
        · rintro ⟨p,l,u,x⟩
          exact ⟨Nat.le_antisymm u l,p,x⟩
        rintro ⟨eq,p,x⟩
        subst n
        exact ⟨p,Nat.le_refl _,Nat.le_refl _,x⟩
def distinctAct (r : File) (e : Quality.Event) :=
  afterProof r.claim e.act r.basis && (visible r).all (fun x =>
    x.uid != e.act.uid && x.time != e.act.time && x.what.received != some e.act.time)

def finalDay (r : File) (v : Clock) (e : Quality.Event) :=
  if distinctAct r e then proposed r v e else none

theorem day_iff (r v e) :
    finalDay r v e=some true ↔
      afterProof r.claim e.act r.basis=true ∧
      (∀ x ∈ visible r, x.uid≠e.act.uid ∧ x.time≠e.act.time ∧ x.what.received≠some e.act.time) ∧
      (∃ ns, dates r v=some ns ∧ e.act.time.day ∈ ns) ∧ e.act.time.through r.horizon=true ∧
      Qualifies r.claim e.act ∧ e.act.what.units=r.claim.units ∧
      Standard.Allowed .together r.places e.place := by
  have k : finalDay r v e=some true ↔ distinctAct r e=true ∧ proposed r v e=some true := by
    cases z : distinctAct r e <;> simp [finalDay,z]
  simp [k,distinctAct,List.all_eq_true,proposed_iff,and_assoc]
end Dogma.Priority.Date
