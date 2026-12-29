import Dogma.RankedDate
import Dogma.Rescue
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Dogma.Priority.AnyTime





structure Check where
  debt : Bond
  issue : Issue
  source : Key
  finding : Finding
  deriving Repr, DecidableEq

structure Search where
  debt : Bond
  asOf : Moment
  needed : Bool
  completeness : Evidence
  incompatible : Bool
  notes : List Check
  deriving Repr, DecidableEq

def relevant (b : Bond) (c : Check) := c.debt==b && c.issue == .time

def obstructions (b : Bond) (q : Search) :=
  q.notes.filter fun c => relevant b c && c.finding != .missing

theorem blocks (b q c) : c∈obstructions b q ↔
    c∈q.notes ∧ c.debt=b ∧ c.issue=.time ∧ c.finding≠.missing := by
  simp [obstructions,List.mem_filter,relevant,and_assoc]

theorem gaps (b q) : obstructions b q=[] ↔
    ∀ c ∈ q.notes, c.debt=b → c.issue=.time → c.finding=.missing := by
  constructor
  · intro eq c m own matter
    apply Classical.byContradiction; intro bad
    have z := (blocks b q c).mpr ⟨m,own,matter,bad⟩
    rw [eq] at z; contradiction
  · intro h
    cases e : obstructions b q with
    | nil => rfl
    | cons c cs =>
      obtain ⟨m,x,y,u⟩ := (blocks b q c).mp (by rw [e]; simp)
      exact (u (h c m x y)).elim

inductive Answer where
  | anotherFile
  | unnecessary
  | incomplete (state : Evidence)
  | prior (records : List Check)
  | incompatibleNature
  | general (rule : Rule)
  deriving Repr, DecidableEq

def consult (b : Bond) (cut : Moment) (q : Search) :=
  if q.debt≠b ∨ q.asOf≠cut then Answer.anotherFile
  else if !q.needed then .unnecessary
  else if q.completeness≠.yes then .incomplete q.completeness
  else if obstructions b q≠[] then .prior (obstructions b q)
  else if q.incompatible then .incompatibleNature
  else .general (standard .time)

def Gap (b : Bond) (cut : Moment) (q : Search) :=
  q.debt=b ∧ q.asOf=cut ∧ q.needed=true ∧ q.completeness=.yes ∧
  (∀ c ∈ q.notes, c.debt=b → c.issue=.time → c.finding=.missing) ∧
  q.incompatible=false

theorem consult_iff (b cut q) :
    consult b cut q=.general ⟨314,0⟩ ↔ Gap b cut q := by
  simp only [Gap,←gaps,consult,standard]
  split
  · rename_i bad; constructor
    · intro h; contradiction
    · rintro ⟨a,d,_⟩; simp [a,d] at bad
  rename_i good
  simp at good
  obtain ⟨t,u⟩ := good
  cases a : q.needed <;> cases d : q.incompatible <;>
    by_cases e : q.completeness=.yes <;> by_cases g : obstructions b q=[] <;>
      simp [a,d,e,g,t,u]



theorem anyGround (b : Bond) (g : Ground) (cut q)
    (fit : Gap {b with basis:=g} cut q) :
    consult {b with basis:=g} cut q=.general ⟨314,0⟩ := (consult_iff ..).mpr fit

theorem exception {b cut q c} (m : c ∈ q.notes) (same : c.debt=b)
    (time : c.issue=.time) (found : c.finding≠.missing) :
    consult b cut q≠.general ⟨314,0⟩ := by
  intro h
  exact found (((consult_iff ..).mp h).2.2.2.2.1 c m same time)

def previous (b : Bond) (cut : Moment) (s : Subject) (q : Inquiry) : Search :=
  ⟨b,cut,q.needed,.yes,forbid s && q.clashWithNature,[⟨b,.time,1,layer q s⟩]⟩

theorem agrees (b cut s q) :
    consult b cut (previous b cut s q)=.general ⟨314,0⟩ ↔
    consideration s .time q=ContractRank.general := by
  have old : consideration s .time q=ContractRank.general ↔ Subsidiary s q := by
    rw [←accesses_iff s .time q,accesses,beq_iff_eq];rfl
  rw [consult_iff,old]
  cases s <;> simp [Gap,previous,forbid,Subsidiary]

def named (b : Bond) (cut : Moment) (k : ContractRank.Kind) (q : ContractRank.Layers) : Search :=
  ⟨b,cut,q.question.needed,.yes,false,
    [⟨b,.time,1,q.question.specific⟩,⟨b,.time,2,q.question.otherLaw⟩,
     ⟨b,.time,3,if k=.supply then q.sale else .missing⟩,⟨b,.time,4,q.contract⟩]⟩

theorem contract (b cut k q) (different : b.debtor≠b.creditor) (origin : b.basis=.agreement) :
    consult b cut (named b cut k q)=.general ⟨314,0⟩ ↔
    ContractRank.choose b k q=some ContractRank.general := by
  rw [consult_iff,ContractRank.reaches]
  cases k <;> simp [Gap,named,ContractRank.Reach,different,origin,and_assoc]

end Dogma.Priority.AnyTime
