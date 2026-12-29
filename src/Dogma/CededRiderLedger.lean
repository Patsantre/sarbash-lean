import Dogma.CededRiderEntry
set_option autoImplicit false
namespace Dogma.Cession.CededRecords.Rider
variable (f : File) (r : Riders) (v : Reading)

def full := f.inventoryFull && f.lines.all
  (fun a => !required f a || supplied f r v a)
def missing := f.lines.any (fun a => state f r v a == .pending)
def sound := f.lines.all (clear f r)

def Whole :=
  f.inventoryFull=true ∧ ∀ a ∈ f.lines, Required f a → GivenHere f r v a

theorem full_iff : full f r v=true ↔ Whole f r v := by
  have test (a) : (!required f a || supplied f r v a)=true ↔
      (Required f a → GivenHere f r v a) := by
    rw [←required_iff,←given_iff]
    cases required f a <;> cases supplied f r v a <;> decide
  simp only [full,Bool.and_eq_true,List.all_eq_true,test,Whole]

theorem missing_iff : missing f r v=true ↔
    ∃ a ∈ f.lines, Required f a ∧ ¬ GivenHere f r v a ∧ Closed f a := by
  simp only [missing,List.any_eq_true,beq_iff_eq,(state_iff f r v _).2.2.1]

def finding : Evidence :=
  if !readable f || !sound f r then .conflict
  else if full f r v then .yes else if missing f r v then .no else .unknown

def Available := Readable f ∧ ∀ a ∈ f.lines, Consistent f r a

theorem available : (readable f && sound f r)=true ↔ Available f r := by
  simp [readable,sound,Available,Readable,Many.distinct_iff,List.all_eq_true,clear_iff]

theorem result :
    (finding f r v=.yes ↔ Available f r ∧ Whole f r v) ∧
    (finding f r v=.no ↔ Available f r ∧
      ∃ a ∈ f.lines, Required f a ∧ ¬ GivenHere f r v a ∧ Closed f a) ∧
    (finding f r v=.conflict ↔ ¬ Available f r) ∧
    (finding f r v=.unknown ↔ Available f r ∧ ¬ Whole f r v ∧ ¬missing f r v=true) := by
  have excl : full f r v=true → missing f r v=true → False := by
    intro h n
    obtain ⟨a,i,k,u,_⟩ := (missing_iff ..).mp n
    exact u (((full_iff ..).mp h).2 a i k)
  rw [←available,←full_iff,←missing_iff]
  unfold finding
  cases readable f <;> cases sound f r <;>
    cases h : full f r v <;> cases j : missing f r v <;>
    first | decide | exact (excl h j).elim

structure Result where
  share : Share
  mail : Option Mail.WithoutLetter.Reply
  status : Evidence
  lines : Option (List Entry)


def check : Option Result :=
  (title f.g f.cut).map (fun s =>
    ⟨s,debtor f.lot f.cut f.post,finding f r v,
      if readable f && sound f r then some (f.lines.map (entry f r v)) else none⟩)

theorem check_iff (y) : check f r v=some y ↔
    Acquired f.g f.cut y.share ∧ y.mail=debtor f.lot f.cut f.post ∧
    y.status=finding f r v ∧
    ((y.lines=some (f.lines.map (entry f r v)) ∧ Available f r) ∨
      (y.lines=none ∧ ¬Available f r)) := by
  rw [←available,←title_iff]
  cases y
  cases titleEq : title f.g f.cut <;> cases h : readable f && sound f r <;>
    simp [check,titleEq,h,eq_comm,and_assoc]

theorem finished (s) :
    (∃ y, check f r v=some y ∧ y.share=s ∧ y.status=.yes) ↔
    Acquired f.g f.cut s ∧ Available f r ∧ Whole f r v := by
  constructor
  · rintro ⟨y,h,rfl,k⟩
    obtain ⟨a,_,b,_⟩ := (check_iff ..).mp h
    exact ⟨a,(result f r v).1.mp (b.symm.trans k)⟩
  · rintro ⟨a,u,t⟩
    exact ⟨⟨s,_,_,some _⟩,(check_iff ..).mpr
      ⟨a,rfl,rfl,Or.inl ⟨rfl,u⟩⟩,rfl,(result f r v).1.mpr ⟨u,t⟩⟩

theorem older (s) (clearAll : ∀ a ∈ f.lines, Consistent f r a) :
    (∃ y, check f r .preserve=some y ∧ y.share=s ∧ y.status=.yes) ↔
    ∃ y z, run f=some y ∧ y.share=s ∧ y.forBuyer=some z ∧ z.complete=.yes := by
  have same (a) : GivenHere f r .preserve a ↔ Given f a := by
    simp [GivenHere,Given,Fits]
  rw [finished,complete_iff]
  have ok : Available f r ↔ Readable f := ⟨And.left,fun h => ⟨h,clearAll⟩⟩
  simp only [ok,Whole,same,Given]

end Dogma.Cession.CededRecords.Rider
