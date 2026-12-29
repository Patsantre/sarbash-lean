import Dogma.PluralOneExpense



set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Dogma.Plural.External.Schedule.Expense
open ShareBack Contract Passive

def active (r : Request) (d : Deed) :=
  d.duty.deal==(duty r).deal && d.duty.key==(duty r).key &&
    d.startAt.through r.x.asOf && allParties d r.signatures &&
    (d.duty != duty r || d.payer==r.payer)

def Applies (r : Request) (d : Deed) :=
  d.duty.deal=(duty r).deal ∧ d.duty.key=(duty r).key ∧
    d.startAt.through r.x.asOf=true ∧
    (∀ p∈d.duty.group.payers.ids,∃ a∈r.signatures,
      a.who=p ∧ a.deed=d ∧ a.signed.through d.startAt=true) ∧
    (d.duty≠duty r ∨ d.payer=r.payer)

theorem applicable (r d) : active r d=true ↔ Applies r d := by
  simp [active,Applies,assent,and_assoc]

theorem signed (r d) (h : Applies r d) :
    ∃ a∈r.signatures,a.deed=d := by
  obtain ⟨a,m,_,s,_⟩ := h.2.2.2.1 d.duty.group.payers.one (by simp [Parties.Side.ids])
  exact ⟨a,m,s⟩

def standard (r : Request) :=
  confirmed r && r.signatures.all fun a => !active r a.deed

def Ordinary (r : Request) := Known r ∧ ∀ d,¬Applies r d

theorem ordinary (r) : standard r=true ↔ Ordinary r := by
  simp only [standard,Bool.and_eq_true,proved,List.all_eq_true,Bool.not_eq_true',
    Bool.eq_false_iff,ne_eq,applicable,Ordinary]
  exact and_congr_right fun _ => ⟨fun h d g =>
    let ⟨a,m,s⟩ := signed _ _ g
    h a m (s.symm ▸ g),fun h a _ => h a.deed⟩

def othersDue (f : Request) := (names f).filter fun p => p != f.payer
def unit (r : Request) := Ratio.mk (duty r).face (names r).length
def together (r : Request) := Ratio.mk ((duty r).face*(othersDue r).length) (names r).length

def initial (r : Request) (p : Person) :=
  if standard r && decide (p∈othersDue r) then some (unit r) else none

theorem eligible (r p q) : initial r p=some q ↔
    Ordinary r ∧ p∈names r ∧ p≠r.payer ∧ q=unit r := by
  rw [initial,ite_some_none_eq_some]
  simp [othersDue,ordinary,List.mem_filter,and_assoc,show unit r=q ↔ q=unit r from eq_comm]

theorem number (f : Request) (h : Paid f) :
    (othersDue f).length+1=(names f).length := by
  have ok : Frame (duty f) := ((JointDuty.determined_iff ..).mp h.1).1
  have p := h.2.2.1
  have eq := (computed (names f) 1).1
  have d : Many.Distinct ((equalTable (names f) 1).map Prod.fst) := by rw [eq];exact ok.1
  have k := count _ f.payer d (by rw [eq];exact p)
  have size (xs : Table) :
      (others f.payer xs).length=((xs.map Prod.fst).filter (fun j => j != f.payer)).length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      unfold others at *
      cases w : x.1 != f.payer <;> simp [List.filter,w,ih]
  rw [size,eq] at k
  simpa [othersDue,equalTable] using k


theorem conserved (r) (h : Ordinary r) :
    0<(unit r).count ∧ (unit r).count=(together r).count ∧
      (unit r).total+(together r).total=(duty r).face*(unit r).count ∧
      defaultPart (duty r) .payers r.payer=some (unit r) ∧ initial r r.payer=none := by
  have f : Frame (duty r) := ((JointDuty.determined_iff ..).mp h.1.1.1).1
  have p := h.1.1.2.2.1
  refine ⟨?_,rfl,?_,(Plural.default_iff ..).mpr ⟨f,p,rfl,rfl⟩,
    by simp [initial,othersDue,List.mem_filter]⟩
  · simp only [unit,←number r h.1.1]; exact Nat.zero_lt_succ _
  · simp only [unit,together,←number r h.1.1,Nat.mul_add,Nat.mul_one];omega

def sole (r : Request) (d : Deed) :=
  active r d && d.duty==duty r && d.payer==r.payer &&
    r.signatures.all (fun a => !active r a.deed || a.deed==d)

def Sole (r : Request) (d : Deed) :=
  Applies r d ∧ d.duty=duty r ∧ d.payer=r.payer ∧ ∀ t,Applies r t → t=d

theorem unique (r d) : sole r d=true ↔ Sole r d := by
  simp only [sole,Bool.and_eq_true,applicable,beq_iff_eq,List.all_eq_true,
    Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,Sole,and_assoc]
  constructor
  · rintro ⟨b,m,p,h⟩
    refine ⟨b,m,p,?_⟩
    intro t g
    obtain ⟨a,i,e⟩ := signed _ _ g
    subst t
    exact (h a i).resolve_left (fun q => q g)
  rintro ⟨b,m,p,h⟩
  exact ⟨b,m,p,fun a _ => Classical.or_iff_not_imp_left.mpr (fun u => h a.deed (Classical.byContradiction u))⟩

def special (r : Request) (d : Deed) :=
  if confirmed r && sole r d then usually (duty r) r.payer (.set (accord d r.signatures))
  else none

theorem agreed (r d z) : special r d=some z ↔ Known r ∧ Sole r d ∧
    usually (duty r) r.payer (.set (accord d r.signatures))=some z := by
  unfold special
  split <;> rename_i h <;> simp only [Bool.and_eq_true,proved,unique] at h <;> simp [← and_assoc,h]

theorem exclusive (r d z) (h : special r d=some z) :
    (∀ p,initial r p=none) ∧
    (∀ b q,special r b=some q → b=d ∧ q=z) ∧
    (∀ j k,about r.x.c j k=true → balance r.x j k=some 0) := by
  obtain ⟨known,only,_⟩ := (agreed ..).mp h
  have ng : standard r=false := Bool.eq_false_iff.mpr fun w =>
    ((ordinary ..).mp w).2 d only.1
  refine ⟨fun p => by simp [initial,ng],?_,fun j k m => (everyone _ known.1 j k m).1⟩
  intro b q ok
  have e := only.2.2.2 b ((agreed ..).mp ok).2.1.1
  subst b
  exact ⟨rfl,Option.some.inj (ok.symm.trans h)⟩
end Dogma.Plural.External.Schedule.Expense
