import Dogma.OptionalDemandResult
import Dogma.Instalments





set_option autoImplicit false
namespace Dogma.Optional.Filing
open Alternative Time Demand

structure File where
  i : Input
  parts : Instalments.Policy
  statement : Option Step := none
  deriving Repr, DecidableEq

inductive Status where
  | outside (reason : Scope)
  | conflict | before | ready
  deriving Repr, DecidableEq

def Separate (f : File) :=
  ∀ e, f.statement = some e → e.uid ∉ identifiers f.i.h

def Valid (f : File) := Demand.Valid f.i ∧ Separate f

def status (f : File) : Status :=
  if scope f.i.x f.i.z ≠ .applicable then .outside (scope f.i.x f.i.z)
  else if !compatible f.i.h || discrepancy f.i.a f.i.z f.i.t f.i.h ||
      f.statement.any (fun e => decide (e.uid ∈ identifiers f.i.h)) then .conflict
  else if f.i.a.fromTime.through f.i.t then .ready else .before

theorem status_iff (f) : status f = .ready ↔ Valid f := by
  unfold status
  rw [Valid,← Demand.ready_iff]
  cases k : f.statement <;>
    simp [Separate,k,Demand.ready,Option.any,and_assoc,and_left_comm,and_comm] <;>
    repeat' first | split | simp_all
  all_goals intro _ h; simp_all
  intro h; simp_all

theorem conflict_iff (f : File) (a : scope f.i.x f.i.z = .applicable) :
    status f = .conflict ↔ ¬ Consistent f.i.h ∨
      discrepancy f.i.a f.i.z f.i.t f.i.h = true ∨ ¬ Separate f := by
  cases k : f.statement <;> cases j : compatible f.i.h <;>
    cases d : discrepancy f.i.a f.i.z f.i.t f.i.h <;>
    simp [status,a,k,j,d,Option.any,Separate,← compatible_iff] <;>
    split <;> simp_all



inductive Voice where
  | absent | wrongSide | unrelated | main | backup
  deriving Repr, DecidableEq

def forward (i : Input) (s : Step) :=
  s.what.actor == i.a.d && s.what.to == i.a.k

def voice (f : File) : Voice :=
  match f.statement with
  | none => .absent
  | some e =>
    if !forward f.i e then .wrongSide
    else if e.what.responseTo.isSome then .unrelated
    else if matchesStep f.i.a f.i.z.backup f.i.t f.i.a.d f.i.a.k e then .backup
    else if matchesStep f.i.a f.i.z.principal f.i.t f.i.a.d f.i.a.k e then .main
    else .unrelated

abbrev Directed (i : Input) (s : Step) :=
  At i.a i.z.backup i.t i.a.d i.a.k s

theorem voice_iff (f : File) :
    voice f = .backup ↔ ∃ e, f.statement = some e ∧
      e.what.responseTo = none ∧ Directed f.i e := by
  cases k : f.statement with
  | none => simp [voice,k]
  | some e =>
    have n : e.what.responseTo.isSome = false ↔ e.what.responseTo = none := by
      cases e.what.responseTo <;> simp
    simp only [voice,k,Option.some.injEq,exists_eq_left']
    by_cases a : Directed f.i e
    · simp [show forward f.i e = true by simp [forward,a.2.2.1,a.2.2.2.1],
        (at_iff ..).mpr a,n,a]
    · simp [Directed] at a
      simp [Directed,at_iff,a]
      repeat' first | split | simp_all


def holder (f : File) (p : Person) : Option Bool :=
  if status f = .ready then some (p == f.i.z.authorized) else none

theorem holder_iff (f p) : holder f p = some true ↔ Valid f ∧ p = f.i.a.d := by
  by_cases v : Valid f
  · have a : f.i.z.authorized = f.i.a.d := ((optional_iff ..).mp v.1.1.1).2.2.2.2.1
    simp [holder,status_iff,v,a]
  · simp [holder,status_iff,v]

inductive Slot where
  | recorded | vacant | full | fixed | collision
  deriving Repr, DecidableEq

def Fresh (f : File) (s : Step) :=
  s.uid ∉ identifiers f.i.h ∧ s.uid ∉ EventKeys.opt f.statement

def fresh (f : File) (s : Step) :=
  decide (s.uid ∉ identifiers f.i.h) && decide (s.uid ∉ EventKeys.opt f.statement)

def slot (f : File) (s : Step) : Slot :=
  match f.i.h.tender with
  | some b =>
    if s = b.start then .recorded
    else if f.i.h.primary = some s ∨ fresh f s then .fixed else .collision
  | none =>
    if f.i.h.primary = some s ∨ f.i.h.reserve = some s then .recorded
    else if !fresh f s then .collision
    else if f.i.h.primary = none ∨ f.i.h.reserve = none then .vacant else .full

def Room (f : File) (s : Step) : Prop :=
  match f.i.h.tender with
  | some b => s = b.start
  | none => f.i.h.primary = some s ∨ f.i.h.reserve = some s ∨
      ((f.i.h.primary = none ∨ f.i.h.reserve = none) ∧ Fresh f s)

def Slot.available : Slot → Bool
  | .recorded | .vacant => true
  | _ => false

theorem fresh_iff (f s) : fresh f s = true ↔ Fresh f s := by simp [fresh,Fresh]

theorem slot_iff (f s) : (slot f s).available = true ↔ Room f s := by
  cases k : f.i.h.tender <;>
    simp only [slot,Room,k,← fresh_iff] <;>
    repeat' first | split | simp_all [Slot.available,or_assoc]
  exact Or.elim (show f.i.h.primary = some s ∨ f.i.h.reserve = some s by assumption)
    Or.inl (fun h => Or.inr (Or.inl h))

theorem slot_diagnosis (f : File) (s) (n : f.i.h.tender = none) :
    (slot f s = .collision ↔ ¬ Recorded f.i s ∧ ¬ Fresh f s) ∧
    (slot f s = .full ↔ ¬ Recorded f.i s ∧ Fresh f s ∧
      f.i.h.primary ≠ none ∧ f.i.h.reserve ≠ none) := by
  have eq : Recorded f.i s ↔ f.i.h.primary = some s ∨ f.i.h.reserve = some s := by
    simp [Recorded,startOf,n,or_comm]
  simp only [slot,n,eq,← fresh_iff]
  by_cases k : f.i.h.primary = some s ∨ f.i.h.reserve = some s
  · simp only [if_pos k,k]; simp
  · simp only [if_neg k,k]
    cases fresh f s <;> simp <;> split <;> simp_all



def mayPropose (r : Rule) (f : File) (s : Step) : Option Verdict :=
  if status f = .ready ∧ (slot f s).available then some (right r f.i s) else none

theorem answer_iff (r f s v) :
    mayPropose r f s = some v ↔ Valid f ∧ Room f s ∧ right r f.i s = v := by
  unfold mayPropose
  simp only [← status_iff,← slot_iff,← and_assoc]
  split <;> simp_all

theorem missing_iff (r f s) :
    mayPropose r f s = none ↔ ¬ Valid f ∨ ¬ Room f s := by
  by_cases v : Valid f <;> simp [mayPropose,status_iff,slot_iff,v]

theorem mayPropose_iff (r f s) :
    mayPropose r f s = some .yes ↔ Valid f ∧ Room f s ∧ Directed f.i s ∧ Window r f.i s := by
  rw [answer_iff,right_iff]

theorem priority_iff (r f s) :
    mayPropose r f s = some .priority ↔ Valid f ∧ Room f s ∧ Directed f.i s ∧
      ¬ Obstacle r f.i s Before ∧ Obstacle r f.i s Eq := by
  rw [answer_iff,right_priority]

theorem denial_iff (r f s) :
    mayPropose r f s = some .no ↔ Valid f ∧ Room f s ∧ (¬ Directed f.i s ∨
      (r = .deadline ∧ f.i.a.deadline.earlier s.time = true) ∨ Obstacle r f.i s Before) := by
  rw [answer_iff,right_no]

theorem wrong_side (r f s) (v : Valid f) (a : Room f s) (h : forward f.i s = false) :
    mayPropose r f s = some .no := by
  apply (denial_iff ..).mpr
  refine ⟨v,a,.inl (fun d => ?_)⟩
  simp [forward,d.2.2.1,d.2.2.2.1] at h

theorem debtor_only (r f s) (h : mayPropose r f s = some .yes) :
    holder f s.what.actor = some true ∧ s.what.actor ≠ f.i.a.k ∧
    s.what.to = f.i.a.k ∧ menu f.i.t f.i.x f.i.z.backup = some false := by
  obtain ⟨v,_,a,_⟩ := (mayPropose_iff ..).mp h
  have p := ((optional_iff ..).mp v.1.1.1).2
  exact ⟨(holder_iff ..).mpr ⟨v,a.2.2.1⟩,a.2.2.1 ▸ p.1.1,
    a.2.2.2.1, Menu.reserveNever _ _ v.1.1.1 _⟩

theorem locked (r f b) (t : f.i.h.tender = some b) (s y) :
    mayPropose r f s = some y ↔ Valid f ∧ s = b.start ∧ proposal r f.i = y := by
  rw [answer_iff]
  simp only [Room,t,proposal]
  by_cases e : s = b.start <;> simp [e]


def swap (f : File) : File :=
  {f with i := {f.i with h := {f.i.h with primary := f.i.h.reserve, reserve := f.i.h.primary}}}

private theorem exchange (a b : Key) (l : List Key) :
    EventKeys.distinct (a :: b :: l) = EventKeys.distinct (b :: a :: l) := by
  have comm : (a != b) = (b != a) := by
    apply Bool.eq_iff_iff.mpr
    simp only [bne_iff_ne]
    exact ne_comm
  simp only [EventKeys.distinct,List.all_cons,comm,Bool.and_comm,Bool.and_assoc,Bool.and_left_comm]

theorem swap_facts (f : File) (n : f.i.h.tender = none) (u : Key) :
    compatible (swap f).i.h = compatible f.i.h ∧
    (u ∈ identifiers (swap f).i.h ↔ u ∈ identifiers f.i.h) := by
  cases a : f.i.h.primary <;> cases b : f.i.h.reserve <;>
    simp [swap,compatible,identifiers,startOf,n,a,b,EventKeys.opt,Option.all,
      or_comm,or_assoc,or_left_comm]
  exact exchange _ _ _

theorem swap_status (f : File) (n : f.i.h.tender = none) : status (swap f) = status f := by
  have a := (swap_facts f n 0).1
  have b (u) := (swap_facts f n u).2
  have c : discrepancy (swap f).i.a (swap f).i.z (swap f).i.t (swap f).i.h =
      discrepancy f.i.a f.i.z f.i.t f.i.h := rfl
  simp only [status,a,b,c]
  rfl

theorem swap_slot (f : File) (n : f.i.h.tender = none) (s) : slot (swap f) s = slot f s := by
  have q : fresh (swap f) s = fresh f s := by
    simp only [fresh,(swap_facts f n s.uid).2]
    rfl
  simp only [slot,q]
  simp [swap,n,or_comm]

theorem swap_iff (r) (f : File) (n : f.i.h.tender = none) (s) :
    mayPropose r (swap f) s = mayPropose r f s := by
  simp only [mayPropose,swap_slot f n,swap_status f n]
  rfl

private theorem insert_id (i : Input) (n : i.h.tender = none) (k : i.h.reserve = none)
    (s : Step) (v : Demand.Valid i) :
    Consistent {i.h with reserve := some s} ↔ s.uid ∉ identifiers i.h := by
  have add : EventKeys.Unique (s.uid :: identifiers i.h) ↔ s.uid ∉ identifiers i.h := by
    exact ⟨fun h => by cases h; assumption,fun h => .add h v.2.1.2⟩
  rw [← add,← EventKeys.distinct_iff,← compatible_iff]
  cases p : i.h.primary <;>
    simp [compatible,identifiers,n,k,p,startOf,EventKeys.opt,Option.all]
  exact exchange _ _ _

private theorem original (r) (f : File) (s y) (st : f.statement = none)
    (n : f.i.h.tender = none) :
    Demand.mayPropose r f.i s = some y ↔
    mayPropose r f s = some y ∧
      (f.i.h.primary = some s ∨ f.i.h.reserve = some s ∨ f.i.h.reserve = none) := by
  have orig : Demand.mayPropose r f.i s = some y ↔
      Demand.Valid f.i ∧ Candidate f.i s ∧ right r f.i s = y := by
    unfold Demand.mayPropose
    split <;> rename_i h <;> simp only [Bool.and_eq_true,ready_iff,candidate_iff] at h
    · simp [h.1,h.2]
    · exact iff_of_false (by simp) (fun z => h ⟨z.1,z.2.1⟩)
  rw [orig,answer_iff]
  have sep : Separate f := by simp [Separate,st]
  by_cases v : Demand.Valid f.i
  · by_cases a : f.i.h.primary = some s
    · simp [Valid,sep,v,Candidate,n,a,Room]
    by_cases b : f.i.h.reserve = some s
    · simp [Valid,sep,v,Candidate,n,b,Room]
    by_cases p : f.i.h.reserve = none
    · have u := insert_id _ n p s v
      simp only [n] at u
      simp [Valid,sep,v,Candidate,n,a,b,p,Room,Fresh,st,EventKeys.opt,u]
    · simp [Valid,sep,v,Candidate,n,a,b,p]
  · simp [Valid,v]



theorem both_forms (r) (f : File) (s y) (st : f.statement = none)
    (n : f.i.h.tender = none) :
    mayPropose r f s = some y ↔
      Demand.mayPropose r f.i s = some y ∨ Demand.mayPropose r (swap f).i s = some y := by
  rw [original r f s y st n,original r (swap f) s y st n,swap_iff _ f n]
  refine ⟨fun h => ?_,fun h => h.elim And.left And.left⟩
  have a := ((answer_iff ..).mp h).2.1
  simp only [Room,n] at a
  rcases a with a | a | ⟨a|a,_⟩
  · exact .inl ⟨h,.inl a⟩
  · exact .inl ⟨h,.inr (.inl a)⟩
  · exact .inr ⟨h,.inr (.inr a)⟩
  · exact .inl ⟨h,.inr (.inr a)⟩



theorem slot_gap (r) (f : File) (s y) (st : f.statement = none)
    (n : f.i.h.tender = none) :
    (mayPropose r f s = some y ∧ Demand.mayPropose r f.i s = none) ↔
      Valid f ∧ f.i.h.primary = none ∧ f.i.h.reserve ≠ none ∧
      Fresh f s ∧ right r f.i s = y := by
  constructor
  · rintro ⟨q,o⟩
    have lose := (original r f s y st n).mpr
    rw [o] at lose
    obtain ⟨v,a,h⟩ := (answer_iff ..).mp q
    have b : f.i.h.reserve ≠ none := fun e => by cases lose ⟨q,.inr (.inr e)⟩
    simp only [Room,n] at a
    rcases a with u | u | ⟨m,t⟩
    · cases lose ⟨q,.inl u⟩
    · cases lose ⟨q,.inr (.inl u)⟩
    · exact ⟨v,m.resolve_right b,b,t,h⟩
  · rintro ⟨v,p,b,t,h⟩
    refine ⟨(answer_iff ..).mpr ⟨v,?_,h⟩,?_⟩
    · simp [Room,n,p,t]
    · cases k : Demand.mayPropose r f.i s with
      | none => rfl
      | some z =>
        have m := ((original r f s z st n).mp k).2
        have e : f.i.h.reserve = some s := by simpa [p,b] using m
        exact False.elim (t.1 (by simp [identifiers,p,startOf,n,e,EventKeys.opt]))

theorem old_locked (r) (f : File) (s) (st : f.statement = none) (b)
    (n : f.i.h.tender = some b) :
    mayPropose r f s = Demand.mayPropose r f.i s := by
  have v : (status f = .ready) ↔ Demand.Valid f.i := by
    simp [status_iff,Valid,Separate,st]
  have e : (status f = .ready ∧ (slot f s).available = true) ↔
      (Demand.ready f.i && candidate f.i s) = true := by
    simp [v,slot_iff,Room,n,candidate_iff,Candidate,ready_iff]
  unfold mayPropose Demand.mayPropose
  split
  · next h => rw [if_pos (e.mp h)]
  · next h => rw [if_neg (mt e.mpr h)]

end Dogma.Optional.Filing
