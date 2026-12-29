import Dogma.VoluntaryBonusChoice




set_option autoImplicit false
namespace Dogma.Conditions.VoluntaryBonus
open Music



def principal (f : File) (x instruct : Bool) :=
  if accrues f x (liked f.music f.cut) instruct then rest f else 0

def breachOnRefusal (f : File) (x : Bool) :=
  accrues f x (liked f.music f.cut) false && decide (0 < rest f)

def fires (f : File) (x : Bool) (c : Clause) :=
  match c.trigger with
  | .breach => breachOnRefusal f x
  | .refusal => event f x (liked f.music f.cut) && decide (0 < rest f)

def measures (f : File) (x : Bool) := f.clauses.filter (fires f x)

structure Answer where
  control : Power
  unpaid : Nat
  court : Nat
  other : List Clause
  deriving Repr, DecidableEq

def evaluate (f : File) : Option Answer :=
  if ready f then
    (power f).map fun p => ⟨p, rest f, principal f f.outside false, measures f f.outside⟩
  else none



def recognize (f : File) :=
  (evaluate f).map fun r =>
    r.control == .absolute f.music.bonus.debtor && r.court == 0 && r.other.isEmpty

variable {f : File} {n : Nat}

theorem History.amount (h : History f n) : rest f = n := ((ready_iff ..).mpr h).2

theorem History.positive (h : History f n) : 0 < n := h.2.2.2.2.2.1.1

theorem History.approved (h : History f n) : liked f.music f.cut = true := h.2.2.2.1

theorem History.current (h : History f n) : f.outside ∈ f.pass := h.2.2.2.2.1



theorem History.approval (h : History f n) :
    ∃ e ∈ f.music.approvals, e.deal = f.music.concert.deal ∧
      e.what.patron = f.music.bonus.debtor ∧ e.what.musician = f.music.bonus.creditor ∧
      e.what.appearance = f.music.concert.what ∧
      f.music.concert.time.earlier e.time = true ∧ e.time.earlier f.cut = true := by
  obtain ⟨e,m,d,v,u⟩ := (liked_iff ..).mp h.approved
  exact ⟨e,m,d,congrArg Approval.patron v,congrArg Approval.musician v,
    congrArg Approval.appearance v,u⟩

theorem History.principal_iff (h : History f n) (x i : Bool) :
    principal f x i = n ↔ x ∈ f.pass ∧ (f.step = .approval ∨ i = true) := by
  have ne := Nat.ne_of_gt h.positive
  simp only [principal, h.amount, accrues_iff, h.approved, true_and]
  split <;> simp_all [Ne.symm ne]

theorem History.fires_iff (h : History f n) (x : Bool) (c : Clause) :
    fires f x c = true ↔ x ∈ f.pass ∧ (f.step = .approval ∨ c.trigger = .refusal) := by
  cases t : c.trigger <;>
    simp [fires,t,breachOnRefusal,accrues_iff,h.approved,h.amount,h.positive,event]

theorem History.measures_iff (h : History f n) (x : Bool) (c : Clause) :
    c ∈ measures f x ↔ c ∈ f.clauses ∧ x ∈ f.pass ∧
      (f.step = .approval ∨ c.trigger = .refusal) := by
  simp only [measures,List.mem_filter,h.fires_iff]



def specification (f : File) (n : Nat) : Answer :=
  ⟨if false ∈ f.pass ∧ true ∈ f.pass then .absolute f.music.bonus.debtor
     else .mixed f.music.bonus.debtor,
   n, if f.step = .approval then n else 0,
   f.clauses.filter (fun c => decide (f.step = .approval ∨ c.trigger = .refusal))⟩

theorem History.control (h : History f n) : power f = some (specification f n).control := by
  unfold specification
  dsimp only
  split
  · exact (power_iff f).mpr ⟨h.1,distinct_parties _ h.2.1,(everyBool _).mpr (by assumption)⟩
  · rename_i bad
    apply (mixed_iff f).mpr
    refine ⟨h.1,distinct_parties _ h.2.1,⟨_,h.current⟩,?_⟩
    by_cases u : false ∈ f.pass
    · exact ⟨true, fun v => bad ⟨u,v⟩⟩
    · exact ⟨false,u⟩

theorem History.output (h : History f n) : evaluate f = some (specification f n) := by
  have eq : fires f f.outside =
      fun c => decide (f.step = .approval ∨ c.trigger = .refusal) := by
    funext c
    have ext (b d : Bool) : b = d ↔ (b = true ↔ d = true) := by cases b <;> cases d <;> decide
    apply (ext ..).mpr
    simp only [h.fires_iff,h.current,true_and,decide_eq_true_eq]
  rw [evaluate, if_pos ((ready_iff _ _).mpr h).1, h.control]
  simp [Option.map,specification,measures,eq,principal,accrues_iff,h.current,h.approved,h.amount]

theorem evaluate_iff (g : File) (r : Answer) :
    evaluate g = some r ↔ History g r.unpaid ∧ r = specification g r.unpaid := by
  constructor
  · intro ok
    have check : ready g = true := by
      cases q : ready g
      · simp [evaluate,q] at ok
      · rfl
    have h := (ready_iff g (rest g)).mp ⟨check,rfl⟩
    have same := Option.some.inj (ok.symm.trans h.output)
    rw [same]
    exact ⟨h,rfl⟩
  · rintro ⟨h,e⟩
    exact h.output.trans (congrArg some e.symm)

theorem noAnswer_iff (g : File) :
    evaluate g = none ↔ ¬∃ k, History g k := by
  constructor
  · rintro a ⟨k,h⟩
    rw [h.output] at a
    contradiction
  · intro bad
    cases q : evaluate g
    · rfl
    · exact False.elim (bad ⟨_,((evaluate_iff ..).mp q).1⟩)

theorem other_iff {r : Answer} (ok : evaluate f = some r) (c : Clause) :
    c ∈ r.other ↔ c ∈ f.clauses ∧ (f.step = .approval ∨ c.trigger = .refusal) := by
  rw [((evaluate_iff ..).mp ok).2]
  simp only [specification,List.mem_filter,decide_eq_true_eq]

theorem court_iff (g : File) (k : Nat) (positive : 0 < k) :
    (∃ r, evaluate g = some r ∧ r.court = k) ↔ History g k ∧ g.step = .approval := by
  constructor
  · rintro ⟨r,q,e⟩
    obtain ⟨h,a⟩ := (evaluate_iff ..).mp q
    rw [a] at e
    simp only [specification] at e
    split at e
    · exact ⟨e ▸ h,by assumption⟩
    · omega
  · rintro ⟨h,s⟩
    exact ⟨_,h.output,by simp [specification,s]⟩


def reading (s : Step) : Music.Reading :=
  match s with
  | .instruction => .author
  | .approval => .bindingApproval

theorem music_bridge {r : Answer} (ok : evaluate f = some r) :
    Music.collectible (reading f.step) f.music f.cut = some r.court := by
  obtain ⟨h,e⟩ := (evaluate_iff ..).mp ok
  rw [e]
  cases u : f.step
  · simp only [specification,u,if_true,reading]
    apply (Music.alternative_iff _ _ _ r.unpaid h.positive).mpr
    exact ⟨by simp [inScope,h.2.1,h.2.2.1],rfl,h.approved,h.2.2.2.2.2.1.2⟩
  · simpa [reading,specification,u] using (Music.never_forced _ _).mpr h.2.1

def NeedsBreach (g : File) := ∀ c ∈ g.clauses, c.trigger = .breach

theorem noDirect_iff (cs : List Clause) :
    (cs.filter (fun c => decide (c.trigger = .refusal))).isEmpty = true ↔
    ∀ c ∈ cs, c.trigger = .breach := by
  induction cs with
  | nil => simp [List.isEmpty]
  | cons c cs ih =>
    cases t : c.trigger
    · simp [List.filter,t,ih]
    · simp [List.filter,t,List.isEmpty]

theorem History.test (h : History f n) :
    recognize f = some true ↔ LastWord f ∧ NeedsBreach f := by
  rw [recognize,h.output,lastWord_iff,everyBool]
  cases t : f.step
  · simp [specification,t,Nat.ne_of_gt h.positive]
  · by_cases u : false ∈ f.pass ∧ true ∈ f.pass <;>
      simp [specification,t,u,noDirect_iff,NeedsBreach]

theorem noTest_iff (g : File) : recognize g = none ↔ ¬∃ k, History g k := by
  rw [← noAnswer_iff,recognize]
  cases evaluate g <;> simp

theorem recognize_iff (g : File) :
    recognize g = some true ↔ ∃ k, History g k ∧ LastWord g ∧ NeedsBreach g := by
  constructor
  · intro ok
    have h : ∃ k, History g k := by
      cases q : evaluate g
      · simp [recognize,q] at ok
      · exact ⟨_,((evaluate_iff ..).mp q).1⟩
    obtain ⟨k,q⟩ := h
    exact ⟨k,q,q.test.mp ok⟩
  · rintro ⟨_,h,u⟩
    exact h.test.mpr u



theorem rejected_iff (g : File) :
    recognize g = some false ↔ ∃ k, History g k ∧
      ((∃ x, x ∉ g.pass) ∨ g.step = .approval ∨
        ∃ c ∈ g.clauses, c.trigger = .refusal) := by
  have list (cs : List Clause) : (¬∀ c ∈ cs, c.trigger = .breach) ↔
      ∃ c ∈ cs, c.trigger = .refusal := by
    induction cs with
    | nil => simp
    | cons c cs ih => cases t : c.trigger <;> simp [t,ih]
  have reason : ¬(LastWord g ∧ NeedsBreach g) ↔
      ((∃ x, x ∉ g.pass) ∨ g.step = .approval ∨
        ∃ c ∈ g.clauses, c.trigger = .refusal) := by
    cases s : g.step <;> by_cases l : false ∈ g.pass <;> by_cases r : true ∈ g.pass <;>
      simp [lastWord_iff,NeedsBreach,everyBool,someBool,s,l,r,list]
  simp only [← reason]
  constructor
  · intro no
    cases q : evaluate g
    · simp [recognize,q] at no
    · have h := ((evaluate_iff ..).mp q).1
      refine ⟨_,h,?_⟩
      intro y
      rw [h.test.mpr y] at no
      contradiction
  · rintro ⟨_,h,bad⟩
    cases q : recognize g with
    | none => exact False.elim ((noTest_iff _).mp q ⟨_,h⟩)
    | some b =>
      cases b
      · rfl
      · exact False.elim (bad (h.test.mp q))



def SafeRefusal (g : File) (k : Nat) :=
  ∀ x, principal g x true = k ∧ principal g x false = 0 ∧
    breachOnRefusal g x = false ∧ ∀ c, c ∉ measures g x

theorem History.safe_iff (h : History f n) :
    SafeRefusal f n ↔ LastWord f ∧ NeedsBreach f := by
  rw [lastWord_iff]
  constructor
  · intro safe
    have all (x : Bool) := ((h.principal_iff x true).mp (safe x).1).1
    have s : f.step = .instruction := by
      cases t : f.step
      · have a := (h.principal_iff false false).mpr ⟨all false,Or.inl t⟩
        exact False.elim ((Nat.ne_of_gt h.positive) (a.symm.trans (safe false).2.1))
      · rfl
    refine ⟨⟨all,s⟩,?_⟩
    intro c m
    cases t : c.trigger
    · rfl
    · exact False.elim ((safe false).2.2.2 c
        ((h.measures_iff _ _).mpr ⟨m,all false,Or.inr t⟩))
  · rintro ⟨⟨all,s⟩,req⟩ x
    refine ⟨(h.principal_iff x true).mpr ⟨all x,Or.inr rfl⟩,?_,?_,?_⟩
    · simp [principal,accrues_iff,s]
    · simp [breachOnRefusal,accrues,s]
    · intro c m
      obtain ⟨mem,_,t⟩ := (h.measures_iff ..).mp m
      simp [s,req c mem] at t

theorem refusal_iff (g : File) :
    recognize g = some true ↔ ∃ k, History g k ∧ SafeRefusal g k := by
  rw [recognize_iff]
  exact exists_congr fun _ => and_congr_right fun h => h.safe_iff.symm



theorem registered {rs : List Key} (ok : recognize f = some true)
    (known : f.register = some rs) (k : Key) (m : k ∈ rs) :
    ∃ c ∈ f.clauses, c.number = k ∧ c.trigger = .breach ∧
      ∀ x, c ∉ measures f x := by
  obtain ⟨_,h,w,r⟩ := (recognize_iff f).mp ok
  obtain ⟨_,q,_,_,links⟩ := h.2.2.2.2.2.2
  cases Option.some.inj (q.symm.trans known)
  obtain ⟨c,u,v⟩ := (links k).mp m
  exact ⟨c,u,v,r c u,fun x => (h.safe_iff.mpr ⟨w,r⟩ x).2.2.2 c⟩

end Dogma.Conditions.VoluntaryBonus
