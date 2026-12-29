import Dogma.OffsetAddressed



set_option autoImplicit false
namespace Dogma.Offset.LocalKey.Context
abbrev Ref := Deal × Key

def possible (q : Document) (y : Ref) :=
  y.2==q.n.what.active && decide (y ≠ (q.n.deal,q.n.what.passive))

def proposal (xs : List Ref) (full : Evidence) (q : Document) : Document :=
  if q.other.isSome then q else
    match full,xs.filter (possible q) with
    | .yes,[i] => {q with other:=some i.1}
    | _,_ => q

theorem infer (xs full) (q : Document) (a) (h : q.other=none) :
    (proposal xs full q).other=some a ↔
      full=.yes ∧ xs.filter (possible q)=[(a,q.n.what.active)] := by
  cases b : xs.filter (possible q) with
  | nil => simp [proposal,h,b]
  | cons i ys =>
    have p : i∈xs.filter (possible q) := by rw [b];simp
    obtain ⟨_,u⟩ := List.mem_filter.mp p
    simp only [possible,Bool.and_eq_true,beq_iff_eq] at u
    obtain ⟨m,k⟩ := i
    have eq : k=q.n.what.active := u.1
    cases ys <;> cases full <;> simp [proposal,h,b,eq]

theorem exactlyOne (xs full) (q : Document) (a) (h : q.other=none) (p : (proposal xs full q).other=some a) :
    full=.yes ∧ (a,q.n.what.active)∈xs ∧
    ∀ i∈xs,i.2=q.n.what.active → i≠(q.n.deal,q.n.what.passive) → i=(a,q.n.what.active) := by
  obtain ⟨f,w⟩ := (infer _ _ _ _ h).mp p
  have m : (a,q.n.what.active)∈xs.filter (possible q) := by rw [w];simp
  refine ⟨f,(List.mem_filter.mp m).1,?_⟩
  intro i e j g
  have y : i∈xs.filter (possible q) := List.mem_filter.mpr ⟨e,by simp [possible,j,g]⟩
  simpa [w] using y

theorem determined (xs full q i j a b)
    (h : identify i (proposal xs full q)=.ok a) (k : identify j (proposal xs full q)=.ok b) :
    i=j := uniquePair _ _ _ _ _ h k



inductive Problem where
  | inconsistent | absentPassive | absentActive | ambiguous | incomplete | repeated
  deriving DecidableEq,Repr

def first (q : Document) : Ref := (q.n.deal,q.n.what.passive)
def second (q : Document) (a : Deal) : Ref := (a,q.n.what.active)

def resolve (xs : List Ref) (full : Evidence) (q : Document) : Except Problem Document :=
  if full=.conflict then .error .inconsistent else
  if full=.yes ∧ first q ∉ xs then .error .absentPassive else
    match (proposal xs full q).other with
    | none =>
      if full≠.yes then .error .incomplete
      else if xs.filter (possible q)=[] then .error .absentActive
      else .error .ambiguous
    | some a =>
      if first q=second q a then .error .repeated
      else if full=.yes ∧ second q a ∉ xs then .error .absentActive
      else .ok {q with other:=some a}

def Bound (xs : List Ref) (full : Evidence) (q : Document) (a : Deal) :=
  full≠.conflict ∧ (proposal xs full q).other=some a ∧ first q≠second q a ∧
  (full=.yes → first q ∈ xs ∧ second q a ∈ xs)

theorem bound (xs full q r) : resolve xs full q=.ok r ↔
    ∃ a, Bound xs full q a ∧ {q with other:=some a}=r := by
  by_cases v : full=Evidence.conflict
  · simp [resolve,Bound,v]
  by_cases n : full=.yes ∧ first q ∉ xs
  · obtain ⟨v,m⟩ := n
    simp [resolve,Bound,v,m]
  have e : full=.yes → first q ∈ xs := by
    intro v
    exact Classical.byContradiction fun k => n ⟨v,k⟩
  rw [resolve,if_neg v,if_neg n]
  cases h : (proposal xs full q).other with
  | none =>
    simp only [Bound,h]
    repeat' split
    all_goals simp
  | some d =>
    by_cases k : first q=second q d
    · simp [Bound,k,h]
    by_cases w : full=.yes ∧ second q d ∉ xs
    · obtain ⟨a,b⟩ := w
      subst full
      simp [Bound,h,k,b,and_assoc]
    have j : full=.yes → first q ∈ xs ∧ second q d ∈ xs :=
      fun v => ⟨e v,Classical.byContradiction fun b => w ⟨v,b⟩⟩
    simp only [if_neg k,if_neg w]
    simp [Bound,h,and_assoc,k,v]
    exact fun _ => j

theorem fixed (xs full q r a) (h : resolve xs full q=.ok r) (v : q.other=some a) :
    r=q ∧ (full=.yes → first q∈xs ∧ second q a∈xs) := by
  obtain ⟨b,⟨_,m,_,k⟩,rfl⟩ := (bound ..).mp h
  simp [proposal,v] at m
  subst b
  exact ⟨by rw [←v],k⟩

theorem inferred (xs full q r) (h : resolve xs full q=.ok r) (v : q.other=none) :
    full=.yes ∧ first q∈xs ∧ ∃ a, r.other=some a ∧
      xs.filter (possible q)=[second q a] := by
  obtain ⟨a,⟨_,m,_,k⟩,rfl⟩ := (bound ..).mp h
  obtain ⟨w,u⟩ := (infer xs full q a v).mp m
  exact ⟨w,(k w).1,a,rfl,u⟩

def applyTo {α : Type} (xs full q) (g : Document → Option α) :=
  match resolve xs full q with
  | .error _ => none
  | .ok r => g r

theorem noSubstitute (xs q a) (α : Type) (v : q.other=some a) (m : second q a∉xs) :
    ∀ g : Document → Option α, applyTo xs .yes q g=none := by
  intro g
  cases h : resolve xs .yes q with
  | error d => simp [applyTo,h]
  | ok r => exact False.elim (m (((fixed xs .yes q r a h v).2 rfl).2))

inductive Failure where
  | context (e : Problem)
  | file (e : Fault)
  deriving DecidableEq,Repr

def hear (xs : List Ref) (full : Evidence) (v : Hearing.Policy) (f : Hearing.File) (other : Option Deal) (t : Moment) :
    Except Failure (Option Bal) :=
  match resolve xs full ⟨f.d.notice,other⟩ with
  | .error e => .error (.context e)
  | .ok r =>
    match LocalKey.run v f r.other t with
    | .error e => .error (.file e)
    | .ok z => .ok z

theorem ruling (xs full v f other t z) :
    hear xs full v f other t=.ok z ↔ ∃ r,
      resolve xs full ⟨f.d.notice,other⟩=.ok r ∧
      Identifies (labels f.d) ⟨f.d.notice,r.other⟩ ∧
      Hearing.applyLimit v (coded f) t (sheet f.d).start=z := by
  cases h : resolve xs full ⟨f.d.notice,other⟩ with
  | error a => simp [hear,h]
  | ok r =>
    simp only [hear,h,Except.ok.injEq,exists_eq_left,←result]
    cases w : LocalKey.run v f r.other t <;> simp [w]

theorem consistent (xs full v f other t z) (h : hear xs full v f other t=.ok z) :
    ∃ b, full.allows b=true := by
  obtain ⟨r,p,_⟩ := (ruling ..).mp h
  obtain ⟨_,⟨ne,_⟩,_⟩ := (bound ..).mp p
  cases full <;> first | exact False.elim (ne rfl) | exact ⟨true,rfl⟩ | exact ⟨false,rfl⟩

theorem inconsistent (xs v f other t) :
    hear xs .conflict v f other t=.error (.context .inconsistent) := by
  simp [hear,resolve]

theorem listed (xs v f other t z) (h : hear xs .yes v f other t=.ok z) :
    (f.d.passive.b.deal,f.d.passive.b.key)∈xs ∧
    (f.d.active.b.deal,f.d.active.b.key)∈xs ∧
    (f.d.passive.b.deal,f.d.passive.b.key)≠(f.d.active.b.deal,f.d.active.b.key) := by
  obtain ⟨r,a,u,_⟩ := (ruling ..).mp h
  obtain ⟨d,⟨_,_,_,p⟩,rfl⟩ := (bound ..).mp a
  obtain ⟨k,j,m,n,g⟩ := u
  have b := p rfl
  have w : d=f.d.active.b.deal := Option.some.inj g
  change f.d.notice.deal=f.d.passive.b.deal at j
  change f.d.notice.what.passive=f.d.passive.b.key at m
  change f.d.notice.what.active=f.d.active.b.key at n
  refine ⟨?_,?_,k⟩
  · rw [←j,←m]
    exact b.1
  · rw [←w,←n]
    exact b.2

end Dogma.Offset.LocalKey.Context
