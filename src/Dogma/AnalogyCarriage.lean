import Dogma.AnalogyResults



set_option autoImplicit false
namespace Dogma.Priority.LastStep.Allocation.Carriage

inductive Side where | supplier | buyer deriving DecidableEq, Repr
def other : Side → Side | .supplier => .buyer | .buyer => .supplier
def way : Side → Way | .supplier => .provide | .buyer => .collect

structure Truck where
  capacity : Nat
  finish : Moment
  openAccess : Bool
  perUnit : Nat
  benefit : Nat
  deriving DecidableEq, Repr

structure EvidenceFile where
  origin : Bond
  question : Key
  service : Key
  newKey : Key
  last : Moment
  supply : Truck
  buyer : Truck
  deriving DecidableEq, Repr

def vehicle (f : EvidenceFile) : Side → Truck
  | .supplier => f.supply
  | .buyer => f.buyer

def cost (f : EvidenceFile) (s : Side) := f.origin.units * (vehicle f s).perUnit

def ready (f : EvidenceFile) (s : Side) :=
  let a := vehicle f s
  decide (f.origin.units ≤ a.capacity) && a.finish.through f.last && a.openAccess &&
    decide (cost f s ≤ a.benefit)

def Available (f : EvidenceFile) (s : Side) :=
  let a := vehicle f s
  f.origin.units ≤ a.capacity ∧ a.finish.through f.last=true ∧ a.openAccess=true ∧
    cost f s ≤ a.benefit

theorem ready_iff (f s) : ready f s=true ↔ Available f s := by
  simp [ready,Available,and_assoc]

def admits (f : EvidenceFile) (s : Side) :=
  ready f s && (!ready f (other s) || decide (cost f s ≤ cost f (other s)))

def Accept (f : EvidenceFile) (s : Side) :=
  Available f s ∧ ∀ i, Available f i → cost f s ≤ cost f i

theorem fair (f s) : admits f s=true ↔ Accept f s := by
  rw [admits,Bool.and_eq_true,ready_iff]
  apply and_congr_right
  intro _
  have e : (!ready f (other s) || decide (cost f s ≤ cost f (other s)))=true ↔
      (Available f (other s) → cost f s ≤ cost f (other s)) := by
    cases h : ready f (other s) <;> simp [←ready_iff,h]
  rw [e]
  constructor
  · intro u i
    cases s <;> cases i <;> first | exact fun _ => Nat.le_refl _ | exact u
  · exact fun h => h (other s)

def issue (f : EvidenceFile) (s : Side) : Bond × Demand :=
  let b := f.origin
  let a := {b with key:=f.newKey, basis:=.derived b.key, object:=.service f.service, conduct:=.doAct}
  let z := match s with
    | .supplier => a
    | .buyer => {a with debtor:=b.creditor, creditor:=b.debtor}
  (z,z.answer)

theorem relates (f : EvidenceFile) (s currency expense) :
    let m : Matter := ⟨f.origin,f.question,f.newKey,f.service,currency,f.origin.units,expense⟩
    issue f s=(duty m (way s),(duty m (way s)).answer) := by cases s <;> rfl

def linked (d : File) (f : EvidenceFile) :=
  d.duty==f.origin && d.kind==.supply && d.duty.conduct==.doAct &&
  d.duty.debtor != d.duty.creditor && d.duty.key != f.newKey &&
  decide (0<d.duty.units) &&
  (match d.duty.object with | .thing _ => true | _ => false)

def Applies (d : File) (f : EvidenceFile) :=
  d.duty=f.origin ∧ d.kind=.supply ∧ d.duty.conduct=.doAct ∧
  d.duty.debtor≠d.duty.creditor ∧ d.duty.key≠f.newKey ∧
  0<d.duty.units ∧ ∃ id, d.duty.object=.thing id

theorem link (d f) : linked d f=true ↔ Applies d f := by
  unfold linked Applies
  cases h : d.duty.object <;> simp [h,and_assoc]

def openEnd (d : File) (q : Key) :=
  consult (earlier d) (.other q)==.reached .principles .unknown

theorem gap (d q) (k : d.kind=.supply) :
    openEnd d q=true ↔ ordinary (d.law (.other q)) ∧
      (d.law (.other q)).similar=.missing := by
  have e : (earlier d).kind=.supply := k
  rw [openEnd,beq_iff_eq,principles_iff _ _ _ e]
  simp [earlier,ordinary,GapsAbove]

def solutions (f : EvidenceFile) :=
  ([Side.supplier,.buyer].filter (admits f)).map (issue f)

inductive Status where
  | missingData
  | outside
  | prior (found : Answer)
  | considered (answers : List (Bond × Demand))
  deriving DecidableEq, Repr

def enter (d : File) (f : Option EvidenceFile) : Status :=
  match f with
  | none => .missingData
  | some r =>
    if !linked d r then .outside
    else if openEnd d r.question then .considered (solutions r)
    else .prior (consult (earlier d) (.other r.question))

theorem stage (d f xs) :
    enter d (some f)=.considered xs ↔ Applies d f ∧
    ordinary (d.law (.other f.question)) ∧ (d.law (.other f.question)).similar=.missing ∧
    solutions f=xs := by
  cases h : linked d f
  · simp [enter,←link,h]
  · have r := (link ..).mp h
    have g := gap d f.question r.2.1
    cases o : openEnd d f.question <;> simp [enter,h,r,←and_assoc] <;> simp_all [and_assoc]

theorem alternatives (f q) : q ∈ solutions f ↔ ∃ i, Accept f i ∧ issue f i=q := by
  have all (s : Side) : s ∈ [Side.supplier,.buyer] := by cases s <;> simp
  simp only [solutions,List.mem_map,List.mem_filter,all,true_and,fair]

theorem calculated (d f q) :
    (∃ xs, enter d (some f)=.considered xs ∧ q ∈ xs) ↔
    Applies d f ∧ ordinary (d.law (.other f.question)) ∧
    (d.law (.other f.question)).similar=.missing ∧
    ∃ i, Accept f i ∧ issue f i=q := by
  simp only [stage,←alternatives]
  constructor
  · rintro ⟨_,⟨h,k,m,rfl⟩,a⟩
    exact ⟨h,k,m,a⟩
  · rintro ⟨h,k,m,a⟩
    exact ⟨_,⟨h,k,m,rfl⟩,a⟩

theorem witness (f) : (∃ q, q ∈ solutions f) ↔ ∃ s, Available f s := by
  constructor
  · rintro ⟨q,h⟩
    obtain ⟨s,⟨a,_⟩,_⟩ := (alternatives ..).mp h
    exact ⟨s,a⟩
  · rintro ⟨s,h⟩
    have valid : ready f s = true := (ready_iff ..).mpr h
    have use (i : Side) (v : admits f i=true) : ∃ q, q ∈ solutions f :=
      ⟨_,(alternatives ..).mpr ⟨_,(fair ..).mp v,rfl⟩⟩
    cases k : ready f (other s) with
    | false => exact use s (by simp [admits,valid,k])
    | true =>
      have twice : other (other s)=s := by cases s <;> rfl
      rcases Nat.le_total (cost f s) (cost f (other s)) with p|p
      · exact use s (by simp [admits,valid,p])
      · exact use (other s) (by simp [admits,k,twice,p])

theorem tied (f i j) (u : Accept f i) (v : Accept f j) : cost f i=cost f j :=
  Nat.le_antisymm (u.2 j v.1) (v.2 i u.1)

theorem opposite (d f) (ok : Applies d f) :
    issue f .supplier ≠ issue f .buyer := by
  have z := ok.2.2.2.1
  rw [ok.1] at z
  intro eq
  exact z (congrArg (fun q : Bond × Demand => q.1.debtor) eq)

end Dogma.Priority.LastStep.Allocation.Carriage
