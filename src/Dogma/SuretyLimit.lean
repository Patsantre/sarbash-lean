import Dogma.SuretyRefusal




set_option autoImplicit false
namespace Dogma.Personal.Period

inductive Maturity where
  | written (m : Nat) | computable (m : Nat) | indefinite | demand
  deriving Repr, DecidableEq

inductive Rule where | agreement | year | twoYears deriving Repr, DecidableEq
structure Settings where
  separateTwoYears : Bool := false
  pendingFixed : Bool := true


  earlyEffective : Bool := false
structure Facts where
  signed : Nat
  original : Maturity
  duration : Option Nat
  called : Option Nat
  guarantor : Person
  creditor : Person
  key : Key
def legal (f : Facts) :=
  match f.original with
  | .written d | .computable d => (Rule.year,d+12)
  | .indefinite | .demand => (.twoYears,f.signed+24)
def window (v : Settings) (f : Facts) :=
  match f.duration with
  | none => legal f
  | some d =>
    if v.separateTwoYears && (legal f).1 == Rule.twoYears && decide ((legal f).2 < f.signed+d) then legal f
    else (Rule.agreement,f.signed+d)

theorem unaffected (v f t) : window v {f with called:=t} = window v f := by
  cases f; rfl
theorem annual (v s d call p k id) :
    window v ⟨s,.written d,none,call,p,k,id⟩=(.year,d+12) ∧
    window v ⟨s,.computable d,none,call,p,k,id⟩=(.year,d+12) := ⟨rfl,rfl⟩
theorem gap (v s call p k id) :
    window v ⟨s,.indefinite,none,call,p,k,id⟩=(.twoYears,s+24) ∧
    window v ⟨s,.demand,none,call,p,k,id⟩=(.twoYears,s+24) := ⟨rfl,rfl⟩
theorem contract (f d) (h : Facts.duration f=some d) :
    window {} f=(.agreement,f.signed+d) := by simp [window,h]
theorem shorter (f d) (h : Facts.duration f=some d) :
    window {separateTwoYears:=true} f ≠ window {} f ↔
      (legal f).1=.twoYears ∧ (legal f).2 < f.signed+d := by
  rw [contract f d h]
  simp only [window,h,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,true_and]
  split
  · next u => exact ⟨fun _ => u,fun _ e => by
      have z := congrArg Prod.snd e
      exact Nat.ne_of_lt u.2 z⟩
  · next u => simp [u]

inductive Process where | lawsuit | letter | acknowledgment | stay | restore
  deriving Repr, DecidableEq
structure Filing where
  key : Key
  plaintiff : Person
  defendant : Person
  submitted : Nat
  mode : Process
def begins (v : Settings) (f : Facts) : Nat :=
  match f.original with
  | .written d | .computable d =>
    max f.signed (if v.earlyEffective then min d (f.called.getD d) else d)
  | .demand | .indefinite => f.signed

def qualifies (v : Settings) (f : Facts) (x : Filing) :=
  x.key==f.key && x.plaintiff==f.creditor && x.defendant==f.guarantor && x.mode == .lawsuit &&
    decide (begins v f ≤ x.submitted) && decide (x.submitted ≤ (window v f).2)




def continues (v : Settings) (f : Facts) (elapsed : Nat) :=
  v.pendingFixed || f.duration.all (fun d => decide (elapsed < f.signed+d))

theorem continues_iff (v f elapsed) : continues v f elapsed=true ↔
    v.pendingFixed=true ∨ ∀ d, f.duration=some d → elapsed < f.signed+d := by
  cases h : f.duration <;> simp [continues,Option.all,h]

def live (v : Settings) (f : Facts) (xs : List Filing) (elapsed : Nat) :=
  decide (f.signed ≤ elapsed) && continues v f elapsed &&
    (decide (elapsed < (window v f).2) || xs.any (qualifies v f))

theorem still_iff (v f xs elapsed) : live v f xs elapsed=true ↔
    f.signed ≤ elapsed ∧ (v.pendingFixed=true ∨
      ∀ d, f.duration=some d → elapsed < f.signed+d) ∧
    (elapsed < (window v f).2 ∨
        ∃ x ∈ xs, x.key=f.key ∧ x.plaintiff=f.creditor ∧ x.defendant=f.guarantor ∧ x.mode=.lawsuit ∧
          begins v f ≤ x.submitted ∧ x.submitted ≤ (window v f).2) := by
  simp only [live,qualifies,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,continues_iff,
    decide_eq_true_eq,List.any_eq_true,and_assoc]

theorem absoluteEnd (v f xs elapsed d) (cut : f.duration=some d)
    (strict : v.pendingFixed=false) (late : f.signed+d ≤ elapsed) :
    live v f xs elapsed=false := by
  apply Bool.eq_false_iff.mpr
  simp only [ne_eq,still_iff]
  rintro ⟨_,h|h,_⟩
  · simp [strict] at h
  exact Nat.not_lt.mpr late (h d cut)

theorem closed (v f xs elapsed) (endDay : (window v f).2 ≤ elapsed)
    (dead : live v f xs elapsed=false) (next : Nat) (after : elapsed ≤ next)
    (ys : List Filing) (late : ∀ y ∈ ys, (window v f).2 < y.submitted) :
    f.signed ≤ elapsed → live v f (xs++ys) next=false := by
  intro signed
  apply Bool.eq_false_iff.mpr
  simp only [ne_eq,still_iff]
  rintro ⟨_,g,a|⟨x,m,k,p,d,l,q,w⟩⟩
  · omega
  have prev : v.pendingFixed=true ∨ ∀ u, f.duration=some u → elapsed < f.signed+u := by
    rcases g with h|h
    · exact .inl h
    · exact .inr (fun u y => Nat.lt_of_le_of_lt after (h u y))
  rcases Joint.append.mp m with e|e
  · have h := (still_iff v f xs elapsed).mpr
      ⟨signed,prev,Or.inr ⟨x,e,k,p,d,l,q,w⟩⟩
    rw [dead] at h
    cases h
  · exact Nat.not_lt.mpr w (late x e)

theorem separate (v f d t xs) (agreed : f.duration=some d)
    (long : 24<d) (m : f.original=.demand ∨ f.original=.indefinite)
    (twice : v.separateTwoYears=true) :
    live v f xs t=true ↔
    f.signed ≤ t ∧ (v.pendingFixed=true ∨ t < f.signed+d) ∧
    (t < f.signed+24 ∨ ∃ x ∈ xs, x.key=f.key ∧ x.plaintiff=f.creditor ∧
      x.defendant=f.guarantor ∧ x.mode=.lawsuit ∧
      f.signed ≤ x.submitted ∧ x.submitted ≤ f.signed+24) := by
  have eq : window v f=(.twoYears,f.signed+24) := by
    rcases m with h|h <;> simp [window,legal,h,agreed,twice] <;> omega
  rw [still_iff,eq]
  rcases m with h|h <;> simp [agreed,begins,h]

def loan : Facts := ⟨0,.computable 18,none,none,3,1,2⟩
def fixed := {loan with original:=.demand,duration:=some 36}
def suit : Filing := ⟨2,1,3,35,.lawsuit⟩
def cap : Settings := {separateTwoYears:=true}
def absolute : Settings := {pendingFixed:=false}

def double : Settings := {separateTwoYears:=true,pendingFixed:=false}
def caseAt (v : Settings) (d k t : Nat) :=
  live v {fixed with duration:=some d} [{suit with submitted:=k}] t

theorem fourReadings (v d k t) :
    caseAt v d k t=true ↔
      (v.pendingFixed=true ∨ t<d) ∧ (t<d ∨ k≤d) ∧
      (v.separateTwoYears=false ∨ t<24 ∨ k≤24) := by
  simp [caseAt,still_iff,fixed,loan,suit,begins,window,legal]
  split <;> cases h : v.separateTwoYears <;> simp_all <;> omega

theorem yearly (v : Settings) (s d t k : Nat) (late : d+12≤t) :
    live v {loan with signed:=s,original:=.written d} [{suit with submitted:=k}] t=true ↔
    s≤k ∧ d≤k ∧ k≤d+12 := by
  cases h : v.earlyEffective <;>
    simp [still_iff,loan,suit,begins,window,legal,h] <;> omega

theorem early (v : Settings) (d u t k : Nat) (called : u≤d) (late : d+12≤t) :
    live v {loan with original:=.computable d,called:=some u} [{suit with submitted:=k}] t=true ↔
    (d≤k ∨ v.earlyEffective=true ∧ u≤k) ∧ k≤d+12 := by
  cases h : v.earlyEffective <;>
    simp [still_iff,loan,suit,begins,window,legal,h] <;> omega

theorem normalYear (v k) :
    live v loan [{suit with submitted:=k}] 31=true ↔ 18≤k ∧ k≤30 := by
  cases h : v.earlyEffective <;> simp [still_iff,loan,suit,begins,window,legal,h]

theorem firstMonth :
    live {} loan [{suit with submitted:=1}] 31=false ∧
    live {} loan [{suit with submitted:=17}] 31=false ∧
    live {} loan [{suit with submitted:=18}] 31=true ∧
    live {} loan [{suit with submitted:=30}] 31=true ∧
    live {} loan [{suit with submitted:=31}] 31=false ∧
    live {} {loan with called:=some 5} [{suit with submitted:=6}] 31=false ∧
    live {earlyEffective:=true} {loan with called:=some 5} [{suit with submitted:=6}] 31=true ∧
    live {earlyEffective:=true} {loan with called:=some 5} [{suit with submitted:=4}] 31=false ∧
    live {earlyEffective:=true} {loan with called:=some 5} [{suit with submitted:=30}] 31=true ∧
    live {} {loan with duration:=some 12} [{suit with submitted:=10}] 31=false := by
  repeat' first | apply And.intro | rfl

theorem simultaneous :
    caseAt double 36 23 30=true ∧ caseAt double 36 23 35=true ∧
    caseAt double 36 23 36=false ∧ caseAt double 36 23 37=false ∧
    caseAt double 24 23 37=false ∧ caseAt double 25 23 37=false ∧
    caseAt double 25 24 24=true ∧ caseAt double 24 24 24=false ∧
    caseAt double 36 24 30=true ∧ caseAt double 36 25 30=false ∧
    caseAt cap 36 23 37=true ∧ caseAt cap 36 25 37=false ∧
    caseAt absolute 36 25 30=true ∧ caseAt absolute 36 25 37=false ∧
    caseAt {} 36 25 37=true ∧ caseAt double 18 17 19=false ∧
    live double {fixed with duration:=none} [{suit with submitted:=23}] 37=true := by
  repeat' first | apply And.intro | rfl

theorem dates :
    window {} loan=(.year,30) ∧ window {} {loan with called:=some 3}=(.year,30) ∧
    window {} {loan with original:=.demand}=(.twoYears,24) ∧
    live {} {fixed with duration:=none} [] 23=true ∧ live {} {fixed with duration:=none} [] 24=false ∧
    live {} fixed [] 30=true ∧ live cap fixed [] 23=true ∧ live cap fixed [] 24=false ∧
    live cap fixed [] 30=false ∧ live {} fixed [] 36=false ∧
    live {} {fixed with duration:=some 18} [] 19=false ∧ live cap {fixed with duration:=some 18} [] 19=false ∧
    live {} fixed [suit] 37=true ∧ live absolute fixed [suit] 37=false ∧
    live absolute {loan with original:=.written 24} [suit] 37=true ∧
    live {} fixed [{suit with submitted:=36}] 37=true ∧
    live {} fixed [{suit with submitted:=37}] 37=false ∧
    live {} fixed [{suit with defendant:=2}] 37=false ∧
    live {} fixed [{suit with mode:=.letter},{suit with mode:=.acknowledgment},
      {suit with mode:=.restore},{suit with mode:=.stay}] 37=false := by
  repeat' first | apply And.intro | rfl

inductive Applies where | both | worsening deriving Repr, DecidableEq
def accelerate (v : Applies) (breach lost worse fault agreement : Bool) :=
  !agreement && (breach || (lost && (v == .worsening || !fault)) || (worse && !fault))

theorem disagreement (b l w f a) :
    accelerate .both b l w f a ≠ accelerate .worsening b l w f a ↔
      b=false ∧ l=true ∧ f=true ∧ a=false := by
  cases b <;> cases l <;> cases w <;> cases f <;> cases a <;> decide
theorem loan_example :
    accelerate .both false true false true false=false ∧
    accelerate .worsening false true false true false=true ∧
    accelerate .both false true false false false=true ∧
    accelerate .both true false false true false=true ∧
    accelerate .worsening false false true true false=false ∧
    accelerate .worsening true true true false true=false := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.Period
