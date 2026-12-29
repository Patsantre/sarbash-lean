import Dogma.LaterPapersLoss



set_option autoImplicit false
namespace Dogma.Personal.PaperCure
open LaterPapers Transfer Papers.Listing
open Papers.Listing.Delay (Pact Form)



def validPact (x : Input) (z : Result) (p : Pact) :=
  fits {x with ordinary := p.agreed} z p

def ValidPact (x : Input) (z : Result) (p : Pact) : Prop :=
  let i := x.b.payment.i
  p.id = i.id ∧
  ((i.creditor = p.parties.1 ∧ i.surety = p.parties.2) ∨
   (i.creditor = p.parties.2 ∧ i.surety = p.parties.1)) ∧
  p.effective = .yes ∧ (∀ j, p.form = .separate j → j ≠ p.id) ∧
  z.date.through p.limit = true ∧ p.agreed.through p.limit = true

theorem validPact_iff (x z p) : validPact x z p = true ↔ ValidPact x z p := by
  simp [validPact,fits_iff,Permitted,ValidPact,Moment.through_iff]

def choose (x : Input) (z : Result) (t : Moment) : Option Rule :=
  if z.date.through x.ordinary then
    match x.agreement with
    | none => some (.usual x.ordinary)
    | some a =>
      if t.earlier a.pact.agreed then some (.usual x.ordinary)
      else if validPact x z a.pact then some (.agreed a) else none
  else none

def InForce (x : Input) (z : Result) (t : Moment) (r : Rule) :=
  z.date.through x.ordinary = true ∧
  match r with
  | .usual u => x.ordinary = u ∧ ∀ a, x.agreement = some a → t.earlier a.pact.agreed = true
  | .agreed a => x.agreement = some a ∧ a.pact.agreed.through t = true ∧ ValidPact x z a.pact

theorem choose_iff (x z t r) : choose x z t = some r ↔ InForce x z t r := by
  cases q : x.agreement with
  | none => cases r <;> simp [InForce,choose,q]
  | some a =>
    cases r with
    | usual u =>
      cases h : t.earlier a.pact.agreed <;> cases w : validPact x z a.pact <;>
        simp [InForce,choose,q,h,w]
    | agreed b =>
      by_cases eq : a = b
      · subst b
        cases h : t.earlier a.pact.agreed <;> cases w : validPact x z a.pact <;>
          simp [InForce,choose,q,← validPact_iff,← notBefore,h,w]
      · cases h : t.earlier a.pact.agreed <;> cases w : validPact x z a.pact <;>
          simp [InForce,choose,q,h,w,eq]

def clock (x : Input) (t : Moment) : Option Snapshot :=
  (arise x.b).bind fun d =>
    if check x d.right t then
      (choose x d.right t).map fun r => ⟨d,r,pending x d.right r t⟩
    else none

def At (x : Input) (t : Moment) (s : Snapshot) :=
  FoundedDuty x.b s.duty ∧ Filed x s.duty.right t ∧ InForce x s.duty.right t s.rule ∧
  Remainder x s.duty.right s.rule t s.left

theorem clock_iff (x t s) : clock x t = some s ↔ At x t s := by
  unfold clock At
  rw [Option.bind_eq_some,← arise_iff,← check_iff,← choose_iff,← remainder_iff]
  constructor
  · rintro ⟨d,h,k⟩
    split at k
    · rename_i g
      obtain ⟨r,v,e⟩ := Option.map_eq_some.mp k
      cases e
      exact ⟨h,g,v,rfl⟩
    · cases k
  · cases s
    dsimp only
    rintro ⟨h,k,u,rfl⟩
    exact ⟨_,h,by rw [if_pos k,u]; rfl⟩

theorem extendsState (x t s) (h : state x t = some s) : clock x t = some s := by
  obtain ⟨d,f,⟨l,g⟩,r⟩ := (state_iff ..).mp h
  refine (clock_iff ..).mpr ⟨d,f,⟨l,?_⟩,r⟩
  cases eq : s.rule <;> rw [eq] at g
  · exact g
  · obtain ⟨p,k,i,a,b,c,_,u,v⟩ := g
    exact ⟨p,k,i,a,b,c,u,v⟩

theorem priorClock (x : Input) (a : Term) (t : Moment) (h : t.earlier a.pact.agreed = true) :
    clock {x with agreement := some a} t = state {x with agreement := none} t := by
  simp only [clock,choose,state,select,h,if_true]
  rfl

theorem starts (x : Input) (a : Term) (z : Result) (t : Moment)
    (base : z.date.through x.ordinary = true) (seen : a.pact.agreed.through t = true) :
    choose {x with agreement := some a} z t = some (.agreed a) ↔ ValidPact x z a.pact := by
  rw [choose_iff]
  simp only [InForce,base,seen,true_and,ValidPact]

theorem lateNow_iff (x t s p) (h : clock x t = some s) :
    late s t p = true ↔ s.rule.limit.earlier t = true ∧ Needed x p ∧
      ¬ Handed x s.duty.right s.rule t p := by
  rw [late,Bool.and_eq_true,decide_eq_true_eq,
      ← (remainder_iff ..).mpr ((clock_iff ..).mp h).2.2.2,pending_iff]

theorem sameTitle (x t u s w) (h : clock x t = some s) (k : clock x u = some w) :
    s.duty = w.duty := by
  have a := (arise_iff ..).mpr ((clock_iff ..).mp h).1
  have b := (arise_iff ..).mpr ((clock_iff ..).mp k).1
  exact Option.some.inj (a.symm.trans b)



def missed (x : Input) (z : Result) (r : Rule) (t : Moment) (p : Sheet) :=
  r.limit.earlier t && decide (p ∈ pending x z r r.limit)

theorem missed_iff (x z r t p) :
    missed x z r t p = true ↔ r.limit.earlier t = true ∧ Needed x p ∧
      ¬ Handed x z r r.limit p := by
  rw [missed,Bool.and_eq_true,decide_eq_true_eq,pending_iff]

theorem noGap (d i : Nat) (t : Moment) :
    ¬ (Moment.earlier ⟨d,i⟩ t = true ∧ t.earlier ⟨d,i+1⟩ = true) := by
  simp only [Moment.before_iff]
  omega

theorem delayIncludesCurrent (x z r t p) (h : r.limit.earlier t = true)
    (need : Needed x p) (missing : ¬ Handed x z r t p) : missed x z r t p = true := by
  refine (missed_iff ..).mpr ⟨h,need,?_⟩
  rintro ⟨e,k,v,w,b,c⟩
  refine missing ⟨e,k,?_,w,b,c⟩
  simp only [Moment.before_iff,Moment.through_iff] at h v ⊢
  omega

def inForm (a : Term) (f : Form) := {a with pact := {a.pact with form := f}}


def effects (s : Snapshot) :=
  (s.duty,s.rule.limit,s.left,match s.rule with
    | .usual _ => (none,none)
    | .agreed a => (a.way,a.pact.fixed))


def recast (j : Key) (s : Snapshot) : Snapshot :=
  {s with rule := match s.rule with
    | .usual t => .usual t
    | .agreed a => .agreed (inForm a (.separate j))}

theorem recastClock (x : Input) (a : Term) (j : Key) (t : Moment) (other : j ≠ a.pact.id) :
    clock {x with agreement := some (inForm a (.separate j))} t =
      (clock {x with agreement := some (inForm a .ownText)} t).map (recast j) := by
  unfold clock
  cases arise x.b with
  | none => rfl
  | some d =>
    have diff := (bne_iff_ne _ _).mpr other
    simp only [Option.bind,check,acts,choose,validPact,fits,Delay.distinct,inForm,diff]
    repeat' first | rfl | split

theorem forms (x : Input) (a : Term) (j : Key) (t : Moment) (other : j ≠ a.pact.id) :
    (clock {x with agreement := some (inForm a .ownText)} t).map effects =
    (clock {x with agreement := some (inForm a (.separate j))} t).map effects := by
  rw [recastClock x a j t other]
  cases clock {x with agreement := some (inForm a .ownText)} t with
  | none => rfl
  | some s =>
    change some (effects s) = some (effects (recast j s))
    cases h : s.rule <;> simp [effects,recast,h,inForm,Rule.limit]

end Dogma.Personal.PaperCure
