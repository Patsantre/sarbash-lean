import Dogma.GuaranteePauseFinish
import Dogma.GuaranteeWindow
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Dogma.Guarantee.Pause



structure Grounded where
  who : Roles
  defects : Defects
  arrival : Moment
  learned : Moment
  reason : Reason
  bound : Moment

def real (g : Grounded) :=
  g.who.issuer != g.who.named && g.who.issuer != g.who.principal &&
    g.who.named != g.who.principal && g.defects.presented.through g.arrival &&
    g.arrival.through g.learned && g.arrival.earlier g.bound && why g.defects g.reason

def stated (g : Grounded) (r : Reason) (m : Letter) :=
  real g && refusalNote g.who m && g.arrival.earlier m.time && g.learned.through m.time &&
    r==g.reason

def inTime (g : Grounded) (r : Reason) (m : Letter) :=
  stated g r m && m.time.through g.bound

theorem exactNotice (g r m) : inTime g r m=true ↔
    real g=true ∧ notified g.who g.arrival g.bound m=true ∧
    g.learned.through m.time=true ∧ r=g.reason := by
  simp [inTime,stated,notified,and_assoc,and_left_comm,and_comm]

theorem explained (g r m) (p : stated g r m=true) :
    r ∈ refusal g.defects ∧ m.doc=g.who.doc ∧ m.request=g.who.request ∧
    m.sender=g.who.issuer ∧ m.toParty=g.who.named ∧ m.hold=false ∧
    g.defects.presented.through g.arrival=true ∧ g.arrival.through g.learned=true ∧
    g.learned.through m.time=true := by
  simp [stated,real,refusalNote,sent,and_assoc] at p
  obtain ⟨_,_,_,a,b,_,k,c,d,e,f,_,u,_,n,rfl⟩ := p
  exact ⟨(cause ..).mpr k,c,d,e,f,u,a,b,n⟩

theorem tooLate (g r m) (h : g.bound.earlier g.learned=true) :
    inTime g r m=false := by
  cases e : inTime g r m
  · rfl
  obtain ⟨_,j,k,_⟩ := (exactNotice ..).mp e
  have f := ((notified_iff ..).mp j).2.2
  simp only [Moment.before_iff,Moment.through_iff] at h f k
  omega

def fitsWindow (g : Grounded) (v : Review.Span) (c : Obligations.PerformanceTerm.Calendar)
    (clause : Option Nat) :=
  (Review.window v c clause g.arrival.day).any (fun dates => dates.last==g.bound.day)

theorem lastDay (g v c clause) : fitsWindow g v c clause=true ↔
    ∃ d, Review.window v c clause g.arrival.day=some d ∧ d.last=g.bound.day := by
  cases h : Review.window v c clause g.arrival.day <;> simp [fitsWindow,h,Option.any]



def atEnd (v : EndView) (u : Closure) (g : Grounded) (s : Suspension) :=
  let t := cutoff v s
  real g && chronology g.defects g.arrival s t && g.learned.through t &&
    (u==Closure.discovered || g.learned.through g.bound)

theorem atEnd_iff (v u g s) : atEnd v u g s=true ↔
    real g=true ∧ chronology g.defects g.arrival s (cutoff v s)=true ∧
      g.learned.through (cutoff v s)=true ∧ (u=.discovered ∨ g.learned.through g.bound=true) := by
  simp [atEnd,and_assoc]

def omission : Grounded :=
  ⟨parties,defect.defects,⟨0,1⟩,defect.reasonKnown,.annex,defect.checkBy⟩
def waiting : Suspension :=
  ⟨⟨1,1⟩,7,some ⟨8,1⟩,[{documentary with known:=⟨1,0⟩}]⟩

theorem differentDates :
    fitsWindow omission .different {} none=true ∧
    fitsWindow omission .different {closedDays:=[5,6]} none=false ∧
    notified parties ⟨0,1⟩ ⟨5,9⟩ (issue 3 4)=true ∧
    stated omission .annex (issue 3 4)=false ∧
    stated omission .annex (issue 3 8)=true ∧
    inTime omission .annex (issue 3 8)=false ∧
    atEnd .actual .discovered omission waiting=true ∧
    atEnd .actual .forfeited omission waiting=false ∧
    atEnd .actual .discovered {omission with learned:=⟨8,2⟩} waiting=false ∧
    atEnd .scheduled .discovered {omission with learned:=⟨8,2⟩} waiting=true ∧
    atEnd .actual .discovered {omission with reason:=.late} waiting=false ∧
    inTime {omission with learned:=⟨4,1⟩} .annex (issue 3 4)=true ∧
    inTime {omission with learned:=⟨4,1⟩} .late (issue 3 4)=false ∧
    inTime {omission with learned:=⟨4,1⟩} .annex {issue 3 4 with request:=5}=false ∧
    inTime {omission with learned:=⟨4,1⟩} .annex (issue 1 4)=false := by
  repeat' first | apply And.intro | rfl

inductive InquiryResult where
  | inconsistent
  | grounds (answer : List Nat)
  | separateDuration
  deriving DecidableEq, Repr

def realPause (a : Roles) (s : Suspension) :=
  a.issuer != a.named && a.issuer != a.principal && a.named != a.principal &&
    decide (0<s.duration) && s.release.all (fun t => s.start.earlier t)

theorem realPause_iff (a s) : realPause a s=true ↔
    a.issuer≠a.named ∧ a.issuer≠a.principal ∧ a.named≠a.principal ∧
    0<s.duration ∧ ∀ t, s.release=some t → s.start.earlier t=true := by
  cases h : s.release <;> simp [realPause,Option.all,h,and_assoc]

def exposure (a : Roles) (s : Suspension) (claimant : Person) (causal : Option Bool)
    (loss credit : Nat) :=
  if !realPause a s then InquiryResult.inconsistent else
  if 0<s.duration ∧ s.duration≤7 then
    InquiryResult.grounds (payLoss a (support .enumerated .now s.start s.grounds)
      claimant causal loss credit)
  else .separateDuration

theorem restricted (a s p c l h who n) :
    exposure a s p c l h=.grounds [1,who,n] ↔
    realPause a s=true ∧ 0<s.duration ∧ s.duration≤7 ∧ (p=a.named ∨ p=a.principal) ∧
    0<l ∧ support .enumerated .now s.start s.grounds=.no ∧
    c=some true ∧ p=who ∧ n=l-h := by
  cases g : realPause a s
  · simp [exposure,g]
  simp only [exposure,g,Bool.not_true,Bool.false_eq_true,if_false,true_and]
  split <;> simp_all [loss_iff,and_assoc] <;> omega

theorem eighth :
    support .enumerated .now pause.start pause.grounds=.yes ∧
    granted .enumerated .now {pause with duration:=8}=false ∧
    exposure parties {pause with duration:=8} 3 (some true) 20 0=.separateDuration ∧
    exposure parties pause 3 (some true) 20 0=.grounds [0,0,0] ∧
    exposure parties {pause with grounds:=[]} 3 (some true) 20 0=.grounds [1,3,20] := by
  repeat' first | apply And.intro | rfl

end Dogma.Guarantee.Pause
