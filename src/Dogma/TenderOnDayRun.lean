import Dogma.TenderOnDayDecision


set_option autoImplicit false

namespace Dogma.Foreign.HelperBasis.TenderOnDay
open Actor PersonalOffer

def report (v : Reading) (f : File) (l : EndPoint) (c : Option Choice) : Report :=
  ⟨attributionOnDay f l, modeOnDay v f l, c, received (plain f) c⟩

def onDay (v : Reading) (x : Input) (l : EndPoint) (j : Journal) : Option Report :=
  if fit x && available (plain x.file) j.cut j.replies then
    (single (visible x.file j)).map (report v x.file l)
  else none

def run (v : Reading) (x : Input) (l : EndPoint) (j : Journal) (s : Early.Scope) :
    Option (Ahead.Timing × Report) :=
  if applicable x && atPlace x then
    if onDate x then (onDay v x l j).map (Prod.mk Ahead.Timing.due)
    else Ahead.run v x.file l j s (setting x)
  else none

def DayAccount (v : Reading) (x : Input) (l : EndPoint) (j : Journal) (z : Report) :=
  Fit x ∧ available (plain x.file) j.cut j.replies = true ∧
    Attribution x.file l z.assessment ∧ Force v x.file l z.mode ∧
    Seen x.file j z.reply ∧ z.received = z.reply.map (fun a => a == Choice.accept)

theorem onDay_iff (v x l j z) : onDay v x l j = some z ↔ DayAccount v x l j z := by
  unfold onDay
  simp only [DayAccount,← attribution_iff,← mode_iff,← seen_iff]
  split <;> rename_i h <;> simp only [Bool.and_eq_true,fit_iff] at h
  · obtain ⟨_,_,o,_,_,_,_,u,_⟩ := h.1
    have got (c : Option Choice) :
        received (plain x.file) c = c.map (fun a => a == Choice.accept) := by
      cases c <;> simp [received,taken,plain,(remote_iff ..).mpr o,(same_iff ..).mpr u]
    rw [Option.map_eq_some']
    constructor
    · rintro ⟨c,d,rfl⟩
      exact ⟨h.1,h.2,rfl,rfl,d,got c⟩
    · rintro ⟨_,_,a,m,d,g⟩
      exact ⟨z.reply,d,by simp [report,a,m,got,← g]⟩
  · exact ⟨(fun e => by cases e),fun g => (h ⟨g.1,g.2.1⟩).elim⟩



theorem original (v x l j s) (a : Applies x) (p : AtPlace x) (n : ¬CurrentDay x) :
    run v x l j s = Ahead.run v x.file l j s (setting x) := by
  simp [run,applicable_iff,place_iff,onDate_iff,a,p,n]

theorem run_iff (v x l j s t z) : run v x l j s = some (t,z) ↔
    Applies x ∧ AtPlace x ∧
    ((CurrentDay x ∧ t = .due ∧ DayAccount v x l j z) ∨
     (¬CurrentDay x ∧ ((t = .due ∧ Account v x.file l j z) ∨
       Ahead.ProperTrial v x.file j s (setting x) t z))) := by
  by_cases a : Applies x
  · by_cases p : AtPlace x
    · by_cases d : CurrentDay x
      · simp [run,applicable_iff,place_iff,onDate_iff,a,p,d,Option.map_eq_some',onDay_iff,
          eq_comm (a := t)]
        exact and_comm
      · simp [original v x l j s a p d,Ahead.run_iff,a,p,d]
    · simp [run,place_iff,p]
  · simp [run,applicable_iff,a]


theorem requiredOnDay_iff (v x l j s) (d : CurrentDay x) :
    (∃ z, run v x l j s = some (.due,z) ∧ z.mode = .required) ↔
    Applies x ∧ Fit x ∧ available (plain x.file) j.cut j.replies = true ∧
    (∃ c, Seen x.file j c) ∧ x.file.personal = [] ∧ BasisOnDay v x.file l := by
  constructor
  · rintro ⟨z,h,m⟩
    obtain ⟨a,_,⟨_,_,g,b,_,u,q,_⟩|⟨n,_⟩⟩ := (run_iff ..).mp h
    · rw [m] at u
      exact ⟨a,g,b,⟨_,q⟩,u⟩
    · exact (n d).elim
  · rintro ⟨a,g,b,⟨c,q⟩,p,k⟩
    have place : AtPlace x := by obtain ⟨_,_,_,_,_,_,_,_,_,p,_⟩ := g; exact p
    refine ⟨⟨attributionOnDay x.file l,.required,c,c.map (fun r => r == Choice.accept)⟩,
      (run_iff ..).mpr ⟨a,place,Or.inl ⟨d,rfl,g,b,(attribution_iff ..).mp rfl,
        ⟨p,k⟩,q,rfl⟩⟩,rfl⟩

theorem author_iff (x l j s k) (d : CurrentDay x) :
    (∃ z, run .examples x l j s = some (.due,z) ∧
      z.assessment = .excludesInStrictSense k ∧ z.mode = .required) ↔
    Applies x ∧ Fit x ∧ available (plain x.file) j.cut j.replies = true ∧
    (∃ c, Seen x.file j c) ∧ x.file.personal = [] ∧ Initiative x.file l k := by
  constructor
  · rintro ⟨z,h,b,m⟩
    obtain ⟨a,g,w,q,p,_⟩ := (requiredOnDay_iff .examples x l j s d).mp ⟨z,h,m⟩
    obtain ⟨_,_,⟨_,_,_,_,i,_⟩|⟨n,_⟩⟩ := (run_iff ..).mp h
    · rw [b] at i
      exact ⟨a,g,w,q,p,i⟩
    · exact (n d).elim
  · rintro ⟨a,g,w,⟨c,q⟩,p,i⟩
    have b : BasisOnDay .examples x.file l := by
      cases k with
      | forBuyer => exact Or.inr (Or.inr ⟨rfl,i⟩)
      | keepHome => exact (noHome _ _ i).elim
      | keepLease => exact Or.inr (Or.inl i)
    have place : AtPlace x := by obtain ⟨_,_,_,_,_,_,_,_,_,p,_⟩ := g; exact p
    exact ⟨⟨.excludesInStrictSense k,.required,c,c.map (fun r => r == Choice.accept)⟩,
      (run_iff ..).mpr ⟨a,place,Or.inl ⟨d,rfl,g,w,i,⟨p,b⟩,q,rfl⟩⟩,rfl,rfl⟩


theorem changeEarly (v x l j s e) (d : CurrentDay x) :
    run v {x with early := e} l j s = run v x l j s := by
  have h := (onDate_iff x).mpr d
  have k : onDate {x with early := e} = true := h
  simp only [run,h,k,if_true]
  rfl

theorem clock_eq (v x l j s t z) (ok : run v x l j s = some (t,z)) :
    t = clock x s := by
  obtain ⟨a,_,⟨d,rfl,_⟩|⟨n,h⟩⟩ := (run_iff ..).mp ok
  · exact (allPositions x s a d).1.symm
  · have nd := Bool.eq_false_iff.mpr (mt (onDate_iff _).mp n)
    rcases h with ⟨rfl,w,_⟩|⟨⟨p,u⟩,_,e,_⟩
    · obtain ⟨_,_,_,_,_,_,_,_,b,_⟩ := w
      change x.file.due.through x.time = true at b
      simp [clock,reached,nd,b]
    · obtain ⟨_,_,_,_,_,_,_,_,b,_⟩ := u
      change x.time.earlier x.file.due = true at b
      have notYet : x.file.due.through x.time ≠ true := by
        rw [Moment.before_iff] at b
        rw [Ne,Moment.through_iff]
        omega
      simpa [clock,reached,nd,notYet] using e

private theorem beforeTerm {x : Input} {s : Early.Scope} {t : Ahead.Timing}
    (e : t = clock x s) (k : t = Ahead.clock x.file s (setting x)) : ¬ Mature x := by
  intro m
  rw [e.trans ((due_iff ..).mpr m)] at k
  cases q : setting x <;> simp [Ahead.clock,q] at k
  split at k <;> contradiction

def Grounds (v : Reading) (x : Input) (l : EndPoint) : Prop :=
  (CurrentDay x ∧ BasisOnDay v x.file l) ∨
  (¬ CurrentDay x ∧
    ((Mature x ∧ TextBasis v x.file l) ∨ (¬ Mature x ∧ v = .examples)))



theorem required_iff (v x l j s t z) (ok : run v x l j s = some (t,z)) :
    z.mode = .required ↔
      x.file.personal = [] ∧ inTime x s = true ∧ Grounds v x l := by
  have e := clock_eq v x l j s t z ok
  obtain ⟨a,_,⟨d,rfl,_,_,_,m,_⟩|⟨n,h⟩⟩ := (run_iff ..).mp ok
  · have y := (allPositions x s a d).2.1
    simpa [Grounds,d,y,mode_iff,Force] using
      (show z.mode = .required ↔ modeOnDay v x.file l = .required by
        rw [(mode_iff ..).mpr m])
  · rcases h with ⟨rfl,w,_,_,m,_⟩|⟨_,_,k,_,m,_⟩
    · have u := (due_iff ..).mp e.symm
      rw [← (decision_iff ..).mpr m,decision_iff]
      simp [Meaning,w,Grounds,n,inTime_iff,a,u]
    · have u := beforeTerm e k
      rw [m,k,Ahead.duty]
      simp [inTime_iff,Grounds,n,u,a,and_left_comm,and_comm]

theorem noBan (v x l j s t z) (ok : run v x l j s = some (t,z)) :
    z.mode ≠ .prohibited := by
  intro e
  obtain ⟨_,_,⟨_,_,_,_,_,m,_⟩|⟨_,⟨_,_,_,_,m,_⟩|⟨_,_,_,_,m,_⟩⟩⟩ := (run_iff ..).mp ok
  · rw [e] at m
    exact m
  · rw [e] at m
    exact m
  · rw [m] at e
    unfold Ahead.mode at e
    split at e <;> first | contradiction | split at e <;> contradiction

theorem observation (v x l j s t z) (ok : run v x l j s = some (t,z)) :
    Seen x.file j z.reply ∧ z.received = z.reply.map (fun a => a == Choice.accept) := by
  obtain ⟨_,_,⟨_,_,_,_,_,_,u⟩|⟨_,⟨_,_,_,_,_,u⟩|⟨_,_,_,_,_,u⟩⟩⟩ := (run_iff ..).mp ok
  all_goals exact u



def Support (x : Input) (l : EndPoint) (k : Interest) :=
  (CurrentDay x ∧ Initiative x.file l k) ∨
  (¬CurrentDay x ∧ ((Mature x ∧ Justified x.file l k) ∨
    (¬Mature x ∧ k = .forBuyer ∧ ∃ p, Ahead.Neighbour x.file p)))

theorem support_iff (v x l j s t z k) (ok : run v x l j s = some (t,z)) :
    z.assessment = .excludesInStrictSense k ↔ Support x l k := by
  have e := clock_eq v x l j s t z ok
  obtain ⟨_,_,⟨d,_,_,_,i,_⟩|⟨n,⟨rfl,_,_,i,_⟩|⟨g,_,a,b,_⟩⟩⟩ := (run_iff ..).mp ok
  · rw [← (attribution_iff ..).mpr i,attribution_iff]
    simp [Attribution,Support,d]
  · have m := (due_iff ..).mp e.symm
    rw [← (attribution ..).mpr i,strict_iff]
    simp [Support,n,m]
  · have u := beforeTerm e a
    simp [b,Support,n,u,g,eq_comm]



def Listed (x : Input) (l : EndPoint) :=
  Commissioned x.file.frame ∨
    (¬ Commissioned x.file.frame ∧ (arrears x = true ∨ Support x l .keepLease))

theorem grounds_iff (v x l j s t z) (ok : run v x l j s = some (t,z)) :
    Grounds v x l ↔ Listed x l ∨ (v = .examples ∧ ∃ k, Support x l k) := by
  have e := clock_eq v x l j s t z ok
  obtain ⟨_,_,⟨d,_⟩|⟨n,⟨rfl,_⟩|⟨g,_,a,_⟩⟩⟩ := (run_iff ..).mp ok
  · have empty := (allPositions x s ((run_iff ..).mp ok).1 d).2.2.2
    simp only [Grounds,Listed,Support,d,empty,BasisOnDay,true_and,not_true_eq_false,
      false_and,false_or,or_false,Bool.false_eq_true]
    constructor
    · rintro (h|h|⟨w,h⟩)
      · exact .inl (.inl h)
      · exact .inl (.inr ⟨h.1,h⟩)
      · exact .inr ⟨w,_,h⟩
    · rintro ((h|⟨_,h⟩)|⟨w,k,h⟩)
      · exact .inl h
      · exact .inr (.inl h)
      · cases k with
        | keepHome => exact (noHome _ _ h).elim
        | keepLease => exact .inr (.inl h)
        | forBuyer => exact .inr (.inr ⟨w,h⟩)
  · have m := (due_iff ..).mp e.symm
    have nd := Bool.eq_false_iff.mpr (mt (onDate_iff _).mp n)
    simp [Grounds,Listed,Support,n,m,arrears,nd,Foreign.arrears_iff,TextBasis,or_assoc]
  · have u := beforeTerm e a
    obtain ⟨p,b⟩ := g
    have nc : ¬Commissioned x.file.frame := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,h,_⟩ := b
      exact h
    have no := (Ahead.staysEarly _ _ b).1
    have g : ∃ p, Ahead.Neighbour x.file p := ⟨p,b⟩
    simp [Grounds,Listed,Support,n,u,arrears,Foreign.arrears_iff,no,nc,g]

theorem duty_iff (v x l j s t z) (ok : run v x l j s = some (t,z)) :
    z.mode = .required ↔ x.file.personal = [] ∧
    (Mature x ∨ (¬Mature x ∧ Ahead.Permitted x.file s (setting x))) ∧
    (Listed x l ∨ (v = .examples ∧ ∃ k, Support x l k)) := by
  rw [required_iff v x l j s t z ok,grounds_iff v x l j s t z ok,inTime_iff]
  simp [((run_iff ..).mp ok).1]

theorem personal_iff (v x l j s t z) (ok : run v x l j s = some (t,z)) :
    z.mode = .mayDecline ↔ x.file.personal ≠ [] := by
  obtain ⟨_,_,⟨_,_,_,_,_,m,_⟩|⟨_,⟨_,w,_,_,m,_⟩|⟨_,_,_,_,m,_⟩⟩⟩ := (run_iff ..).mp ok
  · rw [← (mode_iff ..).mpr m,mode_iff]
    rfl
  · rw [← (decision_iff ..).mpr m,decision_iff]
    exact and_iff_right w
  · rw [m]
    cases h : x.file.personal <;> simp [Ahead.mode,h,List.isEmpty]
    split <;> simp




theorem recover (x l j s t z) (a : Applies x) (d : CurrentDay x) (p : AtPlace x)
    (free : x.file.personal = [])
    (old : Ahead.run .examples x.file l j s (setting x) = some (t,z)) (early : t ≠ .due) :
    run .examples x l j s = some (.due,{z with mode := .required}) ∧
    run .listed x l j s = some (.due,{z with mode := .unresolved}) := by
  obtain ⟨e,_⟩|⟨⟨u,h⟩,g,_,i,_,reply,got⟩ := (Ahead.run_iff ..).mp old
  · exact (early e).elim
  obtain ⟨b,c,o,m,r,y,k,w,_,j',n,ex,care⟩ := h
  have f : Fit x := ⟨b,c,o,r,y,k,d.2,m,w,p,j'⟩
  have help : Initiative x.file l .forBuyer := ⟨n,.fertilizer u,ex,care,rfl⟩
  have attr : Attribution x.file l z.assessment := by rw [i]; exact help
  have openList : ¬BasisOnDay .listed x.file l := by
    rintro (q|q|⟨e,_⟩)
    · exact n q
    · have e := ((motive_iff ..).mpr q).symm.trans ((motive_iff ..).mpr help)
      cases e
    · cases e
  exact ⟨(run_iff ..).mpr ⟨a,p,Or.inl ⟨d,rfl,f,g,attr,
      ⟨free,Or.inr (Or.inr ⟨rfl,help⟩)⟩,reply,got⟩⟩,
    (run_iff ..).mpr ⟨a,p,Or.inl ⟨d,rfl,f,g,attr,⟨free,openList⟩,reply,got⟩⟩⟩

end Dogma.Foreign.HelperBasis.TenderOnDay
