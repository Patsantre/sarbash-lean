import Dogma.InboxDigest
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 2500
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox
open Life Life.Ledger Mixed Revision Integrated Common
open Bundle (Rated Aligned)
open Bundle.Standard (Mark marks fitsAt consistentAt)

def uniform (s : Packet) (ys : List Rated) :=
  consistentAt (marks s.asOf .dispatch ys) && consistentAt (marks s.asOf .delivery ys)

def Admissible (s : Packet) (ys : List Rated) :=
  Aligned s.asOf (known s.asOf s.mail) ys ∧ ∀ v, ∃ b, fitsAt (marks s.asOf v ys) b

def options (s : Packet) :=
  (Bundle.versions s.asOf (known s.asOf s.mail)).filter (uniform s)

theorem options_iff (s ys) : ys ∈ options s ↔ Admissible s ys := by
  simp only [options,List.mem_filter,Bundle.aligned_iff,uniform,Bool.and_eq_true,
    Bundle.Standard.possible,Admissible]
  exact and_congr_right' ⟨fun ⟨a,b⟩ v => by cases v; exact a; exact b,
    fun h => ⟨h .dispatch,h .delivery⟩⟩

def full (s : Packet) := s.sent.exhaustive==.yes && s.delivered.exhaustive==.yes

def packetAt (i : Integrated.Request) (s : Packet) (q : Question) (ys : List Rated) :=
  test i q (digest s.asOf ys)



structure Response where
  book : Integrated.Report
  obligation : Answer
  hearings : Except Fault (List (List Rated × Hearing))

def casesOf (i : Integrated.Request) (s : Packet) (q : Question) : Except Fault (List (List Rated × Hearing)) :=
  if full s then
    let ys := options s
    if ys.isEmpty then .error .clash
    else .ok (ys.map fun a => (a,packetAt i s q a))
  else .error .partialRecord

def read (i : Integrated.Request) (s : Packet) (q : Question) : Except Fault Response :=
  if simultaneous i s then
    match Integrated.evaluate i strict, docket i q.discharge s with
    | .error e, _ => .error (.history e)
    | _, .error e => .error e
    | .ok z, .ok u => .ok ⟨z,u,casesOf i s q⟩
  else .error .notCurrent

def Record (i : Integrated.Request) (s : Packet) (q : Question) (z : Integrated.Report) (u : Answer) :=
  OneCut i s ∧ Integrated.Recorded i z ∧ z.passes strict=true ∧
    Required z q.discharge u.duty ∧ Relevant i q.discharge u.duty s ∧ u=answer u.duty s

theorem read_iff (i s q z u g) : read i s q=.ok ⟨z,u,g⟩ ↔
    Record i s q z u ∧ g=casesOf i s q := by
  have atD : docket i q.discharge s=.ok u ∧ Integrated.evaluate i strict=.ok z ↔
      Integrated.Recorded i z ∧ z.passes strict=true ∧ Required z q.discharge u.duty ∧
      Relevant i q.discharge u.duty s ∧ u=answer u.duty s := by
    rw [records,checked]
    constructor
    · rintro ⟨⟨a,d,r,p,f,g,rfl⟩,k⟩
      have e := Except.ok.inj (k.symm.trans (Integrated.graph.mpr ⟨r,p⟩))
      subst a
      exact ⟨r,p,f,g,rfl⟩
    · rintro ⟨r,p,f,g,w⟩
      exact ⟨⟨z,u.duty,r,p,f,g,w⟩,Integrated.graph.mpr ⟨r,p⟩⟩
  unfold Record
  rw [←atD,←simultaneous_iff]
  cases a : simultaneous i s <;> cases b : Integrated.evaluate i strict <;>
    cases c : docket i q.discharge s <;>
    simp [read,a,b,c,eq_comm,and_assoc,and_comm,and_left_comm]

theorem cash (i s q z u g) (r : read i s q=.ok ⟨z,u,g⟩) :
    Integrated.evaluate i strict=.ok z ∧ duty z q.discharge=some u.duty ∧
    u.sent=s.outcome .dispatch ∧ u.received=s.outcome .delivery := by
  obtain ⟨⟨_,a,b,h,_,e⟩,_⟩ := (read_iff ..).mp r
  exact ⟨Integrated.graph.mpr ⟨a,b⟩,(duty_iff ..).mpr h,
    congrArg Answer.sent e,congrArg Answer.received e⟩

theorem incomplete (i s q) : casesOf i s q=.error .partialRecord ↔ full s=false := by
  cases v : full s <;> cases e : (options s).isEmpty <;> simp [casesOf,v,e]

theorem inconsistent (i s q) : casesOf i s q=.error .clash ↔
    full s=true ∧ ¬ ∃ ys, Admissible s ys := by
  have no : ¬(∃ ys, Admissible s ys) ↔ options s=[] := by
    simp only [←options_iff]
    cases options s with
    | nil => simp
    | cons a tail =>
      have someOne : ∃ y, y ∈ a::tail := ⟨a,List.mem_cons_self ..⟩
      exact ⟨fun h => False.elim (h someOne),fun h => by contradiction⟩
  rw [no]
  cases a : full s <;> cases b : options s <;> simp [casesOf,a,b,List.isEmpty]

theorem listed (i s q ys b) :
    (∃ xs, casesOf i s q=.ok xs ∧ (ys,b) ∈ xs) ↔
      full s=true ∧ Admissible s ys ∧ b=packetAt i s q ys := by
  rw [←options_iff]
  cases a : full s with
  | false => simp [casesOf,a]
  | true =>
    simp only [casesOf,a,if_true,true_and]
    split
    · next h =>
      cases e : options s with
      | nil => simp
      | cons => simp [e,List.isEmpty] at h
    · constructor
      · rintro ⟨xs,h,m⟩
        have w := Except.ok.inj h
        subst xs
        obtain ⟨a,k,w⟩ := List.mem_map.mp m
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj w
        exact ⟨k,rfl⟩
      · rintro ⟨a,rfl⟩
        exact ⟨_,rfl,List.mem_map.mpr ⟨_,a,rfl⟩⟩

def Accepted (i s q z u ys b k) :=
  ∃ xs, read i s q=.ok ⟨z,u,.ok xs⟩ ∧ (ys,b) ∈ xs ∧ k ∈ Hearing.accepts s q b

theorem accepted_iff (i s q z u ys b k) : Accepted i s q z u ys b k ↔
    Record i s q z u ∧ full s=true ∧ Admissible s ys ∧ b=packetAt i s q ys ∧
    k ∈ Hearing.accepts s q b := by
  constructor
  · rintro ⟨xs,e,m,h⟩
    obtain ⟨r,g⟩ := (read_iff ..).mp e
    obtain ⟨a,y,w⟩ := (listed ..).mp ⟨xs,g.symm,m⟩
    exact ⟨r,a,y,w,h⟩
  · rintro ⟨r,a,y,w,h⟩
    obtain ⟨xs,g,m⟩ := (listed ..).mpr ⟨a,y,w⟩
    exact ⟨xs,(read_iff ..).mpr ⟨r,g.symm⟩,m,h⟩

end Dogma.Repeat.Immediate.SeriesLink.Inbox
