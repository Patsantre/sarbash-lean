import Dogma.AlternativePartsChecks
import Dogma.Shop







set_option autoImplicit false
namespace Dogma.Alternative.Abstain

inductive Channel where
  | register (deal : Deal) (debt : Key)
  | conduct (who : Person) (what : Object)
  deriving DecidableEq, Repr

structure Span where
  scope : Channel
  lo : Moment
  hi : Moment
  deriving DecidableEq, Repr

structure Deed where
  actor : Person
  object : Object
  deriving DecidableEq, Repr

structure History where
  start : Moment
  stop : Moment
  spans : List Span
  deeds : List (Item Deed)
  deriving DecidableEq, Repr

def nextTick (m : Moment) : Moment := ⟨m.day, m.pos+1⟩

def recorded (ss : List Span) (c : Channel) (m : Moment) :=
  ss.any fun s => s.scope == c && m.inside s.lo s.hi

def Recorded (ss : List Span) (c : Channel) (m : Moment) : Prop :=
  ∃ s ∈ ss, s.scope = c ∧ s.lo.through m = true ∧ m.through s.hi = true

theorem recorded_iff (ss c m) : recorded ss c m = true ↔ Recorded ss c m := by
  simp [recorded,Recorded,List.any_eq_true,Moment.inside]



def covers (ss : List Span) (c : Channel) (l u : Moment) :=
  !(l.through u) || (recorded ss c l && ss.all fun s =>
    !(s.scope == c && l.through s.hi && s.hi.earlier u) || recorded ss c (nextTick s.hi))

def Covered (ss : List Span) (c : Channel) (l u : Moment) : Prop :=
  ∀ m, l.through m = true → m.through u = true → Recorded ss c m

private theorem greatest (ss : List Span) (p : Span → Prop) (e : ∃ s ∈ ss, p s) :
    ∃ s ∈ ss, p s ∧ ∀ z ∈ ss, p z → z.hi.through s.hi = true := by
  induction ss with
  | nil => simp at e
  | cons a ss ih =>
    by_cases h : ∃ s ∈ ss, p s
    · obtain ⟨b,k,v,top⟩ := ih h
      by_cases larger : p a ∧ b.hi.earlier a.hi = true
      · refine ⟨a,by simp,larger.1,?_⟩
        intro z j w
        rcases List.mem_cons.mp j with rfl|j
        · simp [Moment.through]
        · exact Moment.inclusive (top z j w) (by simp [Moment.through,larger.2])
      · refine ⟨b,List.mem_cons_of_mem _ k,v,?_⟩
        intro z j w
        rcases List.mem_cons.mp j with rfl|j
        · have n : ¬ b.hi.earlier z.hi = true := fun q => larger ⟨w,q⟩
          simp only [Moment.before_iff,Moment.through_iff] at n ⊢
          omega
        · exact top z j w
    · obtain ⟨z,k,v⟩ := e
      rcases List.mem_cons.mp k with rfl|k
      · refine ⟨z,by simp,v,?_⟩
        intro b j w
        rcases List.mem_cons.mp j with rfl|j
        · simp [Moment.through]
        · exact (h ⟨b,j,w⟩).elim
      · exact (h ⟨z,k,v⟩).elim

theorem covers_iff (ss c l u) : covers ss c l u = true ↔ Covered ss c l u := by
  have test : covers ss c l u = true ↔
      l.through u = true → Recorded ss c l ∧
      ∀ s ∈ ss, s.scope = c → l.through s.hi = true → s.hi.earlier u = true →
        Recorded ss c (nextTick s.hi) := by
    cases h : l.through u <;>
      simp [covers,h,List.all_eq_true,recorded_iff,and_imp]
    intro _
    constructor
    · intro f s j q v w
      simpa [q,v,w] using f s j
    · intro f s j
      by_cases q : s.scope = c
      · cases v : l.through s.hi <;> cases w : s.hi.earlier u <;> simp
        exact Or.inr (f s j q v w)
      · simp [q]
  rw [test]
  constructor
  · intro h m lm mu
    obtain ⟨⟨a,ma,ca,al,la⟩,check⟩ := h (Moment.inclusive lm mu)
    by_cases has : Recorded ss c m
    · exact has
    have lt (z : Span) (j : z ∈ ss) (q : z.scope = c) (b : z.lo.through m = true) :
        z.hi.earlier m = true := by
      have n : ¬m.through z.hi = true := fun f => has ⟨z,j,q,b,f⟩
      simp only [Moment.through_iff,Moment.before_iff] at n ⊢
      omega
    obtain ⟨z,j,⟨q,b,k⟩,top⟩ := greatest ss
      (fun s => s.scope = c ∧ s.lo.through m = true ∧ l.through s.hi = true)
      ⟨a,ma,ca,Moment.inclusive al lm,la⟩
    have zm := lt z j q b
    have zu : z.hi.earlier u = true := by
      simp only [Moment.before_iff,Moment.through_iff] at zm mu ⊢
      omega
    obtain ⟨y,i,f,g,v⟩ := check z j q k zu
    have bound : y.hi.through z.hi = true := by
      apply top y i
      simp only [nextTick,Moment.before_iff,Moment.through_iff] at zm g v k ⊢
      exact ⟨f,by omega,by omega⟩
    simp only [nextTick,Moment.through_iff] at bound v
    omega
  · intro h hu
    refine ⟨h l (by simp [Moment.through]) hu,?_⟩
    intro z _ _ a b
    apply h <;> simp only [nextTick,Moment.before_iff,Moment.through_iff] at a b ⊢ <;> omega

def earlierOf (x y : Moment) := if x.through y then x else y

theorem below (x y z : Moment) :
    z.through (earlierOf x y) = true ↔ z.through x = true ∧ z.through y = true := by
  unfold earlierOf
  split <;> simp only [Moment.through_iff] at * <;> omega

variable (a : Case) (h : History) (t : Moment) (i : Act)

def objectLog := Channel.conduct a.d i.object

def watched := covers h.spans (objectLog a i) h.start (earlierOf t h.stop)

def Watched : Prop :=
  ∀ m, h.start.through m = true → m.through h.stop = true → m.through t = true →
    Recorded h.spans (.conduct a.d i.object) m

theorem watched_iff : watched a h t i = true ↔ Watched a h t i := by
  simp only [watched,objectLog,covers_iff,Covered,below,and_imp,Watched]
  exact ⟨fun f m l u d => f m l d u,fun f m l d u => f m l u d⟩

def relevant (x : Item Deed) :=
  x.what.actor == a.d && x.what.object == i.object &&
    x.time.inside h.start h.stop && x.time.through t

def hit := h.deeds.any (relevant a h t i)

def Hit : Prop :=
  ∃ x ∈ h.deeds, x.what.actor = a.d ∧ x.what.object = i.object ∧
    h.start.through x.time = true ∧ x.time.through h.stop = true ∧ x.time.through t = true

theorem hit_iff : hit a h t i = true ↔ Hit a h t i := by
  simp [hit,Hit,List.any_eq_true,relevant,Moment.inside,and_assoc]

theorem hit_stays (u : Moment) (le : t.through u = true) (found : Hit a h t i) :
    Hit a h u i := by
  obtain ⟨x,m,d,b,l,r,v⟩ := found
  exact ⟨x,m,d,b,l,r,Moment.inclusive v le⟩



def progress : Shop.State :=
  if hit a h t i then .violation
  else if t.earlier h.start then .upcoming
  else if !watched a h t i then .incompleteData
  else if t.earlier h.stop then .stillRunning else .completed

def Progress : Shop.State → Prop
  | .violation => Hit a h t i
  | .upcoming => ¬ Hit a h t i ∧ t.earlier h.start = true
  | .incompleteData => ¬ Hit a h t i ∧ h.start.through t = true ∧ ¬ Watched a h t i
  | .stillRunning => ¬ Hit a h t i ∧ h.start.through t = true ∧ Watched a h t i ∧ t.earlier h.stop = true
  | .completed => ¬ Hit a h t i ∧ h.start.through t = true ∧ Watched a h t i ∧ h.stop.through t = true

theorem complement (u v : Moment) : u.earlier v = false ↔ v.through u = true := by
  rw [← Bool.not_eq_true,Moment.before_iff,Moment.through_iff]
  omega

theorem progress_iff (s) : progress a h t i = s ↔ Progress a h t i s := by
  have k (x y : Moment) : y.through x = true ↔ x.earlier y = false := (complement ..).symm
  cases s <;> simp only [progress,Progress,← hit_iff,← watched_iff,k] <;>
    cases hit a h t i <;> cases t.earlier h.start <;> cases watched a h t i <;>
    cases t.earlier h.stop <;> decide


def Kept : Prop := h.stop.through t = true ∧
    Covered h.spans (.conduct a.d i.object) h.start h.stop ∧ ¬ Hit a h h.stop i

theorem kept_iff (order : h.start.through h.stop = true) :
    progress a h t i = .completed ↔ Kept a h t i := by
  rw [progress_iff]
  constructor
  · rintro ⟨no,_,w,e⟩
    exact ⟨e,fun m l u => w m l u (Moment.inclusive u e),fun p => no (hit_stays _ _ _ _ _ e p)⟩
  · rintro ⟨e,w,no⟩
    refine ⟨?_,Moment.inclusive order e,fun m l u _ => w m l u,e⟩
    rintro ⟨x,m,d,o,l,u,_⟩
    exact no ⟨x,m,d,o,l,u,u⟩

end Dogma.Alternative.Abstain
