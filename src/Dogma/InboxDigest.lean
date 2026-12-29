import Dogma.InboxFirst



set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox
open Life Life.Ledger Mixed Revision Integrated Common
open Bundle (Rated Aligned)
open Bundle.Standard (Mark marks fitsAt consistentAt)

def tick (t : Moment) : Time := ⟨t.day,t.pos⟩

def step : Option Mark → Step
  | none => .absent
  | some (a,b) => .made (tick a) (Evidence.ofOption (some b))

def digest (t : Moment) (ys : List Rated) : Pair.Letter :=
  match on t .dispatch ys, on t .delivery ys with
  | none,_ => .absent
  | some (a,b),none => .posted (tick a) b
  | some (a,b),some (c,d) => .arrived (tick a) (tick c) b d

def stamp (l : Pair.Letter) : Trigger → Step
  | .dispatch => l.sent
  | .delivery => l.delivered

theorem absent (t ys) (h : on t .dispatch ys=none) : ys=[] := by
  have e := (empty _).mp h
  cases ys with
  | nil => rfl
  | cons y ys => simp [Bundle.Standard.marks,act] at e

theorem extractMark (t ys v) : stamp (digest t ys) v=step (on t v ys) := by
  cases x : on t .dispatch ys with
  | none =>
    rw [absent t ys x]
    cases v <;> rfl
  | some a =>
    cases y : on t .delivery ys <;> cases v <;> simp [digest,x,y,stamp,step,
      Pair.Letter.sent,Pair.Letter.delivered]

theorem byEnd (t ys v) : prompt (digest t ys) v=((on t v ys).any Prod.snd) := by
  cases x : on t .dispatch ys with
  | none =>
    rw [absent t ys x]
    cases v <;> rfl
  | some a =>
    cases y : on t .delivery ys <;> cases v <;> simp [digest,x,y,prompt,Option.any]

theorem latestJudge (t ys v) (h : consistentAt (marks t v ys)=true) :
    prompt (digest t ys) v=true ↔ ∃ x ∈ marks t v ys, x.2=true := by
  rw [byEnd,on]
  cases e : firstMark (marks t v ys) with
  | none => simp [(empty _).mp e,Option.any]
  | some x => exact firstTrue e h

theorem origin {s : Packet} {ys : List Rated}
    (aligned : Aligned s.asOf (known s.asOf s.mail) ys) {v m}
    (inside : m ∈ marks s.asOf v ys) :
    ∃ y ∈ ys, y.original ∈ s.mail ∧ recorded s.asOf y.original=true ∧
    ∃ a, act s.asOf y.original v=some a ∧ m=(a.time,Bundle.grade v y) := by
  obtain ⟨y,p,a,h,e⟩ := (Bundle.Standard.dated ..).mp inside
  have j := List.mem_map_of_mem Rated.original p
  rw [Bundle.original aligned] at j
  obtain ⟨g,r⟩ := List.mem_filter.mp j
  exact ⟨y,p,g,r,a,h,e⟩

theorem orderedMark {i n d s ys}
    (rel : Relevant i n d s) (al : Aligned s.asOf (known s.asOf s.mail) ys)
    {v m} (p : m ∈ marks s.asOf v ys) :
    (atEvent d.paid).earlier m.1=true ∧ m.1.through s.asOf=true := by
  obtain ⟨y,_,j,f,a,e,rfl⟩ := origin al p
  obtain ⟨sent,_,_,_,_,after,got⟩ := rel.2.2.2.2.2 _ j f
  cases v with
  | dispatch =>
    change some y.original.sent=some a at e
    cases e
    exact ⟨after,sent⟩
  | delivery =>
    change arrival _ _=some a at e
    have a0 : y.original.got=some a ∧ a.time.through s.asOf=true := by
      cases q : y.original.got with
      | none => simp [arrival,q] at e
      | some z =>
        cases b : z.time.through s.asOf <;> simp [arrival,q,b] at e
        subst z
        exact ⟨rfl,b⟩
    have b := got a a0.1 a0.2
    have u : y.original.sent.time.through a.time=true := by
      simp only [Moment.through_iff,Moment.earlier,Bool.or_eq_true,Bool.and_eq_true,
        beq_iff_eq,decide_eq_true_eq] at b ⊢
      omega
    exact ⟨through_of_earlier after u,a0.2⟩

theorem gap {s : Packet} {ys : List Rated} (k)
    (al : Aligned s.asOf (known s.asOf s.mail) ys) (sep : Separate s k)
    {v m} (p : m ∈ marks s.asOf v ys) : m.1≠k := by
  obtain ⟨y,_,j,f,a,e,rfl⟩ := origin al p
  exact sep.2 _ j f _ _ e

theorem different {t k : Moment} (h : t≠k) : (tick t == tick k) = false := by
  apply Bool.eq_false_iff.mpr
  intro e
  apply h
  cases t;cases k
  simpa [tick] using e

def fact (b : Bool) := Evidence.ofOption (some b)

theorem atPayment {i n d s ys}
    (rel : Relevant i n d s) (al : Aligned s.asOf (known s.asOf s.mail) ys)
    (k v) (sep : Separate s k) (h : consistentAt (marks s.asOf v ys)=true) :
    (stamp (digest s.asOf ys) v).atCut (instant d.paid) (tick k) =
      (fact (Bundle.occurred s.asOf k v ys),fact (Bundle.prompt s.asOf k v ys)) := by
  rw [extractMark,← seen,← soon _ _ _ _ h]
  unfold on
  cases r : firstMark (marks s.asOf v ys) with
  | none => rfl
  | some m =>
    have j := (start _ _ r).1
    have a : earlier (instant d.paid) (tick m.1)=true := (orderedMark rel al j).1
    have b := different (gap k al sep j)
    have c : earlier (tick m.1) (tick k)=m.1.earlier k := rfl
    simp only [step,Step.atCut,a,b,c,observed,timelyBefore,Option.any]
    cases m.1.earlier k <;> rfl

end Dogma.Repeat.Immediate.SeriesLink.Inbox
