import Dogma.CessionFeeBridge
set_option autoImplicit false
namespace Dogma.Cession.Defence
open Mail

def arrivals (b : Box) (ms : List Move) (t : Moment) :=
  ms.bind (fun m => b.letters.bind (fun x =>
    if effective b.view m t x then x.reached.toList else []))

theorem arrivals_iff (b : Box) (ms : List Move) (t d : Moment) :
    d ∈ arrivals b ms t ↔ ∃ m ∈ ms, ∃ x ∈ b.letters,
      Effective b.view m t x ∧ x.reached=some d := by
  simp only [arrivals,Joint.collect,←effective_iff]
  apply exists_congr;intro m
  apply and_congr_right;intro _
  apply exists_congr;intro x
  cases effective b.view m t x <;> cases x.reached <;> simp [Option.toList]
  intro _;exact eq_comm

inductive Reading where | basis | held
  deriving Repr, DecidableEq

structure Plea where
  key : Key
  debtor : Person
  against : Person
  arisen : Moment
  available : Moment
  learned : Moment
  proved : Bool
  deriving Repr, DecidableEq

def byCut (g : Moment) (ds : List Moment) := ds.all (fun d => g.through d)
theorem byCut_iff (g : Moment) (ds : List Moment) :
    byCut g ds = true ↔ ∀ d ∈ ds, g.through d=true := by simp [byCut,List.all_eq_true]

def survives (v : Reading) (p : Plea) (ds : List Moment) :=
  byCut p.arisen ds && (v == Reading.basis || byCut p.available ds)

def present (p : Plea) (s : State) (claimant : Person) (t : Moment) :=
  p.key == s.current.b.key && p.debtor == s.current.b.debtor &&
    claimant == s.current.b.creditor && p.proved && p.arisen.through p.available &&
    p.arisen.through p.learned && p.available.through t && s.history.all (fun m => m.date.through t)

def reply (v : Reading) (s : State) (b : Box) (p : Plea) (claimant : Person) (t : Moment) :=
  present p s claimant t && p.against == s.first && s.first != claimant &&
    survives v p (arrivals b s.history t)

def Existing (p : Plea) (s : State) (claimant : Person) (t : Moment) :=
  p.key=s.current.b.key ∧ p.debtor=s.current.b.debtor ∧ claimant=s.current.b.creditor ∧
    p.proved=true ∧ p.arisen.through p.available=true ∧ p.arisen.through p.learned=true ∧
      p.available.through t=true ∧ ∀ m ∈ s.history, m.date.through t=true

theorem present_iff (p : Plea) (s : State) (k : Person) (t : Moment) :
    present p s k t=true ↔ Existing p s k t := by simp [present,Existing,List.all_eq_true,and_assoc]

theorem reply_iff (v : Reading) (s : State) (b : Box) (p : Plea) (k : Person) (t : Moment) :
    reply v s b p k t=true ↔ Existing p s k t ∧ p.against=s.first ∧ s.first ≠ k ∧
      (∀ d ∈ arrivals b s.history t, p.arisen.through d=true) ∧
      (v = .basis ∨ ∀ d ∈ arrivals b s.history t, p.available.through d=true) := by
  simp [reply,present_iff,survives,byCut_iff,and_assoc]



inductive Recognition where | notified | became
  deriving Repr, DecidableEq

def throughHolder (u : Recognition) (v : Reading) (b : Box) (p : Plea) (t : Moment)
    (m n : Move) (xs : List Move) :=
  m.next == p.against && n.old == p.against && m.date.through p.arisen &&
    (u == Recognition.became || seen b p.arisen m) &&
    survives v p (arrivals b (n::xs) t)

def ThroughHolder (u : Recognition) (v : Reading) (b : Box) (p : Plea) (t : Moment)
    (m n : Move) (xs : List Move) :=
  m.next=p.against ∧ n.old=p.against ∧ m.date.through p.arisen=true ∧
    (u=.became ∨ ∃ x ∈ b.letters, Effective b.view m p.arisen x) ∧
    (∀ d ∈ arrivals b (n::xs) t, p.arisen.through d=true) ∧
    (v=.basis ∨ ∀ d ∈ arrivals b (n::xs) t, p.available.through d=true)

theorem throughHolder_iff (u v b p t m n xs) :
    throughHolder u v b p t m n xs=true ↔ ThroughHolder u v b p t m n xs := by
  simp [throughHolder,ThroughHolder,notified,survives,byCut_iff,and_assoc]

def along (q : Move → Move → List Move → Bool) : List Move → Bool
  | m::n::xs => q m n xs || along q (n::xs)
  | _ => false

theorem along_iff (q : Move → Move → List Move → Bool) (ms : List Move) :
    along q ms=true ↔ ∃ before m n rest, ms=before++m::n::rest ∧ q m n rest=true := by
  induction ms with
  | nil =>
    simp only [along,Bool.false_eq_true,false_iff]
    rintro ⟨_ | ⟨_,_⟩,m,n,xs,h,_⟩ <;> cases h
  | cons a ys ih =>
    have split : (∃ before m n rest, a::ys=before++m::n::rest ∧ q m n rest=true) ↔
        (∃ n rest, ys=n::rest ∧ q a n rest=true) ∨ along q ys=true := by
      rw [ih]
      constructor
      · rintro ⟨_ | ⟨d,ds⟩,m,n,xs,h,g⟩
        · simp at h
          exact .inl ⟨n,xs,h.2,h.1.symm ▸ g⟩
        · exact .inr ⟨ds,m,n,xs,(List.cons.inj h).2,g⟩
      · rintro (⟨n,xs,rfl,g⟩|⟨ds,m,n,xs,rfl,g⟩)
        · exact ⟨[],a,n,xs,rfl,g⟩
        · exact ⟨a::ds,m,n,xs,rfl,g⟩
    rw [split]
    cases ys <;> simp [along,and_assoc]

def carried (u : Recognition) (v : Reading) (s : State) (b : Box)
    (p : Plea) (k : Person) (t : Moment) :=
  present p s k t && p.against != k && along (throughHolder u v b p t) s.history

theorem carried_iff (u v s b p k t) :
    carried u v s b p k t=true ↔ Existing p s k t ∧ p.against≠k ∧
      ∃ before m n rest, s.history=before++m::n::rest ∧ ThroughHolder u v b p t m n rest := by
  simp [carried,present_iff,along_iff,throughHolder_iff,and_assoc]



def returned (u : Recognition) (v : Reading) (s : State) (b : Box)
    (p : Plea) (k : Person) (t : Moment) :=
  present p s k t && p.against == k &&
  s.history.getLast?.any (fun m => m.next == k && p.arisen.earlier m.date) &&
  ((s.first==k && survives v p (arrivals b s.history t)) ||
    along (throughHolder u v b p t) s.history)

theorem returned_iff (u v s b p k t) :
    returned u v s b p k t=true ↔ Existing p s k t ∧ p.against=k ∧
    (∃ m, s.history.getLast?=some m ∧ m.next=k ∧ p.arisen.earlier m.date=true) ∧
    ((s.first=k ∧ survives v p (arrivals b s.history t)=true) ∨
    ∃ before m n rest, s.history=before++m::n::rest ∧ ThroughHolder u v b p t m n rest) := by
  cases z : s.history.getLast? <;>
    simp [returned,present_iff,z,Option.any,along_iff,throughHolder_iff,and_assoc]

def put (u : Recognition) (v : Reading) (s : State) (b : Box) (p : Plea) (k : Person)
    (submitted t : Moment) :=
  submitted.through t && p.learned.through submitted &&
    (reply v s b p k submitted || carried u v s b p k submitted || returned u v s b p k submitted)

def raised (v : Reading) (s : State) (b : Box) (p : Plea) (k : Person)
    (submitted t : Moment) := put .notified v s b p k submitted t

theorem put_iff (u v s b p k submitted t) :
    put u v s b p k submitted t=true ↔ submitted.through t=true ∧
      p.learned.through submitted=true ∧
      (reply v s b p k submitted=true ∨ carried u v s b p k submitted=true ∨
       returned u v s b p k submitted=true) := by
  simp [put,and_assoc,or_assoc]

theorem raised_iff (v : Reading) (s : State) (b : Box) (p : Plea) (k : Person)
    (submitted t : Moment) :
    raised v s b p k submitted t=true ↔ submitted.through t=true ∧ p.learned.through submitted=true ∧
      (reply v s b p k submitted=true ∨ carried .notified v s b p k submitted=true ∨
       returned .notified v s b p k submitted=true) :=
  put_iff ..

def file (u : Recognition) (v : Reading) (r : Right) (b : Box) (xs : List (Item Action))
    (p : Plea) (k : Person) (submitted t : Moment) :=
  (review r b submitted xs).bind fun s => some (put u v s b p k submitted t)

theorem file_iff (u v r b xs p k submitted t) :
    file u v r b xs p k submitted t=some true ↔
    let es := xs.filter (fun x => x.time.through submitted)
    Trace.Admissible es ∧ ∃ s, History b (beginAt r) es s ∧
      submitted.through t=true ∧ p.learned.through submitted=true ∧
      (reply v s b p k submitted=true ∨ carried u v s b p k submitted=true ∨
       returned u v s b p k submitted=true) := by
  simp only [file,Option.bind_eq_some,Option.some.injEq,Mail.checked,put_iff,and_assoc,exists_and_left]

def own (s : State) (b : Box) (p : Plea) (k : Person) (t : Moment) :=
  present p s k t && p.against == k &&
    s.history.getLast?.any (fun m => m.next == k && seen b p.arisen m)

theorem own_iff (s : State) (b : Box) (p : Plea) (k : Person) (t : Moment) :
    own s b p k t=true ↔ Existing p s k t ∧ p.against=k ∧
      ∃ m, s.history.getLast?=some m ∧ m.next=k ∧ ∃ x ∈ b.letters, Effective b.view m p.arisen x := by
  cases z : s.history.getLast? <;> simp [own,present_iff,z,Option.any,notified,and_assoc]

theorem nesting (s : State) (b : Box) (p : Plea) (k : Person) (t : Moment)
    (h : reply .held s b p k t = true) : reply .basis s b p k t = true := by
  obtain ⟨a,c,d,e,_⟩ := (reply_iff ..).mp h
  exact (reply_iff ..).mpr ⟨a,c,d,e,Or.inl rfl⟩

theorem common (a d : Moment) (ds : List Moment) :
    (byCut a ds=true ∧ byCut d ds=false) ↔
      (∀ t ∈ ds, a.through t=true) ∧ ∃ t ∈ ds, t.earlier d=true := by
  have k (x : Moment) : d.through x = false ↔ x.earlier d = true := by
    rw [←Bool.not_eq_true,Moment.through_iff,Moment.before_iff];omega
  rw [byCut_iff,←Bool.not_eq_true,byCut_iff]
  simp [k]

theorem consistent (a d : Moment) (h : a.through d=true) (ds : List Moment) :
    (byCut a ds != byCut d ds) = true ↔ byCut a ds=true ∧ byCut d ds=false := by
  have u : byCut d ds=true → byCut a ds=true := by
    simp only [byCut_iff,Moment.through_iff] at *
    intro ok e he
    have := ok e he;omega
  cases k : byCut a ds <;> cases l : byCut d ds <;> simp_all
end Dogma.Cession.Defence
