import Dogma.RankLocalPath



set_option autoImplicit false

namespace Dogma.Rank.Direct
open Series (Entry Book Measure Sequence zero consume addDue total)




inductive Cap where
  | nominal | principal | priority
  deriving DecidableEq, Repr

structure Rule where
  measure : Measure
  cap : Cap
  deriving DecidableEq, Repr

def suitable (r : Rule) (c : Pact) : Bool :=
  match r.cap with
  | .priority => r.measure == .account && match c.terms with
    | .priority _ => true
    | .fraction .. => false
  | _ => true

theorem suitable_iff (r c) :
    suitable r c = true ↔ (r.cap = .priority →
      r.measure = .account ∧ ∃ k, c.terms = .priority k) := by
  cases h : r.cap <;> cases e : c.terms <;> simp [suitable,h,e]

def ceiling (r : Rule) (c : Pact) : Nat :=
  match r.cap, c.terms with
  | .priority, .priority n => min c.senior.units n
  | _, _ => c.senior.units

theorem ceiling_le (r c) : ceiling r c ≤ c.senior.units := by
  cases h : r.cap <;> cases e : c.terms <;> simp [ceiling,h,e] <;> omega



def plan (r : Rule) (c : Pact) (d q m : Nat) :=
  match r.cap with
  | .nominal => q
  | _ => max m (min q (ceiling r c - d))


abbrev Part := Key × Nat

inductive Route where
  | junior | senior | assignee | forward (parts : List Part)
  deriving DecidableEq, Repr

structure Row where
  cash : Item Delivery
  route : Route
  received : Bool
  deriving DecidableEq, Repr

def actual (xs : List Row) (t : Moment) :=
  (xs.filter Row.received).filter fun x => x.cash.time.through t

theorem actual_iff (xs t x) : x ∈ actual xs t ↔
    x ∈ xs ∧ x.received = true ∧ x.cash.time.through t = true := by
  simp [actual,List.mem_filter,and_assoc]



def ticket (x : Row) : Entry := ⟨x.cash,none⟩

def portion (x : Item Delivery) (p : Part) : Entry :=
  ⟨{x with what:={x.what with units:=p.2}},some p.1⟩

def postings (x : Row) : List Entry :=
  match x.route with
  | .junior => [ticket x]
  | .forward ps => ps.map (portion x.cash)
  | _ => []

def entries (xs : List Row) := xs.bind postings

def sumBy {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x::xs => f x + sumBy f xs

theorem sum_append {α : Type} (f : α → Nat) (xs ys : List α) :
    sumBy f (xs ++ ys) = sumBy f xs + sumBy f ys := by
  induction xs <;> simp [sumBy, *,Nat.add_assoc]

def junior (x : Row) := if x.route = .junior then x.cash.what.units else 0
def senior (x : Row) := if x.route = .senior then x.cash.what.units else 0
def redeemed (x : Row) := if x.route = .assignee then x.cash.what.units else 0
def sent (x : Row) :=
  match x.route with
  | .forward _ => x.cash.what.units
  | _ => 0

def share (s : Split) (x : Row) :=
  if x.route = .junior then s.owed x.cash.what.units else 0

def quota (r : Rule) (c : Pact) (xs : List Row) :=
  match r.measure with
  | .account => c.terms.owed (sumBy junior xs)
  | .payment => sumBy (share c.terms) xs

def debit (i : Key) (x : Row) :=
  match x.route with
  | .forward ps => sumBy (fun p : Part => if p.1 = i then p.2 else 0) ps
  | _ => 0

def distinct : List Part → Bool
  | [] => true
  | p::ps => ps.all (fun q => p.1 != q.1) && distinct ps

theorem distinct_iff (ps : List Part) :
    distinct ps = true ↔ ∀ pre p post, ps = pre ++ p::post → ∀ q ∈ post, p.1 ≠ q.1 := by
  induction ps with
  | nil =>
    simp only [distinct,true_iff]
    intro pre p post h
    cases pre <;> cases h
  | cons x xs ih =>
    simp only [distinct,Bool.and_eq_true,List.all_eq_true,bne_iff_ne,ih]
    constructor
    · rintro ⟨a,b⟩ (_|⟨y,ys⟩) p post hp
      · cases hp; exact a
      · cases hp; exact b ys p post rfl
    · exact fun h => ⟨h [] x xs rfl,fun pre p post e => h (x::pre) p post (by simp [e])⟩



def acquired (c : Pact) (n : Nat) := resulting c ⟨0,0,0,n⟩

def extra (r : Rule) (c : Pact) (pre : List Row) (x : Row) : Bool :=
  match x.route with
  | .junior => true
  | .senior => c.senior.direct x.cash
  | .assignee =>
    let m := sumBy sent pre
    let u := sumBy redeemed pre
    (acquired c (m-u)).direct x.cash && decide (u + x.cash.what.units ≤ m)
  | .forward ps =>
    !ps.isEmpty && distinct ps && sumBy Prod.snd ps == x.cash.what.units &&
      (r.cap != .priority ||
        decide (sumBy senior pre + sumBy sent pre + x.cash.what.units ≤ ceiling r c))



def Condition (r : Rule) (c : Pact) (pre : List Row) (x : Row) : Prop :=
  match x.route with
  | .junior => True
  | .senior => Qualifies c.senior x.cash
  | .assignee =>
    Qualifies (acquired c (sumBy sent pre - sumBy redeemed pre)) x.cash ∧
      sumBy redeemed pre + x.cash.what.units ≤ sumBy sent pre
  | .forward ps =>
    ps ≠ [] ∧ (∀ left p right, ps = left ++ p::right → ∀ q ∈ right, p.1 ≠ q.1) ∧
    sumBy Prod.snd ps = x.cash.what.units ∧
    (r.cap = .priority → sumBy senior pre + sumBy sent pre + x.cash.what.units ≤ ceiling r c)

theorem extra_iff (r c pre x) : extra r c pre x = true ↔ Condition r c pre x := by
  cases h : x.route with
  | forward ps =>
    have ne : (!ps.isEmpty) = true ↔ ps ≠ [] := by cases ps <;> simp [List.isEmpty]
    by_cases p : r.cap = .priority <;>
      simp only [extra,Condition,h,Bool.and_eq_true,ne,distinct_iff,beq_iff_eq,
        Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq,and_assoc] <;> simp [p]
  | _ => simp [extra,Condition,h,direct_iff]

def scan (r : Rule) (c : Pact) (pre : List Row) : List Row → Bool
  | [] => true
  | x::xs => extra r c pre x && scan r c (pre ++ [x]) xs

theorem scan_iff (r c pre xs) : scan r c pre xs = true ↔
    ∀ left x right, xs = left ++ x::right → Condition r c (pre ++ left) x := by
  induction xs generalizing pre with
  | nil =>
    simp only [scan,true_iff]
    intro left x right h
    cases left <;> cases h
  | cons x xs ih =>
    simp only [scan,Bool.and_eq_true,extra_iff,ih]
    constructor
    · rintro ⟨a,b⟩ (_|⟨y,ys⟩) z right eq
      · cases eq; simpa using a
      · cases eq; simpa using b ys z right rfl
    · intro h
      refine ⟨by simpa using h [] x xs rfl,?_⟩
      intro left y right e
      simpa using h (x::left) y right (by simp [e])




def read (r : Rule) (c : Pact) (xs : List Row) : Option Book :=
  if Local.live c && suitable r c && Trace.ordered (xs.map Row.cash) &&
     scan r c [] xs && decide (sumBy senior xs + sumBy sent xs ≤ c.senior.units)
  then consume r.measure c zero (entries xs) else none

def Checked (r : Rule) (c : Pact) (xs : List Row) (b : Book) :=
  Local.Current c ∧
  (r.cap = .priority → r.measure = .account ∧ ∃ k, c.terms = .priority k) ∧
  Trace.Admissible (xs.map Row.cash) ∧
  (∀ pre x post, xs = pre ++ x::post → Condition r c pre x) ∧
  sumBy senior xs + sumBy sent xs ≤ c.senior.units ∧
  Sequence r.measure c zero (entries xs) b

theorem read_iff (r c xs b) : read r c xs = some b ↔ Checked r c xs b := by
  simp only [read,Checked,Local.guarded,Bool.and_eq_true,Local.live_iff,suitable_iff,
    Trace.ordered_iff,scan_iff,List.nil_append,decide_eq_true_eq,Series.sequence_iff,and_assoc]

theorem rights {r c xs b} (h : Checked r c xs b) (pre post : List Row)
    (eq : xs = pre ++ post) :
    sumBy senior pre + sumBy sent pre ≤ c.senior.units ∧
    sumBy redeemed pre ≤ sumBy sent pre := by
  obtain ⟨_,_,_,each,limit,_⟩ := h
  rw [eq,sum_append,sum_append] at limit
  refine ⟨by omega,?_⟩
  have aux (ys : List Row) (start : List Row)
      (cut : xs = start ++ ys ++ post)
      (u : sumBy redeemed start ≤ sumBy sent start) :
      sumBy redeemed (start ++ ys) ≤ sumBy sent (start ++ ys) := by
    induction ys generalizing start with
    | nil => simpa using u
    | cons y ys step =>
      have k := each start y (ys ++ post) (by simpa using cut)
      have valid : sumBy redeemed (start ++ [y]) ≤ sumBy sent (start ++ [y]) := by
        rw [sum_append,sum_append]
        cases tag : y.route <;> simp [Condition,tag,redeemed,sent,sumBy] at k ⊢ <;> omega
      simpa using step (start ++ [y]) (by simpa using cut) valid
  simpa using aux pre [] (by simpa using eq) (Nat.le_refl 0)

theorem accurate {r c xs b} (h : Checked r c xs b) : Series.Accurate r.measure c b := by
  obtain ⟨⟨⟨_,_,_,_,_,_,_,_,_,legal,_⟩,_⟩,_,_,_,_,seq⟩ := h
  have step {a out es} (s : Sequence r.measure c a es out) :
      Series.Accurate r.measure c a → Series.Accurate r.measure c out := by
    induction s with
    | done => exact id
    | next ok _ ih => exact fun u => ih (Series.step _ _ _ _ legal u ok)
  exact step seq (Series.beginAt ..)

theorem entries_append (xs ys) : entries (xs ++ ys) = entries xs ++ entries ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change postings x ++ entries (xs ++ ys) = (postings x ++ entries xs) ++ entries ys
    rw [ih,List.append_assoc]

theorem total_append (f xs ys) : total f (xs ++ ys) = total f xs + total f ys := by
  induction xs <;> simp [total, *,Nat.add_assoc]

theorem separate_append (s xs ys) :
    Local.separate s (xs ++ ys) = Local.separate s xs + Local.separate s ys := by
  induction xs <;> simp [Local.separate, *,Nat.add_assoc]

theorem parts_total (ps : List Part) (x : Item Delivery) (s : Split) (i : Key) :
    let es := ps.map (portion x)
    total Option.isNone es = 0 ∧ total Option.isSome es = sumBy Prod.snd ps ∧
    total (fun k => k == some i) es = sumBy (fun p => if p.1 = i then p.2 else 0) ps ∧
    Local.separate s es = 0 := by
  induction ps with
  | nil => simp [total,sumBy,Local.separate]
  | cons p ps ih =>
    obtain ⟨a,b,d,u⟩ := ih
    simp only [List.map_cons,total,Local.separate,a,b,d,u]
    simp [sumBy,portion]

theorem cut_of_mem {α : Type} {xs : List α} {x : α} (m : x ∈ xs) :
    ∃ pre post, xs = pre ++ x::post := by
  induction xs with
  | nil => cases m
  | cons y ys ih =>
    rcases List.mem_cons.mp m with rfl|k
    · exact ⟨[],ys,rfl⟩
    · obtain ⟨a,b,e⟩ := ih k
      exact ⟨y::a,b,by simp [e]⟩

theorem matching {r c xs b} (h : Checked r c xs b) (x : Row) (mem : x ∈ xs)
    (ps : List Part) (k : x.route = .forward ps) :
    sumBy Prod.snd ps = x.cash.what.units := by
  obtain ⟨pre,post,e⟩ := cut_of_mem mem
  have g := h.2.2.2.1 pre x post e
  simp only [Condition,k] at g
  exact g.2.2.1


theorem physical (xs : List Row) (s : Split) (i : Key)
    (good : ∀ x ∈ xs, ∀ ps, x.route = .forward ps → sumBy Prod.snd ps = x.cash.what.units) :
    total Option.isNone (entries xs) = sumBy junior xs ∧
    total Option.isSome (entries xs) = sumBy sent xs ∧
    total (fun k => k == some i) (entries xs) = sumBy (debit i) xs ∧
    Local.separate s (entries xs) = sumBy (share s) xs := by
  induction xs with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨a,b,d,u⟩ := ih (fun y m => good y (List.mem_cons_of_mem _ m))
    have e : entries (x::xs) = postings x ++ entries xs := rfl
    simp only [e,total_append,separate_append,a,b,d,u,sumBy]
    cases k : x.route with
    | forward ps =>
      obtain ⟨j,m,t,f⟩ := parts_total ps x.cash s i
      rw [good x (List.mem_cons_self ..) ps k] at m
      simp [postings,k,j,m,t,f,junior,sent,debit,share]
    | _ => simp [postings,k,ticket,total,Local.separate,junior,sent,debit,share]

theorem counted {r c xs b} (h : Checked r c xs b) :
    b.paid = sumBy junior xs ∧ b.moved = sumBy sent xs ∧
    b.reserved = quota r c xs ∧ ∀ i, b.drawn i = sumBy (debit i) xs := by
  have seq := h.2.2.2.2.2
  obtain ⟨x,y,t⟩ := Series.counted seq
  simp only [zero,Nat.zero_add] at x y t
  have byId (i) := physical xs c.terms i (matching h)
  obtain ⟨j,m,_,p⟩ := byId 0
  refine ⟨x.trans j,y.trans m,?_,fun i => (t i).trans (byId i).2.2.1⟩
  cases v : r.measure with
  | account =>
    rw [(accurate h).2.2.2.2.2 v,x,j]
    simp [quota,v]
  | payment =>
    rw [v] at seq
    simpa [quota,v,zero,p] using Local.paymentSum seq

theorem amounts {r c xs b} (h : Checked r c xs b) :
    sumBy junior xs ≤ c.junior.units ∧ quota r c xs ≤ sumBy junior xs ∧
    sumBy sent xs ≤ quota r c xs ∧ sumBy senior xs + sumBy sent xs ≤ c.senior.units ∧
    sumBy redeemed xs ≤ sumBy sent xs := by
  obtain ⟨j,m,q,_⟩ := counted h
  obtain ⟨a,b,d,_⟩ := accurate h
  obtain ⟨e,f⟩ := rights h xs [] (by simp)
  exact ⟨j ▸ a,by rw [← q,← j]; exact b,by rw [← m,← q]; exact d,e,f⟩

end Dogma.Rank.Direct
