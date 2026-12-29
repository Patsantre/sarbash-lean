import Dogma.AstreinteCutClock




set_option autoImplicit false
namespace Dogma.Redress.Nature.Choice.Act.Cut
open Preserve (Matter Original omit)

abbrev Entry := Item Delivery

def past (m : Matter) : Matter :=
  {m with given := m.given.filter (fun e => e.time.through m.t)
          cash := m.cash.filter (fun e => e.time.through m.t)}

theorem seenCash (m e) :
    e ∈ (past m).cash ↔ e ∈ m.cash ∧ e.time.through m.t=true := by
  simp [past,List.mem_filter]

theorem seenGiven (m e) :
    (past m).given=some e ↔ m.given=some e ∧ e.time.through m.t=true :=
  filtered ..

theorem unseen (m : Matter) (xs : Cash) (h : ∀ e∈xs,m.t.earlier e.time=true) :
    past {m with cash := m.cash++xs}=past m := by
  have k : xs.filter (fun e => e.time.through m.t)=[] := by
    induction xs with
    | nil => rfl
    | cons e es ih =>
      have g := hidden _ _ (h e (List.mem_cons_self ..))
      simp [List.filter,g,ih (fun y a => h y (List.mem_cons_of_mem _ a))]
  simp only [past,Matter.mk.injEq,true_and]
  have l (ys : Cash) : (ys++xs).filter (fun e => e.time.through m.t) =
      ys.filter (fun e => e.time.through m.t) := by
    induction ys with
    | nil => exact k
    | cons e es ih => cases g : e.time.through m.t <;> simp [List.filter,g,ih]
  simp [l]



def Source (m : Matter) (o : Option Receipt) (e : Entry) :=
  m.given=some e ∨ o.map Receipt.e=some e ∨ e ∈ m.cash ∧ Qualifies m.i.debt e

def Unique (m : Matter) (o : Option Receipt) (v : Option Entry) :=
  ∀ e,v=some e ↔ Source m o e

def choose (m : Matter) (o : Option Receipt) :=
  m.given.orElse (fun _ => (o.map Receipt.e).orElse
    (fun _ => (m.cash.filter m.i.debt.direct).head?))

def matchesAll (m : Matter) (o : Option Receipt) (v : Option Entry) :=
  m.given.all (fun e => v==some e) && o.all (fun y => v==some y.e) &&
    m.cash.all (fun e => !m.i.debt.direct e || v==some e)

private theorem iffOr (a b : Bool) : (!a || b)=true ↔ (a=true → b=true) := by
  cases a <;> simp

theorem matches_iff (m o v) :
    matchesAll m o v=true ↔ ∀ e,Source m o e → v=some e := by
  simp only [matchesAll,Bool.and_eq_true,List.all_eq_true,iffOr,beq_iff_eq,
    Source,←direct_iff]
  cases m.given <;> cases o <;>
    simp [Option.all,or_imp,forall_and,and_imp,and_assoc]

theorem chosen (m o e) (h : choose m o=some e) : Source m o e := by
  cases a : m.given with
  | some x =>
    simp [choose,a,Option.orElse] at h
    exact .inl (by rw [a,h])
  | none =>
    cases o with
    | some y =>
      simp [choose,a,Option.orElse] at h
      exact .inr (.inl (by simp [h]))
    | none =>
      have k : e ∈ m.cash.filter m.i.debt.direct := by
        simp [choose,a,Option.orElse] at h
        cases g : m.cash.filter m.i.debt.direct <;> simp [g] at h ⊢
        exact .inl h.symm
      obtain ⟨a1,a2⟩ := List.mem_filter.mp k
      exact Or.inr (Or.inr ⟨a1,(direct_iff ..).mp a2⟩)

theorem absent (m o) : choose m o=none ↔ ∀ e,¬ Source m o e := by
  constructor
  · intro h e g
    rcases g with a|a|⟨a,b⟩
    · simp [choose,a,Option.orElse] at h
    · cases k : m.given <;> simp [choose,k,a,Option.orElse] at h
    · have w := List.mem_filter.mpr ⟨a,(direct_iff ..).mpr b⟩
      cases k : m.given <;> cases o <;> simp [choose,k,Option.orElse] at h
      cases j : m.cash.filter m.i.debt.direct <;> simp [j] at h w
  · intro h
    cases g : choose m o with
    | none => rfl
    | some e => exact (h e (chosen m o e g)).elim

theorem picked (m o v) :
    matchesAll m o (choose m o)=true ∧ choose m o=v ↔ Unique m o v := by
  rw [matches_iff]
  constructor
  · rintro ⟨a,rfl⟩ e
    exact ⟨chosen m o e,a e⟩
  · intro h
    have j : choose m o=v := by
      cases k : choose m o with
      | none =>
        cases g : v with
        | none => rfl
        | some e => exact ((absent ..).mp k e ((h e).mp g)).elim
      | some e => exact ((h e).mpr (chosen m o e k)).symm
    exact ⟨fun e a => j.trans ((h e).mpr a),j⟩



def tell (m : Matter) (v : Option Entry) : Matter :=
  {m with given := v, cash := omit m.i.debt m.cash}

def goodRows (m : Matter) :=
  Trace.ordered m.cash && m.cash.all (fun e => Foreign.money e.what.object)

def Rows (m : Matter) :=
  Trace.Admissible m.cash ∧ ∀ e∈m.cash,∃ k,e.what.object=.money k

theorem rows_iff (m) : goodRows m=true ↔ Rows m := by
  simp [goodRows,Rows,Trace.ordered_iff,List.all_eq_true,Foreign.money_iff]

def unify (m : Matter) (o : Option Receipt) : Option Matter :=
  let v := choose m o
  let a := tell m v
  if goodRows m && matchesAll m o v && Preserve.admissible a then some a else none

def Unified (m : Matter) (o : Option Receipt) (a : Matter) :=
  Rows m ∧ Unique m o a.given ∧ a=tell m a.given ∧ Original a

theorem unified (m o a) : unify m o=some a ↔ Unified m o a := by
  simp only [unify,Defects.if_result,Bool.and_eq_true,rows_iff,Preserve.original,
    Option.some.injEq,Unified]
  constructor
  · rintro ⟨⟨⟨s,k⟩,h⟩,rfl⟩
    exact ⟨s,(picked ..).mp ⟨k,rfl⟩,rfl,h⟩
  · rintro ⟨s,g,e,h⟩
    obtain ⟨k,j⟩ := (picked ..).mpr g
    have l : tell m (choose m o)=a := by rw [j,←e]
    exact ⟨⟨⟨s,k⟩,l.symm ▸ h⟩,l⟩

theorem otherRows (m o a) (h : Unified m o a) (e) :
    e∈a.cash ↔ e∈m.cash ∧ ¬Qualifies m.i.debt e := by
  have k : a.cash=omit m.i.debt m.cash := congrArg Matter.cash h.2.2.1
  simp [k,omit,List.mem_filter,←direct_iff]

theorem mainRow (m o a e) (h : Unified m o a) (i : e∈m.cash) :
    a.given=some e ↔ Qualifies m.i.debt e := by
  constructor
  · intro j
    have g : a.i=m.i := by rw [h.2.2.1]; rfl
    rw [←g]
    exact (h.2.2.2.2.2.2.2.2 e j).2.1
  · exact fun q => (h.2.1 e).mpr (.inr (.inr ⟨i,q⟩))

theorem complete (m o a e) (h : Unified m o a) (s : Source m o e) :
    Qualifies m.i.debt e ∧ e.what.units=m.i.debt.units ∧
      (∀ x∈a.cash,x.uid≠e.uid ∧ x.time≠e.time) := by
  have g : a.i=m.i := by rw [h.2.2.1]; rfl
  rw [←g]
  exact (h.2.2.2.2.2.2.2.2 e ((h.2.1 e).mpr s)).2

theorem distinct (m o a) (h : Unified m o a) (e f) (s : Source m o e)
    (i : Source m o f) : e=f :=
  Option.some.inj (((h.2.1 e).mpr s).symm.trans ((h.2.1 f).mpr i))

theorem seenSource (m r e) :
    Source (past m) (view r m.t).delivered e ↔
    Source m r.delivered e ∧ e.time.through m.t=true := by
  have k : (view r m.t).delivered.map Receipt.e=some e ↔
      r.delivered.map Receipt.e=some e ∧ e.time.through m.t=true := by
    cases g : r.delivered with
    | none => simp [view,g,Option.filter]
    | some y =>
      by_cases a : y.e=e
      · subst e
        cases b : y.e.time.through m.t <;> simp [view,g,b,Option.filter]
      cases b : y.e.time.through m.t <;> simp [view,g,b,Option.filter,a]
  simp only [Source,seenGiven,seenCash,k,or_and_right,show (past m).i=m.i from rfl]
  simp [and_assoc,and_comm,and_left_comm,or_and_right,and_or_left]

theorem optionExt {α : Type} {x y : Option α}
    (h : ∀ a,x=some a ↔ y=some a) : x=y := by
  cases x with
  | some a => exact ((h a).mp rfl).symm
  | none =>
    cases y with
    | none => rfl
    | some a => exact (h a).mpr rfl

theorem equivalent (m o u v) (rows : Rows m ↔ Rows u)
    (same : ∀ e,Source m o e ↔ Source u v e)
    (rest : ∀ a,tell m a=tell u a) : unify m o=unify u v := by
  apply optionExt
  intro a
  simp only [unified,Unified,Unique,rows,same,rest]

theorem mirror (m e y) (k : e∈m.cash) (d : Qualifies m.i.debt e) (a : y.e=e) :
    unify m none=unify m (some (y : Receipt)) := by
  apply equivalent _ _ _ _ Iff.rfl _ (fun _ => rfl)
  intro x
  have h : e=x → x ∈ m.cash ∧ Qualifies m.i.debt x := by
    rintro rfl
    exact ⟨k,d⟩
  simp [Source,a]
  constructor
  · exact fun g => g.imp_right Or.inr
  · exact fun g => g.imp_right (fun z => z.elim h id)

theorem outside (m : Matter) (e) : e ∈ omit m.i.debt m.cash ↔
    e ∈ m.cash ∧ ¬Qualifies m.i.debt e := by
  simp [omit,List.mem_filter,←direct_iff]

theorem omitTwice (b : Bond) (xs : Cash) : omit b (omit b xs)=omit b xs := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    cases k : b.direct e <;> simp [omit,List.filter,k] at ih ⊢ <;> exact ih



theorem transfer (m : Matter) (y : Receipt) (rows : Rows m)
    (hit : y.e ∈ m.cash) (d : Qualifies m.i.debt y.e)
    (one : ∀ e∈m.cash,Qualifies m.i.debt e → e=y.e) :
    unify m none=unify {m with cash := omit m.i.debt m.cash} (some y) := by
  apply equivalent
  · have h : Rows {m with cash := omit m.i.debt m.cash} :=
      ⟨Trace.ordered_subset rows.1 _,fun e g => rows.2 e ((outside ..).mp g).1⟩
    exact ⟨fun _ => h,fun _ => rows⟩
  · intro e
    simp only [Source,Option.map,Option.some.injEq,outside]
    constructor
    · rintro (h|p|⟨a,b⟩)
      · exact .inl h
      · contradiction
      · exact .inr (.inl (one _ a b).symm)
    · rintro (h|h|⟨⟨_,g⟩,b⟩)
      · exact .inl h
      · subst e
        exact .inr (.inr ⟨hit,d⟩)
      · exact (g b).elim
  · intro a
    simp [tell,omitTwice]




def attach (r : Record) (a : Matter) :=
  {r with delivered := a.given.map (fun e =>
    ⟨e,(r.delivered.map Receipt.mode).getD .voluntary⟩)}

theorem attached (r a) : (attach r a).delivered.map Receipt.e=a.given := by
  cases k : a.given <;> simp [attach,k]

theorem faithful (m r a) (h : Unified m r.delivered a) (y : Receipt)
    (g : r.delivered=some y) : (attach r a).delivered=some y := by
  have k := (h.2.1 y.e).mpr (.inr (.inl (by simp [g])))
  simp [attach,k,g]

theorem taken (m r a e) (h : Unified m r.delivered a) :
    (attach r a).delivered.map Receipt.e=some e ↔ Source m r.delivered e := by
  rw [attached,h.2.1]



def title (r : Record) (t : Moment) : Bond := {duty r t with units := accrued r t}

def funded (r t) (xs : Cash) :=
  xs.all (fun e => e.uid != r.x.case.number &&
    (!(title r t).direct e || decide (volume (title r t) e.time xs ≤ accrued r e.time))) &&
    decide (volume (title r t) t xs ≤ accrued r t)

def Funded (r : Record) (t : Moment) (xs : Cash) :=
  (∀ e∈xs,e.uid≠r.x.case.number ∧ (Qualifies (title r t) e →
    ∃ n,Received (title r t) e.time xs n ∧ n≤accrued r e.time)) ∧
    (∃ n,Received (title r t) t xs n ∧ n≤accrued r t)

theorem funded_iff (r t xs) : funded r t xs=true ↔ Funded r t xs := by
  simp only [funded,Funded,Bool.and_eq_true,List.all_eq_true,bne_iff_ne,iffOr,
    decide_eq_true_eq,←direct_iff,←received_iff,exists_eq_left']

def bill (r t xs) :=
  if funded r t xs then some (Dogma.balance (title r t) t xs) else none

def Bill (r t xs z) :=
  Funded r t xs ∧ ∃ n,Received (title r t) t xs n ∧ Balances (accrued r t) n z

theorem account (r t xs z) : bill r t xs=some z ↔ Bill r t xs z := by
  simp only [bill,Defects.if_result,Option.some.injEq,funded_iff,balance_iff,Bill]
  rfl

theorem credited (r t xs z) (h : Bill r t xs z) :
    z.credited=volume (title r t) t xs ∧ z.openAmount+z.credited=accrued r t ∧ z.extra=0 := by
  obtain ⟨⟨_,u,k,b⟩,v,p,q⟩ := h
  rw [←received_iff] at k p
  unfold Balances at q
  omega

theorem noAdvance (r t xs z e) (h : Bill r t xs z) (i : e∈xs) (a : Qualifies (title r t) e) :
    volume (title r t) e.time xs ≤ accrued r e.time := by
  obtain ⟨n,g,k⟩ := (h.1.1 e i).2 a
  rwa [(received_iff ..).mpr g]

theorem separate (w r t e) (ok : Ready w r t) :
    ¬(Qualifies r.x.case.suit.obligation e ∧ Qualifies (title r t) e) := by
  exact fun ⟨a,b⟩ => ok.1.1.1.2.1 (a.2.1.symm.trans b.2.1)

theorem losses (m : Matter) (r : Record) (x : Loss) (b : Bool)
    (h : Original m) (n : x.id≠r.x.case.number) :
    Redress.demand m.i m.t x b (omit (title r m.t) m.cash) =
      Redress.demand m.i m.t x b m.cash :=
  Preserve.payment m.i m.t x b m.cash r h.2.2.2.1 n

end Dogma.Redress.Nature.Choice.Act.Cut
