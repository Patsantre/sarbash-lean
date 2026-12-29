import Dogma.ExitInKindNotice




set_option autoImplicit false

namespace Dogma.ExitInKind
open Redress Redress.Release
open Redress.Release.Penalty
open Redress.Release.Penalty.Series (Row Award tape received)

structure Charge where
  award : Award
  daily : Option (Forfeit.History × Forfeit.Choice) := none

structure Matter where
  suit : Nature.Suit
  rows : List Row
  letter : Option Letter := none
  charge : Option Charge := none

def scan (c : Charge) (xs : List Row) (t : Moment) :=
  match c.daily with
  | none => Series.inspect .exact c.award xs t
  | some (h,w) => Series.fromHistory .exact h w c.award xs t

def Settled (a : Award) (xs : List Row) (t : Moment) (e : Row) :=
  Series.Named a t ∧ e∈xs ∧ e.time.through t=true ∧ Series.Crosses .exact a xs e

def Rated (c : Charge) (xs : List Row) (t : Moment) :=
  ∀ h w, c.daily=some (h,w) → Series.Assessed h w c.award xs t ∧
    ∀ e, Settled c.award xs t e →
      e.time.day=h.observe.day ∨ e.time.day=h.observe.day+1

theorem inspected (a xs t out) (k : Series.inspect .exact a xs t=some out) :
    Trace.Admissible (tape xs t) ∧ ∀ e, e∈out ↔ Settled a xs t e := by
  have ord : Trace.Admissible (tape xs t) := by
    unfold Series.inspect at k
    split at k
    · exact (Trace.ordered_iff _).mp (by assumption)
    contradiction
  refine ⟨ord,fun e => ⟨fun mem => ((Series.found ..).mp ⟨out,k,mem⟩).2,?_⟩⟩
  intro s
  obtain ⟨ys,g,i⟩ := (Series.found .exact a xs t e).mpr ⟨ord,s⟩
  exact (Option.some.inj (g.symm.trans k)) ▸ i

theorem scan_iff (c xs t out) :
    scan c xs t=some out ↔ Series.inspect .exact c.award xs t=some out ∧ Rated c xs t := by
  cases h : c.daily with
  | none => simp [scan,h,Rated]
  | some hw =>
    obtain ⟨hist,w⟩ := hw
    simp only [scan,h,Series.from_iff,Rated,Option.some.injEq,Prod.mk.injEq]
    constructor
    · rintro ⟨ass,i,ok⟩
      refine ⟨i,?_⟩
      rintro _ _ ⟨rfl,rfl⟩
      exact ⟨ass, fun e g => ok e (((inspected _ _ _ _ i).2 e).mpr g)⟩
    · rintro ⟨i,g⟩
      obtain ⟨a,d⟩ := g hist w ⟨rfl,rfl⟩
      exact ⟨a,i,fun e m => d e (((inspected _ _ _ _ i).2 e).mp m)⟩



def feeDate (a : Award) (xs : List Row) (t : Moment) (out : List Row) :=
  accordAt a.suit t (out.head?.map (Series.comparison a xs))

theorem feeDate_iff (a xs t out) (ok : Series.inspect .exact a xs t=some out) (d) :
    feeDate a xs t out=some d ↔ ∃ e, Settled a xs t e ∧ e.time=d := by
  have k := (inspected _ _ _ _ ok).2
  cases out with
  | nil => simp [feeDate,accordAt,Option.filter,← k]
  | cons e es =>
    have m : e∈e::es := .head _
    have date : feeDate a xs t (e::es)=some e.time := (Series.released _ _ _ _ _ _ ok m).2
    rw [date,Option.some.injEq]
    exact ⟨fun h => ⟨e,(k e).mp m,h⟩,fun ⟨f,p,g⟩ =>
      (congrArg Item.time (Series.one _ _ _ _ _ _ _ ok ok e f m ((k f).mpr p))).trans g⟩

def distinct (x : Matter) (t : Moment) :=
  x.letter.all fun l => !l.note.time.through t ||
    (tape x.rows t).all fun e => e.uid != l.note.uid

def check (x : Matter) (t : Moment) : Option (Option Moment) :=
  if distinct x t && Trace.ordered (tape x.rows t) then
    match x.charge with
    | none => some none
    | some c =>
      if c.award.suit==x.suit then (scan c x.rows t).map (feeDate c.award x.rows t)
      else none
  else none

def Valid (x : Matter) (t : Moment) :=
  (∀ l, x.letter=some l → l.note.time.through t=true →
    ∀ e∈tape x.rows t, e.uid≠l.note.uid) ∧
  Trace.Admissible (tape x.rows t) ∧
  ∀ c, x.charge=some c → c.award.suit=x.suit ∧ Rated c x.rows t

def ByFee (x : Matter) (t d : Moment) :=
  ∃ c, x.charge=some c ∧ ∃ e, Settled c.award x.rows t e ∧ e.time=d

theorem distinct_iff (x t) : distinct x t=true ↔
    ∀ l, x.letter=some l → l.note.time.through t=true →
      ∀ e∈tape x.rows t, e.uid≠l.note.uid := by
  cases h : x.letter with
  | none => simp [distinct,h,Option.all]
  | some l =>
    cases k : l.note.time.through t <;> simp [distinct,h,Option.all,k,List.all_eq_true]

theorem valid_iff (x t) : (∃ f, check x t=some f) ↔ Valid x t := by
  unfold check Valid
  rw [← and_assoc]
  split
  · rename_i valid
    simp only [Bool.and_eq_true,distinct_iff,Trace.ordered_iff] at valid
    rw [and_iff_right valid]
    cases x.charge with
    | none => simp
    | some c =>
      have ord := (Trace.ordered_iff _).mpr valid.2
      have ex : ∃ out, Series.inspect .exact c.award x.rows t=some out := by
        simp [Series.inspect,ord]
      simp only [beq_iff_eq,Option.some.injEq,forall_eq]
      by_cases eq : c.award.suit=x.suit
      · simp only [eq,if_true,true_and]
        obtain ⟨out,i⟩ := ex
        cases g : scan c x.rows t with
        | none =>
          simp [eq]
          intro r
          have a := (scan_iff ..).mpr ⟨i,r⟩
          rw [g] at a
          contradiction
        | some ys => simp [eq,((scan_iff ..).mp g).2]
      simp [eq]
  · rename_i bad
    simp only [Bool.and_eq_true,distinct_iff,Trace.ordered_iff] at bad
    rw [iff_false_intro bad, false_and]
    simp

theorem fee_iff (x t f) (ok : check x t=some f) (d) :
    f=some d ↔ ByFee x t d := by
  unfold check at ok
  split at ok
  · cases h : x.charge with
    | none => simp [h] at ok; simp [← ok,ByFee,h]
    | some c =>
      simp only [h] at ok
      split at ok
      · cases g : scan c x.rows t with
        | none => simp [g] at ok
        | some out =>
          rw [g] at ok
          have eq : feeDate c.award x.rows t out=f := Option.some.inj ok
          simpa [← eq,ByFee,h] using feeDate_iff _ _ _ _ ((scan_iff ..).mp g).1 d
      contradiction
  contradiction

def ByNotice (x : Matter) (t d : Moment) :=
  ∃ l, x.letter=some l ∧ Lawful x.suit x.rows t l ∧ l.note.time=d

def Ends (x : Matter) (t : Moment) :=
  (∃ u, ByNotice x t u) ∨ (∃ u, ByFee x t u)

abbrev Reason := Option (Cause × Moment)

def First (x : Matter) (t : Moment) : Reason → Prop
  | none => ¬ Ends x t
  | some (.refusal,u) => ByNotice x t u ∧ ∀ v, ByFee x t v → u.earlier v=true
  | some (.fee,v) => ByFee x t v ∧ ∀ u, ByNotice x t u → v.earlier u=true
  | some (.simultaneous,u) => ByNotice x t u ∧ ByFee x t u

def reason (x : Matter) (t : Moment) (f : Option Moment) :=
  earliest (noticeAt x.suit x.rows t x.letter) f

private theorem earlier_iff (u v : Moment) :
    (u≠v ∧ u.earlier v≠true) ↔ v.earlier u=true := by
  cases u; cases v
  simp [Moment.before_iff]
  omega

theorem first_iff (x t f) (ok : check x t=some f) (r) :
    reason x t f=r ↔ First x t r := by
  have n (d) : ByNotice x t d ↔ noticeAt x.suit x.rows t x.letter=some d :=
    (notice_iff ..).symm
  have b (d) := (fee_iff x t f ok d).symm
  cases r with
  | none =>
    simp only [First,Ends,n,b,reason]
    cases noticeAt x.suit x.rows t x.letter <;> cases f <;> simp [earliest]
    repeat' first | split | simp
  | some p =>
    obtain ⟨k,d⟩ := p
    cases k <;> simp only [First,n,b,reason] <;>
      cases noticeAt x.suit x.rows t x.letter <;> cases f <;> simp [earliest]
    all_goals
      rename_i u v
      rcases Moment.total u v with h|h|h
      · have g := (earlier_iff v u).mpr h
        simp [h,g.2,Ne.symm g.1,g.1]
        intro w; rw [← w]; simp [h,g.2,g.1,Ne.symm g.1]
      · subst v; simp [Moment.earlier]; try intro e; rw [← e]; simp
      · have g := (earlier_iff u v).mpr h
        simp [h,g.2,g.1,Ne.symm g.1]
        intro w; rw [← w]; simp [h,g.2,g.1,Ne.symm g.1]

theorem byCut (x t k d) (a : First x t (some (k,d))) : d.through t=true := by
  have letter : ByNotice x t d → d.through t=true := by
    rintro ⟨_,_,g,rfl⟩
    exact g.2.1
  cases k with
  | refusal => exact letter a.1
  | simultaneous => exact letter a.1
  | fee =>
    obtain ⟨⟨_,_,_,g,rfl⟩,_⟩ := a
    exact g.2.2.1



def residual (s : Nature.Suit) (r : Reason) :=
  match r with
  | none => s
  | some (_,d) => {s with closed:=some d}

def ask (x : Matter) (t : Moment) (r : Reason) (money : Evidence) :=
  let s := residual x.suit r
  Evidence.conclude (after s t none none money false).options fun free =>
    free && Nature.admits Nature.Trials.reading s t &&
    volume s.obligation t (received x.rows)==0

def Ready (x : Matter) (t : Moment) :=
  Nature.Eligible Nature.Trials.reading x.suit t ∧
    Received x.suit.obligation t (received x.rows) 0

theorem ask_iff (x t r) (h : First x t r) (money) :
    (ask x t r money).allows true=true ↔
    money.allows false=true ∧ Ready x t ∧ ¬Ends x t := by
  have raw (s : Nature.Suit) :
      (Evidence.conclude (after s t none none money false).options fun free =>
        free && Nature.admits Nature.Trials.reading s t &&
          volume s.obligation t (received x.rows)==0).allows true=true ↔
        money.allows false=true ∧ Nature.Eligible Nature.Trials.reading s t ∧
        Received s.obligation t (received x.rows) 0 := by
    simp only [Evidence.conclude_iff,Evidence.option_iff,Bool.and_eq_true,beq_iff_eq,
      Nature.admits_iff,received_iff,and_assoc]
    constructor
    · rintro ⟨_,g,rfl,a,p⟩
      exact ⟨((still ..).mp g).1,a,p⟩
    · rintro ⟨q,a,p⟩
      exact ⟨true,(still ..).mpr ⟨q,rfl,rfl,a.2.2.1⟩,rfl,a,p⟩
  unfold ask
  dsimp only
  rw [raw]
  cases r with
  | none =>
    have no : ¬Ends x t := h
    simp [residual,Ready,no]
  | some p =>
    obtain ⟨k,d⟩ := p
    have cut := byCut _ _ _ _ h
    have ended : Ends x t := by
      cases k with
      | refusal | simultaneous => exact Or.inl ⟨d,h.1⟩
      | fee => exact Or.inr ⟨d,h.1⟩
    have cannot : ¬Nature.Eligible Nature.Trials.reading (residual x.suit (some (k,d))) t := by
      intro a
      have g := ((Nature.alive_iff ..).mp a.2.2.1).2 d rfl
      simp only [Moment.through_iff,Moment.before_iff] at cut g
      omega
    simp [ended,cannot]

structure Decision where
  cause : Reason
  inKind : Evidence
  deriving Repr, DecidableEq

def evaluate (x : Matter) (t : Moment) (money := Evidence.no) : Option Decision :=
  (check x t).map fun f =>
    let r := reason x t f
    ⟨r,ask x t r money⟩

theorem outcome_iff (x t m z) :
    evaluate x t m=some z ↔ Valid x t ∧ First x t z.cause ∧ ask x t z.cause m=z.inKind := by
  rw [← valid_iff]
  cases g : check x t with
  | none => simp [evaluate,g]
  | some f =>
    cases z
    simp [evaluate,g,← first_iff x t f g]
    intro h; rw [h]

theorem possible_iff (x t m) :
    (∃ z, evaluate x t m=some z ∧ z.inKind.allows true=true) ↔
    Valid x t ∧ m.allows false=true ∧ Ready x t ∧ ¬Ends x t := by
  constructor
  · rintro ⟨z,ok,a⟩
    obtain ⟨v,f,q⟩ := (outcome_iff ..).mp ok
    rw [← q,ask_iff _ _ _ f] at a
    exact ⟨v,a⟩
  · rintro ⟨v,q,a,h⟩
    exact ⟨⟨none,ask x t none m⟩,(outcome_iff ..).mpr ⟨v,h,rfl⟩,
      (ask_iff x t none h m).mpr ⟨q,a,h⟩⟩

theorem noDemand_iff (x t m z) (ok : evaluate x t m=some z)
    (free : m.allows false=true) (ready : Ready x t) :
    z.inKind.allows true=false ↔ Ends x t := by
  obtain ⟨_,f,q⟩ := (outcome_iff ..).mp ok
  rw [← q,← Bool.not_eq_true,ask_iff _ _ _ f]
  simp [free,ready]



theorem afterExit (x t u) (v : Valid x t) (exit : Ends x t)
    (later : Moment.through t u=true) (money) :
    ¬∃ z, evaluate x u money=some z ∧ z.inKind.allows true=true := by
  rw [possible_iff]
  rintro ⟨w,_,_,notEnded⟩
  apply notEnded
  rcases exit with ⟨d,l,key,law,date⟩|⟨d,c,atC,e,k,date⟩
  · obtain ⟨a,g,tail⟩ := law
    have now : l.note.time.through u=true := by
      simp only [Moment.through_iff] at later g ⊢
      omega
    exact Or.inl ⟨d,l,key,⟨a,now,tail⟩,date⟩
  · have i := (Series.found .exact c.award x.rows t e).mpr ⟨v.2.1,k⟩
    obtain ⟨out,h,m⟩ := i
    have j := Series.retained _ _ _ _ _ h _ m _ later w.2.1
    exact Or.inr ⟨d,c,atC,e,((Series.found ..).mp j).2,date⟩




theorem feeReceipt (x t d) (v : Valid x t) (k : ByFee x t d) :
    ∃ c, x.charge=some c ∧
      Received c.award.fine d (received x.rows) c.award.fine.units ∧
      (∀ u, Moment.earlier u d=true →
        volume c.award.fine u (received x.rows)<c.award.fine.units) ∧
      volume x.suit.obligation t
        ((received x.rows).filter fun e => !c.award.fine.direct e) =
        volume x.suit.obligation t (received x.rows) := by
  obtain ⟨c,g,e,⟨named,_,_,cross⟩,rfl⟩ := k
  refine ⟨c,g,Series.exactSum _ _ _ cross,Series.earliest _ _ _ _ cross,?_⟩
  rw [← (v.2.2 c g).1]
  exact (Series.separate _ _ named _).2

end Dogma.ExitInKind
