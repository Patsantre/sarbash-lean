import Dogma.WindUpDutySecurity




set_option autoImplicit false
namespace Dogma.Windup.Duty
open Security




def Protected (b : Bond) (u : File) (e : Entry) (gap j : Nat) :=
  let size := min b.units u.surety.cap
  j < size ∧ size ≤ j + gap ∧
    ∃ d ∈ u.suits, Personal.End.addressed u.surety d = true ∧
      d.route ≠ .informalDemand ∧ d.sent.earlier e.when = true ∧ d.lo ≤ j ∧ j < d.hi



inductive Tally (p : Nat → Prop) : Nat → Nat → Prop
  | empty : Tally p 0 0
  | skip {i n} : Tally p i n → ¬p i → Tally p (i+1) n
  | take {i n} : Tally p i n → p i → Tally p (i+1) (n+1)

theorem tally_iff {test : Nat → Bool} {p : Nat → Prop} (h : ∀ j, test j = true ↔ p j)
    (i n : Nat) : Personal.End.count test i = n ↔ Tally p i n := by
  constructor
  · rintro rfl
    induction i with
    | zero => exact .empty
    | succ i ih =>
      rw [Personal.End.count]
      split
      · next k => exact .take ih ((h i).mp k)
      next k => exact .skip ih (fun m => k ((h i).mpr m))
  intro t
  induction t with
  | empty => rfl
  | skip _ no ih => rw [Personal.End.count,ih,if_neg (fun m => no ((h _).mp m)),Nat.add_zero]
  | take _ yes ih => rw [Personal.End.count,ih,if_pos ((h _).mpr yes)]

variable {f : Sheet} {c s : Moment} {b : Bond} {e : Entry} {u : File}

theorem unit_iff (a : Facts f c s) (m : b ∈ f.debts) (l : Linked f c b u)
    (z : closing f c = some e) (j : Nat) :
    protectedUnit {} (cover f c b u e) u.suits c s j = true ↔
      Protected b u e (row f c b).gap j := by
  have linkNow := linkAtClose a m l z
  have off : writeOff (cover f c b u e).book .debtor c s .yes = some (row f c b).gap :=
    writtenOff a m z
  have ledger := (project a m z).2.2.2
  rw [protectedUnit,linkNow,off]
  simp only [Option.isSome_some,Bool.true_and,
    Personal.End.keeps,Personal.End.matchesUnit,Personal.End.timely,eligible,absorbed,
    cover,book,show atClose (Book.mk b e (assignedActs f c b)) = balance b c f.acts from ledger,
    Protected,row,balance,settle,Bool.and_eq_true,Bool.or_eq_true,List.any_eq_true,
    bne_iff_ne,beq_iff_eq,decide_eq_true_eq,Bool.false_eq_true,false_and,false_or,
    true_and,or_false,and_assoc]
  constructor
  · rintro ⟨k,g,v,d⟩
    exact ⟨by omega,by omega,d⟩
  rintro ⟨k,g,d⟩
  exact ⟨by omega,by omega,by omega,d⟩

theorem amount_iff (a : Facts f c s) (m : b ∈ f.debts) (l : Linked f c b u)
    (z : closing f c = some e) (n : Nat) :
    covered {} (cover f c b u e) u.suits c s = n ↔
      Tally (Protected b u e (row f c b).gap) b.units n :=
  tally_iff (unit_iff a m l z) _ _

inductive Effect where
  | paid
  | inProcess
  | deferred (basis : Step)
  | liquidation (preserved : Nat)
  deriving DecidableEq, Repr

structure Answer where
  account : Row
  stakeBeforeLiquidation : Nat
  effect : Effect
  deriving DecidableEq, Repr



def effect (f : Sheet) (c s : Moment) (b : Bond) (u : File) : Effect :=
  if stake f c b u = 0 then .paid
  else match closing f c with
  | none => .inProcess
  | some e =>
    if u.noSpecial = .yes then .liquidation (covered {} (cover f c b u e) u.suits c s)
    else .deferred (ordinary e c s u.noSpecial)

def review (f : Sheet) (c s : Moment) (b : Bond) (u : File) : Option Answer := do
  let r ← inspect f c s b
  if backed f c b u then some ⟨r,stake f c b u,effect f c s b u⟩ else none

def Allowed (f : Sheet) (c s : Moment) (b : Bond) (u : File) (gap : Nat) : Effect → Prop
  | .paid => Received b c f.acts b.units
  | .inProcess => ¬ Received b c f.acts b.units ∧ closing f c = none
  | .deferred why => ¬ Received b c f.acts b.units ∧
      ∃ e, closing f c = some e ∧ u.noSpecial ≠ .yes ∧ ordinary e c s u.noSpecial = why
  | .liquidation n => ¬ Received b c f.acts b.units ∧
      ∃ e, closing f c = some e ∧ u.noSpecial = .yes ∧
        Tally (Protected b u e gap) b.units n

theorem effect_iff (a : Facts f c s) (m : b ∈ f.debts) (l : Linked f c b u)
    (r : Effect) :
    effect f c s b u = r ↔ Allowed f c s b u (row f c b).gap r := by
  have h := purpose_iff a m l
  by_cases paid : Received b c f.acts b.units
  · cases r <;> simp [effect,Allowed,(h.mpr paid),paid]
  have pos : stake f c b u ≠ 0 := fun eq => paid (h.mp eq)
  cases z : closing f c with
  | none => cases r <;> simp [effect,Allowed,pos,paid,z]
  | some e =>
    by_cases ok : u.noSpecial = .yes
    · cases r <;> simp [effect,Allowed,pos,paid,z,ok,amount_iff a m l z]
    cases r <;> simp [effect,Allowed,pos,paid,z,ok]



def Correct (f : Sheet) (c s : Moment) (b : Bond) (u : File) (r : Answer) :=
  Facts f c s ∧ b ∈ f.debts ∧ Linked f c b u ∧ Accounted f c b r.account ∧
    r.stakeBeforeLiquidation = min u.surety.cap r.account.gap ∧
    Allowed f c s b u r.account.gap r.effect

theorem review_iff (f c s b u r) : review f c s b u = some r ↔ Correct f c s b u r := by
  cases r with
  | mk v n j =>
    simp only [review,Option.bind_eq_bind,Option.bind_eq_some,inspect_iff,Correct]
    constructor
    · rintro ⟨r,⟨a,m,k⟩,p⟩
      have eq := (row_eq a m _).mpr k
      split at p
      · next t =>
        cases p
        have l := (backed_iff a m u).mp t
        exact ⟨a,m,l,k,by rw [stake_eq,eq],by rw [← eq]; exact (effect_iff a m l _).mp rfl⟩
      cases p
    rintro ⟨a,m,l,k,g,p⟩
    have eq := (row_eq a m _).mpr k
    refine ⟨v,⟨a,m,k⟩,?_⟩
    rw [← eq] at p g ⊢
    rw [if_pos ((backed_iff a m u).mpr l),stake_eq,g,(effect_iff a m l j).mpr p]

theorem available (f c s b u) : (∃ r, review f c s b u = some r) ↔
    Facts f c s ∧ b ∈ f.debts ∧ Linked f c b u := by
  constructor
  · rintro ⟨r,h⟩
    obtain ⟨a,m,l,_⟩ := (review_iff ..).mp h
    exact ⟨a,m,l⟩
  rintro ⟨a,m,l⟩
  have x := (inspect_iff ..).mpr ⟨a,m,(row_eq a m _).mp rfl⟩
  simp [review,x,(backed_iff a m _).mpr l]



theorem survives_iff (a : Facts f c s) (m : b ∈ f.debts) (l : Linked f c b u) :
    (∃ n, effect f c s b u = .liquidation n ∧ 0 < n) ↔
    u.noSpecial = .yes ∧ ∃ e, closing f c = some e ∧
      ∃ j, Protected b u e (row f c b).gap j := by
  constructor
  · rintro ⟨n,h,p⟩
    unfold effect at h
    split at h
    · cases h
    cases z : closing f c with
    | none => simp [z] at h
    | some y =>
      simp [z] at h
      split at h
      · next k =>
        cases h
        obtain ⟨j,g⟩ := (Reach.actualClaim ..).mp p
        exact ⟨k,y,rfl,j,(unit_iff a m l z j).mp g⟩
      cases h
  rintro ⟨k,y,z,j,g⟩
  have p := (Reach.actualClaim ..).mpr ⟨j,(unit_iff a m l z j).mpr g⟩
  have openGap : stake f c b u ≠ 0 := by
    rw [stake_eq]
    have pos := l.2.2.2.2.2.2.2.1
    unfold Protected at g
    omega
  exact ⟨_,by simp [effect,openGap,z,k],p⟩



theorem oldReport (a : Facts f c s) (m : b ∈ f.debts) (l : Linked f c b u)
    (z : closing f c = some e) (ord : u.noSpecial = .yes) :
    let w := cover f c b u e
    let n := covered {} w u.suits c s
    Dossier.report {} w u.suits c s u.noSpecial =
      ⟨.ended,some (row f c b).gap,some n⟩ ∧
    (if (row f c b).satisfied then n = 0 ∧ effect f c s b u = .paid
     else effect f c s b u = .liquidation n) := by
  dsimp only
  have off : writeOff (cover f c b u e).book .debtor c s .yes = some (row f c b).gap :=
    writtenOff a m z
  have basis := ((Dossier.amount {} (cover f c b u e) u.suits c s .yes _).mp off).1
  constructor
  · change Dossier.why (cover f c b u e).book c s .yes = .ended at basis
    simp [Dossier.report,ord,off,basis,linkAtClose a m l z]
  split
  · next h =>
    have paid := (satisfaction_iff a m).mp h
    have full : (atClose (cover f c b u e).book).credited =
        (cover f c b u e).book.obligation.units := by
      change (atClose (book f c b e)).credited = b.units
      rw [(project a m z).2.2.2]
      simp [balance,settle,(received_iff ..).mpr paid]
    exact ⟨Reach.paidOut _ _ _ _ _ full,(effect_iff a m l _).mpr paid⟩
  next h =>
    have pos : stake f c b u ≠ 0 := fun k => h ((satisfaction_iff a m).mpr ((purpose_iff a m l).mp k))
    simp [effect,pos,z,ord]



theorem wholeSuit (a : Facts f c s) (m : b ∈ f.debts) (l : Linked f c b u)
    (z : closing f c = some e) (ord : u.noSpecial = .yes)
    (d : Personal.End.Demand) (one : u.suits = [d])
    (address : Personal.End.addressed u.surety d = true)
    (route : d.route ≠ .informalDemand) (first : d.lo = 0)
    (all : min b.units u.surety.cap ≤ d.hi) :
    effect f c s b u =
      if (row f c b).satisfied then .paid
      else .liquidation (if d.sent.earlier e.when then stake f c b u else 0) := by
  have report := (oldReport a m l z ord).2
  split
  · next h => rw [if_pos h] at report; exact report.2
  next h =>
    rw [if_neg h] at report
    rw [report,one]
    have off : writeOff (cover f c b u e).book .debtor c s .yes = some (row f c b).gap :=
      writtenOff a m z
    have use : usable {} (cover f c b u e) d c s = d.sent.earlier e.when := by
      rw [usable,linkAtClose a m l z,off]
      change (true && (some (row f c b).gap).isSome && Personal.End.addressed u.surety d &&
        Personal.End.timely {} e.when d) = _
      simp [address,Personal.End.timely,route]
    cases htime : d.sent.earlier e.when with
    | false => simp [oneDemand,use,htime]
    | true =>
      have ok := use.trans htime
      rw [whole _ _ _ _ _ ok first all,if_pos rfl,stake_eq]
      change Effect.liquidation (min u.surety.cap (atClose (book f c b e)).openAmount) = _
      rw [(project a m z).2.2.2]
      rfl



theorem staysPaid {t r : Moment} (a : Facts f c s) (m : b ∈ f.debts)
    (l : Linked f c b u) (paid : effect f c s b u = .paid)
    (later : c.through t = true) (k : Facts f t r) (p : Linked f t b u) :
    effect f t r b u = .paid := by
  have got : Received b c f.acts b.units := (effect_iff a m l _).mp paid
  have lower := cut_monotone b f.acts c t later
  rw [(received_iff ..).mpr got] at lower
  exact (effect_iff k m p _).mpr ((received_iff ..).mp (Nat.le_antisymm (k.bound m) lower))



theorem payment_iff (f c s b u) :
    review f c s b u = some ⟨⟨b.units,0,none⟩,0,.paid⟩ ↔
    Facts f c s ∧ b ∈ f.debts ∧ Linked f c b u ∧ Received b c f.acts b.units := by
  rw [review_iff]
  simp [Correct,Accounted,Allowed]




theorem allSettled_iff (a : Facts f c s) (o : closing f c = none) :
    (∀ b ∈ f.debts, (row f c b).duty = none) ↔
    ∀ b ∈ f.debts, Received b c f.acts b.units := by
  have each (d : Bond) (m : d ∈ f.debts) :
      (row f c d).duty = none ↔ Received d c f.acts d.units := by
    rw [← satisfaction_iff a m]
    simp [Row.satisfied,row,o]
  exact ⟨fun h d m => (each d m).mp (h d m),fun h d m => (each d m).mpr (h d m)⟩



theorem noDoubleRecovery {n : Nat} {r : Answer}
    (h : review f c s b u = some r) (out : r.effect = .liquidation n) :
    n ≤ r.stakeBeforeLiquidation ∧ r.account.paid + n ≤ b.units := by
  obtain ⟨_,_,_,⟨_,total,_⟩,stakeSize,why⟩ := (review_iff ..).mp h
  rw [out,Allowed] at why
  obtain ⟨_,y,_,_,t⟩ := why
  have bound (i k : Nat) (p : Tally (Protected b u y r.account.gap) i k) :
      k ≤ min i (min b.units u.surety.cap) -
        (min b.units u.surety.cap - r.account.gap) := by
    induction p with
    | empty => exact Nat.zero_le _
    | skip _ _ ih => omega
    | take _ inc ih =>
      unfold Protected at inc
      omega
  have amount := bound _ _ t
  omega

end Dogma.Windup.Duty
