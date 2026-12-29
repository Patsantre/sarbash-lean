import Dogma.AfterPetitionLedger
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000




namespace Dogma.Joined.Payments.AfterPetition
open Windup.Security

inductive Numbering where
  | initial (lo : Nat)
  | filed (lo : Nat)
  | closing
  deriving Repr, DecidableEq

def lower (f : Events) (z : Journal) : Numbering → Nat
  | .initial l => l
  | .filed l => f.security.limit - z.atFiling.secured + l
  | .closing => f.security.limit - z.final.secured

def lost (f : Events) (z : Journal) := f.security.limit - z.final.secured


def Survives (f : Events) (z : Journal) (r : Numbering) (j : Nat) :=
  f.InTime ∧ j < f.security.limit ∧ z.charges f j = 0 ∧
  lower f z r ≤ j ∧ j < lower f z r + f.court.amount

def Sizes (f : Events) (z : Journal) (r : Numbering) (n w : Nat) :=
  (∃ test : Nat → Bool, (∀ j, test j = true ↔ Survives f z r j) ∧
    Personal.End.count test f.security.limit = n) ∧
  (((∃ j, Survives f z r j) ∧ w = z.final.secured) ∨
    ((¬ ∃ j, Survives f z r j) ∧ w = 0))


def narrow (f : Events) (p : Plan) (z : Journal) (r : Numbering) :=
  let a := lower f z r
  if f.presented p then min f.security.limit (a + f.court.amount) - max a (lost f z) else 0

def wide (f : Events) (p : Plan) (z : Journal) (r : Numbering) :=
  if 0 < narrow f p z r then z.final.secured else 0

def testUnit (f : Events) (p : Plan) (z : Journal) (r : Numbering) (j : Nat) :=
  let a := lower f z r
  f.presented p && decide (max a (lost f z) ≤ j ∧ j < min f.security.limit (a + f.court.amount))

variable {b : File} {p : Plan} {z : Journal}

theorem Recorded.units (h : Recorded b p z) (r j) :
    testUnit b.original p z r j = true ↔ Survives b.original z r j := by
  simp only [testUnit,Survives,h.chargedOnce j,Bool.and_eq_true,decide_eq_true_eq,
    Events.timely,lost]
  constructor
  · rintro ⟨u,v,w⟩
    exact ⟨u,by omega,by split <;> omega,by omega,by omega⟩
  · rintro ⟨u,v,w,y,t⟩
    split at w
    · contradiction
    · exact ⟨u,Nat.max_le.mpr ⟨y,by omega⟩,Nat.lt_min.mpr ⟨v,t⟩⟩

theorem number (f p z r) :
    Personal.End.count (testUnit f p z r) f.security.limit = narrow f p z r := by
  cases e : f.presented p with
  | false =>
    have m : testUnit f p z r = fun j => decide (0 ≤ j ∧ j < 0) := by
      funext j; simp [testUnit,e]
    rw [m,countSegment]; simp [narrow,e]
  | true =>
    unfold testUnit
    simp only [e,Bool.true_and,narrow,ite_true,countSegment]
    omega

theorem Recorded.positive (h : Recorded b p z) (r) :
    0 < narrow b.original p z r ↔ ∃ j, Survives b.original z r j := by
  rw [←number,Reach.positive]
  exact ⟨fun ⟨j,_,k⟩ => ⟨j,(h.units r j).mp k⟩,
    fun ⟨j,k⟩ => ⟨j,k.2.1,(h.units r j).mpr k⟩⟩

theorem Recorded.sizes (h : Recorded b p z) (r n w) :
    (narrow b.original p z r = n ∧ wide b.original p z r = w) ↔ Sizes b.original z r n w := by
  have u := h.positive r
  constructor
  · rintro ⟨rfl,rfl⟩
    refine ⟨⟨_,h.units r,number ..⟩,?_⟩
    unfold wide
    split
    · next a => exact .inl ⟨u.mp a,rfl⟩
    · next a => exact .inr ⟨mt u.mpr a,rfl⟩
  · rintro ⟨⟨test,t,m⟩,v⟩
    have e : test = testUnit b.original p z r :=
      funext fun j => Bool.eq_iff_iff.mpr ((t j).trans (h.units r j).symm)
    rw [e,number] at m
    refine ⟨m,?_⟩
    rcases v with ⟨k,rfl⟩|⟨k,rfl⟩
    · exact if_pos (u.mpr k)
    · exact if_neg (mt u.mp k)

theorem Recorded.limits (h : Recorded b p z) (r) :
    let f := b.original
    let n := narrow f p z r
    let w := wide f p z r
    n ≤ f.court.amount ∧ n ≤ w ∧ w ≤ z.final.secured ∧
    z.final.secured ≤ z.final.openDebt ∧
    z.paid + z.snapshot.setoff.used + w ≤ f.principal.amount ∧
    (¬ f.InTime → n = 0 ∧ w = 0) ∧ (z.final.openDebt = 0 → n = 0 ∧ w = 0) := by
  intro f n w
  have k : z.final.secured ≤ z.final.openDebt := h.tailFacts.2.2.2.2
  have s : z.paid + z.snapshot.setoff.used + z.final.openDebt = f.principal.amount := h.books.2.1
  have a : n ≤ f.court.amount ∧ n ≤ z.final.secured := by
    dsimp only [n,narrow,lost]
    split <;> omega
  have d : n ≤ w ∧ w ≤ z.final.secured := by
    change n ≤ (if 0 < n then z.final.secured else 0) ∧ (if 0 < n then z.final.secured else 0) ≤ _
    split <;> omega
  refine ⟨a.1,d.1,d.2,k,by omega,?_,by omega⟩
  intro x
  have e := mt (f.timely p).mp x
  simp [w,wide,n,narrow,e]



theorem Recorded.formulas (h : Recorded b p z) (t : b.original.InTime) :
    let f := b.original
    let q := f.court.amount
    let a := z.atFiling.secured
    let c := z.final.secured
    narrow f p z (.initial 0) = min f.security.limit q - (f.security.limit-c) ∧
    narrow f p z (.filed 0) = min a q - (a-c) ∧
    narrow f p z .closing = min c q := by
  have k := h.cover.2.2.1
  have l := h.cover.2.2.2.1
  simp only [narrow,lower,lost,(b.original.timely p).mpr t,ite_true]
  omega

theorem Recorded.compare (h : Recorded b p z) :
    let f := b.original
    let a := z.atFiling.secured
    let c := z.final.secured
    let q := f.court.amount
    narrow f p z (.initial 0) ≤ narrow f p z (.filed 0) ∧
    narrow f p z (.filed 0) ≤ narrow f p z .closing ∧
    wide f p z (.initial 0) ≤ wide f p z (.filed 0) ∧
    wide f p z (.filed 0) ≤ wide f p z .closing ∧
    (narrow f p z (.filed 0) < narrow f p z .closing ↔
      f.InTime ∧ 0 < c ∧ c < a ∧ q < a) ∧
    (0 < narrow f p z (.filed 0) ↔ f.InTime ∧ 0 < c ∧ a-c < q) := by
  dsimp only
  have k := h.cover.2.2.1
  have l := h.cover.2.2.2.1
  have pos : 0 < b.original.court.amount := h.1.1.2.1.2.2.2.2.2.2.2.1
  by_cases t : b.original.InTime
  · obtain ⟨i,j,d⟩ := h.formulas t
    have v : narrow b.original p z (.initial 0) ≤ narrow b.original p z (.filed 0) ∧
        narrow b.original p z (.filed 0) ≤ narrow b.original p z .closing := by
      rw [i,j,d]; omega
    have up (r s) (u : narrow b.original p z r ≤ narrow b.original p z s) :
        wide b.original p z r ≤ wide b.original p z s := by
      unfold wide
      split <;> split <;> omega
    refine ⟨v.1,v.2,up _ _ v.1,up _ _ v.2,?_,?_⟩
    · simp only [j,d,t,true_and]; omega
    · simp only [j,t,true_and]; omega
  · simp [t,wide,narrow,mt (b.original.timely p).mp t]

theorem rebase (f p z l) :
    let fixed := Numbering.initial (f.security.limit - z.atFiling.secured + l)
    narrow f p z (.filed l) = narrow f p z fixed ∧
    wide f p z (.filed l) = wide f p z fixed ∧
    ∀ j, Survives f z (.filed l) j ↔ Survives f z fixed j :=
  ⟨rfl,rfl,fun _ => Iff.rfl⟩




def translated (f : Events) (z : Journal) (r : Numbering) : Personal.End.Demand :=
  let a := lower f z r
  {f.answerTo with lo := a - lost f z, hi := a + f.court.amount - lost f z}

theorem Recorded.usable (h : Recorded b p z) (r) :
    let f := b.original
    Windup.Security.usable {} (protection f z.final) (translated f z r) f.closing.when f.observed =
      f.presented p := by
  obtain ⟨k,v⟩ := liquidate _ h.1.1 z.final
  rw [h.1.1.2.2.2.2.1] at k
  simp only [Windup.Security.usable,v,show (protection b.original z.final).book =
    debtBook b.original z.final from rfl,k,Option.isSome_some,Bool.true_and]
  rfl

theorem Recorded.atExit (h : Recorded b p z) :
    face (protection b.original z.final) = z.final.secured ∧
    absorbed (protection b.original z.final) = 0 ∧
    lost b.original z + z.final.secured = b.original.security.limit := by
  have a := h.cover.2.2.1
  have d := h.cover.2.2.2.1
  exact ⟨Nat.min_eq_right h.tailFacts.2.2.2.2,neverCharged _ (Nat.min_zero _),
    Nat.sub_add_cancel (Nat.le_trans a d)⟩

theorem Recorded.byUnit (h : Recorded b p z) (r j) :
    let f := b.original
    protectedUnit {} (protection f z.final) [translated f z r] f.closing.when f.observed j = true ↔
      Survives f z r (lost f z + j) := by
  dsimp only
  rw [selected,h.usable r,h.atExit.1,h.atExit.2.1,← h.units]
  simp only [translated,testUnit,Bool.and_eq_true,decide_eq_true_eq]
  have q := h.atExit.2.2
  apply and_congr_right
  intro _
  omega

theorem Recorded.closed (h : Recorded b p z) (r) :
    let f := b.original
    let v := protection f z.final
    let d := translated f z r
    Windup.writeOff v.book .debtor f.closing.when f.observed f.noSuccessor =
      some z.final.openDebt ∧
    Windup.writeOff (assetBook f p z.snapshot.ended) .creditor f.closing.when f.observed
      f.other.retained = some z.snapshot.ended ∧
    Reach.pair {} v [d] f.closing.when f.observed f.noSuccessor =
      some (narrow f p z r,wide f p z r) ∧
    covered {} v [d,d] f.closing.when f.observed = narrow f p z r := by
  dsimp only
  obtain ⟨k,v⟩ := liquidate _ h.1.1 z.final
  have m : covered {} (protection b.original z.final) [translated b.original z r]
      b.original.closing.when b.original.observed = narrow b.original p z r := by
    rw [oneDemand,h.usable r,h.atExit.1,h.atExit.2.1]
    have q := h.atExit.2.2
    dsimp only [translated,narrow]
    split <;> omega
  refine ⟨k,otherSide _ h.1.1 p _,(Reach.results ..).mpr ⟨⟨_,k⟩,v,m,?_⟩,
    (preserves {} _ [translated b.original z r] _ _).trans m⟩
  rw [← (size _).2.1,h.atExit.1,h.atExit.2.1,Nat.sub_zero]
  rfl




theorem rawUnits (f : Events) (p : Plan) (z : Journal) (r : Numbering) (v : Coverage)
    (d : Personal.End.Demand)
    (ok : usable {} v d f.closing.when f.observed = f.presented p)
    (s : face v = f.security.limit) (a : absorbed v = lost f z)
    (l : d.lo = lower f z r) (u : d.hi = d.lo + f.court.amount) :
    (∀ j, protectedUnit {} v [d] f.closing.when f.observed j = true ↔
      testUnit f p z r j = true) ∧
    covered {} v [d] f.closing.when f.observed = narrow f p z r := by
  constructor
  · intro j
    rw [selected,ok,a,s,u,l,Nat.max_comm]
    simp [testUnit,and_assoc]
  · rw [oneDemand,ok,a,s,u,l,Nat.max_comm]; rfl

end Dogma.Joined.Payments.AfterPetition
