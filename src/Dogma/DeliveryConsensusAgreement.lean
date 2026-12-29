import Dogma.DeliveryConsensus
set_option autoImplicit false

namespace Dogma.DeliveryConsensus
open Redress Redress.Release Redress.Release.Later Redress.Release.Later.Extra
open Redress.Release.Later.Extra.Quantity
open Redress.Release.Later.Extra.Quantity.Separate (Version)
open AmountQuality (Input money ByReceipt)
open CommonReading



def ExampleApplies (x : Input) (w : Accepted.View) :=
  w = .qualitySurvives ∧ x.f.faulty = true ∧
    BothPaid x.s x.f (x.u.clause.qualityAt.time x.f x.t)

def Retained (x : Input) (w : Accepted.View) (r : Bool) :=
  (r = false ∧ w ≠ .quotation) ∨ ExampleApplies x w



theorem balance_iff {x w v a} (h : Law x w v a) :
    (a.current.tender.paymentReleases = true ↔ Instead x v.pact) ∧
    (a.current.units = some 0 ↔ ByReceipt x w v ∨ Instead x v.pact) ∧
    (a.current.units = some x.f.order.claim.units ↔
      Retained x w v.receipt ∧ ¬Instead x v.pact) ∧
    (a.current.units = none ↔ ¬ByReceipt x w v ∧ ¬Retained x w v.receipt ∧
      ¬Instead x v.pact) ∧
    (∀ n, a.current.units = some n → n = 0 ∨ n = x.f.order.claim.units) := by
  obtain ⟨⟨_,_,_,_,e,r,i⟩,_,u⟩ := h.2.2.2.2.2
  have pos := Nat.ne_of_gt h.1.1.1.1
  have paid := i.trans (payment_iff h.1.1)
  have keep : a.current.tender.act.original = .remains ↔ Retained x w v.receipt := r
  have byAct : a.current.tender.act.original = .ended ↔ ByReceipt x w v := e
  have z : outstanding x.f (terms x v.pact) a.current.tender = 0 := by
    simp [outstanding,Nat.sub_eq_zero_of_le (supplied h.1.1.1)]
  refine ⟨paid,?_⟩
  rw [u,← keep,← byAct,← paid]
  cases p : a.current.tender.paymentReleases <;> cases c : a.current.tender.act.original <;>
    simp [openUnits,JointAnswer.Pair.obligation,p,c,z,pos,pos.symm] <;>
    first | exact fun _ k => Or.inl k.symm | exact fun _ k => Or.inr k.symm

theorem noMix {x w v a n} (h : (v,a) ∈ run x w) (pos : 0 < n)
    (due : a.current.units = some n) :
    a.current.tender.paymentReleases = false ∧ ¬ByReceipt x w v ∧ ¬Instead x v.pact := by
  obtain ⟨p,k,_⟩ := balance_iff ((run_iff ..).mp h)
  have off := not_or.mp (mt k.mpr (by rw [due]; simp [Nat.ne_of_gt pos]))
  exact ⟨Bool.eq_false_iff.mpr (mt p.mp off.2),off⟩

def Live (x : Input) := Domain x ∧ pact x ≠ .conflict ∧ shared x ≠ .conflict
def MoneyLive (x : Input) := Domain x ∧ pact x ≠ .conflict ∧
  receipt x ≠ .conflict ∧ x.u.onAccount ≠ .conflict

private theorem consistent {e : Evidence} {b} (h : e.allows b = true) : e ≠ .conflict := by
  rintro rfl
  contradiction

theorem raw_iff (x b r a) :
    (∃ e, Possible x ⟨b,e,r,a⟩) ↔
    Domain x ∧ (pact x).allows b = true ∧ (receipt x).allows r = true ∧
      x.u.onAccount.allows a = true := by
  constructor
  · rintro ⟨_,d,h,_,k,g⟩
    exact ⟨d,h,k,g⟩
  · rintro ⟨d,h,k,g⟩
    by_cases c : Covers x b
    · exact ⟨true,d,h,iff_of_true rfl c,k,g⟩
    · exact ⟨false,d,h,iff_of_false Bool.false_ne_true c,k,g⟩

theorem realized_iff (x w b r) :
    (∃ e a, Law x w ⟨b,e,r,r⟩ a) ↔
    Domain x ∧ (pact x).allows b = true ∧ (shared x).allows r = true := by
  rw [shared,Evidence.meet_iff,← raw_iff]
  simp only [← run_iff,generated,Same,and_true]
  exact exists_congr fun e =>
    ⟨fun ⟨_,p,_⟩ => p,fun p => ⟨_,p,rfl⟩⟩

theorem sameShared {x v} (h : Same x v) : (shared x).allows v.receipt = true := by
  apply (Evidence.meet_iff ..).mpr
  exact ⟨h.1.2.2.2.1,by rw [h.2]; exact h.1.2.2.2.2⟩

theorem live_iff (x w) : (∃ v a, Law x w v a) ↔ Live x := by
  constructor
  · rintro ⟨_,_,s,_⟩
    exact ⟨s.1.1,consistent s.1.2.1,consistent (sameShared s)⟩
  · rintro ⟨d,p,q⟩
    obtain ⟨b,h⟩ := PlaceRelease.possible _ p
    obtain ⟨r,k⟩ := PlaceRelease.possible _ q
    obtain ⟨e,a,g⟩ := (realized_iff x w b r).mpr ⟨d,h,k⟩
    exact ⟨_,_,g⟩

theorem moneyLive_iff (x) : (∃ v, Possible x v) ↔ MoneyLive x := by
  constructor
  · rintro ⟨_,d,h,_,k,g⟩
    exact ⟨d,consistent h,consistent k,consistent g⟩
  · rintro ⟨d,p,q,z⟩
    obtain ⟨b,h⟩ := PlaceRelease.possible _ p
    obtain ⟨r,k⟩ := PlaceRelease.possible _ q
    obtain ⟨a,g⟩ := PlaceRelease.possible _ z
    obtain ⟨e,m⟩ := (raw_iff x b r a).mpr ⟨d,h,k,g⟩
    exact ⟨_,m⟩

private theorem empty_iff {α : Type} (xs : List α) : xs = [] ↔ ¬∃ v, v ∈ xs := by
  cases xs with
  | nil => simp
  | cons a xs => exact iff_of_false (by simp) (fun h => h ⟨a,.head _⟩)

theorem cash_empty (x) : cash x = .empty ↔ ¬MoneyLive x := by
  simp only [cash,CommonReading.empty,empty_iff,views_iff,moneyLive_iff]

private theorem somePair {α β : Type} (p : α × β → Prop) :
    (∃ z, p z) ↔ ∃ v a, p (v,a) :=
  ⟨fun ⟨z,h⟩ => ⟨z.1,z.2,h⟩,fun ⟨v,a,h⟩ => ⟨(v,a),h⟩⟩

private theorem everyPair {α β : Type} (p : α × β → Prop) :
    (∀ z, p z) ↔ ∀ v a, p (v,a) :=
  ⟨fun h v a => h (v,a),fun h z => h z.1 z.2⟩

theorem remaining_empty (x w) : remaining x w = .empty ↔ ¬Live x := by
  simp only [remaining,CommonReading.empty,empty_iff,somePair,run_iff,live_iff]

theorem remaining_iff (x w n) : remaining x w = .one n ↔
    Live x ∧ ∀ v a, Law x w v a → a.current.units = some n := by
  simp only [remaining,one,somePair,everyPair,run_iff,live_iff]

theorem missing_iff (x w) : remaining x w = .missing ↔
    ∃ v a, Law x w v a ∧ a.current.units = none := by
  simp only [remaining,missing,Complete,everyPair,run_iff]
  constructor
  · intro k
    exact Classical.byContradiction fun h => k fun v a m g => h ⟨v,a,m,g⟩
  · rintro ⟨v,a,m,g⟩ k
    exact k v a m g

theorem differs_iff (x w) : remaining x w = .differs ↔
    (∀ v a, Law x w v a → a.current.units ≠ none) ∧
    ∃ v a, Law x w v a ∧ ∃ z c, Law x w z c ∧ a.current.units ≠ c.current.units := by
  simp only [remaining,differs,Complete,somePair,everyPair,run_iff]



def MayReplace (x : Input) := (pact x).allows true = true ∧ Instead x true
def MustReplace (x : Input) := pact x = .yes ∧ Instead x true

theorem full_iff (x w) : remaining x w = .one x.f.order.claim.units ↔
    Live x ∧ ¬MayReplace x ∧
      (((shared x).allows true = false ∧ w ≠ .quotation) ∨ ExampleApplies x w) := by
  rw [remaining_iff]
  apply and_congr_right
  intro live
  obtain ⟨b,hb⟩ := PlaceRelease.possible _ live.2.1
  obtain ⟨r,hr⟩ := PlaceRelease.possible _ live.2.2
  constructor
  · intro all
    have keep (p q : Bool) (hp : (pact x).allows p = true) (hq : (shared x).allows q = true) :
        Retained x w q ∧ ¬Instead x p := by
      obtain ⟨e,a,h⟩ := (realized_iff x w p q).mpr ⟨live.1,hp,hq⟩
      exact (balance_iff h).2.2.1.mp (all _ a h)
    refine ⟨fun g => (keep true r g.1 hr).2 g.2,?_⟩
    by_cases ex : ExampleApplies x w
    · exact Or.inr ex
    have no := ((keep b r hb hr).1.resolve_right ex).2
    exact Or.inl ⟨Bool.eq_false_iff.mpr fun yes =>
      (Ne.symm Bool.false_ne_true) (((keep b true hb yes).1.resolve_right ex).1),no⟩
  · rintro ⟨avoid,rule⟩ v a h
    apply (balance_iff h).2.2.1.mpr
    constructor
    · rcases rule with ⟨no,k⟩|ex
      · have r' := sameShared h.1
        exact Or.inl ⟨Bool.eq_false_iff.mpr (fun g => by rw [g,no] at r'; contradiction),k⟩
      · exact Or.inr ex
    · intro i
      have j := h.1.1.2.1
      have b' := i.1.1
      rw [b'] at j i
      exact avoid ⟨j,i⟩

theorem zero_iff (x w) : remaining x w = .one 0 ↔
    Live x ∧ (MustReplace x ∨
      shared x = .yes ∧ (w = .acceptance ∨ w = .qualitySurvives ∧ x.f.faulty = false)) := by
  rw [remaining_iff]
  apply and_congr_right
  intro live
  have forced (e : Evidence) (ok : e ≠ .conflict) (off : ¬e.allows false = true) : e = .yes := by
    cases e <;> first | rfl | contradiction | exact (off rfl).elim
  constructor
  · intro all
    have either (b r : Bool) (p : (pact x).allows b = true) (k : (shared x).allows r = true) :
        (r = true ∧ (w = .acceptance ∨ w = .qualitySurvives ∧ x.f.faulty = false)) ∨
          Instead x b := by
      obtain ⟨e,a,h⟩ := (realized_iff x w b r).mpr ⟨live.1,p,k⟩
      exact (balance_iff h).2.1.mp (all _ a h)
    by_cases pay : ∀ b, (pact x).allows b = true → Instead x b
    · have eq := forced _ live.2.1 fun g => Bool.false_ne_true (pay false g).1.1
      exact .inl ⟨eq,pay true (by rw [eq]; rfl)⟩
    right
    apply Classical.byContradiction
    intro h
    apply pay
    intro b p
    by_cases off : (shared x).allows false = true
    · exact (either b false p off).resolve_left fun g => Bool.false_ne_true g.1
    have eq := forced _ live.2.2 off
    exact (either b true p (by rw [eq]; rfl)).resolve_left fun g => h ⟨eq,g.2⟩
  · intro ok v a h
    apply (balance_iff h).2.1.mpr
    rcases ok with ⟨yes,i⟩|⟨yes,k⟩
    · have hp := h.1.1.2.1
      rw [yes] at hp
      have fixed : v.pact = true := hp
      exact .inr (fixed.symm ▸ i)
    · have hr := sameShared h.1
      rw [yes] at hr
      exact .inl ⟨hr,k⟩




theorem unknown_iff (x w) (r : receipt x = .unknown) (a : x.u.onAccount = .unknown) :
    remaining x w = .one x.f.order.claim.units ↔
    Domain x ∧ pact x ≠ .conflict ∧ ¬MayReplace x ∧ ExampleApplies x w := by
  simp [full_iff,Live,shared,r,a,Evidence.meet,Evidence.allows,and_assoc]

theorem one_iff (x w) (u : x.f.order.claim.units = 1)
    (r : receipt x = .unknown) (a : x.u.onAccount = .unknown) :
    remaining x w = .one 1 ↔
    Domain x ∧ pact x ≠ .conflict ∧ ¬MayReplace x ∧ w = .qualitySurvives ∧
    x.f.faulty = true ∧ BothPaid x.s x.f (x.u.clause.qualityAt.time x.f x.t) := by
  rw [← u,unknown_iff x w r a]
  rfl



theorem moneyPreserved {x} (live : Live x) (w : Accepted.View) (m : Bool × Bool) :
    (∃ v, Possible x v ∧ Amounts x v m) ↔
      ∃ v a, (v,a) ∈ run x w ∧ money a = m := by
  constructor
  · rintro ⟨v,h,k⟩
    obtain ⟨r,g⟩ := PlaceRelease.possible _ live.2.2
    obtain ⟨e,a,m'⟩ := (realized_iff x w v.pact r).mpr ⟨h.1,h.2.1,g⟩
    exact ⟨_,_,(joint_iff ..).mpr ⟨m',k⟩⟩
  · rintro ⟨v,a,g⟩
    obtain ⟨h,k⟩ := (joint_iff ..).mp g
    exact ⟨v,h.1.1,k⟩

theorem paid_iff (x) : cash x = .one (true,false) ↔
    MoneyLive x ∧ BothPaid x.s x.f x.t ∧ ¬MayReplace x := by
  rw [cash_iff,moneyLive_iff]
  apply and_congr_right
  intro h
  obtain ⟨v,p⟩ := (moneyLive_iff _).mpr h
  constructor
  · intro all
    refine ⟨(all v p).1.mp rfl,?_⟩
    rintro ⟨y,i⟩
    obtain ⟨e,g⟩ := (raw_iff x true v.receipt v.account).mpr ⟨h.1,y,p.2.2.2⟩
    exact Bool.false_ne_true ((all _ g).2.mpr i)
  · rintro ⟨g,no⟩ z k
    refine ⟨iff_of_true rfl g,iff_of_false Bool.false_ne_true ?_⟩
    intro i
    have hb := k.2.1
    have hx := i.1.1
    rw [hx] at i hb
    exact no ⟨hb,i⟩



theorem pairs {x} (d : Domain x) (normal : pact x = .no)
    (r : receipt x = .unknown) (a : x.u.onAccount = .unknown) :
    views x = [⟨false,false,false,false⟩,⟨false,false,false,true⟩,
               ⟨false,false,true,false⟩,⟨false,false,true,true⟩] ∧
    aligned x = [AmountQuality.version false,AmountQuality.version true] := by
  unfold aligned views
  rw [if_pos ((check_iff ..).mpr d),normal,r,a]
  exact ⟨rfl,rfl⟩



theorem pair_iff (x w n) (normal : pact x = .no)
    (r : receipt x = .unknown) (a : x.u.onAccount = .unknown) :
    remaining x w = .one n ↔ Domain x ∧
      (record x w (AmountQuality.version false)).current.units = some n ∧
      (record x w (AmountQuality.version true)).current.units = some n := by
  by_cases d : Domain x
  · rw [remaining,run,(pairs d normal r a).2,one]
    simp [d]
    exact fun _ _ => ⟨_,Or.inl rfl⟩
  · have k := (remaining_empty x w).mpr (fun g => d g.1)
    simp [d,k]

end Dogma.DeliveryConsensus
