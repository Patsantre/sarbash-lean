import Dogma.ExchangeClosing
import Dogma.DepositOverlap
set_option autoImplicit false
namespace Dogma.Deposit.Price



structure Route where
  original : Offer
  office : Office
  ends : Option Moment
  deriving DecidableEq, Repr

def file (r : Route) (d : Contribution) : File :=
  let a := r.original
  let u := d.receipt.time
  let v : Visit := ⟨a.atPlace,u,a.site,[],[]⟩
  let late := excused a && a.payment.time.earlier u && r.ends.all (u.earlier ·)
  ⟨{visit:=v,ready:=a.canPay,overdue:=late,prevents:=[.delay]},none,r.office,none⟩

def known (r : Route) (t : Moment) :=
  proper r.original && r.original.payment.time.through t &&
  r.original.atPlace.claim.debtor != r.original.atPlace.claim.creditor &&
  (r.original.accepted != r.original.sellerPrevents)

def seen (p : Option Contribution) (t : Moment) :=
  p.filter fun d => d.accepted && d.receipt.time.through t

inductive State where
  | paid | outstanding | lodged (phase : Phase)
  deriving Repr, DecidableEq



def dateRecorded (r : Route) (xs : Tape) (t : Moment) :=
  (part xs t).all fun e => decide (e.what.move = Move.clear → r.ends.all (· == e.time)=true)

theorem dateRecorded_iff (r xs t) :
    dateRecorded r xs t=true ↔
      ∀ e ∈ part xs t, e.what.move=.clear → ∀ v, r.ends=some v → v=e.time := by
  cases h : r.ends <;> simp [dateRecorded,h,List.all_eq_true]
  constructor
  · intro ok e m cl
    exact (ok e m).resolve_left (fun n => n cl)
  · intro ok e m
    by_cases cl : e.what.move=.clear
    · exact .inr (ok e m cl)
    · exact .inl cl

def sameEnd (r : Route) (xs : Tape) (t : Moment) :=
  let ys := part xs t
  dateRecorded r xs t && ys.all fun e => ys.all fun b =>
    if e.what.move=.clear ∧ b.what.move=.clear then decide (e=b) else true

theorem sameEnd_iff (r xs t) :
    sameEnd r xs t=true ↔
      (∀ e ∈ part xs t, e.what.move=.clear → ∀ v, r.ends=some v → v=e.time) ∧
      ∀ e ∈ part xs t, ∀ b ∈ part xs t, e.what.move=.clear → b.what.move=.clear → e=b := by
  simp only [sameEnd,Bool.and_eq_true,dateRecorded_iff,List.all_eq_true]
  apply and_congr_right
  intro _
  constructor
  · intro h e m b n c d
    simpa [c,d] using h e m b n
  · intro h e m b n
    split
    · next y => exact decide_eq_true (h e m b n y.1 y.2)
    · rfl

def hear (r : Route) (p : Option Contribution) (xs : Tape) (t : Moment) : Option State :=
  if known r t then
    match seen p t with
    | none => if (part xs t).isEmpty then
        some (if r.original.accepted then .paid else .outstanding) else none
    | some d =>
      if r.original.payment.uid != d.receipt.uid &&
        (part xs t).all (fun e => e.uid != r.original.payment.uid) && sameEnd r xs t then
          (check (file r d) d xs t).map State.lodged else none
  else none

theorem ordinary (r p xs t) :
    hear r p xs t=some .paid ↔ known r t=true ∧ seen p t=none ∧ part xs t=[] ∧
      directEnd r.original.atPlace.claim r.original.payment t r.original.accepted=true := by
  cases k : known r t with
  | false => simp [hear,k]
  | true =>
    have w := k
    simp only [known,proper,Bool.and_eq_true] at w
    have endAt : directEnd r.original.atPlace.claim r.original.payment t r.original.accepted =
        r.original.accepted := by
      obtain ⟨⟨⟨⟨⟨⟨⟨_,a⟩,b⟩,_⟩,_⟩,c⟩,_⟩,_⟩ := w
      simp [directEnd,a,b,c]
    cases g : seen p t with
    | none =>
      rw [endAt]
      cases z : part xs t <;> cases a : r.original.accepted <;>
        simp [hear,k,g,z,a,List.isEmpty]
    | some d =>
      simp only [hear,k,if_true,g]
      split <;> simp [Option.map_eq_some]

theorem refused (r p xs t) :
    hear r p xs t=some .outstanding ↔ known r t=true ∧ seen p t=none ∧ part xs t=[] ∧
      r.original.accepted=false := by
  cases k : known r t with
  | false => simp [hear,k]
  | true =>
    cases g : seen p t with
    | none => cases z : part xs t <;> cases a : r.original.accepted <;>
        simp [hear,k,g,z,a,List.isEmpty]
    | some d =>
      simp only [hear,k,if_true,g]
      split <;> simp [Option.map_eq_some]

theorem depositedAt (r p xs t s) :
    hear r p xs t=some (.lodged s) ↔ known r t=true ∧
      ∃ d, seen p t=some d ∧ r.original.payment.uid≠d.receipt.uid ∧
        (∀ e ∈ part xs t, e.uid≠r.original.payment.uid) ∧ sameEnd r xs t=true ∧ Accounted (file r d) d xs t s := by
  cases k : known r t with
  | false => simp [hear,k]
  | true =>
    cases g : seen p t with
    | none =>
      simp only [hear,k,if_true,g]
      split <;> cases r.original.accepted <;> simp
    | some d =>
      simp only [hear,k,if_true,g]
      split <;> simp_all [Option.map_eq_some,List.all_eq_true,check_iff,and_assoc]

end Dogma.Deposit.Price
