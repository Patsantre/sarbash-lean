import Dogma.ShareAfterCash

set_option autoImplicit false
namespace Dogma.Personal.Team.Book.Account.PaymentRanks.ShareAfterCash
open Refund (Case denominator)
open Pair (outlay regained)


theorem conservation {x : File} {rows : Person → Entry} (h : Admissible x)
    (table : ∀ i ∈ x.c.form.header.members, account x i=some (rows i)) :
    aggregate x.c (fun i => (rows i).own) = fund x.c ∧
    aggregate x.c (fun i => (rows i).bank) + prior x.c = (debt x.c).units ∧
    aggregate x.c (fun i => (rows i).sent) = received x.c ∧
    aggregate x.c (fun i => (rows i).got) = received x.c ∧
    aggregate x.c (fun i => (rows i).claim) = aggregate x.c (fun i => (rows i).owes) := by
  have member (p : Part) (m : p ∈ x.c.form.parts) : p.who ∈ x.c.form.header.members := by
    rw [←(roster h.1.1).1]
    exact List.mem_map.mpr ⟨p,m,rfl⟩
  have eq (p) (m : p ∈ x.c.form.parts) :=
    ((account_iff ..).mp (table _ (member p m))).2.2
  have own : sum (fun p => (rows p.who).own) x.c.form.parts = fund x.c := by
    apply Nat.eq_of_mul_eq_mul_left h.2.1
    rw [←timesSum, Nat.mul_comm (denominator x.c) (fund x.c)]
    change _ = fund x.c * sum (fun p => x.c.weight p.who) x.c.form.parts
    rw [←timesSum]
    exact Series.sum_same _ _ _ fun p m =>
      (Nat.mul_comm ..).trans (eq p m).2.2.2.1
  have bank : sum (fun p => (rows p.who).bank) x.c.form.parts = fund x.c :=
    Series.sum_same _ _ _ fun p m => (eq p m).1
  obtain ⟨outIn,inOut⟩ := refundBalance h.1.1 h.1.2.2.2
  have paidOut : sum (fun p => (rows p.who).sent) x.c.form.parts = received x.c :=
    (Series.sum_same _ _ (fun p => sent x.c p.who) fun p m => (eq p m).2.1).trans outIn
  have paidIn : sum (fun p => (rows p.who).got) x.c.form.parts = received x.c :=
    (Series.sum_same _ _ (fun p => regained x.c p.who) fun p m => (eq p m).2.2.1).trans inOut
  refine ⟨own,?_,paidOut,paidIn,?_⟩
  · unfold aggregate
    rw [bank,Nat.add_comm]
    exact h.1.2.1
  · have balance := Series.sum_same x.c.form.parts
      (fun p => (rows p.who).bank + ((rows p.who).sent + (rows p.who).owes))
      (fun p => (rows p.who).own + ((rows p.who).got + (rows p.who).claim))
      (fun p m => (eq p m).2.2.2.2.1)
    simp only [distribute,bank,own,paidIn,paidOut] at balance
    exact (Nat.add_left_cancel (Nat.add_left_cancel balance)).symm



theorem reorder {x y : File} (a : PostedAll x) (b : PostedAll y)
    (form : x.c.form=y.c.form) (w : x.c.weight=y.c.weight)
    (same : ∀ i ∈ x.c.form.header.members,
      outlay x.c i=outlay y.c i ∧ sent x.c i=sent y.c i ∧ regained x.c i=regained y.c i)
    (i) : account x i=account y i := by
  have names : x.c.form.header.members=y.c.form.header.members := congrArg (fun f : Form => f.header.members) form
  have d : denominator x.c=denominator y.c := by simp only [denominator,w,form]
  have f : fund x.c=fund y.c := by
    unfold fund aggregate
    rw [←form]
    apply Series.sum_same
    intro p m
    have mem : p.who ∈ x.c.form.header.members := by
      rw [←(roster a.1).1]
      exact List.mem_map.mpr ⟨p,m,rfl⟩
    exact (same _ mem).1
  have pos (j) (m : j ∈ x.c.form.header.members) (r) :
      Position x.c j r ↔ Position y.c j r := by
    obtain ⟨u,v,t⟩ := same j m
    simp only [Position,u,v,t,f,d,w]
  have ok : Admissible x ↔ Admissible y := by
    simp only [Admissible,a,b,true_and,d,w,←names]
    exact and_congr_right fun _ => forall_congr' fun j => forall_congr' fun m =>
      and_congr_right fun _ => exists_congr (pos j m)
  have resp (r) : account x i=some r ↔ account y i=some r := by
    rw [account_iff,account_iff,ok,←names]
    exact and_congr_right fun _ => and_congr_right fun m => pos i m r
  cases ex : account x i with
  | some r => exact ((resp r).mp ex).symm
  | none =>
    cases ey : account y i with
    | none => rfl
    | some r => exact ex.symm.trans ((resp r).mpr ey)

private theorem alone {x : File} (h : Admissible x) (s : Series.Stream x.c)
    (i) (m : i ∈ x.c.form.header.members) (ne : i≠x.c.payer) : outlay x.c i=0 := by
  have diff : (debt x.c).debtor ≠ i := fun e => (roster h.1.1).2.2 (e.symm ▸ m)
  have all (e) (p : e ∈ events x.c) : e.what.delivery.giver≠i := by
    rcases s.2.2.2.2 e p with k|k
    · rw [k.1]
      exact Ne.symm ne
    · rw [k.1]
      exact diff
  change total _ (events x.c)=0
  clear s
  generalize events x.c=es at *
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.forall_mem_cons] at all
    simp [total,all.1,ih all.2]

private theorem oneRecipient {x : File} (h : Admissible x) (s : Series.Stream x.c) :
    Refund.separate x.c=true := by
  obtain ⟨u,d,k,t⟩ := h.1.2.2.2
  refine (Refund.movement _).mpr ⟨u,d,k,?_⟩
  intro e m
  obtain ⟨mem,p,_⟩ := t e m
  have eq : e.what.delivery.recipient=x.c.payer := by
    apply Decidable.byContradiction
    intro ne
    have zero := alone h s _ mem ne
    obtain ⟨r,a⟩ := (every_member h _).mpr mem
    obtain ⟨bank,_,got,_,bal,side⟩ := ((account_iff ..).mp a).2.2
    have enough (es : List Line) (inEs : e ∈ es) :
        e.what.delivery.units ≤ total (fun y => y.what.delivery.recipient==e.what.delivery.recipient) es := by
      induction es with
      | nil => cases inEs
      | cons y ys ih =>
        rcases List.mem_cons.mp inEs with rfl|inside
        · simp [total]; exact Nat.le_add_right ..
        · rw [total]
          exact Nat.le_trans (ih inside) (Nat.le_add_left ..)
    have paidIn : e.what.delivery.units ≤ regained x.c e.what.delivery.recipient := enough _ m
    have positive : 0 < e.what.delivery.units := p.2.2.2.2.2.2.2.2
    omega
  rw [eq] at p
  exact p



theorem series_iff {x : File} (h : Admissible x) (s : Series.Stream x.c) (i k t d) :
    Series.answer x .author .ordinary i =
        some (.all,⟨0,expense x.c,0⟩,.proportional,k,t,d) ↔
    ∃ r, account x i=some r ∧ d=denominator x.c ∧
      k=(if i=x.c.payer then r.own*d else 0) ∧ t=r.owes*d := by
  have l := h.1.1
  have f : fund x.c=expense x.c := Nat.add_left_cancel
    ((bySender l).trans (Series.flows ((Series.ledger l.1.2.1).mpr l) s))
  have full := h.1.2.1
  rw [f] at full
  have own_le {j r} (m : j ∈ x.c.form.header.members) (ans : account x j=some r) :
      r.own ≤ expense x.c := by
    have share := ((account_iff ..).mp ans).2.2.2.2.2.1
    have ge : x.c.weight j ≤ denominator x.c := by
      have mem : j ∈ x.c.form.parts.map Part.who := by rw [(roster l).1]; exact m
      unfold denominator
      generalize x.c.form.parts=ps at *
      induction ps with
      | nil => cases mem
      | cons p ps ih =>
        rcases List.mem_cons.mp mem with rfl|tail
        · exact Nat.le_add_right ..
        · exact Nat.le_trans (ih tail) (Nat.le_add_left ..)
    apply Nat.le_of_mul_le_mul_left _ h.2.1
    rw [Nat.mul_comm,share,f,Nat.mul_comm (denominator x.c)]
    exact Nat.mul_le_mul_left _ ge
  have limit (j) (m : j ∈ x.c.form.header.members) :
      0<x.c.weight j ∧ paid x.c.returns x.c.cut j * denominator x.c ≤
        (if j=x.c.payer then 0 else expense x.c*x.c.weight j) := by
    obtain ⟨a,b⟩ := (every_member h j).mpr m
    obtain ⟨bank,send,_,share,bal,side⟩ := ((account_iff ..).mp b).2.2
    rw [f] at share
    refine ⟨(h.2.2 j m).1,?_⟩
    change sent x.c j * _ ≤ _
    rw [←send,←share]
    split
    · rename_i e
      have spent : a.bank=expense x.c := by rw [bank,e]; rfl
      have bound := own_le m b
      have zero : a.sent=0 := by omega
      simp [zero]
    · exact Nat.mul_le_mul_right _ (by omega)
  rw [Series.closed, and_iff_right l,and_iff_right s,and_iff_right full]
  by_cases m : i ∈ x.c.form.header.members
  · obtain ⟨r,out⟩ := (every_member h i).mpr m
    obtain ⟨bank,send,_,share,bal,side⟩ := ((account_iff ..).mp out).2.2
    rw [f] at share
    simp only [Shares,m,oneRecipient h s,true_and,out,Option.some.injEq,exists_eq_left']
    by_cases hd : d=denominator x.c
    · subst d
      simp only [h.2.1,true_and,←share]
      rw [and_iff_right limit]
      by_cases p : i=x.c.payer
      · have ownLe := own_le m out
        have spent : r.bank=expense x.c := by rw [bank,p]; rfl
        have zero : r.owes=0 := by omega
        simp [p,zero]
      · rw [alone h s i m p] at bank
        have eq : r.own=r.owes + paid x.c.returns x.c.cut i := by
          change r.own=r.owes+sent x.c i
          omega
        simp only [p,if_false,eq,Nat.add_mul,Nat.add_right_cancel_iff]
    · simp [hd]
  · simp only [Shares,m,false_and,account_iff]
    simp [m]

private theorem sumPair {x : File} {j} (h : Admissible x)
    (names : x.c.form.header.members=[x.c.payer,j]) (f : Person → Nat) :
    aggregate x.c f = f x.c.payer + f j := by
  have list := (roster h.1.1).1.trans names
  unfold aggregate
  generalize x.c.form.parts=ps at *
  match ps with
  | [p,q] =>
    simp at list
    simp [sum,list.1,list.2]
  | [] | [_] | _::_::_::_ => simp at list



theorem weighted_iff {x : File} {j a b}
    (names : x.c.form.header.members=[x.c.payer,j])
    (first : account x x.c.payer=some a) (second : account x j=some b) (z : Balance) :
    Team.weighted true 0 (outlay x.c x.c.payer) (outlay x.c j)
      (x.c.weight x.c.payer) (x.c.weight j) (regained x.c x.c.payer) (regained x.c j)=some z ↔
    z.toFirst=a.claim ∧ z.toSecond=b.claim := by
  obtain ⟨h,_,u,_,g,s,_⟩ := (account_iff ..).mp first
  obtain ⟨_,_,v,_,k,t,_⟩ := (account_iff ..).mp second
  have d : denominator x.c=x.c.weight x.c.payer + x.c.weight j := sumPair h names x.c.weight
  have f : fund x.c=outlay x.c x.c.payer + outlay x.c j := sumPair h names (outlay x.c)
  have add : a.own+b.own=fund x.c := by
    apply Nat.eq_of_mul_eq_mul_right h.2.1
    rw [Nat.add_mul,s,t,←Nat.mul_add,←d]
  have pay := (exact_units first).2.2.1
  have get := (exact_units second).2.2.1
  rw [u,g] at pay
  rw [v,k] at get
  rw [Team.weighted_iff]
  have spec : a.own ∈ quota (outlay x.c x.c.payer) (outlay x.c j)
      (x.c.weight x.c.payer) (x.c.weight j) := by
    rw [quota_iff,←d,←f]
    exact ⟨add ▸ Nat.le_add_right a.own b.own,h.2.1,s⟩
  have mirror : outlay x.c j-b.own=a.own-outlay x.c x.c.payer := by
    rw [f] at add
    exact (show ∀ a b c d : Nat, a+b=c+d → d-b=a-c from by intros; omega) _ _ _ _ add
  rw [mirror] at get
  constructor
  · rintro ⟨_,_,q,ok,w,y⟩
    rw [fixed ok spec] at w y
    exact ⟨Nat.add_right_cancel (w.trans pay.symm),Nat.add_right_cancel (y.trans get.symm)⟩
  · rintro ⟨a1,a2⟩
    rw [a1,a2]
    exact ⟨rfl,rfl,a.own,spec,pay,get⟩



theorem pair_iff {x : File} {j a b}
    (old : Pair.EvidenceOfPayment x.c j x.force x.sheet)
    (first : account x x.c.payer=some a) (second : account x j=some b) (z : Balance) :
    Pair.calculate x.c j x.force x.sheet=some z ↔
    z.toFirst=a.claim ∧ z.toSecond=b.claim := by
  have h := ((account_iff ..).mp first).1
  have pa := (h.2.2 _ ((account_iff ..).mp first).2.1).1
  have pb := (h.2.2 _ ((account_iff ..).mp second).2.1).1
  rw [←weighted_iff old.1 first second,Team.weighted_iff,Pair.exact]
  simp only [Pair.FairSplit,old,pa,pb,true_and,and_assoc,quota_iff,(Pair.full old).1,
    Nat.lt_of_lt_of_le pa (Nat.le_add_right _ (x.c.weight j))]



theorem next_iff {x : File} {i j a b n} (first : account x i=some a)
    (second : account x j=some b) (pos : 0<n) :
    (∃ limit, room x i j=some limit ∧ n≤limit) ↔
    i≠j ∧ a.bank+a.sent+n ≤ a.own ∧ b.own+b.got+n ≤ b.bank := by
  have ca := (exact_units first).2.2.2.1
  have cb := (exact_units second).2.2.1
  have cap : room x i j=some (min a.owes b.claim) := by simp [room,first,second]
  rw [cap]
  simp only [Option.some.injEq,exists_eq_left']
  constructor
  · intro w
    refine ⟨?_,by omega⟩
    intro eq
    subst j
    have z := no_self cap
    omega
  · intro w
    omega

end Dogma.Personal.Team.Book.Account.PaymentRanks.ShareAfterCash
