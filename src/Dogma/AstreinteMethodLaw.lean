import Dogma.AstreinteMethod



set_option autoImplicit false
namespace Dogma.Redress.Nature.Choice.Act.Method
open Preserve (Matter)
open Cut (Entry past)
open Portion (Terms)

def rows (m : Matter) (r : Record) := (sheet (past m) (Cut.view r m.t)).cash
def ways (p : Terms) (m : Matter) (r : Record) := evidence p (past m) (Cut.view r m.t)

theorem facts {w p m r z} (h : run w p m r = some z) :
    Valid w p (past m) (Cut.view r m.t) ∧
    Portion.status (ways p m r) (sheet (past m) (Cut.view r m.t)) (Cut.view r m.t) = z.answer.main ∧
    Cut.accrued (Portion.clock (Cut.view r m.t) z.answer.main.capped) m.t = z.answer.accrued ∧
    Cut.Bill (Portion.clock (Cut.view r m.t) z.answer.main.capped) m.t (past m).cash z.answer.fee ∧
    volume m.i.debt m.t (unknownRows (ways p m r) (rows m r)) = z.unknown := by
  obtain ⟨v,d,n,b,u⟩ := (result ..).mp h
  exact ⟨v,(description _ _ _ _ v.ordered (visible m r) v.positive).mpr d,
    (Cut.formula ..).mpr n,b,(received_iff ..).mpr u⟩



theorem thing {w p m r z} (h : run w p m r = some z)
    (t : tangible m.i.debt.object = true) (e : Entry) :
    (e ∈ rows m r ↔ e.time.through m.t = true ∧
      (m.given = some e ∨ ∃ y, r.delivered = some y ∧ y.e = e)) ∧
    (e ∈ rows m r → ∀ k, (ways p m r).mode e = some k ↔ r.delivered = some ⟨e,k⟩) := by
  have tg : tangible (past m).i.debt.object = true := t
  have j : e ∈ rows m r ↔ item (past m) (Cut.view r m.t) = some e := by
    simp only [rows,sheet,tg,if_true,Cut.member]
  have q : ∀ y, (Cut.view r m.t).delivered = some y → item (past m) (Cut.view r m.t) = some y.e := by
    rcases (facts h).1.channel with ⟨⟨k,u⟩,_⟩|a
    · rw [u] at tg; contradiction
    · exact a.2
  have d (y : Receipt) : (Cut.view r m.t).delivered = some y ↔
      r.delivered = some y ∧ y.e.time.through m.t = true := Cut.filtered ..
  constructor
  · rw [j]
    constructor
    · intro i
      rcases (item_seen ..).mp i with ⟨k,f⟩|⟨_,y,k,f,rfl⟩
      · exact ⟨f,.inl k⟩
      · exact ⟨f,.inr ⟨y,k,rfl⟩⟩
    · rintro ⟨f,k|⟨y,k,rfl⟩⟩
      · exact (item_seen ..).mpr (.inl ⟨k,f⟩)
      · exact q y ((d y).mpr ⟨k,f⟩)
  · intro i k
    have vis := visible m r e i
    simp only [ways,evidence,tg,if_true]
    rw [← show (Cut.view r m.t).delivered = some ⟨e,k⟩ ↔ r.delivered = some ⟨e,k⟩ by
      rw [d]; simp [vis]]
    cases a : (Cut.view r m.t).delivered with
    | none => simp
    | some y =>
      have eq := Option.some.inj ((q y a).symm.trans (j.mp i))
      cases y
      simp only [Option.map,Option.some.injEq,Receipt.mk.injEq] at eq ⊢
      simp [eq]

theorem partition (b : Bond) (p : Terms) (xs : Cash) (t : Moment) :
    volume b t (Portion.byMode p xs .voluntary) + volume b t (Portion.byMode p xs .enforced) +
      volume b t (unknownRows p xs) = volume b t xs := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    unfold Portion.byMode unknownRows at ih ⊢
    have nv : (none == some ModeOfReceipt.voluntary) = false := rfl
    have nf : (none == some ModeOfReceipt.enforced) = false := rfl
    have vf : (some ModeOfReceipt.voluntary == some .enforced) = false := rfl
    have fv : (some ModeOfReceipt.enforced == some .voluntary) = false := rfl
    cases g : p.mode e with
    | none =>
      simp [List.filter,g,volume,nv,nf]
      omega
    | some k => cases k <;> simp [List.filter,g,volume,vf,fv] <;> omega

theorem account {w p m r z} (h : run w p m r = some z) :
    let s := z.answer.main
    s.principal = Dogma.balance m.i.debt m.t (rows m r) ∧
    s.principal.extra = 0 ∧
    s.voluntary + s.enforced + z.unknown = s.principal.credited ∧
    s.voluntary + s.enforced + z.unknown + s.principal.openAmount = m.i.debt.units := by
  obtain ⟨v,s,_,_,u⟩ := facts h
  have le : volume m.i.debt m.t (rows m r) ≤ m.i.debt.units := v.bound
  have a := partition m.i.debt (ways p m r) (rows m r) m.t
  rw [u] at a
  dsimp only
  rw [←s]
  refine ⟨rfl,?_,?_,?_⟩
  · exact Nat.sub_eq_zero_of_le le
  · exact a.trans (Nat.min_eq_right le).symm
  · exact (congrArg (· + (m.i.debt.units - volume m.i.debt m.t (rows m r))) a).trans
      (Nat.add_sub_of_le le)

theorem dates {w p m r z} (h : run w p m r = some z) :
    let b := m.i.debt
    let s := z.answer.main
    (s.completed = none ↔ 0 < s.principal.openAmount) ∧
    (∀ d, s.completed = some d ↔ Portion.First b (rows m r) b.units d) ∧
    (∀ d, s.capped = some d ↔ Portion.First b (rows m r) (Portion.target p b) d) := by
  obtain ⟨v,s,_⟩ := facts h
  have pos : 0 < Portion.target p m.i.debt := by
    cases a : p.basis <;> simp [Portion.target,a,show 0 < m.i.debt.units from v.positive]
  have eq : (ways p m r).basis = p.basis := by unfold ways evidence; split <;> rfl
  dsimp only
  rw [←s]
  refine ⟨?_,fun d => Portion.first_iff _ _ _ _ v.ordered v.positive,?_⟩
  · have k := crossing _ _ none v.ordered (visible m r) v.positive
    simp only [Portion.AtVolume,←received_iff,exists_eq_left'] at k
    apply k.trans
    have sub (a b : Nat) : a < b ↔ 0 < b - a := by omega
    exact sub _ _
  · intro d
    change Portion.cross m.i.debt (Portion.target (ways p m r) m.i.debt) (rows m r) = some d ↔ _
    have g : Portion.target (ways p m r) m.i.debt = Portion.target p m.i.debt := by
      simp only [Portion.target,eq]
    rw [g]
    exact Portion.first_iff _ _ _ _ v.ordered pos

theorem conduct {w p m r z} (h : run w p m r = some z) :
    let s := z.answer.main
    (s.effective = true ↔ ∃ d, r.effective = some d ∧ d.through m.t = true) ∧
    (s.mustPay = true ↔ (∃ d, r.effective = some d ∧ d.through m.t = true) ∧
      0 < s.principal.openAmount) ∧
    (s.mayCollect = true ↔ Portion.Collection p r m.t ∧ 0 < s.principal.openAmount) := by
  have f : finalAt (Cut.view r m.t) m.t = finalAt r m.t := Cut.sameForce _ _ _ (Cut.reflTime _)
  have c : Portion.Collection (ways p m r) (Cut.view r m.t) m.t ↔ Portion.Collection p r m.t := by
    rw [Portion.collectionAt _ _ _ _ (Cut.reflTime _)]
    unfold ways evidence
    split <;> exact Iff.rfl
  dsimp only
  rw [←(facts h).2.1]
  change (finalAt (Cut.view r m.t) m.t = true ↔ _) ∧
    ((finalAt (Cut.view r m.t) m.t && decide (volume m.i.debt m.t (rows m r) < m.i.debt.units)) = true ↔
      _ ∧ 0 < m.i.debt.units - volume m.i.debt m.t (rows m r)) ∧
    ((Portion.canCollect (ways p m r) (Cut.view r m.t) m.t &&
      decide (volume m.i.debt m.t (rows m r) < m.i.debt.units)) = true ↔
      _ ∧ 0 < m.i.debt.units - volume m.i.debt m.t (rows m r))
  have sub (a b : Nat) : 0 < b - a ↔ a < b := by omega
  simp only [Bool.and_eq_true,decide_eq_true_eq,f,finality,Portion.collection_iff,c,
    sub,iff_self,and_self]

theorem whollyVoluntary {w p m r z} (h : run w p m r = some z) :
    z.answer.main.voluntary = m.i.debt.units ↔
    (∃ d, z.answer.main.completed = some d) ∧ z.answer.main.enforced = 0 ∧ z.unknown = 0 := by
  have k := (account h).2.2.2
  have j := (dates h).1
  cases a : z.answer.main.completed <;> simp [a] at j ⊢ <;> omega

theorem forced {w p m r z} (h : run w p m r = some z) (e : Entry)
    (i : e ∈ rows m r) (q : Qualifies m.i.debt e) (k : (ways p m r).mode e = some .enforced) :
    Portion.Collection p r e.time := by
  have a := ((facts h).1.entries e i q).2.2 k
  rw [Portion.collectionAt _ _ _ _ (visible m r e i)] at a
  unfold evidence at a
  split at a <;> exact a

theorem judicial {w p m r z} (h : run w p m r = some z) :
    z.answer.accrued = due (Cut.plain r) (Cut.cap m.t z.answer.main.capped) ∧
    z.answer.fee.credited = volume (duty r m.t) m.t m.cash ∧
    z.answer.fee.openAmount + z.answer.fee.credited = z.answer.accrued ∧
    z.answer.fee.extra = 0 := by
  obtain ⟨_,_,n,b,_⟩ := facts h
  obtain ⟨i,j,k⟩ := Cut.credited _ _ _ _ b
  exact ⟨n.symm.trans (Portion.timeCost _ _ _ _ (Cut.reflTime _)),
    i.trans ((Portion.volumeFace (duty r m.t) _ (past m).cash m.t).trans
      (Portion.visibleVolume _ _ _ _ (Cut.reflTime _))),j.trans n,k⟩

theorem frozen {w p m r z} (h : run w p m r = some z)
    {d} (k : z.answer.main.capped = some d) :
    d.through m.t = true ∧ z.answer.accrued = due (Cut.plain r) d := by
  have a := (dates h).2.2 d |>.mp k
  have b : 0 < Portion.target p m.i.debt := by
    cases g : p.basis <;> simp [Portion.target,g,show 0 < m.i.debt.units from (facts h).1.positive]
  obtain ⟨e,i,_,rfl⟩ := Portion.source _ _ _ _ ((Portion.first_iff _ _ _ _ (facts h).1.ordered b).mpr a)
  have j := visible m r e i
  rw [(judicial h).1,k]
  exact ⟨j,by simp [Cut.cap,Cut.untilAt,Option.filter,j]⟩




theorem invariant {w p m r z p' r' z'} (h : run w p m r = some z)
    (h' : run w p' m r' = some z') (same : rows m r = rows m r')
    (act : Cut.plain r = Cut.plain r') (basis : p.basis = p'.basis) :
    z.answer.main.principal = z'.answer.main.principal ∧
    z.answer.main.completed = z'.answer.main.completed ∧
    z.answer.main.capped = z'.answer.main.capped ∧
    z.answer.main.mustPay = z'.answer.main.mustPay ∧
    z.answer.accrued = z'.answer.accrued ∧ z.answer.fee = z'.answer.fee := by
  have a := (account h).1.trans ((congrArg (Dogma.balance m.i.debt m.t) same).trans (account h').1.symm)
  have c : z.answer.main.completed = z'.answer.main.completed := by
    apply Cut.optionExt
    intro d
    rw [(dates h).2.1,(dates h').2.1,same]
  have k : z.answer.main.capped = z'.answer.main.capped := by
    apply Cut.optionExt
    intro d
    rw [(dates h).2.2,(dates h').2.2,same]
    simp only [Portion.target,basis]
  have o : z.answer.main.mustPay = z'.answer.main.mustPay := by
    have eff : r.effective = r'.effective := by exact (congrArg Record.effective act : (Cut.plain r).effective = (Cut.plain r').effective)
    apply Bool.eq_iff_iff.mpr
    rw [(conduct h).2.1,(conduct h').2.1,eff,a]
  have n : z.answer.accrued = z'.answer.accrued := by rw [(judicial h).1,(judicial h').1,act,k]
  have bill : Portion.clock (Cut.view r m.t) z.answer.main.capped =
      Portion.clock (Cut.view r' m.t) z'.answer.main.capped := by
    rw [k]
    have b := congrArg (fun v => Portion.clock (Cut.view v m.t) z'.answer.main.capped) act
    exact b
  have x := (Cut.account ..).mpr (facts h).2.2.2.1
  rw [bill] at x
  exact ⟨a,c,k,o,n,Option.some.inj (x.symm.trans ((Cut.account ..).mpr (facts h').2.2.2.1))⟩

theorem unknown_zero (b : Bond) (p : Terms) (xs : Cash) (t : Moment)
    (vis : ∀ e ∈ xs, e.time.through t = true) :
    volume b t (unknownRows p xs) = 0 ↔ ∀ e ∈ xs, Qualifies b e → p.mode e ≠ none := by
  induction xs with
  | nil => simp [unknownRows,volume]
  | cons e xs ih =>
    have u := vis e (List.mem_cons_self ..)
    have a := ih (fun y i => vis y (List.mem_cons_of_mem _ i))
    unfold unknownRows at a ⊢
    have pos (k : b.direct e = true) : 0 < e.what.units := ((direct_iff ..).mp k).2.2.2
    cases k : b.direct e with
    | false => cases g : p.mode e <;> simp [List.filter,g,volume,k,←direct_iff,a]
    | true =>
      have nn := Nat.ne_of_gt (pos k)
      cases g : p.mode e <;> simp [List.filter,g,volume,k,u,←direct_iff,a,nn]
      omega



theorem money {m : Matter} {k : Key} (cash : m.i.debt.object = .money k) (w p r a) :
    run w p m r = some ⟨a,0⟩ ↔ Portion.run w p m r = some a := by
  have moneyAt (u : Matter) (s : Record) (obj : u.i.debt.object = .money k)
      (vis : ∀ e ∈ u.cash, e.time.through u.t = true) :
      ReadingAt w p u s ⟨a,0⟩ ↔ Portion.ReadingAt w p u s a := by
    have ev : evidence p u s = p := by simp [evidence,obj,tangible]
    have sh : sheet u s = u := by simp [sheet,obj,tangible]
    have jj (g : u.given = none) (f : s.delivered = none) : joined u s = u := by
      simp [joined,item,g,f,Option.orElse]
      rw [←g]
    simp only [ReadingAt,ev,sh,←received_iff,unknown_zero _ _ _ _ vis,Portion.ReadingAt]
    constructor
    · rintro ⟨v,d,n,b,known⟩
      obtain ⟨_,g,f⟩ := v.channel.resolve_right (by simp [obj,tangible])
      obtain ⟨_,ori,l,c,x,y,t,q,i⟩ := v
      rw [jj g f] at ori l
      rw [sh,ev] at q
      rw [sh] at i
      refine ⟨⟨ori,l,c,⟨k,obj⟩,g,f,x,y,t,?_,i⟩,d,n,b⟩
      intro e j z
      obtain ⟨time,_,force⟩ := q e j z
      refine ⟨time,?_⟩
      cases mode : p.mode e with
      | none => exact (known e j z mode).elim
      | some how => cases how with
        | voluntary => exact .inl rfl
        | enforced => exact .inr ⟨rfl,force mode⟩
    · rintro ⟨⟨ori,l,c,_,g,f,x,y,t,q,i⟩,d,n,b⟩
      refine ⟨⟨.inl ⟨⟨k,obj⟩,g,f⟩,by rw [jj g f]; exact ori,by rw [jj g f]; exact l,
        c,x,y,t,?_,by rw [sh]; exact i⟩,d,n,b,?_⟩
      · rw [sh,ev]
        intro e j z
        obtain ⟨time,how⟩ := q e j z
        refine ⟨time,(b.1.1 e j).1,?_⟩
        rcases how with mode|⟨_,force⟩
        · simp [mode]
        · exact fun _ => force
      · intro e j z
        rcases (q e j z).2 with mode|⟨mode,_⟩ <;> simp [mode]
  rw [result,Portion.result]
  exact moneyAt _ _ cash (fun _ h => ((Cut.seenCash ..).mp h).2)



theorem schedule {w p m r z} (h : run w p m r = some z) :
    let u := Cut.cap m.t z.answer.main.capped
    r.x.case.suit.due = m.deadline ∧
    (z.answer.main.mayCollect = true ↔ p.collection = true ∧
      (∃ d g, r.effective = some d ∧ r.forceAfter = some g ∧ d.through g = true ∧ g.earlier m.t = true) ∧
      0 < z.answer.main.principal.openAmount) ∧
    (r.x.case.scale = .perDay → z.answer.accrued =
      if finalAt r u then r.award * (u.day - r.x.case.start) else 0) ∧
    (r.x.case.scale = .single → z.answer.accrued =
      if finalAt r u && (start r).earlier u then r.award else 0) := by
  intro u
  refine ⟨(facts h).1.link.2.1,?_,?_,?_⟩
  · rw [(conduct h).2.2]
    exact ⟨fun ⟨⟨a,g,b,⟨d,c,e⟩,j⟩,k⟩ => ⟨a,⟨d,g,c,b,e,j⟩,k⟩,
      fun ⟨a,⟨d,g,c,b,e,j⟩,k⟩ => ⟨⟨a,g,b,⟨d,c,e⟩,j⟩,k⟩⟩
  · intro scale
    rw [(judicial h).1]
    change due (Cut.plain r) u = _
    cases f : finalAt r u <;> simp [due,periods,Cut.plain,scale,finalAt,endTime,Option.filter] at f ⊢ <;>
      simp [f]
  · intro scale
    rw [(judicial h).1]
    change due (Cut.plain r) u = _
    cases f : finalAt r u <;> cases j : (start r).earlier u <;>
      simp [due,periods,Cut.plain,scale,finalAt,endTime,Option.filter,start] at f j ⊢ <;>
      simp [f,j]

theorem noAdvance {w p m r z} (h : run w p m r = some z) (e : Entry)
    (i : e ∈ m.cash) (visibleAt : e.time.through m.t = true)
    (q : Qualifies (duty r m.t) e) :
    volume (duty r m.t) e.time m.cash ≤ due (Cut.plain r) (Cut.cap e.time z.answer.main.capped) := by
  have a := Cut.noAdvance _ _ _ _ _ (facts h).2.2.2.1 ((Cut.seenCash ..).mpr ⟨i,visibleAt⟩)
    ((direct_iff ..).mp ((direct_iff ..).mpr q : (duty r m.t).direct e = true))
  rw [Portion.timeCost _ _ _ _ visibleAt] at a
  rw [←Portion.visibleVolume _ _ _ _ visibleAt]
  rw [←Portion.volumeFace _ (Cut.accrued (Portion.clock (Cut.view r m.t) z.answer.main.capped) m.t)]
  exact a

end Dogma.Redress.Nature.Choice.Act.Method
