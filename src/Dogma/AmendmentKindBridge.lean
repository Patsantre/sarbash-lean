import Dogma.AmendmentKindDecision



set_option autoImplicit false
namespace Dogma.Unilateral.AmendmentKind
open TermRevision

theorem witness (v x y) (ok : execute v x = some y) :
    Power .notAll x.q x.doc.pact.source ∧ x.selected ∈ x.mailbox ∧
    x.selected.what.previous = x.doc ∧ x.selected.what.routing = required x.q ∧
    x.signed.time.earlier x.selected.time = true ∧
    (matures x.selected.time x.doc.pact.lag).through x.cut = true ∧
    ∀ k, x.doc.pact.current.trigger = some k →
      ∃ e ∈ x.events, e.deal = x.q.c.deal ∧ e.what = (x.q.c.first.id,k) ∧
        x.signed.time.earlier e.time = true ∧ e.time.earlier x.selected.time = true := by
  obtain ⟨⟨a,d,f,_⟩,_⟩ := (execute_iff ..).mp ok
  obtain ⟨_,t,m,h⟩ := TermRevision.witness x.file f
  exact ⟨a.1.2.2.2.2,d.1,a.2.2.1,f.2.2.2.2.2.2.1,t,m,h⟩

private theorem visibleHeaders (t : Moment) (es : List (Item Message)) :
    Fees.Terms.visible t (es.map header) = (Fees.Terms.visible t es).map header := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    unfold Fees.Terms.visible at *
    cases h : e.time.through t <;> simp [List.filter, header, h] at * <;> exact ih

private theorem sameOrder (es : List (Item Message)) :
    Trace.ordered (es.map header) = Trace.ordered es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map, Trace.ordered, ih]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    rfl



theorem uniqueMessage (v x y) (ok : execute v x = some y)
    (e : Item Message) (mem : e ∈ x.mailbox) (vis : e.time.through x.cut = true)
    (same : e.uid = x.selected.uid) : e = x.selected := by
  obtain ⟨⟨_,d,⟨_,hist,_⟩,_⟩,_⟩ := (execute_iff ..).mp ok
  have h := hist.2.2.2.2.2.1
  change Trace.Admissible (Fees.Terms.visible x.cut (x.mailbox.map header)) at h
  rw [visibleHeaders, ← Trace.ordered_iff, sameOrder, Trace.ordered_iff] at h
  exact Trace.unique_id h (List.mem_filter.mpr ⟨mem,vis⟩) (List.mem_filter.mpr d) same


def Supplement (v : View) (x : Case) :=
  x.signed.what.2.2 = x.doc ∧ (x.doc.form = .express ∨ v.construction = .allowImplied) ∧
  x.selected.what.previous = x.doc ∧ Delivered x

theorem term_iff (v x l s e) (g : x.doc.provision = .change l s)
    (r : x.req = .revise e) :
    exerciseAt v x = true ↔
      (TermRevision.evaluate (scale v s) v.fee x.file).revised = some x.file.next ∧
      Supplement v x ∧ Direction s x.doc.pact.current e := by
  have k : x.doc.provision.act = .alter := by rw [g]; rfl
  have edit : x.file.letter.edit = e := by
    unfold Case.req at r
    simp [Case.file, r]
  rw [exercise_iff, TermRevision.revision_iff]
  have limits : Covers v x.doc x.req ↔
      Within (scale v s) x.file.p.limits x.file.p.current x.file.letter.edit ∧
      Direction s x.doc.pact.current e := by
    rw [edit, r, Covers, g]; rfl
  constructor
  · rintro ⟨⟨⟨sg,mode,act,prior,pow⟩,idn,prev,c⟩,del,f,fee⟩
    have a := (signed_iff ..).mpr sg
    simp only [signed, Bool.and_eq_true, endorsed_iff, beq_iff_eq] at a
    exact ⟨⟨⟨a.1.1,idn,act.trans k,prior,pow,(limits.mp c).1⟩,f,fee,rfl⟩,
      ⟨a.1.2,mode,prev,del⟩,(limits.mp c).2⟩
  · rintro ⟨⟨⟨sg,idn,act,prior,pow,lim⟩,f,fee,_⟩,⟨right,mode,prev,del⟩,dir⟩
    have a : Endorsed x := by
      rw [← signed_iff, signed, Bool.and_eq_true, Bool.and_eq_true, endorsed_iff, beq_iff_eq]
      exact ⟨⟨sg,right⟩,f.2.1.1⟩
    exact ⟨⟨⟨a,mode,act.trans k.symm,prior,pow⟩,idn,prev,limits.mpr ⟨lim,dir⟩⟩,del,f,fee⟩




def rent (x : Case) (l : Faith.Authority) : PriceTerm :=
  ⟨x.doc.pact.debt, x.doc.pact.source, l⟩

def RentFacts (v : View) (x : Case) :=
  Endorsed x ∧ (x.doc.form = .express ∨ v.construction = .allowImplied) ∧
  x.doc.pact.prior = x.q.prior ∧ Identified x.file ∧ x.selected.what.previous = x.doc ∧
  Delivered x ∧ Facts x.file ∧ PriceMet v.fee x.file

theorem rent_iff (v x l s n) (g : x.doc.provision = .change l s) (r : x.req = .price n)
    (debtor : x.doc.pact.debt.debtor = x.q.c.second.id)
    (creditor : x.doc.pact.debt.creditor = x.q.c.first.id) :
    exerciseAt v x = true ↔ RentFacts v x ∧
      propose .notAll x.q x.doc.pact.debt (rent x l) n .unknown =
        some ({x.doc.pact.debt with units := n}, .unknown) := by
  have k : x.doc.provision.act = .alter := by rw [g]; rfl
  rw [exercise_iff, propose_iff]
  have price : Covers v x.doc x.req ↔
      Origin.money x.doc.pact.debt.object = true ∧ 0 < n ∧ n ≠ x.doc.pact.debt.units ∧
        Faith.within l n = true := by
    rw [Origin.money_iff,band_iff,r,Covers,g]
  constructor
  · rintro ⟨⟨⟨sg,mode,act,prior,pow⟩,idn,prev,c⟩,del,f,fee⟩
    obtain ⟨_,_,_,_,deal,basis,conduct,pos,_⟩ := id idn
    obtain ⟨money,p,d,inside⟩ := price.mp c
    have ne : x.doc.pact.debt.debtor ≠ x.doc.pact.debt.creditor := by
      rw [debtor,creditor]
      exact Ne.symm sg.2.2.2.2.1
    exact ⟨⟨sg,mode,prior,idn,prev,del,f,fee⟩,deal,debtor,creditor,basis,conduct,ne,
      money,pos,p,d,rfl,pow,act.trans k,inside,rfl⟩
  · rintro ⟨⟨sg,mode,prior,idn,prev,del,f,fee⟩,_,_,_,_,_,_,money,_,p,d,_,pow,act,inside,_⟩
    exact ⟨⟨⟨sg,mode,act.trans k.symm,prior,pow⟩,idn,prev,price.mpr ⟨money,p,d,inside⟩⟩,
      del,f,fee⟩

theorem specific_iff (v x l s n) (g : x.doc.provision = .change l s) (r : x.req = .price n)
    (debtor : x.doc.pact.debt.debtor = x.q.c.second.id)
    (creditor : x.doc.pact.debt.creditor = x.q.c.first.id) :
    exerciseAt v x = true ↔ RentFacts v x ∧
      Origin.Specific.perform (permits .notAll x.q (rent x l) n)
        (target x.q x.doc.pact.debt n) = some (.altered {x.doc.pact.debt with units := n}) := by
  rw [sameDecision _ _ _ _ _ .unknown, rent_iff v x l s n g r debtor creditor]



def exit (x : Case) :=
  Conditions.exitBy ⟨x.q, x.signed.time, x.doc.pact.lag, [header x.selected]⟩
    (fun _ => occurred x.file) x.cut

theorem refusal_iff (v x) (g : x.doc.provision = .withdrawal) (r : x.req = .withdraw)
    (s : x.doc.pact.source = .agreement) :
    execute v x = some (.refused x.signed.uid x.selected.uid) ↔
      Authorized v x ∧ Delivered x ∧ History x.file ∧ x.reasonable = true ∧
      exit x = true ∧ PriceMet v.fee x.file := by
  have k : x.doc.provision.act = .leave := by rw [g]; rfl
  rw [execute_iff, Exercised]
  simp only [Content, r, and_true, exit, Conditions.exit_iff, List.mem_cons,
    List.not_mem_nil, or_false, exists_eq_left, occurred_iff]
  constructor
  · rintro ⟨a,d,f,fee⟩
    obtain ⟨_,hist,t,_,ok,deal,who,prior,m⟩ := id f
    have power := a.1.2.2.2.2
    rw [s] at power
    have st : x.signed.time.through (header x.selected).time = true :=
      (Bool.or_eq_true ..).mpr (.inr (TermRevision.witness _ f).2.1)
    exact ⟨a,d,hist,ok,⟨a.1.2.2.1.trans k,a.1.1.2.2.2.2.1,power,deal,who,st,t,prior,m⟩,fee⟩
  · rintro ⟨a,d,hist,ok,⟨_,_,_,deal,who,_,t,prior,m⟩,fee⟩
    exact ⟨a,d,⟨inLog _ d,hist,t,rfl,ok,deal,who,prior,m⟩,fee⟩




def single (v : View) (x : Case) (ps : List Origin.Specific.Power)
    (w : Origin.Specific.Scope) (counter : Option Bond) (qualified : Bool) :=
  match w.change with
  | .replacePrice n =>
    if w == target x.q x.doc.pact.debt n && x.req == Request.price n && exerciseAt v x then
      some (Origin.Effect.altered {x.doc.pact.debt with units := n})
    else none
  | _ => Origin.Specific.perform ps w counter qualified

theorem singlePrice_iff (v x ps w counter qualified n y)
    (p : w.change = .replacePrice n) :
    single v x ps w counter qualified = some y ↔
      w = target x.q x.doc.pact.debt n ∧ x.req = .price n ∧ Exercised v x ∧
      y = .altered {x.doc.pact.debt with units := n} := by
  simp [single, p, exercise_iff, and_assoc, eq_comm (a := y)]

theorem preserves (v x ps w counter qualified) (p : ∀ n, w.change ≠ .replacePrice n) :
    single v x ps w counter qualified = Origin.Specific.perform ps w counter qualified := by
  unfold single
  cases h : w.change with
  | replacePrice n => exact (p n h).elim
  | _ => rfl

theorem legacy_iff (v x ps w counter qualified y) (p : ∀ n, w.change ≠ .replacePrice n) :
    single v x ps w counter qualified = some y ↔
      Origin.Permitted (Origin.Specific.action ps w counter qualified) w.original w.change y := by
  rw [preserves _ _ _ _ _ _ p, Origin.Specific.perform, Origin.action_iff]

theorem noImplied (v x) (strict : v.construction = .expressOnly)
    (text : x.doc.form = .implicitGrant) :
    (evaluate v x).source = none ∧ (evaluate v x).mandate = false ∧ execute v x = none := by
  have no : power v x = false := by simp [power, strict, text]
  simp [evaluate, authorized, execute, exerciseAt, inCase, no]

theorem singleEffect (v u x a b) (h : execute v x = some a) (j : execute u x = some b) :
    a = b := by
  apply (content_iff x a).mpr ((execute_iff ..).mp h).2 |>.symm.trans
  exact (content_iff x b).mpr ((execute_iff ..).mp j).2



theorem changed (v x z) (h : confirms v x z = true) :
    z.previous = x.signed.uid ∧ z.notice = x.selected.uid ∧ z.notice ≠ z.previous ∧
    z.text.provision = x.doc.provision ∧ z.text.form = x.doc.form ∧ z.text.pact ≠ x.doc.pact := by
  obtain ⟨a,c⟩ := (confirms_iff ..).mp h
  have k : x.selected.uid ≠ x.signed.uid :=
    Ne.symm (a.2.2.1.2.1.2.2.1 _ a.2.2.1.1).1
  have ok := a.1.2.2.2
  have eq := (content_iff ..).mpr c
  cases r : x.req with
  | withdraw => simp [outcome,r] at eq
  | price n =>
    simp [outcome,update,r] at eq
    subst z
    refine ⟨rfl,rfl,k,rfl,rfl,?_⟩
    cases g : x.doc.provision <;> simp [Covers,r,g] at ok
    exact fun same => ok.2.2.1 (congrArg (fun p : Pact => p.debt.units) same)
  | warning b n =>
    simp [outcome,update,r] at eq
    subst z
    refine ⟨rfl,rfl,k,rfl,rfl,?_⟩
    cases g : x.doc.provision <;> simp [Covers,r,g] at ok
    intro same
    rcases ok.2.2 with lag | prior
    · exact lag (congrArg Pact.lag same)
    · exact prior (congrArg Pact.prior same)
  | revise e =>
    simp [outcome,update,r] at eq
    subst z
    refine ⟨rfl,rfl,k,rfl,rfl,?_⟩
    cases g : x.doc.provision with
    | change l s =>
      have old := ((term_iff v x l s e g r).mp ((exercise_iff ..).mpr a)).1
      have ne := TermRevision.different _ _ ((TermRevision.revision_iff ..).mp old).1
      have edit : x.file.letter.edit = e := by
        unfold Case.req at r
        simp [Case.file,r]
      rw [File.next,edit] at ne
      exact fun same => ne (congrArg Pact.current same)
    | _ => simp [Covers,r,g] at ok

end Dogma.Unilateral.AmendmentKind
