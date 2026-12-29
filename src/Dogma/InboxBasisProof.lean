import Dogma.InboxBasisRegister
set_option autoImplicit false
set_option maxHeartbeats 8200000
set_option maxRecDepth 1100
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases
open Life Life.Ledger Mixed Revision Integrated Common
open Bundle (Rated)





def Retains (b g : Accounts) :=
  ∀ i p, (b i).chosen=some p → (g i).chosen=some p

theorem recorded (a b r g) (e : Revision.applyPayment a b r=.ok g) :
    (g r.source).chosen=some r.path ∧ Retains b g ∧
    (g r.source).paid=(b r.source).paid+r.amount ∧ 0<r.amount ∧
    (g r.source).paid ≤ capacity a r.source := by
  unfold Revision.applyPayment Revision.Account.post at e
  split at e <;> try contradiction
  next v ok =>
    split at ok <;> try contradiction
    next nz =>
      split at ok <;> try contradiction
      next f =>
        split at ok <;> try contradiction
        next h =>
          have vEq := Except.ok.inj ok
          have gEq := Except.ok.inj e
          subst v
          subst g
          simp only [if_true]
          refine ⟨True.intro,?_,True.intro,Nat.pos_of_ne_zero nz,?_⟩
          · intro i p t
            by_cases eq : i=r.source
            · subst i
              have k : r.path=p := by
                rw [t] at f
                simp only [Option.any,bne_iff_ne] at f
                exact (Classical.byContradiction f : p=r.path).symm
              simp [k]
            · simp [eq,t]
          · exact Nat.le_trans (Nat.le_of_not_gt h) (Nat.min_le_right _ _)

theorem retainAll {a p b es d} (k : PostedAll a p b es d) : Retains b d := by
  induction k with
  | nil => exact fun _ _ t => t
  | cons h _ ih =>
    obtain ⟨r,_,ok⟩ := h
    exact fun i q t => ih i q ((recorded _ _ _ _ ok).2.1 i q t)

theorem singleMark {a p b es d} (k : PostedAll a p b es d) (e) (he : e ∈ es)
    (m) (hm : m ∈ marks p e) :
    marks p e=[m] ∧ (d m.source).chosen=some m.path ∧
      ∃ r, Traced a p e r ∧ 0<r.amount ∧ r.amount≤capacity a r.source := by
  induction k with
  | nil => contradiction
  | cons h j ih =>
    rcases List.mem_cons.mp he with rfl|tail
    · obtain ⟨r,t,u⟩ := h
      have r0 := t
      obtain ⟨l,_,_,_,_,_,_,_,_,_,_,s,_,_,_,_,_,_,_,_,_,rfl⟩ := t
      rw [s] at hm
      have eq : m=l := by simpa using hm
      subst l
      obtain ⟨lock,_,add,pos,lim⟩ := recorded _ _ _ _ u
      exact ⟨s,retainAll j _ _ lock,_,r0,pos,
        by rw [add] at lim;exact Nat.le_trans (Nat.le_add_left _ _) lim⟩
    · exact ih tail

theorem physicalMark (i z s h) (r : Physical i z) (f : Pair.From z s h)
    (m : Model.Recourse) (mem : m ∈ h.actual.payments) :
    m.source=s.source ∧ h.recorded=some m.path ∧
    i.input.story.rules.reimbursements.filter (fun a => a.payment==m.payment)=[m] := by
  obtain ⟨a,b,_,k,rfl,_⟩ := r
  rw [f.2] at mem ⊢
  change m ∈ ((returns i.input).bind (marks i.input.story.rules)).filter
    (fun y => y.source==s.source && y.path.pool==.excess) at mem
  obtain ⟨inside,t⟩ := List.mem_filter.mp mem
  have src := (beq_iff_eq ..).mp (Bool.and_eq_true _ _ |>.mp t).1
  obtain ⟨e,u,w⟩ := Dogma.Joint.collect.mp inside
  obtain ⟨one,locked,_⟩ := singleMark k _ u m w
  have eq := (beq_iff_eq ..).mp (List.mem_filter.mp w).2
  refine ⟨src,?_,?_⟩
  · change ((b s.source).chosen <|> confirmed a i.input.evidence s.source)=some m.path
    rw [←src,locked];rfl
  · rw [eq];exact one

theorem actual {v i d z} (r : Observed v i d z) {s h} (f : Pair.From z s h)
    (m : Model.Recourse) (mem : m ∈ h.actual.payments) :
    m.source=h.e.claim.source ∧ h.recorded=some m.path ∧
    i.input.story.rules.reimbursements.filter (fun a => a.payment==m.payment)=[m] := by
  rw [(Pair.matchSource _ _ _ f).2.2.1]
  cases d with
  | certified => exact Pair.actual _ _ _ _ r.1 f m mem
  | conditional => exact physicalMark _ _ _ _ r.2.2 f m mem

theorem oneChoice {v s q l xs} (g : Joint v s q l xs) (t : q.unit=.together)
    {x y : Cell} (u : x ∈ xs) (w : y ∈ xs) {a b}
    (m : x.history.pick q.plan.election=some a) (n : y.history.pick q.plan.election=some b) :
    a=b := by
  rcases relative _ _ _ _ _ g _ _ u w with rfl|h|h
  · exact Option.some.inj (m.symm.trans n)
  · exact h.2.2 t _ _ m n
  · exact (h.2.2 t _ _ n m).symm

theorem noReuse {v i d z s q l xs} (r : Observed v i d z) (g : PathOK v s q z l xs)
    (x y : Cell) (u : x ∈ xs) (w : y ∈ xs) (m n : Model.Recourse)
    (a : m ∈ x.history.actual.payments) (b : n ∈ y.history.actual.payments) :
    (m.payment=n.payment → m=n ∧ x.history.e.claim.source=y.history.e.claim.source) ∧
    (q.unit=.together → m.path=n.path) := by
  obtain ⟨_,_,_,_,_,each⟩ := source _ _ _ _ _ _ g
  obtain ⟨_,_,left⟩ := each _ u
  obtain ⟨_,_,right⟩ := each _ w
  obtain ⟨p,h,f⟩ := actual r left m a
  obtain ⟨t,k,j⟩ := actual r right n b
  constructor
  · intro same
    rw [same,j] at f
    have eq := (List.cons.inj f).1
    exact ⟨eq.symm,by rw [← p,← t,eq]⟩
  · intro both
    obtain ⟨_,_,_,c⟩ := g
    exact oneChoice c both u w (bindingPayment _ _ _ h a) (bindingPayment _ _ _ k b)


end Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases
