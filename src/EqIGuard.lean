import EqIClock
set_option autoImplicit false
namespace Compare.I
open Life Life.Model Obligations.DebtAssumption



def Insured (h : History) (p : Rules) (v : B.Totals) (policy who n : Nat) : Prop :=
  let f := B.premises h p v false
  ∃ frame c, Surety.validate h f = .ok frame ∧ Surety.policy h = some c ∧
    c.issued.id = policy ∧ min n v.left ≤ c.limit - v.used ∧
    ((who = h.terms.original ∧ (f.transfer = .inactive ∨
       (p.reading.old = .byPerson ∧ ∃ a k, f.transfer = .effective a k (some false)))) ∨
     (who = h.terms.incoming ∧ who ≠ h.terms.original ∧
       (∃ a k d, f.transfer = .effective a k d) ∧ (Surety.approval h f frame).valid = some true))

theorem insured {h : History} {p : Rules} {v : B.Totals} {policy who n : Nat}
    (ok : Insured h p v policy who n) : B.Backed h p v policy who n := by
  obtain ⟨z,c,valid,pol,key,room,pos⟩ := ok
  let f := B.premises h p v false
  have cap (a : Surety.Cover) (yes : a.value = some true) :
      Surety.covered (Surety.policy h) f a = some (min (c.limit-v.used) v.left) := by
    by_cases zero : v.left = 0 <;>
      simp [Surety.covered,pol,yes,f,B.premises,Surety.capacity,zero]
  have bound : min n v.left ≤ min (c.limit-v.used) v.left := Nat.le_min.mpr ⟨room,Nat.min_le_right ..⟩
  let s := Surety.report h f z
  rcases pos with ⟨rfl,hD⟩ | ⟨rfl,ne,⟨a,k,d,he⟩,yes⟩
  · have yes : (Surety.originalCover h f z).value = some true := by
      unfold Surety.originalCover
      rcases hD with e|⟨r,a,k,e⟩ <;> change f.transfer = _ at e <;>
        simp only [pol,Option.isNone, Bool.false_eq_true,↓reduceIte,e]
      · rfl
      · change (Surety.oldRule p.reading.old (some false) _).value = _
        rw [r];rfl
    refine ⟨z,c,s.original,_,valid,pol,key,?_,yes,cap _ yes,bound⟩
    change (if h.terms.original == h.terms.original then some s.original else _) = _
    simp
  · have cv : (Surety.incomingCover h f z).value = some true := by
      change f.transfer = _ at he
      change (Surety.approval h f z).valid = _ at yes
      simp only [Surety.incomingCover,pol,Option.isNone,Bool.false_eq_true,↓reduceIte,he,yes]
      rfl
    refine ⟨z,c,s.incoming,_,valid,pol,key,?_,cv,cap _ cv,bound⟩
    have no : (h.terms.incoming == s.original.person) = false := by
      change (h.terms.incoming == h.terms.original) = false; simpa using ne
    have y : (h.terms.incoming == s.incoming.person) = true := beq_self_eq_true _
    simp only [side,no,y,Bool.false_eq_true,↓reduceIte]

def Monetary (e : Event) : Prop :=
  (∃ x y w n, e.fact = .paid x y w n) ∨ (∃ x n, e.fact = .offsetApplied x n)

def Qualifies (t : Terms) (p : Rules) (policy : Nat) (xs : List Event) (e : Event) : Prop :=
  let h : History := ⟨t,e.day,xs⟩
  let v := B.totals t xs
  match e.fact with
  | .paid x y w n => y = t.creditor ∧ n ≠ 0 ∧ p.funds = .ownExpense ∧
    p.reimbursements.any (fun a => a.payment == e.id) = false ∧
    (debt h p).debtor w = some true ∧
    (if x = t.surety then Insured h p v policy w n
     else (debt h p).debtor x = some true ∧
        (x = w ∨ (x = t.incoming ∧ w = t.original ∧ (debt h p).comparison?.isSome = true)))
  | .offsetApplied w n => n ≠ 0 ∧ n ≤ v.left ∧
    (debt h p).debtor w = some true ∧ p.offsetBy ≠ .unverified
  | _ => True

theorem permit {t : Terms} {p : Rules} {id : Nat} {xs : List Event} {e : Event}
    (q : Qualifies t p id xs e) : B.Permit t p id xs e := by
  unfold Qualifies at q
  unfold B.Permit
  cases f : e.fact <;> rw [f] at q <;> try exact q
  obtain ⟨y,pos,own,m,w,h⟩ := q
  refine ⟨y,pos,own,m,w,?_⟩
  unfold B.Payer
  split at h
  · rw [if_pos (by assumption)];exact insured h
  · rw [if_neg (by assumption)];exact h



structure Domain (i : Input) : Prop where
  valid : A.validInput i = true
  reading : A.Consistent i.rules
  annotated : markFaults i.raw.terms i.rules (visible i.raw) = none
  frames : B.Frames (Timeline.project i.raw) i.rules
  earlier : ∀ xs e ys, visible i.raw = xs ++ e :: ys → Monetary e →
    (A.events ⟨i.raw.terms,e.day,xs⟩).error? i.raw.terms = none
  pay : ∀ xs e ys, visible i.raw = xs ++ e :: ys →
    Qualifies i.raw.terms i.rules (policyId i.raw) xs e

theorem inputs {i : Input} (h : Domain i) : B.Inputs i (policyId i.raw) := by
  have core := (A.valid_iff _).mp h.valid
  have can := Timeline.prepared (A.prepared_input core)
  have pm : B.Allowed i.raw.terms i.rules (policyId i.raw) (visible i.raw) :=
    fun xs e ys seq => permit (h.pay xs e ys seq)
  have other := B.checked_call can pm h.frames
  obtain ⟨b,run,eq⟩ := B.ready_all can.valid pm
  obtain ⟨v,c,sv,check⟩ := other
  have rest : A.OtherChecks i := by
    refine ⟨h.annotated,B.check_slice can,b,v,c,(steps_iff _ _ _ _ _).mpr run,?_,?_⟩
    · rw [B.premise_fields,eq];exact sv
    · rw [B.premise_fields,eq];exact check
  exact ⟨core.1,core.2.1,core.2.2.1,h.annotated,
    ((A.admit_iff_checks i core).mpr rest).2.2.2.2.1,pm,h.frames⟩

theorem projectEvents (i : Input) :
    A.events (Timeline.project i.raw) = A.events i.raw := by
  unfold A.events; rw [A.visible_twice]

theorem rowRole {i : Input} (h : Domain i) {xs ys : List Event} {e : Event}
    (seq : visible i.raw = xs ++ e :: ys) (cash : Monetary e) :
    ∃ d, B.ruling i.raw.terms (basis i) (B.stamp (shift e)) = .ok d ∧
      ∀ w, (debt ⟨i.raw.terms,e.day,xs⟩ i.rules).debtor w = some true →
        B.owes i.raw.terms d w = true := by
  have core := (A.valid_iff _).mp h.valid
  let g := Timeline.project i.raw
  have can : Timeline.Canonical g := Timeline.prepared (A.prepared_input core)
  have row : g.events = xs ++ e :: ys := seq
  have priorEq := (C.prior_exact can.valid row).1
  have eq : A.events g = A.events i.raw := projectEvents i
  have full : (A.events g).error? g.terms = none := by rw [eq];exact core.2.2.2.1
  have rep : A.Represented i.rules (A.events g) := by rw [eq];exact core.2.2.2.2
  obtain ⟨d,old,roles⟩ := A.debtor_at_row can full rep h.reading row cash
    (by rw [priorEq];exact h.earlier _ _ _ seq cash)
  have close : A.close g = A.close i.raw := by
    unfold A.close; dsimp only [g];rw [A.visible_twice];rfl
  unfold A.encodeOld at old
  rw [close,eq] at old
  refine ⟨d,?_,?_⟩
  · rw [decision,A.Dossier.run,(show (A.encodeOld i.raw (A.close i.raw)).f.completeThrough =
        A.close i.raw from (document i).2.2)]
    exact old
  · rw [priorEq] at roles
    intro w yes
    have owing : A.owes i.raw.terms d w = some true := (roles w).trans yes
    unfold A.owes at owing
    unfold B.owes
    split at owing
    · simp [show (w == i.raw.terms.original) = true from by assumption,Option.some.inj owing]
    split at owing
    · simp [show (w == i.raw.terms.incoming) = true from by assumption,Option.some.inj owing]
    contradiction

theorem proper {i : Input} (h : Domain i) :
    ∀ e ∈ visible i.raw, B.Proper i.raw.terms (basis i) (shift e) := by
  intro e m
  obtain ⟨xs,ys,seq⟩ := A.split_mem m
  have q := permit (h.pay _ _ _ seq)
  have names := ((inputs h).canonical.valid.atRow xs e ys seq).named
  change Timeline.Named i.raw.terms e.fact at names
  change (match B.effect i.raw.terms e with
    | .idle => True
    | .cash p w _ => p ≠ i.raw.terms.creditor ∧ ∃ d,
        B.ruling i.raw.terms (basis i) (B.stamp (shift e)) = .ok d ∧
        B.owes i.raw.terms d w = true ∧
        (if p = i.raw.terms.surety then p ≠ w else B.owes i.raw.terms d p = true)
    | .offset w _ => ∃ d, B.ruling i.raw.terms (basis i) (B.stamp (shift e)) = .ok d ∧
        B.owes i.raw.terms d w = true)
  unfold B.effect
  cases f : e.fact <;> try exact True.intro
  case paid p k w n =>
    simp only [B.Permit,f] at q
    obtain ⟨rfl,_,_,_,owes,payer⟩ := q
    obtain ⟨d,ru,role⟩ := rowRole h seq (Or.inl ⟨_,_,_,_,f⟩)
    rw [f] at names
    obtain ⟨_,_,ww,ne⟩ := names
    simp only [ite_true]
    refine ⟨ne,d,ru,role _ owes,?_⟩
    unfold B.Payer at payer
    by_cases hp : p = i.raw.terms.surety
    · rw [if_pos hp,hp]
      have dist := ((A.valid_iff _).mp h.valid).1.distinct
      simp [Timeline.debtorRole] at ww
      rcases ww with rfl|rfl
      · exact Ne.symm dist.2.2.2.2.1
      · exact Ne.symm dist.2.2.2.2.2
    · rw [if_neg hp] at payer ⊢
      exact role _ payer.1
  case offsetApplied w n =>
    simp only [B.Permit,f] at q
    obtain ⟨d,ru,role⟩ := rowRole h seq (Or.inr ⟨_,_,f⟩)
    exact ⟨d,ru,role _ q.2.2.1⟩
end Compare.I
