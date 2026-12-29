import EqBPermit
set_option autoImplicit false
namespace Compare.B
open Life Life.Ledger Life.Model

def LinkFits (u : History) (p : Rules) (q : Life.Surety.Request) (s : Life.Surety.Report) : Prop :=
  ∀ l, p.link = some l →
    l.call = q.sent.id ∧ (s.contract.map (fun c => c.issued.id)) = some l.policy ∧
    l.primary.any (fun i => !(s.facts.demand.any fun d =>
      d.sent.id == i && d.person == l.forWhom && onFile u d)) = false ∧
    (l.primary.isNone && s.contract.any Life.Surety.Contract.subsidiary) = false ∧
    ∃ x, side s l.forWhom = some x

theorem link_success {u : History} {p : Rules} {s : Life.Surety.Report} {q : Life.Surety.Request}
    (ok : LinkFits u p q s) (b : Book) : ∃ c, bindCall u p b s q = .ok c := by
  cases h : p.link with
  | none => simp [bindCall,h]
  | some l =>
    obtain ⟨call,pol,pr,sub,x,hx⟩ := ok l h
    simp only [bindCall,h,call,pol,pr,sub,hx,bne_self_eq_false,Bool.or_false,
      Bool.false_eq_true,↓reduceIte]
    exact ⟨_,rfl⟩

def Frames (h : History) (p : Rules) : Prop :=
  let f := premises h p (totals h.terms h.events) true
  ∃ v, Life.Surety.validate h f = .ok v ∧ checkPrimary h p (Life.Surety.report h f v) = none ∧
    ∀ q, v.callSent = some q →
      onFile h q = true ∧ q.person = h.terms.surety ∧
      ∃ xs ys, h.events = xs ++ q.sent :: ys ∧
        let u : History := ⟨h.terms,q.sent.day,xs⟩
        let g := premises u p (totals h.terms xs) false
        ∃ z, Life.Surety.validate u g = .ok z ∧ LinkFits u p q (Life.Surety.report u g z)

theorem preceding {h : History} (can : Timeline.Canonical h)
    {xs ys : List Event} {e : Event} (seq : h.events = xs ++ e :: ys) (kind : e.fact ≠ .opened) :
    prior h e = ⟨h.terms,e.day,xs⟩ ∧ Timeline.Canonical (prior h e) ∧
    (∀ x ∈ xs, (stamp x).before (stamp e) = true) := by
  have here := can.valid.atRow xs e ys seq
  have eq : prior h e = ⟨h.terms,e.day,xs⟩ := by
    unfold prior; rw [seq,cutAt _ _ _ here.fresh]
  rw [eq]
  exact ⟨rfl,⟨can.valid.initial seq (mt here.start.mpr kind),
    fun x m => Timeline.before_le (here.ordered x m)⟩,fun x m => by
      rw [stamp_before]; exact here.ordered x m⟩

theorem allowed_prefix {t : Terms} {p : Rules} {policy : Nat} {es xs ys : List Event}
    (ok : Allowed t p policy es) (eq : es = xs ++ ys) : Allowed t p policy xs := by
  intro prev e rest seq
  apply ok prev e (rest ++ ys)
  rw [eq,seq,List.append_assoc]; rfl

theorem checked_call {h : History} {p : Rules} {policy : Nat}
    (can : Timeline.Canonical h) (allow : Allowed h.terms p policy h.events)
    (frames : Frames h p) : OtherChecks h p := by
  obtain ⟨v,valid,primary,call⟩ := frames
  cases he : v.callSent with
  | none => exact without_call valid primary he
  | some q =>
    obtain ⟨filed,who,xs,ys,atQ,z,hz,fits⟩ := call q he
    have kind : q.sent.fact ≠ .opened := by
      have info := filed; simp [onFile] at info; rw [info.2]; simp
    obtain ⟨eq,priorOk,_⟩ := preceding can atQ kind
    rw [eq] at priorOk
    obtain ⟨u,runU,value⟩ := ready_all priorOk.valid (allowed_prefix allow atQ)
    let beforeQ : History := ⟨h.terms,q.sent.day,xs⟩
    have bu : Ledger.evaluate beforeQ (ledger beforeQ p) = .ok u := by
      unfold Ledger.evaluate ledger
      rw [check_slice priorOk]; exact runU
    let g := premises beforeQ p (totals h.terms xs) false
    have cover : Life.Surety.evaluate beforeQ (facts beforeQ p u false) =
        .ok (Life.Surety.report beforeQ g z) := by
      unfold Life.Surety.evaluate
      rw [premise_fields,value]
      change (match Life.Surety.validate beforeQ g with
        | .error e => Except.error e
        | .ok y => .ok (Life.Surety.report beforeQ g y)) = _
      rw [show Life.Surety.validate beforeQ g = .ok z from hz]
    obtain ⟨c,bind⟩ := link_success fits u
    have accepted : hearing h p q = .ok c := by
      simp only [hearing,eq,bu,cover]
      exact bind
    refine ⟨v,some c,valid,?_⟩
    unfold inspect
    rw [primary]
    simp only [Life.Surety.report,he,filed,who,beq_self_eq_true,Bool.and_self,↓reduceIte,accepted]
    rfl


structure Inputs (i : Input) (policy : Nat) : Prop where
  valid : Timeline.Valid i.raw.terms i.raw.events
  opened : visible i.raw ≠ []
  complete : observed i = true
  marks : markFaults i.raw.terms i.rules (visible i.raw) = none
  transfer : transferFault (debt (Timeline.project i.raw) i.rules) = none
  payments : Allowed i.raw.terms i.rules policy (visible i.raw)
  frames : Frames (Timeline.project i.raw) i.rules

theorem Inputs.canonical {i : Input} {policy : Nat} (ok : Inputs i policy) :
    Timeline.Canonical (Timeline.project i.raw) :=
  Timeline.prepared ((Timeline.prepare_iff _ _).mpr ⟨ok.valid,ok.opened,rfl⟩)

theorem Inputs.ready {i : Input} {policy : Nat} (ok : Inputs i policy) : Ready i policy :=
  ⟨ok.valid,ok.opened,ok.complete,ok.marks,ok.transfer,ok.payments,
    checked_call ok.canonical ok.payments ok.frames⟩

end Compare.B
