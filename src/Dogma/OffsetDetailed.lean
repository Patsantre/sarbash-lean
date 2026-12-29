import Dogma.OffsetContinuation
import Dogma.OffsetReasons
set_option autoImplicit false
set_option maxHeartbeats 2700000
namespace Dogma.Offset.Register.Audit.Detail

theorem appendix (m r p s xs ys) :
    explainRows m r p s (xs++ys)=explainRows m r p s xs ++
      (match (advance m r p s xs).failure with
      | some _ => []
      | none => explainRows m r p (advance m r p s xs).ledger ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons e es ih =>
    cases ok : row m r p s e with
    | error h => simp [advance,explainRows,ok]
    | ok l =>
      simp only [explainRows,advance,List.cons_append,ok]
      exact congrArg (List.cons _) (ih _)

theorem details (m r p es t u later ds) (le : Moment.through t u=true)
    (ok : audit m r p es u=some (later,ds)) :
    ∃ early bs, audit m r p es t=some (early,bs) ∧
      (∃ ls, later.lines=early.lines++ls) ∧ Extend.Preserves early.ledger later.ledger ∧
      (∃ rest, ds=bs++rest) ∧ (early.failure≠none → (later,ds)=(early,bs)) := by
  obtain ⟨valid,good,rfl,_⟩ := (history ..).mp ok
  have laterOK := (complete ..).mpr ⟨valid,good⟩
  obtain ⟨early,ys,pre,eq,_,ls,keep,stop⟩ := Extend.anyCut _ _ _ _ _ _ _ le laterOK
  have e := (advance_iff ..).mpr ((complete ..).mp pre).2
  refine ⟨early,explainRows m r p {} (through es t),by simp [audit,pre],ls,keep,?_⟩
  rw [eq,appendix,e]
  refine ⟨⟨_,rfl⟩,?_⟩
  intro err
  cases h : early.failure with
  | none => contradiction
  | some a => simp [stop err]

theorem comparison (m r e) : attached m r e≠some (.recorded .unresolved) := by
  cases m <;> cases h : e.what <;> simp [attached,h]
  all_goals
    split
    · simp
    split
    · simp
    first | unfold compare | unfold Mandate.examine
    repeat' first | split | contradiction | simp

theorem obstruction (m r p s e) (bad : row m r p s e=.error (.recorded .unresolved)) :
    attached m r e=none ∧ inspect r p s e=none ∧ reason r e=.unresolved := by
  cases a : attached m r e with
  | some d =>
    simp [row,a] at bad
    exact False.elim (comparison m r e (bad ▸ a))
  | none =>
    cases h : inspect r p s e with
    | some d => cases z : safe r s d <;> simp [row,a,decideRow,h,z] at bad
    | none =>
      simp [row,a,decideRow,h] at bad
      exact ⟨rfl,rfl,bad⟩

theorem expanded (m r p s e) :
    row m r p s e=.error (.recorded .unresolved) ↔
      ∃ a, cause m r p s e=some a ∧ Halt a.decision := by
  constructor
  · intro bad
    obtain ⟨att,miss,err⟩ := obstruction _ _ _ _ _ bad
    cases type : e.what with
    | payment => simp [reason,type] at err
    | delivery k who =>
      cases cp : r.copies k with
      | none => simp [reason,type,cp] at err
      | some c =>
        cases src : r.acts c.act with
        | none => simp [reason,type,cp,src] at err
        | some f =>
          simp only [reason,type,cp,src] at err
          repeat' first | contradiction | split at err
          rename_i no tm ra rb
          simp at no tm ra rb
          simp [inspect,type,delivered,cp,src,ra,rb] at miss
          have facts := no
          simp [wrong] at facts
          have addr : who=c.text.toParty := by
            apply Classical.byContradiction
            intro h
            rw [facts.1.1.2] at h
            simp [decideAct,facts.1.1.1,facts.1.1.2,facts.1.2,facts.2,tm,h] at miss
          have fresh : s.seen c.act=false := by
            cases a : s.seen c.act
            · rfl
            rw [facts.1.1.1] at a
            simp [decideAct,facts.1.1.1,facts.1.1.2,facts.1.2,facts.2,tm,addr,a] at miss
          have proof : cause m r p s e=some (describe p s e c f) := by
            simp [cause,type,cp,src,att,ra,rb,first,no,tm,addr,fresh]
          exact ⟨_,proof,(stopped _ _ _ _ _ _ proof).mp bad⟩
  rintro ⟨a,proof,halt⟩
  exact (stopped _ _ _ _ _ _ proof).mpr halt
end Dogma.Offset.Register.Audit.Detail
