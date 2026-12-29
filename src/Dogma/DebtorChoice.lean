import Dogma.DesignationCases




set_option autoImplicit false
namespace Dogma.Destination

def document (p : Payment) (x : Entry) : Message :=
  {payment:=p.id,byWhom:=p.payer,toWhom:=p.payee,forKey:=x.bond.key,
   mode:=.document,sent:=p.whenPaid}

theorem namesOne (es : List Entry) (x : Entry) (h : Unique es) (u : x ∈ es) :
    directGroup es x.bond.key = [x] := by
  induction h with
  | nil => cases u
  | @add a xs other _ ih =>
    rcases List.mem_cons.mp u with rfl|w
    · have g : xs.filter (fun z => z.bond.key == x.bond.key) = [] := by
        rw [List.filter_eq_nil]
        intro z m k
        exact other _ m ((beq_iff_eq _ _).mp k).symm
      simp [directGroup,List.filter,g]
    · have no : (a.bond.key == x.bond.key) = false :=
        Bool.eq_false_iff.mpr (fun k => other x w ((beq_iff_eq _ _).mp k))
      simpa [directGroup,List.filter,no] using ih w

theorem canName (r : Rule) (p : Payment) (es : List Entry) (x : Entry)
    (hi : r.isolatedTie=false) (ask : enoughToAsk p es=true) (u : x ∈ es) :
    select r p es (.only (document p x)) usual = .target .appointed [x] := by
  obtain ⟨pool,pos,small⟩ := (applies_iff ..).mp ask
  have a : ∃ k, Possible (document p x) k := ⟨⟨true,true,true,true⟩,rfl,rfl,rfl,rfl⟩
  have terms : Terms plain := ⟨false,false,rfl,rfl⟩
  apply (appoint_iff _ _ _ _ _ _ hi).mpr
  refine ⟨⟨a,terms,terms⟩,pool,pos,small,a,?_,(namesOne es x pool.2.2.1 u).symm⟩
  intro k g
  exact ⟨rfl,rfl,rfl,by simp [document],⟨x,u,rfl⟩,Or.inl rfl,fun _ => g.2.2.1,fun _ => g.2.2.2⟩

theorem exactlyChoice (r : Rule) (p : Payment) (es ys : List Entry)
    (hi : r.isolatedTie=false) :
    (∃ m, select r p es (.only m) usual = .target .appointed ys) ↔
    enoughToAsk p es=true ∧ ∃ x ∈ es, ys=[x] := by
  constructor
  · rintro ⟨m,h⟩
    obtain ⟨_,pool,a,b,⟨k,u⟩,v,g⟩ := (appoint_iff _ _ _ _ _ _ hi).mp h
    obtain ⟨x,w,y⟩ := (v k u).2.2.2.2.1
    exact ⟨(applies_iff ..).mpr ⟨pool,a,b⟩,x,w,by rw [g,y,namesOne es x pool.2.2.1 w]⟩
  · rintro ⟨ask,x,u,rfl⟩
    exact ⟨_,canName _ _ _ _ hi ask u⟩

theorem equalSecurity (es : List Entry) (b : Bool) (h : ∀ x ∈ es, x.secured=b) :
    front es = es := by
  unfold front
  split
  · rename_i k
    obtain ⟨x,u,e⟩ := List.any_eq_true.mp k
    have allPass (ys : List Entry) (a : ∀ y ∈ ys, y.secured=b) :
        ys.filter (fun y => !y.secured) = ys := by
      induction ys with
      | nil => rfl
      | cons y ys ih =>
        have g : (!y.secured) = true := by rw [a y (by simp),←h x u]; exact e
        have j := ih (fun z v => a z (List.mem_cons_of_mem _ v))
        simp [List.filter,g,j]
    exact allPass es h
  · rfl

theorem needsNext (r : Rule) (p : Payment) (es : List Entry) (b : Bool)
    (a : Cause) (ys : List Entry) (c : r.path=.context) (t : r.isolatedTie=false)
    (ask : enoughToAsk p es=true) (h : ∀ x ∈ es, x.secured=b) :
    select r p es .absent usual=.target a ys ↔ DateResult r p es.length es a ys := by
  obtain ⟨pool,pos,small⟩ := (applies_iff ..).mp ask
  have ne : es.length≠1 := Nat.ne_of_gt pool.2.1
  have w : Histories .absent usual :=
    ⟨trivial,⟨false,false,rfl,rfl⟩,false,false,rfl,rfl⟩
  simp [select_iff,Chooses,pool,pos,small,w,t,PrimaryChoice,DefaultChoice,c,
    equalSecurity es b h,ne,NoException,usual,plain]
  exact fun _ => w

theorem freeExamples :
    let x := {firstDebt with secured:=true}
    select {} (paid 100) mixed (named 7) usual=.target .appointed [x] ∧
    select {} (paid 100) [secondDebt,x] (named 7) usual=.target .appointed [x] ∧
    select {} (paid 100) mixed .absent usual=.target .unsecured [secondDebt] ∧
    select {} (paid 100) mixed .unknown usual=.stop .missingDirection ∧
    select {} (paid 100) [secondDebt,firstDebt] .absent usual=.target .maturity [firstDebt] ∧
    select {} (paid 200) mixed (named 7) usual≠.target .appointed [x] := by decide
end Dogma.Destination
