import Dogma.GuaranteeReservedTests


set_option autoImplicit false
namespace Dogma.Guarantee.Revision.Reserved.Zero
inductive Meaning where | wording | cumulative

def release (v : FormReading) (p : Initiative) (es : List Key) (cs : List Answer)
    (t : Moment) (r : Rule) :=
  r.scope==Obligations.IndependentGuarantee.PowerScope.revoke && shape v p r &&
    r.condition.all (fun k => decide (k ∈ es)) && (!r.withAssent || cs.any (valid p t))

def allowed (k : Meaning) (v : FormReading) (x : Docket) (p : Initiative) (n es cs t) :=
  check v x p n es cs t &&
  match k,p.change with
  | .cumulative,.set 0 => x.rules.any (release v p es cs t)
  | _,_ => true

theorem literal (v x p n es cs t) :
    allowed .wording v x p n es cs t=check v x p n es cs t := by simp [allowed]
theorem ordinary (v x p n es cs t) (h : p.change ≠ .set 0) :
    allowed .cumulative v x p n es cs t=check v x p n es cs t := by
  cases i : p.change <;> simp [allowed,i] <;> next m => cases m <;> simp_all

theorem both (v x p n es cs t) (h : p.change = .set 0) :
    allowed .cumulative v x p n es cs t=true ↔
      check v x p n es cs t=true ∧ ∃ r ∈ x.rules, r.scope=.revoke ∧ shape v p r=true ∧
      (∀ k, r.condition=some k → k∈es) ∧
      (r.withAssent=false ∨ ∃ a ∈ cs, valid p t a=true) := by
  have u (r : Rule) : r.condition.all (fun k => decide (k∈es))=true ↔
      ∀ k, r.condition=some k → k∈es := by cases r.condition <;> simp
  simp [allowed,h,release,List.any_eq_true,u,and_assoc]

open Reserved.Trial (file ask reply rev cut)
def reduce : Rule := {scope:=.reduceFixed}
def sample (rs : List Rule) (a : Edit) (k : Meaning := .cumulative)
    (es : List Key := [9]) (cs := true) :=
  let p := ask (file rs) a
  allowed k .writing (file rs) p 100 es (if cs then [reply p] else []) cut
theorem threshold :
    sample [reduce] (.set 1)=true ∧ sample [reduce] .cancel=false ∧
    sample [reduce] (.set 0) .wording=true ∧ sample [reduce] (.set 0)=false ∧
    sample [reduce,rev] (.set 0)=true ∧ sample [rev] (.set 0)=false ∧
    sample [reduce,rev] (.set 0) .cumulative []=false ∧
    sample [reduce,rev] (.set 0) .cumulative [9] false=false ∧
    sample [reduce,{rev with form:=some .oral}] (.set 0)=false := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Revision.Reserved.Zero
