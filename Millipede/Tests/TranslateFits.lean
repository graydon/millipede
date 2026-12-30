module

import Millipede.Translate.Sound

/-! # Fits invariant tests for `Typed.Exp` -/

namespace Millipede.Tests.TranslateFits

open Millipede.Typed

private def idBody :
    Exp ([] : List Callee) (Core.Scalar.code .usize)
      (entryScope [Param.val (Core.Scalar.code .usize)]) (Core.Scalar.code .usize) :=
  .ret (.var .zero)

private def idFn : Core.Fn :=
  { name := "id_usize"
    sig := { params := [.scalar .usize], result := .scalar .usize }
    body := idBody.erase }

private theorem idErases : Erases idFn [Param.val (Core.Scalar.code .usize)] idBody :=
  { erasure := rfl
    sig := rfl
    wf := rfl
    joins := rfl }

private theorem idAgreesFits (setting : Setting ([] : List Callee)) (hctx : CtxFits setting.ctx)
    {x : usize} (hx : x < 2 ^ setting.ctx.width.bits) (world : World) :
    Core.Fn.meaning setting.ctx idFn
          (Store.cells (codes := Param.codes [Param.val (Core.Scalar.code .usize)]) (x, ())) world =
        (normalForm setting.ctx world [Param.val (Core.Scalar.code .usize)] idBody (x, ())).map
          (fun o =>
            outRead (Core.Scalar.code .usize) [Param.val (Core.Scalar.code .usize)] o world) ∧
      ∀ o,
        normalForm setting.ctx world [Param.val (Core.Scalar.code .usize)] idBody (x, ()) = some o →
          ValFits setting.ctx.width (Core.Scalar.code .usize) o.result ∧
            StoreFits setting.ctx.width o.finals := by
  have hxs :
    StoreFits setting.ctx.width (codes := Param.codes [Param.val (Core.Scalar.code .usize)])
      (x, ()) :=
    ⟨by
      dsimp only [Param.code]
      simp [ValFits, Code.ty, Code.val, Data.ty, Data.toVal, Core.Ty.admits, Core.Scalar.size, hx],
      trivial⟩
  let call : FnBodyCall :=
    { callees := [], result := Core.Scalar.code .usize
      params := [Param.val (Core.Scalar.code .usize)], fn := idFn, body := idBody, setting
      args := (x, ()), world }
  have pre : BodyFitsPre call :=
    { erases := idErases, enters := trivial, agreeFits := trivial, ctxFits := hctx
      bodyFits := rfl, argsFits := hxs, targetsFit := trivial }
  exact Exp.agrees_fits call pre rfl rfl

/-- info: 'Millipede.Typed.Exp.agrees_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Millipede.Typed.Exp.agrees_fits

/-- info: 'Millipede.Typed.Exp.agreesFx_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Millipede.Typed.Exp.agreesFx_fits

/--
info: '_private.Millipede.Tests.TranslateFits.0.Millipede.Tests.TranslateFits.idAgreesFits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms idAgreesFits

end Millipede.Tests.TranslateFits
