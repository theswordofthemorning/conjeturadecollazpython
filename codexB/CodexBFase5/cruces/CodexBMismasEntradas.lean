import CodexBCambiaTresSiete

/- Codex B · Los 4038 padres de decisión directa se reducen a
   cuatro secuencias por traslación en los tritos. Las demás
   entradas directas se transportan con el mismo criterio. -/
namespace CodexBMismasEntradas
open Salidas (iterar T)
open Reinicios CodexBArranque CodexBUltimoBrazo CodexBNudoCorto
open CodexBNudoDeV (En)
open CodexBTextoDeUves CodexBFilasDeLectura CodexBPrevioDeV
open CodexBDosExcepciones CodexBCambiaTresSiete
open CodexBCorteCatorce (Envia tritos)
open CodexBSelloDeEntrada (sello largo corto empareja llegada14 llegada28)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r s t u x y z v : ℕ}

def Alinea (r s x y : ℕ) := Parecidas (r%9) (s%9) ∧
    sello r x ≡ sello s y [MOD 3^26]

theorem simetria (h : Alinea r s x y) : Alinea s r y x :=
  ⟨CodexBCambiaTresSiete.simetria h.1,h.2.symm⟩

theorem hay28 (p : Padre t) (q : En s y) :
    (∃ w, Nudo t s w y) ↔ sello s y ≡ CodexBSelloDeEntrada.largo t [MOD 3^(h t+3)] := by
  refine ⟨fun ⟨_,g⟩=>llegada28 g,fun g=>?_⟩
  obtain ⟨_,_,_,_,u⟩ := sale p q.1
  have f := u 0
  exact empareja (d:=.dos t s) f f.2.1 q ((llegada28 f).trans g.symm)

theorem hay14 (p : Padre t) (q : En s y) (i : Envia t (s%9)) :
    (∃ w, Cita t s 14 w y) ↔ sello s y ≡ CodexBSelloDeEntrada.corto t s [MOD 3^(tritos t+3)] := by
  refine ⟨fun ⟨_,g⟩=>llegada14 g,fun g=>?_⟩
  obtain ⟨_,_,_,_,u⟩ := (CodexBCorteCatorce.correcta p q.1 i).enlace
  have f : Cita t s 14 _ _ := u 0
  exact empareja (d:=.una t s) f f.2.1 q ((llegada14 f).trans g.symm)

theorem lleva28 (f : Nudo t r z x) (q : En s y)
    (e : sello r x ≡ sello s y [MOD 3^26]) : ∃ w, Nudo t s w y := by
  have g : h t+3≤26 := by rw [h];have := CodexBTrazo.cota 16 t;omega
  exact (hay28 f.1.1 q).mpr ((e.symm.of_dvd (Nat.pow_dvd_pow _ g)).trans (llegada28 f))

theorem lleva14 (f : Cita t r 14 z x) (q : En s y) (e : Alinea r s x y) :
    ∃ u w, Cita u s 14 w y := by
  obtain ⟨u,p,i,g,l⟩ := reemplaza f e.1
  have b : tritos t+3≤26 := by rw [tritos];have := CodexBTrazo.cota 14 t;omega
  refine ⟨u,(hay14 p q i).mpr ?_⟩
  rw [g]
  exact ((e.2.symm.of_dvd (Nat.pow_dvd_pow _ b)).trans (llegada14 f)).trans l

theorem pasa (p : En r x) (q : En s y) (e : Alinea r s x y) : previo x → previo y := by
  rintro ⟨d,z,g⟩
  cases d with
  | una t m =>
    rw [enlace] at g
    have l := g.2.1.2.symm.trans p.2
    subst m
    obtain ⟨u,w,h⟩ := lleva14 g q e
    exact ⟨.una u s,w,h⟩
  | dos t m =>
    rw [enlace] at g
    have l := g.2.1.2.symm.trans p.2
    subst m
    obtain ⟨w,h⟩ := lleva28 g q e.2
    exact ⟨.dos t s,w,h⟩

theorem mismas (p : En r x) (q : En s y) (e : Alinea r s x y) : previo x ↔ previo y :=
  ⟨pasa p q e,pasa q p (simetria e)⟩

theorem directos (p : En r x) (q : En s y) (e : Alinea r s x y)
    (i : CodexBCortesPorPadre.unidades r=0) (j : CodexBCortesPorPadre.unidades s=0) :
    CodexBRedDeOmar.Minima x ↔ CodexBRedDeOmar.Minima y := by
  rw [CodexBDescartaPorPadre.inmediato (x:=x) (by rw [p.2,i]),
    CodexBDescartaPorPadre.inmediato (x:=y) (by rw [q.2,j]),mismas p q e]

end CodexBMismasEntradas
#print axioms CodexBMismasEntradas.hay28
#print axioms CodexBMismasEntradas.hay14
#print axioms CodexBMismasEntradas.mismas
#print axioms CodexBMismasEntradas.directos
