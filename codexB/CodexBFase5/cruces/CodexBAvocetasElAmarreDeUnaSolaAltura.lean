import CodexBAvocetasLasCincoAlturasIniciales

/- Codex B · R894 · Avocetas. La incidencia finita implica la equivalencia de cada prueba con reloj y la resolución exacta de su intervalo de unidades. Las alturas que admiten algún plazo forman un segmento inicial. -/
namespace CodexBAvocetasElAmarreDeUnaSolaAltura
open CodexBAvocetasDiferencias (Fila)
open CodexBAvocetasColumnas (Respeta)
open CodexBAvocetasHastaElDobleDelNivel (Fase Piso menor)
open CodexBAvocetasTresNivelesYTodoElIntervalo (basta todos)
open CodexBAvocetasElTableroTernarioConRelojes (nivel ramas fuerza)
open CodexBAvocetasUnaFechaParaUnaVentanaFinita (Resuelta clase marcas reloj parejas)
open CodexBAvocetasLasDosFamiliasDeNueveBits (Incidencia)
open CodexBAvocetasLasCincoAlturasIniciales (fase)
open CodexBAvocetasPreguntas (marca conserva)
open CodexBAvocetasDecision (acierta)
open CodexBAvocetasSeguirUnaExcepcionConcreta (Falla)
open CodexBAvocetasLaCadenaDeFallosQueBastariaExcluir (existe excluye nunca)
open IgualdadIdentitaria (LlegaA1 Collatz)
variable {w W x q D : ℕ} {f : Fila}

theorem equivalencia (C : Incidencia) (b : 0<w) :
    (∃ q, nivel (3^w) q=true) ↔ Resuelta (4*3^w) := by
  constructor
  · rintro ⟨q,h⟩
    exact (marcas _).mp ((fase C (conserva 1) b).mp (fuerza (conserva 1) h))
  intro h
  obtain ⟨q,t⟩ := reloj h
  exact ⟨2*q,parejas t (dvd_pow_self _ b.ne') le_rfl⟩

theorem anteriores (C : Incidencia) (b : 0<w) (e : w≤W)
    (h : nivel (3^W) q=true) : ∃ r, nivel (3^w) r=true := by
  have t := (equivalencia C (b.trans_le e)).mp ⟨q,h⟩
  have m : 3^w≤3^W := Nat.pow_le_pow_right (by decide) e
  exact (equivalencia C b).mpr (fun x p l=>t x p (by omega))

theorem hasta (C : Incidencia) (b : 2≤w) (h : nivel (3^w) q=true)
    (p : 0<x) (l : 3*x≤8*3^w) : LlegaA1 x := by
  have r := (marcas _).mpr ((equivalencia C (by omega : 0<w)).mp ⟨q,h⟩)
  obtain ⟨i,rfl⟩ : ∃ i, w=i+2 := ⟨w-2,by omega⟩
  rw [pow_add] at r l
  apply (clase x).mp
  apply todos (D:=3^i) (conserva 1) _ p (by omega)
  exact menor r (by omega)

theorem criterio (C : Incidencia) :
    Collatz ↔ ∀ H, ∃ w≥H, ∃ q, nivel (3^w) q=true := by
  constructor
  · intro g H
    exact ⟨H+1,by omega,(equivalencia C (by omega : 0<H+1)).mpr (fun x p _=>g x (by omega))⟩
  intro t x p
  obtain ⟨w,c,q,h⟩ := t (x+2)
  have a := Nat.lt_pow_self (by decide : 1<3) (n:=w)
  exact hasta C (by omega) h p (by omega)

end CodexBAvocetasElAmarreDeUnaSolaAltura
#print axioms CodexBAvocetasElAmarreDeUnaSolaAltura.equivalencia
#print axioms CodexBAvocetasElAmarreDeUnaSolaAltura.anteriores
#print axioms CodexBAvocetasElAmarreDeUnaSolaAltura.hasta
#print axioms CodexBAvocetasElAmarreDeUnaSolaAltura.criterio
