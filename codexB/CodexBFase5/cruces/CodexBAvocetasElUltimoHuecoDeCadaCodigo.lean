import CodexBAvocetasLaAlturaDeUnSoloRepresentante

/- Codex B · R1047 · Avocetas. Para decidir el margen simultáneo de todos los pesos basta comparar la fecha de cada código con la primera columna para la llegada que le corresponde justo un nivel antes. -/
namespace CodexBAvocetasElUltimoHuecoDeCadaCodigo
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasRecortarElIndice (suelo)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

variable {a b c d e i j k l n r s t u v w x y z : ℕ}
open CodexBAvocetasLaFirmaDelSufijo (Firma Paso limite ancho impar partes elige unica sube baja)
open CodexBAvocetasLosDosExtremosDeUnaFirma (par non)
open CodexBAvocetasQueParidadPermiteLaLlegada (unidad tres)
open CodexBUnaFranjaParaTodosLosPrefijos (Franja franjas)
variable {H W L M C : ℕ}
open CodexBAvocetasUnaAlturaDeSemillas (Racha Semillas anade todas existen)
open CodexBAvocetasLaPruebaFinitaDeUnMargen (Copia Pendientes propaga minimo techo)
open CodexBAvocetasCincoNivelesDeMargen (eleva)
open CodexBAvocetasLaPrimeraRacha (positiva cotas)
open CodexBAvocetasElPeriodoDeLasRachasMinimas (tira multiplica)
open CodexBAvocetasLaTablaDeLasAusencias (coloca)
open CodexBAvocetasElPrecioDeCambiarUnBit (dos_potencias)
open CodexBAvocetasLaPrimeraFechaDeUnCodigo (codigo Presente Entra cancela lee avanza primera unica tarde)
open CodexBAvocetasLaAlturaDeUnSoloRepresentante (Origen desde alarga_fecha)

def Comparaciones (L W C : ℕ) :=
  ∀ d y m, y<3^W → Entra L W (codigo d W y) (d+1) → Origen W y m → d+1≤m+C

theorem traslada (p : codigo d W y=codigo e W x) (n : ℕ) :
    codigo (d+n) W y=codigo (e+n) W x := by
  unfold codigo
  rw [Nat.add_comm d,pow_add,mul_assoc,Nat.add_comm e,pow_add,mul_assoc]
  exact Nat.ModEq.mul_left (2^n) (show 2^d*y≡2^e*x [MOD 3^W] from p)

theorem necesaria (q : Copia L W C) : Comparaciones L W C := by
  intro d y m v h o
  by_contra! a
  obtain ⟨i,f⟩ := (o (d-C)).mpr (by omega)
  have g := q _ _ _ _ f le_rfl
  rw [Nat.sub_add_cancel (by omega : C≤d)] at g
  have := (h d).mp ((lee v).mpr g)
  omega

theorem vale (v : 1≤W) (s : Semillas L W H) (f : Firma d i W y) (n : ℕ) :
    ∃ e, Entra L W (codigo (d+n) W y) e := by
  obtain ⟨j,x,t,g⟩ := alarga_fecha (eleva f n) (by omega : d+n≤d+n+H)
  have b := todas v s (by omega : H≤d+n+H) x (unidad t v) (limite t)
  obtain ⟨e,_,h⟩ := primera (show Presente L W (codigo (d+n) W y) (d+n+H) from ⟨x,b,g⟩)
  exact ⟨e,h⟩

theorem exacta (v : 1≤W) (s : Semillas L W H) :
    Copia L W C ↔ Comparaciones L W C := by
  refine ⟨necesaria,fun a=>propaga fun d i y f=>?_⟩
  obtain ⟨e,h⟩ := vale v s f C
  apply (lee (limite f)).mp
  apply (h _).mpr
  by_contra! t
  obtain ⟨j,x,g,r⟩ := alarga_fecha f (by omega : d≤e-1-C)
  obtain ⟨m,l,o⟩ := desde g
  have b := traslada r C
  rw [Nat.sub_add_cancel (by omega : C≤e-1)] at b
  rw [←b,show e=e-1+1 by omega] at h
  have := a (e-1) x m (limite g) h o
  omega

end CodexBAvocetasElUltimoHuecoDeCadaCodigo
#print axioms CodexBAvocetasElUltimoHuecoDeCadaCodigo.traslada
#print axioms CodexBAvocetasElUltimoHuecoDeCadaCodigo.necesaria
#print axioms CodexBAvocetasElUltimoHuecoDeCadaCodigo.vale
#print axioms CodexBAvocetasElUltimoHuecoDeCadaCodigo.exacta
