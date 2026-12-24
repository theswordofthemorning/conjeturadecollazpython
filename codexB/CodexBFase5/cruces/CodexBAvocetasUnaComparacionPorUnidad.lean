import CodexBAvocetasElUltimoHuecoDeCadaCodigo

/- Codex B · R1048 · Avocetas. Cada unidad determina una sola fila. El mayor de los defectos de las filas da el menor margen válido, incluidos los casos en que el defecto se trunca a cero. -/
namespace CodexBAvocetasUnaComparacionPorUnidad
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
open CodexBAvocetasElUltimoHuecoDeCadaCodigo (Comparaciones exacta)
open CodexBAvocetasUnImparEnLaPosicionElegida (unidad_doble)

def Fila (L W z d y m : ℕ) :=
  y<3^W ∧ codigo d W y=z ∧ Entra L W z (d+1) ∧ Origen W y m

theorem unidad_codigo (v : 1≤W) (p : y%3≠0) (d : ℕ) :
    codigo d W y<3^W ∧ codigo d W y%3≠0 := by
  unfold codigo
  rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega : W≠0))]
  exact ⟨Nat.mod_lt _ (by positivity),unidad_doble p d⟩

theorem ubica (s : Semillas L W H) (p : z%3≠0) (b : z<3^W) (d : ℕ) :
    ∃ y, y<3^W ∧ y%3≠0 ∧ codigo d W y=z := by
  obtain ⟨y,g,q⟩ := tira (s z p b) d
  exact ⟨y,(cotas g).1,(cotas g).2,Eq.trans q (Nat.mod_eq_of_lt b)⟩

theorem existe (s : Semillas L W H) (p : z%3≠0) (b : z<3^W) :
    ∃ d<H, ∃ y, ∃ m≤H, Fila L W z d y m := by
  obtain ⟨x,v,a,r⟩ := ubica s p b H
  obtain ⟨e,l,h⟩ := primera (show Presente L W z H from ⟨x,s x a v,r⟩)
  have := tarde h
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e≠0)
  obtain ⟨y,u,t,g⟩ := ubica s p b d
  obtain ⟨m,k,c⟩ := CodexBAvocetasLaAlturaDeUnSoloRepresentante.final s u t
  exact ⟨d,l,y,m,k,u,g,h,c⟩

theorem determinada (a : Fila L W z d y n) (b : Fila L W z e x k) :
    d=e ∧ y=x ∧ n=k := by
  obtain ⟨s,t,h,o⟩ := a
  obtain ⟨u,v,g,f⟩ := b
  have eq := CodexBAvocetasLaPrimeraFechaDeUnCodigo.unica h g
  have e1 : d=e := by omega
  subst e
  have e2 := cancela s u (t.trans v.symm)
  subst x
  exact ⟨rfl,rfl,le_antisymm ((o k).mp ((f k).mpr le_rfl)) ((f n).mp ((o n).mpr le_rfl))⟩

theorem criterio (v : 1≤W) (s : Semillas L W H) :
    Copia L W C ↔ ∀ z<3^W, z%3≠0 → ∀ d y m, Fila L W z d y m → d+1-m≤C := by
  rw [exacta v s]
  constructor
  · rintro h z _ _ d y m ⟨b,rfl,g,o⟩
    have := h d y m b g o
    omega
  intro f d y m b h o
  obtain ⟨i,g⟩ := (o m).mpr le_rfl
  have q := unidad_codigo v (unidad g v) d
  have := f _ q.1 q.2 d y m ⟨b,rfl,h,o⟩
  omega

end CodexBAvocetasUnaComparacionPorUnidad
#print axioms CodexBAvocetasUnaComparacionPorUnidad.unidad_codigo
#print axioms CodexBAvocetasUnaComparacionPorUnidad.ubica
#print axioms CodexBAvocetasUnaComparacionPorUnidad.existe
#print axioms CodexBAvocetasUnaComparacionPorUnidad.determinada
#print axioms CodexBAvocetasUnaComparacionPorUnidad.criterio
