import CodexBAvocetasElCatalogoDelPlazoTemprano

/- Codex B · R1070 · Avocetas. Los estados intermedios admisibles de peso a lo sumo W se realizan a cualquier profundidad de prefijo desde cuatro veces W. Se permite llegada de peso cero si el índice completo es positivo. -/
namespace CodexBAvocetasTodaDireccionSeRealiza
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBPendientesImpares (Cita)
open CodexBEncuentroDieciseis (continua)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasCertificado (Juntas izq der)
open CodexBAvocetasDecision (acierta lectura)
open CodexBAvocetasContraccion (positivo)
open CodexBAvocetasRecortarElIndice (suelo)
open CodexBAvocetasDosRazones (pocos)
open CodexBAvocetasElPrecioDeNoCoincidir (suma menor)
open CodexBAvocetasCopias (puntas amplia)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b d e i j k l m n p q r s t u v w x y z M : ℕ}
open CodexBAvocetasLasDosVisitasAlCorte (rama fin Salto Reparto Caso llega ordena)
open CodexBAvocetasLaFirmaDelSufijo (Firma limite)
open CodexBAvocetasUmbral (crece)
open CodexBAvocetasElPesoDeUnaVisita (tramo inicial destino recorre total orden maximo)
open CodexBAvocetasUnPesoParaTodaLaZonaTemprana (Temprana Acotados umbral adelanta finito)
open CodexBAvocetasUnSoloVecinoImpar (divide_todo)
open CodexBAvocetasUnSoloPasoEntreLlegadas (coef)
open CodexBAvocetasElTerminoQueSobrevive (Sumas)
variable {W H K : ℕ}
open CodexBAvocetasElSaltoQuePagaUnImpar (paso cuatro interior salto)
open CodexBAvocetasElAdelantoDelSegundoPar (Visita extiende columnas)
open CodexBAvocetasCertificado (Cuatro)
open CodexBAvocetasRecortarLosCuatroRelojes (corta vuelve exacto)
open CodexBAvocetasElCatalogoDelPlazoTemprano (fila Registro ramas igual consulta)
open CodexBAvocetasUnaAlturaDeSemillas (Racha Semillas todas)
open CodexBAvocetasCuatroPasosPorPesoAdicional (aumenta)
open CodexBAvocetasLaDistanciaDeDosVecinos (unitario)
open CodexBAvocetasCincoNivelesDeMargen (ceros eleva)

def Admisible (K u x : ℕ) := 0<x ∧ x<2^K*3^u ∧ (u=0 ∨ x%3≠0)
def Realiza (j K u x : ℕ) :=
  ∃ i, 0 < i ∧ i<2^(j+K) ∧ peso j i=u ∧ iterar j i=x

theorem base : Semillas 0 1 2 := by
  intro y p t
  norm_num at t
  rcases (show y=1 ∨ y=2 by omega) with rfl|rfl
  · refine ⟨1,by decide,fun j a=>?_⟩
    rw [show j=0 by omega]
    exact ⟨by decide,by decide +kernel,by decide +kernel⟩
  refine ⟨2,by decide,fun j a=>?_⟩
  rw [show j=0 by omega]
  exact ⟨by decide,by decide +kernel,by decide +kernel⟩

theorem unidades (p : 1≤u) (a : 4*u≤j+2) : Semillas 0 u j := by
  suffices h : Semillas 0 u (4*u-2) from todas p h (by omega)
  induction u, p using Nat.le_induction with
  | base => exact base
  | succ u l ih =>
    rw [show 4*(u+1)-2=4*u-2+4 by omega]
    exact aumenta l (ih (by omega))

theorem antes (b : 4*u≤j+2) (a : u=0 ∨ x%3≠0) :
    ∃ i, Firma j i u (x%3^u) := by
  by_cases p : u=0
  · subst u
    simp only [pow_zero,Nat.mod_one]
    have c := ceros j 0
    rw [mul_zero] at c
    exact ⟨0,by positivity,c.2,c.1⟩
  have k := a.resolve_left p
  have e : x%3^u%3≠0 := by
    rwa [Nat.mod_mod_of_dvd x (dvd_pow_self 3 p)]
  obtain ⟨i,_,f⟩ := unidades (by omega : 1≤u) b _ e (Nat.mod_lt _ (by positivity))
  exact ⟨_,f 0 le_rfl⟩

theorem realiza (l : 4*u≤j+2) : Realiza j K u x ↔ Admisible K u x := by
  constructor
  · rintro ⟨i,h,b,rfl,rfl⟩
    obtain ⟨p,v⟩ := interior (by omega : j≤j+K) h b
    rw [paso,Nat.add_sub_cancel_left] at v
    exact ⟨p,v,or_iff_not_imp_left.mpr (fun e=>unitario (by omega : 0<peso j i))⟩
  rintro ⟨p,q,r⟩
  obtain ⟨i,f⟩ := antes l r
  have c : x/3^u<2^K := (Nat.div_lt_iff_lt_mul (by positivity)).mpr q
  have a := Nat.mul_le_mul_left (2^j) (show x/3^u+1≤2^K from c)
  rw [Nat.mul_succ,←pow_add] at a
  have z := alzar j i (x/3^u)
  rw [f.cuenta,f.valor,Nat.mod_add_div] at z
  refine ⟨_,?_,?_,z.2,z.1⟩
  · by_contra! t
    have g := ceros j 0
    rw [mul_zero] at g
    rw [show i+2^j*(x/3^u)=0 by omega,g.1] at z
    omega
  have := f.bajo
  omega

end CodexBAvocetasTodaDireccionSeRealiza
#print axioms CodexBAvocetasTodaDireccionSeRealiza.base
#print axioms CodexBAvocetasTodaDireccionSeRealiza.unidades
#print axioms CodexBAvocetasTodaDireccionSeRealiza.antes
#print axioms CodexBAvocetasTodaDireccionSeRealiza.realiza
