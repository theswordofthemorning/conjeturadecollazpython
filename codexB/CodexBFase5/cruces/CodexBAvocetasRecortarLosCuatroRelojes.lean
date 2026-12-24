import CodexBAvocetasElAdelantoDelSegundoPar

/- Codex B · R1068 · Avocetas. En las columnas que se resuelven al corte o antes bastan los últimos siete pasos por impar para conservar el mismo plazo. El recorte funciona para los tres repartos. -/
namespace CodexBAvocetasRecortarLosCuatroRelojes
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

def corta (d i j : ℕ) : Cuatro := fun p=>iterar j (rama d i p)

theorem vuelve (a : j≤t) (g : Cita (t-j) (iterar j x) (iterar j y)) : Cita t x y := by
  obtain ⟨u,r,v,s,f⟩ := g
  exact ⟨j+u,by omega,j+v,by omega,by rw [sumar,sumar,f]⟩

theorem queda (h : 0 < i) (b : i<2^d) (u : t≤d) (c : d<t+3*peso d i)
    (l : j+7*peso d i≤d) (a : p≤3) (v : p≠q)
    (e : iterar r (rama d i q)=iterar t (rama d i p)) (w : r≤t) :
    j≤r ∧ iterar (r-j) (corta d i j q)=iterar (t-j) (corta d i j p) := by
  have y := CodexBAvocetasElAdelantoDelSegundoPar.ordena v u e w
  have z := maximo (show Salto d i p q (t-r) from extiende y u) a h b
  refine ⟨by omega,?_⟩
  unfold corta
  rw [←sumar,←sumar,Nat.add_sub_of_le (by omega : j≤r),Nat.add_sub_of_le (by omega : j≤t),e]

theorem cita (h : 0 < i) (b : i<2^d) (u : t≤d) (c : d<t+3*peso d i)
    (l : j+7*peso d i≤d) (a : p≤3) (f : q≤3) (v : p≠q)
    (g : Cita t (rama d i p) (rama d i q)) :
    Cita (t-j) (corta d i j p) (corta d i j q) := by
  rcases (puntas ..).mp g with ⟨r,w,e⟩|⟨r,w,e⟩
  · exact ⟨r-j,by omega,t-j,le_rfl,(queda h b u c l f v.symm e w).2⟩
  exact ⟨t-j,le_rfl,r-j,by omega,(queda h b u c l a v e w).2.symm⟩

theorem exacto (h : 0 < i) (b : i<2^d) (u : t≤d) (c : d<t+3*peso d i)
    (l : j+7*peso d i≤d) (a : k<3) :
    Juntas k t (rama d i) ↔ Juntas k (t-j) (corta d i j) := by
  have r : izq k≤3 ∧ der k≤3 ∧ izq k≠der k := by
    unfold izq der
    split_ifs <;> omega
  constructor
  · exact fun g=>⟨cita h b u c l (by decide) (by omega) (by omega) g.1,
      cita h b u c l r.1 r.2.1 r.2.2 g.2⟩
  intro g
  exact ⟨vuelve (by omega) g.1,vuelve (by omega) g.2⟩

end CodexBAvocetasRecortarLosCuatroRelojes
#print axioms CodexBAvocetasRecortarLosCuatroRelojes.vuelve
#print axioms CodexBAvocetasRecortarLosCuatroRelojes.queda
#print axioms CodexBAvocetasRecortarLosCuatroRelojes.cita
#print axioms CodexBAvocetasRecortarLosCuatroRelojes.exacto
