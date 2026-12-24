import CodexBAvocetasUnaReunionAnteriorNoSePuedeOcultar

/- Codex B · R1098 · Avocetas. En la racha prolongada se conserva el primer plazo relativo y, para ocho y nueve, las cuatro fechas y el único reparto. -/
namespace CodexBAvocetasLaFirmaYElPrimerPlazoDeLaCopia
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBAvocetasPreguntas (numero)
open CodexBAvocetasCertificado (Juntas Cuatro izq der)
open CodexBAvocetasDecision (acierta lectura tablero)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasCopias (puntas)
open CodexBAvocetasLaFirmaDelSufijo (Firma)
open CodexBAvocetasUnaAlturaDeSemillas (Racha Semillas todas existen)
open CodexBAvocetasUnaColumnaDePesoAlto (unos)
open CodexBAvocetasLosImparesDelBorde (fila mas parte final)
open CodexBAvocetasNoVolverAlTramoImpar (salto)
open CodexBAvocetasTrasladarLasDosReuniones (columna lee cambia borde)
open CodexBAvocetasElBordeVuelveEnUnMapaFinito (extremo finito repite)
open CodexBAvocetasOchoPasosYPesoSinCota (Primero primer_ocho primer_nueve)
open CodexBAvocetasLosRelojesDeLasDosFases (Relojes ocho_relojes nueve_relojes)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e h i j k l m n p q r s t u w x y z H W L U V N : ℕ} {v : Cuatro}
open CodexBAvocetasLaColaDeImparesEnCadaCopia (sube Cola dentro imita sigue llegada)
open CodexBAvocetasUnaReunionAnteriorNoSePuedeOcultar (despues cita acierto)
open CodexBAvocetasElPrecioDeNoCoincidir (suma)
open CodexBAvocetasQueParidadPermiteLaLlegada (tres)

theorem firma (g : Firma H i W (3^W-1)) (n : ℕ) :
    Firma (H+n) (sube H n i) (W+n) (3^(W+n)-1) := by
  have l := imita g n
  have w := l 0
  have z := llegada l 0
  have k : numero 0 1 (H+n) (sube H n i) 0=sube H n i := by
    simp [numero,CodexBTodasLasClasesEnCadaLinea.linea]
  rw [k] at w z
  refine ⟨dentro g.bajo n,?_,by simpa only [fila,zero_add,mul_one] using z⟩
  rw [suma,w]
  have e : peso H (sube H n i)=W := (alzar H i (2^n-1)).2.trans g.cuenta
  rw [e,unos]
  rw [parte (by omega),show W+n-W=n by omega]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

def Exacto (d t : ℕ) (v : Cuatro) :=
  ∀ q, acierta q v=true ↔ d+t≤q

theorem plazo (g : Cola H W n v) (A : 4≤t) (D : 3*(t+H)+3≤W+n)
    (h : Primero (W+n) t) : Exacto (H+n) t v := by
  have p := (acierto g (by omega : 3≤t) D).mpr h.1
  intro q
  constructor
  · intro f
    by_contra! u
    have b : acierta (H+n+(t-1)) v=true :=
      CodexBAvocetasTransportarLosCuatroRelojes.mas f (by omega)
    exact h.2 (W+n+(t-1)) (by omega)
      ((acierto g (by omega : 3≤t-1) (by omega)).mp b)
  exact CodexBAvocetasTransportarLosCuatroRelojes.mas p

def Par (d t : ℕ) (v : Cuatro) :=
  iterar (d+t) (v 0)=iterar (d+t) (v 2) ∧ iterar (d+3) (v 1)=iterar (d+4) (v 3) ∧
    ∀k<3, Juntas k (d+t) v → k=1

theorem par (g : Cola H W n v) (A : 3≤t) (D : 3*(t+H)+3≤W+n)
    (h : Relojes (W+n) t) : Par (H+n) t v := by
  unfold Relojes at h
  rw [columna] at h
  dsimp only at h
  refine ⟨by rw [despues g,despues g];exact h.1,by rw [despues g,despues g];exact h.2.1,?_⟩
  intro k r b
  have h1 := (cambia (fun _ l _ m=>cita g A D l m) r).mp b
  exact h.2.2 k r ((cambia (fun _ l _ m=>
    CodexBAvocetasNoVolverAlTramoImpar.cita A (by omega : 3*t+3≤W+n) l m) r).mpr h1)

end CodexBAvocetasLaFirmaYElPrimerPlazoDeLaCopia
#print axioms CodexBAvocetasLaFirmaYElPrimerPlazoDeLaCopia.firma
#print axioms CodexBAvocetasLaFirmaYElPrimerPlazoDeLaCopia.plazo
#print axioms CodexBAvocetasLaFirmaYElPrimerPlazoDeLaCopia.par
